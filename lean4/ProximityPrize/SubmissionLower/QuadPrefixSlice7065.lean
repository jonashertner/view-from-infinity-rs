import ArkLib.ToMathlib.RingTheory.MvPolynomial.AffineHilbertComap
import Mathlib.LinearAlgebra.Lagrange

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

/-!
# Common-Hit Prefix Slicing & Veronese-Filtered Hilbert Degree Bounds (`QuadPrefixSlice7065`)

Kernel-verified formalization of the common-hit prefix slicing machinery from `koala_v3/hard/prefix.md`
(and its corollaries for `koala_v3/hard/local.md` and `koala_v3/permanent/README.md`):

1. **Section 1 (Bottom-`m` Lagrange Interpolation & Proper Averaging):**
   For any finite parameter set `S` taking at least two distinct polynomial values of degree `<= d`
   with `>= A` hits on `N` distinct sites (`d < A <= N`), the common-hit set `M` has size `m <= d`,
   every remaining site evaluation `f(x) - w_x` is an explicit affine-linear combination of the top
   coefficients `f.coeff m, ..., f.coeff d` (uniformly including `m = 0`), and averaging over
   `J \ M` produces a proper site capturing `>= (A - m) / (N - m)` of `S`.
2. **Section 2 (Squeezed Veronese Filtration & Filtered-Degree Cut Inequality):**
   For any multiplicative filtration `F` on a `k`-algebra `R` squeezed between Veronese powers
   `V_{n / M} <= F n <= V_{n / M + c_pad}` of a finite algebra generating set in `F M`, defines
   `filtDim VF Q` and `filtDeg VF Q = affineDegree (Q.comap algHom) / M ^ filtDim` and proves the
   filtered principal-cut inequality `∑_V filtDeg V <= t * filtDeg Q` for `G ∈ F t \ Q`.
3. **Section 3 (General Filtered-Domain Prefix Lemma):**
   Inducts on `filtDim VF Q` to prove `(T.card : ℚ) <= filtDeg VF Q * L ^ (filtDim VF Q)`, together
   with point-separation discharge helpers (`exists_sep_cut_of_adjoin_eq_top`,
   `exists_sep_cut_of_adjoin_localization`), equidimensional component sums, and the affine
   `D_s <= C + B * s` specialization `L = N * D_d / A`.
4. **Section 4 (Multi-Block Weighted Affine Prefix Lemma, One-Block & Cylinder Corollaries):**
   Proves the exact non-asymptotic simplex lattice bound via `geom_sum₂_mul`, constructs the
   multi-block Veronese filtration with `M = ∏ w_i`, proves the full rational-weight multi-block
   prefix theorem (`prefix.md` Eq. (1)), the one-block corollary (without characteristic or algebraic
   closure assumptions), and the weighted cylinder `U × A^1_b` bound (`local.md` line 102).
-/

namespace Koala7065.QuadPrefixSlice

open scoped BigOperators
open Polynomial MvPolynomial

noncomputable section

/-! ### Section 1: Bottom-`m` Lagrange Interpolation & Proper Averaging -/

section CommonHits

variable {E : Type*} [Field E] [DecidableEq E] {ι α : Type*}

/-- Sites in `J` at which every candidate `a ∈ S` hits `word`. -/
def commonHits [DecidableEq ι] (J : Finset ι) (site word : ι → E)
    (poly : α → Polynomial E) (S : Finset α) : Finset ι :=
  J.filter fun x => ∀ a ∈ S, (poly a).eval (site x) = word x

lemma mem_commonHits [DecidableEq ι] {J : Finset ι} {site word : ι → E}
    {poly : α → Polynomial E} {S : Finset α} {x : ι} :
    x ∈ commonHits J site word poly S ↔ x ∈ J ∧ ∀ a ∈ S, (poly a).eval (site x) = word x :=
  Finset.mem_filter

lemma commonHits_subset [DecidableEq ι] (J : Finset ι) (site word : ι → E)
    (poly : α → Polynomial E) (S : Finset α) :
    commonHits J site word poly S ⊆ J :=
  Finset.filter_subset _ _

/-- If `poly` takes at least two distinct values on `S` and every polynomial has degree `<= d`,
then the number of common hits is at most `d`. -/
theorem commonHits_card_le [DecidableEq ι] {J : Finset ι} {site word : ι → E}
    (hsite : Set.InjOn site (J : Set ι)) {poly : α → Polynomial E} {S : Finset α} {d : ℕ}
    (hdeg : ∀ a ∈ S, (poly a).natDegree ≤ d)
    (htwo : ∃ a₁ ∈ S, ∃ a₂ ∈ S, poly a₁ ≠ poly a₂) :
    (commonHits J site word poly S).card ≤ d := by
  obtain ⟨a₁, ha₁, a₂, ha₂, hne⟩ := htwo
  set h : Polynomial E := poly a₁ - poly a₂
  have hh0 : h ≠ 0 := sub_ne_zero.mpr hne
  set M := commonHits J site word poly S
  have hsub_roots : M.image site ⊆ h.roots.toFinset := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hall := (mem_commonHits.mp hx).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hh0, Polynomial.IsRoot.def]
    simp only [h, Polynomial.eval_sub, hall a₁ ha₁, hall a₂ ha₂, sub_self]
  calc M.card
      = (M.image site).card := (Finset.card_image_of_injOn (hsite.mono (Finset.coe_subset.mpr (commonHits_subset ..)))).symm
    _ ≤ h.roots.toFinset.card := Finset.card_le_card hsub_roots
    _ ≤ h.roots.card := Multiset.toFinset_card_le _
    _ ≤ h.natDegree := Polynomial.card_roots' h
    _ ≤ d := (Polynomial.natDegree_sub_le _ _).trans (max_le (hdeg a₁ ha₁) (hdeg a₂ ha₂))

/-- Coefficient of `f.coeff j` (`j >= M.card`) in the bottom-`m` Lagrange-eliminated evaluation
`f(site x) - word x`. -/
def lagrangeCoeff [DecidableEq ι] (M : Finset ι) (site : ι → E) (x : ι) (j : ℕ) : E :=
  site x ^ j - ∑ y ∈ M, site y ^ j * (Lagrange.basis M site y).eval (site x)

/-- Constant term in the bottom-`m` Lagrange-eliminated evaluation `f(site x) - word x`. -/
def lagrangeConst [DecidableEq ι] (M : Finset ι) (site word : ι → E) (x : ι) : E :=
  (∑ y ∈ M, word y * (Lagrange.basis M site y).eval (site x)) - word x

omit [DecidableEq E] in
/-- Uniform bottom-`m` Lagrange identity (valid for all `m = M.card <= d`, including `m = 0`):
any `f : Polynomial E` with `f.natDegree <= d` hitting `word` on all of `M` satisfies
`f.eval (site x) - word x = ∑_{j=m}^d lagrangeCoeff M site x j * f.coeff j + lagrangeConst M site word x`. -/
theorem eval_sub_word_eq_lagrange_prefix [DecidableEq ι] {M : Finset ι} {site word : ι → E}
    (hsite : Set.InjOn site (M : Set ι)) {f : Polynomial E} {d : ℕ}
    (hfdeg : f.natDegree ≤ d) (_hMd : M.card ≤ d)
    (hhit : ∀ y ∈ M, f.eval (site y) = word y) (x : ι) :
    f.eval (site x) - word x =
      (∑ j ∈ Finset.Ico M.card (d + 1), lagrangeCoeff M site x j * f.coeff j) +
        lagrangeConst M site word x := by
  let f_lo : Polynomial E := ∑ j ∈ Finset.range M.card, Polynomial.monomial j (f.coeff j)
  let f_hi : Polynomial E := ∑ j ∈ Finset.Ico M.card (d + 1), Polynomial.monomial j (f.coeff j)
  have hf_split : f = f_lo + f_hi := by
    ext j; rw [Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
    by_cases hjm : j < M.card
    · rw [Finset.sum_eq_single j (fun l _ hlj => by simp [Polynomial.coeff_monomial, hlj])
        (fun h => (h (Finset.mem_range.mpr hjm)).elim),
        Finset.sum_eq_zero fun l hl => by simp [Polynomial.coeff_monomial, show l ≠ j by have := (Finset.mem_Ico.mp hl).1; omega]]; simp
    · by_cases hjd : j ≤ d
      · rw [Finset.sum_eq_zero fun l hl => by simp [Polynomial.coeff_monomial, show l ≠ j by have := Finset.mem_range.mp hl; omega],
          Finset.sum_eq_single j (fun l _ hlj => by simp [Polynomial.coeff_monomial, hlj])
            (fun h => (h (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).elim)]; simp
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
          Finset.sum_eq_zero fun l hl => by simp [Polynomial.coeff_monomial, show l ≠ j by have := Finset.mem_range.mp hl; omega],
          Finset.sum_eq_zero fun l hl => by simp [Polynomial.coeff_monomial, show l ≠ j by have := (Finset.mem_Ico.mp hl).2; omega],
          add_zero]
  have hf_lo_deg : f_lo.degree < (M.card : WithBot ℕ) :=
    (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe M.card)).mpr fun j hj =>
      (Polynomial.degree_monomial_le j (f.coeff j)).trans_lt (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hj)))
  have hval_hi : ∀ z : E, f_hi.eval z = ∑ j ∈ Finset.Ico M.card (d + 1), f.coeff j * z ^ j := fun z => by
    change Polynomial.evalRingHom z _ = _; rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => Polynomial.eval_monomial
  have hval_lo_on_M : ∀ y ∈ M, f_lo.eval (site y) = word y - ∑ j ∈ Finset.Ico M.card (d + 1), f.coeff j * site y ^ j := fun y hy => by
    have h1 := congrArg (Polynomial.eval (site y)) hf_split
    rw [hhit y hy, Polynomial.eval_add, hval_hi] at h1; exact eq_sub_of_add_eq h1.symm
  have hval_lo_x : f_lo.eval (site x) =
      (∑ y ∈ M, word y * (Lagrange.basis M site y).eval (site x)) -
        ∑ j ∈ Finset.Ico M.card (d + 1), (∑ y ∈ M, site y ^ j * (Lagrange.basis M site y).eval (site x)) * f.coeff j := by
    conv_lhs => rw [Lagrange.eq_interpolate hsite hf_lo_deg, Lagrange.interpolate_apply]
    change Polynomial.evalRingHom (site x) _ = _; rw [map_sum]
    have hsum : ∑ y ∈ M, Polynomial.evalRingHom (site x) (Polynomial.C (f_lo.eval (site y)) * Lagrange.basis M site y) =
        ∑ y ∈ M, (word y * (Lagrange.basis M site y).eval (site x) -
          ∑ j ∈ Finset.Ico M.card (d + 1), site y ^ j * (Lagrange.basis M site y).eval (site x) * f.coeff j) := by
      refine Finset.sum_congr rfl fun y hy => ?_
      change (Polynomial.C (f_lo.eval (site y)) * Lagrange.basis M site y).eval (site x) = _
      rw [Polynomial.eval_mul, Polynomial.eval_C, hval_lo_on_M y hy, sub_mul, Finset.sum_mul]
      congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsum, Finset.sum_sub_distrib]; congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_mul]
  have hfx := congrArg (Polynomial.eval (site x)) hf_split
  rw [Polynomial.eval_add, hval_lo_x, hval_hi] at hfx; rw [hfx]
  simp only [lagrangeCoeff, lagrangeConst, sub_mul, Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl (fun _ _ => mul_comm (site x ^ _) (f.coeff _))]; ring

/-- Averaging over `J \ commonHits`: produces a site `x ∈ J \ M` that is missed by some candidate
in `S` and captures at least `(A - m) / (N - m)` of `S`. -/
theorem exists_proper_site_capture [DecidableEq ι] {J : Finset ι} {site word : ι → E}
    (hsite : Set.InjOn site (J : Set ι)) {poly : α → Polynomial E} {S : Finset α} {d A : ℕ}
    (hdA : d < A) (hdeg : ∀ a ∈ S, (poly a).natDegree ≤ d)
    (hhits : ∀ a ∈ S, A ≤ (J.filter fun x => (poly a).eval (site x) = word x).card)
    (htwo : ∃ a₁ ∈ S, ∃ a₂ ∈ S, poly a₁ ≠ poly a₂) :
    let M := commonHits J site word poly S
    ∃ x ∈ J \ M,
      (A - M.card) * S.card ≤
        (J.card - M.card) * (S.filter fun a => (poly a).eval (site x) = word x).card ∧
      ∃ a_miss ∈ S, (poly a_miss).eval (site x) ≠ word x := by
  intro M
  have hMsub : M ⊆ J := commonHits_subset _ _ _ _ _
  have hMd : M.card ≤ d := commonHits_card_le hsite hdeg htwo
  obtain ⟨a₁, ha₁, _, _, _⟩ := htwo
  have hAN : A ≤ J.card := (hhits a₁ ha₁).trans (Finset.card_le_card (Finset.filter_subset _ _))
  have hJM_card : (J \ M).card = J.card - M.card := Finset.card_sdiff_of_subset hMsub
  have hJM_ne : (J \ M).Nonempty := Finset.card_pos.mp (by omega)
  have hdouble :
      ∑ x ∈ J \ M, (S.filter fun a => (poly a).eval (site x) = word x).card =
        ∑ a ∈ S, ((J \ M).filter fun x => (poly a).eval (site x) = word x).card := by
    simp only [Finset.card_filter]; exact Finset.sum_comm
  have hlow : S.card * (A - M.card) ≤
      ∑ a ∈ S, ((J \ M).filter fun x => (poly a).eval (site x) = word x).card := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun a ha => ?_
    have hdisj : Disjoint M ((J \ M).filter fun x => (poly a).eval (site x) = word x) :=
      Finset.disjoint_left.mpr fun x hxM hxR => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxR).1).2 hxM
    have hsub_u : J.filter (fun x => (poly a).eval (site x) = word x) ⊆
        M ∪ (J \ M).filter (fun x => (poly a).eval (site x) = word x) := by
      intro x hx; obtain ⟨hxJ, hxeq⟩ := Finset.mem_filter.mp hx; rw [Finset.mem_union]
      by_cases hxM : x ∈ M
      · exact Or.inl hxM
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxJ, hxM⟩, hxeq⟩)
    have hcard := (Finset.card_le_card hsub_u).trans (Finset.card_union_of_disjoint hdisj).le
    have haA := hhits a ha; omega
  obtain ⟨x, hxJM, hxmax⟩ :=
    Finset.exists_max_image (J \ M) (fun x => (S.filter fun a => (poly a).eval (site x) = word x).card) hJM_ne
  have hsum_le : ∑ y ∈ J \ M, (S.filter fun a => (poly a).eval (site y) = word y).card ≤
      (J \ M).card * (S.filter fun a => (poly a).eval (site x) = word x).card :=
    (Finset.sum_le_sum fun y hy => hxmax y hy).trans_eq (by simp)
  have hmiss : ∃ a_miss ∈ S, (poly a_miss).eval (site x) ≠ word x := by
    obtain ⟨hxJ, hxnotM⟩ := Finset.mem_sdiff.mp hxJM
    by_contra hnone; push Not at hnone; exact hxnotM (mem_commonHits.mpr ⟨hxJ, hnone⟩)
  refine ⟨x, hxJM, ?_, hmiss⟩
  rw [← hJM_card, mul_comm (A - M.card) S.card]
  exact hlow.trans (hdouble.symm.trans_le hsum_le)

end CommonHits

/-! ### Section 2: Squeezed Veronese Filtration & Filtered-Degree Cut Inequality -/

section VeroneseFiltration

/-- A multiplicative filtration `F` on a `k`-algebra `R` squeezed between Veronese powers
`V_{n / M} <= F n <= V_{n / M + c_pad}` of a finite generating family `gen : τ → R` in `F M`. -/
structure VeroneseFiltration (k : Type*) [Field k] (R : Type*) [CommRing R] [Algebra k R] where
  F : ℕ → Submodule k R
  mono : Monotone F
  one_mem : (1 : R) ∈ F 0
  mul_mem : ∀ {i j : ℕ} {a b : R}, a ∈ F i → b ∈ F j → a * b ∈ F (i + j)
  M : ℕ
  hM : 0 < M
  c_pad : ℕ
  τ : Type
  hτ : Finite τ
  gen : τ → R
  gen_mem : ∀ t : τ, gen t ∈ F M
  surj : Function.Surjective (MvPolynomial.aeval (R := k) gen)
  upper_squeeze : ∀ n : ℕ,
    F n ≤ (MvPolynomial.restrictTotalDegree τ k (n / M + c_pad)).map
      (MvPolynomial.aeval (R := k) gen).toLinearMap

namespace VeroneseFiltration

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]

/-- The surjective polynomial presentation `MvPolynomial VF.τ k →ₐ[k] R`. -/
def algHom (VF : VeroneseFiltration k R) : MvPolynomial VF.τ k →ₐ[k] R :=
  MvPolynomial.aeval (R := k) VF.gen

/-- The `l`-th Veronese power span `V_l` in `R`. -/
def veronesePiece (VF : VeroneseFiltration k R) (l : ℕ) : Submodule k R :=
  (MvPolynomial.restrictTotalDegree VF.τ k l).map VF.algHom.toLinearMap

lemma isNoetherianRing (VF : VeroneseFiltration k R) : IsNoetherianRing R := by
  have : Finite VF.τ := VF.hτ
  exact isNoetherianRing_of_surjective (MvPolynomial VF.τ k) R VF.algHom.toRingHom VF.surj

lemma veronesePiece_le_F_mul (VF : VeroneseFiltration k R) (l : ℕ) :
    VF.veronesePiece l ≤ VF.F (VF.M * l) := by
  rintro _ ⟨q, hq, rfl⟩
  exact MvPolynomial.aeval_mem_of_forall_mul_mem VF.gen VF.mono VF.one_mem
    (fun i m _ ht => Nat.add_comm VF.M m ▸ VF.mul_mem (VF.gen_mem i) ht)
    ((MvPolynomial.mem_restrictTotalDegree VF.τ l q).mp hq)

lemma veronesePiece_div_le_F (VF : VeroneseFiltration k R) (n : ℕ) :
    VF.veronesePiece (n / VF.M) ≤ VF.F n :=
  (VF.veronesePiece_le_F_mul (n / VF.M)).trans (VF.mono (Nat.mul_div_le n VF.M))

lemma moduleFinite_F (VF : VeroneseFiltration k R) (n : ℕ) : Module.Finite k (VF.F n) := by
  have : Finite VF.τ := VF.hτ
  have : Module.Finite k (VF.veronesePiece (n / VF.M + VF.c_pad)) := by unfold veronesePiece; infer_instance
  exact Module.Finite.of_injective (Submodule.inclusion (VF.upper_squeeze n)) (Submodule.inclusion_injective _)

/-- Filtered Hilbert function `H_F(I, n) = dim_k (F_n / (F_n ∩ I))` for any ideal `I` of `R`. -/
def filtHilbert (VF : VeroneseFiltration k R) (I : Ideal R) (n : ℕ) : ℕ :=
  Module.finrank k ((VF.F n).map (Ideal.Quotient.mkₐ k I).toLinearMap)

/-- Affine dimension `j = natDegree (affineHilbertPolynomial (I.comap algHom))`. -/
def filtDim (VF : VeroneseFiltration k R) (I : Ideal R) : ℕ :=
  letI : Finite VF.τ := VF.hτ
  (MvPolynomial.affineHilbertPolynomial (I.comap VF.algHom.toRingHom)).natDegree

/-- Normalized filtered degree `j! * a_j(I) = affineDegree (I.comap algHom) / M ^ j`. -/
def filtDeg (VF : VeroneseFiltration k R) (I : Ideal R) : ℚ :=
  letI : Finite VF.τ := VF.hτ
  MvPolynomial.affineDegree (I.comap VF.algHom.toRingHom) / (VF.M : ℚ) ^ VF.filtDim I

lemma filtDeg_nonneg (VF : VeroneseFiltration k R) (I : Ideal R) : 0 ≤ VF.filtDeg I := by
  have : Finite VF.τ := VF.hτ
  exact div_nonneg (MvPolynomial.affineDegree_nonneg _) (by positivity)

lemma filtHilbert_mono (VF : VeroneseFiltration k R) (I : Ideal R) : Monotone (VF.filtHilbert I) := fun _ n hmn => by
  have : Module.Finite k (VF.F n) := VF.moduleFinite_F n
  exact Submodule.finrank_mono (Submodule.map_mono (VF.mono hmn))

lemma filtHilbert_anti (VF : VeroneseFiltration k R) {I J : Ideal R} (hIJ : I ≤ J) (n : ℕ) :
    VF.filtHilbert J n ≤ VF.filtHilbert I n := by
  have : Module.Finite k (VF.F n) := VF.moduleFinite_F n
  let π := (Ideal.Quotient.factorₐ k hIJ).toLinearMap.domRestrict
    ((VF.F n).map (Ideal.Quotient.mkₐ k I).toLinearMap)
  have hrange : LinearMap.range π = (VF.F n).map (Ideal.Quotient.mkₐ k J).toLinearMap := by
    ext y; exact ⟨fun ⟨⟨_, ⟨x, hx, rfl⟩⟩, h⟩ => ⟨x, hx, h⟩, fun ⟨x, hx, h⟩ => ⟨⟨_, ⟨x, hx, rfl⟩⟩, h⟩⟩
  rw [filtHilbert, filtHilbert, ← hrange]; exact LinearMap.finrank_range_le π

/-- Exact equality between the quotient image of `veronesePiece l` and `quotientDegreeLE (I.comap algHom) l`. -/
lemma finrank_map_veronesePiece (VF : VeroneseFiltration k R) (I : Ideal R) (l : ℕ) :
    Module.finrank k ((VF.veronesePiece l).map (Ideal.Quotient.mkₐ k I).toLinearMap) =
      MvPolynomial.affineHilbertFunction (I.comap VF.algHom.toRingHom) l := by
  let I' := I.comap VF.algHom.toRingHom
  let g : (MvPolynomial VF.τ k ⧸ I') →ₐ[k] (R ⧸ I) := Ideal.quotientMapₐ I VF.algHom le_rfl
  let L : MvPolynomial.quotientDegreeLE I' l →ₗ[k]
      (VF.veronesePiece l).map (Ideal.Quotient.mkₐ k I).toLinearMap :=
    (g.toLinearMap.domRestrict _).codRestrict _ fun x => by
      obtain ⟨p, hp, hpx⟩ := MvPolynomial.mem_quotientDegreeLE.mp x.2
      rw [LinearMap.domRestrict_apply, AlgHom.toLinearMap_apply, ← hpx]
      exact ⟨VF.algHom p, ⟨p, (MvPolynomial.mem_restrictTotalDegree VF.τ l p).mpr hp, rfl⟩, rfl⟩
  have hLbij : Function.Bijective L :=
    ⟨fun _ _ hxy => Subtype.ext (Ideal.quotientMap_injective (congrArg Subtype.val hxy)),
     fun ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩⟩ => ⟨⟨Ideal.Quotient.mk I' p,
       MvPolynomial.mk_mem_quotientDegreeLE ((MvPolynomial.mem_restrictTotalDegree VF.τ l p).mp hp)⟩, Subtype.ext rfl⟩⟩
  exact (LinearEquiv.ofBijective L hLbij).finrank_eq.symm

lemma affineHilbertFunction_div_le_filtHilbert (VF : VeroneseFiltration k R) (I : Ideal R) (n : ℕ) :
    MvPolynomial.affineHilbertFunction (I.comap VF.algHom.toRingHom) (n / VF.M) ≤ VF.filtHilbert I n := by
  have : Module.Finite k (VF.F n) := VF.moduleFinite_F n
  rw [← VF.finrank_map_veronesePiece I (n / VF.M), filtHilbert]
  exact Submodule.finrank_mono (Submodule.map_mono (VF.veronesePiece_div_le_F n))

lemma filtHilbert_le_affineHilbertFunction_add (VF : VeroneseFiltration k R) (I : Ideal R) (n : ℕ) :
    VF.filtHilbert I n ≤
      MvPolynomial.affineHilbertFunction (I.comap VF.algHom.toRingHom) (n / VF.M + VF.c_pad) := by
  have : Finite VF.τ := VF.hτ
  have : Module.Finite k (VF.veronesePiece (n / VF.M + VF.c_pad)) := by unfold veronesePiece; infer_instance
  rw [← VF.finrank_map_veronesePiece I (n / VF.M + VF.c_pad), filtHilbert]
  exact Submodule.finrank_mono (Submodule.map_mono (VF.upper_squeeze n))

/-- Comparing `filtDeg VF I` against any polynomial upper bound `U` on `filtHilbert VF I n`. -/
lemma filtDeg_le_of_eventually_filtHilbert_le (VF : VeroneseFiltration k R) (I : Ideal R)
    {U : Polynomial ℚ} (hUdeg : U.natDegree ≤ VF.filtDim I)
    (hevent : ∀ᶠ n : ℕ in Filter.atTop, (VF.filtHilbert I n : ℚ) ≤ U.eval (n : ℚ)) :
    VF.filtDeg I ≤ ((VF.filtDim I).factorial : ℚ) * U.coeff (VF.filtDim I) := by
  have : Finite VF.τ := VF.hτ
  set j := VF.filtDim I
  set I' := I.comap VF.algHom.toRingHom
  let Uc : Polynomial ℚ := U.comp (Polynomial.C (VF.M : ℚ) * Polynomial.X)
  have hUc_deg : Uc.natDegree ≤ j :=
    Polynomial.natDegree_comp_le.trans
      ((Nat.mul_le_mul hUdeg ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)).trans_eq (mul_one j))
  have hUc_coeff : Uc.coeff j = U.coeff j * (VF.M : ℚ) ^ j := by
    have hUc_sum : Uc = ∑ i ∈ Finset.range (j + 1), Polynomial.C (U.coeff i * (VF.M : ℚ) ^ i) * Polynomial.X ^ i := by
      dsimp only [Uc]
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' U (Nat.lt_succ_of_le hUdeg)]
      rw [Polynomial.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← map_mul]
    rw [hUc_sum, Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
    · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
    · intro i _ hij; rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hij)]
    · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self j))).elim
  have hev_l : ∀ᶠ l : ℕ in Filter.atTop, (MvPolynomial.affineHilbertFunction I' l : ℚ) ≤ Uc.eval (l : ℚ) := by
    rw [Filter.eventually_atTop] at hevent ⊢
    obtain ⟨N₀, hN₀⟩ := hevent
    refine ⟨N₀, fun l hl => ?_⟩
    have h1 : MvPolynomial.affineHilbertFunction I' l ≤ VF.filtHilbert I (VF.M * l) := by
      have := VF.affineHilbertFunction_div_le_filtHilbert I (VF.M * l)
      rwa [Nat.mul_div_right l VF.hM] at this
    exact (Nat.cast_le.mpr h1).trans ((hN₀ (VF.M * l) (hl.trans (Nat.le_mul_of_pos_left l VF.hM))).trans_eq
      (by simp [Uc, Polynomial.eval_comp]))
  have hdeg_le := MvPolynomial.affineDegree_le_of_eventually_affineHilbertFunction_le (I := I')
    (d := j) (R := Uc) rfl hUc_deg hev_l
  rw [hUc_coeff] at hdeg_le
  have hMpos : (0 : ℚ) < (VF.M : ℚ) ^ j := pow_pos (Nat.cast_pos.mpr VF.hM) j
  rw [filtDeg, div_le_iff₀ hMpos]; linarith

/-- One-step principal cut Hilbert inequality on a domain `R ⧸ Q`. -/
lemma filtHilbert_cut_add_le (VF : VeroneseFiltration k R) {Q : Ideal R} [Q.IsPrime]
    {t : ℕ} {G : R} (hG : G ∈ VF.F t) (hGQ : G ∉ Q) {n : ℕ} (htn : t ≤ n) :
    VF.filtHilbert (Q ⊔ Ideal.span {G}) n + VF.filtHilbert Q (n - t) ≤ VF.filtHilbert Q n := by
  have : IsDomain (R ⧸ Q) := Ideal.Quotient.isDomain Q
  have : Module.Finite k (VF.F n) := VF.moduleFinite_F n
  let πQ := (Ideal.Quotient.mkₐ k Q).toLinearMap
  let M : Submodule k (R ⧸ Q) := (VF.F n).map πQ
  let M' : Submodule k (R ⧸ Q) := (VF.F (n - t)).map πQ
  have hg0 : Ideal.Quotient.mk Q G ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hGQ
  have hmul : ∀ p ∈ M', Ideal.Quotient.mk Q G * p ∈ M := fun _ ⟨a, ha, hp⟩ =>
    ⟨G * a, Nat.add_sub_cancel' htn ▸ VF.mul_mem hG ha, hp ▸ map_mul (Ideal.Quotient.mkₐ k Q) G a⟩
  have hsub := Submodule.finrank_map_mkₐ_span_singleton_add_le hg0 hmul
  let I_cut := Q ⊔ Ideal.span {G}
  let φ_quot : ((R ⧸ Q) ⧸ Ideal.span {Ideal.Quotient.mk Q G}) →ₐ[k] (R ⧸ I_cut) :=
    Ideal.Quotient.liftₐ (Ideal.span {Ideal.Quotient.mk Q G})
      (Ideal.Quotient.factorₐ k (le_sup_left : Q ≤ I_cut)) (fun x hx => by
        obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hx
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
        change Ideal.Quotient.mk I_cut (G * a) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right a _
          ((le_sup_right : Ideal.span {G} ≤ I_cut) (Ideal.subset_span rfl))))
  have hφ_inj : Function.Injective φ_quot := by
    rw [injective_iff_map_eq_zero]; intro z hz
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨q, hq, s, hs, rfl⟩ := Submodule.mem_sup.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hs
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨Ideal.Quotient.mk Q c, by rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hq, zero_add, map_mul]⟩
  let L_eq : M.map (Ideal.Quotient.mkₐ k (Ideal.span {Ideal.Quotient.mk Q G})).toLinearMap →ₗ[k]
      (VF.F n).map (Ideal.Quotient.mkₐ k I_cut).toLinearMap :=
    (φ_quot.toLinearMap.domRestrict _).codRestrict _ fun z => by
      obtain ⟨_, ⟨x, hx, rfl⟩, hzx⟩ := z.2
      exact ⟨x, hx, by change Ideal.Quotient.mk I_cut x = φ_quot z.1; rw [← hzx]; rfl⟩
  have hLbij : Function.Bijective L_eq :=
    ⟨fun _ _ hxy => Subtype.ext (hφ_inj (congrArg Subtype.val hxy)),
     fun ⟨_, ⟨x, hx, rfl⟩⟩ => ⟨⟨_, ⟨Ideal.Quotient.mk Q x, ⟨x, hx, rfl⟩, rfl⟩⟩, Subtype.ext rfl⟩⟩
  rw [VeroneseFiltration.filtHilbert, (LinearEquiv.ofBijective L_eq hLbij).finrank_eq.symm]; exact hsub

/-- Telescoping bound: `∑_{n=t}^{N} H_F(Q ⊔ span {G}, n) ≤ t * H_F(Q, N)` for `t ≤ N`. -/
lemma sum_filtHilbert_cut_le (VF : VeroneseFiltration k R) {Q : Ideal R} [Q.IsPrime]
    {t : ℕ} {G : R} (hG : G ∈ VF.F t) (hGQ : G ∉ Q) {N : ℕ} (htN : t ≤ N) :
    ∑ n ∈ Finset.Icc t N, VF.filtHilbert (Q ⊔ Ideal.span {G}) n ≤ t * VF.filtHilbert Q N := by
  have hsum : (∑ n ∈ Finset.Icc t N, VF.filtHilbert (Q ⊔ Ideal.span {G}) n) +
        (∑ n ∈ Finset.Icc t N, VF.filtHilbert Q (n - t)) ≤ ∑ n ∈ Finset.Icc t N, VF.filtHilbert Q n := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun n hn => VF.filtHilbert_cut_add_le hG hGQ (Finset.mem_Icc.mp hn).1
  have hshift : ∑ n ∈ Finset.Icc t N, VF.filtHilbert Q (n - t) = ∑ m ∈ Finset.Icc 0 (N - t), VF.filtHilbert Q m := by
    refine Finset.sum_nbij (· - t) (fun n hn => by simp only [Finset.mem_Icc] at hn ⊢; omega)
      (fun a ha b hb hab => by simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at hab; omega)
      (fun m hm => ?_) (fun _ _ => rfl)
    simp only [Finset.mem_coe, Finset.mem_Icc] at hm
    exact ⟨m + t, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨Nat.le_add_left t m, Nat.add_le_of_le_sub htN hm.2⟩),
      Nat.add_sub_cancel m t⟩
  rw [hshift] at hsum
  have hsplit : ∑ n ∈ Finset.Icc t N, VF.filtHilbert Q n + ∑ m ∈ Finset.Ico 0 t, VF.filtHilbert Q m =
      ∑ m ∈ Finset.Icc 0 (N - t), VF.filtHilbert Q m + ∑ m ∈ Finset.Ioc (N - t) N, VF.filtHilbert Q m := by
    have h1 : Finset.Icc 0 N = Finset.Ico 0 t ∪ Finset.Icc t N := by ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
    have h2 : Finset.Icc 0 N = Finset.Icc 0 (N - t) ∪ Finset.Ioc (N - t) N := by ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hs1 := Finset.sum_union (s₁ := Finset.Ico 0 t) (s₂ := Finset.Icc t N) (f := VF.filtHilbert Q)
      (Finset.disjoint_left.mpr fun m a b => by simp only [Finset.mem_Ico, Finset.mem_Icc] at a b; omega)
    have hs2 := Finset.sum_union (s₁ := Finset.Icc 0 (N - t)) (s₂ := Finset.Ioc (N - t) N) (f := VF.filtHilbert Q)
      (Finset.disjoint_left.mpr fun m a b => by simp only [Finset.mem_Icc, Finset.mem_Ioc] at a b; omega)
    rw [← h1] at hs1; rw [← h2] at hs2; linarith
  have htail : ∑ m ∈ Finset.Ioc (N - t) N, VF.filtHilbert Q m ≤ t * VF.filtHilbert Q N :=
    (Finset.sum_le_sum fun m hm => VF.filtHilbert_mono Q (Finset.mem_Ioc.mp hm).2).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul, Nat.card_Ioc, Nat.sub_sub_self htN])
  omega

/-- Elementary power-sum lower bound: `((H - 1)^j - (L₀ - 1)^j) <= j * ∑_{l=L₀}^{H-1} l^{j-1}`. -/
private lemma pow_sub_le_mul_sum_Ico {j L₀ H : ℕ} (hj : 1 ≤ j) (hL : 1 ≤ L₀) (hLH : L₀ ≤ H) :
    ((H - 1 : ℕ) : ℚ) ^ j - ((L₀ - 1 : ℕ) : ℚ) ^ j ≤ (j : ℚ) * ∑ l ∈ Finset.Ico L₀ H, (l : ℚ) ^ (j - 1) := by
  have hstep : ∀ l : ℕ, 1 ≤ l → (l : ℚ) ^ j - ((l - 1 : ℕ) : ℚ) ^ j ≤ (j : ℚ) * (l : ℚ) ^ (j - 1) := fun l hl => by
    have hgeom := geom_sum₂_mul (l : ℚ) ((l - 1 : ℕ) : ℚ) j
    rw [show (l : ℚ) - ((l - 1 : ℕ) : ℚ) = 1 by rw [Nat.cast_sub hl, Nat.cast_one]; ring, mul_one] at hgeom
    rw [← hgeom]
    refine (Finset.sum_le_sum fun r hr => ?_).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    have hrj : r < j := Finset.mem_range.mp hr
    have hle : ((l - 1 : ℕ) : ℚ) ≤ (l : ℚ) := by exact_mod_cast Nat.sub_le l 1
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hle _) (by positivity)).trans_eq
      (by rw [← pow_add, Nat.add_sub_cancel' (by omega)])
  have htele : ∑ l ∈ Finset.Ico L₀ H, ((l : ℚ) ^ j - ((l - 1 : ℕ) : ℚ) ^ j) =
      ((H - 1 : ℕ) : ℚ) ^ j - ((L₀ - 1 : ℕ) : ℚ) ^ j := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hLH
    induction d with
    | zero => simp
    | succ d ih =>
      rw [show L₀ + (d + 1) = (L₀ + d) + 1 by omega, Finset.sum_Ico_succ_top (by omega : L₀ ≤ L₀ + d),
        ih (by omega), show L₀ + d + 1 - 1 = L₀ + d by omega]; ring
  rw [← htele, Finset.mul_sum]
  exact Finset.sum_le_sum fun l hl => hstep l (hL.trans (Finset.mem_Ico.mp hl).1)

/-- Elementary polynomial-sum leading-coefficient comparison. -/
private lemma mul_coeff_le_of_eventually_sum_eval_le {j M L₀ : ℕ} (hj : 1 ≤ j) (hL : 1 ≤ L₀)
    {P Q : Polynomial ℚ} (hPdeg : P.natDegree ≤ j - 1) (hPnn : 0 ≤ P.coeff (j - 1))
    (hQdeg : Q.natDegree ≤ j)
    (hevent : ∀ᶠ H : ℕ in Filter.atTop, (M : ℚ) * ∑ l ∈ Finset.Ico L₀ H, P.eval (l : ℚ) ≤ Q.eval (H : ℚ)) :
    (M : ℚ) * P.coeff (j - 1) ≤ (j : ℚ) * Q.coeff j := by
  let K_err : ℚ := ∑ r ∈ Finset.range (j - 1), |P.coeff r|
  have hK_nn : 0 ≤ K_err := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hP_lb : ∀ l H : ℕ, 1 ≤ l → l ≤ H →
      P.coeff (j - 1) * (l : ℚ) ^ (j - 1) - K_err * (H : ℚ) ^ (j - 2) ≤ P.eval (l : ℚ) := by
    intro l H hl1 hlH
    have hev : P.eval (l : ℚ) = (∑ r ∈ Finset.range (j - 1), P.coeff r * (l : ℚ) ^ r) +
        P.coeff (j - 1) * (l : ℚ) ^ (j - 1) := by
      rw [Polynomial.eval_eq_sum_range' (show P.natDegree < j by omega) (l : ℚ),
        ← Finset.sum_range_succ, Nat.sub_add_cancel hj]
    have hlo : -(K_err * (H : ℚ) ^ (j - 2)) ≤ ∑ r ∈ Finset.range (j - 1), P.coeff r * (l : ℚ) ^ r := by
      rw [neg_le, ← Finset.sum_neg_distrib]
      refine (Finset.sum_le_sum fun r hr => ?_).trans_eq (Finset.sum_mul ..).symm
      have hrj : r < j - 1 := Finset.mem_range.mp hr
      have h1 : -(P.coeff r * (l : ℚ) ^ r) ≤ |P.coeff r| * (l : ℚ) ^ r := by
        have := neg_le_abs (P.coeff r); nlinarith [pow_nonneg (Nat.cast_nonneg l : (0 : ℚ) ≤ l) r]
      have h2 : (l : ℚ) ^ r ≤ (H : ℚ) ^ (j - 2) :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hlH) r).trans
          (pow_le_pow_right₀ (by exact_mod_cast (hl1.trans hlH)) (by omega))
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
    linarith
  let LHS_poly : Polynomial ℚ :=
    Polynomial.C (M : ℚ) * (Polynomial.C (P.coeff (j - 1)) *
      ((Polynomial.X - 1) ^ j - Polynomial.C (((L₀ - 1 : ℕ) : ℚ) ^ j)) -
      Polynomial.C ((j : ℚ) * K_err) * Polynomial.X ^ (j - 1))
  let RHS_poly : Polynomial ℚ := Polynomial.C (j : ℚ) * Q
  have hX1_deg : ((Polynomial.X - 1 : Polynomial ℚ) ^ j).natDegree = j := by
    rw [Polynomial.natDegree_pow, show (Polynomial.X - 1 : Polynomial ℚ) = Polynomial.X - Polynomial.C 1 by simp,
      Polynomial.natDegree_X_sub_C, mul_one]
  have hX1_coeff : ((Polynomial.X - 1 : Polynomial ℚ) ^ j).coeff j = 1 := by
    have hm : (Polynomial.X - 1 : Polynomial ℚ).Monic := by simpa using Polynomial.monic_X_sub_C (1 : ℚ)
    have hlc := (hm.pow j).leadingCoeff
    rwa [Polynomial.leadingCoeff, hX1_deg] at hlc
  have hLHS_deg : LHS_poly.natDegree ≤ j :=
    (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_sub_le _ _).trans (max_le
      ((Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_sub_le _ _).trans (max_le hX1_deg.le (by simp))))
      ((Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_X_pow_le (j - 1)).trans (by omega)))))
  have hLHS_coeff : LHS_poly.coeff j = (M : ℚ) * P.coeff (j - 1) := by
    simp only [LHS_poly, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_C,
      ite_eq_right (by omega : j ≠ 0), sub_zero, hX1_coeff, mul_one, Polynomial.coeff_X_pow,
      ite_eq_right (by omega : j ≠ j - 1), mul_zero]
  have hev_poly : ∀ᶠ H : ℕ in Filter.atTop, LHS_poly.eval (H : ℚ) ≤ RHS_poly.eval (H : ℚ) := by
    filter_upwards [hevent, Filter.eventually_ge_atTop (max L₀ 1)] with H hH hHge
    have hLH : L₀ ≤ H := (le_max_left _ _).trans hHge
    have h1H : 1 ≤ H := (le_max_right _ _).trans hHge
    have hsum_lb : P.coeff (j - 1) * ∑ l ∈ Finset.Ico L₀ H, (l : ℚ) ^ (j - 1) -
        K_err * (H : ℚ) ^ (j - 1) ≤ ∑ l ∈ Finset.Ico L₀ H, P.eval (l : ℚ) := by
      have h1 := Finset.sum_le_sum fun l hl => hP_lb l H (hL.trans (Finset.mem_Ico.mp hl).1)
        (le_of_lt (Finset.mem_Ico.mp hl).2)
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h1
      have hpow_le : ((H - L₀ : ℕ) : ℚ) * (K_err * (H : ℚ) ^ (j - 2)) ≤ K_err * (H : ℚ) ^ (j - 1) := by
        cases j with
        | zero => omega
        | succ j' =>
          cases j' with
          | zero => simp [K_err]
          | succ j'' =>
            calc ((H - L₀ : ℕ) : ℚ) * (K_err * (H : ℚ) ^ j'')
                ≤ (H : ℚ) * (K_err * (H : ℚ) ^ j'') :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le H L₀) (mul_nonneg hK_nn (by positivity))
              _ = K_err * (H : ℚ) ^ (j'' + 1) := by rw [pow_succ']; ring
      linarith
    have hHsub : ((H - 1 : ℕ) : ℚ) = (H : ℚ) - 1 := by rw [Nat.cast_sub h1H, Nat.cast_one]
    have hLHS_ev : LHS_poly.eval (H : ℚ) = (M : ℚ) * (P.coeff (j - 1) * (((H - 1 : ℕ) : ℚ) ^ j -
        ((L₀ - 1 : ℕ) : ℚ) ^ j) - (j : ℚ) * K_err * (H : ℚ) ^ (j - 1)) := by simp [LHS_poly, hHsub]
    rw [hLHS_ev, show RHS_poly.eval (H : ℚ) = (j : ℚ) * Q.eval (H : ℚ) by simp [RHS_poly]]
    have hA : P.coeff (j - 1) * (((H - 1 : ℕ) : ℚ) ^ j - ((L₀ - 1 : ℕ) : ℚ) ^ j) -
        (j : ℚ) * K_err * (H : ℚ) ^ (j - 1) ≤ (j : ℚ) * ∑ l ∈ Finset.Ico L₀ H, P.eval (l : ℚ) := by
      have h1 := mul_le_mul_of_nonneg_left (pow_sub_le_mul_sum_Ico hj hL hLH) hPnn
      have h2 := mul_le_mul_of_nonneg_left hsum_lb (Nat.cast_nonneg j)
      linarith
    have hB := mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg M)
    have hC := mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg j)
    linarith
  have hcmp := Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le hLHS_deg
    ((Polynomial.natDegree_C_mul_le _ _).trans hQdeg) hev_poly
  simpa [hLHS_coeff, RHS_poly] using hcmp

lemma comap_le_iff (VF : VeroneseFiltration k R) {A B : Ideal R} :
    A.comap VF.algHom.toRingHom ≤ B.comap VF.algHom.toRingHom ↔ A ≤ B :=
  ⟨fun h x hx => by obtain ⟨y, rfl⟩ := VF.surj x; exact h hx, fun h _ hy => h hy⟩

lemma comap_injective (VF : VeroneseFiltration k R) :
    Function.Injective (Ideal.comap VF.algHom.toRingHom) := fun _ _ h =>
  le_antisymm ((VF.comap_le_iff).mp h.le) ((VF.comap_le_iff).mp h.ge)

lemma isPrime_of_comap_isPrime (VF : VeroneseFiltration k R) {V : Ideal R}
    (hVp' : (V.comap VF.algHom.toRingHom).IsPrime) : V.IsPrime := by
  refine ⟨fun htop => hVp'.1 (by rw [htop, Ideal.comap_top]), fun {a b} hab => ?_⟩
  obtain ⟨x, rfl⟩ := VF.surj a; obtain ⟨y, rfl⟩ := VF.surj b
  exact hVp'.2 (show VF.algHom (x * y) ∈ V by rw [map_mul]; exact hab)

/-- Bijective minimal-prime correspondence along surjective `VF.algHom`. -/
lemma mem_minimalPrimes_comap_iff (VF : VeroneseFiltration k R) {I V : Ideal R} :
    V.comap VF.algHom.toRingHom ∈ (I.comap VF.algHom.toRingHom).minimalPrimes ↔ V ∈ I.minimalPrimes := by
  constructor
  · rintro ⟨⟨hVp', hIV'⟩, hmin'⟩
    refine ⟨⟨VF.isPrime_of_comap_isPrime hVp', (VF.comap_le_iff).mp hIV'⟩, fun P ⟨hPp, hIP⟩ hPV => ?_⟩
    have : P.IsPrime := hPp
    exact (VF.comap_le_iff).mp (hmin' ⟨Ideal.comap_isPrime VF.algHom.toRingHom P,
      (VF.comap_le_iff).mpr hIP⟩ ((VF.comap_le_iff).mpr hPV))
  · rintro ⟨⟨hVp, hIV⟩, hmin⟩
    have : V.IsPrime := hVp
    refine ⟨⟨Ideal.comap_isPrime VF.algHom.toRingHom V, (VF.comap_le_iff).mpr hIV⟩, fun P' ⟨hPp', hIP'⟩ hPV' => ?_⟩
    have hker : Ideal.comap VF.algHom.toRingHom ⊥ ≤ P' := (Ideal.comap_mono bot_le).trans hIP'
    have hcomap_map : (P'.map VF.algHom.toRingHom).comap VF.algHom.toRingHom = P' := by
      rw [Ideal.comap_map_of_surjective VF.algHom.toRingHom VF.surj, sup_eq_left.mpr hker]
    have hVP := hmin ⟨VF.isPrime_of_comap_isPrime (hcomap_map.symm ▸ hPp'),
      (VF.comap_le_iff).mp (hcomap_map.symm ▸ hIP')⟩ ((VF.comap_le_iff).mp (hcomap_map.symm ▸ hPV'))
    rw [← hcomap_map]; exact (VF.comap_le_iff).mpr hVP

lemma comap_sup_span_singleton (VF : VeroneseFiltration k R) (Q : Ideal R) (g : MvPolynomial VF.τ k) :
    (Q ⊔ Ideal.span {VF.algHom g}).comap VF.algHom.toRingHom = Q.comap VF.algHom.toRingHom ⊔ Ideal.span {g} := by
  ext p; simp only [Ideal.mem_comap, Submodule.mem_sup, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨q, hq, _, ⟨c, rfl⟩, hEq⟩
    obtain ⟨c', rfl⟩ := VF.surj c
    refine ⟨p - g * c', ?_, g * c', ⟨c', rfl⟩, sub_add_cancel _ _⟩
    change VF.algHom (p - g * c') ∈ Q
    rw [map_sub, map_mul, ← (show q + VF.algHom g * VF.algHom c' = VF.algHom p from hEq), add_sub_cancel_right]
    exact hq
  · rintro ⟨q, hq, _, ⟨c, rfl⟩, rfl⟩
    exact ⟨VF.algHom q, hq, VF.algHom (g * c), ⟨VF.algHom c, by rw [map_mul]⟩, (map_add VF.algHom q (g * c)).symm⟩

lemma minimalPrimesFinset_comap_eq (VF : VeroneseFiltration k R) (I : Ideal R) :
    letI : Finite VF.τ := VF.hτ
    letI : IsNoetherianRing R := VF.isNoetherianRing
    (I.comap VF.algHom.toRingHom).minimalPrimesFinset =
      I.minimalPrimesFinset.image (Ideal.comap VF.algHom.toRingHom) := by
  classical
  have : Finite VF.τ := VF.hτ
  have : IsNoetherianRing R := VF.isNoetherianRing
  ext P'; rw [Ideal.mem_minimalPrimesFinset, Finset.mem_image]
  constructor
  · intro hP'
    have hker : Ideal.comap VF.algHom.toRingHom ⊥ ≤ P' := (Ideal.comap_mono bot_le).trans hP'.1.2
    have hcomap_map : (P'.map VF.algHom.toRingHom).comap VF.algHom.toRingHom = P' := by
      rw [Ideal.comap_map_of_surjective VF.algHom.toRingHom VF.surj, sup_eq_left.mpr hker]
    exact ⟨P'.map VF.algHom.toRingHom, Ideal.mem_minimalPrimesFinset.mpr
      ((VF.mem_minimalPrimes_comap_iff).mp (hcomap_map.symm ▸ hP')), hcomap_map⟩
  · rintro ⟨V, hV, rfl⟩; exact (VF.mem_minimalPrimes_comap_iff).mpr (Ideal.mem_minimalPrimesFinset.mp hV)

/-- **Filtered-Degree Principal Cut Inequality (`prefix.md` Eq. (2)):**
For any prime `Q` of `R` with `1 ≤ filtDim VF Q` and `G ∈ F t \ Q`:
1. Every minimal prime `V` of `Q ⊔ span {G}` has `filtDim VF V + 1 = filtDim VF Q`.
2. `∑ V ∈ (Q ⊔ span {G}).minimalPrimesFinset, filtDeg VF V ≤ t * filtDeg VF Q`. -/
theorem filtDeg_cut_sum_le (VF : VeroneseFiltration k R) {Q : Ideal R} [Q.IsPrime]
    (hj : 1 ≤ VF.filtDim Q) {t : ℕ} {G : R} (hG : G ∈ VF.F t) (hGQ : G ∉ Q) :
    letI : IsNoetherianRing R := VF.isNoetherianRing
    (∀ V ∈ (Q ⊔ Ideal.span {G}).minimalPrimesFinset, VF.filtDim V + 1 = VF.filtDim Q) ∧
    ∑ V ∈ (Q ⊔ Ideal.span {G}).minimalPrimesFinset, VF.filtDeg V ≤ (t : ℚ) * VF.filtDeg Q := by
  classical
  have : Finite VF.τ := VF.hτ
  have : IsNoetherianRing R := VF.isNoetherianRing
  set j := VF.filtDim Q
  set I_cut := Q ⊔ Ideal.span {G}
  set Q' := Q.comap VF.algHom.toRingHom
  set I_cut' := I_cut.comap VF.algHom.toRingHom
  have : Q'.IsPrime := Ideal.comap_isPrime VF.algHom.toRingHom Q
  obtain ⟨g_lift, hg_eq⟩ := VF.surj G
  have hgQ' : g_lift ∉ Q' := fun h => hGQ (by rw [← hg_eq]; exact h)
  have hIcut'_eq : I_cut' = Q' ⊔ Ideal.span {g_lift} := by
    dsimp only [I_cut', I_cut, Q']; rw [← hg_eq]; exact VF.comap_sup_span_singleton Q g_lift
  have hdim_drop : ∀ V ∈ I_cut.minimalPrimesFinset, VF.filtDim V + 1 = j := fun V hV =>
    MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hgQ'
      (hIcut'_eq ▸ (VF.mem_minimalPrimes_comap_iff).mpr (Ideal.mem_minimalPrimesFinset.mp hV))
  refine ⟨hdim_drop, ?_⟩
  by_cases hemp : I_cut.minimalPrimesFinset = ∅
  · rw [hemp, Finset.sum_empty]; exact mul_nonneg (Nat.cast_nonneg t) (VF.filtDeg_nonneg Q)
  set S' := I_cut'.minimalPrimesFinset
  have hS'_eq : S' = I_cut.minimalPrimesFinset.image (Ideal.comap VF.algHom.toRingHom) :=
    VF.minimalPrimesFinset_comap_eq I_cut
  have hS'_dim : ∀ V' ∈ S', (MvPolynomial.affineHilbertPolynomial V').natDegree = j - 1 := by
    intro V' hV'; rw [hS'_eq] at hV'; obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hV'
    have h1 : (MvPolynomial.affineHilbertPolynomial (V.comap VF.algHom.toRingHom)).natDegree + 1 = j := hdim_drop V hV
    omega
  obtain ⟨sep, _, hsep_hilb⟩ := MvPolynomial.exists_sum_affineHilbertFunction_le_iInf
    (fun V' : S' => (Ideal.mem_minimalPrimesFinset.mp V'.2).1.1)
    (fun a b hab hle => hab (Subtype.ext (le_antisymm hle
      ((Ideal.mem_minimalPrimesFinset.mp b.2).2 (Ideal.mem_minimalPrimesFinset.mp a.2).1 hle))))
  have hIcut'_le_iInf : I_cut' ≤ ⨅ V' : S', V'.1 := le_iInf fun V' => (Ideal.mem_minimalPrimesFinset.mp V'.2).1.2
  choose T_V hT_V using fun V' : S' => MvPolynomial.exists_eval_affineHilbertPolynomial V'.1
  let L₀ : ℕ := max 1 (max (t / VF.M + 1) (Finset.univ.sup fun V' : S' => T_V V' + (sep V').totalDegree))
  have hL₀_1 : 1 ≤ L₀ := le_max_left _ _
  have hL₀_t : t ≤ VF.M * L₀ :=
    (le_of_lt (Nat.lt_mul_div_succ t VF.hM)).trans (Nat.mul_le_mul_left VF.M ((le_max_left _ _).trans (le_max_right _ _)))
  let P_sum : Polynomial ℚ :=
    ∑ V' : S', Polynomial.taylor (-((sep V').totalDegree : ℚ)) (MvPolynomial.affineHilbertPolynomial V'.1)
  have hP_deg : P_sum.natDegree ≤ j - 1 :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun V' _ =>
      (Polynomial.natDegree_taylor _ _).trans_le (hS'_dim V'.1 V'.2).le
  have hP_coeff : P_sum.coeff (j - 1) = ∑ V' : S', (MvPolynomial.affineHilbertPolynomial V'.1).coeff (j - 1) := by
    simp only [P_sum, Polynomial.finsetSum_coeff]
    exact Finset.sum_congr rfl fun V' _ => Polynomial.coeff_taylor_of_natDegree_le _ (hS'_dim V'.1 V'.2).le
  have hP_nn : 0 ≤ P_sum.coeff (j - 1) := by
    rw [hP_coeff]; refine Finset.sum_nonneg fun V' _ => ?_
    have haff := MvPolynomial.affineDegree_nonneg V'.1
    rw [MvPolynomial.affineDegree, Polynomial.leadingCoeff, hS'_dim V'.1 V'.2] at haff
    exact nonneg_of_mul_nonneg_right haff (by positivity)
  have hP_le_Icut : ∀ l ≥ L₀, P_sum.eval (l : ℚ) ≤ (MvPolynomial.affineHilbertFunction I_cut' l : ℚ) := by
    intro l hl
    have hge_all : ∀ V' : S', T_V V' + (sep V').totalDegree ≤ l := fun V' =>
      ((Finset.le_sup (f := fun U : S' => T_V U + (sep U).totalDegree) (Finset.mem_univ V')).trans
        ((le_max_right _ _).trans (le_max_right _ _))).trans hl
    have hPev : P_sum.eval (l : ℚ) = ∑ V' : S', (MvPolynomial.affineHilbertFunction V'.1 (l - (sep V').totalDegree) : ℚ) := by
      change Polynomial.evalRingHom (l : ℚ) P_sum = _; rw [map_sum]
      refine Finset.sum_congr rfl fun V' _ => ?_
      change (Polynomial.taylor _ _).eval (l : ℚ) = _; rw [Polynomial.taylor_eval]
      have hge := hge_all V'
      rw [show (l : ℚ) + -((sep V').totalDegree : ℚ) = ((l - (sep V').totalDegree : ℕ) : ℚ) by
        rw [Nat.cast_sub (by omega)]; ring, hT_V V' _ (by omega)]
    rw [hPev]
    exact_mod_cast (hsep_hilb l fun V' => (Nat.le_add_left _ _).trans (hge_all V')).trans
      (MvPolynomial.affineHilbertFunction_anti hIcut'_le_iInf l)
  let Q_rhs : Polynomial ℚ :=
    Polynomial.C (t : ℚ) * Polynomial.taylor (VF.c_pad : ℚ) (MvPolynomial.affineHilbertPolynomial Q')
  have hQ_deg : Q_rhs.natDegree ≤ j :=
    (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_taylor _ _).trans_le le_rfl)
  have hQ_coeff : Q_rhs.coeff j = (t : ℚ) * (MvPolynomial.affineHilbertPolynomial Q').coeff j :=
    (Polynomial.coeff_C_mul _).trans (congrArg _ (Polynomial.coeff_taylor_of_natDegree_le _ (show (MvPolynomial.affineHilbertPolynomial Q').natDegree ≤ j from le_rfl)))
  obtain ⟨T_Q, hT_Q⟩ := MvPolynomial.exists_eval_affineHilbertPolynomial Q'
  have hevent : ∀ᶠ H : ℕ in Filter.atTop, (VF.M : ℚ) * ∑ l ∈ Finset.Ico L₀ H, P_sum.eval (l : ℚ) ≤ Q_rhs.eval (H : ℚ) := by
    rw [Filter.eventually_atTop]; refine ⟨max L₀ T_Q, fun H hH => ?_⟩
    have hLH : L₀ ≤ H := (le_max_left _ _).trans hH
    have hTQ : T_Q ≤ H := (le_max_right _ _).trans hH
    have hblocks : VF.M * ∑ l ∈ Finset.Ico L₀ H, MvPolynomial.affineHilbertFunction I_cut' l ≤
        ∑ n ∈ Finset.Icc t (VF.M * H), VF.filtHilbert I_cut n := by
      have hmap : (Finset.Ico L₀ H ×ˢ Finset.range VF.M).image (fun p => VF.M * p.1 + p.2) ⊆ Finset.Icc t (VF.M * H) := by
        rintro _ hn; obtain ⟨⟨l, r⟩, hlr, rfl⟩ := Finset.mem_image.mp hn
        obtain ⟨hl, hr⟩ := Finset.mem_product.mp hlr
        have htop : VF.M * l + VF.M ≤ VF.M * H := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left VF.M (Finset.mem_Ico.mp hl).2
        have hrM := Finset.mem_range.mp hr
        exact Finset.mem_Icc.mpr ⟨hL₀_t.trans (Nat.le_add_right_of_le (Nat.mul_le_mul_left VF.M (Finset.mem_Ico.mp hl).1)),
          (le_of_lt (show VF.M * l + r < VF.M * l + VF.M by omega)).trans htop⟩
      have hinj : Set.InjOn (fun p : ℕ × ℕ => VF.M * p.1 + p.2) ((Finset.Ico L₀ H ×ˢ Finset.range VF.M : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
        rintro ⟨l₁, r₁⟩ h1 ⟨l₂, r₂⟩ h2 heq
        have hr1 := Finset.mem_range.mp (Finset.mem_product.mp h1).2
        have hr2 := Finset.mem_range.mp (Finset.mem_product.mp h2).2
        have hq := congrArg (· / VF.M) heq; have hrem := congrArg (· % VF.M) heq
        simp only [Nat.mul_add_div VF.hM, Nat.div_eq_of_lt hr1, Nat.div_eq_of_lt hr2, add_zero,
          Nat.mul_add_mod, Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2] at hq hrem
        exact Prod.ext hq hrem
      calc VF.M * ∑ l ∈ Finset.Ico L₀ H, MvPolynomial.affineHilbertFunction I_cut' l
          = ∑ p ∈ Finset.Ico L₀ H ×ˢ Finset.range VF.M, MvPolynomial.affineHilbertFunction I_cut' p.1 := by
            rw [Finset.sum_product, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by simp
        _ ≤ ∑ p ∈ Finset.Ico L₀ H ×ˢ Finset.range VF.M, VF.filtHilbert I_cut (VF.M * p.1 + p.2) :=
            Finset.sum_le_sum fun ⟨l, r⟩ hlr => by
              have hlb := VF.affineHilbertFunction_div_le_filtHilbert I_cut (VF.M * l + r)
              rwa [Nat.mul_add_div VF.hM, Nat.div_eq_of_lt (Finset.mem_range.mp (Finset.mem_product.mp hlr).2), add_zero] at hlb
        _ = ∑ n ∈ (Finset.Ico L₀ H ×ˢ Finset.range VF.M).image (fun p => VF.M * p.1 + p.2), VF.filtHilbert I_cut n :=
            (Finset.sum_image hinj).symm
        _ ≤ ∑ n ∈ Finset.Icc t (VF.M * H), VF.filtHilbert I_cut n := Finset.sum_le_sum_of_subset hmap
    have htele := VF.sum_filtHilbert_cut_le hG hGQ (hL₀_t.trans (Nat.mul_le_mul_left VF.M hLH))
    have hup := VF.filtHilbert_le_affineHilbertFunction_add Q (VF.M * H)
    rw [Nat.mul_div_right H VF.hM] at hup
    have hQev : Q_rhs.eval (H : ℚ) = (t : ℚ) * (MvPolynomial.affineHilbertFunction Q' (H + VF.c_pad) : ℚ) := by
      simp only [Q_rhs, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.taylor_eval]
      rw [show (H : ℚ) + (VF.c_pad : ℚ) = ((H + VF.c_pad : ℕ) : ℚ) by push_cast; ring, hT_Q (H + VF.c_pad) (by omega)]
    rw [hQev]
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l hl => hP_le_Icut l (Finset.mem_Ico.mp hl).1)
      (Nat.cast_nonneg _)).trans (by exact_mod_cast hblocks.trans (htele.trans (Nat.mul_le_mul_left t hup)))
  have hcmp := mul_coeff_le_of_eventually_sum_eval_le hj hL₀_1 hP_deg hP_nn hQ_deg hevent
  rw [hP_coeff, hQ_coeff] at hcmp
  have hsum_V : ∑ V ∈ I_cut.minimalPrimesFinset, VF.filtDeg V =
      (((j - 1).factorial : ℚ) / (VF.M : ℚ) ^ (j - 1)) * ∑ V' : S', (MvPolynomial.affineHilbertPolynomial V'.1).coeff (j - 1) := by
    rw [Finset.mul_sum, Finset.sum_coe_sort S' (fun V' => (((j - 1).factorial : ℚ) / (VF.M : ℚ) ^ (j - 1)) *
      (MvPolynomial.affineHilbertPolynomial V').coeff (j - 1)), hS'_eq,
      Finset.sum_image (fun _ _ _ _ h => VF.comap_injective h)]
    refine Finset.sum_congr rfl fun V hV => ?_
    have hVd : VF.filtDim V = j - 1 := by have := hdim_drop V hV; omega
    dsimp only [filtDeg]; rw [hVd, MvPolynomial.affineDegree, Polynomial.leadingCoeff,
      show (MvPolynomial.affineHilbertPolynomial (V.comap VF.algHom.toRingHom)).natDegree = j - 1 from hVd]; ring
  have hQ_filt : VF.filtDeg Q = ((j.factorial : ℚ) / (VF.M : ℚ) ^ j) * (MvPolynomial.affineHilbertPolynomial Q').coeff j := by
    dsimp only [filtDeg]; rw [MvPolynomial.affineDegree, Polynomial.leadingCoeff,
      show (MvPolynomial.affineHilbertPolynomial Q').natDegree = j from rfl]; ring
  rw [hsum_V, hQ_filt]
  have hfac : (j.factorial : ℚ) = (j : ℚ) * ((j - 1).factorial : ℚ) := by
    cases hje : j with | zero => rw [hje] at hj; omega | succ j' => simp [Nat.factorial_succ, Nat.cast_mul]
  have hMpow : (VF.M : ℚ) ^ j = (VF.M : ℚ) * (VF.M : ℚ) ^ (j - 1) := by
    cases hje : j with | zero => rw [hje] at hj; omega | succ j' => rw [pow_succ', Nat.add_sub_cancel]
  have hMpos : (VF.M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt VF.hM)
  have hmul := mul_le_mul_of_nonneg_left hcmp (by positivity : (0 : ℚ) ≤ ((j - 1).factorial : ℚ) / (VF.M : ℚ) ^ j)
  calc (((j - 1).factorial : ℚ) / (VF.M : ℚ) ^ (j - 1)) * ∑ V' : S', (MvPolynomial.affineHilbertPolynomial V'.1).coeff (j - 1)
      = (((j - 1).factorial : ℚ) / (VF.M : ℚ) ^ j) * ((VF.M : ℚ) * ∑ V' : S', (MvPolynomial.affineHilbertPolynomial V'.1).coeff (j - 1)) := by
        rw [hMpow]; field_simp [hMpos]
    _ ≤ (((j - 1).factorial : ℚ) / (VF.M : ℚ) ^ j) * ((j : ℚ) * ((t : ℚ) * (MvPolynomial.affineHilbertPolynomial Q').coeff j)) := hmul
    _ = (t : ℚ) * (((j.factorial : ℚ) / (VF.M : ℚ) ^ j) * (MvPolynomial.affineHilbertPolynomial Q').coeff j) := by rw [hfac]; ring

/-- Dimension-zero prime ideals of `R` are maximal and satisfy `1 ≤ filtDeg VF Q`. -/
lemma isMaximal_and_one_le_filtDeg_of_dim_zero (VF : VeroneseFiltration k R)
    {Q : Ideal R} [Q.IsPrime] (h0 : VF.filtDim Q = 0) :
    Q.IsMaximal ∧ 1 ≤ VF.filtDeg Q := by
  have : Finite VF.τ := VF.hτ
  set Q' := Q.comap VF.algHom.toRingHom
  have : Module.Finite k (MvPolynomial VF.τ k ⧸ Q') :=
    (MvPolynomial.natDegree_affineHilbertPolynomial_eq_zero_iff (I := Q')).mp h0
  let e : (MvPolynomial VF.τ k ⧸ Q') →ₐ[k] (R ⧸ Q) := Ideal.quotientMapₐ Q VF.algHom le_rfl
  have : Module.Finite k (R ⧸ Q) := Module.Finite.of_surjective e.toLinearMap fun y => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y; obtain ⟨p, rfl⟩ := VF.surj r; exact ⟨Ideal.Quotient.mk Q' p, rfl⟩
  have : IsDomain (R ⧸ Q) := Ideal.Quotient.isDomain Q
  have hfield : IsField (R ⧸ Q) :=
    ⟨exists_pair_ne (R ⧸ Q), mul_comm, fun {a} ha =>
      LinearMap.injective_iff_surjective.mp (fun x y hxy => mul_left_cancel₀ ha hxy : Function.Injective (LinearMap.mulLeft k a)) 1⟩
  have hQ'_ne : Q' ≠ ⊤ := fun htop =>
    (Ideal.IsPrime.ne_top inferInstance) (top_le_iff.mp ((VF.comap_le_iff (A := ⊤) (B := Q)).mp
      (by rw [Ideal.comap_top]; exact le_of_eq htop.symm)))
  have : Nontrivial (MvPolynomial VF.τ k ⧸ Q') := Ideal.Quotient.nontrivial_iff.mpr hQ'_ne
  have hdeg : VF.filtDeg Q = (Module.finrank k (MvPolynomial VF.τ k ⧸ Q') : ℚ) := by
    dsimp only [filtDeg]; rw [h0, pow_zero, div_one, MvPolynomial.affineDegree_eq_finrank Q']
  exact ⟨(Ideal.Quotient.maximal_ideal_iff_isField_quotient Q).mpr hfield, hdeg ▸ (by exact_mod_cast (Module.finrank_pos (R := k) (M := MvPolynomial VF.τ k ⧸ Q')))⟩

end VeroneseFiltration

end VeroneseFiltration

/-! ### Section 3: General Filtered-Domain Prefix Lemma & Separation Dischargers -/

section FilteredPrefix

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]

/-- Localization-based point separation: if `sep ⊆ ⋃_{t ≤ L} F t` and every `r ∈ R` admits a
denominator `s ∈ Algebra.adjoin k sep` with `s ∉ Q` and `s * r ∈ Algebra.adjoin k sep`, then on
any positive-dimensional prime `Q` some `x - ev x` (`x ∈ sep`) cuts `Q` properly. -/
theorem exists_sep_cut_of_adjoin_localization (VF : VeroneseFiltration k R) {L : ℚ}
    {sep : Set R} (hsep_cost : ∀ x ∈ sep, ∃ t : ℕ, (t : ℚ) ≤ L ∧ x ∈ VF.F t)
    {Q : Ideal R} [Q.IsPrime] (hdim : 1 ≤ VF.filtDim Q)
    (hloc : ∀ r : R, ∃ s ∈ Algebra.adjoin k sep, s ∉ Q ∧ s * r ∈ Algebra.adjoin k sep)
    (ev : R →ₐ[k] k) :
    ∃ t : ℕ, (t : ℚ) ≤ L ∧ ∃ g ∈ VF.F t, g ∉ Q ∧ ev g = 0 := by
  by_contra hnone; push Not at hnone
  have hsep_mem : ∀ x ∈ sep, x - algebraMap k R (ev x) ∈ Q := by
    intro x hx; obtain ⟨t, htL, hxt⟩ := hsep_cost x hx
    have hg_mem : x - algebraMap k R (ev x) ∈ VF.F t :=
      (VF.F t).sub_mem hxt (by rw [Algebra.algebraMap_eq_smul_one]; exact (VF.F t).smul_mem _ (VF.mono (Nat.zero_le t) VF.one_mem))
    by_contra hnotQ; exact (hnone t htL _ hg_mem hnotQ) (by simp)
  have hadj_scalar : ∀ y ∈ Algebra.adjoin k sep, ∃ c : k, Ideal.Quotient.mk Q y = algebraMap k (R ⧸ Q) c := fun y hy =>
    Algebra.adjoin_induction
      (fun x hx => ⟨ev x, sub_eq_zero.mp (by change Ideal.Quotient.mk Q x - Ideal.Quotient.mk Q (algebraMap k R (ev x)) = 0; rw [← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (hsep_mem x hx))⟩)
      (fun c => ⟨c, rfl⟩)
      (fun _ _ _ _ ⟨c₁, h1⟩ ⟨c₂, h2⟩ => ⟨c₁ + c₂, by rw [map_add, map_add, h1, h2]⟩)
      (fun _ _ _ _ ⟨c₁, h1⟩ ⟨c₂, h2⟩ => ⟨c₁ * c₂, by rw [map_mul, map_mul, h1, h2]⟩) hy
  have hsurj_alg : Function.Surjective (algebraMap k (R ⧸ Q)) := fun z => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨s, hs_adj, hsQ, hsr_adj⟩ := hloc r
    obtain ⟨c_s, hcs⟩ := hadj_scalar s hs_adj
    obtain ⟨c_sr, hcsr⟩ := hadj_scalar (s * r) hsr_adj
    have hcs_ne : c_s ≠ 0 := fun h0 => hsQ (Ideal.Quotient.eq_zero_iff_mem.mp (by rwa [h0, map_zero] at hcs))
    have : IsDomain (R ⧸ Q) := Ideal.Quotient.isDomain Q
    refine ⟨c_s⁻¹ * c_sr, mul_left_cancel₀ (a := algebraMap k (R ⧸ Q) c_s)
      (by rw [← hcs]; exact mt Ideal.Quotient.eq_zero_iff_mem.mp hsQ) ?_⟩
    rw [← map_mul, ← mul_assoc, mul_inv_cancel₀ hcs_ne, one_mul, ← hcs, ← map_mul, hcsr]
  have : Finite VF.τ := VF.hτ
  have : Module.Finite k (R ⧸ Q) := Module.Finite.of_surjective (Algebra.linearMap k (R ⧸ Q)) hsurj_alg
  let Q' := Q.comap VF.algHom.toRingHom
  have : Module.Finite k (MvPolynomial VF.τ k ⧸ Q') :=
    Module.Finite.of_injective (Ideal.quotientMapₐ Q VF.algHom le_rfl).toLinearMap Ideal.quotientMap_injective
  have h0 : VF.filtDim Q = 0 := (MvPolynomial.natDegree_affineHilbertPolynomial_eq_zero_iff (I := Q')).mpr inferInstance
  omega

/-- Direct specialization when `Algebra.adjoin k sep = ⊤` (algebra generators of `R` lie in `F (≤ L)`). -/
theorem exists_sep_cut_of_adjoin_eq_top (VF : VeroneseFiltration k R) {L : ℚ}
    {sep : Set R} (hsep_cost : ∀ x ∈ sep, ∃ t : ℕ, (t : ℚ) ≤ L ∧ x ∈ VF.F t)
    (hadj : Algebra.adjoin k sep = ⊤)
    {Q : Ideal R} [Q.IsPrime] (hdim : 1 ≤ VF.filtDim Q)
    (ev : R →ₐ[k] k) :
    ∃ t : ℕ, (t : ℚ) ≤ L ∧ ∃ g ∈ VF.F t, g ∉ Q ∧ ev g = 0 :=
  exists_sep_cut_of_adjoin_localization VF hsep_cost hdim
    (fun _ => ⟨1, one_mem _, fun h1 => (Ideal.IsPrime.ne_top inferInstance) (Ideal.eq_top_of_isUnit_mem Q h1 isUnit_one),
      by rw [one_mul, hadj]; trivial⟩) ev

/-- **General Filtered-Domain Prefix Lemma on a Prime `Q` (`prefix.md` lines 61-69).** -/
theorem filtered_prefix_bound_on_prime [DecidableEq k] {ι α : Type*} [DecidableEq ι]
    (VF : VeroneseFiltration k R)
    {J : Finset ι} {site word : ι → k} (hsite : Set.InjOn site (J : Set ι))
    {d A : ℕ} (hdA : d < A)
    {S : Finset α} {ev : α → (R →ₐ[k] k)} {poly : α → Polynomial k}
    (hinj : Set.InjOn poly (S : Set α))
    (hdeg : ∀ a ∈ S, (poly a).natDegree ≤ d)
    (hhits : ∀ a ∈ S, A ≤ (J.filter fun x => (poly a).eval (site x) = word x).card)
    {D : ℕ → ℕ} {den : ℕ → R} {num : ℕ → ℕ → R}
    (hden_mem : ∀ s ≤ d, den s ∈ VF.F (D s))
    (hnum_mem : ∀ s ≤ d, ∀ r, d - s ≤ r → r ≤ d → num s r ∈ VF.F (D s))
    (hden_ne : ∀ s ≤ d, ∀ a ∈ S, ev a (den s) ≠ 0)
    (hclear : ∀ s ≤ d, ∀ r, d - s ≤ r → r ≤ d → ∀ a ∈ S,
      ev a (den s) * (poly a).coeff r = ev a (num s r))
    {L : ℚ} (hL0 : 0 ≤ L)
    (hL_slice : ∀ m ≤ d, ((J.card - m : ℕ) : ℚ) / ((A - m : ℕ) : ℚ) * (D (d - m) : ℚ) ≤ L)
    {Q₀ : Ideal R} [Q₀.IsPrime]
    (hQ₀_sub : ∀ a ∈ S, Q₀ ≤ RingHom.ker (ev a).toRingHom)
    (hsep : ∀ P : Ideal R, P.IsPrime → Q₀ ≤ P → 1 ≤ VF.filtDim P →
      ∀ a ∈ S, P ≤ RingHom.ker (ev a).toRingHom →
        ∃ t : ℕ, (t : ℚ) ≤ L ∧ ∃ g ∈ VF.F t, g ∉ P ∧ ev a g = 0) :
    (S.card : ℚ) ≤ VF.filtDeg Q₀ * L ^ VF.filtDim Q₀ := by
  classical
  have : IsNoetherianRing R := VF.isNoetherianRing
  have hind : ∀ j : ℕ, ∀ (Q : Ideal R), Q.IsPrime → Q₀ ≤ Q → VF.filtDim Q = j →
      ∀ T : Finset α, T ⊆ S → (∀ a ∈ T, Q ≤ RingHom.ker (ev a).toRingHom) →
        (T.card : ℚ) ≤ VF.filtDeg Q * L ^ j := by
    intro j; induction j with
    | zero =>
      intro Q hQp _ hQ0 T hTS hQT
      have : Q.IsPrime := hQp
      obtain ⟨hmax, hdeg1⟩ := VF.isMaximal_and_one_le_filtDeg_of_dim_zero hQ0
      have hcard1 : T.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
        have hker_eq : ∀ c ∈ T, RingHom.ker (ev c).toRingHom = Q := fun c hc =>
          (hmax.eq_of_le (fun ht => by have h1 : ev c 1 = 0 := RingHom.mem_ker.mp (ht.symm ▸ Submodule.mem_top); simp at h1) (hQT c hc)).symm
        have hev_eq : ∀ r : R, ev a r = ev b r := fun r => by
          have hmem : r - algebraMap k R (ev a r) ∈ RingHom.ker (ev a).toRingHom := by
            change ev a (r - algebraMap k R (ev a r)) = 0
            simp
          rw [hker_eq a ha, ← hker_eq b hb] at hmem
          have hb0 : ev b (r - algebraMap k R (ev a r)) = 0 := hmem
          simp only [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at hb0
          exact (sub_eq_zero.mp hb0).symm
        exact hinj (hTS ha) (hTS hb) (by
          ext r; by_cases hrd : r ≤ d
          · have ha_cl := hclear d le_rfl r (by omega) hrd a (hTS ha)
            have hb_cl := hclear d le_rfl r (by omega) hrd b (hTS hb)
            rw [← hev_eq (den d), ← hev_eq (num d r)] at hb_cl
            exact mul_left_cancel₀ (hden_ne d le_rfl a (hTS ha)) (ha_cl.trans hb_cl.symm)
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg a (hTS ha)) (by omega)),
              Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg b (hTS hb)) (by omega))])
      rw [pow_zero, mul_one]; exact (Nat.cast_le.mpr hcard1).trans (by simpa using hdeg1)
    | succ j ih =>
      intro Q hQp hQ₀Q hQj T hTS hQT
      have : Q.IsPrime := hQp
      by_cases hemp : T = ∅
      · rw [hemp, Finset.card_empty, Nat.cast_zero]; exact mul_nonneg (VF.filtDeg_nonneg Q) (pow_nonneg hL0 _)
      by_cases hcard1 : T.card = 1
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard1
        obtain ⟨t, htL, G, hGF, hGQ, hGev⟩ :=
          hsep Q hQp hQ₀Q (by omega) a (hTS (Finset.mem_singleton_self a)) (hQT a (Finset.mem_singleton_self a))
        have : (RingHom.ker (ev a).toRingHom).IsPrime := RingHom.ker_isPrime (ev a).toRingHom
        obtain ⟨V, hVmin, hVker⟩ := Ideal.exists_minimalPrimes_le
          (sup_le (hQT a (Finset.mem_singleton_self a)) ((Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr hGev)))
        have hVfin : V ∈ (Q ⊔ Ideal.span {G}).minimalPrimesFinset := Ideal.mem_minimalPrimesFinset.mpr hVmin
        obtain ⟨hdims, hcut_deg⟩ := VF.filtDeg_cut_sum_le (by omega) hGF hGQ
        have hIH := ih V hVmin.1.1 (hQ₀Q.trans (le_sup_left.trans hVmin.1.2)) (by have := hdims V hVfin; omega)
          {a} hTS (fun b hb => by rw [Finset.mem_singleton.mp hb]; exact hVker)
        calc (({a} : Finset α).card : ℚ) ≤ VF.filtDeg V * L ^ j := hIH
          _ ≤ (∑ U ∈ (Q ⊔ Ideal.span {G}).minimalPrimesFinset, VF.filtDeg U) * L ^ j :=
              mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun U _ => VF.filtDeg_nonneg U) hVfin) (pow_nonneg hL0 j)
          _ ≤ ((t : ℚ) * VF.filtDeg Q) * L ^ j := mul_le_mul_of_nonneg_right hcut_deg (pow_nonneg hL0 j)
          _ ≤ (L * VF.filtDeg Q) * L ^ j :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htL (VF.filtDeg_nonneg Q)) (pow_nonneg hL0 j)
          _ = VF.filtDeg Q * L ^ (j + 1) := by rw [pow_succ']; ring
      · have hcard2 : 1 < T.card := by have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hemp); omega
        obtain ⟨a₁, ha₁, a₂, ha₂, hne⟩ := Finset.one_lt_card.mp hcard2
        have htwo : ∃ b₁ ∈ T, ∃ b₂ ∈ T, poly b₁ ≠ poly b₂ := ⟨a₁, ha₁, a₂, ha₂, fun hp => hne (hinj (hTS ha₁) (hTS ha₂) hp)⟩
        obtain ⟨x, _, hcap, a_miss, ha_missT, hmiss_ne⟩ :=
          exists_proper_site_capture hsite hdA (fun a ha => hdeg a (hTS ha)) (fun a ha => hhits a (hTS ha)) htwo
        set M := commonHits J site word poly T; set m := M.card; set s := d - m
        have hmd : m ≤ d := commonHits_card_le hsite (fun a ha => hdeg a (hTS ha)) htwo
        have hsd : s ≤ d := Nat.sub_le d m
        let G_x : R := (∑ r ∈ Finset.Ico m (d + 1), lagrangeCoeff M site x r • num s r) + lagrangeConst M site word x • den s
        have hGx_mem : G_x ∈ VF.F (D s) :=
          (VF.F (D s)).add_mem (Submodule.sum_mem _ fun r hr => (VF.F (D s)).smul_mem _
            (hnum_mem s hsd r (by have := (Finset.mem_Ico.mp hr).1; omega) (by have := (Finset.mem_Ico.mp hr).2; omega)))
            ((VF.F (D s)).smul_mem _ (hden_mem s hsd))
        have hGx_eval : ∀ a ∈ T, ev a G_x = ev a (den s) * ((poly a).eval (site x) - word x) := fun a ha => by
          rw [eval_sub_word_eq_lagrange_prefix (hsite.mono (Finset.coe_subset.mpr (commonHits_subset ..)))
            (hdeg a (hTS ha)) hmd (fun y hy => (mem_commonHits.mp hy).2 a ha) x]
          have hsum_eq : ∑ r ∈ Finset.Ico m (d + 1), lagrangeCoeff M site x r * ev a (num s r) =
              ev a (den s) * ∑ r ∈ Finset.Ico m (d + 1), lagrangeCoeff M site x r * (poly a).coeff r := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr => ?_
            have hr1 := (Finset.mem_Ico.mp hr).1; have hr2 := (Finset.mem_Ico.mp hr).2
            rw [← hclear s hsd r (by omega) (by omega) a (hTS ha)]; ring
          simp only [G_x, map_add, map_sum, map_smul, smul_eq_mul]; rw [hsum_eq]; ring
        have hGx_notQ : G_x ∉ Q := fun hmem => by
          have h0 : ev a_miss G_x = 0 := RingHom.mem_ker.mp (hQT a_miss ha_missT hmem)
          rw [hGx_eval a_miss ha_missT] at h0
          rcases mul_eq_zero.mp h0 with hd0 | hp0
          · exact hden_ne s hsd a_miss (hTS ha_missT) hd0
          · exact hmiss_ne (sub_eq_zero.mp hp0)
        set Tx := T.filter fun a => (poly a).eval (site x) = word x
        obtain ⟨hdims, hcut_deg⟩ := VF.filtDeg_cut_sum_le (by omega) hGx_mem hGx_notQ
        have hTx_cover : Tx ⊆ (Q ⊔ Ideal.span {G_x}).minimalPrimesFinset.biUnion
            (fun V => Tx.filter fun a => V ≤ RingHom.ker (ev a).toRingHom) := fun a ha => by
          obtain ⟨haT, hax⟩ := Finset.mem_filter.mp ha
          have : (RingHom.ker (ev a).toRingHom).IsPrime := RingHom.ker_isPrime (ev a).toRingHom
          obtain ⟨V, hVmin, hVker⟩ := Ideal.exists_minimalPrimes_le (sup_le (hQT a haT)
            ((Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr (show ev a G_x = 0 by rw [hGx_eval a haT, hax, sub_self, mul_zero]))))
          exact Finset.mem_biUnion.mpr ⟨V, Ideal.mem_minimalPrimesFinset.mpr hVmin, Finset.mem_filter.mpr ⟨ha, hVker⟩⟩
        have hTx_card : (Tx.card : ℚ) ≤ (D s : ℚ) * VF.filtDeg Q * L ^ j := by
          have h1 : Tx.card ≤ ∑ V ∈ (Q ⊔ Ideal.span {G_x}).minimalPrimesFinset,
              (Tx.filter fun a => V ≤ RingHom.ker (ev a).toRingHom).card :=
            (Finset.card_le_card hTx_cover).trans Finset.card_biUnion_le
          calc (Tx.card : ℚ) ≤ ∑ V ∈ (Q ⊔ Ideal.span {G_x}).minimalPrimesFinset,
                ((Tx.filter fun a => V ≤ RingHom.ker (ev a).toRingHom).card : ℚ) := by exact_mod_cast h1
            _ ≤ ∑ V ∈ (Q ⊔ Ideal.span {G_x}).minimalPrimesFinset, VF.filtDeg V * L ^ j :=
                Finset.sum_le_sum fun V hV => by
                  have hVmin := Ideal.mem_minimalPrimesFinset.mp hV
                  exact ih V hVmin.1.1 (hQ₀Q.trans (le_sup_left.trans hVmin.1.2)) (by have := hdims V hV; omega) _
                    ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hTS))
                    (fun _ ha => (Finset.mem_filter.mp ha).2)
            _ = (∑ V ∈ (Q ⊔ Ideal.span {G_x}).minimalPrimesFinset, VF.filtDeg V) * L ^ j := by rw [Finset.sum_mul]
            _ ≤ ((D s : ℚ) * VF.filtDeg Q) * L ^ j := mul_le_mul_of_nonneg_right hcut_deg (pow_nonneg hL0 j)
            _ = (D s : ℚ) * VF.filtDeg Q * L ^ j := by ring
        have hT_le_Tx : (T.card : ℚ) ≤ (((J.card - m : ℕ) : ℚ) / ((A - m : ℕ) : ℚ)) * (Tx.card : ℚ) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast (show 0 < A - m by omega) : (0 : ℚ) < ((A - m : ℕ) : ℚ))]
          have hcapQ : ((A - m : ℕ) : ℚ) * (T.card : ℚ) ≤ ((J.card - m : ℕ) : ℚ) * (Tx.card : ℚ) := by exact_mod_cast hcap
          linarith
        calc (T.card : ℚ) ≤ (((J.card - m : ℕ) : ℚ) / ((A - m : ℕ) : ℚ)) * ((D s : ℚ) * VF.filtDeg Q * L ^ j) :=
              hT_le_Tx.trans (mul_le_mul_of_nonneg_left hTx_card (by positivity))
          _ = ((((J.card - m : ℕ) : ℚ) / ((A - m : ℕ) : ℚ)) * (D (d - m) : ℚ)) * (VF.filtDeg Q * L ^ j) := by ring
          _ ≤ L * (VF.filtDeg Q * L ^ j) := mul_le_mul_of_nonneg_right (hL_slice m hmd)
              (mul_nonneg (VF.filtDeg_nonneg Q) (pow_nonneg hL0 j))
          _ = VF.filtDeg Q * L ^ (j + 1) := by rw [pow_succ']; ring
  exact hind (VF.filtDim Q₀) Q₀ inferInstance le_rfl rfl S Finset.Subset.rfl hQ₀_sub

/-- Summing `filtered_prefix_bound_on_prime` over any finite covering family of prime ideals `Ps`. -/
theorem filtered_prefix_bound_prime_family [DecidableEq k] {ι α : Type*} [DecidableEq ι]
    (VF : VeroneseFiltration k R)
    {J : Finset ι} {site word : ι → k} (hsite : Set.InjOn site (J : Set ι))
    {d A : ℕ} (hdA : d < A)
    {S : Finset α} {ev : α → (R →ₐ[k] k)} {poly : α → Polynomial k}
    (hinj : Set.InjOn poly (S : Set α))
    (hdeg : ∀ a ∈ S, (poly a).natDegree ≤ d)
    (hhits : ∀ a ∈ S, A ≤ (J.filter fun x => (poly a).eval (site x) = word x).card)
    {D : ℕ → ℕ} {den : ℕ → R} {num : ℕ → ℕ → R}
    (hden_mem : ∀ s ≤ d, den s ∈ VF.F (D s))
    (hnum_mem : ∀ s ≤ d, ∀ r, d - s ≤ r → r ≤ d → num s r ∈ VF.F (D s))
    (hden_ne : ∀ s ≤ d, ∀ a ∈ S, ev a (den s) ≠ 0)
    (hclear : ∀ s ≤ d, ∀ r, d - s ≤ r → r ≤ d → ∀ a ∈ S,
      ev a (den s) * (poly a).coeff r = ev a (num s r))
    {L : ℚ} (hL0 : 0 ≤ L)
    (hL_slice : ∀ m ≤ d, ((J.card - m : ℕ) : ℚ) / ((A - m : ℕ) : ℚ) * (D (d - m) : ℚ) ≤ L)
    (Ps : Finset (Ideal R)) (hprime : ∀ Q ∈ Ps, Q.IsPrime)
    (hcover : ∀ a ∈ S, ∃ Q ∈ Ps, Q ≤ RingHom.ker (ev a).toRingHom)
    (hsep : ∀ P : Ideal R, P.IsPrime → 1 ≤ VF.filtDim P →
      ∀ a ∈ S, P ≤ RingHom.ker (ev a).toRingHom →
        ∃ t : ℕ, (t : ℚ) ≤ L ∧ ∃ g ∈ VF.F t, g ∉ P ∧ ev a g = 0) :
    (S.card : ℚ) ≤ ∑ Q ∈ Ps, VF.filtDeg Q * L ^ VF.filtDim Q := by
  classical
  have h1 : S.card ≤ ∑ Q ∈ Ps, (S.filter fun a => Q ≤ RingHom.ker (ev a).toRingHom).card :=
    (Finset.card_le_card fun a ha => by
      obtain ⟨Q, hQ, hQa⟩ := hcover a ha
      exact Finset.mem_biUnion.mpr ⟨Q, hQ, Finset.mem_filter.mpr ⟨ha, hQa⟩⟩).trans Finset.card_biUnion_le
  have h1q : (S.card : ℚ) ≤ ∑ Q ∈ Ps, ((S.filter fun a => Q ≤ RingHom.ker (ev a).toRingHom).card : ℚ) := by
    exact_mod_cast h1
  refine h1q.trans (Finset.sum_le_sum fun Q hQ => ?_)
  have : Q.IsPrime := hprime Q hQ
  have hsub : S.filter (fun a => Q ≤ RingHom.ker (ev a).toRingHom) ⊆ S := Finset.filter_subset _ _
  exact filtered_prefix_bound_on_prime VF hsite hdA (hinj.mono (Finset.coe_subset.mpr hsub))
    (fun a ha => hdeg a (hsub ha)) (fun a ha => hhits a (hsub ha)) hden_mem hnum_mem
    (fun s hs a ha => hden_ne s hs a (hsub ha)) (fun s hs r hr1 hr2 a ha => hclear s hs r hr1 hr2 a (hsub ha))
    hL0 hL_slice (fun a ha => (Finset.mem_filter.mp ha).2) (fun P hPp _ hdim a ha hPa => hsep P hPp hdim a (hsub ha) hPa)

/-- Affine-bound choice of `L` (`prefix.md` lines 22-24):
if `D_s ≤ C + B * s` with `0 ≤ B`, `0 ≤ C ≤ B * (A - d)` and `d < A ≤ N`, then
`((N - m) / (A - m)) * D_{d - m} ≤ (N / A) * (C + B * d)` for every `0 ≤ m ≤ d`. -/
theorem affine_slice_bound_le {N A d m : ℕ} {B C D_dm : ℚ}
    (hdA : d < A) (_hAN : A ≤ N) (hmd : m ≤ d)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hCB : C ≤ B * ((A - d : ℕ) : ℚ))
    (hD : D_dm ≤ C + B * ((d - m : ℕ) : ℚ)) :
    (((N - m : ℕ) : ℚ) / ((A - m : ℕ) : ℚ)) * D_dm ≤ ((N : ℚ) / (A : ℚ)) * (C + B * (d : ℚ)) := by
  have hAm_pos : (0 : ℚ) < ((A - m : ℕ) : ℚ) := by exact_mod_cast (show 0 < A - m by omega)
  have hA_pos : (0 : ℚ) < (A : ℚ) := by exact_mod_cast (show 0 < A by omega)
  refine (mul_le_mul_of_nonneg_left hD (by positivity)).trans ?_
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hAm_pos hA_pos]
  rw [Nat.cast_sub (le_of_lt hdA)] at hCB
  have hmono : (C + B * ((d - m : ℕ) : ℚ)) * (A : ℚ) ≤ (C + B * (d : ℚ)) * ((A - m : ℕ) : ℚ) := by
    rw [Nat.cast_sub hmd, Nat.cast_sub (hmd.trans (le_of_lt hdA))]
    have : (C + B * (d : ℚ)) * ((A : ℚ) - (m : ℚ)) - (C + B * ((d : ℚ) - (m : ℚ))) * (A : ℚ) =
        (m : ℚ) * (B * ((A : ℚ) - (d : ℚ)) - C) := by ring
    nlinarith [Nat.cast_nonneg (α := ℚ) m]
  have h1 := mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg (α := ℚ) (N - m))
  have h2 := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le N m : ((N - m : ℕ) : ℚ) ≤ (N : ℚ))
    (by positivity : (0 : ℚ) ≤ (C + B * (d : ℚ)) * ((A - m : ℕ) : ℚ))
  linarith

end FilteredPrefix

/-! ### Section 4: Simplex Lattice Bound, Multi-Block & One-Block Prefix Lemmas, Cylinder Bound -/

section MultiBlockAndCylinder

/-- Shared telescoping sum inequality: for `w * K ≤ B`,
`(m + 1) * w * ∑_{t=0}^K (B - w * t + C)^m ≤ (B + C + w)^{m + 1}`. -/
private lemma sum_sub_mul_pow_le {m w B C K : ℕ} (hK : w * K ≤ B) :
    ((m + 1 : ℕ) : ℚ) * (w : ℚ) *
        ∑ t ∈ Finset.range (K + 1), (((B - w * t + C : ℕ) : ℚ) ^ m) ≤
      (((B + C + w : ℕ) : ℚ) ^ (m + 1)) := by
  have hstep : ∀ a : ℚ, 0 ≤ a → ((m + 1 : ℕ) : ℚ) * (w : ℚ) * a ^ m ≤ (a + (w : ℚ)) ^ (m + 1) - a ^ (m + 1) := by
    intro a ha
    have hgeom := geom_sum₂_mul (a + (w : ℚ)) a (m + 1)
    simp only [add_sub_cancel_left, Nat.add_sub_cancel] at hgeom
    have hsum_ge : ((m + 1 : ℕ) : ℚ) * a ^ m ≤ ∑ r ∈ Finset.range (m + 1), (a + (w : ℚ)) ^ r * a ^ (m - r) := by
      refine (by simp : ((m + 1 : ℕ) : ℚ) * a ^ m = ∑ _r ∈ Finset.range (m + 1), a ^ m).trans_le (Finset.sum_le_sum fun r hr => ?_)
      have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      exact (by rw [← pow_add, Nat.add_sub_cancel' hrm] : a ^ m = a ^ r * a ^ (m - r)).trans_le
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha (le_add_of_nonneg_right (Nat.cast_nonneg _)) r) (pow_nonneg ha _))
    have hmul := mul_le_mul_of_nonneg_right hsum_ge (Nat.cast_nonneg (α := ℚ) w)
    rw [hgeom] at hmul; linarith
  let f : ℕ → ℚ := fun t => (((B - w * t + C : ℕ) : ℚ)) ^ (m + 1)
  have h1 : ((m + 1 : ℕ) : ℚ) * (w : ℚ) * ∑ t ∈ Finset.range (K + 1), (((B - w * t + C : ℕ) : ℚ) ^ m) ≤
      ∑ t ∈ Finset.range (K + 1), ((((B - w * t + C : ℕ) : ℚ) + (w : ℚ)) ^ (m + 1) - f t) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun t _ => hstep _ (Nat.cast_nonneg _)
  have h2 : ∀ K' : ℕ, w * K' ≤ B →
      ∑ t ∈ Finset.range (K' + 1), ((((B - w * t + C : ℕ) : ℚ) + (w : ℚ)) ^ (m + 1) - f t) =
        (((B + C + w : ℕ) : ℚ) ^ (m + 1)) - f K' := by
    intro K'; induction K' with
    | zero => intro _; simp [f]
    | succ K'' ih =>
      intro hK''
      have hmul_s : w * (K'' + 1) = w * K'' + w := Nat.mul_succ w K''
      rw [Finset.sum_range_succ, ih (by omega)]
      have hcast : (((B - w * (K'' + 1) + C : ℕ) : ℚ) + (w : ℚ)) = ((B - w * K'' + C : ℕ) : ℚ) := by
        exact_mod_cast (show B - w * (K'' + 1) + C + w = B - w * K'' + C by omega)
      rw [hcast]; dsimp only [f]; ring
  have hfK : 0 ≤ f K := by dsimp only [f]; positivity
  linarith [h2 K hK]

/-- Exact non-asymptotic weighted simplex lattice count (`geom_sum₂_mul` telescoping induction):
`#{α : Fin m → ℕ | ∑ i, w i * α i ≤ B} ≤ (B + ∑ i, w i)^m / (m! * ∏ i, w i)`. -/
theorem simplex_lattice_card_le :
    ∀ (m : ℕ) (w : Fin m → ℕ) (_hw : ∀ i, 0 < w i) (B : ℕ),
      ((Finset.univ.filter fun α : Fin m → Fin (B + 1) =>
          ∑ i : Fin m, w i * (α i).val ≤ B).card : ℚ) ≤
        (((B + ∑ i : Fin m, w i : ℕ) : ℚ) ^ m) / ((m.factorial : ℚ) * ∏ i : Fin m, (w i : ℚ))
  | 0, _, _, _ => by simp
  | m + 1, w, hw, B => by
    classical
    let w0 := w 0; have hw0 : 0 < w0 := hw 0
    let w' : Fin m → ℕ := fun i => w i.succ
    have hw' : ∀ i, 0 < w' i := fun i => hw i.succ
    let W' := ∑ i : Fin m, w' i
    let S_all := Finset.univ.filter fun α : Fin (m + 1) → Fin (B + 1) => ∑ i : Fin (m + 1), w i * (α i).val ≤ B
    let slice (t : ℕ) := S_all.filter fun α => (α 0).val = t
    have hcard_sum : S_all.card = ∑ t ∈ Finset.range (B / w0 + 1), (slice t).card := by
      have hbi : S_all = (Finset.range (B / w0 + 1)).biUnion slice := by
        ext α; simp only [Finset.mem_biUnion, Finset.mem_range, slice, Finset.mem_filter]
        exact ⟨fun hα => by
          have hsum := (Finset.mem_filter.mp hα).2; rw [Fin.sum_univ_succ] at hsum
          have ht : (α 0).val ≤ B / w0 := (Nat.le_div_iff_mul_le hw0).mpr (by linarith [(Nat.le_add_right _ _).trans hsum])
          exact ⟨(α 0).val, by omega, hα, rfl⟩, fun ⟨_, _, hα, _⟩ => hα⟩
      rw [hbi, Finset.card_biUnion]
      exact fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ h1 h2 => hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hslice_le : ∀ t ∈ Finset.range (B / w0 + 1),
        ((slice t).card : ℚ) ≤ ((((B - w0 * t) + W' : ℕ) : ℚ) ^ m) / ((m.factorial : ℚ) * ∏ i : Fin m, (w' i : ℚ)) := by
      intro t _
      let Bt := B - w0 * t
      have hmem_le : ∀ α ∈ slice t, ∀ i : Fin m, (α i.succ).val ≤ Bt := fun α hα i => by
        obtain ⟨hS, ht0⟩ := Finset.mem_filter.mp hα; have hsum := (Finset.mem_filter.mp hS).2
        rw [Fin.sum_univ_succ, ht0] at hsum
        have h1 : w' i * (α i.succ).val ≤ ∑ j : Fin m, w' j * (α j.succ).val :=
          Finset.single_le_sum (f := fun j : Fin m => w' j * (α j.succ).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        have h2 : (α i.succ).val ≤ w' i * (α i.succ).val := Nat.le_mul_of_pos_left _ (hw' i)
        dsimp only [Bt, w', w0] at *; omega
      have hcard_le : (slice t).card ≤ (Finset.univ.filter fun β : Fin m → Fin (Bt + 1) => ∑ i : Fin m, w' i * (β i).val ≤ Bt).card := by
        refine Finset.card_le_card_of_injOn (fun α i => ⟨min (α i.succ).val Bt, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩) ?_ ?_
        · intro α hα; obtain ⟨hS, ht0⟩ := Finset.mem_filter.mp hα; have hsum := (Finset.mem_filter.mp hS).2
          rw [Fin.sum_univ_succ, ht0] at hsum; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hsum_eq : ∑ i : Fin m, w' i * min (α i.succ).val Bt = ∑ i : Fin m, w i.succ * (α i.succ).val :=
            Finset.sum_congr rfl fun i _ => by rw [Nat.min_eq_left (hmem_le α hα i)]
          dsimp only; rw [hsum_eq]; dsimp only [Bt, w0] at *; omega
        · intro α₁ h1 α₂ h2 heq; ext i; cases i using Fin.cases with
          | zero => exact (Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm
          | succ j =>
            have hj := congrArg (fun f : Fin m → Fin (Bt + 1) => (f j).val) heq
            dsimp only at hj; rwa [Nat.min_eq_left (hmem_le α₁ h1 j), Nat.min_eq_left (hmem_le α₂ h2 j)] at hj
      exact (Nat.cast_le.mpr hcard_le).trans (simplex_lattice_card_le m w' hw' Bt)
    have hdenom_pos : (0 : ℚ) < (m.factorial : ℚ) * ∏ i : Fin m, (w' i : ℚ) :=
      mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)) (Finset.prod_pos fun i _ => Nat.cast_pos.mpr (hw' i))
    have hden2_pos : (0 : ℚ) < ((m + 1 : ℕ) : ℚ) * (m.factorial : ℚ) * ((w0 : ℚ) * ∏ i : Fin m, (w' i : ℚ)) := by
      have : (0 : ℚ) < ((m + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos m)
      have : (0 : ℚ) < (m.factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
      have : (0 : ℚ) < (w0 : ℚ) := Nat.cast_pos.mpr hw0
      have : (0 : ℚ) < ∏ i : Fin m, (w' i : ℚ) := Finset.prod_pos fun i _ => Nat.cast_pos.mpr (hw' i)
      positivity
    have hsum_all : (S_all.card : ℚ) ≤
        (∑ t ∈ Finset.range (B / w0 + 1), ((((B - w0 * t) + W' : ℕ) : ℚ) ^ m)) / ((m.factorial : ℚ) * ∏ i : Fin m, (w' i : ℚ)) := by
      rw [hcard_sum, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
      exact Finset.sum_le_sum fun t ht => by rw [← div_eq_mul_inv]; exact hslice_le t ht
    refine hsum_all.trans ?_
    rw [Fin.sum_univ_succ w, Fin.prod_univ_succ (fun i => (w i : ℚ)), Nat.factorial_succ, Nat.cast_mul,
      div_le_div_iff₀ hdenom_pos hden2_pos, show (B + (w0 + W') : ℕ) = B + W' + w0 by omega]
    have htele := sum_sub_mul_pow_le (m := m) (w := w0) (B := B) (C := W') (Nat.mul_div_le B w0)
    have hmul := mul_le_mul_of_nonneg_left htele hdenom_pos.le
    calc (∑ t ∈ Finset.range (B / w0 + 1), ((B - w0 * t + W' : ℕ) : ℚ) ^ m) *
            (((m + 1 : ℕ) : ℚ) * (m.factorial : ℚ) * ((w0 : ℚ) * ∏ i : Fin m, (w' i : ℚ)))
        = ((m.factorial : ℚ) * ∏ i : Fin m, (w' i : ℚ)) *
            (((m + 1 : ℕ) : ℚ) * (w0 : ℚ) * ∑ t ∈ Finset.range (B / w0 + 1), ((B - w0 * t + W' : ℕ) : ℚ) ^ m) := by ring
      _ ≤ ((m.factorial : ℚ) * ∏ i : Fin m, (w' i : ℚ)) * ((B + W' + w0 : ℕ) : ℚ) ^ (m + 1) := hmul
      _ = ((B + W' + w0 : ℕ) : ℚ) ^ (m + 1) * ((m.factorial : ℚ) * ∏ i : Fin m, (w' i : ℚ)) := by ring

/-- Weighted block filtration `F_n = span { u^α | ∀ g, ∑_{i ∈ g} w_i α_i ≤ n * Λ_g }` on `MvPolynomial ι k`. -/
def multiBlockSubmodule {k ι β : Type*} [Field k] [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (blk : ι → β) (w : ι → ℕ) (Λ : β → ℕ) (n : ℕ) : Submodule k (MvPolynomial ι k) where
  carrier := { p | ∀ α ∈ p.support, ∀ g : β,
    ∑ i ∈ Finset.univ.filter (fun i => blk i = g), w i * α i ≤ n * Λ g }
  add_mem' {p q} hp hq α hα g := by
    rcases Finset.mem_union.mp (MvPolynomial.support_add hα) with h1 | h2
    · exact hp α h1 g
    · exact hq α h2 g
  zero_mem' α hα := by simp at hα
  smul_mem' c {p} hp α hα g := hp α (MvPolynomial.support_smul hα) g

lemma mem_multiBlockSubmodule {k ι β : Type*} [Field k] [Fintype ι] [DecidableEq ι] [DecidableEq β]
    {blk : ι → β} {w : ι → ℕ} {Λ : β → ℕ} {n : ℕ} {p : MvPolynomial ι k} :
    p ∈ multiBlockSubmodule blk w Λ n ↔
      ∀ α ∈ p.support, ∀ g : β, ∑ i ∈ Finset.univ.filter (fun i => blk i = g), w i * α i ≤ n * Λ g :=
  Iff.rfl

private lemma finite_multiBlock_exponents {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β]
    (blk : ι → β) (w : ι → ℕ) (hw : ∀ i, 0 < w i) (Λ : β → ℕ) (n : ℕ) :
    Finite { α : ι →₀ ℕ // ∀ g : β, ∑ i ∈ Finset.univ.filter (fun i => blk i = g), w i * α i ≤ n * Λ g } := by
  let B_max := n * (Finset.univ.sup Λ) + 1
  refine Finite.of_injective (f := fun t => fun i : ι => (⟨t.1 i, by
    have hi_mem : i ∈ Finset.univ.filter (fun j => blk j = blk i) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
    have h1 : w i * t.1 i ≤ n * Λ (blk i) :=
      (Finset.single_le_sum (f := fun j => w j * t.1 j) (fun _ _ => Nat.zero_le _) hi_mem).trans (t.2 (blk i))
    have h2 : t.1 i ≤ w i * t.1 i := Nat.le_mul_of_pos_left _ (hw i)
    have h3 : n * Λ (blk i) ≤ n * Finset.univ.sup Λ := Nat.mul_le_mul_left n (Finset.le_sup (Finset.mem_univ (blk i)))
    omega⟩ : Fin B_max)) fun t₁ t₂ heq => by
    apply Subtype.ext; ext i; exact congrArg (fun f : ι → Fin B_max => (f i).val) heq

private lemma card_fiberwise_eq {ι β : Type*} [Fintype ι] [Fintype β] [DecidableEq β] (blk : ι → β) :
    ∑ g : β, (Finset.univ.filter fun i : ι => blk i = g).card = Fintype.card ι := by
  classical
  rw [← Finset.card_biUnion]
  · congr 1; ext i; simp
  · exact fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ h1 h2 => hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

private lemma totalDegree_finset_prod_le {σ k α : Type*} [CommSemiring k] (s : Finset α)
    (f : α → MvPolynomial σ k) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

private lemma prod_le_prod_rat {α : Type*} (s : Finset α) (f g : α → ℚ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    have ha0 := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi))) hs0
      (ha0.trans (hfg a (Finset.mem_insert_self a s)))

private lemma finsupp_sum_apply {α β M : Type*} [AddCommMonoid M] (s : Finset α) (f : α → β →₀ M) (b : β) :
    (∑ i ∈ s, f i) b = ∑ i ∈ s, f i b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih => rw [Finset.sum_insert has, Finset.sum_insert has, Finsupp.add_apply, ih]

/-- Block greedy packing into `n / M + card ι` slots when `M = ∏ w_i`. -/
private lemma multiBlock_monomial_factor {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
    (blk : ι → β) (w : ι → ℕ) (hw : ∀ i, 0 < w i) (Λ : β → ℕ) (hΛ : ∀ g, 0 < Λ g)
    {n : ℕ} {α : ι →₀ ℕ}
    (hα : ∀ g : β, ∑ i ∈ Finset.univ.filter (fun i => blk i = g), w i * α i ≤ n * Λ g) :
    let M := ∏ i : ι, w i
    let L := n / M + Fintype.card ι
    ∃ slots : Fin L → (ι →₀ ℕ),
      (∀ s, ∀ g : β, ∑ i ∈ Finset.univ.filter (fun i => blk i = g), w i * slots s i ≤ M * Λ g) ∧
      ∑ s : Fin L, slots s = α := by
  classical
  intro M L
  have hM : 0 < M := Finset.prod_pos fun i _ => hw i
  let q : ι → ℕ := fun i => (M * Λ (blk i)) / w i
  have hqw : ∀ i, q i * w i = M * Λ (blk i) := fun i =>
    Nat.div_mul_cancel (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem w (Finset.mem_univ i)) _)
  have hq_pos : ∀ i, 0 < q i := fun i =>
    Nat.pos_of_mul_pos_right (show 0 < q i * w i by rw [hqw i]; exact mul_pos hM (hΛ (blk i)))
  let pieces (i : ι) : List (ι →₀ ℕ) :=
    List.replicate (α i / q i) (Finsupp.single i (q i)) ++ [Finsupp.single i (α i % q i)]
  have hpieces_sum : ∀ i : ι, (pieces i).sum = Finsupp.single i (α i) := fun i => by
    simp only [pieces, List.sum_append, List.sum_replicate, List.sum_singleton]
    ext j; simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; rw [mul_comm, Nat.div_add_mod]
    · simp [hij]
  have hpieces_wt : ∀ i : ι, ∀ p ∈ pieces i, (∀ j ≠ i, p j = 0) ∧ w i * p i ≤ M * Λ (blk i) := fun i p hp => by
    simp only [pieces, List.mem_append, List.mem_replicate, List.mem_singleton] at hp
    rcases hp with ⟨_, rfl⟩ | rfl
    · exact ⟨fun j hj => by simp [hj.symm], by rw [Finsupp.single_eq_same, mul_comm]; exact (hqw i).le⟩
    · exact ⟨fun j hj => by simp [hj.symm], by
        rw [Finsupp.single_eq_same]; exact (Nat.mul_le_mul_left _ (Nat.mod_lt _ (hq_pos i)).le).trans_eq (by rw [mul_comm, hqw i])⟩
  -- Build a piece list for any subset `s ⊆ Finset.univ` by `Finset.induction_on` (zero `flatMap`/`toList`).
  have hpack_sub : ∀ (g : β) (s : Finset ι), (∀ i ∈ s, blk i = g) →
      ∃ ls : List (ι →₀ ℕ),
        ls.length = ∑ i ∈ s, (α i / q i + 1) ∧
        ls.sum = ∑ i ∈ s, Finsupp.single i (α i) ∧
        ∀ p ∈ ls, (∀ j, blk j ≠ g → p j = 0) ∧ ∑ i ∈ Finset.univ.filter (fun i => blk i = g), w i * p i ≤ M * Λ g := by
    intro g s
    induction s using Finset.induction_on with
    | empty => intro _; exact ⟨[], by simp, by simp, fun _ hp => (List.not_mem_nil hp).elim⟩
    | insert i s his ih =>
      intro hblk
      obtain ⟨ls, hlen, hsum, hwt⟩ := ih fun j hj => hblk j (Finset.mem_insert_of_mem hj)
      have hbi : blk i = g := hblk i (Finset.mem_insert_self i s)
      refine ⟨pieces i ++ ls, by rw [List.length_append, hlen, Finset.sum_insert his]; simp [pieces],
        by rw [List.sum_append, hpieces_sum i, hsum, Finset.sum_insert his], fun p hp => ?_⟩
      rcases List.mem_append.mp hp with hp1 | hp2
      · refine ⟨fun j hj => (hpieces_wt i p hp1).1 j (fun hji => hj (hji ▸ hbi)), ?_⟩
        rw [Finset.sum_eq_single i (fun j _ hji => by rw [(hpieces_wt i p hp1).1 j hji, mul_zero])
          (fun hnot => (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hbi⟩)).elim)]
        simpa only [hbi] using (hpieces_wt i p hp1).2
      · exact hwt p hp2
  choose blkList hblk_len_eq hblk_sum hblk_wt using fun g : β =>
    hpack_sub g (Finset.univ.filter fun i => blk i = g) (fun _ hi => (Finset.mem_filter.mp hi).2)
  have hblk_len : ∀ g : β, (blkList g).length ≤ L := fun g => by
    rw [hblk_len_eq g, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    have hfull : ∑ i ∈ Finset.univ.filter (fun i => blk i = g), α i / q i ≤ n / M := by
      refine (Nat.le_div_iff_mul_le hM).mpr (Nat.le_of_mul_le_mul_right (c := Λ g) ?_ (hΛ g))
      calc (∑ i ∈ Finset.univ.filter (fun i => blk i = g), α i / q i) * M * Λ g
          = ∑ i ∈ Finset.univ.filter (fun i => blk i = g), w i * (q i * (α i / q i)) := by
            rw [mul_assoc, Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi => ?_
            rw [← (Finset.mem_filter.mp hi).2, ← hqw i]; ring
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i => blk i = g), w i * α i :=
            Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.mul_div_le (α i) (q i))
        _ ≤ n * Λ g := hα g
    have hcard_le : (Finset.univ.filter fun i : ι => blk i = g).card ≤ Fintype.card ι :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq Finset.card_univ
    dsimp only [L]; omega
  let blkSlot (g : β) (s : Fin L) : ι →₀ ℕ := (blkList g).getD s.val 0
  have hgetD_lt : ∀ (l : List (ι →₀ ℕ)) (i : ℕ) (h : i < l.length), l.getD i 0 = l[i] := fun l i h => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
  have hgetD_ge : ∀ (l : List (ι →₀ ℕ)) (i : ℕ) (h : l.length ≤ i), l.getD i 0 = 0 := fun l i h => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl
  have hblkSlot_props : ∀ g s, (∀ j, blk j ≠ g → blkSlot g s j = 0) ∧
      ∑ i ∈ Finset.univ.filter (fun i => blk i = g), w i * blkSlot g s i ≤ M * Λ g := fun g s => by
    dsimp only [blkSlot]
    by_cases hlt : s.val < (blkList g).length
    · rw [hgetD_lt _ _ hlt]; exact hblk_wt g _ (List.getElem_mem hlt)
    · rw [hgetD_ge _ _ (Nat.le_of_not_lt hlt)]; simp
  have hblkSlot_sum : ∀ g : β, ∑ s : Fin L, blkSlot g s = (blkList g).sum := fun g => by
    have hlen := hblk_len g
    rw [Fin.sum_univ_eq_sum_range (fun s => (blkList g).getD s 0) L]
    have hsplit : Finset.range L = Finset.range (blkList g).length ∪ Finset.Ico (blkList g).length L := by
      ext s; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun s a b => by simp only [Finset.mem_range, Finset.mem_Ico] at a b; omega),
      Finset.sum_eq_zero (fun s hs => hgetD_ge _ _ (Finset.mem_Ico.mp hs).1), add_zero, ← Fin.sum_univ_eq_sum_range]
    exact (Finset.sum_congr rfl fun s _ => hgetD_lt _ _ s.isLt).trans (Fin.sum_univ_getElem _)
  let slots : Fin L → (ι →₀ ℕ) := fun s => ∑ g : β, blkSlot g s
  refine ⟨slots, fun s g => ?_, ?_⟩
  · have heq_g : ∀ i ∈ Finset.univ.filter (fun i => blk i = g), slots s i = blkSlot g s i := fun i hi => by
      dsimp only [slots]; rw [finsupp_sum_apply, Finset.sum_eq_single g]
      · intro g' _ hne; exact (hblkSlot_props g' s).1 i (by rw [(Finset.mem_filter.mp hi).2]; exact Ne.symm hne)
      · intro hnot; exact (hnot (Finset.mem_univ g)).elim
    exact (Finset.sum_congr rfl fun i hi => by rw [heq_g i hi]).trans_le (hblkSlot_props g s).2
  · dsimp only [slots]; rw [Finset.sum_comm]
    calc ∑ g : β, ∑ s : Fin L, blkSlot g s
        = ∑ g : β, ∑ i ∈ Finset.univ.filter (fun i => blk i = g), Finsupp.single i (α i) :=
          Finset.sum_congr rfl fun g _ => (hblkSlot_sum g).trans (hblk_sum g)
      _ = ∑ i : ι, Finsupp.single i (α i) := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := blk) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      _ = α := by
          ext j; rw [finsupp_sum_apply, Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [hij]
          · intro hnot; exact (hnot (Finset.mem_univ j)).elim

/-- Construct the squeezed `VeroneseFiltration` for any multi-block weighted filtration on `MvPolynomial ι k`. -/
def multiBlockVF (k : Type*) [Field k] {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
    (blk : ι → β) (w : ι → ℕ) (hw : ∀ i, 0 < w i) (Λ : β → ℕ) (hΛ : ∀ g, 0 < Λ g) :
    VeroneseFiltration k (MvPolynomial ι k) where
  F := multiBlockSubmodule blk w Λ
  mono := fun _ _ hmn _ hp α hα g => (mem_multiBlockSubmodule.mp hp α hα g).trans (Nat.mul_le_mul_right _ hmn)
  one_mem := mem_multiBlockSubmodule.mpr fun α hα g => by
    have hα' : α ∈ (MvPolynomial.monomial (0 : ι →₀ ℕ) (1 : k)).support := by
      have : (1 : MvPolynomial ι k) = MvPolynomial.monomial 0 (1 : k) := by rw [← MvPolynomial.C_1, MvPolynomial.C_apply]
      rwa [this] at hα
    have h0 : α = 0 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hα')
    subst h0; simp
  mul_mem := fun {i j a b} ha hb => mem_multiBlockSubmodule.mpr fun α hα g => by
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul a b hα)
    simp only [Finsupp.coe_add, Pi.add_apply, Nat.mul_add, Finset.sum_add_distrib, Nat.add_mul]
    exact Nat.add_le_add (mem_multiBlockSubmodule.mp ha u hu g) (mem_multiBlockSubmodule.mp hb v hv g)
  M := ∏ i : ι, w i
  hM := Finset.prod_pos fun i _ => hw i
  c_pad := Fintype.card ι
  τ := { α : ι →₀ ℕ // ∀ g : β, ∑ i ∈ Finset.univ.filter (fun i => blk i = g), w i * α i ≤ (∏ j : ι, w j) * Λ g }
  hτ := finite_multiBlock_exponents blk w hw Λ (∏ j : ι, w j)
  gen := fun t => MvPolynomial.monomial t.1 (1 : k)
  gen_mem := fun t => mem_multiBlockSubmodule.mpr fun α hα g => by
    have h0 : α = t.1 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hα)
    subst h0; exact t.2 g
  surj := by
    intro p; induction p using MvPolynomial.induction_on with
    | C c => exact ⟨MvPolynomial.C c, by simp⟩
    | add a b ha hb => obtain ⟨pa, rfl⟩ := ha; obtain ⟨pb, rfl⟩ := hb; exact ⟨pa + pb, map_add _ pa pb⟩
    | mul_X a i ha =>
      obtain ⟨pa, rfl⟩ := ha
      let ti : { α : ι →₀ ℕ // ∀ g : β, ∑ j ∈ Finset.univ.filter (fun j => blk j = g), w j * α j ≤ (∏ j : ι, w j) * Λ g } :=
        ⟨Finsupp.single i 1, fun g => by
          by_cases hbg : blk i = g
          · rw [Finset.sum_eq_single i (fun j _ hji => by simp [hji.symm])
              (fun hnot => (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hbg⟩)).elim), Finsupp.single_eq_same, mul_one]
            exact (Nat.le_of_dvd (Finset.prod_pos fun j _ => hw j)
              (Finset.dvd_prod_of_mem w (Finset.mem_univ i))).trans (Nat.le_mul_of_pos_right _ (hΛ g))
          · refine (Finset.sum_eq_zero fun j hj => ?_).trans_le (Nat.zero_le _)
            simp [show i ≠ j from fun h => hbg (h ▸ (Finset.mem_filter.mp hj).2)]⟩
      exact ⟨pa * MvPolynomial.X ti, by rw [map_mul, MvPolynomial.aeval_X]; rfl⟩
  upper_squeeze := by
    intro n p hp; rw [p.as_sum]
    refine Submodule.sum_mem _ fun α hα => ?_
    obtain ⟨slots, hslots_wt, hslots_sum⟩ := multiBlock_monomial_factor blk w hw Λ hΛ (mem_multiBlockSubmodule.mp hp α hα)
    let τ_ty := { α : ι →₀ ℕ // ∀ g : β, ∑ i ∈ Finset.univ.filter (fun i => blk i = g), w i * α i ≤ (∏ j : ι, w j) * Λ g }
    let q_mon : MvPolynomial τ_ty k :=
      MvPolynomial.C (p.coeff α) * ∏ s : Fin (n / (∏ i : ι, w i) + Fintype.card ι), MvPolynomial.X (⟨slots s, hslots_wt s⟩ : τ_ty)
    refine ⟨q_mon, (MvPolynomial.mem_restrictTotalDegree τ_ty _ q_mon).mpr ?_, ?_⟩
    · refine ((MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, zero_add])).trans
        ((totalDegree_finset_prod_le _ _).trans ?_)
      exact (Finset.sum_le_sum fun _ _ => (MvPolynomial.totalDegree_X _).le).trans_eq (by simp)
    · simp only [q_mon, AlgHom.toLinearMap_apply, map_mul, MvPolynomial.aeval_C, map_prod, MvPolynomial.aeval_X]
      rw [← MvPolynomial.monomial_sum_one Finset.univ slots, hslots_sum]
      change MvPolynomial.C (p.coeff α) * MvPolynomial.monomial α 1 = _
      rw [MvPolynomial.C_mul_monomial, mul_one]

/-- Exact dimension `filtDim (multiBlockVF ...) ⊥ = Fintype.card ι`. -/
lemma multiBlockVF_filtDim_bot (k : Type*) [Field k] {ι β : Type}
    [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
    (blk : ι → β) (w : ι → ℕ) (hw : ∀ i, 0 < w i) (Λ : β → ℕ) (hΛ : ∀ g, 0 < Λ g) :
    (multiBlockVF k blk w hw Λ hΛ).filtDim ⊥ = Fintype.card ι := by
  let VF := multiBlockVF k blk w hw Λ hΛ
  have : Finite VF.τ := VF.hτ
  have h1 := MvPolynomial.natDegree_affineHilbertPolynomial_ker_of_surjective VF.algHom VF.surj
  rw [RingHom.ker_eq_comap_bot] at h1
  exact h1.trans Nat.card_eq_fintype_card

/-- Exact multi-block filtered degree bound (`prefix.md` Eq. (1) ambient constant):
`filtDeg (multiBlockVF ...) ⊥ ≤ r! * (∏_g Λ_g^{r_g} / r_g!) / (∏_i w_i)`. -/
theorem multiBlockVF_filtDeg_bot_le (k : Type*) [Field k] {ι β : Type}
    [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
    (blk : ι → β) (w : ι → ℕ) (hw : ∀ i, 0 < w i) (Λ : β → ℕ) (hΛ : ∀ g, 0 < Λ g) :
    (multiBlockVF k blk w hw Λ hΛ).filtDeg ⊥ ≤
      ((Fintype.card ι).factorial : ℚ) *
        (∏ g : β, ((Λ g : ℚ) ^ (Finset.univ.filter fun i : ι => blk i = g).card /
          (((Finset.univ.filter fun i : ι => blk i = g).card).factorial : ℚ))) /
        (∏ i : ι, (w i : ℚ)) := by
  classical
  let VF := multiBlockVF k blk w hw Λ hΛ
  set r := Fintype.card ι
  have hdim : VF.filtDim ⊥ = r := multiBlockVF_filtDim_bot k blk w hw Λ hΛ
  let r_g (g : β) : ℕ := (Finset.univ.filter fun i : ι => blk i = g).card
  let W_g (g : β) : ℕ := ∑ i ∈ Finset.univ.filter (fun i : ι => blk i = g), w i
  let P_g (g : β) : ℚ := ∏ i ∈ Finset.univ.filter (fun i : ι => blk i = g), (w i : ℚ)
  have hsum_rg : ∑ g : β, r_g g = r := card_fiberwise_eq blk
  have hprod_Pg : ∏ g : β, P_g g = ∏ i : ι, (w i : ℚ) :=
    Finset.prod_fiberwise_of_maps_to (g := blk) (t := Finset.univ) (fun _ _ => Finset.mem_univ _) _
  let U_g (g : β) : Polynomial ℚ :=
    Polynomial.C (((r_g g).factorial : ℚ) * P_g g)⁻¹ *
      (Polynomial.C (Λ g : ℚ) * Polynomial.X + Polynomial.C (W_g g : ℚ)) ^ r_g g
  let U : Polynomial ℚ := ∏ g : β, U_g g
  have hUg_props : ∀ g : β, (U_g g).natDegree = r_g g ∧
      (U_g g).leadingCoeff = (Λ g : ℚ) ^ r_g g / (((r_g g).factorial : ℚ) * P_g g) ∧ U_g g ≠ 0 := fun g => by
    have hΛpos : (0 : ℚ) < (Λ g : ℚ) := Nat.cast_pos.mpr (hΛ g)
    have hPpos : 0 < P_g g := Finset.prod_pos fun i _ => Nat.cast_pos.mpr (hw i)
    have hcne : (((r_g g).factorial : ℚ) * P_g g)⁻¹ ≠ 0 := by positivity
    have hlin_deg : (Polynomial.C (Λ g : ℚ) * Polynomial.X + Polynomial.C (W_g g : ℚ)).natDegree = 1 := by
      rw [Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _ hΛpos.ne']
    have hlin_lc : (Polynomial.C (Λ g : ℚ) * Polynomial.X + Polynomial.C (W_g g : ℚ)).leadingCoeff = (Λ g : ℚ) := by
      rw [Polynomial.leadingCoeff, hlin_deg, Polynomial.coeff_add, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C, ite_eq_left rfl, ite_eq_right (by decide : (1 : ℕ) ≠ 0), add_zero]
    have hdeg : (U_g g).natDegree = r_g g := by
      dsimp only [U_g]; rw [Polynomial.natDegree_C_mul hcne, Polynomial.natDegree_pow, hlin_deg, mul_one]
    have hlc : (U_g g).leadingCoeff = (Λ g : ℚ) ^ r_g g / (((r_g g).factorial : ℚ) * P_g g) := by
      dsimp only [U_g]; rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_pow, hlin_lc]; ring
    exact ⟨hdeg, hlc, fun h0 => by
      have hpos : (0 : ℚ) < (Λ g : ℚ) ^ r_g g / (((r_g g).factorial : ℚ) * P_g g) := by positivity
      rw [h0, Polynomial.leadingCoeff_zero] at hlc; linarith⟩
  have hU_deg : U.natDegree = r :=
    (Polynomial.natDegree_prod _ _ fun g _ => (hUg_props g).2.2).trans ((Finset.sum_congr rfl fun g _ => (hUg_props g).1).trans hsum_rg)
  have hU_coeff : U.coeff r = (∏ g : β, ((Λ g : ℚ) ^ r_g g / ((r_g g).factorial : ℚ))) / (∏ i : ι, (w i : ℚ)) := by
    rw [← hU_deg, ← Polynomial.leadingCoeff, show U = ∏ g : β, U_g g from rfl, Polynomial.leadingCoeff_prod]
    simp only [(hUg_props _).2.1, div_mul_eq_div_div, Finset.prod_div_distrib, hprod_Pg]
  have hhilb_le : ∀ n : ℕ, (VF.filtHilbert ⊥ n : ℚ) ≤ U.eval (n : ℚ) := fun n => by
    let A_n := { α : ι →₀ ℕ // ∀ g : β, ∑ i ∈ Finset.univ.filter (fun i => blk i = g), w i * α i ≤ n * Λ g }
    have : Finite A_n := finite_multiBlock_exponents blk w hw Λ n
    have : Fintype A_n := Fintype.ofFinite A_n
    have hfin_eq : VF.filtHilbert ⊥ n ≤ Fintype.card A_n := by
      let genMap : (A_n → k) →ₗ[k] (MvPolynomial ι k ⧸ (⊥ : Ideal (MvPolynomial ι k))) :=
        Fintype.linearCombination k (fun t : A_n => Ideal.Quotient.mk (⊥ : Ideal (MvPolynomial ι k)) (MvPolynomial.monomial t.1 (1 : k)))
      have hle_range : (VF.F n).map (Ideal.Quotient.mkₐ k (⊥ : Ideal (MvPolynomial ι k))).toLinearMap ≤ LinearMap.range genMap := by
        rintro _ ⟨p, hp, rfl⟩; refine ⟨fun t => p.coeff t.1, ?_⟩
        dsimp only [genMap]; rw [Fintype.linearCombination_apply]
        have hsum_p : ∑ t : A_n, p.coeff t.1 • MvPolynomial.monomial t.1 (1 : k) = p := by
          have h1 : ∑ t : A_n, p.coeff t.1 • MvPolynomial.monomial t.1 (1 : k) = ∑ t : A_n, MvPolynomial.monomial t.1 (p.coeff t.1) :=
            Finset.sum_congr rfl fun t _ => by simp [MvPolynomial.smul_monomial]
          rw [h1, ← Finset.sum_image (f := fun α => MvPolynomial.monomial α (p.coeff α)) (g := fun t : A_n => t.1) (fun _ _ _ _ h => Subtype.ext h)]
          conv_rhs => rw [p.as_sum]
          exact (Finset.sum_subset (fun α hα => Finset.mem_image.mpr ⟨⟨α, mem_multiBlockSubmodule.mp hp α hα⟩, Finset.mem_univ _, rfl⟩)
            fun α _ hnot => by rw [MvPolynomial.notMem_support_iff.mp hnot, MvPolynomial.monomial_zero]).symm
        calc ∑ t : A_n, p.coeff t.1 • Ideal.Quotient.mk (⊥ : Ideal (MvPolynomial ι k)) (MvPolynomial.monomial t.1 (1 : k))
            = ∑ t : A_n, (Ideal.Quotient.mkₐ k (⊥ : Ideal (MvPolynomial ι k))) (p.coeff t.1 • MvPolynomial.monomial t.1 (1 : k)) :=
              Finset.sum_congr rfl fun t _ => (map_smul (Ideal.Quotient.mkₐ k (⊥ : Ideal (MvPolynomial ι k))) _ _).symm
          _ = (Ideal.Quotient.mkₐ k (⊥ : Ideal (MvPolynomial ι k))) (∑ t : A_n, p.coeff t.1 • MvPolynomial.monomial t.1 (1 : k)) :=
              (map_sum (Ideal.Quotient.mkₐ k (⊥ : Ideal (MvPolynomial ι k))) ..).symm
          _ = (Ideal.Quotient.mkₐ k (⊥ : Ideal (MvPolynomial ι k))).toLinearMap p := by rw [hsum_p]; rfl
      exact (Submodule.finrank_mono hle_range).trans ((LinearMap.finrank_range_le genMap).trans_eq (Module.finrank_pi k))
    let blkType (g : β) :=
      { α : Fin (r_g g) → Fin (n * Λ g + 1) //
        ∑ j : Fin (r_g g), w ((Finset.univ.filter fun i : ι => blk i = g).equivFin.symm j).1 * (α j).val ≤ n * Λ g }
    have hcard_An : (Fintype.card A_n : ℚ) ≤ ∏ g : β, (Fintype.card (blkType g) : ℚ) := by
      have hinj : Function.Injective (fun t : A_n => fun g : β =>
          (⟨fun j => ⟨t.1 ((Finset.univ.filter fun i : ι => blk i = g).equivFin.symm j).1, by
            set i := ((Finset.univ.filter fun i : ι => blk i = g).equivFin.symm j).1
            have h1 : w i * t.1 i ≤ n * Λ g :=
              (Finset.single_le_sum (f := fun x => w x * t.1 x) (fun _ _ => Nat.zero_le _)
                ((Finset.univ.filter fun i : ι => blk i = g).equivFin.symm j).2).trans (t.2 g)
            have h2 : t.1 i ≤ w i * t.1 i := Nat.le_mul_of_pos_left _ (hw i); omega⟩, by
            let e := (Finset.univ.filter fun i : ι => blk i = g).equivFin
            have hsum_eq : ∑ j : Fin (r_g g), w (e.symm j).1 * t.1 (e.symm j).1 =
                ∑ i ∈ Finset.univ.filter (fun i : ι => blk i = g), w i * t.1 i := by
              rw [← Finset.sum_attach (Finset.univ.filter fun i : ι => blk i = g)]
              exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
            exact hsum_eq.trans_le (t.2 g)⟩ : blkType g)) := fun t₁ t₂ heq => by
        apply Subtype.ext; ext i; set g := blk i
        let e := (Finset.univ.filter fun x : ι => blk x = g).equivFin
        have hi_mem : i ∈ Finset.univ.filter (fun x : ι => blk x = g) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
        have hj := congrArg (fun f : (g' : β) → blkType g' => ((f g).1 (e ⟨i, hi_mem⟩)).val) heq
        dsimp only at hj; change t₁.1 (e.symm (e ⟨i, hi_mem⟩)).1 = t₂.1 (e.symm (e ⟨i, hi_mem⟩)).1 at hj
        rwa [Equiv.symm_apply_apply] at hj
      have hle := Fintype.card_le_of_injective _ hinj
      rw [Fintype.card_pi] at hle; exact_mod_cast hle
    have hblk_card : ∀ g : β, (Fintype.card (blkType g) : ℚ) ≤ (U_g g).eval (n : ℚ) := fun g => by
      let e := (Finset.univ.filter fun i : ι => blk i = g).equivFin
      let w_loc : Fin (r_g g) → ℕ := fun j => w (e.symm j).1
      rw [show Fintype.card (blkType g) = (Finset.univ.filter fun α : Fin (r_g g) → Fin (n * Λ g + 1) =>
        ∑ j : Fin (r_g g), w_loc j * (α j).val ≤ n * Λ g).card from Fintype.card_subtype _]
      have hsimp := simplex_lattice_card_le (r_g g) w_loc (fun j => hw (e.symm j).1) (n * Λ g)
      have hW_eq : ∑ j : Fin (r_g g), w_loc j = W_g g := by
        dsimp only [W_g, w_loc]
        rw [← Finset.sum_attach (Finset.univ.filter fun i : ι => blk i = g)]
        exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
      have hP_eq : ∏ j : Fin (r_g g), (w_loc j : ℚ) = P_g g := by
        dsimp only [P_g, w_loc]
        rw [← Finset.prod_attach (Finset.univ.filter fun i : ι => blk i = g)]
        exact Fintype.prod_equiv e.symm _ _ (fun _ => rfl)
      rw [hW_eq, hP_eq] at hsimp
      exact hsimp.trans_eq (by simp only [U_g, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, Nat.cast_add, Nat.cast_mul]; ring)
    have hUev : ∏ g : β, (U_g g).eval (n : ℚ) = U.eval (n : ℚ) := by
      change ∏ g : β, Polynomial.evalRingHom (n : ℚ) (U_g g) = Polynomial.evalRingHom (n : ℚ) (∏ g : β, U_g g)
      rw [map_prod]
    exact ((Nat.cast_le.mpr hfin_eq).trans hcard_An).trans
      ((prod_le_prod_rat Finset.univ _ _ (fun _ _ => Nat.cast_nonneg _) (fun g _ => hblk_card g)).trans_eq hUev)
  have hle := VF.filtDeg_le_of_eventually_filtHilbert_le ⊥ (hdim.symm ▸ hU_deg.le) (Filter.Eventually.of_forall hhilb_le)
  rw [hdim, hU_coeff] at hle; exact hle.trans_eq (mul_div_assoc ..).symm

/-- **Multi-Block Weighted Affine Prefix Lemma (`prefix.md` Eq. (1), integer weights & times):**
Rescales time units internally by `S_time = ∏_g Λ_g` so `w_i / Λ_g` need NOT be integral. -/
theorem multiblock_prefix_bound_nat {k : Type*} [Field k] [DecidableEq k] {ι β ι_site α : Type}
    [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] [DecidableEq ι_site]
    (blk : ι → β) (w : ι → ℕ) (hw : ∀ i, 0 < w i) (Λ : β → ℕ) (hΛ : ∀ g, 0 < Λ g)
    {J : Finset ι_site} {site word : ι_site → k} (hsite : Set.InjOn site (J : Set ι_site))
    {d A : ℕ} (hdA : d < A)
    {S : Finset α} {pt : α → (ι → k)} {poly : α → Polynomial k}
    (hinj : Set.InjOn poly (S : Set α))
    (hdeg : ∀ a ∈ S, (poly a).natDegree ≤ d)
    (hhits : ∀ a ∈ S, A ≤ (J.filter fun x => (poly a).eval (site x) = word x).card)
    {D : ℕ → ℕ} {den : ℕ → MvPolynomial ι k} {num : ℕ → ℕ → MvPolynomial ι k}
    (hden_mem : ∀ s ≤ d, den s ∈ multiBlockSubmodule blk w Λ (D s))
    (hnum_mem : ∀ s ≤ d, ∀ r, d - s ≤ r → r ≤ d → num s r ∈ multiBlockSubmodule blk w Λ (D s))
    (hden_ne : ∀ s ≤ d, ∀ a ∈ S, MvPolynomial.eval (pt a) (den s) ≠ 0)
    (hclear : ∀ s ≤ d, ∀ r, d - s ≤ r → r ≤ d → ∀ a ∈ S,
      MvPolynomial.eval (pt a) (den s) * (poly a).coeff r = MvPolynomial.eval (pt a) (num s r))
    {L : ℚ} (hL_coord : ∀ i : ι, (w i : ℚ) / (Λ (blk i) : ℚ) ≤ L)
    (hL_slice : ∀ m ≤ d, ((J.card - m : ℕ) : ℚ) / ((A - m : ℕ) : ℚ) * (D (d - m) : ℚ) ≤ L) :
    (S.card : ℚ) ≤
      ((Fintype.card ι).factorial : ℚ) *
        (∏ g : β, ((Λ g : ℚ) ^ (Finset.univ.filter fun i : ι => blk i = g).card /
          (((Finset.univ.filter fun i : ι => blk i = g).card).factorial : ℚ))) *
        (L ^ Fintype.card ι / (∏ i : ι, (w i : ℚ))) := by
  classical
  let S_time : ℕ := ∏ g : β, Λ g
  have hS_pos : 0 < S_time := Finset.prod_pos fun g _ => hΛ g
  let w' : ι → ℕ := fun i => S_time * w i
  have hw' : ∀ i, 0 < w' i := fun i => mul_pos hS_pos (hw i)
  let VF := multiBlockVF k blk w' hw' Λ hΛ
  let L' : ℚ := (S_time : ℚ) * L
  have hL0 : 0 ≤ L := by
    by_cases hι : Nonempty ι
    · obtain ⟨i⟩ := hι; exact (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans (hL_coord i)
    · exact (by positivity : (0 : ℚ) ≤ _).trans (hL_slice 0 (Nat.zero_le d))
  have hL'0 : 0 ≤ L' := mul_nonneg (Nat.cast_nonneg _) hL0
  have hmem_scale : ∀ {n : ℕ} {p : MvPolynomial ι k}, p ∈ multiBlockSubmodule blk w Λ n → p ∈ VF.F (S_time * n) :=
    fun {n p} hp => mem_multiBlockSubmodule.mpr fun α hα g => by
      calc ∑ i ∈ Finset.univ.filter (fun i => blk i = g), (S_time * w i) * α i
          = S_time * ∑ i ∈ Finset.univ.filter (fun i => blk i = g), w i * α i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ S_time * (n * Λ g) := Nat.mul_le_mul_left S_time (mem_multiBlockSubmodule.mp hp α hα g)
        _ = (S_time * n) * Λ g := by ring
  let ev : α → (MvPolynomial ι k →ₐ[k] k) := fun a => MvPolynomial.aeval (pt a)
  have hsep : ∀ P : Ideal (MvPolynomial ι k), P.IsPrime → ⊥ ≤ P → 1 ≤ VF.filtDim P →
      ∀ a ∈ S, P ≤ RingHom.ker (ev a).toRingHom →
        ∃ t : ℕ, (t : ℚ) ≤ L' ∧ ∃ g ∈ VF.F t, g ∉ P ∧ ev a g = 0 := fun P hPp _ hdim a _ hPa => by
    have : P.IsPrime := hPp
    refine exists_sep_cut_of_adjoin_eq_top VF (L := L') (sep := Set.range (MvPolynomial.X : ι → MvPolynomial ι k))
      ?_ (MvPolynomial.adjoin_range_X (R := k) (σ := ι)) hdim (ev a)
    rintro _ ⟨i, rfl⟩
    let ti : ℕ := (S_time / Λ (blk i)) * w i
    have hti_eq : ti * Λ (blk i) = S_time * w i := by
      dsimp only [ti]
      calc (S_time / Λ (blk i)) * w i * Λ (blk i) = (S_time / Λ (blk i) * Λ (blk i)) * w i := by ring
        _ = S_time * w i := by rw [Nat.div_mul_cancel (Finset.dvd_prod_of_mem Λ (Finset.mem_univ (blk i)))]
    have hti_le : (ti : ℚ) ≤ L' := by
      have h1 : (ti : ℚ) = (S_time : ℚ) * ((w i : ℚ) / (Λ (blk i) : ℚ)) := by
        rw [eq_comm, mul_div_assoc', div_eq_iff (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hΛ (blk i))))]; exact_mod_cast hti_eq.symm
      rw [h1]; exact mul_le_mul_of_nonneg_left (hL_coord i) (Nat.cast_nonneg _)
    refine ⟨ti, hti_le, mem_multiBlockSubmodule.mpr fun α hα g => ?_⟩
    have hα_eq : α = Finsupp.single i 1 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hα)
    subst hα_eq
    by_cases hbg : blk i = g
    · rw [Finset.sum_eq_single i (fun j _ hji => by simp [hji.symm])
        (fun hnot => (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hbg⟩)).elim), Finsupp.single_eq_same, mul_one, ← hbg]
      exact hti_eq.ge
    · exact (Finset.sum_eq_zero fun j hj => by simp [show i ≠ j from fun h => hbg (h ▸ (Finset.mem_filter.mp hj).2)]).trans_le (Nat.zero_le _)
  have hmain := filtered_prefix_bound_on_prime VF hsite hdA hinj hdeg hhits
    (D := fun s => S_time * D s) (den := den) (num := num)
    (fun s hs => hmem_scale (hden_mem s hs)) (fun s hs r hr1 hr2 => hmem_scale (hnum_mem s hs r hr1 hr2))
    (fun s hs a ha => by simpa [ev] using hden_ne s hs a ha) (fun s hs r hr1 hr2 a ha => by simpa [ev] using hclear s hs r hr1 hr2 a ha)
    hL'0 (fun m hm => by
      dsimp only [L']; rw [Nat.cast_mul]
      calc (((J.card - m : ℕ) : ℚ) / ((A - m : ℕ) : ℚ)) * ((S_time : ℚ) * (D (d - m) : ℚ))
          = (S_time : ℚ) * ((((J.card - m : ℕ) : ℚ) / ((A - m : ℕ) : ℚ)) * (D (d - m) : ℚ)) := by ring
        _ ≤ (S_time : ℚ) * L := mul_le_mul_of_nonneg_left (hL_slice m hm) (Nat.cast_nonneg _))
    (Q₀ := ⊥) (fun _ _ => bot_le) hsep
  rw [multiBlockVF_filtDim_bot k blk w' hw' Λ hΛ] at hmain
  have hprod_w' : ∏ i : ι, (w' i : ℚ) = (S_time : ℚ) ^ Fintype.card ι * ∏ i : ι, (w i : ℚ) := by
    simp only [w', Nat.cast_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have hS_ne : (S_time : ℚ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hS_pos))
  refine (hmain.trans (mul_le_mul_of_nonneg_right (multiBlockVF_filtDeg_bot_le k blk w' hw' Λ hΛ) (pow_nonneg hL'0 _))).trans_eq ?_
  rw [hprod_w', mul_pow]; field_simp [hS_ne]

/-- Rational-weight multi-block filtration subspace `F_t` (`prefix.md` lines 5-8). -/
def multiBlockSubmoduleRat {k ι β : Type*} [Field k] [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (blk : ι → β) (w : ι → ℚ) (Λ : β → ℚ) (t : ℚ) : Submodule k (MvPolynomial ι k) where
  carrier := { p | ∀ α ∈ p.support, ∀ g : β,
    ∑ i ∈ Finset.univ.filter (fun i => blk i = g), w i * (α i : ℚ) ≤ t * Λ g }
  add_mem' {p q} hp hq α hα g := by
    rcases Finset.mem_union.mp (MvPolynomial.support_add hα) with h1 | h2
    · exact hp α h1 g
    · exact hq α h2 g
  zero_mem' α hα := by simp at hα
  smul_mem' c {p} hp α hα g := hp α (MvPolynomial.support_smul hα) g

/-- **Full Rational Multi-Block Prefix Lemma (`prefix.md` Eq. (1)).** -/
theorem multiblock_prefix_bound_rat {k : Type*} [Field k] [DecidableEq k] {ι β ι_site α : Type}
    [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] [DecidableEq ι_site]
    (blk : ι → β) (w : ι → ℚ) (hw : ∀ i, 0 < w i) (Λ : β → ℚ) (hΛ : ∀ g, 0 < Λ g)
    {J : Finset ι_site} {site word : ι_site → k} (hsite : Set.InjOn site (J : Set ι_site))
    {d A : ℕ} (hdA : d < A)
    {S : Finset α} {pt : α → (ι → k)} {poly : α → Polynomial k}
    (hinj : Set.InjOn poly (S : Set α))
    (hdeg : ∀ a ∈ S, (poly a).natDegree ≤ d)
    (hhits : ∀ a ∈ S, A ≤ (J.filter fun x => (poly a).eval (site x) = word x).card)
    {D : ℕ → ℚ} (hDnn : ∀ s ≤ d, 0 ≤ D s)
    {den : ℕ → MvPolynomial ι k} {num : ℕ → ℕ → MvPolynomial ι k}
    (hden_mem : ∀ s ≤ d, den s ∈ multiBlockSubmoduleRat blk w Λ (D s))
    (hnum_mem : ∀ s ≤ d, ∀ r, d - s ≤ r → r ≤ d → num s r ∈ multiBlockSubmoduleRat blk w Λ (D s))
    (hden_ne : ∀ s ≤ d, ∀ a ∈ S, MvPolynomial.eval (pt a) (den s) ≠ 0)
    (hclear : ∀ s ≤ d, ∀ r, d - s ≤ r → r ≤ d → ∀ a ∈ S,
      MvPolynomial.eval (pt a) (den s) * (poly a).coeff r = MvPolynomial.eval (pt a) (num s r))
    {L : ℚ} (hL_coord : ∀ i : ι, w i / Λ (blk i) ≤ L)
    (hL_slice : ∀ m ≤ d, ((J.card - m : ℕ) : ℚ) / ((A - m : ℕ) : ℚ) * D (d - m) ≤ L) :
    (S.card : ℚ) ≤
      ((Fintype.card ι).factorial : ℚ) *
        (∏ g : β, (Λ g ^ (Finset.univ.filter fun i : ι => blk i = g).card /
          (((Finset.univ.filter fun i : ι => blk i = g).card).factorial : ℚ))) *
        (L ^ Fintype.card ι / (∏ i : ι, w i)) := by
  classical
  let Qw : ℕ := ∏ i : ι, (w i).den; let QΛ : ℕ := ∏ g : β, (Λ g).den
  let QD : ℕ := ∏ s ∈ Finset.range (d + 1), (D s).den
  have hQw : 0 < Qw := Finset.prod_pos fun i _ => (w i).pos
  have hQΛ : 0 < QΛ := Finset.prod_pos fun g _ => (Λ g).pos
  have hQD : 0 < QD := Finset.prod_pos fun s _ => (D s).pos
  let wN : ι → ℕ := fun i => ((Qw * QΛ * QD : ℕ) * (w i)).num.toNat
  let ΛN : β → ℕ := fun g => ((Qw * QΛ : ℕ) * (Λ g)).num.toNat
  let DN : ℕ → ℕ := fun s => if s ≤ d then ((QD : ℚ) * D s).num.toNat else 0
  have hrat_nat : ∀ (q : ℚ) (M : ℕ), 0 ≤ q → (q.den ∣ M) → (((M : ℚ) * q).num.toNat : ℚ) = (M : ℚ) * q := by
    intro q M hq ⟨c, hc⟩
    have hmul : (M : ℚ) * q = ((c * q.num.toNat : ℕ) : ℚ) := by
      have hq_eq : q = (q.num.toNat : ℚ) / (q.den : ℚ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)]; exact (Rat.num_div_den q).symm
      conv_lhs => rw [hq_eq, hc, Nat.cast_mul]
      rw [Nat.cast_mul]; field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt q.pos)]
    rw [hmul, Rat.num_natCast, Int.toNat_natCast]
  have hwN_eq : ∀ i : ι, (wN i : ℚ) = ((Qw * QΛ * QD : ℕ) : ℚ) * w i := fun i =>
    hrat_nat (w i) (Qw * QΛ * QD) (le_of_lt (hw i))
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _) _)
  have hΛN_eq : ∀ g : β, (ΛN g : ℚ) = ((Qw * QΛ : ℕ) : ℚ) * Λ g := fun g =>
    hrat_nat (Λ g) (Qw * QΛ) (le_of_lt (hΛ g)) (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ g)) _)
  have hDN_eq : ∀ s ≤ d, (DN s : ℚ) = (QD : ℚ) * D s := fun s hs => by
    dsimp only [DN]; rw [ite_eq_left hs]
    exact hrat_nat (D s) QD (hDnn s hs) (Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (by omega)))
  have hwN_pos : ∀ i, 0 < wN i := fun i =>
    Nat.cast_pos.mp (show (0 : ℚ) < wN i by rw [hwN_eq i]; exact mul_pos (Nat.cast_pos.mpr (by positivity)) (hw i))
  have hΛN_pos : ∀ g, 0 < ΛN g := fun g =>
    Nat.cast_pos.mp (show (0 : ℚ) < ΛN g by rw [hΛN_eq g]; exact mul_pos (Nat.cast_pos.mpr (by positivity)) (hΛ g))
  have hconv : ∀ s ≤ d, ∀ p : MvPolynomial ι k, p ∈ multiBlockSubmoduleRat blk w Λ (D s) → p ∈ multiBlockSubmodule blk wN ΛN (DN s) :=
    fun s hs p hp => mem_multiBlockSubmodule.mpr fun α hα g => by
      have hcast : ((∑ i ∈ Finset.univ.filter (fun i => blk i = g), wN i * α i : ℕ) : ℚ) ≤ ((DN s * ΛN g : ℕ) : ℚ) := by
        push_cast; simp only [hwN_eq, hDN_eq s hs, hΛN_eq, Nat.cast_mul]
        calc ∑ i ∈ Finset.univ.filter (fun i => blk i = g), ((Qw : ℚ) * QΛ * QD * w i) * (α i : ℚ)
            = (Qw : ℚ) * QΛ * QD * ∑ i ∈ Finset.univ.filter (fun i => blk i = g), w i * (α i : ℚ) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ (Qw : ℚ) * QΛ * QD * (D s * Λ g) := mul_le_mul_of_nonneg_left (hp α hα g) (by positivity)
          _ = (QD : ℚ) * D s * ((Qw : ℚ) * QΛ * Λ g) := by ring
      exact_mod_cast hcast
  have hmain := multiblock_prefix_bound_nat blk wN hwN_pos ΛN hΛN_pos hsite hdA hinj hdeg hhits
    (D := DN) (den := den) (num := num) (fun s hs => hconv s hs _ (hden_mem s hs))
    (fun s hs r hr1 hr2 => hconv s hs _ (hnum_mem s hs r hr1 hr2)) hden_ne hclear (L := (QD : ℚ) * L)
    (fun i => by
      rw [hwN_eq i, hΛN_eq (blk i)]
      have hQwΛ : ((Qw * QΛ : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (mul_pos hQw hQΛ))
      rw [show (((Qw * QΛ * QD : ℕ) : ℚ) * w i) / (((Qw * QΛ : ℕ) : ℚ) * Λ (blk i)) = (QD : ℚ) * (w i / Λ (blk i)) by
        push_cast; field_simp [hQwΛ]]
      exact mul_le_mul_of_nonneg_left (hL_coord i) (Nat.cast_nonneg _))
    (fun m hm => by rw [hDN_eq (d - m) (Nat.sub_le d m)]; nlinarith [hL_slice m hm, Nat.cast_nonneg (α := ℚ) QD])
  refine hmain.trans_eq ?_
  have hprod_Λ : ∏ g : β, ((ΛN g : ℚ) ^ (Finset.univ.filter fun i : ι => blk i = g).card /
        (((Finset.univ.filter fun i : ι => blk i = g).card).factorial : ℚ)) =
      ((Qw * QΛ : ℕ) : ℚ) ^ Fintype.card ι *
        ∏ g : β, (Λ g ^ (Finset.univ.filter fun i : ι => blk i = g).card /
          (((Finset.univ.filter fun i : ι => blk i = g).card).factorial : ℚ)) := by
    simp only [hΛN_eq, mul_pow, mul_div_assoc, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, card_fiberwise_eq blk]
  have hprod_w : ∏ i : ι, (wN i : ℚ) = ((Qw * QΛ : ℕ) : ℚ) ^ Fintype.card ι * (QD : ℚ) ^ Fintype.card ι * ∏ i : ι, w i := by
    simp only [hwN_eq, Nat.cast_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]; ring
  rw [hprod_Λ, hprod_w, mul_pow]
  have h1 : ((Qw * QΛ : ℕ) : ℚ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (mul_pos hQw hQΛ)))
  have h2 : (QD : ℚ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hQD))
  field_simp [h1, h2]

/-- **One-Block Weighted Prefix Lemma (`prefix.md` Eq. (1) for one block, ZERO characteristic
or algebraic-closure restriction):** `(S.card : ℚ) ≤ L ^ (Fintype.card ι) / ∏ i, w i`. -/
theorem oneblock_prefix_bound {k : Type*} [Field k] [DecidableEq k] {ι ι_site α : Type}
    [Fintype ι] [DecidableEq ι] [DecidableEq ι_site]
    (w : ι → ℚ) (hw : ∀ i, 0 < w i)
    {J : Finset ι_site} {site word : ι_site → k} (hsite : Set.InjOn site (J : Set ι_site))
    {d A : ℕ} (hdA : d < A)
    {S : Finset α} {pt : α → (ι → k)} {poly : α → Polynomial k}
    (hinj : Set.InjOn poly (S : Set α))
    (hdeg : ∀ a ∈ S, (poly a).natDegree ≤ d)
    (hhits : ∀ a ∈ S, A ≤ (J.filter fun x => (poly a).eval (site x) = word x).card)
    {D : ℕ → ℚ} (hDnn : ∀ s ≤ d, 0 ≤ D s)
    {den : ℕ → MvPolynomial ι k} {num : ℕ → ℕ → MvPolynomial ι k}
    (hden_mem : ∀ s ≤ d, ∀ α ∈ (den s).support, ∑ i : ι, w i * (α i : ℚ) ≤ D s)
    (hnum_mem : ∀ s ≤ d, ∀ r, d - s ≤ r → r ≤ d → ∀ α ∈ (num s r).support, ∑ i : ι, w i * (α i : ℚ) ≤ D s)
    (hden_ne : ∀ s ≤ d, ∀ a ∈ S, MvPolynomial.eval (pt a) (den s) ≠ 0)
    (hclear : ∀ s ≤ d, ∀ r, d - s ≤ r → r ≤ d → ∀ a ∈ S,
      MvPolynomial.eval (pt a) (den s) * (poly a).coeff r = MvPolynomial.eval (pt a) (num s r))
    {L : ℚ} (hL_coord : ∀ i : ι, w i ≤ L)
    (hL_slice : ∀ m ≤ d, ((J.card - m : ℕ) : ℚ) / ((A - m : ℕ) : ℚ) * D (d - m) ≤ L) :
    (S.card : ℚ) ≤ L ^ Fintype.card ι / (∏ i : ι, w i) := by
  have h := multiblock_prefix_bound_rat (k := k) (blk := fun _ : ι => ()) w hw
    (Λ := fun _ : Unit => (1 : ℚ)) (fun _ => zero_lt_one) hsite hdA hinj hdeg hhits hDnn
    (den := den) (num := num) (fun s hs α hα _ => by simpa using hden_mem s hs α hα)
    (fun s hs r hr1 hr2 α hα _ => by simpa using hnum_mem s hs r hr1 hr2 α hα)
    hden_ne hclear (fun i => by simpa using hL_coord i) hL_slice
  have hfac_ne : ((Fintype.card ι).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simpa [Finset.filter_true_of_mem, mul_inv_cancel₀ hfac_ne] using h

private lemma mapDomain_some_apply {σ : Type*} [DecidableEq σ] (u : σ →₀ ℕ) (i : σ) :
    u.mapDomain some (some i) = u i := by
  rw [Finsupp.mapDomain_apply, Finsupp.sum_eq_single i (fun j _ hji => by simp [hji]) (fun _ => by simp)]
  simp

private lemma optionEquivLeft_rename_some {k σ : Type*} [CommSemiring k] (f : MvPolynomial σ k) :
    MvPolynomial.optionEquivLeft k σ (MvPolynomial.rename some f) = Polynomial.C f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.optionEquivLeft_C]
  | add x y hx hy => rw [map_add, map_add, Polynomial.C_add, hx, hy]
  | mul_X x i hx => simp [hx, MvPolynomial.optionEquivLeft_X_some]

private lemma optionEquivLeft_monomial {k σ : Type*} [CommSemiring k] [DecidableEq σ]
    (α : Option σ →₀ ℕ) (c : k) :
    MvPolynomial.optionEquivLeft k σ (MvPolynomial.monomial α c) =
      Polynomial.monomial (α none) (MvPolynomial.monomial (α.comapDomain some (Option.some_injective σ).injOn) c) := by
  have hsplit : α = Finsupp.single none (α none) + (α.comapDomain some (Option.some_injective σ).injOn).mapDomain some := by
    ext x; cases x with
    | none => simp [Finsupp.mapDomain_of_notMem_range]
    | some i => simp [mapDomain_some_apply]
  conv_lhs => rw [hsplit, ← one_mul c, ← MvPolynomial.monomial_mul_monomial, ← MvPolynomial.rename_monomial,
    ← MvPolynomial.X_pow_eq_monomial]
  rw [map_mul, map_pow, MvPolynomial.optionEquivLeft_X_none, optionEquivLeft_rename_some,
    mul_comm, Polynomial.C_mul_X_pow_eq_monomial]

private lemma coeff_coeff_optionEquivLeft {k σ : Type*} [CommSemiring k] [DecidableEq σ]
    (p : MvPolynomial (Option σ) k) (a : ℕ) (u : σ →₀ ℕ) :
    ((MvPolynomial.optionEquivLeft k σ p).coeff a).coeff u =
      p.coeff (Finsupp.single none a + u.mapDomain some) := by
  induction p using MvPolynomial.induction_on' with
  | add x y hx hy => simp [map_add, hx, hy]
  | monomial α c =>
    rw [optionEquivLeft_monomial, Polynomial.coeff_monomial, Finsupp.single_apply, MvPolynomial.coeff_monomial]
    by_cases ha : α none = a
    · rw [ite_eq_left ha, MvPolynomial.coeff_monomial]
      by_cases hu : α.comapDomain some (Option.some_injective σ).injOn = u
      · rw [ite_eq_left hu, ite_eq_left]
        ext x; cases x with
        | none => simp [ha, Finsupp.mapDomain_of_notMem_range]
        | some i =>
          have hi := congrArg (fun f : σ →₀ ℕ => f i) hu
          simp [mapDomain_some_apply, ← hi]
      · rw [ite_eq_right hu, ite_eq_right]
        intro hEq; apply hu; ext i
        simpa [mapDomain_some_apply] using congrArg (fun f : Option σ →₀ ℕ => f (some i)) hEq
    · rw [ite_eq_right ha, ite_eq_right fun hEq => ha (by
        simpa [Finsupp.mapDomain_of_notMem_range] using congrArg (fun f : Option σ →₀ ℕ => f none) hEq)]
      simp

/-- Cylinder coordinate weight: `X none` has weight `b` and every `X (some i)` has weight `1`. -/
def cylWeight {σ : Type*} (b : ℕ) : Option σ → ℕ := Option.elim' b (fun _ => 1)

/-- **Weighted Cylinder `U × A^1_b` Prefix Lemma (`local.md` line 102):**
On a cylinder over an irreducible affine component `P_U : Ideal (MvPolynomial σ k)` with one
extra free coordinate `X none` of weight `b ≥ 1` and low coordinates `X (some i)` of weight `1`,
proves `(S.card : ℚ) ≤ (affineDegree P_U / b) * L ^ (dim U + 1)`. -/
theorem cylinder_prefix_bound {k : Type*} [Field k] [DecidableEq k] {σ ι_site α : Type}
    [Fintype σ] [DecidableEq σ] [DecidableEq ι_site]
    {P_U : Ideal (MvPolynomial σ k)} [P_U.IsPrime] {b : ℕ} (hb : 1 ≤ b)
    {J : Finset ι_site} {site word : ι_site → k} (hsite : Set.InjOn site (J : Set ι_site))
    {d A : ℕ} (hdA : d < A)
    {S : Finset α} {pt_low : α → (σ → k)} {pt_free : α → k} {poly : α → Polynomial k}
    (hlow_van : ∀ a ∈ S, ∀ f ∈ P_U, MvPolynomial.eval (pt_low a) f = 0)
    (hinj : Set.InjOn poly (S : Set α))
    (hdeg : ∀ a ∈ S, (poly a).natDegree ≤ d)
    (hhits : ∀ a ∈ S, A ≤ (J.filter fun x => (poly a).eval (site x) = word x).card)
    {D : ℕ → ℕ} {den : ℕ → MvPolynomial (Option σ) k} {num : ℕ → ℕ → MvPolynomial (Option σ) k}
    (hden_mem : ∀ s ≤ d, ∀ α ∈ (den s).support, ∑ i : Option σ, cylWeight b i * α i ≤ D s)
    (hnum_mem : ∀ s ≤ d, ∀ r, d - s ≤ r → r ≤ d → ∀ α ∈ (num s r).support, ∑ i : Option σ, cylWeight b i * α i ≤ D s)
    (hden_ne : ∀ s ≤ d, ∀ a ∈ S, MvPolynomial.eval (Option.elim' (pt_free a) (pt_low a)) (den s) ≠ 0)
    (hclear : ∀ s ≤ d, ∀ r, d - s ≤ r → r ≤ d → ∀ a ∈ S,
      MvPolynomial.eval (Option.elim' (pt_free a) (pt_low a)) (den s) * (poly a).coeff r =
        MvPolynomial.eval (Option.elim' (pt_free a) (pt_low a)) (num s r))
    {L : ℚ} (hLb : (b : ℚ) ≤ L)
    (hL_slice : ∀ m ≤ d, ((J.card - m : ℕ) : ℚ) / ((A - m : ℕ) : ℚ) * (D (d - m) : ℚ) ≤ L) :
    (S.card : ℚ) ≤
      (MvPolynomial.affineDegree P_U / (b : ℚ)) *
        L ^ ((MvPolynomial.affineHilbertPolynomial P_U).natDegree + 1) := by
  classical
  have hw_pos : ∀ i : Option σ, 0 < cylWeight b i := fun i => by
    cases i with | none => simp [cylWeight]; omega | some _ => simp [cylWeight]
  let VF := multiBlockVF k (fun _ : Option σ => ()) (cylWeight b) hw_pos (fun _ : Unit => 1) (fun _ => Nat.one_pos)
  let P_cyl : Ideal (MvPolynomial (Option σ) k) := P_U.map (MvPolynomial.rename some)
  let e_cyl : MvPolynomial (Option σ) k →ₐ[k] Polynomial (MvPolynomial σ k ⧸ P_U) :=
    MvPolynomial.aeval (Option.elim' Polynomial.X (fun i => Polynomial.C (Ideal.Quotient.mk P_U (MvPolynomial.X i))))
  have hren_cyl : ∀ f : MvPolynomial σ k, e_cyl (MvPolynomial.rename some f) = Polynomial.C (Ideal.Quotient.mk P_U f) := fun f => by
    induction f using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.rename_C, MvPolynomial.aeval_C]; rfl
    | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | mul_X _ _ hx => simp [e_cyl, hx]
  have he_opt : ∀ p : MvPolynomial (Option σ) k, e_cyl p = (MvPolynomial.optionEquivLeft k σ p).map (Ideal.Quotient.mk P_U) := fun p => by
    induction p using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.optionEquivLeft_C, Polynomial.map_C, MvPolynomial.aeval_C]; rfl
    | add _ _ hx hy => rw [map_add, map_add, Polynomial.map_add, hx, hy]
    | mul_X _ i hx =>
      rw [map_mul, map_mul, Polynomial.map_mul, hx]
      cases i <;> simp [e_cyl, MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some]
  have hp_decomp : ∀ p : MvPolynomial (Option σ) k,
      p = ∑ n ∈ (MvPolynomial.optionEquivLeft k σ p).support,
        MvPolynomial.rename some ((MvPolynomial.optionEquivLeft k σ p).coeff n) * MvPolynomial.X none ^ n := fun p => by
    apply (MvPolynomial.optionEquivLeft k σ).injective
    conv_lhs => rw [Polynomial.as_sum_support (MvPolynomial.optionEquivLeft k σ p)]
    rw [map_sum]; refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul, map_pow, optionEquivLeft_rename_some, MvPolynomial.optionEquivLeft_X_none, Polynomial.C_mul_X_pow_eq_monomial]
  have hker_eq : RingHom.ker e_cyl.toRingHom = P_cyl := by
    apply le_antisymm
    · intro p hp; rw [hp_decomp p]
      refine Ideal.sum_mem P_cyl fun n _ => Ideal.mul_mem_right _ P_cyl (Ideal.mem_map_of_mem _ ?_)
      have hp0 : e_cyl p = 0 := hp
      exact Ideal.Quotient.eq_zero_iff_mem.mp (by rw [← Polynomial.coeff_map, ← he_opt p, hp0, Polynomial.coeff_zero])
    · dsimp only [P_cyl]; rw [Ideal.map_le_iff_le_comap]
      intro f hf; change e_cyl (MvPolynomial.rename some f) = 0
      rw [hren_cyl, Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero]
  have : IsDomain (MvPolynomial σ k ⧸ P_U) := Ideal.Quotient.isDomain P_U
  have : P_cyl.IsPrime := hker_eq ▸ RingHom.ker_isPrime e_cyl.toRingHom
  set j := (MvPolynomial.affineHilbertPolynomial P_U).natDegree
  have hdim_cyl : VF.filtDim P_cyl = j + 1 := by
    have : Finite VF.τ := VF.hτ
    let φ : MvPolynomial (Option σ) k →ₐ[k] MvPolynomial σ k := MvPolynomial.aeval (Option.elim' 0 MvPolynomial.X)
    have hφ_ren : ∀ f : MvPolynomial σ k, φ (MvPolynomial.rename some f) = f := fun f => by
      induction f using MvPolynomial.induction_on with
      | C a => simp [φ]
      | add _ _ hx hy => rw [map_add, map_add, hx, hy]
      | mul_X _ i hx => rw [map_mul, map_mul, MvPolynomial.rename_X, hx, MvPolynomial.aeval_X]; rfl
    have hcomap_eq : P_U.comap φ.toRingHom = P_cyl ⊔ Ideal.span {MvPolynomial.X none} := by
      apply le_antisymm
      · intro p hp; rw [hp_decomp p]
        refine Ideal.sum_mem _ fun n _ => ?_
        cases n with
        | zero =>
          rw [pow_zero, mul_one]
          have h0 : φ p = (MvPolynomial.optionEquivLeft k σ p).coeff 0 := by
            conv_lhs => rw [hp_decomp p]; rw [map_sum]
            by_cases h0s : 0 ∈ (MvPolynomial.optionEquivLeft k σ p).support
            · rw [Finset.sum_eq_single 0 (fun m _ hm0 => by rw [map_mul, map_pow, MvPolynomial.aeval_X, Option.elim'_none, zero_pow hm0, mul_zero])
                (fun h => (h h0s).elim)]; simp [hφ_ren]
            · rw [Polynomial.notMem_support_iff.mp h0s]
              exact Finset.sum_eq_zero fun m hm => by rw [map_mul, map_pow, MvPolynomial.aeval_X, Option.elim'_none, zero_pow (fun h => h0s (h ▸ hm)), mul_zero]
          exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (h0 ▸ hp))
        | succ m =>
          rw [pow_succ']; exact Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)))
      · refine sup_le ?_ ((Ideal.span_singleton_le_iff_mem _).mpr (by simp [Ideal.mem_comap, φ]))
        dsimp only [P_cyl]; rw [Ideal.map_le_iff_le_comap]
        intro f hf; change φ (MvPolynomial.rename some f) ∈ P_U; rw [hφ_ren]; exact hf
    have hX_not : MvPolynomial.X none ∉ P_cyl := fun hmem => by
      have h0 : e_cyl (MvPolynomial.X none) = 0 := by rw [← hker_eq] at hmem; exact hmem
      simp [e_cyl] at h0
    have hmin_self : P_cyl ⊔ Ideal.span {MvPolynomial.X none} ∈ (P_cyl ⊔ Ideal.span {MvPolynomial.X none}).minimalPrimes :=
      ⟨⟨hcomap_eq ▸ Ideal.comap_isPrime φ.toRingHom P_U, le_rfl⟩, fun _ h _ => h.2⟩
    have hdrop := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hX_not hmin_self
    have hcomap_deg : (MvPolynomial.affineHilbertPolynomial (P_cyl ⊔ Ideal.span {MvPolynomial.X none})).natDegree = j := by
      rw [← hcomap_eq]; exact MvPolynomial.natDegree_affineHilbertPolynomial_comap_of_surjective φ (fun f => ⟨MvPolynomial.rename some f, hφ_ren f⟩) P_U
    have hsame := MvPolynomial.natDegree_affineHilbertPolynomial_comap_of_surjective VF.algHom VF.surj P_cyl
    exact hsame.trans (by omega)
  -- Upper bound `VF.filtHilbert P_cyl n ≤ ∑ a ≤ n/b, H(P_U, n - b*a)` via an injective linear map!
  have hhilb_cyl : ∀ n : ℕ,
      VF.filtHilbert P_cyl n ≤ ∑ a ∈ Finset.range (n / b + 1), MvPolynomial.affineHilbertFunction P_U (n - b * a) := fun n => by
    let lift_e : (MvPolynomial (Option σ) k ⧸ P_cyl) →ₐ[k] Polynomial (MvPolynomial σ k ⧸ P_U) :=
      Ideal.Quotient.liftₐ P_cyl e_cyl (fun p hp => by rw [← hker_eq] at hp; exact hp)
    have hlift_inj : Function.Injective lift_e := by
      rw [injective_iff_map_eq_zero]; intro z hz
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hker_eq ▸ hz)
    have hlift_mem : ∀ z ∈ (VF.F n).map (Ideal.Quotient.mkₐ k P_cyl).toLinearMap,
        (∀ a : ℕ, (lift_e z).coeff a ∈ MvPolynomial.quotientDegreeLE P_U (n - b * a)) ∧
        (∀ a : ℕ, n / b < a → (lift_e z).coeff a = 0) := by
      rintro _ ⟨p, hp, rfl⟩
      change (∀ a, (e_cyl p).coeff a ∈ _) ∧ ∀ a, n / b < a → (e_cyl p).coeff a = 0
      rw [he_opt p]; set qp := MvPolynomial.optionEquivLeft k σ p
      have hqp_deg : ∀ a, ∀ u ∈ (qp.coeff a).support, b * a + u.sum (fun _ e => e) ≤ n := fun a u hu => by
        let α : Option σ →₀ ℕ := Finsupp.single none a + u.mapDomain some
        have hα_supp : α ∈ p.support := MvPolynomial.mem_support_iff.mpr
          (by rw [← coeff_coeff_optionEquivLeft p a u]; exact MvPolynomial.mem_support_iff.mp hu)
        have hwt := mem_multiBlockSubmodule.mp hp α hα_supp ()
        simp only [mul_one] at hwt
        have hsum_α : ∑ i : Option σ, cylWeight b i * α i = b * a + u.sum (fun _ e => e) := by
          rw [Fintype.sum_option]
          have hnone : α none = a := by simp [α, Finsupp.mapDomain_of_notMem_range]
          have hsome : ∀ i : σ, α (some i) = u i := fun i => by simp [α, mapDomain_some_apply]
          simp only [cylWeight, Option.elim'_none, Option.elim'_some, one_mul, hnone, hsome]
          congr 1; exact (Finsupp.sum_fintype u (fun _ e => e) (fun _ => rfl)).symm
        rw [Finset.filter_true, hsum_α] at hwt; exact hwt
      refine ⟨fun a => by
        rw [Polynomial.coeff_map]
        refine MvPolynomial.mk_mem_quotientDegreeLE ?_
        unfold MvPolynomial.totalDegree
        exact Finset.sup_le fun u hu => by have := hqp_deg a u hu; omega,
      fun a ha => by
        rw [Polynomial.coeff_map]
        have hzero : qp.coeff a = 0 := by
          ext u; rw [AddMonoidAlgebra.coeff_zero]; by_contra hne
          have := hqp_deg a u (MvPolynomial.mem_support_iff.mpr hne)
          have hgt : n < b * a := by have := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mp ha; linarith
          omega
        rw [hzero, map_zero]⟩
    let φ_hilb : ((VF.F n).map (Ideal.Quotient.mkₐ k P_cyl).toLinearMap) →ₗ[k]
        ((a : Fin (n / b + 1)) → MvPolynomial.quotientDegreeLE P_U (n - b * a.val)) :=
      { toFun := fun z a => ⟨(lift_e z.1).coeff a.val, (hlift_mem z.1 z.2).1 a.val⟩
        map_add' := fun x y => by ext a; simp [map_add]
        map_smul' := fun c x => by ext a; simp [map_smul] }
    have hφ_inj : Function.Injective φ_hilb := fun x y hxy => Subtype.ext (hlift_inj (by
      ext a; by_cases ha : a < n / b + 1
      · exact congrArg (fun f => (f ⟨a, ha⟩).1) hxy
      · rw [(hlift_mem x.1 x.2).2 a (by omega), (hlift_mem y.1 y.2).2 a (by omega)]))
    have : Module.Finite k (VF.F n) := VF.moduleFinite_F n
    have hle := LinearMap.finrank_le_finrank_of_injective hφ_inj
    rw [Module.finrank_pi_fintype, Fin.sum_univ_eq_sum_range (fun a => Module.finrank k (MvPolynomial.quotientDegreeLE P_U (n - b * a)))] at hle
    exact hle
  -- Bound `VF.filtDeg P_cyl ≤ affineDegree P_U / b` via `sum_sub_mul_pow_le`!
  have hdeg_cyl : VF.filtDeg P_cyl ≤ MvPolynomial.affineDegree P_U / (b : ℚ) := by
    obtain ⟨N₀, hN₀⟩ := MvPolynomial.exists_eval_affineHilbertPolynomial P_U
    let a_U : ℚ := (MvPolynomial.affineHilbertPolynomial P_U).coeff j
    have ha_U_nn : 0 ≤ a_U := by
      have := MvPolynomial.affineDegree_nonneg P_U
      rw [MvPolynomial.affineDegree, Polynomial.leadingCoeff] at this
      exact nonneg_of_mul_nonneg_right this (by positivity)
    let K_U : ℚ := ∑ r ∈ Finset.range j, |(MvPolynomial.affineHilbertPolynomial P_U).coeff r|
    have hK_nn : 0 ≤ K_U := Finset.sum_nonneg fun _ _ => abs_nonneg _
    let C_lo : ℚ := (N₀ + 1 : ℚ) * (MvPolynomial.affineHilbertFunction P_U N₀ : ℚ)
    let U_cyl : Polynomial ℚ :=
      Polynomial.C (a_U / (((j + 1 : ℕ) : ℚ) * (b : ℚ))) * (Polynomial.X + Polynomial.C (b : ℚ)) ^ (j + 1) +
        Polynomial.C (K_U + C_lo + 1) * (Polynomial.X + 1) ^ j
    have hU_deg : U_cyl.natDegree ≤ j + 1 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_pow_le.trans (by
          have : (Polynomial.X + Polynomial.C (b : ℚ)).natDegree ≤ 1 :=
            (Polynomial.natDegree_add_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp))
          simpa using Nat.mul_le_mul_left (j + 1) this)))
        ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_pow_le.trans (by
          have : (Polynomial.X + 1 : Polynomial ℚ).natDegree ≤ 1 :=
            (Polynomial.natDegree_add_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp))
          exact (Nat.mul_le_mul_left j this).trans (by omega)))))
    have hU_coeff : U_cyl.coeff (j + 1) = a_U / (((j + 1 : ℕ) : ℚ) * (b : ℚ)) := by
      have hm : (Polynomial.X + Polynomial.C (b : ℚ)).Monic := Polynomial.monic_X_add_C _
      have hd1 : ((Polynomial.X + Polynomial.C (b : ℚ)) ^ (j + 1)).natDegree = j + 1 := by
        rw [hm.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
      have hc1 : ((Polynomial.X + Polynomial.C (b : ℚ)) ^ (j + 1)).coeff (j + 1) = 1 := by
        have hlc := (hm.pow (j + 1)).leadingCoeff; rwa [Polynomial.leadingCoeff, hd1] at hlc
      have hd2 : (Polynomial.C (K_U + C_lo + 1) * (Polynomial.X + 1) ^ j).natDegree < j + 1 :=
        (Polynomial.natDegree_C_mul_le _ _).trans_lt (Polynomial.natDegree_pow_le.trans_lt (by
          have : (Polynomial.X + 1 : Polynomial ℚ).natDegree ≤ 1 :=
            (Polynomial.natDegree_add_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp))
          exact (Nat.mul_le_mul_left j this).trans_lt (by omega)))
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, hc1, mul_one, Polynomial.coeff_eq_zero_of_natDegree_lt hd2, add_zero]
    have hev_cyl : ∀ᶠ n : ℕ in Filter.atTop, (VF.filtHilbert P_cyl n : ℚ) ≤ U_cyl.eval (n : ℚ) := by
      rw [Filter.eventually_atTop]; refine ⟨1, fun n _ => ?_⟩
      refine (Nat.cast_le.mpr (hhilb_cyl n)).trans ?_; rw [Nat.cast_sum]
      have hterm : ∀ a ∈ Finset.range (n / b + 1),
          (MvPolynomial.affineHilbertFunction P_U (n - b * a) : ℚ) ≤
            a_U * ((n - b * a : ℕ) : ℚ) ^ j + K_U * ((n + 1 : ℕ) : ℚ) ^ (j - 1) +
              (if n - b * a < N₀ then (MvPolynomial.affineHilbertFunction P_U N₀ : ℚ) else 0) := fun a _ => by
        by_cases hlt : n - b * a < N₀
        · rw [ite_eq_left hlt]
          have h1 := MvPolynomial.affineHilbertFunction_mono P_U hlt.le
          have h2 : (0 : ℚ) ≤ a_U * ((n - b * a : ℕ) : ℚ) ^ j + K_U * ((n + 1 : ℕ) : ℚ) ^ (j - 1) := by positivity
          linarith [(Nat.cast_le (α := ℚ)).mpr h1]
        · rw [ite_eq_right hlt, add_zero, ← hN₀ (n - b * a) (Nat.le_of_not_lt hlt),
            Polynomial.eval_eq_sum_range' (Nat.lt_succ_self j), Finset.sum_range_succ]
          have hlo : ∑ r ∈ Finset.range j, (MvPolynomial.affineHilbertPolynomial P_U).coeff r * ((n - b * a : ℕ) : ℚ) ^ r ≤
              K_U * ((n + 1 : ℕ) : ℚ) ^ (j - 1) := by
            refine (Finset.sum_le_sum fun r hr => ?_).trans_eq (Finset.sum_mul ..).symm
            have hrj : r < j := Finset.mem_range.mp hr
            have hle1 : ((n - b * a : ℕ) : ℚ) ≤ ((n + 1 : ℕ) : ℚ) := by exact_mod_cast (Nat.sub_le n (b * a)).trans (Nat.le_succ n)
            have hge1 : (1 : ℚ) ≤ ((n + 1 : ℕ) : ℚ) := by exact_mod_cast (show 1 ≤ n + 1 by omega)
            exact ((mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hle1 r) (abs_nonneg _))).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hge1 (by omega)) (abs_nonneg _))
          linarith
      have hsum1 := Finset.sum_le_sum hterm
      simp only [Finset.sum_add_distrib] at hsum1
      rw [← Finset.mul_sum] at hsum1
      have hpow_tele : ∑ a ∈ Finset.range (n / b + 1), ((n - b * a : ℕ) : ℚ) ^ j ≤
          ((n + b : ℕ) : ℚ) ^ (j + 1) / (((j + 1 : ℕ) : ℚ) * (b : ℚ)) := by
        rw [le_div_iff₀' (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos j)) (Nat.cast_pos.mpr (by omega)))]
        simpa using sum_sub_mul_pow_le (m := j) (w := b) (B := n) (C := 0) (Nat.mul_div_le n b)
      have hsum_err1 : ∑ _a ∈ Finset.range (n / b + 1), K_U * ((n + 1 : ℕ) : ℚ) ^ (j - 1) ≤ K_U * ((n + 1 : ℕ) : ℚ) ^ j := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hcnt : ((n / b + 1 : ℕ) : ℚ) ≤ ((n + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.add_le_add_right (Nat.div_le_self n b) 1
        cases hj_eq : j with
        | zero => simp [K_U, hj_eq]
        | succ j' =>
          rw [Nat.add_sub_cancel, pow_succ']
          exact (mul_le_mul_of_nonneg_right hcnt (by positivity)).trans_eq (by ring)
      have hsum_err2 : ∑ a ∈ Finset.range (n / b + 1),
            (if n - b * a < N₀ then (MvPolynomial.affineHilbertFunction P_U N₀ : ℚ) else 0) ≤ C_lo * ((n + 1 : ℕ) : ℚ) ^ j := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hflt_card : ((Finset.range (n / b + 1)).filter fun a => n - b * a < N₀).card ≤ N₀ + 1 := by
          set qnb := n / b
          refine (Finset.card_le_card (t := Finset.Icc (qnb - N₀) qnb) fun a ha => ?_).trans (by rw [Nat.card_Icc]; omega)
          obtain ⟨hr, hlt⟩ := Finset.mem_filter.mp ha
          have ha_le : a ≤ qnb := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hba_lt : b * (qnb - a) < N₀ := by
            rw [Nat.mul_sub_left_distrib b qnb a]
            have h1 : b * qnb ≤ n := Nat.mul_div_le n b
            have h2 : b * a ≤ b * qnb := Nat.mul_le_mul_left b ha_le
            omega
          have hdiff_lt : qnb - a < N₀ := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hb) hba_lt
          exact Finset.mem_Icc.mpr ⟨by omega, ha_le⟩
        have h1 : (((Finset.range (n / b + 1)).filter fun a => n - b * a < N₀).card : ℚ) *
            (MvPolynomial.affineHilbertFunction P_U N₀ : ℚ) ≤ C_lo :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hflt_card) (Nat.cast_nonneg _)
        have hpow_ge1 : (1 : ℚ) ≤ ((n + 1 : ℕ) : ℚ) ^ j := one_le_pow₀ (by exact_mod_cast (show 1 ≤ n + 1 by omega))
        have hC_nn : 0 ≤ C_lo := by dsimp only [C_lo]; positivity
        nlinarith
      have hU_ev : U_cyl.eval (n : ℚ) = a_U * (((n + b : ℕ) : ℚ) ^ (j + 1) / (((j + 1 : ℕ) : ℚ) * (b : ℚ))) +
          (K_U + C_lo + 1) * ((n + 1 : ℕ) : ℚ) ^ j := by
        simp only [U_cyl, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_one, Nat.cast_add, Nat.cast_one]; ring
      rw [hU_ev]
      have h1 := mul_le_mul_of_nonneg_left hpow_tele ha_U_nn
      have hpow_nn : (0 : ℚ) ≤ ((n + 1 : ℕ) : ℚ) ^ j := by positivity
      linarith
    have hle := VF.filtDeg_le_of_eventually_filtHilbert_le P_cyl (hdim_cyl.symm ▸ hU_deg) hev_cyl
    rw [hdim_cyl, hU_coeff] at hle
    have hfac : ((j + 1).factorial : ℚ) = ((j + 1 : ℕ) : ℚ) * (j.factorial : ℚ) := by rw [Nat.factorial_succ, Nat.cast_mul]
    have haff : MvPolynomial.affineDegree P_U = (j.factorial : ℚ) * a_U := by rw [MvPolynomial.affineDegree, Polynomial.leadingCoeff]
    refine hle.trans_eq ?_; rw [hfac, haff]
    field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j), Nat.cast_ne_zero.mpr (by omega : b ≠ 0)]
  let ev : α → (MvPolynomial (Option σ) k →ₐ[k] k) := fun a => MvPolynomial.aeval (Option.elim' (pt_free a) (pt_low a))
  have hL0 : 0 ≤ L := (Nat.cast_nonneg b).trans hLb
  have hPcyl_sub : ∀ a ∈ S, P_cyl ≤ RingHom.ker (ev a).toRingHom := fun a ha => by
    dsimp only [P_cyl]; rw [Ideal.map_le_iff_le_comap]
    intro f hf; change ev a (MvPolynomial.rename some f) = 0
    have hren : ev a (MvPolynomial.rename some f) = MvPolynomial.eval (pt_low a) f := by
      dsimp only [ev]; rw [MvPolynomial.aeval_rename]; rfl
    rw [hren]; exact hlow_van a ha f hf
  have hsep : ∀ P : Ideal (MvPolynomial (Option σ) k), P.IsPrime → P_cyl ≤ P → 1 ≤ VF.filtDim P →
      ∀ a ∈ S, P ≤ RingHom.ker (ev a).toRingHom →
        ∃ t : ℕ, (t : ℚ) ≤ L ∧ ∃ g ∈ VF.F t, g ∉ P ∧ ev a g = 0 := fun P hPp _ hdim a _ hPa => by
    have : P.IsPrime := hPp
    refine exists_sep_cut_of_adjoin_eq_top VF (L := L)
      (sep := Set.range (MvPolynomial.X : Option σ → MvPolynomial (Option σ) k))
      ?_ (MvPolynomial.adjoin_range_X (R := k) (σ := Option σ)) hdim (ev a)
    rintro _ ⟨i, rfl⟩
    refine ⟨cylWeight b i, ?_, mem_multiBlockSubmodule.mpr fun α hα _ => ?_⟩
    · cases i with
      | none => simpa [cylWeight] using hLb
      | some _ => simpa [cylWeight] using ((by exact_mod_cast hb : (1 : ℚ) ≤ (b : ℚ)).trans hLb)
    · have hα_eq : α = Finsupp.single i 1 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hα)
      subst hα_eq; simp [Finset.filter_true_of_mem, Finsupp.single_apply]
  have hmain := filtered_prefix_bound_on_prime VF hsite hdA hinj hdeg hhits
    (D := D) (den := den) (num := num)
    (fun s hs => mem_multiBlockSubmodule.mpr fun α hα _ => by simpa [Finset.filter_true_of_mem] using hden_mem s hs α hα)
    (fun s hs r hr1 hr2 => mem_multiBlockSubmodule.mpr fun α hα _ => by
      simpa [Finset.filter_true_of_mem] using hnum_mem s hs r hr1 hr2 α hα)
    (fun s hs a ha => by simpa [ev] using hden_ne s hs a ha)
    (fun s hs r hr1 hr2 a ha => by simpa [ev] using hclear s hs r hr1 hr2 a ha)
    hL0 hL_slice (Q₀ := P_cyl) hPcyl_sub hsep
  rw [hdim_cyl] at hmain
  exact hmain.trans (mul_le_mul_of_nonneg_right hdeg_cyl (pow_nonneg hL0 _))

end MultiBlockAndCylinder

end

end Koala7065.QuadPrefixSlice

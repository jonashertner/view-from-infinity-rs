import ArkLib.ToMathlib.RingTheory.MvPolynomial.AffineHilbertPurity
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false

/-!
# Weighted `(u, v, w)` Isolated-Point Bezout in `A^3_E` (`QuadWeightedBezout7065.lean`)

Self-contained algebraic-geometric engine formalizing the weighted `(u, v, w)` isolated-point
Bezout theorem (`monic.md` and `ordinary.md`) over any algebraically closed field `E`:

- `pointKer3`, `wdeg3`, translation `shift3`, power pullback `powPull3`, exact separable root count
  `card_powRoots_eq`, 20-line integral incomparability `isMinimalPrime_powPull3`, and 3-cut affine
  Bezout via `MvPolynomial.principalCut_sum_affineDegree_minimalPrimes_le`.
- Exports BOTH `weighted_iso_card_le_family` (`u * v * w * T.card <= d0 * D * D`) for arbitrary
  ideal families (used by `QuadOrdinary7065.lean` with `(1, 2, 3)`) AND `weighted_iso_card_le_three`
  (`u * v * w * T.card <= d1 * d2 * d3`) for 3-equation systems (`monic.md`).
-/

namespace Koala7065.QuadWeightedBezout

open Polynomial MvPolynomial Finset
open scoped Polynomial BigOperators

noncomputable section

/-! ### Section 1: Weighted `(u, v, w)` Isolated-Point Bezout in `A^3_E` -/

abbrev Poly3F (E : Type*) [CommRing E] := MvPolynomial (Fin 3) E

/-- Maximal ideal of a point `p : Fin 3 -> E` in `E[X_0, X_1, X_2]`. -/
def pointKer3 (E : Type*) [CommRing E] (p : Fin 3 → E) : Ideal (Poly3F E) :=
  RingHom.ker (MvPolynomial.eval p)

lemma pointKer3_isMaximal {E : Type*} [Field E] (p : Fin 3 → E) : (pointKer3 E p).IsMaximal := by
  have hsurj : Function.Surjective (MvPolynomial.eval p : Poly3F E →+* E) :=
    fun c => ⟨MvPolynomial.C c, MvPolynomial.eval_C c⟩
  exact RingHom.ker_isMaximal_of_surjective _ hsurj

lemma pointKer3_isPrime {E : Type*} [Field E] (p : Fin 3 → E) : (pointKer3 E p).IsPrime :=
  (pointKer3_isMaximal p).isPrime

lemma pointKer3_injective {E : Type*} [CommRing E] : Function.Injective (pointKer3 E) := by
  intro p q hpq
  funext i
  have hmem : MvPolynomial.X i - MvPolynomial.C (p i) ∈ pointKer3 E p := by
    change MvPolynomial.eval p (MvPolynomial.X i - MvPolynomial.C (p i)) = 0
    simp
  rw [hpq] at hmem
  change MvPolynomial.eval q (MvPolynomial.X i - MvPolynomial.C (p i)) = 0 at hmem
  simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero] at hmem
  exact hmem.symm

lemma pointKer3_eq_span {E : Type*} [CommRing E] (p : Fin 3 → E) :
    pointKer3 E p = Ideal.span {MvPolynomial.X 0 - MvPolynomial.C (p 0),
      MvPolynomial.X 1 - MvPolynomial.C (p 1), MvPolynomial.X 2 - MvPolynomial.C (p 2)} := by
  let J : Ideal (Poly3F E) := Ideal.span {MvPolynomial.X 0 - MvPolynomial.C (p 0),
    MvPolynomial.X 1 - MvPolynomial.C (p 1), MvPolynomial.X 2 - MvPolynomial.C (p 2)}
  apply le_antisymm
  · intro f hf
    have hsub : ∀ g : Poly3F E, g - MvPolynomial.C (MvPolynomial.eval p g) ∈ J := by
      intro g
      induction g using MvPolynomial.induction_on with
      | C c => simp [J]
      | add a b ha hb =>
        rw [map_add, map_add, show a + b - (MvPolynomial.C (MvPolynomial.eval p a) + MvPolynomial.C (MvPolynomial.eval p b)) =
          (a - MvPolynomial.C (MvPolynomial.eval p a)) + (b - MvPolynomial.C (MvPolynomial.eval p b)) by ring]
        exact Ideal.add_mem J ha hb
      | mul_X a i ha =>
        rw [map_mul, MvPolynomial.eval_X, map_mul]
        have hi : MvPolynomial.X i - MvPolynomial.C (p i) ∈ J := by
          fin_cases i
          · exact Ideal.subset_span (Set.mem_insert _ _)
          · exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
          · exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
        have hdecomp : a * MvPolynomial.X i - MvPolynomial.C (MvPolynomial.eval p a) * MvPolynomial.C (p i) =
            (a - MvPolynomial.C (MvPolynomial.eval p a)) * MvPolynomial.X i +
              MvPolynomial.C (MvPolynomial.eval p a) * (MvPolynomial.X i - MvPolynomial.C (p i)) := by ring
        rw [hdecomp]
        exact Ideal.add_mem J (Ideal.mul_mem_right _ J ha) (Ideal.mul_mem_left J _ hi)
    have h1 := hsub f
    have hf0 : MvPolynomial.eval p f = 0 := RingHom.mem_ker.mp hf
    rwa [hf0, map_zero, sub_zero] at h1
  · rw [Ideal.span_le]
    rintro _ (rfl | rfl | rfl) <;> (change MvPolynomial.eval p _ = 0; simp)

lemma affineDegree_pointKer3 {E : Type*} [Field E] (p : Fin 3 → E) :
    MvPolynomial.affineDegree (pointKer3 E p) = 1 := by
  let ev : Poly3F E →ₐ[E] E := MvPolynomial.aeval p
  have hker : RingHom.ker ev.toRingHom = pointKer3 E p := rfl
  have hsurj : Function.Surjective ev := fun c => ⟨MvPolynomial.C c, by simp [ev]⟩
  let e : (Poly3F E ⧸ pointKer3 E p) ≃ₐ[E] E :=
    Ideal.quotientKerAlgEquivOfSurjective (f := ev) hsurj
  have : Module.Finite E (Poly3F E ⧸ pointKer3 E p) := Module.Finite.equiv e.toLinearEquiv.symm
  rw [MvPolynomial.affineDegree_eq_finrank, e.toLinearEquiv.finrank_eq, Module.finrank_self, Nat.cast_one]

lemma natDegree_affineHilbertPolynomial_pointKer3 {E : Type*} [Field E] (p : Fin 3 → E) :
    (MvPolynomial.affineHilbertPolynomial (pointKer3 E p)).natDegree = 0 := by
  let ev : Poly3F E →ₐ[E] E := MvPolynomial.aeval p
  have hsurj : Function.Surjective ev := fun c => ⟨MvPolynomial.C c, by simp [ev]⟩
  let e : (Poly3F E ⧸ pointKer3 E p) ≃ₐ[E] E :=
    Ideal.quotientKerAlgEquivOfSurjective (f := ev) hsurj
  have hfin : Module.Finite E (Poly3F E ⧸ pointKer3 E p) := Module.Finite.equiv e.toLinearEquiv.symm
  have hle : ∀ N : ℕ, MvPolynomial.affineHilbertFunction (pointKer3 E p) N ≤ 1 := fun N => by
    have h1 : Module.finrank E (MvPolynomial.quotientDegreeLE (pointKer3 E p) N) ≤
        Module.finrank E (Poly3F E ⧸ pointKer3 E p) := Submodule.finrank_le _
    rwa [e.toLinearEquiv.finrank_eq, Module.finrank_self] at h1
  by_contra hne
  have hpos : 1 ≤ (MvPolynomial.affineHilbertPolynomial (pointKer3 E p)).natDegree := by omega
  have hlc : 0 < (MvPolynomial.affineHilbertPolynomial (pointKer3 E p)).leadingCoeff :=
    MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos (pointKer3_isMaximal p).ne_top
  have hdeg_pos : 0 < (MvPolynomial.affineHilbertPolynomial (pointKer3 E p)).degree := by
    rw [Polynomial.degree_eq_natDegree (fun h0 => by rw [h0, Polynomial.leadingCoeff_zero] at hlc; linarith)]
    exact_mod_cast hpos
  have htend : Filter.Tendsto (fun N : ℕ => (MvPolynomial.affineHilbertPolynomial (pointKer3 E p)).eval (N : ℚ))
      Filter.atTop Filter.atTop :=
    (Polynomial.tendsto_atTop_of_leadingCoeff_nonneg hdeg_pos hlc.le).comp
      (Filter.tendsto_atTop_atTop.mpr fun q : ℚ => ⟨Nat.ceil q, fun n hn => (Nat.le_ceil q).trans (by exact_mod_cast hn)⟩)
  obtain ⟨N, hNev, hNgt⟩ := ((MvPolynomial.eventually_eval_affineHilbertPolynomial (pointKer3 E p)).and
    (htend.eventually (Filter.eventually_gt_atTop (1 : ℚ)))).exists
  have hNle : (MvPolynomial.affineHilbertFunction (pointKer3 E p) N : ℚ) ≤ 1 := by exact_mod_cast hle N
  linarith

/-- Any prime ideal `M` of `E[X_0, X_1, X_2]` with `dim M = 0` is maximal; hence `M <= pointKer3 E p`
forces `M = pointKer3 E p`. -/
lemma eq_pointKer3_of_le_of_dim_zero {E : Type*} [Field E] {M : Ideal (Poly3F E)}
    (hMp : M.IsPrime) (hdim0 : (MvPolynomial.affineHilbertPolynomial M).natDegree = 0)
    {p : Fin 3 → E} (hle : M ≤ pointKer3 E p) : M = pointKer3 E p := by
  have hfin : Module.Finite E (Poly3F E ⧸ M) :=
    MvPolynomial.moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hdim0
  have hdom : IsDomain (Poly3F E ⧸ M) := Ideal.Quotient.isDomain M
  have hfield : IsField (Poly3F E ⧸ M) := by
    refine ⟨exists_pair_ne _, mul_comm, fun {x} hx => ?_⟩
    let lm : (Poly3F E ⧸ M) →ₗ[E] (Poly3F E ⧸ M) := LinearMap.mulLeft E x
    have hinj : Function.Injective lm := fun a b hab => mul_left_cancel₀ hx hab
    have hsurj : Function.Surjective lm := LinearMap.injective_iff_surjective.mp hinj
    obtain ⟨y, hy⟩ := hsurj 1
    exact ⟨y, hy⟩
  have hmax : M.IsMaximal := Ideal.Quotient.maximal_ideal_iff_isField_quotient M |>.mpr hfield
  exact hmax.eq_of_le (pointKer3_isMaximal p).ne_top hle

/-- Weighted degree `wdeg3 u v w f = sup_{m ∈ supp f} (u * m 0 + v * m 1 + w * m 2)`. -/
def wdeg3 {E : Type*} [CommRing E] (u v w : ℕ) (f : Poly3F E) : ℕ :=
  f.support.sup fun m => u * m 0 + v * m 1 + w * m 2

lemma wdeg3_zero {E : Type*} [CommRing E] (u v w : ℕ) : wdeg3 u v w (0 : Poly3F E) = 0 := by
  simp [wdeg3]

lemma wdeg3_C {E : Type*} [CommRing E] (u v w : ℕ) (c : E) : wdeg3 u v w (MvPolynomial.C c) = 0 := by
  unfold wdeg3
  apply Nat.eq_zero_of_le_zero
  refine Finset.sup_le fun m hm => ?_
  by_cases hm0 : m = 0
  · subst hm0; simp
  · exact (MvPolynomial.mem_support_iff.mp hm (by simp [MvPolynomial.coeff_C, Ne.symm hm0])).elim

lemma wdeg3_X0 {E : Type*} [CommRing E] (u v w : ℕ) : wdeg3 u v w (MvPolynomial.X 0 : Poly3F E) ≤ u := by
  unfold wdeg3; refine Finset.sup_le fun m hm => ?_
  by_cases hm0 : m = Finsupp.single 0 1
  · subst hm0; simp
  · exact (MvPolynomial.mem_support_iff.mp hm (by simp [MvPolynomial.coeff_X, Ne.symm hm0])).elim

lemma wdeg3_X1 {E : Type*} [CommRing E] (u v w : ℕ) : wdeg3 u v w (MvPolynomial.X 1 : Poly3F E) ≤ v := by
  unfold wdeg3; refine Finset.sup_le fun m hm => ?_
  by_cases hm0 : m = Finsupp.single 1 1
  · subst hm0; simp
  · exact (MvPolynomial.mem_support_iff.mp hm (by simp [MvPolynomial.coeff_X, Ne.symm hm0])).elim

lemma wdeg3_X2 {E : Type*} [CommRing E] (u v w : ℕ) : wdeg3 u v w (MvPolynomial.X 2 : Poly3F E) ≤ w := by
  unfold wdeg3; refine Finset.sup_le fun m hm => ?_
  by_cases hm0 : m = Finsupp.single 2 1
  · subst hm0; simp
  · exact (MvPolynomial.mem_support_iff.mp hm (by simp [MvPolynomial.coeff_X, Ne.symm hm0])).elim

lemma wdeg3_add_le {E : Type*} [CommRing E] (u v w : ℕ) (f g : Poly3F E) :
    wdeg3 u v w (f + g) ≤ max (wdeg3 u v w f) (wdeg3 u v w g) := by
  unfold wdeg3
  refine Finset.sup_le fun m hm => ?_
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact le_trans (Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => u * s 0 + v * s 1 + w * s 2) h) (le_max_left _ _)
  · exact le_trans (Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => u * s 0 + v * s 1 + w * s 2) h) (le_max_right _ _)

lemma wdeg3_neg {E : Type*} [CommRing E] (u v w : ℕ) (f : Poly3F E) :
    wdeg3 u v w (-f) = wdeg3 u v w f := by
  unfold wdeg3; rw [MvPolynomial.support_neg]

lemma wdeg3_mul_le {E : Type*} [CommRing E] (u v w : ℕ) (f g : Poly3F E) :
    wdeg3 u v w (f * g) ≤ wdeg3 u v w f + wdeg3 u v w g := by
  unfold wdeg3
  refine Finset.sup_le fun m hm => ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul f g hm)
  have h1 : u * a 0 + v * a 1 + w * a 2 ≤ f.support.sup fun s => u * s 0 + v * s 1 + w * s 2 :=
    Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => u * s 0 + v * s 1 + w * s 2) ha
  have h2 : u * b 0 + v * b 1 + w * b 2 ≤ g.support.sup fun s => u * s 0 + v * s 1 + w * s 2 :=
    Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => u * s 0 + v * s 1 + w * s 2) hb
  simp only [Finsupp.add_apply]; nlinarith

lemma wdeg3_C_mul_le {E : Type*} [CommRing E] (u v w : ℕ) (c : E) (f : Poly3F E) :
    wdeg3 u v w (MvPolynomial.C c * f) ≤ wdeg3 u v w f := by
  simpa [wdeg3_C] using wdeg3_mul_le u v w (MvPolynomial.C c) f

lemma wdeg3_pow_le {E : Type*} [CommRing E] (u v w : ℕ) (f : Poly3F E) :
    ∀ n : ℕ, wdeg3 u v w (f ^ n) ≤ n * wdeg3 u v w f
  | 0 => by
      have h1 : (1 : Poly3F E) = MvPolynomial.C 1 := (map_one MvPolynomial.C).symm
      rw [pow_zero, zero_mul, h1, wdeg3_C]
  | n + 1 => by
      rw [pow_succ, Nat.succ_mul]
      exact (wdeg3_mul_le u v w (f ^ n) f).trans (Nat.add_le_add_right (wdeg3_pow_le u v w f n) _)

lemma wdeg3_sum_le {E ι : Type*} [CommRing E] (u v w : ℕ) (s : Finset ι) (f : ι → Poly3F E) {D : ℕ}
    (hf : ∀ i ∈ s, wdeg3 u v w (f i) ≤ D) : wdeg3 u v w (∑ i ∈ s, f i) ≤ D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wdeg3_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (wdeg3_add_le u v w _ _).trans
      (max_le (hf a (Finset.mem_insert_self _ _)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Translation automorphism `X i |-> X i + C (t i)` on `Poly3F E`. -/
def shift3 (E : Type*) [CommRing E] (t : Fin 3 → E) : Poly3F E ≃ₐ[E] Poly3F E :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun i => MvPolynomial.X i + MvPolynomial.C (t i))
    (MvPolynomial.aeval fun i => MvPolynomial.X i - MvPolynomial.C (t i))
    (by apply MvPolynomial.algHom_ext; intro i; simp)
    (by apply MvPolynomial.algHom_ext; intro i; simp)

lemma wdeg3_shift3_le {E : Type*} [CommRing E] (u v w : ℕ) (t : Fin 3 → E) (f : Poly3F E) :
    wdeg3 u v w (shift3 E t f) ≤ wdeg3 u v w f := by
  conv_lhs => rw [← f.support_sum_monomial_coeff, map_sum]
  refine wdeg3_sum_le u v w f.support _ fun m hm => ?_
  rw [MvPolynomial.monomial_eq, map_mul,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
    Fin.prod_univ_three, map_mul, map_mul, map_pow, map_pow, map_pow]
  have hx0 : wdeg3 u v w (shift3 E t (MvPolynomial.X 0)) ≤ u := by
    have heq : shift3 E t (MvPolynomial.X 0) = MvPolynomial.X 0 + MvPolynomial.C (t 0) := by simp [shift3]
    rw [heq]
    exact (wdeg3_add_le u v w _ _).trans (max_le (wdeg3_X0 u v w) (by rw [wdeg3_C]; exact Nat.zero_le _))
  have hx1 : wdeg3 u v w (shift3 E t (MvPolynomial.X 1)) ≤ v := by
    have heq : shift3 E t (MvPolynomial.X 1) = MvPolynomial.X 1 + MvPolynomial.C (t 1) := by simp [shift3]
    rw [heq]
    exact (wdeg3_add_le u v w _ _).trans (max_le (wdeg3_X1 u v w) (by rw [wdeg3_C]; exact Nat.zero_le _))
  have hx2 : wdeg3 u v w (shift3 E t (MvPolynomial.X 2)) ≤ w := by
    have heq : shift3 E t (MvPolynomial.X 2) = MvPolynomial.X 2 + MvPolynomial.C (t 2) := by simp [shift3]
    rw [heq]
    exact (wdeg3_add_le u v w _ _).trans (max_le (wdeg3_X2 u v w) (by rw [wdeg3_C]; exact Nat.zero_le _))
  have hc : shift3 E t (MvPolynomial.C (f.coeff m)) = MvPolynomial.C (f.coeff m) := by simp [shift3]
  rw [hc]
  have h1 := wdeg3_C_mul_le u v w (f.coeff m)
    (shift3 E t (MvPolynomial.X 0) ^ m 0 * shift3 E t (MvPolynomial.X 1) ^ m 1 * shift3 E t (MvPolynomial.X 2) ^ m 2)
  have h2 := wdeg3_mul_le u v w
    (shift3 E t (MvPolynomial.X 0) ^ m 0 * shift3 E t (MvPolynomial.X 1) ^ m 1)
    (shift3 E t (MvPolynomial.X 2) ^ m 2)
  have h3 := wdeg3_mul_le u v w (shift3 E t (MvPolynomial.X 0) ^ m 0) (shift3 E t (MvPolynomial.X 1) ^ m 1)
  have hp0 := (wdeg3_pow_le u v w _ (m 0)).trans (Nat.mul_le_mul_left (m 0) hx0)
  have hp1 := (wdeg3_pow_le u v w _ (m 1)).trans (Nat.mul_le_mul_left (m 1) hx1)
  have hp2 := (wdeg3_pow_le u v w _ (m 2)).trans (Nat.mul_le_mul_left (m 2) hx2)
  have hm_le : u * m 0 + v * m 1 + w * m 2 ≤ wdeg3 u v w f :=
    Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => u * s 0 + v * s 1 + w * s 2) hm
  have hcomm : m 0 * u + m 1 * v + m 2 * w = u * m 0 + v * m 1 + w * m 2 := by ring
  omega

lemma eval_shift3 {E : Type*} [CommRing E] (t p : Fin 3 → E) (f : Poly3F E) :
    MvPolynomial.eval p (shift3 E t f) = MvPolynomial.eval (fun i => p i + t i) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [shift3]
  | add a b ha hb => simp [map_add, ha, hb]
  | mul_X a i ha =>
    rw [map_mul, map_mul, map_mul, ha, MvPolynomial.eval_X]
    congr 1; simp [shift3]

lemma map_pointKer3_shift3 {E : Type*} [CommRing E] (t p : Fin 3 → E) :
    (pointKer3 E p).map (shift3 E t).toRingHom = pointKer3 E (fun i => p i - t i) := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro f hf
    change MvPolynomial.eval (fun i => p i - t i) (shift3 E t f) = 0
    rw [eval_shift3]
    have hfun : (fun i => p i - t i + t i) = p := funext fun i => sub_add_cancel _ _
    rw [hfun]; exact RingHom.mem_ker.mp hf
  · intro g hg
    have hpre : (shift3 E t).symm g ∈ pointKer3 E p := by
      change MvPolynomial.eval p ((shift3 E t).symm g) = 0
      have h1 := eval_shift3 t (fun i => p i - t i) ((shift3 E t).symm g)
      simp only [AlgEquiv.apply_symm_apply] at h1
      have hfun : (fun i => p i - t i + t i) = p := funext fun i => sub_add_cancel _ _
      rw [hfun] at h1
      exact h1.symm.trans (RingHom.mem_ker.mp hg)
    have hmem : (shift3 E t) ((shift3 E t).symm g) ∈ (pointKer3 E p).map (shift3 E t).toRingHom :=
      Ideal.mem_map_of_mem (shift3 E t).toRingHom hpre
    simpa only [AlgEquiv.apply_symm_apply] using hmem

lemma isMinimalPrime_map_algEquiv {E R S : Type*} [CommRing E] [CommRing R] [CommRing S]
    [Algebra E R] [Algebra E S] (e : R ≃ₐ[E] S) {I P : Ideal R}
    (hmin : I.IsMinimalPrime P) :
    (I.map e.toRingHom).IsMinimalPrime (P.map e.toRingHom) := by
  have : P.IsPrime := hmin.isPrime
  have hPprime : (P.map e.toRingHom).IsPrime :=
    Ideal.map_isPrime_of_equiv e.toRingEquiv
  refine ⟨⟨hPprime, Ideal.map_mono hmin.1.2⟩, fun Q ⟨hQp, hIQ⟩ hQP => ?_⟩
  have hQcomap_p : (Q.comap e.toRingHom).IsPrime := hQp.comap e.toRingHom
  have hI_le : I ≤ Q.comap e.toRingHom := (Ideal.map_le_iff_le_comap).mp hIQ
  have hQ_le_P : Q.comap e.toRingHom ≤ P := by
    intro x hx
    have hmem : e x ∈ P.map e.toRingHom := hQP hx
    have hpre : e.symm (e x) ∈ (P.map e.toRingHom).map e.symm.toRingHom := Ideal.mem_map_of_mem _ hmem
    rw [Ideal.map_map] at hpre
    have hcomp : e.symm.toRingHom.comp e.toRingHom = RingHom.id R := by ext y; simp
    rw [hcomp, Ideal.map_id] at hpre
    simpa using hpre
  have hP_le : P ≤ Q.comap e.toRingHom := hmin.2 ⟨hQcomap_p, hI_le⟩ hQ_le_P
  exact Ideal.map_le_iff_le_comap.mpr hP_le

lemma infinite_of_isAlgClosed {E : Type*} [Field E] [IsAlgClosed E] : Infinite E := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  let : Fintype E := Fintype.ofFinite E
  let P : Polynomial E := (∏ a : E, (Polynomial.X - Polynomial.C a)) + 1
  have hmon : (∏ a : E, (Polynomial.X - Polynomial.C a)).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C a
  have hdeg_prod : (∏ a : E, (Polynomial.X - Polynomial.C a)).natDegree = Fintype.card E := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C a]
    simp
  have hdeg_pos : 0 < P.degree := by
    have hcard : 1 ≤ Fintype.card E := Fintype.card_pos
    have h1 : (1 : Polynomial E).degree < (∏ a : E, (Polynomial.X - Polynomial.C a)).degree := by
      rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg_prod]
      exact_mod_cast (show 0 < Fintype.card E by omega)
    rw [show P = (∏ a : E, (Polynomial.X - Polynomial.C a)) + 1 from rfl,
      Polynomial.degree_add_eq_left_of_degree_lt h1,
      Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg_prod]
    exact_mod_cast (show 0 < Fintype.card E by omega)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P (ne_of_gt hdeg_pos)
  have h0 : P.eval r = 1 := by
    dsimp only [P]
    rw [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_prod]
    have hprod0 : ∏ a : E, (Polynomial.X - Polynomial.C a).eval r = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r) (by simp)
    rw [hprod0, zero_add]
  have h0' : P.eval r = 0 := hr
  exact one_ne_zero (h0.symm.trans h0')

/-- Power pullback `X 0 |-> X 0 ^ u, X 1 |-> X 1 ^ v, X 2 |-> X 2 ^ w` on `Poly3F E`. -/
def powPull3 (E : Type*) [CommRing E] (u v w : ℕ) : Poly3F E →ₐ[E] Poly3F E :=
  MvPolynomial.aeval ![MvPolynomial.X 0 ^ u, MvPolynomial.X 1 ^ v, MvPolynomial.X 2 ^ w]

lemma eval_powPull3 {E : Type*} [CommRing E] (u v w : ℕ) (q : Fin 3 → E) (f : Poly3F E) :
    MvPolynomial.eval q (powPull3 E u v w f) =
      MvPolynomial.eval ![q 0 ^ u, q 1 ^ v, q 2 ^ w] f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [powPull3]
  | add a b ha hb => simp [map_add, ha, hb]
  | mul_X a i ha =>
    rw [map_mul, map_mul, map_mul, ha]; congr 1
    fin_cases i <;> simp [powPull3]

private lemma totalDegree_sum_le_ord {E ι : Type*} [CommRing E] (s : Finset ι) (f : ι → Poly3F E) {D : ℕ}
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ D) : (∑ i ∈ s, f i).totalDegree ≤ D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hf a (Finset.mem_insert_self _ _)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma totalDegree_C_mul_le_ord {E : Type*} [CommRing E] (c : E) (f : Poly3F E) :
    (MvPolynomial.C c * f).totalDegree ≤ f.totalDegree := by
  simpa [MvPolynomial.totalDegree_C] using MvPolynomial.totalDegree_mul (MvPolynomial.C c) f

lemma totalDegree_powPull3_le {E : Type*} [CommRing E] (u v w : ℕ) (f : Poly3F E) :
    (powPull3 E u v w f).totalDegree ≤ wdeg3 u v w f := by
  conv_lhs => rw [← f.support_sum_monomial_coeff, map_sum]
  refine totalDegree_sum_le_ord f.support _ fun m hm => ?_
  rw [MvPolynomial.monomial_eq, map_mul,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
    Fin.prod_univ_three, map_mul, map_mul, map_pow, map_pow, map_pow]
  have hc : powPull3 E u v w (MvPolynomial.C (f.coeff m)) = MvPolynomial.C (f.coeff m) := by simp [powPull3]
  have hx0 : powPull3 E u v w (MvPolynomial.X 0) = MvPolynomial.X 0 ^ u := by simp [powPull3]
  have hx1 : powPull3 E u v w (MvPolynomial.X 1) = MvPolynomial.X 1 ^ v := by simp [powPull3]
  have hx2 : powPull3 E u v w (MvPolynomial.X 2) = MvPolynomial.X 2 ^ w := by simp [powPull3]
  rw [hc, hx0, hx1, hx2, ← pow_mul, ← pow_mul, ← pow_mul]
  have h1 := totalDegree_C_mul_le_ord (f.coeff m)
    ((MvPolynomial.X 0 : Poly3F E) ^ (u * m 0) * MvPolynomial.X 1 ^ (v * m 1) * MvPolynomial.X 2 ^ (w * m 2))
  have h2 := MvPolynomial.totalDegree_mul
    ((MvPolynomial.X 0 : Poly3F E) ^ (u * m 0) * MvPolynomial.X 1 ^ (v * m 1))
    ((MvPolynomial.X 2 : Poly3F E) ^ (w * m 2))
  have h3 := MvPolynomial.totalDegree_mul
    ((MvPolynomial.X 0 : Poly3F E) ^ (u * m 0))
    ((MvPolynomial.X 1 : Poly3F E) ^ (v * m 1))
  have hX_le : ∀ i : Fin 3, (MvPolynomial.X i : Poly3F E).totalDegree ≤ 1 := fun i => by
    unfold MvPolynomial.totalDegree; refine Finset.sup_le fun s hs => ?_
    by_cases h0 : s = Finsupp.single i 1
    · subst h0; simp
    · exact (MvPolynomial.mem_support_iff.mp hs (by simp [MvPolynomial.coeff_X, Ne.symm h0])).elim
  have hp0 : ((MvPolynomial.X 0 : Poly3F E) ^ (u * m 0)).totalDegree ≤ u * m 0 :=
    (MvPolynomial.totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (u * m 0) (hX_le 0))
  have hp1 : ((MvPolynomial.X 1 : Poly3F E) ^ (v * m 1)).totalDegree ≤ v * m 1 :=
    (MvPolynomial.totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (v * m 1) (hX_le 1))
  have hp2 : ((MvPolynomial.X 2 : Poly3F E) ^ (w * m 2)).totalDegree ≤ w * m 2 :=
    (MvPolynomial.totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (w * m 2) (hX_le 2))
  have hm_le : u * m 0 + v * m 1 + w * m 2 ≤ wdeg3 u v w f :=
    Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => u * s 0 + v * s 1 + w * s 2) hm
  omega

lemma powPull3_ne_zero {E : Type*} [CommRing E] {u v w : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) {f : Poly3F E} (hf : f ≠ 0) :
    powPull3 E u v w f ≠ 0 := by
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hf
  let sc : (Fin 3 →₀ ℕ) → (Fin 3 →₀ ℕ) := fun s =>
    Finsupp.single 0 (u * s 0) + Finsupp.single 1 (v * s 1) + Finsupp.single 2 (w * s 2)
  have hsc_inj : Function.Injective sc := fun a b hab => by
    ext i
    have hi := congrArg (fun s : Fin 3 →₀ ℕ => s i) hab
    fin_cases i
    · have hi' : u * a 0 = u * b 0 := by simpa [sc] using hi
      exact Nat.eq_of_mul_eq_mul_left hu hi'
    · have hi' : v * a 1 = v * b 1 := by simpa [sc] using hi
      exact Nat.eq_of_mul_eq_mul_left hv hi'
    · have hi' : w * a 2 = w * b 2 := by simpa [sc] using hi
      exact Nat.eq_of_mul_eq_mul_left hw hi'
  intro h0
  have hc := congrArg (fun p : Poly3F E => p.coeff (sc m)) h0
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
  have hcoeff : (powPull3 E u v w f).coeff (sc m) = f.coeff m := by
    conv_lhs => rw [← f.support_sum_monomial_coeff, map_sum, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single m]
    · have hmon : powPull3 E u v w (MvPolynomial.monomial m (f.coeff m)) =
          MvPolynomial.monomial (sc m) (f.coeff m) := by
        rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, map_mul,
          Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
          Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
          Fin.prod_univ_three, Fin.prod_univ_three]
        simp only [powPull3, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, sc, Finsupp.add_apply, Finsupp.single_apply,
          Fin.reduceEq, ite_true, ite_false, add_zero, zero_add, map_mul, map_pow, ← pow_mul]
        rfl
      rw [hmon, MvPolynomial.coeff_monomial, ite_eq_left rfl]
    · intro s _ hsm
      have hmon : powPull3 E u v w (MvPolynomial.monomial s (f.coeff s)) =
          MvPolynomial.monomial (sc s) (f.coeff s) := by
        rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, map_mul,
          Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
          Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
          Fin.prod_univ_three, Fin.prod_univ_three]
        simp only [powPull3, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, sc, Finsupp.add_apply, Finsupp.single_apply,
          Fin.reduceEq, ite_true, ite_false, add_zero, zero_add, map_mul, map_pow, ← pow_mul]
        rfl
      rw [hmon, MvPolynomial.coeff_monomial, ite_eq_right (fun h => hsm (hsc_inj h))]
    · intro hnot; exact (hnot hm).elim
  rw [hcoeff] at hc
  exact MvPolynomial.mem_support_iff.mp hm hc

/-- Elementary 20-line integral incomparability: if `φ : R ->+* S` is integral, `Q <= P`,
`Q.IsPrime`, and `Q.comap φ = P.comap φ`, then `Q = P`. -/
private lemma eq_of_le_of_comap_eq_of_isIntegral {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (hint : φ.IsIntegral) {Q P : Ideal S} (hQp : Q.IsPrime)
    (hle : Q ≤ P) (hcomap : Q.comap φ = P.comap φ) : Q = P := by
  classical
  apply le_antisymm hle
  intro x hxP
  by_contra hxQ
  let π : S →+* S ⧸ Q := Ideal.Quotient.mk Q
  have hdom : IsDomain (S ⧸ Q) := Ideal.Quotient.isDomain Q
  have hxbar_ne : π x ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hxQ
  have hex : ∃ n : ℕ, ∃ f : Polynomial R, f.Monic ∧ f.natDegree = n ∧
      Polynomial.eval₂ (π.comp φ) (π x) f = 0 := by
    obtain ⟨f, hf_mon, hf_ev⟩ := hint x
    refine ⟨f.natDegree, f, hf_mon, rfl, ?_⟩
    have := congrArg π hf_ev
    rw [map_zero, Polynomial.hom_eval₂] at this
    exact this
  set n := Nat.find hex
  obtain ⟨f, hf_mon, hf_deg, hf_ev⟩ := Nat.find_spec hex
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    have hf1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf_mon (hf_deg.trans hn0)
    rw [hf1, Polynomial.eval₂_one] at hf_ev
    exact one_ne_zero hf_ev
  let q : Polynomial R := f.divX
  have hf_eq : f = Polynomial.X * q + Polynomial.C (f.coeff 0) := by
    simp [q]
  have hq_deg : q.natDegree = n - 1 := by
    have h1 := Polynomial.natDegree_divX_eq_natDegree_tsub_one (p := f)
    rw [hf_deg] at h1; exact h1
  have hq_mon : q.Monic := by
    change q.coeff q.natDegree = 1
    rw [hq_deg, Polynomial.coeff_divX, show n - 1 + 1 = f.natDegree by omega]
    exact hf_mon.coeff_natDegree
  have hc0_in_P : φ (f.coeff 0) ∈ P := by
    have hmul_eq : π (φ (f.coeff 0)) = -(π x * Polynomial.eval₂ (π.comp φ) (π x) q) := by
      rw [hf_eq, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C] at hf_ev
      exact eq_neg_of_add_eq_zero_right hf_ev
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (Polynomial.eval₂ (π.comp φ) (π x) q)
    rw [← hy, ← map_mul, ← map_neg] at hmul_eq
    have hdiff : φ (f.coeff 0) - (-(x * y)) ∈ Q := Ideal.Quotient.eq.mp hmul_eq
    have h1 : φ (f.coeff 0) = (φ (f.coeff 0) - (-(x * y))) + (-(x * y)) := by ring
    rw [h1]
    exact Ideal.add_mem P (hle hdiff) (P.neg_mem (Ideal.mul_mem_right y P hxP))
  have hc0_in_Q : φ (f.coeff 0) ∈ Q := by
    have : f.coeff 0 ∈ P.comap φ := hc0_in_P
    rw [← hcomap] at this
    exact this
  have hq_ev0 : Polynomial.eval₂ (π.comp φ) (π x) q = 0 := by
    rw [hf_eq, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C] at hf_ev
    have hc0_zero : (π.comp φ) (f.coeff 0) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hc0_in_Q
    rw [hc0_zero, add_zero] at hf_ev
    exact (mul_eq_zero.mp hf_ev).resolve_left hxbar_ne
  exact Nat.find_min hex (show n - 1 < n by omega) ⟨q, hq_mon, hq_deg, hq_ev0⟩

lemma isIntegral_powPull3 {E : Type*} [CommRing E] {u v w : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) : (powPull3 E u v w).toRingHom.IsIntegral := by
  let : Algebra (Poly3F E) (Poly3F E) := (powPull3 E u v w).toRingHom.toAlgebra
  intro g
  change IsIntegral (Poly3F E) g
  induction g using MvPolynomial.induction_on with
  | C c =>
    have heq : (MvPolynomial.C c : Poly3F E) = algebraMap (Poly3F E) (Poly3F E) (MvPolynomial.C c) := by
      change MvPolynomial.C c = powPull3 E u v w (MvPolynomial.C c); simp [powPull3]
    rw [heq]; exact isIntegral_algebraMap
  | add a b ha hb => exact ha.add hb
  | mul_X a i ha =>
    refine ha.mul ?_
    fin_cases i
    · refine ⟨Polynomial.X ^ u - Polynomial.C (MvPolynomial.X 0), Polynomial.monic_X_pow_sub_C _ (by omega), ?_⟩
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      change MvPolynomial.X 0 ^ u - powPull3 E u v w (MvPolynomial.X 0) = 0
      simp [powPull3]
    · refine ⟨Polynomial.X ^ v - Polynomial.C (MvPolynomial.X 1), Polynomial.monic_X_pow_sub_C _ (by omega), ?_⟩
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      change MvPolynomial.X 1 ^ v - powPull3 E u v w (MvPolynomial.X 1) = 0
      simp [powPull3]
    · refine ⟨Polynomial.X ^ w - Polynomial.C (MvPolynomial.X 2), Polynomial.monic_X_pow_sub_C _ (by omega), ?_⟩
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      change MvPolynomial.X 2 ^ w - powPull3 E u v w (MvPolynomial.X 2) = 0
      simp [powPull3]

lemma isMinimalPrime_powPull3 {E : Type*} [Field E] {u v w : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    {I : Ideal (Poly3F E)} {p q : Fin 3 → E}
    (hmin : I.IsMinimalPrime (pointKer3 E p))
    (hq : q 0 ^ u = p 0 ∧ q 1 ^ v = p 1 ∧ q 2 ^ w = p 2) :
    (I.map (powPull3 E u v w).toRingHom).IsMinimalPrime (pointKer3 E q) := by
  have hcomap_q : (pointKer3 E q).comap (powPull3 E u v w).toRingHom = pointKer3 E p := by
    ext f
    change MvPolynomial.eval q (powPull3 E u v w f) = 0 ↔ MvPolynomial.eval p f = 0
    rw [eval_powPull3]
    have hfun : (![q 0 ^ u, q 1 ^ v, q 2 ^ w] : Fin 3 → E) = p := by
      funext i; fin_cases i <;> [exact hq.1; exact hq.2.1; exact hq.2.2]
    rw [hfun]
  refine ⟨⟨pointKer3_isPrime q, Ideal.map_le_iff_le_comap.mpr (hcomap_q ▸ hmin.1.2)⟩, fun Q ⟨hQp, hIQ⟩ hQq => ?_⟩
  have hI_le : I ≤ Q.comap (powPull3 E u v w).toRingHom := Ideal.map_le_iff_le_comap.mp hIQ
  have hQ_le : Q.comap (powPull3 E u v w).toRingHom ≤ pointKer3 E p :=
    hcomap_q ▸ Ideal.comap_mono hQq
  have hcomap_eq : Q.comap (powPull3 E u v w).toRingHom = (pointKer3 E q).comap (powPull3 E u v w).toRingHom :=
    hcomap_q ▸ le_antisymm hQ_le (hmin.2 ⟨hQp.comap _, hI_le⟩ hQ_le)
  exact (eq_of_le_of_comap_eq_of_isIntegral (powPull3 E u v w).toRingHom (isIntegral_powPull3 hu hv hw) hQp hQq hcomap_eq).symm.le

/-- Exact `n`-element root set of `X^n - C alpha` over `[IsAlgClosed E]` when `alpha ≠ 0`, `(n : E) ≠ 0`. -/
lemma card_powRoots_eq {E : Type*} [Field E] [IsAlgClosed E] {n : ℕ} (hn : 0 < n)
    (hnE : (n : E) ≠ 0) {α : E} (hα : α ≠ 0) :
    ∃ S : Finset E, S.card = n ∧ ∀ r : E, r ∈ S ↔ r ^ n = α := by
  classical
  let P : Polynomial E := Polynomial.X ^ n - Polynomial.C α
  have hmon : P.Monic := Polynomial.monic_X_pow_sub_C α (by omega)
  have hdeg : P.natDegree = n := Polynomial.natDegree_X_pow_sub_C (a := α)
  have hder : P.derivative = Polynomial.C (n : E) * Polynomial.X ^ (n - 1) := by
    dsimp only [P]
    rw [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero, Polynomial.derivative_X_pow,
      Polynomial.C_eq_natCast]
  have hsep : P.Separable := by
    refine ⟨-Polynomial.C α⁻¹, Polynomial.C (α⁻¹ * (n : E)⁻¹) * Polynomial.X, ?_⟩
    rw [hder]
    dsimp only [P]
    have hpow : Polynomial.X * Polynomial.X ^ (n - 1) = (Polynomial.X : Polynomial E) ^ n := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    have hc1 : Polynomial.C α⁻¹ * Polynomial.C α = (1 : Polynomial E) := by
      rw [← map_mul, inv_mul_cancel₀ hα, map_one]
    have hc2 : Polynomial.C (α⁻¹ * (n : E)⁻¹) * Polynomial.C (n : E) = Polynomial.C α⁻¹ := by
      rw [← map_mul]; congr 1; field_simp [hnE]
    calc (-Polynomial.C α⁻¹) * (Polynomial.X ^ n - Polynomial.C α) +
            (Polynomial.C (α⁻¹ * (n : E)⁻¹) * Polynomial.X) * (Polynomial.C (n : E) * Polynomial.X ^ (n - 1))
        = -(Polynomial.C α⁻¹ * Polynomial.X ^ n) + Polynomial.C α⁻¹ * Polynomial.C α +
            (Polynomial.C (α⁻¹ * (n : E)⁻¹) * Polynomial.C (n : E)) * (Polynomial.X * Polynomial.X ^ (n - 1)) := by ring
      _ = 1 := by rw [hc1, hc2, hpow]; ring
  have hnodup : P.roots.Nodup := Polynomial.nodup_roots hsep
  have hcard : P.roots.card = n := hdeg ▸ IsAlgClosed.card_roots_eq_natDegree (p := P)
  refine ⟨P.roots.toFinset, by rw [Multiset.toFinset_card_of_nodup hnodup, hcard], fun r => ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hmon.ne_zero, Polynomial.IsRoot.def]
  simp [P, sub_eq_zero]

/-- Over an infinite field `E`, given a finite set of prime ideals `Ps` and a family `S` of
polynomials of `totalDegree <= D` such that `S` escapes every `P ∈ Ps`, there exists an
`E`-linear combination `g ∈ Ideal.span S` with `g.totalDegree <= D` escaping all `P ∈ Ps`. -/
lemma exists_lincomb_avoiding_primes {E : Type*} [Field E] [Infinite E]
    (Ps : Finset (Ideal (Poly3F E))) (hPs : ∀ P ∈ Ps, P.IsPrime)
    (S : Set (Poly3F E)) {D : ℕ} (hSdeg : ∀ h ∈ S, h.totalDegree ≤ D)
    (hesc : ∀ P ∈ Ps, ∃ h ∈ S, h ∉ P) :
    ∃ g ∈ Ideal.span S, g.totalDegree ≤ D ∧ ∀ P ∈ Ps, g ∉ P := by
  classical
  induction Ps using Finset.induction_on with
  | empty => exact ⟨0, Ideal.zero_mem _, by simp, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | insert P Ps' hPnot ih =>
    have hPs'_p : ∀ Q ∈ Ps', Q.IsPrime := fun Q hQ => hPs Q (Finset.mem_insert_of_mem hQ)
    have hPs'_e : ∀ Q ∈ Ps', ∃ h ∈ S, h ∉ Q := fun Q hQ => hesc Q (Finset.mem_insert_of_mem hQ)
    obtain ⟨g', hg'_mem, hg'_deg, hg'_avoid⟩ := ih hPs'_p hPs'_e
    have hPp : P.IsPrime := hPs P (Finset.mem_insert_self _ _)
    by_cases hg'P : g' ∉ P
    · refine ⟨g', hg'_mem, hg'_deg, fun Q hQ => ?_⟩
      rcases Finset.mem_insert.mp hQ with rfl | hQ'
      · exact hg'P
      · exact hg'_avoid Q hQ'
    · push Not at hg'P
      obtain ⟨h, hhS, hhP⟩ := hesc P (Finset.mem_insert_self _ _)
      have huniq : ∀ Q ∈ Ps', ∀ c1 c2 : E, g' + MvPolynomial.C c1 * h ∈ Q → g' + MvPolynomial.C c2 * h ∈ Q → c1 = c2 := by
        intro Q hQ c1 c2 h1 h2
        have hQp : Q.IsPrime := hPs'_p Q hQ
        have hdiff : MvPolynomial.C (c1 - c2) * h ∈ Q := by
          have : MvPolynomial.C (c1 - c2) * h = (g' + MvPolynomial.C c1 * h) - (g' + MvPolynomial.C c2 * h) := by
            rw [map_sub]; ring
          rw [this]; exact Ideal.sub_mem Q h1 h2
        have hhQ : h ∉ Q := fun hhQ =>
          hg'_avoid Q hQ (by
            have : g' = (g' + MvPolynomial.C c1 * h) - MvPolynomial.C c1 * h := by ring
            rw [this]; exact Ideal.sub_mem Q h1 (Ideal.mul_mem_left Q _ hhQ))
        rcases hQp.mem_or_mem hdiff with hC | hH
        · by_contra hne
          exact hQp.ne_top (Ideal.eq_top_of_isUnit_mem Q hC ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)).map MvPolynomial.C))
        · exact (hhQ hH).elim
      let bad (Q : Ideal (Poly3F E)) : Finset E :=
        if hex : ∃ c : E, g' + MvPolynomial.C c * h ∈ Q then {Classical.choose hex} else ∅
      let badAll : Finset E := insert 0 (Ps'.biUnion bad)
      obtain ⟨c, hc⟩ := Set.Infinite.nonempty (Set.infinite_univ.sdiff badAll.finite_toSet)
      have hc0 : c ≠ 0 := fun h0 => hc.2 (Finset.mem_insert.mpr (Or.inl h0))
      have hc_not : ∀ Q ∈ Ps', g' + MvPolynomial.C c * h ∉ Q := fun Q hQ hmem => by
        apply hc.2
        refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨Q, hQ, ?_⟩)
        have hex : ∃ b : E, g' + MvPolynomial.C b * h ∈ Q := ⟨c, hmem⟩
        dsimp only [bad]; rw [dite_eq_left hex, Finset.mem_singleton]
        exact huniq Q hQ c (Classical.choose hex) hmem (Classical.choose_spec hex)
      refine ⟨g' + MvPolynomial.C c * h,
        Ideal.add_mem _ hg'_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span hhS)),
        (MvPolynomial.totalDegree_add _ _).trans (max_le hg'_deg ((totalDegree_C_mul_le_ord c h).trans (hSdeg h hhS))),
        fun Q hQ => ?_⟩
      rcases Finset.mem_insert.mp hQ with hQP | hQ'
      · subst hQP
        intro hmem
        have hch : MvPolynomial.C c * h ∈ Q := by
          have : MvPolynomial.C c * h = (g' + MvPolynomial.C c * h) - g' := by ring
          rw [this]; exact Ideal.sub_mem Q hmem hg'P
        rcases hPp.mem_or_mem hch with hC | hH
        · exact hPp.ne_top (Ideal.eq_top_of_isUnit_mem Q hC ((isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C))
        · exact hhP hH
      · exact hc_not Q hQ'

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℚ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hle : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ ∑ b ∈ t a, f b + ∑ b ∈ s.biUnion t, f b := by
      have := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hnn : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
      linarith
    linarith

/-- **3-Cut Ordinary Affine Bezout on `Poly3F E` for an ideal `⟨G0⟩ ⊔ span ℱ`:**
If `G0 ≠ 0` has `totalDegree <= d0` and every `h ∈ ℱ` has `totalDegree <= D`, then any Finset
`T` of isolated points (`I.IsMinimalPrime (pointKer3 E q)`) satisfies `T.card <= d0 * D * D`. -/
private lemma ordinary_iso_card_le_family {E : Type*} [Field E] [Infinite E]
    {G0 : Poly3F E} (hG0 : G0 ≠ 0) {d0 D : ℕ} (hd0 : G0.totalDegree ≤ d0)
    (ℱ : Set (Poly3F E)) (hℱdeg : ∀ h ∈ ℱ, h.totalDegree ≤ D)
    {T : Finset (Fin 3 → E)}
    (hT : ∀ q ∈ T, (Ideal.span (insert G0 ℱ)).IsMinimalPrime (pointKer3 E q)) :
    T.card ≤ d0 * D * D := by
  classical
  let I : Ideal (Poly3F E) := Ideal.span (insert G0 ℱ)
  have hG0_in_I : G0 ∈ I := Ideal.subset_span (Set.mem_insert _ _)
  have hG0_not_bot : G0 ∉ (⊥ : Ideal (Poly3F E)) := by simpa using hG0
  -- Cut 1: cut `⊥` (dim 3, deg 1) by `G0` (deg <= d0) -> `P2` (dim 2, sum deg <= d0).
  let P2 : Finset (Ideal (Poly3F E)) := (Ideal.span {G0}).minimalPrimesFinset
  have hP2_sum : ∑ P ∈ P2, MvPolynomial.affineDegree P ≤ (d0 : ℚ) := by
    have hsum := MvPolynomial.principalCut_sum_affineDegree_minimalPrimes_le (P := (⊥ : Ideal (Poly3F E))) hG0_not_bot hd0
    simpa only [P2, bot_sup_eq, MvPolynomial.affineDegree_bot, mul_one] using hsum
  have hP2_dim : ∀ P ∈ P2, (MvPolynomial.affineHilbertPolynomial P).natDegree = 2 := fun P hP => by
    have hPm := Ideal.mem_minimalPrimesFinset.mp hP
    have hadd := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one (P := (⊥ : Ideal (Poly3F E))) hG0_not_bot (by simpa [bot_sup_eq] using hPm)
    rw [MvPolynomial.natDegree_affineHilbertPolynomial_bot, Nat.card_fin] at hadd; omega
  let P2_hit : Finset (Ideal (Poly3F E)) := P2.filter fun P => ∃ q ∈ T, P ≤ pointKer3 E q
  have hP2_esc : ∀ P ∈ P2_hit, ∃ h ∈ ℱ, h ∉ P := fun P hP => by
    obtain ⟨hP2, q, hqT, hPq⟩ := Finset.mem_filter.mp hP
    by_contra hall; push Not at hall
    have hI_le : I ≤ P := Ideal.span_le.mpr fun f hf => by
      rcases Set.mem_insert_iff.mp hf with hfG0 | hfF
      · subst hfG0; exact (Ideal.mem_minimalPrimesFinset.mp hP2).1.2 (Ideal.mem_span_singleton_self f)
      · exact hall f hfF
    have hPp : P.IsPrime := (Ideal.mem_minimalPrimesFinset.mp hP2).isPrime
    have heq : P = pointKer3 E q := le_antisymm hPq ((hT q hqT).2 ⟨hPp, hI_le⟩ hPq)
    have h2 := hP2_dim P hP2; rw [heq, natDegree_affineHilbertPolynomial_pointKer3] at h2; omega
  obtain ⟨G1, hG1_in, hG1_deg, hG1_avoid⟩ := exists_lincomb_avoiding_primes P2_hit
    (fun P hP => (Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hP).1).isPrime) ℱ hℱdeg hP2_esc
  have hG1_in_I : G1 ∈ I := Ideal.span_mono (Set.subset_insert G0 ℱ) hG1_in
  -- Cut 2: cut each `P ∈ P2_hit` (dim 2) by `G1` (deg <= D) -> `P1` (dim 1, sum deg <= d0 * D).
  let P1 : Finset (Ideal (Poly3F E)) := P2_hit.biUnion fun P => (P ⊔ Ideal.span {G1}).minimalPrimesFinset
  have hP1_sum : ∑ C ∈ P1, MvPolynomial.affineDegree C ≤ (d0 : ℚ) * (D : ℚ) := by
    calc ∑ C ∈ P1, MvPolynomial.affineDegree C
        ≤ ∑ P ∈ P2_hit, ∑ C ∈ (P ⊔ Ideal.span {G1}).minimalPrimesFinset, MvPolynomial.affineDegree C :=
          sum_biUnion_le_of_nonneg _ _ _ fun C => MvPolynomial.affineDegree_nonneg C
      _ ≤ ∑ P ∈ P2_hit, (D : ℚ) * MvPolynomial.affineDegree P := by
          refine Finset.sum_le_sum fun P hP => ?_
          have : P.IsPrime := (Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hP).1).isPrime
          exact MvPolynomial.principalCut_sum_affineDegree_minimalPrimes_le (hG1_avoid P hP) hG1_deg
      _ = (D : ℚ) * ∑ P ∈ P2_hit, MvPolynomial.affineDegree P := (Finset.mul_sum _ _ _).symm
      _ ≤ (D : ℚ) * ∑ P ∈ P2, MvPolynomial.affineDegree P :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => MvPolynomial.affineDegree_nonneg _) (Nat.cast_nonneg D)
      _ ≤ (D : ℚ) * (d0 : ℚ) := mul_le_mul_of_nonneg_left hP2_sum (Nat.cast_nonneg D)
      _ = (d0 : ℚ) * (D : ℚ) := mul_comm _ _
  have hP1_dim : ∀ C ∈ P1, (MvPolynomial.affineHilbertPolynomial C).natDegree = 1 := fun C hC => by
    obtain ⟨P, hP, hCP⟩ := Finset.mem_biUnion.mp hC
    have hP2 := (Finset.mem_filter.mp hP).1
    have : P.IsPrime := (Ideal.mem_minimalPrimesFinset.mp hP2).isPrime
    have hadd := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one (hG1_avoid P hP) (Ideal.mem_minimalPrimesFinset.mp hCP)
    have h2 := hP2_dim P hP2; omega
  have hP1_prime : ∀ C ∈ P1, C.IsPrime := fun C hC => by
    obtain ⟨_, _, hCP⟩ := Finset.mem_biUnion.mp hC; exact (Ideal.mem_minimalPrimesFinset.mp hCP).isPrime
  have hP1_G0 : ∀ C ∈ P1, G0 ∈ C := fun C hC => by
    obtain ⟨P, hP, hCP⟩ := Finset.mem_biUnion.mp hC
    exact (Ideal.mem_minimalPrimesFinset.mp hCP).1.2 (Ideal.mem_sup_left ((Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hP).1).1.2 (Ideal.mem_span_singleton_self G0)))
  let P1_hit : Finset (Ideal (Poly3F E)) := P1.filter fun C => ∃ q ∈ T, C ≤ pointKer3 E q
  have hP1_esc : ∀ C ∈ P1_hit, ∃ h ∈ ℱ, h ∉ C := fun C hC => by
    obtain ⟨hC1, q, hqT, hCq⟩ := Finset.mem_filter.mp hC
    by_contra hall; push Not at hall
    have hI_le : I ≤ C := Ideal.span_le.mpr fun f hf => by
      rcases Set.mem_insert_iff.mp hf with hfG0 | hfF
      · subst hfG0; exact hP1_G0 C hC1
      · exact hall f hfF
    have heq : C = pointKer3 E q := le_antisymm hCq ((hT q hqT).2 ⟨hP1_prime C hC1, hI_le⟩ hCq)
    have h1 := hP1_dim C hC1; rw [heq, natDegree_affineHilbertPolynomial_pointKer3] at h1; omega
  obtain ⟨G2, hG2_in, hG2_deg, hG2_avoid⟩ := exists_lincomb_avoiding_primes P1_hit
    (fun C hC => hP1_prime C (Finset.mem_filter.mp hC).1) ℱ hℱdeg hP1_esc
  have hG2_in_I : G2 ∈ I := Ideal.span_mono (Set.subset_insert G0 ℱ) hG2_in
  -- Cut 3: cut each `C ∈ P1_hit` (dim 1) by `G2` (deg <= D) -> `P0` (dim 0, sum deg <= d0 * D * D).
  let P0 : Finset (Ideal (Poly3F E)) := P1_hit.biUnion fun C => (C ⊔ Ideal.span {G2}).minimalPrimesFinset
  have hP0_sum : ∑ M ∈ P0, MvPolynomial.affineDegree M ≤ (d0 : ℚ) * (D : ℚ) * (D : ℚ) := by
    calc ∑ M ∈ P0, MvPolynomial.affineDegree M
        ≤ ∑ C ∈ P1_hit, ∑ M ∈ (C ⊔ Ideal.span {G2}).minimalPrimesFinset, MvPolynomial.affineDegree M :=
          sum_biUnion_le_of_nonneg _ _ _ fun M => MvPolynomial.affineDegree_nonneg M
      _ ≤ ∑ C ∈ P1_hit, (D : ℚ) * MvPolynomial.affineDegree C := by
          refine Finset.sum_le_sum fun C hC => ?_
          have : C.IsPrime := hP1_prime C (Finset.mem_filter.mp hC).1
          exact MvPolynomial.principalCut_sum_affineDegree_minimalPrimes_le (hG2_avoid C hC) hG2_deg
      _ = (D : ℚ) * ∑ C ∈ P1_hit, MvPolynomial.affineDegree C := (Finset.mul_sum _ _ _).symm
      _ ≤ (D : ℚ) * ∑ C ∈ P1, MvPolynomial.affineDegree C :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => MvPolynomial.affineDegree_nonneg _) (Nat.cast_nonneg D)
      _ ≤ (D : ℚ) * ((d0 : ℚ) * (D : ℚ)) := mul_le_mul_of_nonneg_left hP1_sum (Nat.cast_nonneg D)
      _ = (d0 : ℚ) * (D : ℚ) * (D : ℚ) := by ring
  -- Every `q ∈ T` has `pointKer3 E q ∈ P0`!
  have hT_sub : T.image (pointKer3 E) ⊆ P0 := by
    intro M hM
    obtain ⟨q, hqT, rfl⟩ := Finset.mem_image.mp hM
    have : (pointKer3 E q).IsPrime := pointKer3_isPrime q
    have hG0_q : Ideal.span {G0} ≤ pointKer3 E q :=
      (Ideal.span_singleton_le_iff_mem _).mpr ((hT q hqT).1.2 hG0_in_I)
    obtain ⟨P, hPmin, hPq⟩ := Ideal.exists_minimalPrimes_le hG0_q
    have hP_hit : P ∈ P2_hit := Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hPmin, q, hqT, hPq⟩
    have hPG1_q : P ⊔ Ideal.span {G1} ≤ pointKer3 E q :=
      sup_le hPq ((Ideal.span_singleton_le_iff_mem _).mpr ((hT q hqT).1.2 hG1_in_I))
    obtain ⟨C, hCmin, hCq⟩ := Ideal.exists_minimalPrimes_le hPG1_q
    have hC1 : C ∈ P1 := Finset.mem_biUnion.mpr ⟨P, hP_hit, Ideal.mem_minimalPrimesFinset.mpr hCmin⟩
    have hC_hit : C ∈ P1_hit := Finset.mem_filter.mpr ⟨hC1, q, hqT, hCq⟩
    have hCG2_q : C ⊔ Ideal.span {G2} ≤ pointKer3 E q :=
      sup_le hCq ((Ideal.span_singleton_le_iff_mem _).mpr ((hT q hqT).1.2 hG2_in_I))
    obtain ⟨M0, hM0min, hM0q⟩ := Ideal.exists_minimalPrimes_le hCG2_q
    have hM0_dim0 : (MvPolynomial.affineHilbertPolynomial M0).natDegree = 0 := by
      have : C.IsPrime := hP1_prime C hC1
      have hadd := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one (hG2_avoid C hC_hit) hM0min
      have h1 := hP1_dim C hC1; omega
    have hM0_eq : M0 = pointKer3 E q := eq_pointKer3_of_le_of_dim_zero hM0min.isPrime hM0_dim0 hM0q
    rw [← hM0_eq]
    exact Finset.mem_biUnion.mpr ⟨C, hC_hit, Ideal.mem_minimalPrimesFinset.mpr hM0min⟩
  have hcardQ : (T.card : ℚ) ≤ (d0 : ℚ) * (D : ℚ) * (D : ℚ) := by
    calc (T.card : ℚ)
        = ((T.image (pointKer3 E)).card : ℚ) := by rw [Finset.card_image_of_injective T pointKer3_injective]
      _ = ∑ _M ∈ T.image (pointKer3 E), (1 : ℚ) := by simp
      _ = ∑ M ∈ T.image (pointKer3 E), MvPolynomial.affineDegree M :=
          Finset.sum_congr rfl fun M hM => by
            obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hM; exact (affineDegree_pointKer3 q).symm
      _ ≤ ∑ M ∈ P0, MvPolynomial.affineDegree M :=
          Finset.sum_le_sum_of_subset_of_nonneg hT_sub fun M _ _ => MvPolynomial.affineDegree_nonneg M
      _ ≤ (d0 : ℚ) * (D : ℚ) * (D : ℚ) := hP0_sum
  exact_mod_cast hcardQ

/-- **3-Cut Ordinary Affine Bezout for Three Fixed Equations `⟨G1, G2, G3⟩`:**
Any Finset `T` of isolated points of `Ideal.span {G1, G2, G3}` satisfies `T.card <= d1 * d2 * d3`. -/
private lemma ordinary_iso_card_le_three {E : Type*} [Field E]
    {G1 G2 G3 : Poly3F E} {d1 d2 d3 : ℕ}
    (hG1 : G1 ≠ 0) (hd1 : G1.totalDegree ≤ d1) (hd2 : G2.totalDegree ≤ d2) (hd3 : G3.totalDegree ≤ d3)
    {T : Finset (Fin 3 → E)}
    (hT : ∀ q ∈ T, (Ideal.span ({G1, G2, G3} : Set (Poly3F E))).IsMinimalPrime (pointKer3 E q)) :
    T.card ≤ d1 * d2 * d3 := by
  classical
  let I : Ideal (Poly3F E) := Ideal.span {G1, G2, G3}
  have hG1_not_bot : G1 ∉ (⊥ : Ideal (Poly3F E)) := by simpa using hG1
  let P2 : Finset (Ideal (Poly3F E)) := (Ideal.span {G1}).minimalPrimesFinset
  have hP2_sum : ∑ P ∈ P2, MvPolynomial.affineDegree P ≤ (d1 : ℚ) := by
    have hsum := MvPolynomial.principalCut_sum_affineDegree_minimalPrimes_le (P := (⊥ : Ideal (Poly3F E))) hG1_not_bot hd1
    simpa only [P2, bot_sup_eq, MvPolynomial.affineDegree_bot, mul_one] using hsum
  have hP2_dim : ∀ P ∈ P2, (MvPolynomial.affineHilbertPolynomial P).natDegree = 2 := fun P hP => by
    have hPm := Ideal.mem_minimalPrimesFinset.mp hP
    have hadd := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one (P := (⊥ : Ideal (Poly3F E))) hG1_not_bot (by simpa [bot_sup_eq] using hPm)
    rw [MvPolynomial.natDegree_affineHilbertPolynomial_bot, Nat.card_fin] at hadd; omega
  let P2_hit : Finset (Ideal (Poly3F E)) := P2.filter fun P => ∃ q ∈ T, P ≤ pointKer3 E q
  have hG2_avoid : ∀ P ∈ P2_hit, G2 ∉ P := fun P hP hG2P => by
    obtain ⟨hP2, q, hqT, hPq⟩ := Finset.mem_filter.mp hP
    have hPp := (Ideal.mem_minimalPrimesFinset.mp hP2).isPrime
    have : P.IsPrime := hPp
    have : (pointKer3 E q).IsPrime := pointKer3_isPrime q
    have hPG3_q : P ⊔ Ideal.span {G3} ≤ pointKer3 E q :=
      sup_le hPq ((Ideal.span_singleton_le_iff_mem _).mpr ((hT q hqT).1.2 (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))))
    obtain ⟨Q, hQmin, hQq⟩ := Ideal.exists_minimalPrimes_le hPG3_q
    have hI_le : I ≤ Q := Ideal.span_le.mpr fun f hf => by
      rcases hf with hf1 | hf2 | hf3
      · subst hf1; exact hQmin.1.2 (Ideal.mem_sup_left ((Ideal.mem_minimalPrimesFinset.mp hP2).1.2 (Ideal.mem_span_singleton_self f)))
      · subst hf2; exact hQmin.1.2 (Ideal.mem_sup_left hG2P)
      · subst hf3; exact hQmin.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self f))
    have hQeq : Q = pointKer3 E q := le_antisymm hQq ((hT q hqT).2 ⟨hQmin.isPrime, hI_le⟩ hQq)
    by_cases hG3P : G3 ∈ P
    · have hPQ : P ≤ Q := le_sup_left.trans hQmin.1.2
      have hsup : P ⊔ Ideal.span {G3} = P := sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hG3P)
      have hPmin' : (P ⊔ Ideal.span {G3}).IsMinimalPrime P := by
        rw [hsup]; exact ⟨⟨hPp, le_rfl⟩, fun _ ⟨_, hle⟩ _ => hle⟩
      have hQP : Q ≤ P := hQmin.2 hPmin'.1 hPQ
      have hPeQ : P = pointKer3 E q := le_antisymm hPq ((hT q hqT).2 ⟨hPp, hI_le.trans hQP⟩ hPq)
      have h2 := hP2_dim P hP2; rw [hPeQ, natDegree_affineHilbertPolynomial_pointKer3] at h2; omega
    · have hadd := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hG3P hQmin
      have h2 := hP2_dim P hP2; rw [hQeq, natDegree_affineHilbertPolynomial_pointKer3] at hadd; omega
  let P1 : Finset (Ideal (Poly3F E)) := P2_hit.biUnion fun P => (P ⊔ Ideal.span {G2}).minimalPrimesFinset
  have hP1_sum : ∑ C ∈ P1, MvPolynomial.affineDegree C ≤ (d1 : ℚ) * (d2 : ℚ) := by
    calc ∑ C ∈ P1, MvPolynomial.affineDegree C
        ≤ ∑ P ∈ P2_hit, ∑ C ∈ (P ⊔ Ideal.span {G2}).minimalPrimesFinset, MvPolynomial.affineDegree C :=
          sum_biUnion_le_of_nonneg _ _ _ fun C => MvPolynomial.affineDegree_nonneg C
      _ ≤ ∑ P ∈ P2_hit, (d2 : ℚ) * MvPolynomial.affineDegree P := by
          refine Finset.sum_le_sum fun P hP => ?_
          have : P.IsPrime := (Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hP).1).isPrime
          exact MvPolynomial.principalCut_sum_affineDegree_minimalPrimes_le (hG2_avoid P hP) hd2
      _ = (d2 : ℚ) * ∑ P ∈ P2_hit, MvPolynomial.affineDegree P := (Finset.mul_sum _ _ _).symm
      _ ≤ (d2 : ℚ) * ∑ P ∈ P2, MvPolynomial.affineDegree P :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => MvPolynomial.affineDegree_nonneg _) (Nat.cast_nonneg d2)
      _ ≤ (d2 : ℚ) * (d1 : ℚ) := mul_le_mul_of_nonneg_left hP2_sum (Nat.cast_nonneg d2)
      _ = (d1 : ℚ) * (d2 : ℚ) := mul_comm _ _
  have hP1_dim : ∀ C ∈ P1, (MvPolynomial.affineHilbertPolynomial C).natDegree = 1 := fun C hC => by
    obtain ⟨P, hP, hCP⟩ := Finset.mem_biUnion.mp hC
    have hP2 := (Finset.mem_filter.mp hP).1
    have : P.IsPrime := (Ideal.mem_minimalPrimesFinset.mp hP2).isPrime
    have hadd := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one
      (hG2_avoid P hP) (Ideal.mem_minimalPrimesFinset.mp hCP)
    have h2 := hP2_dim P hP2; omega
  have hP1_prime : ∀ C ∈ P1, C.IsPrime := fun C hC => by
    obtain ⟨_, _, hCP⟩ := Finset.mem_biUnion.mp hC; exact (Ideal.mem_minimalPrimesFinset.mp hCP).isPrime
  let P1_hit : Finset (Ideal (Poly3F E)) := P1.filter fun C => ∃ q ∈ T, C ≤ pointKer3 E q
  have hG3_avoid : ∀ C ∈ P1_hit, G3 ∉ C := fun C hC hG3C => by
    obtain ⟨hC1, q, hqT, hCq⟩ := Finset.mem_filter.mp hC
    obtain ⟨P, hP, hCP⟩ := Finset.mem_biUnion.mp hC1
    have hI_le : I ≤ C := Ideal.span_le.mpr fun f hf => by
      rcases hf with hf1 | hf2 | hf3
      · subst hf1; exact (Ideal.mem_minimalPrimesFinset.mp hCP).1.2 (Ideal.mem_sup_left ((Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hP).1).1.2 (Ideal.mem_span_singleton_self f)))
      · subst hf2; exact (Ideal.mem_minimalPrimesFinset.mp hCP).1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self f))
      · subst hf3; exact hG3C
    have heq : C = pointKer3 E q := le_antisymm hCq ((hT q hqT).2 ⟨hP1_prime C hC1, hI_le⟩ hCq)
    have h1 := hP1_dim C hC1; rw [heq, natDegree_affineHilbertPolynomial_pointKer3] at h1; omega
  let P0 : Finset (Ideal (Poly3F E)) := P1_hit.biUnion fun C => (C ⊔ Ideal.span {G3}).minimalPrimesFinset
  have hP0_sum : ∑ M ∈ P0, MvPolynomial.affineDegree M ≤ (d1 : ℚ) * (d2 : ℚ) * (d3 : ℚ) := by
    calc ∑ M ∈ P0, MvPolynomial.affineDegree M
        ≤ ∑ C ∈ P1_hit, ∑ M ∈ (C ⊔ Ideal.span {G3}).minimalPrimesFinset, MvPolynomial.affineDegree M :=
          sum_biUnion_le_of_nonneg _ _ _ fun M => MvPolynomial.affineDegree_nonneg M
      _ ≤ ∑ C ∈ P1_hit, (d3 : ℚ) * MvPolynomial.affineDegree C := by
          refine Finset.sum_le_sum fun C hC => ?_
          have : C.IsPrime := hP1_prime C (Finset.mem_filter.mp hC).1
          exact MvPolynomial.principalCut_sum_affineDegree_minimalPrimes_le (hG3_avoid C hC) hd3
      _ = (d3 : ℚ) * ∑ C ∈ P1_hit, MvPolynomial.affineDegree C := (Finset.mul_sum _ _ _).symm
      _ ≤ (d3 : ℚ) * ∑ C ∈ P1, MvPolynomial.affineDegree C :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => MvPolynomial.affineDegree_nonneg _) (Nat.cast_nonneg d3)
      _ ≤ (d3 : ℚ) * ((d1 : ℚ) * (d2 : ℚ)) := mul_le_mul_of_nonneg_left hP1_sum (Nat.cast_nonneg d3)
      _ = (d1 : ℚ) * (d2 : ℚ) * (d3 : ℚ) := by ring
  have hT_sub : T.image (pointKer3 E) ⊆ P0 := by
    intro M hM
    obtain ⟨q, hqT, rfl⟩ := Finset.mem_image.mp hM
    have : (pointKer3 E q).IsPrime := pointKer3_isPrime q
    have hG1_q : Ideal.span {G1} ≤ pointKer3 E q :=
      (Ideal.span_singleton_le_iff_mem _).mpr ((hT q hqT).1.2 (Ideal.subset_span (Set.mem_insert _ _)))
    obtain ⟨P, hPmin, hPq⟩ := Ideal.exists_minimalPrimes_le hG1_q
    have hP_hit : P ∈ P2_hit := Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hPmin, q, hqT, hPq⟩
    have hPG2_q : P ⊔ Ideal.span {G2} ≤ pointKer3 E q :=
      sup_le hPq ((Ideal.span_singleton_le_iff_mem _).mpr ((hT q hqT).1.2 (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))
    obtain ⟨C, hCmin, hCq⟩ := Ideal.exists_minimalPrimes_le hPG2_q
    have hC1 : C ∈ P1 := Finset.mem_biUnion.mpr ⟨P, hP_hit, Ideal.mem_minimalPrimesFinset.mpr hCmin⟩
    have hC_hit : C ∈ P1_hit := Finset.mem_filter.mpr ⟨hC1, q, hqT, hCq⟩
    have hCG3_q : C ⊔ Ideal.span {G3} ≤ pointKer3 E q :=
      sup_le hCq ((Ideal.span_singleton_le_iff_mem _).mpr ((hT q hqT).1.2 (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))))
    obtain ⟨M0, hM0min, hM0q⟩ := Ideal.exists_minimalPrimes_le hCG3_q
    have hM0_dim0 : (MvPolynomial.affineHilbertPolynomial M0).natDegree = 0 := by
      have : C.IsPrime := hP1_prime C hC1
      have hadd := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one (hG3_avoid C hC_hit) hM0min
      have h1 := hP1_dim C hC1; omega
    have hM0_eq : M0 = pointKer3 E q := eq_pointKer3_of_le_of_dim_zero hM0min.isPrime hM0_dim0 hM0q
    rw [← hM0_eq]
    exact Finset.mem_biUnion.mpr ⟨C, hC_hit, Ideal.mem_minimalPrimesFinset.mpr hM0min⟩
  have hcardQ : (T.card : ℚ) ≤ (d1 : ℚ) * (d2 : ℚ) * (d3 : ℚ) := by
    calc (T.card : ℚ)
        = ((T.image (pointKer3 E)).card : ℚ) := by rw [Finset.card_image_of_injective T pointKer3_injective]
      _ = ∑ _M ∈ T.image (pointKer3 E), (1 : ℚ) := by simp
      _ = ∑ M ∈ T.image (pointKer3 E), MvPolynomial.affineDegree M :=
          Finset.sum_congr rfl fun M hM => by
            obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hM; exact (affineDegree_pointKer3 q).symm
      _ ≤ ∑ M ∈ P0, MvPolynomial.affineDegree M :=
          Finset.sum_le_sum_of_subset_of_nonneg hT_sub fun M _ _ => MvPolynomial.affineDegree_nonneg M
      _ ≤ (d1 : ℚ) * (d2 : ℚ) * (d3 : ℚ) := hP0_sum
  exact_mod_cast hcardQ

private lemma exists_pullback_finset {E : Type*} [Field E] [IsAlgClosed E] {u v w : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (huE : (u : E) ≠ 0) (hvE : (v : E) ≠ 0) (hwE : (w : E) ≠ 0)
    (T : Finset (Fin 3 → E)) :
    ∃ (t : Fin 3 → E) (T_pull : Finset (Fin 3 → E)),
      T_pull.card = u * v * w * T.card ∧
      ∀ q ∈ T_pull, ∃ p ∈ T, q 0 ^ u = p 0 - t 0 ∧ q 1 ^ v = p 1 - t 1 ∧ q 2 ^ w = p 2 - t 2 := by
  classical
  have : Infinite E := infinite_of_isAlgClosed
  have hex_t : ∀ i : Fin 3, ∃ ti : E, ∀ p ∈ T, p i - ti ≠ 0 := fun i => by
    obtain ⟨ti, hti⟩ := Set.Infinite.nonempty (Set.infinite_univ.sdiff (T.image fun p => p i).finite_toSet)
    exact ⟨ti, fun p hp h0 => hti.2 (Finset.mem_image.mpr ⟨p, hp, sub_eq_zero.mp h0⟩)⟩
  choose t ht using hex_t
  have hfib : ∀ p ∈ T, ∃ Fp : Finset (Fin 3 → E), Fp.card = u * v * w ∧
      ∀ q ∈ Fp, q 0 ^ u = p 0 - t 0 ∧ q 1 ^ v = p 1 - t 1 ∧ q 2 ^ w = p 2 - t 2 := fun p hp => by
    obtain ⟨S0, hS0c, hS0m⟩ := card_powRoots_eq hu huE (ht 0 p hp)
    obtain ⟨S1, hS1c, hS1m⟩ := card_powRoots_eq hv hvE (ht 1 p hp)
    obtain ⟨S2, hS2c, hS2m⟩ := card_powRoots_eq hw hwE (ht 2 p hp)
    let mk3 : (E × E) × E → (Fin 3 → E) := fun ⟨⟨a, b⟩, c⟩ => ![a, b, c]
    have hmk3_inj : Function.Injective mk3 := fun ⟨⟨a1, b1⟩, c1⟩ ⟨⟨a2, b2⟩, c2⟩ h => by
      have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
      simp only [mk3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
      subst h0; subst h1; subst h2; rfl
    let Fp := ((S0 ×ˢ S1) ×ˢ S2).image mk3
    refine ⟨Fp, ?_, fun q hq => ?_⟩
    · rw [Finset.card_image_of_injective _ hmk3_inj, Finset.card_product, Finset.card_product, hS0c, hS1c, hS2c]
    · obtain ⟨⟨⟨a, b⟩, c⟩, hmem, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hab, hc⟩ := Finset.mem_product.mp hmem
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
      exact ⟨(hS0m a).mp ha, (hS1m b).mp hb, (hS2m c).mp hc⟩
  choose fib hfib_card hfib_mem using fun p : T => hfib p.1 p.2
  let T_pull : Finset (Fin 3 → E) := T.attach.biUnion fib
  have hdisj : Set.PairwiseDisjoint (T.attach : Set T) fib := fun p1 _ p2 _ hne => by
    rw [Function.onFun, Finset.disjoint_left]
    intro q hq1 hq2
    obtain ⟨h10, h11, h12⟩ := hfib_mem p1 q hq1
    obtain ⟨h20, h21, h22⟩ := hfib_mem p2 q hq2
    apply hne; apply Subtype.ext; funext i
    fin_cases i
    · exact sub_left_injective (h10.symm.trans h20)
    · exact sub_left_injective (h11.symm.trans h21)
    · exact sub_left_injective (h12.symm.trans h22)
  refine ⟨t, T_pull, ?_, fun q hq => ?_⟩
  · rw [Finset.card_biUnion hdisj]
    rw [Finset.sum_congr rfl fun p _ => hfib_card p, Finset.sum_const, Finset.card_attach, smul_eq_mul, mul_comm]
  · obtain ⟨p, _, hqp⟩ := Finset.mem_biUnion.mp hq
    exact ⟨p.1, p.2, hfib_mem p q hqp⟩

/-- **Weighted `(u, v, w)` Isolated-Point Bezout Theorem (Family Form, for `ordinary.md`):**
Over `[Field E] [IsAlgClosed E]` with `u, v, w > 0` nonzero in `E`, if `R0 ≠ 0` has
`wdeg3 u v w R0 <= d0` and every `h ∈ ℱ` has `wdeg3 u v w h <= D`, then any Finset `T` of
isolated points of `Ideal.span (insert R0 ℱ)` satisfies `u * v * w * T.card <= d0 * D * D`. -/
theorem weighted_iso_card_le_family {E : Type*} [Field E] [IsAlgClosed E] {u v w d0 D : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (huE : (u : E) ≠ 0) (hvE : (v : E) ≠ 0) (hwE : (w : E) ≠ 0)
    {R0 : Poly3F E} (hR0 : R0 ≠ 0) (hd0 : wdeg3 u v w R0 ≤ d0)
    (ℱ : Set (Poly3F E)) (hℱdeg : ∀ h ∈ ℱ, wdeg3 u v w h ≤ D)
    {T : Finset (Fin 3 → E)}
    (hT : ∀ p ∈ T, (Ideal.span (insert R0 ℱ)).IsMinimalPrime (pointKer3 E p)) :
    u * v * w * T.card ≤ d0 * D * D := by
  have : Infinite E := infinite_of_isAlgClosed
  obtain ⟨t, T_pull, hcard, hmem⟩ := exists_pullback_finset hu hv hw huE hvE hwE T
  let φ : Poly3F E →+* Poly3F E := (powPull3 E u v w).toRingHom.comp (shift3 E t).toRingHom
  let G0 : Poly3F E := φ R0
  let ℱ_pull : Set (Poly3F E) := φ '' ℱ
  have hG0_ne : G0 ≠ 0 := by
    refine powPull3_ne_zero hu hv hw ?_
    intro h0; exact hR0 ((shift3 E t).injective (h0.trans (map_zero (shift3 E t)).symm))
  have hG0_deg : G0.totalDegree ≤ d0 :=
    (totalDegree_powPull3_le u v w _).trans ((wdeg3_shift3_le u v w t R0).trans hd0)
  have hℱ_deg : ∀ g ∈ ℱ_pull, g.totalDegree ≤ D := by
    rintro _ ⟨h, hh, rfl⟩
    exact (totalDegree_powPull3_le u v w _).trans ((wdeg3_shift3_le u v w t h).trans (hℱdeg h hh))
  have hspan_eq : (Ideal.span (insert R0 ℱ)).map φ = Ideal.span (insert G0 ℱ_pull) := by
    rw [Ideal.map_span, Set.image_insert_eq]
  have hT_pull : ∀ q ∈ T_pull, (Ideal.span (insert G0 ℱ_pull)).IsMinimalPrime (pointKer3 E q) := by
    intro q hq
    obtain ⟨p, hpT, hq0, hq1, hq2⟩ := hmem q hq
    have hshift : ((Ideal.span (insert R0 ℱ)).map (shift3 E t).toRingHom).IsMinimalPrime
        (pointKer3 E (fun i => p i - t i)) := by
      rw [← map_pointKer3_shift3 t p]
      exact isMinimalPrime_map_algEquiv (shift3 E t) (hT p hpT)
    have hpull := isMinimalPrime_powPull3 hu hv hw hshift ⟨hq0, hq1, hq2⟩
    rw [Ideal.map_map] at hpull
    rwa [← hspan_eq]
  rw [← hcard]
  exact ordinary_iso_card_le_family hG0_ne hG0_deg ℱ_pull hℱ_deg hT_pull

/-- **Weighted `(u, v, w)` Isolated-Point Bezout Theorem (3-Equation Form, for `monic.md`):**
For `f1 ≠ 0` and `f2, f3` of `(u, v, w)`-weighted degrees `<= d1, d2, d3`, any Finset `T` of
isolated points of `Ideal.span {f1, f2, f3}` satisfies `u * v * w * T.card <= d1 * d2 * d3`. -/
theorem weighted_iso_card_le_three {E : Type*} [Field E] [IsAlgClosed E] {u v w d1 d2 d3 : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (huE : (u : E) ≠ 0) (hvE : (v : E) ≠ 0) (hwE : (w : E) ≠ 0)
    {f1 f2 f3 : Poly3F E} (hf1 : f1 ≠ 0)
    (hd1 : wdeg3 u v w f1 ≤ d1) (hd2 : wdeg3 u v w f2 ≤ d2) (hd3 : wdeg3 u v w f3 ≤ d3)
    {T : Finset (Fin 3 → E)}
    (hT : ∀ p ∈ T, (Ideal.span ({f1, f2, f3} : Set (Poly3F E))).IsMinimalPrime (pointKer3 E p)) :
    u * v * w * T.card ≤ d1 * d2 * d3 := by
  obtain ⟨t, T_pull, hcard, hmem⟩ := exists_pullback_finset hu hv hw huE hvE hwE T
  let φ : Poly3F E →+* Poly3F E := (powPull3 E u v w).toRingHom.comp (shift3 E t).toRingHom
  have hG1_ne : φ f1 ≠ 0 := powPull3_ne_zero hu hv hw fun h0 =>
    hf1 ((shift3 E t).injective (h0.trans (map_zero (shift3 E t)).symm))
  have hG1_deg : (φ f1).totalDegree ≤ d1 := (totalDegree_powPull3_le u v w _).trans ((wdeg3_shift3_le u v w t f1).trans hd1)
  have hG2_deg : (φ f2).totalDegree ≤ d2 := (totalDegree_powPull3_le u v w _).trans ((wdeg3_shift3_le u v w t f2).trans hd2)
  have hG3_deg : (φ f3).totalDegree ≤ d3 := (totalDegree_powPull3_le u v w _).trans ((wdeg3_shift3_le u v w t f3).trans hd3)
  have hspan_eq : (Ideal.span ({f1, f2, f3} : Set (Poly3F E))).map φ = Ideal.span ({φ f1, φ f2, φ f3} : Set (Poly3F E)) := by
    rw [Ideal.map_span, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
  have hT_pull : ∀ q ∈ T_pull, (Ideal.span ({φ f1, φ f2, φ f3} : Set (Poly3F E))).IsMinimalPrime (pointKer3 E q) := by
    intro q hq
    obtain ⟨p, hpT, hq0, hq1, hq2⟩ := hmem q hq
    have hshift : ((Ideal.span ({f1, f2, f3} : Set (Poly3F E))).map (shift3 E t).toRingHom).IsMinimalPrime
        (pointKer3 E (fun i => p i - t i)) := by
      rw [← map_pointKer3_shift3 t p]
      exact isMinimalPrime_map_algEquiv (shift3 E t) (hT p hpT)
    have hpull := isMinimalPrime_powPull3 hu hv hw hshift ⟨hq0, hq1, hq2⟩
    rw [Ideal.map_map] at hpull
    rwa [← hspan_eq]
  rw [← hcard]
  exact ordinary_iso_card_le_three hG1_ne hG1_deg hG2_deg hG3_deg hT_pull

end

end Koala7065.QuadWeightedBezout

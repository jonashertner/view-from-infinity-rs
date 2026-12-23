import ProximityPrize.SubmissionLower.IsolatedJet33J7065

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 24000

/-!
# Order-3 Slim Isolation, 4D Box Replacement, Tangential Order, and `Jets6` Projection (`QuadSlim7065.lean`)

Completes the Order-3 `Slim` layer on top of `IsolatedJet33J7065` (`Poly4Z`, `bound4`, `finish4`,
`Cover4`, `cover4`) and polymorphic `Koala7054.Slim` (`pass`, `cancel_pole`, `finite_thick`,
`thick_mass`, `Grow`, `Wide.rank`):

1. **Unscaled 4D Room, `box5`, and Multi-Cut Replacement:**
   - `exps4U`, `count4U`, `room4U`, `rows4U`, `finrank_room4U`, `first_row4U`, `Cover4U`,
     `cover4U_four`, `Cover4U.replace_one`
   - `box5 B J := (B, J, J / 2, J / 3)`, `idx4`, `mem_box5`, `prime_part4`, `box5_dvd`,
     `second4U`, `pair_bound4`, `another4U`, `Cover4U.replace_two`, `Cover4U.small_Y`
   - `isolatedWith4`, `combine4`, `transfer4`, `Reduce4`, `reduce4`, `Shorten4`, `Shorten4.use`
   - Unscaled 4D `Chart4U` and `cover4U` for any `6 ∣ c.2.1` chamber cap `c`.
2. **4D Tangential Order & Hypersurface Power (`grad4`, `along4`, `pass_at_hypersurface4`):**
   - Lifts `Koala7054.Slim.pass.at_hypersurface` from `Fin 3` to `Fin 4` using polymorphic
     `Koala6977.HigherDetect` and `taylor_in_power`.
3. **`Jets6 -> Poly4Z` Frobenius Specialization Projection (`reduce6`):**
   - `powZ5`, `reduce6`, `reduce6_pack6`, `reduce6_xyzw`, `reduce6_zz`, `reduce6_vv`,
     `red6_D`, `twist6`, `reduce6_twist6`.
-/

namespace Koala7065.QuadSlim

noncomputable section

open Finset MvPolynomial
open Koala7000.IsolatedJet22J (p7000 BaseField RatZ)
open Koala7054.Slim (cancel_pole Grow finite_thick thick_mass taylor_in_power)
open Koala7054.Slim.Wide (Wider)
open Koala7065.QuadJetBase (Poly5s Poly6 Jets6 pack6 pack6_C pack6_X Cap5 Chamber5 addCap5
  scaleCap5 leCap5 Support5BJ4 Support5BJ4_finite zero_mem_Support5BJ4)
open Koala7065.Bezout5Cap (Support5BJ4_add_of_dvd6)
open Koala7065.IsolatedJet33J (Poly4Z toPoly4Z bound4 finish4 IsolatedCurve33J_7065 lamMode1_5)
open scoped Classical BigOperators Pointwise

local instance : Field BaseField := inferInstance
local instance : CommRing Poly5s := inferInstance
local instance : CommRing Poly4Z := inferInstance

local instance : Infinite RatZ :=
  Infinite.of_injective _ (IsFractionRing.injective (Polynomial BaseField) RatZ)

/-! ### Section 1: Unscaled 4D Room, `box5`, Multi-Cut Replacement, and `Shorten4` -/

/-- Unscaled Order-3 exponent support `Support5BJ4 c.1 c.2.1` matching `IsolatedCurve33J_7065`. -/
def exps4U (c : Cap5) : Set (Fin 4 →₀ ℕ) := Support5BJ4 c.1 c.2.1

/-- Lattice count of the unscaled 4D polytope `exps4U c`. -/
def count4U (c : Cap5) : ℕ := (exps4U c).ncard

/-- `RatZ`-vector space of `Poly4Z` polynomials supported inside unscaled `exps4U c`. -/
def room4U (c : Cap5) : Submodule RatZ Poly4Z := MvPolynomial.restrictSupport RatZ (exps4U c)

lemma room4U_iff {c : Cap5} {f : Poly4Z} :
    f ∈ room4U c ↔ ∀ m ∈ f.support, m ∈ exps4U c := Iff.rfl

lemma room4U_le {c e : Cap5} (h : leCap5 c e) : room4U c ≤ room4U e := by
  intro f hf m hm
  have hmem := room4U_iff.mp hf m hm
  simp only [exps4U, Support5BJ4, Set.mem_ofPred_eq] at hmem ⊢
  exact ⟨by have := h.1; omega, by have := h.2.1; omega⟩

/-- Subspace of `room4U c` vanishing modulo `P`. -/
def rows4U (c : Cap5) (P : Ideal Poly4Z) : Submodule RatZ Poly4Z :=
  room4U c ⊓ P.restrictScalars RatZ

lemma finrank_room4U (c : Cap5) :
    Module.finrank RatZ (room4U c) = count4U c := by
  classical
  have hfin : (exps4U c).Finite := Support5BJ4_finite _ _
  let s := hfin.toFinset
  let b : s → room4U c := fun i =>
    ⟨MvPolynomial.monomial i.1 (1 : RatZ), by
      intro m hm
      have hEq : m = i.1 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
      exact hEq ▸ hfin.mem_toFinset.mp i.2⟩
  have hli : LinearIndependent RatZ b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hv := congr_arg (fun x : room4U c => x.1.coeff i.1) hg
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero,
      MvPolynomial.coeff_zero, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul] at hv
    rw [Finset.sum_eq_single i] at hv
    · simpa [b] using hv
    · intro j _ hji
      have hne : j.1 ≠ i.1 := fun h => hji (Subtype.ext h)
      simp [b, MvPolynomial.coeff_monomial, hne]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  have hsp : ⊤ ≤ Submodule.span RatZ (Set.range b) := by
    rintro ⟨f, hf⟩ _
    have hsum : (⟨f, hf⟩ : room4U c) = ∑ i ∈ f.support.attach,
        (f.coeff i.1) • b ⟨i.1, hfin.mem_toFinset.mpr (room4U_iff.mp hf i.1 i.2)⟩ := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, b, MvPolynomial.smul_monomial,
        smul_eq_mul, mul_one]
      conv_lhs => rw [f.as_sum]
      exact (Finset.sum_attach f.support fun m => MvPolynomial.monomial m (f.coeff m)).symm
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  let bas : Module.Basis s RatZ (room4U c) := Module.Basis.mk hli hsp
  rw [Module.finrank_eq_card_basis bas, Fintype.card_coe, count4U, ← Set.ncard_coe_finset,
    Set.Finite.coe_toFinset]

instance room4U_finite (c : Cap5) : Module.Finite RatZ (room4U c) := by
  have hfin : (exps4U c).Finite := Support5BJ4_finite _ _
  refine Module.Finite.of_fg_top ⟨hfin.toFinset.attach.image fun m =>
    ⟨MvPolynomial.monomial m.1 (1 : RatZ), fun a ha =>
      (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ha)) ▸
        hfin.mem_toFinset.mp m.2⟩, ?_⟩
  rw [eq_top_iff]; rintro ⟨f, hf⟩ _
  have hsum : (⟨f, hf⟩ : room4U c) = ∑ m ∈ f.support.attach,
      (f.coeff m.1) • (⟨MvPolynomial.monomial m.1 (1 : RatZ), fun a ha =>
        (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ha)) ▸
          room4U_iff.mp hf m.1 m.2⟩ : room4U c) := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, MvPolynomial.smul_monomial,
      smul_eq_mul, mul_one]
    conv_lhs => rw [f.as_sum]
    exact (Finset.sum_attach f.support fun m => MvPolynomial.monomial m (f.coeff m)).symm
  rw [hsum]
  refine Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr
    ⟨⟨m.1, hfin.mem_toFinset.mpr (room4U_iff.mp hf m.1 m.2)⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩)

lemma first_row4U {P : Ideal Poly4Z} [Module.Finite RatZ (Poly4Z ⧸ P)] {e : Cap5}
    (hn : Module.finrank RatZ (Poly4Z ⧸ P) < count4U e) :
    ∃ a ∈ rows4U e P, a ≠ 0 := by
  let l : room4U e →ₗ[RatZ] (Poly4Z ⧸ P) :=
    (Ideal.Quotient.mkₐ RatZ P).toLinearMap.comp (room4U e).subtype
  have hlt : Module.finrank RatZ (Poly4Z ⧸ P) < Module.finrank RatZ (room4U e) := by
    rwa [finrank_room4U e]
  have hker_ne : LinearMap.ker l ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective l := LinearMap.ker_eq_bot.mp hbot
    exact hlt.not_ge (LinearMap.finrank_le_finrank_of_injective hinj)
  obtain ⟨⟨a, ha⟩, hker, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨a, ⟨ha, Ideal.Quotient.eq_zero_iff_mem.mp hker⟩, fun h0 => hne (Subtype.ext h0)⟩

/-- Unscaled 4D isolation cover predicate: every proper subprime `Q < P` misses some element of
`rows4U c P`. -/
def Cover4U (c : Cap5) (P : Ideal Poly4Z) : Prop :=
  ∀ Q : Ideal Poly4Z, Q.IsPrime → Q < P → ∃ a ∈ rows4U c P, a ∉ Q

lemma cover4U_mono {c e : Cap5} {P : Ideal Poly4Z} (h : leCap5 c e) (hc : Cover4U c P) :
    Cover4U e P := fun Q hQ hlt => by
  obtain ⟨a, ha, hna⟩ := hc Q hQ hlt
  exact ⟨a, ⟨room4U_le h ha.1, ha.2⟩, hna⟩

lemma cover4U_four {c : Cap5} {P : Ideal Poly4Z} {f g r w : Poly4Z}
    (h : (Ideal.span ({f, g, r, w} : Set Poly4Z)).IsMinimalPrime P)
    (hf : f ∈ room4U c) (hg : g ∈ room4U c) (hr : r ∈ room4U c) (hw : w ∈ room4U c) :
    Cover4U c P := by
  intro Q hq hlt
  by_contra! he
  have hs : ∀ a ∈ ({f, g, r, w} : Set Poly4Z), a ∈ room4U c := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro a (rfl | rfl | rfl | rfl) <;> assumption
  have hh : Ideal.span ({f, g, r, w} : Set Poly4Z) ≤ Q :=
    Ideal.span_le.mpr (fun a ha => he a ⟨hs a ha, h.le (Ideal.subset_span ha)⟩)
  exact hlt.not_ge (h.2 ⟨hq, hh⟩ hlt.le)

lemma bound4_stepU {c : Cap5} {I P : Ideal Poly4Z} {n : ℕ} (h : bound4 I P (n + 1))
    (he : Cover4U c P) :
    ∃ a ∈ rows4U c P, bound4 (I ⊔ Ideal.span {a}) P n := by
  let T := I.minimalPrimesFinset.filter (· < P)
  let W := fun Q : Ideal Poly4Z => (Q.restrictScalars RatZ).comap (rows4U c P).subtype
  have hw : ∀ Q ∈ T, W Q ≠ ⊤ := by
    intro Q hQ htop
    obtain ⟨hq, hlt⟩ := Finset.mem_filter.mp hQ
    obtain ⟨a, ha, hn⟩ := he Q (Ideal.mem_minimalPrimesFinset.mp hq).isPrime hlt
    exact hn (show (⟨a, ha⟩ : rows4U c P) ∈ W Q by rw [htop]; trivial)
  obtain ⟨a, ha⟩ := Koala7000.FloorBeforeFrob.exists_not_mem_finset_proper_subspace
    (F := RatZ) (V := ↥(rows4U c P)) T W hw
  refine ⟨a.val, a.property, ?_⟩
  intro V hv hle hlt
  have := hv
  obtain ⟨Q, hQ, hqv⟩ := Ideal.exists_minimalPrimes_le (show I ≤ V from le_sup_left.trans hle)
  have hqp : Q < P := lt_of_le_of_lt hqv hlt
  have hn : a.val ∉ Q := ha Q (Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hQ, hqp⟩)
  have h1 := h Q hQ.isPrime hQ.le hqp
  have h2 := (MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
    hQ.isPrime hn le_rfl).1
  have h3 := MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le
    (show Q ⊔ Ideal.span {a.val} ≤ V from sup_le hqv (le_sup_right.trans hle))
  omega

theorem Cover4U.replace_one {c e : Cap5} {P : Ideal Poly4Z} [Module.Finite RatZ (Poly4Z ⧸ P)]
    (h : Cover4U c P) (hp : P.IsPrime) (hn : Module.finrank RatZ (Poly4Z ⧸ P) < count4U e) :
    ∃ a ∈ room4U e, ∃ b ∈ room4U c, ∃ q ∈ room4U c, ∃ w ∈ room4U c,
      (Ideal.span ({a, b, q, w} : Set Poly4Z)).IsMinimalPrime P := by
  obtain ⟨a, ha, ha0⟩ := first_row4U (e := e) hn
  obtain ⟨b, hb, h2⟩ := bound4_stepU (bound4.start ha0) h
  obtain ⟨q, hq, h1⟩ := bound4_stepU h2 h
  obtain ⟨w, hw, h0⟩ := bound4_stepU h1 h
  exact ⟨a, ha.1, b, hb.1, q, hq.1, w, hw.1, finish4 ha.2 hb.2 hq.2 hw.2 hp h0⟩

/-- Order-3 canonical box cap `(B, J, J/2, J/3)`. -/
def box5 (B J : ℕ) : Cap5 := (B, J, J / 2, J / 3)

lemma chamber5_box5 {B J : ℕ} (h : J ≤ B) : Chamber5 (box5 B J) := h

/-- Order-3 jet-order index `m 1 + 2*m 2 + 3*m 3` on `Poly4Z`. -/
def idx4 (f : Poly4Z) : ℕ := f.weightedTotalDegree (fun i : Fin 4 => i.val)

lemma idx4_le {f : Poly4Z} {J : ℕ} :
    idx4 f ≤ J ↔ ∀ m ∈ f.support, m 1 + 2 * m 2 + 3 * m 3 ≤ J := by
  unfold idx4 weightedTotalDegree
  rw [Finset.sup_le_iff]
  refine forall₂_congr fun m _ => ?_
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four]
  simp only [smul_eq_mul, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_ofNat]
  omega

lemma td4_le {f : Poly4Z} {B : ℕ} :
    f.totalDegree ≤ B ↔ ∀ m ∈ f.support, m 0 + m 1 + m 2 + m 3 ≤ B := by
  unfold totalDegree
  rw [Finset.sup_le_iff]
  refine forall₂_congr fun m _ => ?_
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four]

lemma mem_box5 {B J : ℕ} {f : Poly4Z} :
    f ∈ room4U (box5 B J) ↔ f.totalDegree ≤ B ∧ idx4 f ≤ J := by
  rw [room4U_iff, td4_le, idx4_le]
  unfold box5 exps4U Support5BJ4
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun h => ⟨fun m hm => (h m hm).1, fun m hm => (h m hm).2⟩,
    fun h m hm => ⟨h.1 m hm, h.2 m hm⟩⟩

theorem prime_part4 {P : Ideal Poly4Z} {f : Poly4Z} (hp : P.IsPrime) (hf : f ∈ P) (hn : f ≠ 0) :
    ∃ a : Poly4Z, Prime a ∧ a ∈ P ∧ a ∣ f := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hn rfl).elim
  | h₂ u hu => exact (hp.ne_top (Ideal.eq_top_of_isUnit_mem P hf hu)).elim
  | h₃ a p ha hq ih =>
    rcases hp.mem_or_mem hf with h | h
    · exact ⟨_, hq, h, dvd_mul_right _ _⟩
    obtain ⟨x, hx, hxp, hxa⟩ := ih h ha
    exact ⟨x, hx, hxp, hxa.trans (dvd_mul_left _ _)⟩

lemma box5_dvd {B J : ℕ} {f g : Poly4Z} (hg : g ∈ room4U (box5 B J)) (hn : g ≠ 0) (hd : f ∣ g) :
    f ∈ room4U (box5 B J) := by
  obtain ⟨h1, h2⟩ := mem_box5.mp hg
  exact mem_box5.mpr ⟨(totalDegree_le_of_dvd_of_isDomain hd hn).trans h1,
    (weightedTotalDegree_le_of_dvd _ hd hn).trans h2⟩

lemma product_box5 {B J : ℕ} {f y : Poly4Z} (hf : f ≠ 0) (hy : y ≠ 0)
    (h : f * y ∈ room4U (box5 B J)) :
    f.totalDegree + y.totalDegree ≤ B ∧ idx4 f + idx4 y ≤ J := by
  have hh := mem_box5.mp h
  unfold idx4 at hh ⊢
  rw [totalDegree_mul_of_isDomain hf hy, weightedTotalDegree_mul _ _ _ hf hy] at hh
  exact hh

theorem second4U {c e : Cap5} {P : Ideal Poly4Z} {f : Poly4Z}
    [Module.Finite RatZ (Poly4Z ⧸ P)]
    (h : Module.finrank RatZ (Poly4Z ⧸ P) + count4U e < count4U c)
    (hsmall : ∀ y, f * y ∈ room4U c → y ∈ room4U e) :
    ∃ g ∈ rows4U c P, ¬ f ∣ g := by
  let ρ := ((Ideal.Quotient.mkₐ RatZ P).toLinearMap).comp (room4U c).subtype
  let μ := (LinearMap.mulLeft RatZ f).comp (room4U e).subtype
  have hr := LinearMap.finrank_range_add_finrank_ker (K := RatZ) (V := ↥(room4U c))
    (V₂ := Poly4Z ⧸ P) ρ
  have hr' := Submodule.finrank_le (LinearMap.range ρ)
  have hm := LinearMap.finrank_range_le (R := RatZ) μ
  rw [finrank_room4U e] at hm
  rw [finrank_room4U c] at hr
  by_contra! hdiv
  let σ := (room4U c).subtype.comp (LinearMap.ker ρ).subtype
  have hi : Function.Injective σ :=
    (room4U c).subtype_injective.comp (LinearMap.ker ρ).subtype_injective
  have hsub : LinearMap.range σ ≤ LinearMap.range μ := by
    rintro _ ⟨x, rfl⟩
    have hmem : σ x ∈ rows4U c P :=
      ⟨x.val.property, Ideal.Quotient.eq_zero_iff_mem.mp (LinearMap.mem_ker.mp x.property)⟩
    obtain ⟨y, hy⟩ := hdiv _ hmem
    have hye : y ∈ room4U e := hsmall _ (hy ▸ hmem.1)
    exact ⟨⟨y, hye⟩, hy.symm⟩
  have ht := Submodule.finrank_mono hsub
  rw [LinearMap.finrank_range_of_inj hi] at ht
  omega

lemma pair_bound4 {P : Ideal Poly4Z} {f g : Poly4Z} (hf : Prime f) (h : ¬ f ∣ g) :
    bound4 (Ideal.span {f} ⊔ Ideal.span {g}) P 2 := by
  intro Q hQ hle _
  have h0 := (Ideal.span_singleton_prime hf.ne_zero).mpr hf
  have h1 : g ∉ Ideal.span {f} := fun ht => h (Ideal.mem_span_singleton.mp ht)
  have h2 := (principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
    h0 h1 le_rfl).1
  have h3 := (principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
    (show (⊥ : Ideal Poly4Z).IsPrime by infer_instance) (f := f) (by simpa using hf.ne_zero)
    le_rfl).1
  rw [bot_sup_eq, natDegree_affineHilbertPolynomial_bot, Nat.card_fin] at h3
  have h4 := natDegree_affineHilbertPolynomial_le_of_le hle
  omega

theorem another4U {P : Ideal Poly4Z} {f : Poly4Z} {a b d w : ℕ}
    [Module.Finite RatZ (Poly4Z ⧸ P)] (hf : Prime f) (hs : f ∉ room4U (box5 a b))
    (h : Module.finrank RatZ (Poly4Z ⧸ P) +
      max (count4U (box5 (d - a - 1) w)) (count4U (box5 d (w - b - 1))) < count4U (box5 d w)) :
    ∃ g ∈ rows4U (box5 d w) P, ¬ f ∣ g := by
  rw [mem_box5] at hs
  by_cases hx : a < f.totalDegree
  · refine second4U (e := box5 (d - a - 1) w) (by omega) ?_
    intro y hy
    by_cases hz : y = 0
    · rw [hz]; exact Submodule.zero_mem _
    have hh := product_box5 hf.ne_zero hz hy
    rw [mem_box5]; omega
  · refine second4U (e := box5 d (w - b - 1)) (by omega) ?_
    intro y hy
    by_cases hz : y = 0
    · rw [hz]; exact Submodule.zero_mem _
    have hh := product_box5 hf.ne_zero hz hy
    rw [mem_box5]; omega

theorem Cover4U.replace_two {c : Cap5} {P : Ideal Poly4Z} [Module.Finite RatZ (Poly4Z ⧸ P)]
    {i j d w : ℕ} (h : Cover4U c P) (hp : P.IsPrime)
    (h₁ : Module.finrank RatZ (Poly4Z ⧸ P) < count4U (box5 i j))
    (h₂ : Module.finrank RatZ (Poly4Z ⧸ P) +
      max (count4U (box5 (d - 1) w)) (count4U (box5 d (w - 1))) < count4U (box5 d w)) :
    ∃ a ∈ room4U (box5 i j), ∃ b ∈ room4U (box5 d w), ∃ q ∈ room4U c, ∃ r ∈ room4U c,
      (Ideal.span ({a, b, q, r} : Set Poly4Z)).IsMinimalPrime P := by
  obtain ⟨v, hv, hv0⟩ := first_row4U h₁
  obtain ⟨a, ha, hap, hav⟩ := prime_part4 hp hv.2 hv0
  have hs : a ∉ room4U (box5 0 0) := by
    intro ht
    have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero (mem_box5.mp ht).1)
    have hne : a.coeff 0 ≠ 0 := fun hz => ha.ne_zero (by rw [he, hz, map_zero])
    exact ha.not_isUnit (he ▸ (isUnit_iff_ne_zero.mpr hne).map MvPolynomial.C)
  obtain ⟨b, hb, hn⟩ := another4U (P := P) ha hs h₂
  obtain ⟨q, hq, hmid⟩ := bound4_stepU (pair_bound4 ha hn) h
  obtain ⟨r, hr, hend⟩ := bound4_stepU hmid h
  exact ⟨a, box5_dvd hv.1 hv0 hav, b, hb.1, q, hq.1, r, hr.1, finish4 hap hb.2 hq.2 hr.2 hp hend⟩

/-- Monomials in `room4U (box5 a 0)` depend only on `Y = X 0`. -/
lemma only_Y4 {a : ℕ} {f : Poly4Z} (hf : f ∈ room4U (box5 a 0)) (m : Fin 4 →₀ ℕ)
    (hm : m ∈ f.support) : m 0 ≤ a ∧ m 1 = 0 ∧ m 2 = 0 ∧ m 3 = 0 := by
  have h := room4U_iff.mp hf m hm
  simp only [exps4U, box5, Support5BJ4, Set.mem_ofPred_eq] at h
  omega

lemma rem_Y4 {a t : ℕ} {f : Poly4Z} (hf : f ∈ room4U (box5 a 0)) (hf0 : f ≠ 0)
    (U : Submodule RatZ Poly4Z) (hU : room4U (box5 (a + t) t) ≤ U)
    (hu : ∀ x, x * f ∈ U) (m : Fin 4 →₀ ℕ) (hm : m 1 + 2 * m 2 + 3 * m 3 ≤ t) (b : RatZ) :
    monomial m b ∈ U := by
  classical
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image _ (fun q : Fin 4 →₀ ℕ => q 0)
    (support_nonempty.mpr hf0)
  obtain ⟨hpa, hp1, hp2, hp3⟩ := only_Y4 hf p hp
  induction m using WellFounded.induction (measure (fun q : Fin 4 →₀ ℕ => q 0)).wf generalizing b with
  | h m ih =>
    by_cases ha : m 0 < a
    · apply hU
      apply room4U_iff.mpr
      intro q hq
      have he := Finset.mem_singleton.mp (support_monomial_subset hq)
      subst q
      simp only [exps4U, box5, Support5BJ4, Set.mem_ofPred_eq]
      omega
    have hpm : p ≤ m := by
      intro i
      fin_cases i <;> simp <;> omega
    let u := monomial (m - p) (b / f.coeff p)
    have hsum : ∑ q ∈ f.support, u * monomial q (f.coeff q) ∈ U := by
      rw [← Finset.mul_sum, ← as_sum f]
      exact hu u
    rw [← Finset.add_sum_erase _ _ hp] at hsum
    have hlead : u * monomial p (f.coeff p) = monomial m b := by
      unfold u
      rw [monomial_mul, tsub_add_cancel_of_le hpm, div_mul_cancel₀ _ (mem_support_iff.mp hp)]
    rw [hlead] at hsum
    have htail : ∑ q ∈ f.support.erase p, u * monomial q (f.coeff q) ∈ U := by
      apply U.sum_mem
      intro q hq
      obtain ⟨hne, hq'⟩ := Finset.mem_erase.mp hq
      obtain ⟨_, hq1, hq2, hq3⟩ := only_Y4 hf q hq'
      have hlt : q 0 < p 0 := lt_of_le_of_ne (hmax q hq') (by
        intro he
        apply hne
        ext i
        fin_cases i <;> simp <;> omega)
      unfold u
      rw [monomial_mul]
      apply ih
      · change (m - p + q) 0 < m 0
        rw [Finsupp.add_apply, Finsupp.tsub_apply]
        omega
      · simp only [Finsupp.add_apply, Finsupp.tsub_apply]
        omega
    simpa using U.sub_mem hsum htail

theorem Cover4U.small_Y {c : Cap5} {P : Ideal Poly4Z} {a t : ℕ} {f : Poly4Z}
    (h : Cover4U c P) (ht : c.2.1 ≤ t)
    (hf : f ∈ rows4U (box5 a 0) P) (hf0 : f ≠ 0) : Cover4U (box5 (a + t) t) P := by
  classical
  intro Q hq hlt
  by_cases hqf : f ∈ Q
  · obtain ⟨g, hg, hgq⟩ := h Q hq hlt
    let U : Submodule RatZ Poly4Z :=
      room4U (box5 (a + t) t) ⊔ (Ideal.span {f} : Ideal Poly4Z).restrictScalars RatZ
    have hgU : g ∈ U := by
      rw [as_sum g]
      apply U.sum_mem
      intro m hm
      apply rem_Y4 hf.1 hf0 U le_sup_left
      · intro b
        refine Submodule.mem_sup_right ?_
        exact (Ideal.span {f} : Ideal Poly4Z).mul_mem_left b (Ideal.subset_span rfl)
      · exact (room4U_iff.mp hg.1 m hm).2.trans ht
    obtain ⟨g', hg', v, hv, he⟩ := Submodule.mem_sup.mp hgU
    have hqv : v ∈ Q := (Ideal.span_singleton_le_iff_mem Q).mpr hqf hv
    have hpg : g' ∈ P := by
      have hs : g' + v ∈ P := he.symm ▸ (show g ∈ P from hg.2)
      simpa using P.sub_mem hs (hlt.le hqv)
    exact ⟨g', ⟨hg', hpg⟩, fun hh => hgq (he ▸ Q.add_mem hh hqv)⟩
  · refine ⟨f, ⟨room4U_le ?_ hf.1, hf.2⟩, hqf⟩
    simp [leCap5, box5]

/-- 4D isolation witness matching `IsolatedCurve33J_7065.isolated` field-for-field. -/
def isolatedWith4 (P : Ideal Poly4Z) (L : Cap5) : Prop :=
  ∃ (s : Fin 4 → Cap5) (x : Fin 4 → Poly4Z),
    (∀ i, Chamber5 (s i)) ∧
    (s 0).1 + (s 1).1 + (s 2).1 + (s 3).1 ≤ L.1 + 4 ∧
    (s 0).2.1 + (s 1).2.1 + (s 2).2.1 + (s 3).2.1 ≤ L.2.1 + 6 ∧
    (∀ i, x i ∈ room4U (s i)) ∧
    (Ideal.span ({x 0, x 1, x 2, x 3} : Set Poly4Z)).IsMinimalPrime P

theorem combine4 {a b c d L : Cap5} {P : Ideal Poly4Z}
    (ha : Chamber5 a) (hb : Chamber5 b) (hc : Chamber5 c) (hd : Chamber5 d)
    (hB : a.1 + b.1 + c.1 + d.1 ≤ L.1 + 4)
    (hJ : a.2.1 + b.2.1 + c.2.1 + d.2.1 ≤ L.2.1 + 6)
    (hh : ∃ x ∈ room4U a, ∃ y ∈ room4U b, ∃ z ∈ room4U c, ∃ w ∈ room4U d,
      (Ideal.span ({x, y, z, w} : Set Poly4Z)).IsMinimalPrime P) :
    isolatedWith4 P L := by
  obtain ⟨x, hx, y, hy, z, hz, w, hw, hi⟩ := hh
  exact ⟨![a, b, c, d], ![x, y, z, w], by intro i; fin_cases i <;> assumption, hB, hJ,
    by intro i; fin_cases i <;> assumption, hi⟩

theorem transfer4 {T k : ℕ} {L₀ L : Cap5} {J : Ideal Poly5s}
    (h : IsolatedCurve33J_7065 T k L₀ J) (hc : Chamber5 L) (hl : 1 ≤ L.1)
    (he : 1000 * lamMode1_5 T k L < 129 * p7000)
    (hi : isolatedWith4 (J.map toPoly4Z) L) : IsolatedCurve33J_7065 T k L J := by
  refine ⟨h.isPrime, hc, hl, he, h.dom_z, h.dom_Y, h.fin_over_z, h.deg_pos, h.deg_lt_p, ?_⟩
  obtain ⟨s, x, hs, hB, hJ, hx, hh⟩ := hi
  exact ⟨s, x, hs, hB, hJ, fun i => room4U_iff.mp (hx i), hh⟩

/-- Certificate for replacing 2 of the 4 isolation equations with small `box5` equations. -/
structure Reduce4 (c L : Cap5) (n : ℕ) where
  i : ℕ
  j : ℕ
  d : ℕ
  w : ℕ
  hc : Chamber5 c
  hij : j ≤ i
  hdw : w ≤ d
  h₁ : n < count4U (box5 i j)
  h₂ : n + max (count4U (box5 (d - 1) w)) (count4U (box5 d (w - 1))) < count4U (box5 d w)
  hB : i + d + c.1 + c.1 ≤ L.1 + 4
  hJ : j + w + c.2.1 + c.2.1 ≤ L.2.1 + 6

theorem Reduce4.use {c L : Cap5} {n : ℕ} {P : Ideal Poly4Z}
    [Module.Finite RatZ (Poly4Z ⧸ P)] (ρ : Reduce4 c L n) (hp : P.IsPrime)
    (h : Cover4U c P) (hn : Module.finrank RatZ (Poly4Z ⧸ P) ≤ n) :
    isolatedWith4 P L :=
  combine4 (chamber5_box5 ρ.hij) (chamber5_box5 ρ.hdw) ρ.hc ρ.hc ρ.hB ρ.hJ
    (h.replace_two hp (lt_of_le_of_lt hn ρ.h₁)
      (lt_of_le_of_lt (Nat.add_le_add_right hn _) ρ.h₂))

theorem reduce4 {T k n : ℕ} {c L₀ L : Cap5} {J : Ideal Poly5s}
    (h : IsolatedCurve33J_7065 T k L₀ J) (hc : Chamber5 L) (hl : 1 ≤ L.1)
    (he : 1000 * lamMode1_5 T k L < 129 * p7000)
    (ρ : Reduce4 c L n) (hf : Cover4U c (J.map toPoly4Z))
    (hn : Module.finrank RatZ (Poly4Z ⧸ J.map toPoly4Z) ≤ n) :
    IsolatedCurve33J_7065 T k L J := by
  have := h.fin_over_z
  obtain ⟨_, _, _, _, _, _, hg⟩ := h.isolated
  exact transfer4 h hc hl he (ρ.use hg.isPrime hf hn)

/-- Certificate for shortening the cover via a low-degree `Y`-only prime factor or an `another4U`
second cut. -/
structure Shorten4 (c L : Cap5) (n : ℕ) where
  i : ℕ
  j : ℕ
  d : ℕ
  w : ℕ
  a : ℕ
  t : ℕ
  hc : Chamber5 c
  ht : c.2.1 ≤ t
  hij : j ≤ i
  hdw : w ≤ d
  h₁ : n < count4U (box5 i j)
  h₂ : n + max (count4U (box5 (d - a - 1) w)) (count4U (box5 d (w - 1))) < count4U (box5 d w)
  hB : i + d + c.1 + c.1 ≤ L.1 + 4
  hJ : j + w + c.2.1 + c.2.1 ≤ L.2.1 + 6
  hB' : a + (a + t) + (a + t) + (a + t) ≤ L.1 + 4
  hJ' : 0 + t + t + t ≤ L.2.1 + 6

theorem Shorten4.use {c L : Cap5} {n : ℕ} {P : Ideal Poly4Z}
    [Module.Finite RatZ (Poly4Z ⧸ P)] (ρ : Shorten4 c L n) (hp : P.IsPrime)
    (h : Cover4U c P) (hn : Module.finrank RatZ (Poly4Z ⧸ P) ≤ n) :
    isolatedWith4 P L := by
  obtain ⟨v, hv, hv0⟩ := first_row4U (lt_of_le_of_lt hn ρ.h₁)
  obtain ⟨f, hf, hfp, hfv⟩ := prime_part4 hp hv.2 hv0
  by_cases hs : f ∈ room4U (box5 ρ.a 0)
  · have hc' := h.small_Y ρ.ht (f := f) (a := ρ.a) ⟨hs, hfp⟩ hf.ne_zero
    obtain ⟨b, hb, h2⟩ := bound4_stepU (bound4.start hf.ne_zero) hc'
    obtain ⟨q, hq, h1⟩ := bound4_stepU h2 hc'
    obtain ⟨r, hr, h0⟩ := bound4_stepU h1 hc'
    exact combine4 (chamber5_box5 (Nat.zero_le _))
      (chamber5_box5 (Nat.le_add_left ρ.t ρ.a))
      (chamber5_box5 (Nat.le_add_left ρ.t ρ.a))
      (chamber5_box5 (Nat.le_add_left ρ.t ρ.a)) ρ.hB' ρ.hJ'
      ⟨f, hs, b, hb.1, q, hq.1, r, hr.1, finish4 hfp hb.2 hq.2 hr.2 hp h0⟩
  · obtain ⟨b, hb, hnb⟩ := another4U (P := P) hf hs
      (lt_of_le_of_lt (Nat.add_le_add_right hn _) ρ.h₂)
    obtain ⟨q, hq, h1⟩ := bound4_stepU (pair_bound4 hf hnb) h
    obtain ⟨r, hr, h0⟩ := bound4_stepU h1 h
    exact combine4 (chamber5_box5 ρ.hij) (chamber5_box5 ρ.hdw) ρ.hc ρ.hc ρ.hB ρ.hJ
      ⟨f, box5_dvd hv.1 hv0 hfv, b, hb.1, q, hq.1, r, hr.1, finish4 hfp hb.2 hq.2 hr.2 hp h0⟩

/-! ### Section 1b: Unscaled 4D Veronese Chart & `cover4U` for `6 ∣ c.2.1` -/

/-- Unscaled Veronese chart from `Wider r₀` to `Poly4Z` parametrizing `exps4U c` (`6 ∣ c.2.1`). -/
structure Chart4U {r₀ : ℕ} (c : Cap5) (φ : Wider r₀ →ₐ[RatZ] Poly4Z) : Prop where
  src : Chamber5 c
  dvd6 : 6 ∣ c.2.1
  each : ∀ i, φ (MvPolynomial.X i) ∈ room4U c
  got : ∀ a ∈ exps4U c, ∃ i, φ (MvPolynomial.X i) = MvPolynomial.monomial a 1

lemma expand4U {c : Cap5} (hc : Chamber5 c) (hdvd : 6 ∣ c.2.1) (d : ℕ) :
    exps4U (scaleCap5 d c) + exps4U c = exps4U (scaleCap5 (d + 1) c) := by
  obtain ⟨k, hk⟩ := hdvd
  have h1 : 6 * (d * k) ≤ d * c.1 := by
    have hmul : d * (6 * k) ≤ d * c.1 := Nat.mul_le_mul_left d (hk ▸ hc)
    linarith
  have h2 : 6 * k ≤ c.1 := hk ▸ hc
  have hadd := Support5BJ4_add_of_dvd6 h1 h2
  have hB : d * c.1 + c.1 = (d + 1) * c.1 := by ring
  have hJ1 : 6 * (d * k) = d * c.2.1 := by rw [hk]; ring
  have hJ2 : 6 * k = c.2.1 := hk.symm
  have hJ3 : 6 * (d * k + k) = (d + 1) * c.2.1 := by rw [hk]; ring
  simpa only [exps4U, scaleCap5, hB, hJ1, hJ2, hJ3] using hadd

lemma room4U_step {c : Cap5} (hc : Chamber5 c) (hdvd : 6 ∣ c.2.1) {d : ℕ} {p q : Poly4Z}
    (hp : p ∈ room4U (scaleCap5 d c)) (hq : q ∈ room4U c) :
    p * q ∈ room4U (scaleCap5 (d + 1) c) := by
  apply room4U_iff.mpr
  intro a ha
  rw [← expand4U hc hdvd]
  obtain ⟨i, hi, j, hj, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q ha)
  exact ⟨_, room4U_iff.mp hp _ hi, _, room4U_iff.mp hq _ hj, rfl⟩

lemma Chart4U.term {r₀ : ℕ} {c : Cap5} {φ : Wider r₀ →ₐ[RatZ] Poly4Z}
    (h : Chart4U c φ) (a : Fin r₀ →₀ ℕ) (k : RatZ) :
    ∀ d : ℕ, (MvPolynomial.monomial a k).totalDegree ≤ d →
      φ (MvPolynomial.monomial a k) ∈ room4U (scaleCap5 d c) := by
  refine MvPolynomial.induction_on_monomial
    (motive := fun p : Wider r₀ => ∀ d, p.totalDegree ≤ d → φ p ∈ room4U (scaleCap5 d c)) ?_ ?_ a k
  · intro z d _
    apply room4U_iff.mpr
    intro i hi
    have hx : φ (MvPolynomial.C z) = MvPolynomial.C z := φ.commutes _
    rw [hx] at hi
    obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_C_subset hi)
    exact zero_mem_Support5BJ4 _ _
  · intro p i ih d hd
    by_cases hp : p = 0
    · simp [hp]
    rw [MvPolynomial.totalDegree_mul_of_isDomain hp (MvPolynomial.X_ne_zero i),
      MvPolynomial.totalDegree_X] at hd
    cases d with
    | zero => omega
    | succ d =>
      rw [map_mul]
      exact room4U_step h.src h.dvd6 (ih d (by omega)) (h.each i)

lemma Chart4U.image {r₀ : ℕ} {c : Cap5} {φ : Wider r₀ →ₐ[RatZ] Poly4Z}
    (h : Chart4U c φ) {d : ℕ} {p : Wider r₀} (hd : p.totalDegree ≤ d) :
    φ p ∈ room4U (scaleCap5 d c) := by
  rw [MvPolynomial.as_sum p, map_sum]
  exact Submodule.sum_mem _ fun a ha =>
    h.term a _ d ((MvPolynomial.totalDegree_monomial_le a _).trans
      ((MvPolynomial.le_totalDegree ha).trans hd))

lemma Chart4U.preterm {r₀ : ℕ} {c : Cap5} {φ : Wider r₀ →ₐ[RatZ] Poly4Z}
    (h : Chart4U c φ) (k : RatZ) {d : ℕ} {a : Fin 4 →₀ ℕ} (ha : a ∈ exps4U (scaleCap5 d c)) :
    ∃ q : Wider r₀, q.totalDegree ≤ d ∧ φ q = MvPolynomial.monomial a k := by
  induction d generalizing a with
  | zero =>
    have hz : a = 0 := by
      simp only [exps4U, Support5BJ4, Set.mem_ofPred_eq, scaleCap5, Nat.zero_mul] at ha
      have h0 : a 0 = 0 := by omega
      have h1 : a 1 = 0 := by omega
      have h2 : a 2 = 0 := by omega
      have h3 : a 3 = 0 := by omega
      ext i; fin_cases i <;> assumption
    refine ⟨MvPolynomial.C k, by simp, ?_⟩
    rw [hz]; exact φ.commutes k
  | succ d ih =>
    rw [← expand4U h.src h.dvd6] at ha
    obtain ⟨i, hi, j, hj, rfl⟩ := ha
    obtain ⟨q, hq, he⟩ := ih hi
    obtain ⟨s, hs⟩ := h.got _ hj
    refine ⟨q * MvPolynomial.X s, (MvPolynomial.totalDegree_mul _ _).trans ?_, ?_⟩
    · rw [MvPolynomial.totalDegree_X]; omega
    rw [map_mul, he, hs, MvPolynomial.monomial_mul_monomial, mul_one]

lemma Chart4U.pre {r₀ : ℕ} {c : Cap5} {φ : Wider r₀ →ₐ[RatZ] Poly4Z}
    (h : Chart4U c φ) {d : ℕ} {f : Poly4Z} (hf : f ∈ room4U (scaleCap5 d c)) :
    ∃ q : Wider r₀, q.totalDegree ≤ d ∧ φ q = f := by
  have hx (a) (ha : a ∈ f.support) := h.preterm (f.coeff a) (room4U_iff.mp hf a ha)
  choose! q hq he using hx
  refine ⟨∑ a ∈ f.support, q a, ?_, ?_⟩
  · rw [← MvPolynomial.mem_restrictTotalDegree]
    exact Submodule.sum_mem _ fun a ha =>
      (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (hq a ha)
  rw [map_sum]
  exact (Finset.sum_congr rfl he).trans (MvPolynomial.as_sum f).symm

lemma Chart4U.full {r₀ : ℕ} {c : Cap5} {φ : Wider r₀ →ₐ[RatZ] Poly4Z}
    (h : Chart4U c φ) (hB : 1 ≤ c.1) (hJ : 3 ≤ c.2.1) : Function.Surjective φ := by
  intro g
  induction g using MvPolynomial.induction_on with
  | C a => exact ⟨MvPolynomial.C a, φ.commutes a⟩
  | add a b hA hB' =>
    obtain ⟨q, rfl⟩ := hA
    obtain ⟨r, rfl⟩ := hB'
    exact ⟨q + r, map_add ..⟩
  | mul_X a i hA =>
    obtain ⟨q, rfl⟩ := hA
    have hx : Finsupp.single i 1 ∈ exps4U c := by
      simp only [exps4U, Support5BJ4, Set.mem_ofPred_eq]
      fin_cases i <;> simp <;> omega
    obtain ⟨j, hj⟩ := h.got _ hx
    exact ⟨q * MvPolynomial.X j, by rw [map_mul, hj]; rfl⟩

lemma charts4U {c : Cap5} (hc : Chamber5 c) (hdvd : 6 ∣ c.2.1) :
    ∃ r : ℕ, ∃ φ : Wider r →ₐ[RatZ] Poly4Z, Chart4U c φ := by
  have : Finite (exps4U c) := (Support5BJ4_finite _ _).to_subtype
  let e := Finite.equivFin (exps4U c)
  let v := fun i => (MvPolynomial.monomial (e.symm i).val 1 : Poly4Z)
  refine ⟨_, MvPolynomial.aeval v, ⟨hc, hdvd, ?_, ?_⟩⟩
  · intro i
    rw [MvPolynomial.aeval_X]
    apply room4U_iff.mpr
    intro a ha
    exact (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ha)).symm ▸ (e.symm i).property
  intro a ha
  refine ⟨e ⟨a, ha⟩, ?_⟩
  rw [MvPolynomial.aeval_X]; dsimp only [v]; rw [Equiv.symm_apply_apply]

/-- **Unscaled 4D `Grow`-Driven Isolation Cover (`cover4U`):**
Produces `Cover4U x P` directly (without any 6x cap blowup) whenever `6 ∣ c.2.1` and `3 ≤ c.2.1`. -/
theorem cover4U {c x : Cap5} {P : Ideal Poly4Z} [Module.Finite RatZ (Poly4Z ⧸ P)] {b m n d : ℕ}
    (hc : Chamber5 c) (hdvd : 6 ∣ c.2.1) (hB : 1 ≤ c.1) (hJ : 3 ≤ c.2.1)
    (h : Grow b m n d) (hm : 0 < m)
    (hp : P.IsMaximal) (hn : Module.finrank RatZ (Poly4Z ⧸ P) ≤ n)
    (hx : leCap5 (scaleCap5 d c) x)
    (hs : ∀ I : Ideal Poly4Z, I.IsPrime → I < P →
        ∃ q : Poly4Z, q ∉ I ∧ q ∈ I ⊔ P ^ m ∧ q ∈ room4U (scaleCap5 b c)) :
    Cover4U x P := by
  obtain ⟨r, ψ, ha⟩ := charts4U hc hdvd
  intro I hi hl
  by_contra! hr
  obtain ⟨q, hq, hq', hd⟩ := hs I hi hl
  have hsurj := ha.full hB hJ
  have hpull_eq : Nonempty ((Wider r ⧸ I.comap ψ.toRingHom) ≃ₐ[RatZ] (Poly4Z ⧸ I)) := by
    let u := (Ideal.Quotient.mkₐ RatZ I).comp ψ
    have hu : Function.Surjective u := Ideal.Quotient.mk_surjective.comp hsurj
    have he : I.comap ψ.toRingHom = RingHom.ker u := by
      ext y; exact (Ideal.Quotient.eq_zero_iff_mem (I := I) (a := ψ y)).symm
    exact ⟨(Ideal.quotientEquivAlgOfEq RatZ he).trans (Ideal.quotientKerAlgEquivOfSurjective hu)⟩
  have hpull_P : Nonempty ((Wider r ⧸ P.comap ψ.toRingHom) ≃ₐ[RatZ] (Poly4Z ⧸ P)) := by
    let u := (Ideal.Quotient.mkₐ RatZ P).comp ψ
    have hu : Function.Surjective u := Ideal.Quotient.mk_surjective.comp hsurj
    have he : P.comap ψ.toRingHom = RingHom.ker u := by
      ext y; exact (Ideal.Quotient.eq_zero_iff_mem (I := P) (a := ψ y)).symm
    exact ⟨(Ideal.quotientEquivAlgOfEq RatZ he).trans (Ideal.quotientKerAlgEquivOfSurjective hu)⟩
  obtain ⟨uP⟩ := hpull_P
  let eP := uP.toLinearEquiv
  have : Module.Finite RatZ (Wider r ⧸ P.comap ψ.toRingHom) :=
    Module.Finite.of_surjective eP.symm.toLinearMap eP.symm.surjective
  have hph : (P.comap ψ.toRingHom).IsMaximal := Ideal.comap_isMaximal_of_surjective _ hsurj
  have hlt_pull : I.comap ψ.toRingHom < P.comap ψ.toRingHom := by
    refine lt_of_le_not_ge (Ideal.comap_mono hl.le) (fun he => hl.not_ge ?_)
    intro z hz; obtain ⟨a, rfl⟩ := hsurj z; exact he hz
  have hhigh : (I ⊔ P ^ m).comap ψ.toRingHom = I.comap ψ.toRingHom ⊔ (P.comap ψ.toRingHom) ^ m := by
    have h1 : Function.Surjective ψ.toRingHom := hsurj
    have hm' : Ideal.map ψ.toRingHom (I.comap ψ.toRingHom ⊔ (P.comap ψ.toRingHom) ^ m) = I ⊔ P ^ m := by
      rw [Ideal.map_sup, Ideal.map_pow, Ideal.map_comap_of_surjective _ h1,
        Ideal.map_comap_of_surjective _ h1]
    have he := congrArg (Ideal.comap ψ.toRingHom) hm'
    rw [Ideal.comap_map_of_surjective _ h1] at he
    refine he.symm.trans (sup_eq_left.mpr ?_)
    apply le_trans _ le_sup_left
    intro y hy
    change ψ y ∈ I
    change ψ y = 0 at hy
    rw [hy]; exact I.zero_mem
  obtain ⟨a, ha_deg, rfl⟩ := ha.pre hd
  have htall : Module.finrank RatZ (Poly4Z ⧸ P) <
      MvPolynomial.affineHilbertFunction (I.comap ψ.toRingHom) d := by
    have ht : a ∈ I.comap ψ.toRingHom ⊔ (P.comap ψ.toRingHom) ^ m := by rw [← hhigh]; exact hq'
    rw [← eP.finrank_eq] at hn ⊢
    exact Koala7054.Slim.Wide.rank h hm hph hn (hi.comap _) hlt_pull hq ht ha_deg
  have hsmall : MvPolynomial.affineHilbertFunction (I.comap ψ.toRingHom) d ≤
      Module.finrank RatZ (Poly4Z ⧸ P) := by
    let l := ((Ideal.Quotient.liftₐ (I.comap ψ.toRingHom) ((Ideal.Quotient.mkₐ RatZ P).comp ψ)
      (fun y hy => Ideal.Quotient.eq_zero_iff_mem.mpr (hl.le hy))).toLinearMap).domRestrict
        (MvPolynomial.quotientDegreeLE (I.comap ψ.toRingHom) d)
    have hlinj : Function.Injective l := by
      apply (injective_iff_map_eq_zero l).mpr
      rintro ⟨z, hz⟩ h0
      obtain ⟨w, hw, rfl⟩ := MvPolynomial.mem_quotientDegreeLE.mp hz
      have he : Ideal.Quotient.mk P (ψ w) = 0 := h0
      have hm' : ψ w ∈ I := hr _ ⟨room4U_le hx (ha.image hw), Ideal.Quotient.eq_zero_iff_mem.mp he⟩
      exact Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr hm')
    exact LinearMap.finrank_le_finrank_of_injective hlinj
  exact htall.not_ge hsmall

/-! ### Section 2: 4D Tangential Order & Hypersurface Power (`pass_at_hypersurface4`) -/

section Tangential4

variable {L : Type*} [Field L] {n : ℕ}
variable {P : Ideal (MvPolynomial (Fin 4) L)} {f g v : MvPolynomial (Fin 4) L} {t : Fin 4}

abbrev grad4 (i : Fin 4) :
    Derivation L (MvPolynomial (Fin 4) L) (MvPolynomial (Fin 4) L) := pderiv i

def along4 (t : Fin 4) (f : MvPolynomial (Fin 4) L) (i : Fin 4) :
    Derivation L (MvPolynomial (Fin 4) L) (MvPolynomial (Fin 4) L) :=
  (grad4 (L := L) t f) • grad4 (L := L) i - (grad4 (L := L) i f) • grad4 t

lemma along4_apply (t i : Fin 4) (f g : MvPolynomial (Fin 4) L) :
    along4 (L := L) t f i g =
      grad4 (L := L) t f * grad4 (L := L) i g - grad4 (L := L) i f * grad4 (L := L) t g := rfl

lemma along4_seed (hf : f ∈ P) : Koala7054.Slim.pass (along4 (L := L) t f) P n f := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Koala7054.Slim.pass]
    refine ⟨ih, fun i => ?_⟩
    rw [along4_apply, mul_comm, sub_self]
    exact Koala7054.Slim.pass.zero

lemma along4_normal (i : Fin 4)
    (hg : Koala7054.Slim.pass (grad4 (L := L)) P n (grad4 (L := L) i g))
    (ht : Koala7054.Slim.pass (grad4 (L := L)) P (n + 1) (grad4 (L := L) t g)) :
    Koala7054.Slim.pass (grad4 (L := L)) P n (grad4 (L := L) t (along4 (L := L) t f i g)) := by
  rw [along4_apply, map_sub, Derivation.leibniz, Derivation.leibniz, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hh : grad4 (L := L) t (grad4 (L := L) i g) = grad4 (L := L) i (grad4 (L := L) t g) :=
    pderiv_comm t i g
  rw [hh, mul_comm (grad4 (L := L) i g), mul_comm (grad4 (L := L) t g)]
  exact ((ht.step i).mul _ |>.add (hg.mul _)).sub (((ht.step _).mul _).add (ht.down.mul _))

lemma pass_along4_total (hp : P.IsPrime) (hu : grad4 (L := L) t f ∉ P)
    (ha : Koala7054.Slim.pass (along4 (L := L) t f) P (n + 1) g)
    (ht : Koala7054.Slim.pass (grad4 (L := L)) P n (grad4 (L := L) t g)) :
    Koala7054.Slim.pass (grad4 (L := L)) P (n + 1) g := by
  induction n generalizing g with
  | zero =>
    rw [Koala7054.Slim.pass]
    refine ⟨ha.base, fun i => Koala7054.Slim.pass.cancel hu hp ?_⟩
    have hh : Koala7054.Slim.pass (grad4 (L := L)) P 0 (along4 (L := L) t f i g) := (ha.step i).base
    rw [along4_apply] at hh
    simpa only [sub_add_cancel] using hh.add (ht.mul (grad4 (L := L) i f))
  | succ n ih =>
    have h0 := ih ha.down ht.down
    rw [Koala7054.Slim.pass]
    refine ⟨h0, fun i => Koala7054.Slim.pass.cancel hu hp ?_⟩
    have hh := ih (ha.step i) (along4_normal i (h0.step i) ht)
    rw [along4_apply] at hh
    simpa only [sub_add_cancel] using hh.add (ht.mul (grad4 (L := L) i f))

variable {p : ℕ} [CharP L p]

lemma clean_normal4 (hp : P.IsPrime) (hu : grad4 (L := L) t f ∉ P)
    (g : MvPolynomial (Fin 4) L) (hn : n < p) :
    ∃ v w : MvPolynomial (Fin 4) L,
      v ∉ P ∧ w - v * g ∈ Ideal.span {f} ∧ f ^ n ∣ grad4 (L := L) t w := by
  induction n with
  | zero =>
    exact ⟨1, g, fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp, by simp⟩
  | succ n ih =>
    obtain ⟨v, w, hv, hw, b, hb⟩ := ih (by omega)
    let A := grad4 (L := L) t f
    let D := grad4 (L := L) t
    have hn0 : (↑(n + 1) : L) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff L p]
      exact fun h => (not_le_of_gt hn) (Nat.le_of_dvd (by omega) h)
    have hc : (↑(n + 1) : MvPolynomial (Fin 4) L) ∉ P := by
      intro hm
      have he : IsUnit (↑(n + 1) : MvPolynomial (Fin 4) L) := by
        simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hn0).map (C (σ := Fin 4))
      exact hp.ne_top (Ideal.eq_top_of_isUnit_mem P hm he)
    let z := (↑(n + 1) : MvPolynomial (Fin 4) L) * A ^ p
    have hz : z ∉ P := fun h => hu (hp.mem_of_pow_mem p ((hp.mem_or_mem h).resolve_left hc))
    let r := A ^ (p - 1) * b
    refine ⟨z * v, z * w - f ^ (n + 1) * r,
      fun h => hv ((hp.mem_or_mem h).resolve_left hz), ?_, ?_⟩
    · rw [show z * w - f ^ (n + 1) * r - z * v * g = z * (w - v * g) - f ^ (n + 1) * r by ring]
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hw)
        (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ (Ideal.mem_span_singleton_self f)
          (n + 1) (Nat.succ_pos _)))
    · have h0 : (↑p : MvPolynomial (Fin 4) L) = 0 := by
        simpa only [map_zero, map_natCast] using congrArg (C (σ := Fin 4)) (CharP.cast_eq_zero L p)
      have dh : D z = 0 := by
        unfold z
        rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
          nsmul_eq_mul, h0, zero_mul, Derivation.map_natCast]
        simp
      change f ^ (n + 1) ∣ D (z * w - f ^ (n + 1) * r)
      have he : D w = f ^ n * b := hb
      have ha : D f = A := rfl
      rw [map_sub, Derivation.leibniz, dh, he, Derivation.leibniz, Derivation.leibniz_pow,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, nsmul_eq_mul,
        Nat.add_sub_cancel, ha]
      refine ⟨-D r, ?_⟩
      have heq : A ^ p = A ^ (p - 1) * A := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      unfold z r
      rw [heq]
      ring

open Koala6978.Jet4.AlgGeo Koala6977.HigherDetect

lemma pass_hasse4 (hp : P.IsPrime) (hn : n < p) (h : Koala7054.Slim.pass (grad4 (L := L)) P n g)
    (α : Fin 4 →₀ ℕ) (hα : (∑ i, α i) ≤ n) : H α g ∈ P := by
  induction n generalizing α g with
  | zero =>
    have hg : α = 0 := by
      ext j
      have := Finset.single_le_sum (f := fun t => α t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      change α j = 0
      omega
    rw [hg, H_zero]
    exact h.base
  | succ n ih =>
    by_cases h0 : α = 0
    · rw [h0, H_zero]; exact h.base
    obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
      by_contra! he
      exact h0 (Finsupp.ext he)
    let β := α - Finsupp.single i 1
    have he : β + Finsupp.single i 1 = α :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
    rw [← he] at hα ⊢
    simp only [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hα
    have hii := Finset.single_le_sum (f := fun t => β t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hn0 : ((β i : L) + 1) ≠ 0 := by
      rw [← Nat.cast_succ, Ne, CharP.cast_eq_zero_iff L p]
      exact fun hd => (not_le_of_gt (show β i + 1 < p by omega)) (Nat.le_of_dvd (Nat.succ_pos _) hd)
    have hu : IsUnit (C (σ := Fin 4) ((β i : L) + 1)) :=
      (isUnit_iff_ne_zero.mpr hn0).map C
    have hh : H β (pderiv i g) ∈ P := ih (by omega) (h.step i) β (by omega)
    rw [H_pderiv] at hh
    exact (hp.mem_or_mem hh).resolve_right (fun e => hp.ne_top (Ideal.eq_top_of_isUnit_mem P e hu))

lemma pass_in_power4 [Algebra.FormallySmooth L (MvPolynomial (Fin 4) L ⧸ P)]
    (hp : P.IsPrime) (hn : n < p) (h : Koala7054.Slim.pass (grad4 (L := L)) P n g) :
    g ∈ P ^ (n + 1) := by
  apply taylor_in_power
  intro α hα
  rw [multiOrder_eq_sum_univ] at hα
  exact pass_hasse4 hp hn h α (by omega)

theorem pass_at_hypersurface4 [Algebra.FormallySmooth L (MvPolynomial (Fin 4) L ⧸ P)]
    (hm : P.IsMaximal) (hf : f ∈ P) (hu : grad4 (L := L) t f ∉ P) (hn : n < p)
    (ha : Koala7054.Slim.pass (along4 (L := L) t f) P n g) :
    g ∈ Ideal.span {f} ⊔ P ^ (n + 1) := by
  have hp := hm.isPrime
  obtain ⟨v, w, hv, hw, hd⟩ := clean_normal4 hp hu g hn
  have h0 : Koala7054.Slim.pass (along4 (L := L) t f) P n w := by
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hw
    rw [sub_eq_iff_eq_add.mp hb, mul_comm f]
    exact ((along4_seed hf).mul _).add (ha.mul _)
  have hq : w ∈ P ^ (n + 1) := by
    apply pass_in_power4 hp hn
    cases n with
    | zero => exact h0.base
    | succ n =>
      obtain ⟨b, hb⟩ := hd
      apply pass_along4_total hp hu h0
      rw [hb, mul_comm]
      exact (Koala7054.Slim.pass.power hf).mul b
  exact cancel_pole hm hv (n := n + 1) le_sup_right
    ((Submodule.sub_mem_iff_right _ (Ideal.mem_sup_right hq)).mp (Ideal.mem_sup_left hw))

end Tangential4

/-! ### Section 3: `Jets6 -> Poly4Z` Frobenius Specialization Projection `reduce6` -/

/-- `z^n = (X 4)^n` inside `Poly5s = K_X[Y, Z, E, W, z]`. -/
def powZ5 (n : ℕ) : Poly5s := MvPolynomial.X (4 : Fin 5) ^ n

/-- Frobenius specialization `Jets6 →+* Poly4Z` sending `v = X 5 ↦ z^p7000` and localizing `z`. -/
def reduce6 : Jets6 →+* Poly4Z :=
  toPoly4Z.comp ((Polynomial.evalRingHom (powZ5 p7000)).comp (pack6 BaseField).symm.toAlgHom.toRingHom)

lemma reduce6_pack6 (h : Poly6) :
    reduce6 (pack6 BaseField h) = toPoly4Z (Polynomial.eval (powZ5 p7000) h) := by
  simp [reduce6]

lemma reduce6_C (r : BaseField) :
    reduce6 (MvPolynomial.C r) = MvPolynomial.C (algebraMap BaseField RatZ r) := by
  have he : pack6 BaseField (Polynomial.C (MvPolynomial.C r)) = MvPolynomial.C r := by
    simp [pack6_C]
  rw [← he, reduce6_pack6, Polynomial.eval_C, toPoly4Z, MvPolynomial.eval₂Hom_C]; rfl

lemma reduce6_old (i : Fin 5) :
    reduce6 (MvPolynomial.X i.castSucc) = toPoly4Z (MvPolynomial.X i) := by
  have he : pack6 BaseField (Polynomial.C (MvPolynomial.X i)) = MvPolynomial.X i.castSucc := by
    simp [pack6_C]
  rw [← he, reduce6_pack6, Polynomial.eval_C]

lemma reduce6_xyzw (i : Fin 4) :
    reduce6 (MvPolynomial.X i.castSucc.castSucc) = MvPolynomial.X i := by
  rw [reduce6_old, toPoly4Z, MvPolynomial.eval₂Hom_X']
  fin_cases i <;> rfl

lemma reduce6_zz :
    reduce6 (MvPolynomial.X (4 : Fin 6)) =
      MvPolynomial.C (algebraMap (Polynomial BaseField) RatZ Polynomial.X) := by
  rw [show (4 : Fin 6) = (4 : Fin 5).castSucc from rfl, reduce6_old, toPoly4Z,
    MvPolynomial.eval₂Hom_X']
  rfl

lemma reduce6_vv :
    reduce6 (MvPolynomial.X (5 : Fin 6)) =
      MvPolynomial.C ((algebraMap (Polynomial BaseField) RatZ Polynomial.X) ^ p7000) := by
  rw [← pack6_X (F := BaseField), reduce6_pack6, Polynomial.eval_X, powZ5, map_pow, map_pow]
  rw [toPoly4Z, MvPolynomial.eval₂Hom_X']
  rfl

lemma red6_D_X (t : Fin 4) (j : Fin 6) :
    reduce6 (pderiv t.castSucc.castSucc (MvPolynomial.X j)) =
      grad4 (L := RatZ) t (reduce6 (MvPolynomial.X j)) := by
  have hi (i : Fin 4) :
      reduce6 (pderiv t.castSucc.castSucc (MvPolynomial.X i.castSucc.castSucc)) =
        grad4 (L := RatZ) t (reduce6 (MvPolynomial.X i.castSucc.castSucc)) := by
    rw [reduce6_xyzw]
    by_cases ht : i = t
    · subst i; rw [grad4, pderiv_X_self, pderiv_X_self, map_one]
    · rw [grad4, pderiv_X_of_ne (show i.castSucc.castSucc ≠ t.castSucc.castSucc by simp [ht]),
        pderiv_X_of_ne ht, map_zero]
  fin_cases j
  · exact hi 0
  · exact hi 1
  · exact hi 2
  · exact hi 3
  · change reduce6 (pderiv t.castSucc.castSucc (MvPolynomial.X 4)) =
      grad4 (L := RatZ) t (reduce6 (MvPolynomial.X 4))
    rw [reduce6_zz, grad4, pderiv_C, pderiv_X_of_ne (by fin_cases t <;> decide), map_zero]
  · change reduce6 (pderiv t.castSucc.castSucc (MvPolynomial.X 5)) =
      grad4 (L := RatZ) t (reduce6 (MvPolynomial.X 5))
    rw [reduce6_vv, grad4, pderiv_C, pderiv_X_of_ne (by fin_cases t <;> decide), map_zero]

lemma red6_D (t : Fin 4) (f : Jets6) :
    reduce6 (pderiv t.castSucc.castSucc f) = grad4 (L := RatZ) t (reduce6 f) := by
  induction f using MvPolynomial.induction_on with
  | C r => rw [reduce6_C, grad4, pderiv_C, pderiv_C, map_zero]
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
  | mul_X f j hf =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, red6_D_X, hf]

/-- Skew-symmetric Jacobian twist `∂_t f · ∂_i g - ∂_i f · ∂_t g` on `Jets6`. -/
def twist6 (t i : Fin 6) (f g : Jets6) : Jets6 :=
  pderiv t f * pderiv i g - pderiv i f * pderiv t g

lemma reduce6_twist6 (t i : Fin 4) (f g : Jets6) :
    reduce6 (twist6 t.castSucc.castSucc i.castSucc.castSucc f g) =
      along4 t (reduce6 f) i (reduce6 g) := by
  rw [twist6, map_sub, map_mul, map_mul, red6_D, red6_D, red6_D, red6_D, along4_apply]

end

end Koala7065.QuadSlim

import ProximityPrize.SubmissionLower.QuadModRWrappers7065

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 24000

/-!
# Order-3 `BaseField` Static-Factor Elimination and Multi-Factor Leibniz Escape (`QuadStage1Elim7065.lean`)

Builds on `QuadModRWrappers7065.lean` (`rank3UBD3` donors + unified spatial chain rules) to provide:

1. **`BaseField` Linear-Combination Static-Factor Elimination (`Section 1`, Bug #2-Fixed):**
   - `embStatic6`, `zvCoeff6`, `mulZ6`, `NoStaticFactor6`, and exact static-content factorization.
   - `exists_linear_comb_strict_static_drop`: avoids the shared-moving-part obstruction
     (`U = span{Y*z, Z*z}`) by choosing from `{Q_esc, mulZ6 Q_esc}` inside any `BaseField`-submodule
     closed under `mulZ6` on `deg_z < A_0`, strictly shrinking static content with zero new factors.
   - `static_escape_of_z_closed`, `iterateD6_mul_mem`, `dense6Submodule`, `windowSubmodule6`,
     `mulZ6_mem_dense6`, and `mulZ6_mem_windowSubmodule6`.
2. **Stage 2 Multi-Factor Leibniz `(pderivSpatial6 t)^[a]` Escape (`Section 2`):**
   - `pderivSpatial6`, `pderivSpatial6_iter_mul_pow_mod`, `not_dvd_pderivSpatial6_iter_of_pow`,
     `size6_pderivSpatial6_iter`, `dense6_pderivSpatial6_iter`, and `windowSubmodule6_pderivSpatial6_iter`.
   - `exists_linear_comb_avoid_finset`, `leibniz_escape_multi`, and zero-cumulative-loss
     `leibniz_elim_low_mult` (eliminating every static factor of multiplicity `<= a_cut` while
     losing `a_cut * e` only once and introducing zero new static factors!).
-/

namespace Koala7065.QuadStage1Elim

noncomputable section

open Polynomial MvPolynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open Koala7000.IsolatedJet22J (p7000 BaseField)
open Koala7000.StaticDiff (b7000 natCast_ne_zero_baseField factorial_ne_zero_baseField)
open Koala7000.StaticSurface (sup_weight_mul_field)
open Koala7065.QuadJetBase (Poly4_0 Poly5s Poly6 Jets6 Cap5 Class5 Support5Cap HasCap5
  pack6 pack6_C pack6_X emb45 emb45_X emb45_C poly5EquivPolyZ
  hasCap5_zero hasCap5_add hasCap5_C_mul hasCap5_pderiv hasCap5_mono)
open Koala7065.Bezout5Cap (Size6)
open Koala7065.QuadColumns (stepWt6 wordWt6 iterateD6 wordWt6_append iterateD6_append
  mix6 commute6 z_mix6 v_mix6 dmix6 liftIdeal6 mem_pack6 mark6 dense6 head4 Window6)
open scoped Polynomial BigOperators Classical

local instance instFieldBaseFieldStage1 : Field BaseField := inferInstance
local instance instCommRingPoly4_0Stage1 : CommRing Poly4_0 := inferInstance
local instance instCommRingPoly5sStage1 : CommRing Poly5s := inferInstance
local instance instCommRingPoly6Stage1 : CommRing Poly6 := inferInstance
local instance instCommRingJets6Stage1 : CommRing Jets6 := inferInstance
local instance instInfiniteBaseFieldStage1 : Infinite BaseField :=
  Infinite.of_injective _ (IsFractionRing.injective (Polynomial L) BaseField)

/-! ### Section 1: `BaseField` Linear-Combination Static-Factor Elimination (Bug #2-Fixed) -/

section StaticElimination

/-- Canonical embedding of static 4-variable polynomials `Poly4_0 = BaseField[Y, Z, E, W]`
into `Poly6 = (BaseField[Y, Z, E, W, z])[v]`. -/
def embStatic6 : Poly4_0 →ₐ[BaseField] Poly6 where
  toFun r := Polynomial.C (emb45 r)
  map_one' := by simp
  map_mul' x y := by simp [map_mul]
  map_zero' := by simp
  map_add' x y := by simp [map_add]
  commutes' c := by
    change Polynomial.C (emb45 (MvPolynomial.C c)) = Polynomial.C (MvPolynomial.C c)
    rw [emb45_C]

lemma embStatic6_apply (r : Poly4_0) : embStatic6 r = Polynomial.C (emb45 r) := rfl

lemma embStatic6_injective : Function.Injective embStatic6 := fun x y h => by
  have h1 : emb45 x = emb45 y := Polynomial.C_injective h
  exact MvPolynomial.rename_injective _ (Fin.castSucc_injective 4) h1

lemma embStatic6_eq_zero_iff (r : Poly4_0) : embStatic6 r = 0 ↔ r = 0 := by
  constructor
  · intro h; exact embStatic6_injective (h.trans (map_zero embStatic6).symm)
  · rintro rfl; exact map_zero embStatic6

/-- Extract the static `(z^a * v^b)`-coefficient of `Q : Poly6` as an element of `Poly4_0`. -/
def zvCoeff6 (a b : ℕ) (Q : Poly6) : Poly4_0 :=
  (poly5EquivPolyZ (Q.coeff b)).coeff a

lemma zvCoeff6_zero (a b : ℕ) : zvCoeff6 a b 0 = 0 := by
  simp [zvCoeff6]

lemma zvCoeff6_add (a b : ℕ) (P Q : Poly6) :
    zvCoeff6 a b (P + Q) = zvCoeff6 a b P + zvCoeff6 a b Q := by
  simp [zvCoeff6]

lemma zvCoeff6_sub (a b : ℕ) (P Q : Poly6) :
    zvCoeff6 a b (P - Q) = zvCoeff6 a b P - zvCoeff6 a b Q := by
  simp [zvCoeff6]

lemma zvCoeff6_smul (a b : ℕ) (c : BaseField) (Q : Poly6) :
    zvCoeff6 a b (c • Q) = c • zvCoeff6 a b Q := by
  unfold zvCoeff6
  have hc : (c • Q).coeff b = c • Q.coeff b := by
    rw [Algebra.smul_def, Algebra.smul_def]
    change (Polynomial.C (MvPolynomial.C c) * Q).coeff b = MvPolynomial.C c * Q.coeff b
    rw [Polynomial.coeff_C_mul]
  rw [hc, map_smul, AddMonoidAlgebra.coeff_smul_apply]

lemma zvCoeff6_sum {ι : Type*} (s : Finset ι) (f : ι → Poly6) (a b : ℕ) :
    zvCoeff6 a b (∑ i ∈ s, f i) = ∑ i ∈ s, zvCoeff6 a b (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [zvCoeff6_zero]
  | cons x s hx ih => rw [Finset.sum_cons, Finset.sum_cons, zvCoeff6_add, ih]

lemma embStatic6_dvd_of_dvd {A B : Poly4_0} (h : A ∣ B) : embStatic6 A ∣ embStatic6 B := by
  rcases h with ⟨c, rfl⟩
  exact ⟨embStatic6 c, map_mul embStatic6 A c⟩

lemma zvCoeff6_ext {P Q : Poly6} (h : ∀ a b, zvCoeff6 a b P = zvCoeff6 a b Q) : P = Q :=
  AddMonoidAlgebra.ext (Finsupp.ext fun b => poly5EquivPolyZ.injective (AddMonoidAlgebra.ext (Finsupp.ext fun a => h a b)))

lemma poly5EquivPolyZ_symm_C (S : Poly4_0) :
    poly5EquivPolyZ.symm (Polynomial.C S) = emb45 S := by
  change Polynomial.eval₂AlgHom emb45 (MvPolynomial.X 4) (fun _ => Commute.all _ _) (Polynomial.C S) = emb45 S
  simp

lemma poly5EquivPolyZ_symm_X :
    poly5EquivPolyZ.symm Polynomial.X = MvPolynomial.X (4 : Fin 5) := by
  change Polynomial.eval₂AlgHom emb45 (MvPolynomial.X 4) (fun _ => Commute.all _ _) Polynomial.X = MvPolynomial.X 4
  simp

lemma poly5EquivPolyZ_emb45 (S : Poly4_0) : poly5EquivPolyZ (emb45 S) = Polynomial.C S := by
  apply poly5EquivPolyZ.symm.injective
  rw [AlgEquiv.symm_apply_apply, poly5EquivPolyZ_symm_C]

lemma poly5EquivPolyZ_X4 : poly5EquivPolyZ (MvPolynomial.X (4 : Fin 5)) = Polynomial.X := by
  simp [poly5EquivPolyZ]

lemma zvCoeff6_mul_static (S : Poly4_0) (Q : Poly6) (a b : ℕ) :
    zvCoeff6 a b (embStatic6 S * Q) = S * zvCoeff6 a b Q := by
  unfold zvCoeff6
  rw [embStatic6_apply, Polynomial.coeff_C_mul, map_mul, poly5EquivPolyZ_emb45, Polynomial.coeff_C_mul]

lemma embStatic6_dvd_iff (S : Poly4_0) (Q : Poly6) :
    embStatic6 S ∣ Q ↔ ∀ a b, S ∣ zvCoeff6 a b Q := by
  constructor
  · rintro ⟨H, rfl⟩ a b
    rw [zvCoeff6_mul_static]; exact dvd_mul_right S _
  · intro hdvd
    let qCoeff : ℕ → ℕ → Poly4_0 := fun a b => Classical.choose (hdvd a b)
    have hq : ∀ a b, zvCoeff6 a b Q = S * qCoeff a b := fun a b => Classical.choose_spec (hdvd a b)
    let H : Poly6 := ∑ b ∈ Q.support,
      Polynomial.monomial b (poly5EquivPolyZ.symm
        (∑ a ∈ (poly5EquivPolyZ (Q.coeff b)).support, Polynomial.monomial a (qCoeff a b)))
    refine ⟨H, zvCoeff6_ext fun a b => ?_⟩
    rw [zvCoeff6_mul_static]
    have hH : zvCoeff6 a b H = if b ∈ Q.support ∧ a ∈ (poly5EquivPolyZ (Q.coeff b)).support then
        qCoeff a b else 0 := by
      unfold zvCoeff6 H
      rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
      by_cases hb : b ∈ Q.support
      · rw [Finset.sum_eq_single b (fun b' _ hne => ite_eq_right hne) (fun h => (h hb).elim),
          ite_eq_left rfl, AlgEquiv.apply_symm_apply, Polynomial.finsetSum_coeff]
        simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
        by_cases ha : a ∈ (poly5EquivPolyZ (Q.coeff b)).support
        · rw [Finset.sum_eq_single a (fun a' _ hne => ite_eq_right hne) (fun h => (h ha).elim),
            ite_eq_left rfl, ite_eq_left ⟨hb, ha⟩]
        · rw [Finset.sum_eq_zero (fun a' ha' => ite_eq_right (fun (h : a' = a) => ha (h ▸ ha'))),
            ite_eq_right (fun h => ha h.2)]
      · rw [Finset.sum_eq_zero (fun b' hb' => ite_eq_right (fun (h : b' = b) => hb (h ▸ hb'))),
          map_zero, Polynomial.coeff_zero, ite_eq_right (fun h => hb h.1)]
    rw [hH]
    split_ifs with hab
    · exact hq a b
    · rw [mul_zero]
      by_cases hb : b ∈ Q.support
      · have ha : a ∉ (poly5EquivPolyZ (Q.coeff b)).support := fun h => hab ⟨hb, h⟩
        exact Polynomial.notMem_support_iff.mp ha
      · unfold zvCoeff6
        rw [Polynomial.notMem_support_iff.mp hb, map_zero, Polynomial.coeff_zero]

/-- Multiply `Q : Poly6` by the first parameter `z = X 4`. -/
def mulZ6 (Q : Poly6) : Poly6 :=
  Polynomial.C (MvPolynomial.X (4 : Fin 5)) * Q

lemma zvCoeff6_mulZ6_zero (Q : Poly6) (b : ℕ) : zvCoeff6 0 b (mulZ6 Q) = 0 := by
  unfold zvCoeff6 mulZ6
  rw [Polynomial.coeff_C_mul, map_mul, poly5EquivPolyZ_X4, Polynomial.coeff_X_mul_zero]

lemma zvCoeff6_mulZ6_succ (Q : Poly6) (a b : ℕ) : zvCoeff6 (a + 1) b (mulZ6 Q) = zvCoeff6 a b Q := by
  unfold zvCoeff6 mulZ6
  rw [Polynomial.coeff_C_mul, map_mul, poly5EquivPolyZ_X4, Polynomial.coeff_X_mul]

/-- `Q : Poly6` has no irreducible static factor in `Poly4_0`. -/
def NoStaticFactor6 (Q : Poly6) : Prop :=
  ∀ R : Poly4_0, Irreducible R → ¬ (embStatic6 R ∣ Q)

lemma noStaticFactor6_mulZ6 {Q : Poly6} (hQ : NoStaticFactor6 Q) : NoStaticFactor6 (mulZ6 Q) := by
  intro R hR hdvd
  apply hQ R hR
  rw [embStatic6_dvd_iff] at hdvd ⊢
  intro a b
  simpa only [zvCoeff6_mulZ6_succ] using hdvd (a + 1) b

lemma totalDegree_mul_poly4_0 {A B : Poly4_0} (hA : A ≠ 0) (hB : B ≠ 0) :
    (A * B).totalDegree = A.totalDegree + B.totalDegree := by
  change (A * B).support.sup (fun m : Fin 4 →₀ ℕ => m.sum fun _ e => e) =
    A.support.sup (fun m : Fin 4 →₀ ℕ => m.sum fun _ e => e) +
    B.support.sup (fun m : Fin 4 →₀ ℕ => m.sum fun _ e => e)
  exact sup_weight_mul_field (fun m : Fin 4 →₀ ℕ => m.sum fun _ e => e)
    (fun a b => Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)) hA hB

lemma totalDegree_pos_of_irreducible_poly4_0 {R : Poly4_0} (hR : Irreducible R) :
    1 ≤ R.totalDegree := by
  by_contra hlt
  have h0 : R.totalDegree = 0 := by omega
  have hC : R = MvPolynomial.C (R.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
  have hc_ne : R.coeff 0 ≠ 0 := fun hz => hR.ne_zero (by rw [hC, hz, map_zero])
  exact hR.not_isUnit (hC ▸ (IsUnit.mk0 (R.coeff 0) hc_ne).map MvPolynomial.C)

/-- Every nonzero `Q : Poly6` factors as `embStatic6 S * M` with `S : Poly4_0` nonzero
and `NoStaticFactor6 M`. -/
theorem exists_static_factorization (Q : Poly6) (hQ : Q ≠ 0) :
    ∃ S : Poly4_0, ∃ M : Poly6, S ≠ 0 ∧ NoStaticFactor6 M ∧ Q = embStatic6 S * M := by
  have hex : ∃ a b, zvCoeff6 a b Q ≠ 0 := by
    by_contra h; push Not at h
    exact hQ (zvCoeff6_ext fun a b => by rw [h a b, zvCoeff6_zero])
  obtain ⟨a₀, b₀, hnz₀⟩ := hex
  have haux : ∀ n : ℕ, ∀ P : Poly6, zvCoeff6 a₀ b₀ P ≠ 0 → (zvCoeff6 a₀ b₀ P).totalDegree ≤ n →
      ∃ S : Poly4_0, ∃ M : Poly6, S ≠ 0 ∧ NoStaticFactor6 M ∧ P = embStatic6 S * M := by
    intro n
    induction n with
    | zero =>
      intro P hPnz hdeg
      refine ⟨1, P, one_ne_zero, ?_, by simp⟩
      intro R hR hdvd
      have hd := (embStatic6_dvd_iff R P).mp hdvd a₀ b₀
      obtain ⟨q, hq⟩ := hd
      have hqne : q ≠ 0 := fun hz => hPnz (by rw [hq, hz, mul_zero])
      have hdm := totalDegree_mul_poly4_0 hR.ne_zero hqne
      have hRpos := totalDegree_pos_of_irreducible_poly4_0 hR
      rw [← hq] at hdm; omega
    | succ n ih =>
      intro P hPnz hdeg
      by_cases hns : NoStaticFactor6 P
      · exact ⟨1, P, one_ne_zero, hns, by simp⟩
      · unfold NoStaticFactor6 at hns; push Not at hns
        obtain ⟨R, hR, P', hP'⟩ := hns
        have hP'nz : zvCoeff6 a₀ b₀ P' ≠ 0 := fun hz => hPnz (by
          rw [hP', zvCoeff6_mul_static, hz, mul_zero])
        have hdm := totalDegree_mul_poly4_0 hR.ne_zero hP'nz
        have hRpos := totalDegree_pos_of_irreducible_poly4_0 hR
        rw [← zvCoeff6_mul_static, ← hP'] at hdm
        obtain ⟨S', M, hS'ne, hMns, hEq⟩ := ih P' hP'nz (by omega)
        exact ⟨R * S', M, mul_ne_zero hR.ne_zero hS'ne, hMns, by rw [hP', hEq, map_mul, mul_assoc]⟩
  exact haux (zvCoeff6 a₀ b₀ Q).totalDegree Q hnz₀ le_rfl

private lemma poly4_0_not_proportional_det {M M₂ : Poly6} (hM : NoStaticFactor6 M)
    (hM₂ : NoStaticFactor6 M₂) (hMne : M ≠ 0) (hM₂ne : M₂ ≠ 0)
    (hnp : ¬ ∃ c : BaseField, M₂ = c • M) :
    ∃ a₁ b₁ a₂ b₂,
      zvCoeff6 a₁ b₁ M * zvCoeff6 a₂ b₂ M₂ - zvCoeff6 a₂ b₂ M * zvCoeff6 a₁ b₁ M₂ ≠ 0 := by
  by_contra h0; push Not at h0
  have h1 : ∃ a₁ b₁, zvCoeff6 a₁ b₁ M ≠ 0 := by
    by_contra h; push Not at h
    exact hMne (zvCoeff6_ext fun a b => by rw [h a b, zvCoeff6_zero])
  obtain ⟨a₁, b₁, hpne⟩ := h1
  let p : Poly4_0 := zvCoeff6 a₁ b₁ M
  let q : Poly4_0 := zvCoeff6 a₁ b₁ M₂
  have hqne : q ≠ 0 := by
    intro hq0
    apply hM₂ne; apply zvCoeff6_ext; intro a b
    have hEq : p * zvCoeff6 a b M₂ = zvCoeff6 a b M * q := sub_eq_zero.mp (h0 a₁ b₁ a b)
    rw [hq0, mul_zero] at hEq
    exact (mul_eq_zero.mp hEq).resolve_left hpne
  have hred : ∀ n : ℕ, ∀ p' q' : Poly4_0, p' ≠ 0 → q' ≠ 0 → p'.totalDegree ≤ n →
      (∀ a b, p' * zvCoeff6 a b M₂ = q' * zvCoeff6 a b M) →
      ∃ p0 q0 : Poly4_0, p0 ≠ 0 ∧ q0 ≠ 0 ∧
        (∀ R : Poly4_0, Irreducible R → ¬ (R ∣ p0 ∧ R ∣ q0)) ∧
        (∀ a b, p0 * zvCoeff6 a b M₂ = q0 * zvCoeff6 a b M) := by
    intro n; induction n with
    | zero =>
      intro p' q' hp' hq' hdeg hrel
      refine ⟨p', q', hp', hq', ?_, hrel⟩
      intro R hR ⟨⟨u, hu⟩, _⟩
      have hu0 : u ≠ 0 := fun hz => hp' (by rw [hu, hz, mul_zero])
      have hdm := totalDegree_mul_poly4_0 hR.ne_zero hu0
      have := totalDegree_pos_of_irreducible_poly4_0 hR
      rw [← hu] at hdm; omega
    | succ n ih =>
      intro p' q' hp' hq' hdeg hrel
      by_cases hcop : ∀ R : Poly4_0, Irreducible R → ¬ (R ∣ p' ∧ R ∣ q')
      · exact ⟨p', q', hp', hq', hcop, hrel⟩
      · push Not at hcop
        obtain ⟨R, hR, ⟨p1, hp1⟩, ⟨q1, hq1⟩⟩ := hcop
        have hp1ne : p1 ≠ 0 := fun hz => hp' (by rw [hp1, hz, mul_zero])
        have hq1ne : q1 ≠ 0 := fun hz => hq' (by rw [hq1, hz, mul_zero])
        have hdm := totalDegree_mul_poly4_0 hR.ne_zero hp1ne
        have := totalDegree_pos_of_irreducible_poly4_0 hR
        rw [← hp1] at hdm
        exact ih p1 q1 hp1ne hq1ne (by omega) fun a b => by
          apply mul_left_cancel₀ hR.ne_zero
          calc R * (p1 * zvCoeff6 a b M₂) = p' * zvCoeff6 a b M₂ := by rw [hp1]; ring
            _ = q' * zvCoeff6 a b M := hrel a b
            _ = R * (q1 * zvCoeff6 a b M) := by rw [hq1]; ring
  obtain ⟨p0, q0, hp0ne, hq0ne, hcop, hrel⟩ := hred p.totalDegree p q hpne hqne le_rfl
    (fun a b => (sub_eq_zero.mp (h0 a₁ b₁ a b)).trans (mul_comm _ _))
  have hp0_deg : p0.totalDegree = 0 := by
    by_contra hpos
    have hnu : ¬ IsUnit p0 := fun hu => by
      obtain ⟨u, hu'⟩ := hu
      have hinv : p0 * (↑u⁻¹ : Poly4_0) = 1 := by rw [← hu']; exact Units.mul_inv u
      have hmul := totalDegree_mul_poly4_0 hp0ne (u⁻¹ : Poly4_0ˣ).ne_zero
      rw [hinv, MvPolynomial.totalDegree_one] at hmul; omega
    obtain ⟨R, hR, hRp0⟩ := WfDvdMonoid.exists_irreducible_factor hnu hp0ne
    have hRprime : Prime R := UniqueFactorizationMonoid.irreducible_iff_prime.mp hR
    have hRq0 : ¬ (R ∣ q0) := fun h => hcop R hR ⟨hRp0, h⟩
    apply hM R hR
    rw [embStatic6_dvd_iff]; intro a b
    have hd : R ∣ q0 * zvCoeff6 a b M := by
      rw [← hrel a b]; exact dvd_mul_of_dvd_left hRp0 _
    exact (hRprime.dvd_or_dvd hd).resolve_left hRq0
  have hq0_deg : q0.totalDegree = 0 := by
    by_contra hpos
    have hnu : ¬ IsUnit q0 := fun hu => by
      obtain ⟨u, hu'⟩ := hu
      have hinv : q0 * (↑u⁻¹ : Poly4_0) = 1 := by rw [← hu']; exact Units.mul_inv u
      have hmul := totalDegree_mul_poly4_0 hq0ne (u⁻¹ : Poly4_0ˣ).ne_zero
      rw [hinv, MvPolynomial.totalDegree_one] at hmul; omega
    obtain ⟨R, hR, hRq0⟩ := WfDvdMonoid.exists_irreducible_factor hnu hq0ne
    have hRprime : Prime R := UniqueFactorizationMonoid.irreducible_iff_prime.mp hR
    have hRp0 : ¬ (R ∣ p0) := fun h => hcop R hR ⟨h, hRq0⟩
    apply hM₂ R hR
    rw [embStatic6_dvd_iff]; intro a b
    have hd : R ∣ p0 * zvCoeff6 a b M₂ := by
      rw [hrel a b]; exact dvd_mul_of_dvd_left hRq0 _
    exact (hRprime.dvd_or_dvd hd).resolve_left hRp0
  have hpC : p0 = MvPolynomial.C (p0.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hp0_deg
  have hqC : q0 = MvPolynomial.C (q0.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hq0_deg
  have hp0c : p0.coeff 0 ≠ 0 := fun hz => hp0ne (by rw [hpC, hz, map_zero])
  apply hnp; refine ⟨q0.coeff 0 * (p0.coeff 0)⁻¹, zvCoeff6_ext fun a b => ?_⟩
  rw [zvCoeff6_smul]
  have hr := hrel a b
  rw [hpC, hqC, ← MvPolynomial.smul_eq_C_mul, ← MvPolynomial.smul_eq_C_mul] at hr
  calc zvCoeff6 a b M₂ = (p0.coeff 0)⁻¹ • (p0.coeff 0 • zvCoeff6 a b M₂) := by
          rw [inv_smul_smul₀ hp0c]
    _ = (p0.coeff 0)⁻¹ • (q0.coeff 0 • zvCoeff6 a b M) := by rw [hr]
    _ = (q0.coeff 0 * (p0.coeff 0)⁻¹) • zvCoeff6 a b M := by rw [smul_smul, mul_comm]

private lemma exists_nonproportional_or_mulZ6 {M M' : Poly6} (hMne : M ≠ 0) (hM'ne : M' ≠ 0) :
    (¬ ∃ c : BaseField, M' = c • M) ∨ (¬ ∃ c : BaseField, mulZ6 M' = c • M) := by
  by_contra h; push Not at h
  obtain ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩ := h
  have hc₁ne : c₁ ≠ 0 := fun hz => hM'ne (by rw [hc₁, hz, zero_smul])
  have hmul : mulZ6 M = (c₂ * c₁⁻¹) • M := by
    have h1 : mulZ6 (c₁ • M) = c₁ • mulZ6 M := by
      apply zvCoeff6_ext; intro a b; cases a with
      | zero => simp [zvCoeff6_mulZ6_zero, zvCoeff6_smul]
      | succ a => simp [zvCoeff6_mulZ6_succ, zvCoeff6_smul]
    rw [hc₁, h1] at hc₂
    calc mulZ6 M = c₁⁻¹ • (c₁ • mulZ6 M) := by rw [inv_smul_smul₀ hc₁ne]
      _ = c₁⁻¹ • (c₂ • M) := by rw [hc₂]
      _ = (c₂ * c₁⁻¹) • M := by rw [smul_smul, mul_comm]
  have hsupp : M.support.Nonempty := Polynomial.support_nonempty.mpr hMne
  let degZ (b : ℕ) : ℕ := (poly5EquivPolyZ (M.coeff b)).natDegree
  obtain ⟨b₀, hb₀, _⟩ := Finset.exists_max_image M.support degZ hsupp
  set a₀ := degZ b₀
  have hnz : zvCoeff6 a₀ b₀ M ≠ 0 := by
    unfold zvCoeff6
    have hcne : poly5EquivPolyZ (M.coeff b₀) ≠ 0 := fun hz =>
      (Polynomial.mem_support_iff.mp hb₀) (poly5EquivPolyZ.injective (hz.trans (map_zero _).symm))
    exact Polynomial.leadingCoeff_ne_zero.mpr hcne
  have hzero_next : zvCoeff6 (a₀ + 1) b₀ M = 0 := by
    unfold zvCoeff6
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : degZ b₀ < a₀ + 1)
  have hcon := congrArg (zvCoeff6 (a₀ + 1) b₀) hmul
  rw [zvCoeff6_mulZ6_succ, zvCoeff6_smul, hzero_next, smul_zero] at hcon
  exact hnz hcon

private lemma poly4_0_extract_gcd (S₁ S₂ : Poly4_0) (hS₁ : S₁ ≠ 0) (hS₂ : S₂ ≠ 0) :
    ∃ G A B : Poly4_0, G ≠ 0 ∧ A ≠ 0 ∧ B ≠ 0 ∧
      S₁ = G * A ∧ S₂ = G * B ∧ (∀ P : Poly4_0, Irreducible P → ¬ (P ∣ A ∧ P ∣ B)) := by
  have haux : ∀ n : ℕ, ∀ U V : Poly4_0, U ≠ 0 → V ≠ 0 → U.totalDegree ≤ n →
      ∃ G A B : Poly4_0, G ≠ 0 ∧ A ≠ 0 ∧ B ≠ 0 ∧
        U = G * A ∧ V = G * B ∧ (∀ P : Poly4_0, Irreducible P → ¬ (P ∣ A ∧ P ∣ B)) := by
    intro n; induction n with
    | zero =>
      intro U V hU hV hdeg
      refine ⟨1, U, V, one_ne_zero, hU, hV, (one_mul U).symm, (one_mul V).symm, ?_⟩
      intro P hP ⟨⟨u, hu⟩, _⟩
      have hu0 : u ≠ 0 := fun hz => hU (by rw [hu, hz, mul_zero])
      have hdm := totalDegree_mul_poly4_0 hP.ne_zero hu0
      have := totalDegree_pos_of_irreducible_poly4_0 hP
      rw [← hu] at hdm; omega
    | succ n ih =>
      intro U V hU hV hdeg
      by_cases hcop : ∀ P : Poly4_0, Irreducible P → ¬ (P ∣ U ∧ P ∣ V)
      · exact ⟨1, U, V, one_ne_zero, hU, hV, (one_mul U).symm, (one_mul V).symm, hcop⟩
      · push Not at hcop
        obtain ⟨P, hP, ⟨U', hU'⟩, ⟨V', hV'⟩⟩ := hcop
        have hU'ne : U' ≠ 0 := fun hz => hU (by rw [hU', hz, mul_zero])
        have hV'ne : V' ≠ 0 := fun hz => hV (by rw [hV', hz, mul_zero])
        have hdm := totalDegree_mul_poly4_0 hP.ne_zero hU'ne
        have := totalDegree_pos_of_irreducible_poly4_0 hP
        rw [← hU'] at hdm
        obtain ⟨G', A, B, hG', hA, hB, h1, h2, hcop'⟩ := ih U' V' hU'ne hV'ne (by omega)
        exact ⟨P * G', A, B, mul_ne_zero hP.ne_zero hG', hA, hB,
          by rw [hU', h1, mul_assoc], by rw [hV', h2, mul_assoc], hcop'⟩
  exact haux S₁.totalDegree S₁ S₂ hS₁ hS₂ le_rfl

/-- **Bug #2-Fixed Single-Step `BaseField` Linear-Combination Static-Factor Drop
(`exists_linear_comb_strict_static_drop`):**
Given `Q = embStatic6 S_Q * M` and `Q_esc = embStatic6 S_esc * M'` in a `BaseField`-submodule `U`
such that `mulZ6 Q_esc ∈ U` and some irreducible `R` divides `S_Q` but not `S_esc`, there exists
`Q' ∈ U` (`Q' ≠ 0`) factoring as `Q' = embStatic6 G * M_new` with `NoStaticFactor6 M_new`,
`G ∣ S_Q`, `G ∣ S_esc`, and `G.totalDegree < S_Q.totalDegree` (strictly shrinking static content
and introducing ZERO new static factors!). -/
theorem exists_linear_comb_strict_static_drop {U : Submodule BaseField Poly6}
    {Q Q_esc : Poly6} {S_Q S_esc : Poly4_0} {M M' : Poly6}
    (hQU : Q ∈ U) (hQescU : Q_esc ∈ U) (hQescZ : mulZ6 Q_esc ∈ U)
    (hQne : Q ≠ 0) (hQescne : Q_esc ≠ 0)
    (hSQne : S_Q ≠ 0) (hSescne : S_esc ≠ 0)
    (hMns : NoStaticFactor6 M) (hM'ns : NoStaticFactor6 M')
    (hQeq : Q = embStatic6 S_Q * M) (hQesceq : Q_esc = embStatic6 S_esc * M')
    {R : Poly4_0} (hR : Irreducible R) (hRQ : R ∣ S_Q) (hResc : ¬ (R ∣ S_esc)) :
    ∃ Q' ∈ U, ∃ G : Poly4_0, ∃ M_new : Poly6,
      Q' ≠ 0 ∧ G ≠ 0 ∧ NoStaticFactor6 M_new ∧
      Q' = embStatic6 G * M_new ∧ G ∣ S_Q ∧ G ∣ S_esc ∧ G.totalDegree < S_Q.totalDegree := by
  have hMne : M ≠ 0 := fun hz => hQne (by rw [hQeq, hz, mul_zero])
  have hM'ne : M' ≠ 0 := fun hz => hQescne (by rw [hQesceq, hz, mul_zero])
  obtain ⟨Q₂, M₂, hQ₂U, hM₂ne, hM₂ns, hQ₂eq, hnp⟩ :
      ∃ Q₂ M₂ : Poly6, Q₂ ∈ U ∧ M₂ ≠ 0 ∧ NoStaticFactor6 M₂ ∧
        Q₂ = embStatic6 S_esc * M₂ ∧ (¬ ∃ c : BaseField, M₂ = c • M) := by
    rcases exists_nonproportional_or_mulZ6 hMne hM'ne with h1 | h2
    · exact ⟨Q_esc, M', hQescU, hM'ne, hM'ns, hQesceq, h1⟩
    · refine ⟨mulZ6 Q_esc, mulZ6 M', hQescZ, ?_, noStaticFactor6_mulZ6 hM'ns, ?_, h2⟩
      · intro hz; apply hM'ne; apply zvCoeff6_ext; intro a b
        have := congrArg (zvCoeff6 (a + 1) b) hz
        rwa [zvCoeff6_mulZ6_succ, zvCoeff6_zero] at this
      · rw [hQesceq]; unfold mulZ6; ring
  obtain ⟨a₁, b₁, a₂, b₂, hΔM⟩ := poly4_0_not_proportional_det hMns hM₂ns hMne hM₂ne hnp
  obtain ⟨G, A, B, hGne, hAne, hBne, hSQeq, hSesceq, hcop⟩ :=
    poly4_0_extract_gcd S_Q S_esc hSQne hSescne
  let Q₁ : Poly6 := embStatic6 A * M
  let Q₂' : Poly6 := embStatic6 B * M₂
  let Δ : Poly4_0 := zvCoeff6 a₁ b₁ Q₁ * zvCoeff6 a₂ b₂ Q₂' - zvCoeff6 a₂ b₂ Q₁ * zvCoeff6 a₁ b₁ Q₂'
  have hΔ_eq : Δ = A * B * (zvCoeff6 a₁ b₁ M * zvCoeff6 a₂ b₂ M₂ - zvCoeff6 a₂ b₂ M * zvCoeff6 a₁ b₁ M₂) := by
    dsimp only [Δ, Q₁, Q₂']; rw [zvCoeff6_mul_static, zvCoeff6_mul_static, zvCoeff6_mul_static,
      zvCoeff6_mul_static]; ring
  have hΔne : Δ ≠ 0 := by rw [hΔ_eq]; exact mul_ne_zero (mul_ne_zero hAne hBne) hΔM
  let : NormalizationMonoid Poly4_0 :=
    (UniqueFactorizationMonoid.strongNormalizationMonoid (α := Poly4_0)).toNormalizationMonoid
  let facSet : Finset Poly4_0 := (UniqueFactorizationMonoid.normalizedFactors Δ).toFinset
  have hnot_both : ∀ P : Poly4_0, Irreducible P → ¬ (embStatic6 P ∣ Q₁ ∧ embStatic6 P ∣ Q₂') := by
    intro P hP ⟨h1, h2⟩
    have hPp := UniqueFactorizationMonoid.irreducible_iff_prime.mp hP
    have hPA : P ∣ A := by
      by_contra hnot
      apply hMns P hP; rw [embStatic6_dvd_iff]; intro a b
      have hd := (embStatic6_dvd_iff P Q₁).mp h1 a b
      dsimp only [Q₁] at hd; rw [zvCoeff6_mul_static] at hd
      exact (hPp.dvd_or_dvd hd).resolve_left hnot
    have hPB : P ∣ B := by
      by_contra hnot
      apply hM₂ns P hP; rw [embStatic6_dvd_iff]; intro a b
      have hd := (embStatic6_dvd_iff P Q₂').mp h2 a b
      dsimp only [Q₂'] at hd; rw [zvCoeff6_mul_static] at hd
      exact (hPp.dvd_or_dvd hd).resolve_left hnot
    exact hcop P hP ⟨hPA, hPB⟩
  let badLam (q : Poly4_0) : Set BaseField := {c : BaseField | embStatic6 q ∣ Q₁ + c • Q₂'}
  have hbad_sub (q : Poly4_0) (hq : q ∈ facSet) : (badLam q).Subsingleton := by
    have hqirr : Irreducible q :=
      UniqueFactorizationMonoid.irreducible_of_normalized_factor q (Multiset.mem_toFinset.mp hq)
    intro c₁ hc₁ c₂ hc₂
    by_contra hne
    have hsub : embStatic6 q ∣ (c₁ - c₂) • Q₂' := by
      have hd := dvd_sub hc₁ hc₂
      have heq : Q₁ + c₁ • Q₂' - (Q₁ + c₂ • Q₂') = (c₁ - c₂) • Q₂' := by rw [sub_smul]; abel
      rwa [heq] at hd
    have hq2 : embStatic6 q ∣ Q₂' := by
      have hsc : Q₂' = (c₁ - c₂)⁻¹ • ((c₁ - c₂) • Q₂') := by rw [inv_smul_smul₀ (sub_ne_zero.mpr hne)]
      rw [hsc, Algebra.smul_def]
      exact dvd_mul_of_dvd_right hsub _
    have hq1 : embStatic6 q ∣ Q₁ := by
      have h1 : Q₁ = (Q₁ + c₁ • Q₂') - c₁ • Q₂' := by abel
      rw [h1]
      exact dvd_sub hc₁ (by rw [Algebra.smul_def]; exact dvd_mul_of_dvd_right hq2 _)
    exact hnot_both q hqirr ⟨hq1, hq2⟩
  have hbad_fin : (⋃ q ∈ (facSet : Set Poly4_0), badLam q).Finite :=
    facSet.finite_toSet.biUnion fun q hq => (hbad_sub q hq).finite
  obtain ⟨c, hc_mem⟩ := (Set.infinite_univ.sdiff hbad_fin).nonempty
  have hc : c ∉ ⋃ q ∈ (facSet : Set Poly4_0), badLam q := hc_mem.2
  let M_new : Poly6 := Q₁ + c • Q₂'
  have hMnew_ne : M_new ≠ 0 := by
    intro h0
    have h1 := congrArg (zvCoeff6 a₁ b₁) h0
    have h2 := congrArg (zvCoeff6 a₂ b₂) h0
    rw [zvCoeff6_add, zvCoeff6_smul, zvCoeff6_zero] at h1 h2
    apply hΔne; dsimp only [Δ]
    have e1 : zvCoeff6 a₁ b₁ Q₁ = -(c • zvCoeff6 a₁ b₁ Q₂') := eq_neg_of_add_eq_zero_left h1
    have e2 : zvCoeff6 a₂ b₂ Q₁ = -(c • zvCoeff6 a₂ b₂ Q₂') := eq_neg_of_add_eq_zero_left h2
    rw [e1, e2, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]; ring
  have hMnew_ns : NoStaticFactor6 M_new := by
    intro P hP hdvd
    have hP1 : P ∣ zvCoeff6 a₁ b₁ Q₁ + c • zvCoeff6 a₁ b₁ Q₂' := by
      simpa only [M_new, zvCoeff6_add, zvCoeff6_smul] using (embStatic6_dvd_iff P M_new).mp hdvd a₁ b₁
    have hP2 : P ∣ zvCoeff6 a₂ b₂ Q₁ + c • zvCoeff6 a₂ b₂ Q₂' := by
      simpa only [M_new, zvCoeff6_add, zvCoeff6_smul] using (embStatic6_dvd_iff P M_new).mp hdvd a₂ b₂
    have hPΔ : P ∣ Δ := by
      have hid : Δ = (zvCoeff6 a₁ b₁ Q₁ + c • zvCoeff6 a₁ b₁ Q₂') * zvCoeff6 a₂ b₂ Q₂' -
          (zvCoeff6 a₂ b₂ Q₁ + c • zvCoeff6 a₂ b₂ Q₂') * zvCoeff6 a₁ b₁ Q₂' := by
        dsimp only [Δ]; rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]; ring
      rw [hid]
      exact dvd_sub (dvd_mul_of_dvd_left hP1 _) (dvd_mul_of_dvd_left hP2 _)
    obtain ⟨q, hq_mem, hq_assoc⟩ :=
      UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hΔne hP hPΔ
    have hq_dvd : embStatic6 q ∣ M_new :=
      dvd_trans (embStatic6_dvd_of_dvd hq_assoc.symm.dvd) hdvd
    exact hc (Set.mem_biUnion (Multiset.mem_toFinset.mpr hq_mem) hq_dvd)
  have hQ'_eq : Q + c • Q₂ = embStatic6 G * M_new := by
    dsimp only [M_new, Q₁, Q₂']
    rw [hQeq, hQ₂eq, hSQeq, hSesceq, map_mul, map_mul, mul_add, mul_smul_comm, mul_assoc, mul_assoc]
  have hG_deg : G.totalDegree < S_Q.totalDegree := by
    have hRA : R ∣ A := by
      have hRp := UniqueFactorizationMonoid.irreducible_iff_prime.mp hR
      rw [hSQeq] at hRQ
      exact (hRp.dvd_or_dvd hRQ).resolve_left fun hRG => hResc (dvd_trans hRG ⟨B, hSesceq⟩)
    obtain ⟨A', hA'⟩ := hRA
    have hA'ne : A' ≠ 0 := fun hz => hAne (by rw [hA', hz, mul_zero])
    have h1 := totalDegree_mul_poly4_0 hGne hAne
    have h2 := totalDegree_mul_poly4_0 hR.ne_zero hA'ne
    have hRpos := totalDegree_pos_of_irreducible_poly4_0 hR
    rw [← hSQeq] at h1; rw [← hA'] at h2; omega
  exact ⟨Q + c • Q₂, U.add_mem hQU (U.smul_mem c hQ₂U), G, M_new,
    by rw [hQ'_eq]; exact mul_ne_zero ((mt (embStatic6_eq_zero_iff G).mp) hGne) hMnew_ne,
    hGne, hMnew_ns, hQ'_eq, ⟨A, hSQeq⟩, ⟨B, hSesceq⟩, hG_deg⟩

/-- **Iterated `BaseField` Static-Factor Elimination (`static_escape_of_z_closed`):**
For ANY `BaseField`-submodule `U ≤ Poly6`, any nonzero `Q₀ ∈ U`, and any predicate `Esc` on
irreducible static polynomials `Poly4_0`, if every irreducible `R ∣ Q₀` satisfying `Esc R` admits
`Q_esc ∈ U` with `mulZ6 Q_esc ∈ U` and `¬ (embStatic6 R ∣ Q_esc)`, then there exists a nonzero
`Q' ∈ U` whose static content divides `Q₀` and has NO irreducible factor satisfying `Esc`! -/
theorem static_escape_of_z_closed {U : Submodule BaseField Poly6}
    {Esc : Poly4_0 → Prop} {Q₀ : Poly6} (hQ₀U : Q₀ ∈ U) (hQ₀ne : Q₀ ≠ 0)
    (hstep : ∀ R : Poly4_0, Irreducible R → Esc R → embStatic6 R ∣ Q₀ →
      ∃ Q_esc ∈ U, mulZ6 Q_esc ∈ U ∧ ¬ (embStatic6 R ∣ Q_esc)) :
    ∃ Q' ∈ U, ∃ G : Poly4_0, ∃ M : Poly6,
      Q' ≠ 0 ∧ G ≠ 0 ∧ NoStaticFactor6 M ∧ Q' = embStatic6 G * M ∧
      (∀ R : Poly4_0, Irreducible R → R ∣ G → embStatic6 R ∣ Q₀) ∧
      (∀ R : Poly4_0, Irreducible R → Esc R → ¬ (embStatic6 R ∣ Q')) := by
  obtain ⟨S₀, M₀, hS₀ne, hM₀ns, hQ₀eq⟩ := exists_static_factorization Q₀ hQ₀ne
  have hind : ∀ n : ℕ, ∀ Q ∈ U, ∀ S : Poly4_0, ∀ M : Poly6,
      Q ≠ 0 → S ≠ 0 → NoStaticFactor6 M → Q = embStatic6 S * M →
      S.totalDegree ≤ n →
      (∀ R : Poly4_0, Irreducible R → R ∣ S → embStatic6 R ∣ Q₀) →
      ∃ Q' ∈ U, ∃ G : Poly4_0, ∃ M' : Poly6,
        Q' ≠ 0 ∧ G ≠ 0 ∧ NoStaticFactor6 M' ∧ Q' = embStatic6 G * M' ∧
        (∀ R : Poly4_0, Irreducible R → R ∣ G → embStatic6 R ∣ Q₀) ∧
        (∀ R : Poly4_0, Irreducible R → Esc R → ¬ (embStatic6 R ∣ Q')) := by
    intro n; induction n with
    | zero =>
      intro Q hQU S M hQne hSne hMns hQeq hdeg hsub
      refine ⟨Q, hQU, S, M, hQne, hSne, hMns, hQeq, hsub, ?_⟩
      intro R hR _ hdvd
      have hRp := UniqueFactorizationMonoid.irreducible_iff_prime.mp hR
      have hRS : R ∣ S := by
        by_contra hnot
        apply hMns R hR; rw [embStatic6_dvd_iff]; intro a b
        have hd := (embStatic6_dvd_iff R Q).mp hdvd a b
        rw [hQeq, zvCoeff6_mul_static] at hd
        exact (hRp.dvd_or_dvd hd).resolve_left hnot
      obtain ⟨u, hu⟩ := hRS
      have hune : u ≠ 0 := fun hz => hSne (by rw [hu, hz, mul_zero])
      have hdm := totalDegree_mul_poly4_0 hR.ne_zero hune
      have := totalDegree_pos_of_irreducible_poly4_0 hR
      rw [← hu] at hdm; omega
    | succ n ih =>
      intro Q hQU S M hQne hSne hMns hQeq hdeg hsub
      by_cases hdone : ∀ R : Poly4_0, Irreducible R → Esc R → ¬ (embStatic6 R ∣ Q)
      · exact ⟨Q, hQU, S, M, hQne, hSne, hMns, hQeq, hsub, hdone⟩
      · push Not at hdone
        obtain ⟨R, hR, hEscR, hRdvdQ⟩ := hdone
        have hRp := UniqueFactorizationMonoid.irreducible_iff_prime.mp hR
        have hRS : R ∣ S := by
          by_contra hnot
          apply hMns R hR; rw [embStatic6_dvd_iff]; intro a b
          have hd := (embStatic6_dvd_iff R Q).mp hRdvdQ a b
          rw [hQeq, zvCoeff6_mul_static] at hd
          exact (hRp.dvd_or_dvd hd).resolve_left hnot
        obtain ⟨Q_esc, hQescU, hQescZ, hRnot⟩ := hstep R hR hEscR (hsub R hR hRS)
        have hQescne : Q_esc ≠ 0 := fun hz => hRnot (hz ▸ dvd_zero _)
        obtain ⟨S_esc, M_esc, hSescne, hMescns, hQesceq⟩ := exists_static_factorization Q_esc hQescne
        have hResc : ¬ (R ∣ S_esc) := fun h => hRnot (by
          rw [hQesceq]; exact dvd_mul_of_dvd_left (embStatic6_dvd_of_dvd h) _)
        obtain ⟨Q₁, hQ₁U, G₁, M₁, hQ₁ne, hG₁ne, hM₁ns, hQ₁eq, hG₁S, _, hG₁deg⟩ :=
          exists_linear_comb_strict_static_drop hQU hQescU hQescZ hQne hQescne hSne hSescne
            hMns hMescns hQeq hQesceq hR hRS hResc
        exact ih Q₁ hQ₁U G₁ M₁ hQ₁ne hG₁ne hM₁ns hQ₁eq (by omega)
          (fun P hP hPG => hsub P hP (dvd_trans hPG hG₁S))
  exact hind S₀.totalDegree Q₀ hQ₀U S₀ M₀ hQ₀ne hS₀ne hM₀ns hQ₀eq le_rfl
    (fun R _ hRS => by rw [hQ₀eq]; exact dvd_mul_of_dvd_left (embStatic6_dvd_of_dvd hRS) _)

private lemma pderiv_smul_jets6 (t : Fin 6) (c : BaseField) (f : Jets6) :
    MvPolynomial.pderiv t (c • f) = c • MvPolynomial.pderiv t f :=
  (MvPolynomial.pderiv (R := BaseField) t).toLinearMap.map_smul c f

/-- `iterateD6` commutes with `MvPolynomial.pderiv t`. -/
lemma iterateD6_pderiv (t : Fin 6) (w : List (Fin 6)) (f : Jets6) :
    iterateD6 w (MvPolynomial.pderiv t f) = MvPolynomial.pderiv t (iterateD6 w f) := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    simp only [iterateD6]
    rw [ih, commute6 s t]

lemma iterateD6_add (w : List (Fin 6)) (f g : Jets6) :
    iterateD6 w (f + g) = iterateD6 w f + iterateD6 w g := by
  induction w with
  | nil => rfl
  | cons s w ih => simp only [iterateD6, ih, map_add]

lemma iterateD6_smul (w : List (Fin 6)) (c : BaseField) (f : Jets6) :
    iterateD6 w (c • f) = c • iterateD6 w f := by
  induction w with
  | nil => rfl
  | cons s w ih => simp only [iterateD6, ih, pderiv_smul_jets6]

/-- Universal product stability of `iterateD6`: if all derivatives of `f` of weight `≤ wordWt6 e w`
lie in an ideal `I`, then `iterateD6 w (g * f) ∈ I` for EVERY `g : Jets6`! -/
lemma iterateD6_mul_mem {I : Ideal Jets6} {e : ℕ} :
    ∀ (w : List (Fin 6)) (g f : Jets6),
      (∀ w' : List (Fin 6), wordWt6 e w' ≤ wordWt6 e w → iterateD6 w' f ∈ I) →
      iterateD6 w (g * f) ∈ I
  | [], g, f, hf => I.mul_mem_left g (hf [] le_rfl)
  | t :: w₀, g, f, hf => by
    have hstep : iterateD6 (t :: w₀) (g * f) =
        iterateD6 w₀ (MvPolynomial.pderiv t g * f) + iterateD6 w₀ (g * MvPolynomial.pderiv t f) := by
      rw [iterateD6, ← iterateD6_pderiv, MvPolynomial.pderiv_mul, iterateD6_add]
    rw [hstep]
    refine I.add_mem ?_ ?_
    · refine iterateD6_mul_mem (e := e) w₀ (MvPolynomial.pderiv t g) f fun w' hw' => hf w' ?_
      simp only [wordWt6, List.map_cons, List.sum_cons] at hw' ⊢; omega
    · refine iterateD6_mul_mem (e := e) w₀ g (MvPolynomial.pderiv t f) fun w' hw' => ?_
      rw [iterateD6_pderiv]
      exact hf (t :: w') (by simp only [wordWt6, List.map_cons, List.sum_cons] at hw' ⊢; omega)

lemma size6_zero (C : Class5) (b : ℕ) : Size6 0 C b :=
  ⟨by simp, fun j => by simpa using hasCap5_zero C⟩

lemma size6_add {f g : Poly6} {C : Class5} {b : ℕ} (hf : Size6 f C b) (hg : Size6 g C b) :
    Size6 (f + g) C b :=
  ⟨(Polynomial.natDegree_add_le f g).trans (max_le hf.1 hg.1),
   fun j => by rw [Polynomial.coeff_add]; exact hasCap5_add (hf.2 j) (hg.2 j)⟩

lemma size6_smul (c : BaseField) {f : Poly6} {C : Class5} {b : ℕ} (hf : Size6 f C b) :
    Size6 (c • f) C b := by
  have hEq : c • f = Polynomial.C (MvPolynomial.C c) * f := by
    rw [Algebra.smul_def]; rfl
  rw [hEq]
  refine ⟨(Polynomial.natDegree_C_mul_le _ _).trans hf.1, fun j => ?_⟩
  rw [Polynomial.coeff_C_mul]; exact hasCap5_C_mul c (hf.2 j)

/-- `dense6 M F A C b e m` packaged as a `BaseField`-submodule of `Poly6`. -/
def dense6Submodule {h A_fam : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A_fam M Γ) (A : Finset K) (C : Class5) (b e m : ℕ) :
    Submodule BaseField Poly6 where
  carrier := dense6 M F A C b e m
  zero_mem' := ⟨size6_zero C b, fun γ _ w _ => by
    rw [map_zero]
    have h0 : iterateD6 w (0 : Jets6) = 0 := by
      have h := iterateD6_smul w (0 : BaseField) 0
      simpa only [zero_smul] using h
    rw [h0]; exact Submodule.zero_mem _⟩
  add_mem' := fun {f g} hf hg => ⟨size6_add hf.1 hg.1, fun γ hγ w hw => by
    rw [map_add, iterateD6_add]; exact Submodule.add_mem _ (hf.2 γ hγ w hw) (hg.2 γ hγ w hw)⟩
  smul_mem' := fun c {f} hf => ⟨size6_smul c hf.1, fun γ hγ w hw => by
    rw [map_smul, iterateD6_smul, MvPolynomial.smul_eq_C_mul]
    exact Ideal.mul_mem_left _ (MvPolynomial.C c) (hf.2 γ hγ w hw)⟩

lemma mix6_add (a b : ℕ) (f g : Jets6) : mix6 a b (f + g) = mix6 a b f + mix6 a b g := by
  unfold mix6
  have hlin (t : Fin 6) (n : ℕ) (x y : Jets6) :
      (MvPolynomial.pderiv (R := BaseField) t)^[n] (x + y) =
        (MvPolynomial.pderiv (R := BaseField) t)^[n] x +
        (MvPolynomial.pderiv (R := BaseField) t)^[n] y := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, map_add]
  rw [hlin, hlin]

lemma mix6_smul (a b : ℕ) (c : BaseField) (f : Jets6) : mix6 a b (c • f) = c • mix6 a b f := by
  unfold mix6
  have hlin (t : Fin 6) (n : ℕ) (x : Jets6) :
      (MvPolynomial.pderiv (R := BaseField) t)^[n] (c • x) =
        c • (MvPolynomial.pderiv (R := BaseField) t)^[n] x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, pderiv_smul_jets6]
  rw [hlin, hlin]

lemma mix6_zero (a b : ℕ) : mix6 a b 0 = 0 := by
  have := mix6_smul a b (0 : BaseField) 0; simpa using this

/-- The `(g₀, g₁)`-window subspace of ANY `BaseField`-submodule `U ≤ Poly6`. -/
def windowSubmodule6 (U : Submodule BaseField Poly6) (g₀ g₁ : ℕ) : Submodule BaseField Poly6 where
  carrier := {Q | ∀ i ≤ g₀, ∀ j ≤ g₁, ∃ r ∈ U, pack6 BaseField r = mix6 i j (pack6 BaseField Q)}
  zero_mem' := fun _ _ _ _ => ⟨0, U.zero_mem, by rw [map_zero, mix6_zero]⟩
  add_mem' := fun {P Q} hP hQ i hi j hj => by
    obtain ⟨r₁, hr₁, h1⟩ := hP i hi j hj
    obtain ⟨r₂, hr₂, h2⟩ := hQ i hi j hj
    exact ⟨r₁ + r₂, U.add_mem hr₁ hr₂, by rw [map_add, map_add, mix6_add, h1, h2]⟩
  smul_mem' := fun c {P} hP i hi j hj => by
    obtain ⟨r, hr, h1⟩ := hP i hi j hj
    exact ⟨c • r, U.smul_mem c hr, by rw [map_smul, map_smul, mix6_smul, h1]⟩

lemma window6_of_mem_windowSubmodule6 {U : Submodule BaseField Poly6} {g₀ g₁ : ℕ} {Q : Poly6}
    (hQne : Q ≠ 0) (hQ : Q ∈ windowSubmodule6 U g₀ g₁) : Window6 (U : Set Poly6) g₀ g₁ := by
  obtain ⟨r, hr, heq⟩ := hQ 0 (Nat.zero_le _) 0 (Nat.zero_le _)
  have hQr : r = Q := (pack6 BaseField).injective (by simpa [mix6] using heq)
  exact ⟨Q, hQne, hQr ▸ hr, hQ⟩

lemma mulZ6_mem_dense6 {h A_fam : ℕ} {u del} {M : P1.ModelAt h u del} {Γ : Finset K}
    {F : P1.FamilyAt A_fam M Γ} {A : Finset K} {cap : Cap5} {A₀ b e m : ℕ} {Q : Poly6}
    (hQ : Q ∈ dense6 M F A (cap, A₀) b e m) :
    mulZ6 Q ∈ dense6 M F A (cap, A₀ + 1) b e m := by
  refine ⟨⟨(Polynomial.natDegree_C_mul_le _ _).trans hQ.1.1, fun j => ?_⟩, fun γ hγ w hw => ?_⟩
  · rw [mulZ6, Polynomial.coeff_C_mul]
    intro m' hm'
    obtain ⟨a, ha, d, hd, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm')
    have ha_eq : a = Finsupp.single (4 : Fin 5) 1 := by simpa [MvPolynomial.support_X] using ha
    subst ha_eq
    have hd' := hQ.1.2 j d hd
    simp only [Support5Cap, Set.mem_ofPred_eq, Finsupp.add_apply, Finsupp.single_apply,
      Fin.reduceEq, ite_true, ite_false, zero_add] at hd' ⊢
    omega
  · have hpack : pack6 BaseField (mulZ6 Q) = MvPolynomial.X (4 : Fin 6) * pack6 BaseField Q := by
      rw [mulZ6, map_mul, pack6_C, MvPolynomial.rename_X]; rfl
    rw [hpack]
    exact iterateD6_mul_mem (e := e) w (MvPolynomial.X 4) (pack6 BaseField Q)
      fun w' hw' => hQ.2 γ hγ w' (hw'.trans hw)

lemma mix6_mul_X4 (i j : ℕ) (f : Jets6) :
    mix6 i j (MvPolynomial.X (4 : Fin 6) * f) =
      MvPolynomial.X (4 : Fin 6) * mix6 i j f +
        (i : BaseField) • (if i = 0 then 0 else mix6 (i - 1) j f) := by
  have hX4_v : ∀ k (g : Jets6),
      (MvPolynomial.pderiv (R := BaseField) (5 : Fin 6))^[k] (MvPolynomial.X 4 * g) =
        MvPolynomial.X 4 * (MvPolynomial.pderiv (R := BaseField) (5 : Fin 6))^[k] g := by
    intro k; induction k with
    | zero => intro g; rfl
    | succ k ih =>
      intro g; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne (by decide : (4 : Fin 6) ≠ 5),
        zero_mul, zero_add]
  have hX4_z : ∀ k (g : Jets6),
      (MvPolynomial.pderiv (R := BaseField) (4 : Fin 6))^[k] (MvPolynomial.X 4 * g) =
        MvPolynomial.X 4 * (MvPolynomial.pderiv (R := BaseField) (4 : Fin 6))^[k] g +
          (k : BaseField) • (if k = 0 then 0 else (MvPolynomial.pderiv (R := BaseField) (4 : Fin 6))^[k - 1] g) := by
    intro k; induction k with
    | zero => intro g; simp
    | succ k ih =>
      intro g
      rw [Function.iterate_succ_apply', ih, map_add, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_X_self, one_mul, pderiv_smul_jets6]
      cases k with
      | zero =>
        simp only [Nat.zero_add, Nat.cast_zero, zero_smul, add_zero, Function.iterate_zero_apply,
          Function.iterate_one, one_ne_zero, ite_false, Nat.sub_self, Nat.cast_one, one_smul]
        rw [add_comm]
      | succ k =>
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, Function.iterate_succ_apply',
          Nat.cast_succ, add_smul, one_smul]
        abel
  have hlin_v : ∀ k (x y : Jets6),
      (MvPolynomial.pderiv (R := BaseField) (5 : Fin 6))^[k] (x + y) =
        (MvPolynomial.pderiv (R := BaseField) (5 : Fin 6))^[k] x +
        (MvPolynomial.pderiv (R := BaseField) (5 : Fin 6))^[k] y := by
    intro k; induction k with
    | zero => intro _ _; rfl
    | succ k ih => intro x y; rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, map_add]
  have hsm_v : ∀ k (c : BaseField) (x : Jets6),
      (MvPolynomial.pderiv (R := BaseField) (5 : Fin 6))^[k] (c • x) =
        c • (MvPolynomial.pderiv (R := BaseField) (5 : Fin 6))^[k] x := by
    intro k; induction k with
    | zero => intro _ _; rfl
    | succ k ih => intro c x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        ih, pderiv_smul_jets6]
  unfold mix6
  rw [hX4_z, hlin_v, hX4_v, hsm_v]
  congr 1
  split_ifs
  · have h0 : (MvPolynomial.pderiv (R := BaseField) (5 : Fin 6))^[j] 0 = 0 := by
      have := hsm_v j 0 0; simp only [zero_smul] at this; exact this
    rw [h0]
  · rfl

lemma mulZ6_mem_windowSubmodule6 {h A_fam : ℕ} {u del} {M : P1.ModelAt h u del} {Γ : Finset K}
    {F : P1.FamilyAt A_fam M Γ} {A : Finset K} {cap : Cap5} {A₀ b e m g₀ g₁ : ℕ} {Q : Poly6}
    (hQ : Q ∈ windowSubmodule6 (dense6Submodule M F A (cap, A₀) b e m) g₀ g₁) :
    mulZ6 Q ∈ windowSubmodule6 (dense6Submodule M F A (cap, A₀ + 1) b e m) g₀ g₁ := by
  intro i hi j hj
  obtain ⟨r, hr, hreq⟩ := hQ i hi j hj
  have hpack : pack6 BaseField (mulZ6 Q) = MvPolynomial.X (4 : Fin 6) * pack6 BaseField Q := by
    rw [mulZ6, map_mul, pack6_C, MvPolynomial.rename_X]; rfl
  rw [hpack, mix6_mul_X4]
  by_cases hi0 : i = 0
  · subst hi0; simp only [ite_true, smul_zero, add_zero]
    refine ⟨mulZ6 r, mulZ6_mem_dense6 hr, ?_⟩
    rw [mulZ6, map_mul, pack6_C, MvPolynomial.rename_X, hreq]; rfl
  · simp only [hi0, ite_false]
    obtain ⟨r', hr', hr'eq⟩ := hQ (i - 1) (by omega) j hj
    have hr'_up : r' ∈ dense6 M F A (cap, A₀ + 1) b e m :=
      ⟨⟨hr'.1.1, fun k => hasCap5_mono (c1 := (cap, A₀)) (c2 := (cap, A₀ + 1))
          ⟨⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, Nat.le_succ A₀⟩ (hr'.1.2 k)⟩,
       hr'.2⟩
    refine ⟨mulZ6 r + (i : BaseField) • r',
      (dense6Submodule M F A (cap, A₀ + 1) b e m).add_mem (mulZ6_mem_dense6 hr)
        ((dense6Submodule M F A (cap, A₀ + 1) b e m).smul_mem _ hr'_up), ?_⟩
    rw [map_add, map_smul, mulZ6, map_mul, pack6_C, MvPolynomial.rename_X, hreq, hr'eq]; rfl

end StaticElimination

/-! ### Section 2: Stage 2 Multi-Factor Leibniz `(pderivSpatial6 t)^[a]` Escape -/

section MultiFactorLeibniz

/-- Spatial partial derivative `∂/∂X_t` (`t : Fin 4`, i.e., `Y, Z, E, W`) on `Poly6`. -/
def pderivSpatial6 (t : Fin 4) (Q : Poly6) : Poly6 :=
  (pack6 BaseField).symm (MvPolynomial.pderiv (head4 t) (pack6 BaseField Q))

lemma pack6_pderivSpatial6 (t : Fin 4) (Q : Poly6) :
    pack6 BaseField (pderivSpatial6 t Q) = MvPolynomial.pderiv (head4 t) (pack6 BaseField Q) :=
  AlgEquiv.apply_symm_apply (pack6 BaseField) _

lemma pderivSpatial6_zero (t : Fin 4) : pderivSpatial6 t 0 = 0 := by
  simp [pderivSpatial6]

lemma pderivSpatial6_add (t : Fin 4) (P Q : Poly6) :
    pderivSpatial6 t (P + Q) = pderivSpatial6 t P + pderivSpatial6 t Q := by
  simp [pderivSpatial6]

lemma pderivSpatial6_smul (t : Fin 4) (c : BaseField) (Q : Poly6) :
    pderivSpatial6 t (c • Q) = c • pderivSpatial6 t Q := by
  unfold pderivSpatial6
  rw [map_smul, pderiv_smul_jets6, map_smul]

lemma pderivSpatial6_mul (t : Fin 4) (P Q : Poly6) :
    pderivSpatial6 t (P * Q) = pderivSpatial6 t P * Q + P * pderivSpatial6 t Q := by
  apply (pack6 BaseField).injective
  simp only [pack6_pderivSpatial6, map_add, map_mul, MvPolynomial.pderiv_mul]

lemma pderivSpatial6_pow (t : Fin 4) (R : Poly6) (n : ℕ) :
    pderivSpatial6 t (R ^ n) = (n : BaseField) • (R ^ (n - 1) * pderivSpatial6 t R) := by
  induction n with
  | zero => simp [pderivSpatial6]
  | succ n ih =>
    rw [pow_succ, pderivSpatial6_mul, ih]
    cases n with
    | zero => simp [pderivSpatial6]
    | succ n =>
      simp only [Nat.add_sub_cancel, Nat.cast_succ, add_smul, one_smul]
      rw [pow_succ R n, Algebra.smul_def, Algebra.smul_def]; ring

lemma pderivSpatial6_embStatic6 (t : Fin 4) (R : Poly4_0) :
    pderivSpatial6 t (embStatic6 R) = embStatic6 (MvPolynomial.pderiv t R) := by
  apply (pack6 BaseField).injective
  rw [pack6_pderivSpatial6, embStatic6_apply, embStatic6_apply, pack6_C, pack6_C]
  unfold emb45
  rw [MvPolynomial.rename_rename, MvPolynomial.rename_rename]
  have hhead : head4 t = (Fin.castSucc ∘ Fin.castSucc) t := rfl
  rw [hhead, MvPolynomial.pderiv_rename ((Fin.castSucc_injective 5).comp (Fin.castSucc_injective 4))]

/-- **Exact Leibniz Power-Modulus Identity (`pderivSpatial6_iter_mul_pow_mod`):**
For every `a : ℕ` and `R H : Poly6`,
`R ∣ (pderivSpatial6 t)^[a] (R ^ a * H) - (a! : BaseField) • ((pderivSpatial6 t R) ^ a * H)`. -/
theorem pderivSpatial6_iter_mul_pow_mod (t : Fin 4) :
    ∀ (a : ℕ) (R H : Poly6),
      R ∣ (pderivSpatial6 t)^[a] (R ^ a * H) -
        ((a.factorial : ℕ) : BaseField) • ((pderivSpatial6 t R) ^ a * H)
  | 0, R, H => by simp
  | a + 1, R, H => by
    rw [Function.iterate_succ_apply]
    have hstep : pderivSpatial6 t (R ^ (a + 1) * H) =
        R ^ a * (((a + 1 : ℕ) : BaseField) • (pderivSpatial6 t R * H) + R * pderivSpatial6 t H) := by
      rw [pderivSpatial6_mul, pderivSpatial6_pow, Nat.add_sub_cancel, Nat.cast_succ,
        pow_succ R a, Algebra.smul_def, Algebra.smul_def]
      ring
    rw [hstep]
    let H' : Poly6 := ((a + 1 : ℕ) : BaseField) • (pderivSpatial6 t R * H) + R * pderivSpatial6 t H
    have hih := pderivSpatial6_iter_mul_pow_mod t a R H'
    have hrem : ((a.factorial : ℕ) : BaseField) • ((pderivSpatial6 t R) ^ a * H') -
        (((a + 1).factorial : ℕ) : BaseField) • ((pderivSpatial6 t R) ^ (a + 1) * H) =
        R * (((a.factorial : ℕ) : BaseField) • ((pderivSpatial6 t R) ^ a * pderivSpatial6 t H)) := by
      dsimp only [H']
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ, Algebra.smul_def, Algebra.smul_def,
        Algebra.smul_def, Algebra.smul_def, map_mul]
      ring
    have heq : (pderivSpatial6 t)^[a] (R ^ a * H') -
        (((a + 1).factorial : ℕ) : BaseField) • ((pderivSpatial6 t R) ^ (a + 1) * H) =
        ((pderivSpatial6 t)^[a] (R ^ a * H') -
          ((a.factorial : ℕ) : BaseField) • ((pderivSpatial6 t R) ^ a * H')) +
        (((a.factorial : ℕ) : BaseField) • ((pderivSpatial6 t R) ^ a * H') -
          (((a + 1).factorial : ℕ) : BaseField) • ((pderivSpatial6 t R) ^ (a + 1) * H)) := by ring
    rw [heq]
    exact dvd_add hih ⟨_, hrem⟩

lemma pderiv_ne_zero_of_degreeOf {t : Fin 4} {R : Poly4_0} (h1 : 1 ≤ R.degreeOf t)
    (h2 : R.degreeOf t < p7000) : MvPolynomial.pderiv t R ≠ 0 := by
  have hne : R ≠ 0 := fun hz => by rw [hz, MvPolynomial.degreeOf_zero] at h1; omega
  have hsupp : R.support.Nonempty := MvPolynomial.support_nonempty.mpr hne
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup' hsupp (fun u : Fin 4 →₀ ℕ => u t)
  have hm_eq : m t = R.degreeOf t := by
    rw [MvPolynomial.degreeOf_eq_sup, ← Finset.sup'_eq_sup hsupp]; exact hmax.symm
  intro hz
  have hc := congrArg (fun f : Poly4_0 => f.coeff (m - Finsupp.single t 1)) hz
  simp only [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
    ← Nat.cast_succ] at hc
  have hadd : (m - Finsupp.single t 1 : Fin 4 →₀ ℕ) + Finsupp.single t 1 = m := by
    ext j; by_cases hj : j = t
    · subst hj; simp; omega
    · simp [hj]
  have hmt : ((m - Finsupp.single t 1 : Fin 4 →₀ ℕ) t).succ = R.degreeOf t := by simp; omega
  rw [hadd, hmt] at hc
  exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm)
    (natCast_ne_zero_baseField h1 h2) hc

lemma degreeOf_pderiv_lt {t : Fin 4} {R : Poly4_0} (h1 : 1 ≤ R.degreeOf t) :
    (MvPolynomial.pderiv t R).degreeOf t < R.degreeOf t := by
  rw [MvPolynomial.degreeOf_eq_sup]
  by_cases h0 : (MvPolynomial.pderiv t R).support = ∅
  · rw [h0, Finset.sup_empty, Nat.bot_eq_zero]; omega
  · rw [Finset.sup_lt_iff (by omega : 0 < R.degreeOf t)]
    intro m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
    have hne : m + Finsupp.single t 1 ∈ R.support :=
      MvPolynomial.mem_support_iff.mpr fun hz => hm (by simp [hz])
    have hle : (m + Finsupp.single t 1 : Fin 4 →₀ ℕ) t ≤ R.degreeOf t := by
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u t) hne
    simp at hle; omega

/-- **Single-Factor Leibniz Escape (`not_dvd_pderivSpatial6_iter_of_pow`):**
If `Q = embStatic6 R ^ a * H`, `R` is irreducible static with `1 ≤ R.degreeOf t < p7000`,
`a < p7000`, and `¬ (embStatic6 R ∣ H)`, then `¬ (embStatic6 R ∣ (pderivSpatial6 t)^[a] Q)`. -/
theorem not_dvd_pderivSpatial6_iter_of_pow {t : Fin 4} {R : Poly4_0} {H Q : Poly6} {a : ℕ}
    (hR : Irreducible R) (h1 : 1 ≤ R.degreeOf t) (h2 : R.degreeOf t < p7000)
    (ha : a < p7000) (hQ : Q = embStatic6 R ^ a * H) (hRH : ¬ (embStatic6 R ∣ H)) :
    ¬ (embStatic6 R ∣ (pderivSpatial6 t)^[a] Q) := by
  intro hdvd
  rw [hQ] at hdvd
  have hmod := pderivSpatial6_iter_mul_pow_mod t a (embStatic6 R) H
  have hdvd_lead : embStatic6 R ∣
      ((a.factorial : ℕ) : BaseField) • ((pderivSpatial6 t (embStatic6 R)) ^ a * H) := by
    have hsub := dvd_sub hdvd hmod
    simpa only [sub_sub_cancel] using hsub
  have hfac_ne : ((a.factorial : ℕ) : BaseField) ≠ 0 := factorial_ne_zero_baseField ha
  have hdvd_prod : embStatic6 R ∣ embStatic6 (MvPolynomial.pderiv t R ^ a) * H := by
    rw [pderivSpatial6_embStatic6, ← map_pow] at hdvd_lead
    have hsc : embStatic6 (MvPolynomial.pderiv t R ^ a) * H =
        (((a.factorial : ℕ) : BaseField))⁻¹ •
          (((a.factorial : ℕ) : BaseField) • (embStatic6 (MvPolynomial.pderiv t R ^ a) * H)) := by
      rw [inv_smul_smul₀ hfac_ne]
    rw [hsc, Algebra.smul_def]
    exact dvd_mul_of_dvd_right hdvd_lead _
  have hRp := UniqueFactorizationMonoid.irreducible_iff_prime.mp hR
  have hnot_dR : ¬ (R ∣ MvPolynomial.pderiv t R) := by
    rintro ⟨q, hq⟩
    have hdne := pderiv_ne_zero_of_degreeOf h1 h2
    have hqne : q ≠ 0 := fun hz => hdne (by rw [hq, hz, mul_zero])
    have hdeg_mul : (MvPolynomial.pderiv t R).degreeOf t = R.degreeOf t + q.degreeOf t := by
      rw [hq, MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]
      exact sup_weight_mul_field (fun u : Fin 4 →₀ ℕ => u t) (fun _ _ => by simp) hR.ne_zero hqne
    have hlt := degreeOf_pderiv_lt h1
    omega
  apply hRH
  rw [embStatic6_dvd_iff]; intro u v
  have hd := (embStatic6_dvd_iff R _).mp hdvd_prod u v
  rw [zvCoeff6_mul_static] at hd
  exact (hRp.dvd_or_dvd hd).resolve_left fun hpow => hnot_dR (hRp.dvd_of_dvd_pow hpow)

lemma coeff_pderivSpatial6 (t : Fin 4) (Q : Poly6) (j : ℕ) :
    (pderivSpatial6 t Q).coeff j = MvPolynomial.pderiv t.castSucc (Q.coeff j) := by
  induction Q using Polynomial.induction_on' with
  | add f g hf hg => rw [pderivSpatial6_add, Polynomial.coeff_add, Polynomial.coeff_add, map_add, hf, hg]
  | monomial n c =>
    have hmon : pderivSpatial6 t (Polynomial.monomial n c) =
        Polynomial.monomial n (MvPolynomial.pderiv t.castSucc c) := by
      apply (pack6 BaseField).injective
      rw [pack6_pderivSpatial6, ← Polynomial.C_mul_X_pow_eq_monomial,
        ← Polynomial.C_mul_X_pow_eq_monomial,
        map_mul (pack6 BaseField), map_pow (pack6 BaseField), pack6_C, pack6_X,
        map_mul (pack6 BaseField), map_pow (pack6 BaseField), pack6_C, pack6_X,
        MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
        MvPolynomial.pderiv_X_of_ne (show (5 : Fin 6) ≠ head4 t by fin_cases t <;> decide),
        mul_zero, mul_zero, add_zero]
      have heq : head4 t = Fin.castSucc t.castSucc := rfl
      rw [heq, MvPolynomial.pderiv_rename (Fin.castSucc_injective 5)]
    rw [hmon, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    simp only [Finsupp.single_apply]
    split_ifs <;> simp

lemma size6_pderivSpatial6 {t : Fin 4} {Q : Poly6} {C : Class5} {b : ℕ} (hQ : Size6 Q C b) :
    Size6 (pderivSpatial6 t Q) C b := by
  refine ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_, fun j => ?_⟩
  · rw [coeff_pderivSpatial6, Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ.1 hj), map_zero]
  · rw [coeff_pderivSpatial6]; exact hasCap5_pderiv (hQ.2 j) t.castSucc

lemma size6_pderivSpatial6_iter {t : Fin 4} {Q : Poly6} {C : Class5} {b : ℕ} (a : ℕ)
    (hQ : Size6 Q C b) : Size6 ((pderivSpatial6 t)^[a] Q) C b := by
  induction a with
  | zero => exact hQ
  | succ a ih => rw [Function.iterate_succ_apply']; exact size6_pderivSpatial6 ih

lemma pack6_pderivSpatial6_iter (t : Fin 4) (a : ℕ) (Q : Poly6) :
    pack6 BaseField ((pderivSpatial6 t)^[a] Q) =
      iterateD6 (List.replicate a (head4 t)) (pack6 BaseField Q) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [Function.iterate_succ_apply', pack6_pderivSpatial6, ih, List.replicate_succ, iterateD6]

/-- Shifting `dense6` order by `a * e` under `(pderivSpatial6 t)^[a]`. -/
lemma dense6_pderivSpatial6_iter {h A_fam : ℕ} {u del} {M : P1.ModelAt h u del} {Γ : Finset K}
    {F : P1.FamilyAt A_fam M Γ} {A : Finset K} {C : Class5} {b e m : ℕ} {Q : Poly6}
    (t : Fin 4) (a : ℕ) (hae : a * e ≤ m) (hQ : Q ∈ dense6 M F A C b e m) :
    (pderivSpatial6 t)^[a] Q ∈ dense6 M F A C b e (m - a * e) := by
  refine ⟨size6_pderivSpatial6_iter a hQ.1, fun γ hγ w hw => ?_⟩
  rw [pack6_pderivSpatial6_iter, ← iterateD6_append]
  have hrep : wordWt6 e (List.replicate a (head4 t)) = a * e := by
    unfold wordWt6
    rw [List.map_replicate, List.sum_replicate, smul_eq_mul]
    have hlt : (head4 t).val < 4 := t.2
    simp [stepWt6, hlt]
  exact hQ.2 γ hγ (w ++ List.replicate a (head4 t)) (by rw [wordWt6_append, hrep]; omega)

lemma windowSubmodule6_pderivSpatial6_iter {h A_fam : ℕ} {u del} {M : P1.ModelAt h u del}
    {Γ : Finset K} {F : P1.FamilyAt A_fam M Γ} {A : Finset K} {C : Class5} {b e m g₀ g₁ : ℕ}
    {Q : Poly6} (t : Fin 4) (a : ℕ) (hae : a * e ≤ m)
    (hQ : Q ∈ windowSubmodule6 (dense6Submodule M F A C b e m) g₀ g₁) :
    (pderivSpatial6 t)^[a] Q ∈ windowSubmodule6 (dense6Submodule M F A C b e (m - a * e)) g₀ g₁ := by
  intro i hi j hj
  obtain ⟨r, hr, hreq⟩ := hQ i hi j hj
  refine ⟨(pderivSpatial6 t)^[a] r, dense6_pderivSpatial6_iter t a hae hr, ?_⟩
  have hcomm : ∀ k (f : Jets6),
      iterateD6 (List.replicate k (head4 t)) (mix6 i j f) =
        mix6 i j (iterateD6 (List.replicate k (head4 t)) f) := by
    intro k; induction k with
    | zero => intro f; rfl
    | succ k ih =>
      intro f; rw [List.replicate_succ, iterateD6, iterateD6, ih, dmix6]
  rw [pack6_pderivSpatial6_iter, pack6_pderivSpatial6_iter, hreq, hcomm]

/-- **Simultaneous `BaseField` Linear Combination Avoiding a Finite Set of Irreducibles
(`exists_linear_comb_avoid_finset`):**
Given a `Finset` `S` of static irreducibles and `F : Poly4_0 → Poly6` with `R ∤ F R` for each
`R ∈ S`, there exists `lam : Poly4_0 → BaseField` such that `∑ P ∈ S, lam P • F P` avoids EVERY `R ∈ S`. -/
theorem exists_linear_comb_avoid_finset (S : Finset Poly4_0) (F : Poly4_0 → Poly6)
    (hF : ∀ R ∈ S, ¬ (embStatic6 R ∣ F R)) :
    ∃ lam : Poly4_0 → BaseField, ∀ R ∈ S, ¬ (embStatic6 R ∣ ∑ P ∈ S, lam P • F P) := by
  induction S using Finset.cons_induction with
  | empty => exact ⟨fun _ => 0, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | cons R s hRs ih =>
    obtain ⟨lam₀, hlam₀⟩ := ih fun P hP => hF P (Finset.mem_cons_of_mem hP)
    let G : Poly6 := ∑ P ∈ s, lam₀ P • F P
    let bad (P : Poly4_0) : Set BaseField := {c : BaseField | embStatic6 P ∣ G + c • F R}
    have hbad_sub : ∀ P ∈ Finset.cons R s hRs, (bad P).Subsingleton := by
      intro P hP c₁ hc₁ c₂ hc₂
      by_contra hne
      have hsub : embStatic6 P ∣ (c₁ - c₂) • F R := by
        have hd := dvd_sub hc₁ hc₂
        have heq : G + c₁ • F R - (G + c₂ • F R) = (c₁ - c₂) • F R := by rw [sub_smul]; abel
        rwa [heq] at hd
      have hPR : embStatic6 P ∣ F R := by
        have hsc : F R = (c₁ - c₂)⁻¹ • ((c₁ - c₂) • F R) := by rw [inv_smul_smul₀ (sub_ne_zero.mpr hne)]
        rw [hsc, Algebra.smul_def]; exact dvd_mul_of_dvd_right hsub _
      rcases Finset.mem_cons.mp hP with rfl | hPs
      · exact hF P (Finset.mem_cons_self _ _) hPR
      · have hPG : embStatic6 P ∣ G := by
          have heq : G = (G + c₁ • F R) - c₁ • F R := by abel
          rw [heq]; exact dvd_sub hc₁ (by rw [Algebra.smul_def]; exact dvd_mul_of_dvd_right hPR _)
        exact hlam₀ P hPs hPG
    have hbad_fin : (⋃ P ∈ (Finset.cons R s hRs : Set Poly4_0), bad P).Finite :=
      (Finset.cons R s hRs).finite_toSet.biUnion fun P hP => (hbad_sub P hP).finite
    obtain ⟨c, hc_mem⟩ := (Set.infinite_univ.sdiff hbad_fin).nonempty
    have hc : c ∉ ⋃ P ∈ (Finset.cons R s hRs : Set Poly4_0), bad P := hc_mem.2
    refine ⟨fun P => if P = R then c else lam₀ P, fun P hP hdvd => ?_⟩
    have hsum_eq : (∑ Q ∈ Finset.cons R s hRs, (if Q = R then c else lam₀ Q) • F Q) =
        G + c • F R := by
      rw [Finset.sum_cons, ite_eq_left rfl, add_comm]
      congr 1; refine Finset.sum_congr rfl fun Q hQ => ?_
      rw [ite_eq_right (fun (heq : Q = R) => hRs (heq ▸ hQ))]
    rw [hsum_eq] at hdvd
    exact hc (Set.mem_biUnion hP hdvd)

/-- **Stage 2 Multi-Factor Leibniz Escape (`leibniz_escape_multi`):**
Given `Q ∈ windowSubmodule6 (dense6Submodule M F A C b e m) g₀ g₁` and a finite set `S` of
distinct static irreducibles where for each `R ∈ S`, `Q = embStatic6 R ^ (a R) * H_R` with
`R ∤ H_R`, `1 ≤ R.degreeOf (t R) < p7000`, `a R < p7000`, and `(S.sup a) * e ≤ m`, produces
`Q_leib` avoiding EVERY `R ∈ S` in `windowSubmodule6 (dense6Submodule M F A C b e (m - S.sup a * e)) g₀ g₁`! -/
theorem leibniz_escape_multi {h A_fam : ℕ} {u del} {M : P1.ModelAt h u del} {Γ : Finset K}
    {F : P1.FamilyAt A_fam M Γ} {A : Finset K} {C : Class5} {b e m g₀ g₁ : ℕ}
    {Q : Poly6} (hQ : Q ∈ windowSubmodule6 (dense6Submodule M F A C b e m) g₀ g₁)
    (S : Finset Poly4_0) (t : Poly4_0 → Fin 4) (a : Poly4_0 → ℕ)
    (hS : ∀ R ∈ S, Irreducible R ∧ 1 ≤ R.degreeOf (t R) ∧ R.degreeOf (t R) < p7000 ∧
      a R < p7000 ∧ ∃ H : Poly6, Q = embStatic6 R ^ (a R) * H ∧ ¬ (embStatic6 R ∣ H))
    (hm : S.sup a * e ≤ m) :
    ∃ Q_leib ∈ windowSubmodule6 (dense6Submodule M F A C b e (m - S.sup a * e)) g₀ g₁,
      ∀ R ∈ S, ¬ (embStatic6 R ∣ Q_leib) := by
  let U_out := windowSubmodule6 (dense6Submodule M F A C b e (m - S.sup a * e)) g₀ g₁
  have hF_mem : ∀ R ∈ S, (pderivSpatial6 (t R))^[a R] Q ∈ U_out := fun R hR => by
    have ha_le : a R ≤ S.sup a := Finset.le_sup hR
    have hae : a R * e ≤ m := (Nat.mul_le_mul_right e ha_le).trans hm
    have hmem := windowSubmodule6_pderivSpatial6_iter (t R) (a R) hae hQ
    intro i hi j hj
    obtain ⟨r, hr, hreq⟩ := hmem i hi j hj
    refine ⟨r, ⟨hr.1, fun γ hγ w hw => hr.2 γ hγ w (hw.trans (Nat.sub_le_sub_left (Nat.mul_le_mul_right e ha_le) m))⟩, hreq⟩
  have hF_avoid : ∀ R ∈ S, ¬ (embStatic6 R ∣ (pderivSpatial6 (t R))^[a R] Q) := fun R hR => by
    obtain ⟨hRirr, h1, h2, ha, H, hQeq, hRH⟩ := hS R hR
    exact not_dvd_pderivSpatial6_iter_of_pow hRirr h1 h2 ha hQeq hRH
  obtain ⟨lam, hlam⟩ := exists_linear_comb_avoid_finset S (fun R => (pderivSpatial6 (t R))^[a R] Q) hF_avoid
  refine ⟨∑ R ∈ S, lam R • (pderivSpatial6 (t R))^[a R] Q, ?_, hlam⟩
  exact U_out.sum_mem fun R hR => U_out.smul_mem (lam R) (hF_mem R hR)

/-- **Zero-Cumulative-Loss Low-Multiplicity Static Elimination (`leibniz_elim_low_mult`):**
Given a nonzero `Q₀ ∈ windowSubmodule6 (dense6Submodule M F A (cap, A₀) b e m) g₀ g₁` with
`cap.1 < p7000`, `a_cut < p7000`, and `a_cut * e ≤ m`, eliminates EVERY irreducible static factor
`R ∣ Q₀` of multiplicity `≤ a_cut` inside
`windowSubmodule6 (dense6Submodule M F A (cap, A₀ + 1) b e (m - a_cut * e)) g₀ g₁`
while losing ONLY `a_cut * e` ONCE and introducing ZERO new static factors! -/
theorem leibniz_elim_low_mult {h A_fam : ℕ} {u del} {M : P1.ModelAt h u del} {Γ : Finset K}
    {F : P1.FamilyAt A_fam M Γ} {A : Finset K} {cap : Cap5} {A₀ b e m g₀ g₁ a_cut : ℕ}
    {Q₀ : Poly6} (hQ₀ne : Q₀ ≠ 0)
    (hQ₀ : Q₀ ∈ windowSubmodule6 (dense6Submodule M F A (cap, A₀) b e m) g₀ g₁)
    (hB_lt : cap.1 < p7000) (ha_lt : a_cut < p7000) (hm : a_cut * e ≤ m) :
    ∃ Q' ∈ windowSubmodule6 (dense6Submodule M F A (cap, A₀ + 1) b e (m - a_cut * e)) g₀ g₁,
      ∃ G : Poly4_0, ∃ M_mov : Poly6,
        Q' ≠ 0 ∧ G ≠ 0 ∧ NoStaticFactor6 M_mov ∧ Q' = embStatic6 G * M_mov ∧
        (∀ R : Poly4_0, Irreducible R → R ∣ G → embStatic6 R ^ (a_cut + 1) ∣ Q₀) := by
  let U_lo := windowSubmodule6 (dense6Submodule M F A (cap, A₀) b e (m - a_cut * e)) g₀ g₁
  let U_hi := windowSubmodule6 (dense6Submodule M F A (cap, A₀ + 1) b e (m - a_cut * e)) g₀ g₁
  have hlift : ∀ P ∈ U_lo, P ∈ U_hi := fun P hP i hi j hj => by
    obtain ⟨r, hr, hreq⟩ := hP i hi j hj
    exact ⟨r, ⟨⟨hr.1.1, fun k => hasCap5_mono (c1 := (cap, A₀)) (c2 := (cap, A₀ + 1))
        ⟨⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, Nat.le_succ A₀⟩ (hr.1.2 k)⟩,
      hr.2⟩, hreq⟩
  have hQ₀_lo : Q₀ ∈ U_lo := fun i hi j hj => by
    obtain ⟨r, hr, hreq⟩ := hQ₀ i hi j hj
    exact ⟨r, ⟨hr.1, fun γ hγ w hw => hr.2 γ hγ w (hw.trans (Nat.sub_le m _))⟩, hreq⟩
  have hQ₀_size : Size6 Q₀ (cap, A₀) b := by
    obtain ⟨r, hr, hreq⟩ := hQ₀ 0 (Nat.zero_le _) 0 (Nat.zero_le _)
    have : r = Q₀ := (pack6 BaseField).injective (by simpa [mix6] using hreq)
    exact this ▸ hr.1
  let Esc : Poly4_0 → Prop := fun R => ¬ (embStatic6 R ^ (a_cut + 1) ∣ Q₀)
  have hstep : ∀ R : Poly4_0, Irreducible R → Esc R → embStatic6 R ∣ Q₀ →
      ∃ Q_esc ∈ U_hi, mulZ6 Q_esc ∈ U_hi ∧ ¬ (embStatic6 R ∣ Q_esc) := by
    intro R hR hEsc hRdvd
    have hmult : ∃ a ≤ a_cut, ∃ H : Poly6, Q₀ = embStatic6 R ^ a * H ∧ ¬ (embStatic6 R ∣ H) := by
      have hex : ∃ k ≤ a_cut, ¬ (embStatic6 R ^ (k + 1) ∣ Q₀) := ⟨a_cut, le_rfl, hEsc⟩
      let k := Nat.find hex
      have hk_spec : k ≤ a_cut ∧ ¬ (embStatic6 R ^ (k + 1) ∣ Q₀) := Nat.find_spec hex
      have hk_dvd : embStatic6 R ^ k ∣ Q₀ := by
        cases hkeq : k with
        | zero => simp
        | succ k' =>
          have hlt : k' < k := by omega
          by_contra hnot
          exact (Nat.find_min hex hlt) ⟨by omega, hnot⟩
      obtain ⟨H, hH⟩ := hk_dvd
      refine ⟨k, hk_spec.1, H, hH, fun ⟨H', hH'⟩ => hk_spec.2 ⟨H', ?_⟩⟩
      rw [hH, hH', pow_succ]; ring
    obtain ⟨a, ha_le, H, hH_eq, hRH⟩ := hmult
    have hRpos := totalDegree_pos_of_irreducible_poly4_0 hR
    have ht_ex : ∃ t : Fin 4, 1 ≤ R.degreeOf t := by
      by_contra h0; push Not at h0
      have hdeg0 : R.totalDegree = 0 := by
        change R.support.sup (fun u : Fin 4 →₀ ℕ => u.sum fun _ e => e) = 0
        apply Nat.eq_zero_of_le_zero
        refine Finset.sup_le fun u hu => ?_
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four]
        have hu_le (j : Fin 4) : u j = 0 := by
          have hj := h0 j
          have hle : u j ≤ R.degreeOf j := by
            rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun v : Fin 4 →₀ ℕ => v j) hu
          omega
        simp [hu_le]
      omega
    obtain ⟨t, ht1⟩ := ht_ex
    have ht2 : R.degreeOf t < p7000 := by
      have hQ₀_nz : ∃ u v, zvCoeff6 u v Q₀ ≠ 0 := by
        by_contra h; push Not at h
        exact hQ₀ne (zvCoeff6_ext fun u v => by rw [h u v, zvCoeff6_zero])
      obtain ⟨u, v, huv⟩ := hQ₀_nz
      have hR_le_cap : R.totalDegree ≤ cap.1 := by
        obtain ⟨q, hq⟩ := (embStatic6_dvd_iff R Q₀).mp hRdvd u v
        have hqne : q ≠ 0 := fun hz => huv (by rw [hq, hz, mul_zero])
        have hdm := totalDegree_mul_poly4_0 hR.ne_zero hqne
        have hzv_le : (zvCoeff6 u v Q₀).totalDegree ≤ cap.1 := by
          change (zvCoeff6 u v Q₀).support.sup (fun d : Fin 4 →₀ ℕ => d.sum fun _ e => e) ≤ cap.1
          refine Finset.sup_le fun d hd => ?_
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four]
          let e5 : Fin 5 →₀ ℕ := Finsupp.mapDomain Fin.castSucc d + Finsupp.single (4 : Fin 5) u
          have he5_vals : e5 0 = d 0 ∧ e5 1 = d 1 ∧ e5 2 = d 2 ∧ e5 3 = d 3 ∧ e5 4 = u := by
            dsimp only [e5]
            have hcast (i : Fin 4) : Finsupp.mapDomain Fin.castSucc d i.castSucc = d i := by
              rw [Finsupp.mapDomain_apply, Finsupp.sum]
              simp only [Finsupp.single_apply]
              by_cases hi : i ∈ d.support
              · rw [Finset.sum_eq_single i
                  (fun a _ hne => by
                    split_ifs with h
                    · exact (hne (Fin.castSucc_injective 4 h)).elim
                    · rfl)
                  (fun h => (h hi).elim), ite_eq_left rfl]
              · rw [Finset.sum_eq_zero (fun a ha => by
                  split_ifs with h
                  · have hai := Fin.castSucc_injective 4 h
                    subst hai
                    exact (hi ha).elim
                  · rfl),
                  Finsupp.notMem_support_iff.mp hi]
            have h0 : Finsupp.mapDomain Fin.castSucc d (0 : Fin 5) = d 0 := hcast 0
            have h1 : Finsupp.mapDomain Fin.castSucc d (1 : Fin 5) = d 1 := hcast 1
            have h2 : Finsupp.mapDomain Fin.castSucc d (2 : Fin 5) = d 2 := hcast 2
            have h3 : Finsupp.mapDomain Fin.castSucc d (3 : Fin 5) = d 3 := hcast 3
            have h4 : Finsupp.mapDomain Fin.castSucc d (4 : Fin 5) = 0 := by
              change Finsupp.mapDomain Fin.castSucc d (Fin.last 4) = 0
              rw [Finsupp.mapDomain_of_notMem_range]
              rintro ⟨j, hj⟩; exact Fin.castSucc_ne_last j hj
            simp [h0, h1, h2, h3, h4]
          have hmem5 : e5 ∈ (Q₀.coeff v).support := by
            rw [MvPolynomial.mem_support_iff]
            have hcoeff_eq : (Q₀.coeff v).coeff e5 = (zvCoeff6 u v Q₀).coeff d := by
              unfold zvCoeff6
              have hinv : Q₀.coeff v = poly5EquivPolyZ.symm (poly5EquivPolyZ (Q₀.coeff v)) :=
                (AlgEquiv.symm_apply_apply _ _).symm
              set Pz := poly5EquivPolyZ (Q₀.coeff v)
              conv_lhs => rw [hinv, Pz.as_sum_range_C_mul_X_pow]
              rw [map_sum, MvPolynomial.coeff_sum]
              have hterm : ∀ k ∈ Finset.range (Pz.natDegree + 1),
                  (poly5EquivPolyZ.symm (Polynomial.C (Pz.coeff k) * Polynomial.X ^ k)).coeff e5 =
                  if k = u then (Pz.coeff k).coeff d else 0 := by
                intro k _
                have hev : poly5EquivPolyZ.symm (Polynomial.C (Pz.coeff k) * Polynomial.X ^ k) =
                    emb45 (Pz.coeff k) * MvPolynomial.X (4 : Fin 5) ^ k := by
                  rw [map_mul, map_pow, poly5EquivPolyZ_symm_C, poly5EquivPolyZ_symm_X]
                rw [hev, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial']
                by_cases hku : k = u
                · subst hku
                  have hle : Finsupp.single (4 : Fin 5) k ≤ e5 := by
                    intro j; by_cases hj : j = 4
                    · subst hj; simp [he5_vals.2.2.2.2]
                    · simp [hj]
                  rw [ite_eq_left hle, ite_eq_left rfl, mul_one]
                  have hsub : e5 - Finsupp.single (4 : Fin 5) k = Finsupp.mapDomain Fin.castSucc d := by
                    dsimp only [e5]; exact add_tsub_cancel_right _ _
                  rw [hsub]; unfold emb45
                  exact MvPolynomial.coeff_rename_mapDomain _ (Fin.castSucc_injective 4) _ _
                · rw [ite_eq_right hku]
                  split_ifs with hle
                  · rw [mul_one]
                    have hklt : k < u := by
                      have h4 := hle 4; simp [he5_vals.2.2.2.2] at h4; omega
                    by_contra hnz'
                    have hmem := MvPolynomial.mem_support_iff.mpr hnz'
                    unfold emb45 at hmem
                    rw [MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 4),
                      Finset.mem_image] at hmem
                    obtain ⟨d', _, hd'eq⟩ := hmem
                    have h40 : (e5 - Finsupp.single (4 : Fin 5) k) (Fin.last 4) = 0 := by
                      rw [← hd'eq, Finsupp.mapDomain_of_notMem_range]
                      rintro ⟨j, hj⟩; exact Fin.castSucc_ne_last j hj
                    have h4pos : (e5 - Finsupp.single (4 : Fin 5) k) (4 : Fin 5) = u - k := by
                      simp [he5_vals.2.2.2.2]
                    change (e5 - Finsupp.single (4 : Fin 5) k) (4 : Fin 5) = 0 at h40
                    omega
                  · rfl
              rw [Finset.sum_congr rfl hterm]
              by_cases hu_lt : u < Pz.natDegree + 1
              · rw [Finset.sum_eq_single u (fun k _ hne => ite_eq_right hne)
                  (fun h => (h (Finset.mem_range.mpr hu_lt)).elim), ite_eq_left rfl]
              · rw [Finset.sum_eq_zero (fun k hk => ite_eq_right (fun (h : k = u) => hu_lt (h ▸ Finset.mem_range.mp hk))),
                  Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), AddMonoidAlgebra.coeff_zero,
                  Finsupp.zero_apply]
            rw [hcoeff_eq]; exact MvPolynomial.mem_support_iff.mp hd
          have hc5 := (hQ₀_size.2 v _ hmem5).2.1
          rw [he5_vals.1, he5_vals.2.1, he5_vals.2.2.1, he5_vals.2.2.2.1] at hc5
          exact hc5
        rw [← hq] at hdm; omega
      have hdeg_le : R.degreeOf t ≤ R.totalDegree := by
        rw [MvPolynomial.degreeOf_eq_sup]
        refine Finset.sup_le fun d hd => ?_
        have h1 : d t ≤ d.sum (fun _ e => e) := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four]
          rcases t with ⟨tv, htv⟩
          match tv, htv with
          | 0, _ => change d 0 ≤ _; omega
          | 1, _ => change d 1 ≤ _; omega
          | 2, _ => change d 2 ≤ _; omega
          | 3, _ => change d 3 ≤ _; omega
        exact h1.trans (Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u.sum fun _ e => e) hd)
      omega
    have hQesc_lo : (pderivSpatial6 t)^[a] Q₀ ∈ U_lo := by
      have hae : a * e ≤ m := (Nat.mul_le_mul_right e ha_le).trans hm
      have hmem := windowSubmodule6_pderivSpatial6_iter t a hae hQ₀
      intro i hi j hj
      obtain ⟨r, hr, hreq⟩ := hmem i hi j hj
      exact ⟨r, ⟨hr.1, fun γ hγ w hw => hr.2 γ hγ w (hw.trans (Nat.sub_le_sub_left (Nat.mul_le_mul_right e ha_le) m))⟩, hreq⟩
    exact ⟨(pderivSpatial6 t)^[a] Q₀, hlift _ hQesc_lo, mulZ6_mem_windowSubmodule6 hQesc_lo,
      not_dvd_pderivSpatial6_iter_of_pow hR ht1 ht2 (by omega) hH_eq hRH⟩
  obtain ⟨Q', hQ'U, G, M_mov, hQ'ne, hGne, hMns, hQ'eq, hGsub, hNoEsc⟩ :=
    static_escape_of_z_closed (Esc := Esc) (hlift _ hQ₀_lo) hQ₀ne hstep
  refine ⟨Q', hQ'U, G, M_mov, hQ'ne, hGne, hMns, hQ'eq, fun R hR hRG => ?_⟩
  by_contra hnot
  exact hNoEsc R hR hnot (by rw [hQ'eq]; exact dvd_mul_of_dvd_left (embStatic6_dvd_of_dvd hRG) _)

end MultiFactorLeibniz

end

end Koala7065.QuadStage1Elim

import ProximityPrize.SubmissionLower.QuadSupportBase7065

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

/-!
# Order-3 `A^3` Differential-Invariant Char-`p` Trajectory Theorem (`QuadSupportTraj7065.lean`)

Proves the unified `A^3` char-`p` differential-invariant trajectory theorem
`invariant_trajectory_char_p_A3` on `Poly4` for `flowA3 a Fp`-invariant primes `I0` of dimension
`r in {1, 2}` containing `X 3` with `a ∉ I0`, `prolong3 a Fp (k + 1) ∈ I0`, and
`R = emb4to5 a * W - emb4to5 Fp` satisfying `TrueWeightLT5 R k p7000`, together with the public
ideal-cut helpers `natDegree_cut_le_pred4` and `exists_scalar_avoiding_primes4`.
-/

namespace Koala7065.QuadSupport

open Polynomial MvPolynomial Finset
open K1 (I K node)
open K1_14 (L liftPoly)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 jetPoint)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (n7000 b7000 IsZFree isZFree_zero isZFree_C isZFree_add isZFree_mul
  staticJetPoint polyJetPoint dX dX_mk dX_algebraMap dX_C pderivX pderivX_C pderivX_X pderivX_add pderivX_mul)
open Koala7000.StaticSurface (localization_away_surjective coeffPoint jetCoeffAlgHom satBy embedL4)
open Koala7065.QuadJetBase (Poly5s IsZFree5 emb4to5 polyJetPoint5 staticJetPoint5 six_mul_hasse3)
open Koala7065.GraphSurface2InA4 (embedL5 TrueWeightLT5)
open scoped Polynomial BigOperators

noncomputable section

local instance instCommRingPoly4SupportTraj : CommRing Poly4 := inferInstance
local instance instCommRingPoly5sSupportTraj : CommRing Poly5s := inferInstance

/-! ### Section 1: Polymorphic Fraction-Field Derivation and Taylor Helpers -/

private def mkQuotAlgHomA3 {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (I : Ideal S) [I.IsPrime] : S →+* FractionRing (S ⧸ I) :=
  letI : IsDomain (S ⧸ I) := Ideal.Quotient.isDomain I
  (algebraMap (S ⧸ I) (FractionRing (S ⧸ I))).comp (Ideal.Quotient.mk I)

private def fracLiftQuotA3 {R S : Type*} [CommRing R] [Field S]
    (P : Ideal R) [P.IsPrime] (f : R →+* S) (hf : ∀ x ∈ P, f x = 0)
    (hinj : ∀ x, f x = 0 → x ∈ P) : FractionRing (R ⧸ P) →+* S :=
  letI : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
  IsFractionRing.lift (g := Ideal.Quotient.lift P f hf) fun a b hab => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [Ideal.Quotient.eq]; exact hinj (x - y) (by rw [map_sub, sub_eq_zero]; exact hab)

private lemma fracLiftQuotA3_mk {R S : Type*} [CommRing R] [Field S]
    (P : Ideal R) [P.IsPrime] (f : R →+* S) (hf : ∀ x ∈ P, f x = 0)
    (hinj : ∀ x, f x = 0 → x ∈ P) (x : R) :
    fracLiftQuotA3 P f hf hinj (algebraMap (R ⧸ P) (FractionRing (R ⧸ P)) (Ideal.Quotient.mk P x)) = f x := by
  let _ : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
  exact IsFractionRing.lift_algebraMap _ (Ideal.Quotient.mk P x)

private lemma fracQuotA3_localization_mk {R : Type*} [CommRing R] (P : Ideal R) [P.IsPrime]
    (a : R ⧸ P) (b : nonZeroDivisors (R ⧸ P)) :
    letI : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
    Localization.mk a b =
      algebraMap (R ⧸ P) (FractionRing (R ⧸ P)) a *
        (algebraMap (R ⧸ P) (FractionRing (R ⧸ P)) b.1)⁻¹ := by
  let _ : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
  have hb : algebraMap (R ⧸ P) (FractionRing (R ⧸ P)) b.1 ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (R ⧸ P) (FractionRing (R ⧸ P)))).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp b.2)
  rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one]
  congr 1; apply mul_left_cancel₀ hb
  rw [mul_inv_cancel₀ hb, ← map_one (algebraMap (R ⧸ P) (FractionRing (R ⧸ P)))]
  exact IsLocalization.mk'_spec' (FractionRing (R ⧸ P)) (1 : R ⧸ P) b

private lemma trdeg_eq_of_fracLiftQuotA3.{u} {L0 B σ KT : Type u}
    [Field L0] [CommRing B] [Field KT] [Algebra L0 B] [Algebra L0 KT]
    (P : Ideal (MvPolynomial σ B)) [P.IsPrime]
    (f : MvPolynomial σ B →+* KT) (hf : ∀ x ∈ P, f x = 0) (hinj : ∀ x, f x = 0 → x ∈ P)
    (hsurj : Function.Surjective (fracLiftQuotA3 P f hf hinj))
    (hcomm : ∀ a : L0, f (MvPolynomial.C (algebraMap L0 B a)) = algebraMap L0 KT a) :
    Algebra.trdeg L0 (FractionRing (MvPolynomial σ B ⧸ P)) = Algebra.trdeg L0 KT := by
  let _ : IsDomain (MvPolynomial σ B ⧸ P) := Ideal.Quotient.isDomain P
  exact (AlgEquiv.ofBijective
    { toRingHom := fracLiftQuotA3 P f hf hinj
      commutes' := fun a => by
        rw [IsScalarTower.algebraMap_apply L0 B (FractionRing (MvPolynomial σ B ⧸ P)),
          IsScalarTower.algebraMap_apply B (MvPolynomial σ B ⧸ P) (FractionRing (MvPolynomial σ B ⧸ P))]
        change fracLiftQuotA3 P f hf hinj (algebraMap (MvPolynomial σ B ⧸ P) _
          (Ideal.Quotient.mk P (MvPolynomial.C (algebraMap L0 B a)))) = _
        rw [fracLiftQuotA3_mk, hcomm a] }
    ⟨RingHom.injective _, hsurj⟩).trdeg_eq

private def derivFracA3 {R : Type*} [CommRing R] [IsDomain R]
    (δR : R → FractionRing R)
    (_hadd : ∀ a b, δR (a + b) = δR a + δR b)
    (hmul : ∀ a b, δR (a * b) = algebraMap R (FractionRing R) a * δR b + algebraMap R (FractionRing R) b * δR a)
    (x : FractionRing R) : FractionRing R :=
  Localization.liftOn x
    (fun (a : R) (b : nonZeroDivisors R) =>
      (algebraMap R (FractionRing R) b.1 * δR a - algebraMap R (FractionRing R) a * δR b.1) *
        (algebraMap R (FractionRing R) b.1 * algebraMap R (FractionRing R) b.1)⁻¹)
    (fun {a1 a2 b1 b2} heq => by
      rw [Localization.r_iff_exists] at heq
      obtain ⟨c, hc⟩ := heq
      have hne_c : c.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp c.2
      have hcross : b2.1 * a1 = b1.1 * a2 := mul_left_cancel₀ hne_c (by linear_combination hc)
      have hb1 : algebraMap R (FractionRing R) b1.1 ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr (mem_nonZeroDivisors_iff_ne_zero.mp b1.2)
      have hb2 : algebraMap R (FractionRing R) b2.1 ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr (mem_nonZeroDivisors_iff_ne_zero.mp b2.2)
      have hder := congrArg δR hcross
      rw [hmul, hmul] at hder
      have hcrossF : algebraMap R (FractionRing R) b2.1 * algebraMap R (FractionRing R) a1 =
          algebraMap R (FractionRing R) b1.1 * algebraMap R (FractionRing R) a2 := by
        rw [← map_mul, ← map_mul, hcross]
      have hden1 : algebraMap R (FractionRing R) b1.1 * algebraMap R (FractionRing R) b1.1 ≠ 0 := mul_ne_zero hb1 hb1
      have hden2 : algebraMap R (FractionRing R) b2.1 * algebraMap R (FractionRing R) b2.1 ≠ 0 := mul_ne_zero hb2 hb2
      apply mul_right_cancel₀ hden1; apply mul_right_cancel₀ hden2
      have h1 := inv_mul_cancel_right₀ hden1 (algebraMap R (FractionRing R) b1.1 * δR a1 - algebraMap R (FractionRing R) a1 * δR b1.1)
      have h2 := inv_mul_cancel_right₀ hden2 (algebraMap R (FractionRing R) b2.1 * δR a2 - algebraMap R (FractionRing R) a2 * δR b2.1)
      calc (algebraMap R (FractionRing R) b1.1 * δR a1 - algebraMap R (FractionRing R) a1 * δR b1.1) *
              (algebraMap R (FractionRing R) b1.1 * algebraMap R (FractionRing R) b1.1)⁻¹ *
              (algebraMap R (FractionRing R) b1.1 * algebraMap R (FractionRing R) b1.1) *
              (algebraMap R (FractionRing R) b2.1 * algebraMap R (FractionRing R) b2.1)
          = (algebraMap R (FractionRing R) b1.1 * δR a1 - algebraMap R (FractionRing R) a1 * δR b1.1) *
              (algebraMap R (FractionRing R) b2.1 * algebraMap R (FractionRing R) b2.1) := by rw [h1]
        _ = (algebraMap R (FractionRing R) b2.1 * δR a2 - algebraMap R (FractionRing R) a2 * δR b2.1) *
              (algebraMap R (FractionRing R) b1.1 * algebraMap R (FractionRing R) b1.1) := by
            linear_combination
              algebraMap R (FractionRing R) b1.1 * algebraMap R (FractionRing R) b2.1 * hder +
              (-δR b2.1 * algebraMap R (FractionRing R) b1.1 - δR b1.1 * algebraMap R (FractionRing R) b2.1) * hcrossF
        _ = _ := by rw [mul_right_comm _ (algebraMap R (FractionRing R) b1.1 * _), h2])

private lemma derivFracA3_mk {R : Type*} [CommRing R] [IsDomain R] (δR : R → FractionRing R)
    (hadd : ∀ a b, δR (a + b) = δR a + δR b)
    (hmul : ∀ a b, δR (a * b) = algebraMap R (FractionRing R) a * δR b + algebraMap R (FractionRing R) b * δR a)
    (a : R) (b : nonZeroDivisors R) :
    derivFracA3 δR hadd hmul (Localization.mk a b) =
      (algebraMap R (FractionRing R) b.1 * δR a - algebraMap R (FractionRing R) a * δR b.1) *
        (algebraMap R (FractionRing R) b.1 * algebraMap R (FractionRing R) b.1)⁻¹ :=
  rfl

private lemma derivFracA3_one_R {R : Type*} [CommRing R] [IsDomain R] (δR : R → FractionRing R)
    (hmul : ∀ a b, δR (a * b) = algebraMap R (FractionRing R) a * δR b + algebraMap R (FractionRing R) b * δR a) :
    δR 1 = 0 := by
  have h := hmul 1 1; simp only [mul_one, map_one, one_mul] at h
  exact (add_left_cancel (show δR 1 + 0 = δR 1 + δR 1 by rw [add_zero]; exact h)).symm

private lemma derivFracA3_algebraMap {R : Type*} [CommRing R] [IsDomain R] (δR : R → FractionRing R)
    (hadd : ∀ a b, δR (a + b) = δR a + δR b)
    (hmul : ∀ a b, δR (a * b) = algebraMap R (FractionRing R) a * δR b + algebraMap R (FractionRing R) b * δR a) (a : R) :
    derivFracA3 δR hadd hmul (algebraMap R (FractionRing R) a) = δR a := by
  change derivFracA3 δR hadd hmul (Localization.mk a 1) = δR a
  rw [derivFracA3_mk, Submonoid.coe_one, map_one, derivFracA3_one_R δR hmul]; simp

private lemma derivFracA3_add {R : Type*} [CommRing R] [IsDomain R] (δR : R → FractionRing R)
    (hadd : ∀ a b, δR (a + b) = δR a + δR b)
    (hmul : ∀ a b, δR (a * b) = algebraMap R (FractionRing R) a * δR b + algebraMap R (FractionRing R) b * δR a)
    (x y : FractionRing R) :
    derivFracA3 δR hadd hmul (x + y) = derivFracA3 δR hadd hmul x + derivFracA3 δR hadd hmul y := by
  refine Localization.induction_on₂ x y fun ⟨a1, b1⟩ ⟨a2, b2⟩ => ?_
  rw [Localization.add_mk, derivFracA3_mk, derivFracA3_mk, derivFracA3_mk]
  dsimp only
  have hb1 : algebraMap R (FractionRing R) b1.1 ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr (mem_nonZeroDivisors_iff_ne_zero.mp b1.2)
  have hb2 : algebraMap R (FractionRing R) b2.1 ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr (mem_nonZeroDivisors_iff_ne_zero.mp b2.2)
  simp only [Submonoid.coe_mul, map_mul, map_add]; rw [hadd, hmul, hmul, hmul]; field_simp [hb1, hb2]; ring

private lemma derivFracA3_mul {R : Type*} [CommRing R] [IsDomain R] (δR : R → FractionRing R)
    (hadd : ∀ a b, δR (a + b) = δR a + δR b)
    (hmul : ∀ a b, δR (a * b) = algebraMap R (FractionRing R) a * δR b + algebraMap R (FractionRing R) b * δR a)
    (x y : FractionRing R) :
    derivFracA3 δR hadd hmul (x * y) = x * derivFracA3 δR hadd hmul y + y * derivFracA3 δR hadd hmul x := by
  refine Localization.induction_on₂ x y fun ⟨a1, b1⟩ ⟨a2, b2⟩ => ?_
  rw [Localization.mk_mul, derivFracA3_mk, derivFracA3_mk, derivFracA3_mk]
  dsimp only
  have hb1 : algebraMap R (FractionRing R) b1.1 ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr (mem_nonZeroDivisors_iff_ne_zero.mp b1.2)
  have hb2 : algebraMap R (FractionRing R) b2.1 ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr (mem_nonZeroDivisors_iff_ne_zero.mp b2.2)
  have hmk1 : Localization.mk a1 b1 = algebraMap R (FractionRing R) a1 * (algebraMap R (FractionRing R) b1.1)⁻¹ := by
    rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one]; congr 1; apply mul_left_cancel₀ hb1
    rw [mul_inv_cancel₀ hb1, ← map_one (algebraMap R (FractionRing R))]; exact IsLocalization.mk'_spec' _ _ b1
  have hmk2 : Localization.mk a2 b2 = algebraMap R (FractionRing R) a2 * (algebraMap R (FractionRing R) b2.1)⁻¹ := by
    rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one]; congr 1; apply mul_left_cancel₀ hb2
    rw [mul_inv_cancel₀ hb2, ← map_one (algebraMap R (FractionRing R))]; exact IsLocalization.mk'_spec' _ _ b2
  rw [hmk1, hmk2]; simp only [Submonoid.coe_mul, map_mul]; rw [hmul, hmul]; field_simp [hb1, hb2]; ring

private lemma derivFracA3_zero {R : Type*} [CommRing R] [IsDomain R] (δR : R → FractionRing R)
    (hadd : ∀ a b, δR (a + b) = δR a + δR b)
    (hmul : ∀ a b, δR (a * b) = algebraMap R (FractionRing R) a * δR b + algebraMap R (FractionRing R) b * δR a) :
    derivFracA3 δR hadd hmul 0 = 0 := by
  have h := derivFracA3_add δR hadd hmul 0 0; rw [add_zero] at h
  exact (add_left_cancel (show derivFracA3 δR hadd hmul 0 + 0 = derivFracA3 δR hadd hmul 0 + derivFracA3 δR hadd hmul 0 by
    rw [add_zero]; exact h)).symm

private lemma derivFracA3_neg {R : Type*} [CommRing R] [IsDomain R] (δR : R → FractionRing R)
    (hadd : ∀ a b, δR (a + b) = δR a + δR b)
    (hmul : ∀ a b, δR (a * b) = algebraMap R (FractionRing R) a * δR b + algebraMap R (FractionRing R) b * δR a) (x : FractionRing R) :
    derivFracA3 δR hadd hmul (-x) = -derivFracA3 δR hadd hmul x := by
  have h := derivFracA3_add δR hadd hmul x (-x); rw [add_neg_cancel, derivFracA3_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma derivFracA3_pow {R : Type*} [CommRing R] [IsDomain R] (δR : R → FractionRing R)
    (hadd : ∀ a b, δR (a + b) = δR a + δR b)
    (hmul : ∀ a b, δR (a * b) = algebraMap R (FractionRing R) a * δR b + algebraMap R (FractionRing R) b * δR a) (x : FractionRing R) :
    ∀ n : ℕ, derivFracA3 δR hadd hmul (x ^ n) = (n : FractionRing R) * x ^ (n - 1) * derivFracA3 δR hadd hmul x
  | 0 => by rw [pow_zero, Nat.cast_zero, zero_mul, zero_mul, ← map_one (algebraMap R (FractionRing R)), derivFracA3_algebraMap, derivFracA3_one_R δR hmul]
  | n + 1 => by
    rw [pow_succ, derivFracA3_mul, derivFracA3_pow δR hadd hmul x n]
    cases n with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; rw [pow_succ x m]; ring

private lemma derivFracA3_sum {R : Type*} [CommRing R] [IsDomain R] (δR : R → FractionRing R)
    (hadd : ∀ a b, δR (a + b) = δR a + δR b)
    (hmul : ∀ a b, δR (a * b) = algebraMap R (FractionRing R) a * δR b + algebraMap R (FractionRing R) b * δR a)
    {ι : Type*} (s : Finset ι) (f : ι → FractionRing R) :
    derivFracA3 δR hadd hmul (∑ i ∈ s, f i) = ∑ i ∈ s, derivFracA3 δR hadd hmul (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using derivFracA3_zero δR hadd hmul
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, derivFracA3_add, ih]

private lemma derivFracA3_eval_constPoly {R E : Type*} [CommRing R] [IsDomain R]
    [Field E] [Algebra E (FractionRing R)]
    (δR : R → FractionRing R) (hadd : ∀ a b, δR (a + b) = δR a + δR b)
    (hmul : ∀ a b, δR (a * b) = algebraMap R (FractionRing R) a * δR b + algebraMap R (FractionRing R) b * δR a)
    (hE : ∀ c : E, derivFracA3 δR hadd hmul (algebraMap E (FractionRing R) c) = 0)
    (x : FractionRing R) (hx : derivFracA3 δR hadd hmul x = 1) (p : Polynomial E) :
    derivFracA3 δR hadd hmul (Polynomial.aeval x p) = Polynomial.aeval x p.derivative := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, Polynomial.derivative_add, map_add, derivFracA3_add, ha, hb]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial,
      derivFracA3_mul, derivFracA3_pow, hx, mul_one, hE c, mul_zero, add_zero]
    cases n with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel, map_mul, map_natCast]; ring

private lemma trdeg_fractionRing_quotientA3 {F : Type} [Field F] {m : ℕ} {P : Ideal (MvPolynomial (Fin m) F)}
    (hP : P.IsPrime) :
    Algebra.trdeg F (FractionRing (MvPolynomial (Fin m) F ⧸ P)) =
      ((MvPolynomial.affineHilbertPolynomial P).natDegree : Cardinal) := by
  let Q := MvPolynomial (Fin m) F ⧸ P
  have : IsDomain Q := Ideal.Quotient.isDomain P
  obtain ⟨d, ψ, hψ_inj, hψ_fin⟩ := exists_finite_inj_algHom_of_fg F Q
  have hd : (MvPolynomial.affineHilbertPolynomial P).natDegree = d := by
    simpa [Nat.card_fin] using MvPolynomial.natDegree_affineHilbertPolynomial_eq_card_of_finite_of_injective ψ hψ_fin hψ_inj
  let ιQ : Q →+* FractionRing Q := algebraMap Q (FractionRing Q)
  let t : Fin d → FractionRing Q := fun i => ιQ (ψ (MvPolynomial.X i))
  have ht_ind : AlgebraicIndependent F t := by
    rw [algebraicIndependent_iff_injective_aeval]
    have heq : (MvPolynomial.aeval t).toRingHom = ιQ.comp ψ.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [ιQ, Algebra.algebraMap_eq_smul_one]
      · intro i; simp [t]
    change Function.Injective (MvPolynomial.aeval t).toRingHom
    rw [heq]; exact (IsFractionRing.injective Q (FractionRing Q)).comp hψ_inj
  have hQ_int : ∀ q : Q, IsAlgebraic (Algebra.adjoin F (Set.range t)) (ιQ q) := fun q => by
    let _ : Algebra (MvPolynomial (Fin d) F) Q := ψ.toRingHom.toAlgebra
    have : Module.Finite (MvPolynomial (Fin d) F) Q := hψ_fin
    obtain ⟨p, hp_mon, hp_ev⟩ := (Algebra.IsIntegral.of_finite (MvPolynomial (Fin d) F) Q).isIntegral q
    let toAdj : MvPolynomial (Fin d) F →ₐ[F] Algebra.adjoin F (Set.range t) :=
      MvPolynomial.aeval (fun i : Fin d => (⟨t i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin F (Set.range t)))
    refine ⟨p.map toAdj.toRingHom, (hp_mon.map toAdj.toRingHom).ne_zero, ?_⟩
    have hcomp : ∀ r : MvPolynomial (Fin d) F, ((toAdj r : Algebra.adjoin F (Set.range t)) : FractionRing Q) = ιQ (ψ r) := fun r => by
      induction r using MvPolynomial.induction_on with
      | C c => simp [toAdj, ιQ, Algebra.algebraMap_eq_smul_one]
      | add a b ha hb => simp [map_add, ha, hb]
      | mul_X a i ha => rw [map_mul, Subalgebra.coe_mul, ha, map_mul, map_mul]; congr 1; simp [toAdj, t]
    have hev : ∀ p0 : Polynomial (MvPolynomial (Fin d) F), Polynomial.aeval (ιQ q) (p0.map toAdj.toRingHom) = ιQ (Polynomial.aeval q p0) := fun p0 => by
      induction p0 using Polynomial.induction_on' with
      | add a b ha hb => rw [Polynomial.map_add, map_add, map_add, ha, hb, map_add]
      | monomial n c => rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial, map_mul, map_pow]; congr 1; exact hcomp c
    have hp_ev' : Polynomial.aeval q p = 0 := hp_ev
    rw [hev p, hp_ev', map_zero]
  have hKQ_alg : Algebra.IsAlgebraic (Algebra.adjoin F (Set.range t)) (FractionRing Q) := ⟨fun x => by
    refine Localization.induction_on x fun ⟨a, b⟩ => ?_
    have hb_ne : ιQ b.1 ≠ 0 := (map_ne_zero_iff ιQ (IsFractionRing.injective Q (FractionRing Q))).mpr (mem_nonZeroDivisors_iff_ne_zero.mp b.2)
    have hmk : Localization.mk a b = ιQ a * (ιQ b.1)⁻¹ := by
      rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one]; congr 1; apply mul_left_cancel₀ hb_ne
      rw [mul_inv_cancel₀ hb_ne, ← map_one ιQ]; exact IsLocalization.mk'_spec' _ _ b
    rw [hmk]
    obtain ⟨p, hp_ne, hp_ev⟩ := hQ_int b.1
    have hbinv : IsAlgebraic (Algebra.adjoin F (Set.range t)) (ιQ b.1)⁻¹ := by
      refine ⟨p.reverse, mt Polynomial.reverse_eq_zero.mp hp_ne, ?_⟩
      have : Invertible (ιQ b.1) := invertibleOfNonzero hb_ne
      have hrev := Polynomial.eval₂_reverse_eq_zero_iff (algebraMap (Algebra.adjoin F (Set.range t)) (FractionRing Q)) (ιQ b.1) p
      rw [invOf_eq_inv] at hrev; rw [Polynomial.aeval_def] at hp_ev ⊢; exact hrev.mpr hp_ev
    exact (hQ_int a).mul hbinv⟩
  have hcard := (ht_ind.isTranscendenceBasis_iff_isAlgebraic.mpr hKQ_alg).lift_cardinalMk_eq_trdeg
  simp only [Cardinal.mk_fintype, Fintype.card_fin, Cardinal.lift_id] at hcard
  rw [hd, ← hcard]

private lemma trdeg_fractionRing_polynomialA3.{u} (F : Type u) [Field F] :
    Algebra.trdeg F (FractionRing (Polynomial F)) = 1 := by
  have halg : Algebra.IsAlgebraic (Polynomial F) (FractionRing (Polynomial F)) := ⟨fun x => by
    refine Localization.induction_on x fun ⟨a, b⟩ => ?_
    refine ⟨Polynomial.C b.1 * Polynomial.X - Polynomial.C a, fun h0 => ?_, ?_⟩
    · have hc := congrArg (fun p : Polynomial (Polynomial F) => p.coeff 1) h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
        Polynomial.coeff_C, one_ne_zero, ite_false, sub_zero, Polynomial.coeff_zero] at hc
      exact mem_nonZeroDivisors_iff_ne_zero.mp b.2 hc
    · rw [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C,
        Localization.mk_eq_mk', IsLocalization.mk'_spec', sub_self]⟩
  have hc := ((IsTranscendenceBasis.polynomial PUnit.{u + 1} F).algebraMap_comp (A := FractionRing (Polynomial F))).lift_cardinalMk_eq_trdeg
  simp only [Cardinal.mk_fintype, Fintype.card_punit, Nat.cast_one, Cardinal.lift_id] at hc
  exact hc.symm

private lemma ker_aeval_baseField_eq_mapA3 {σ K0 : Type*} [Field K0]
    [Algebra BaseField K0] [Algebra L K0] [IsScalarTower L BaseField K0]
    (c : σ → K0) (Esub : IntermediateField L K0) (hcE : ∀ j, c j ∈ Esub)
    (hxK_trans : ¬ IsAlgebraic Esub (algebraMap BaseField K0 (algebraMap (Polynomial L) BaseField Polynomial.X))) :
    RingHom.ker (MvPolynomial.aeval (R := BaseField) c).toRingHom =
      (RingHom.ker (MvPolynomial.aeval (R := L) c).toRingHom).map (MvPolynomial.map (algebraMap L BaseField)) := by
  classical
  let xB : BaseField := algebraMap (Polynomial L) BaseField Polynomial.X
  let xK : K0 := algebraMap BaseField K0 xB
  let ψL : MvPolynomial σ L →+* K0 := (MvPolynomial.aeval c).toRingHom
  let A_L : Ideal (MvPolynomial σ L) := RingHom.ker ψL
  let ιLB : L →+* BaseField := algebraMap L BaseField
  let A : Ideal (MvPolynomial σ BaseField) := A_L.map (MvPolynomial.map ιLB)
  let ψB : MvPolynomial σ BaseField →ₐ[BaseField] K0 := MvPolynomial.aeval c
  let cE : σ → Esub := fun j => ⟨c j, hcE j⟩
  apply le_antisymm
  · intro f hf
    have hcoeff_frac : ∀ u ∈ f.support, ∃ num den : Polynomial L, den ≠ 0 ∧
        algebraMap (Polynomial L) BaseField den * f.coeff u = algebraMap (Polynomial L) BaseField num := fun u _ => by
      obtain ⟨⟨num, den, hden⟩, hmk⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial L)) (f.coeff u)
      exact ⟨num, den, mem_nonZeroDivisors_iff_ne_zero.mp hden, by rw [← hmk]; exact IsLocalization.mk'_spec' BaseField num ⟨den, hden⟩⟩
    choose num den hden_ne hden_eq using fun u : f.support => hcoeff_frac u.1 u.2
    let D : Polynomial L := ∏ u ∈ f.support.attach, den u
    have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u _ => hden_ne u
    let coeffP (u : f.support) : Polynomial L := (∏ v ∈ f.support.attach.erase u, den v) * num u
    have hcoeffP_eq : ∀ u : f.support,
        algebraMap (Polynomial L) BaseField D * f.coeff u.1 = algebraMap (Polynomial L) BaseField (coeffP u) := fun u => by
      dsimp only [D, coeffP]
      rw [(Finset.prod_erase_mul _ _ (Finset.mem_attach _ u)).symm, map_mul, mul_assoc, hden_eq u, ← map_mul]
    let fP : Polynomial (MvPolynomial σ L) :=
      ∑ u ∈ f.support.attach, ∑ i ∈ (coeffP u).support, Polynomial.monomial i (MvPolynomial.monomial u.1 ((coeffP u).coeff i))
    have hfP_eq : MvPolynomial.C (algebraMap (Polynomial L) BaseField D) * f =
        Polynomial.eval₂ (MvPolynomial.map ιLB) (MvPolynomial.C xB) fP := by
      dsimp only [fP]; rw [← Polynomial.coe_eval₂RingHom, map_sum]
      conv_lhs => rw [← f.support_sum_monomial_coeff, Finset.mul_sum, ← Finset.sum_attach f.support]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_sum, MvPolynomial.C_mul_monomial, hcoeffP_eq u]
      have hpoly_eq : algebraMap (Polynomial L) BaseField (coeffP u) =
          ∑ i ∈ (coeffP u).support, ιLB ((coeffP u).coeff i) * xB ^ i := by
        conv_lhs => rw [(coeffP u).as_sum_support_C_mul_X_pow]
        rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_mul, map_pow]; rfl
      rw [hpoly_eq, map_sum (MvPolynomial.monomial u.1)]
      refine Finset.sum_congr rfl fun i _ => by
        rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, MvPolynomial.map_monomial,
          ← MvPolynomial.C_pow, mul_comm (MvPolynomial.monomial u.1 _), MvPolynomial.C_mul_monomial, mul_comm]
    let ψE : MvPolynomial σ L →+* Esub := (MvPolynomial.aeval cE).toRingHom
    let pE : Polynomial Esub := fP.map ψE
    have hpE_xK : Polynomial.aeval xK pE = 0 := by
      have hev : ∀ q : Polynomial (MvPolynomial σ L),
          Polynomial.aeval xK (q.map ψE) = ψB (Polynomial.eval₂ (MvPolynomial.map ιLB) (MvPolynomial.C xB) q) := fun q => by
        induction q using Polynomial.induction_on' with
        | add a b ha hb => rw [Polynomial.map_add, map_add, Polynomial.eval₂_add, map_add, ha, hb]
        | monomial n g =>
          rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.eval₂_monomial, map_mul, map_pow]
          have h1 : algebraMap Esub K0 (ψE g) = ψB (MvPolynomial.map ιLB g) := by
            induction g using MvPolynomial.induction_on with
            | C a =>
              change algebraMap Esub K0 (MvPolynomial.aeval cE (MvPolynomial.C a)) =
                MvPolynomial.aeval c (MvPolynomial.map ιLB (MvPolynomial.C a))
              rw [MvPolynomial.aeval_C, MvPolynomial.map_C, MvPolynomial.aeval_C,
                ← IsScalarTower.algebraMap_apply L Esub K0, IsScalarTower.algebraMap_apply L BaseField K0]
            | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
            | mul_X a j ha => rw [map_mul, map_mul, map_mul, map_mul, ha]; congr 1; simp [ψE, ψB, cE]
          rw [h1, MvPolynomial.aeval_C]
      have hf0 : ψB f = 0 := RingHom.mem_ker.mp hf
      rw [hev fP, ← hfP_eq, map_mul, hf0, mul_zero]
    have hpE_zero : pE = 0 := by by_contra hne; exact hxK_trans ⟨pE, hne, hpE_xK⟩
    have hψE_val : ∀ g : MvPolynomial σ L, (ψE g : K0) = ψL g := fun g => by
      induction g using MvPolynomial.induction_on with
      | C a => simp [ψE, ψL]
      | add a b ha hb => rw [map_add, IntermediateField.coe_add, ha, hb, map_add]
      | mul_X a j ha => rw [map_mul, IntermediateField.coe_mul, ha, map_mul]; congr 1; simp [ψE, ψL, cE]
    have hfP_AL : ∀ i : ℕ, fP.coeff i ∈ A_L := fun i => by
      have hc := congrArg (fun p : Polynomial Esub => p.coeff i) hpE_zero
      rw [Polynomial.coeff_zero, Polynomial.coeff_map] at hc
      have hval := congrArg Subtype.val hc; rw [hψE_val] at hval; exact RingHom.mem_ker.mpr hval
    have hDf_A : MvPolynomial.C (algebraMap (Polynomial L) BaseField D) * f ∈ A := by
      rw [hfP_eq, Polynomial.eval₂_eq_sum_range]
      exact Ideal.sum_mem A fun i _ => Ideal.mul_mem_right _ A (Ideal.mem_map_of_mem _ (hfP_AL i))
    have hDB_ne : algebraMap (Polynomial L) BaseField D ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial L) BaseField)).mpr hD_ne
    rw [show f = MvPolynomial.C (algebraMap (Polynomial L) BaseField D)⁻¹ *
        (MvPolynomial.C (algebraMap (Polynomial L) BaseField D) * f) by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hDB_ne, map_one, one_mul]]
    exact Ideal.mul_mem_left A _ hDf_A
  · rw [Ideal.map_le_iff_le_comap]
    have heq : ∀ g : MvPolynomial σ L, ψB (MvPolynomial.map ιLB g) = ψL g := fun g => by
      induction g using MvPolynomial.induction_on with
      | C a =>
        change MvPolynomial.aeval c (MvPolynomial.map ιLB (MvPolynomial.C a)) = MvPolynomial.aeval c (MvPolynomial.C a)
        rw [MvPolynomial.map_C, MvPolynomial.aeval_C, MvPolynomial.aeval_C, ← IsScalarTower.algebraMap_apply L BaseField K0]
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | mul_X a j ha => rw [map_mul, map_mul, map_mul, ha]; congr 1; simp [ψB, ψL]
    intro g hg; change ψB (MvPolynomial.map ιLB g) = 0; rw [heq g]; exact RingHom.mem_ker.mp hg

private lemma poly_taylor_from_jetsA3 {F : Type*} [Field F] [CharP F p7000]
    {k : ℕ} (hk : k < p7000) (x0 : F) (y : ℕ → F) :
    let c : ℕ → F := fun j =>
      ((j.factorial : ℕ) : F)⁻¹ *
        ∑ m ∈ Finset.range (k + 1 - j), (-x0) ^ m * ((m.factorial : ℕ) : F)⁻¹ * y (j + m)
    ∑ j ∈ Finset.range (k + 1), Polynomial.C (c j) * Polynomial.X ^ j =
      ∑ r ∈ Finset.range (k + 1),
        Polynomial.C (y r * ((r.factorial : ℕ) : F)⁻¹) * (Polynomial.X - Polynomial.C x0) ^ r := by
  intro c
  have hfac_ne : ∀ n ≤ k, ((n.factorial : ℕ) : F) ≠ 0 := fun n hn h0 => by
    have := p7000_prime_supp.dvd_factorial.mp ((CharP.cast_eq_zero_iff F p7000 n.factorial).mp h0); omega
  apply AddMonoidAlgebra.ext; ext j
  change (∑ i ∈ Finset.range (k + 1), Polynomial.C (c i) * Polynomial.X ^ i).coeff j =
    (∑ r ∈ Finset.range (k + 1), Polynomial.C (y r * ((r.factorial : ℕ) : F)⁻¹) * (Polynomial.X - Polynomial.C x0) ^ r).coeff j
  rw [← Polynomial.lcoeff_apply, map_sum, ← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
  by_cases hj : j ≤ k
  · rw [Finset.sum_eq_single j]
    · rw [Polynomial.coeff_X_pow_self, mul_one]
      have hpow_coeff : ∀ r : ℕ, ((Polynomial.X - Polynomial.C x0) ^ r).coeff j =
          if j ≤ r then ((r.choose j : ℕ) : F) * (-x0) ^ (r - j) else 0 := fun r => by
        rw [sub_eq_add_neg, add_pow, ← Polynomial.lcoeff_apply, map_sum]; simp_rw [Polynomial.lcoeff_apply]
        by_cases hjr : j ≤ r
        · rw [ite_eq_left hjr, Finset.sum_eq_single j]
          · rw [show Polynomial.X ^ j * (-Polynomial.C x0) ^ (r - j) * ((r.choose j : ℕ) : Polynomial F) =
                Polynomial.C (((r.choose j : ℕ) : F) * (-x0) ^ (r - j)) * Polynomial.X ^ j by
                simp only [← map_neg, ← map_pow, ← Polynomial.C_eq_natCast, map_mul]; ring,
              Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
          · intro i _ hij
            rw [show Polynomial.X ^ i * (-Polynomial.C x0) ^ (r - i) * ((r.choose i : ℕ) : Polynomial F) =
                Polynomial.C (((r.choose i : ℕ) : F) * (-x0) ^ (r - i)) * Polynomial.X ^ i by
                simp only [← map_neg, ← map_pow, ← Polynomial.C_eq_natCast, map_mul]; ring,
              Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hij)]
          · intro hni; exact (hni (Finset.mem_range.mpr (by omega))).elim
        · rw [ite_eq_right hjr]; refine Finset.sum_eq_zero fun i hi => ?_
          have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [show Polynomial.X ^ i * (-Polynomial.C x0) ^ (r - i) * ((r.choose i : ℕ) : Polynomial F) =
              Polynomial.C (((r.choose i : ℕ) : F) * (-x0) ^ (r - i)) * Polynomial.X ^ i by
              simp only [← map_neg, ← map_pow, ← Polynomial.C_eq_natCast, map_mul]; ring,
            Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
      simp_rw [hpow_coeff]; dsimp only [c]; rw [Finset.mul_sum]
      rw [show ∑ r ∈ Finset.range (k + 1),
          y r * ((r.factorial : ℕ) : F)⁻¹ * (if j ≤ r then ((r.choose j : ℕ) : F) * (-x0) ^ (r - j) else 0) =
          ∑ r ∈ (Finset.range (k + 1)).filter (fun r => j ≤ r),
            y r * ((r.factorial : ℕ) : F)⁻¹ * (((r.choose j : ℕ) : F) * (-x0) ^ (r - j)) by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun r _ => by split_ifs <;> ring]
      refine Finset.sum_nbij (fun m => j + m) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_filter, Finset.mem_range]; omega
      · intro m1 _ m2 _ h; dsimp only at h; omega
      · intro r hr; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr
        exact ⟨r - j, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
      · intro m hm
        have hmk : j + m ≤ k := by rw [Finset.mem_range] at hm; omega
        have hch : (((j + m).choose j : ℕ) : F) * ((j.factorial : ℕ) : F) * ((m.factorial : ℕ) : F) =
            (((j + m).factorial : ℕ) : F) := by
          simpa [Nat.add_sub_cancel_left, Nat.cast_mul] using
            congrArg (Nat.cast : ℕ → F) (Nat.choose_mul_factorial_mul_factorial (show j ≤ j + m by omega))
        have hfj := hfac_ne j hj; have hfm := hfac_ne m (by omega); have hfjm := hfac_ne (j + m) hmk
        rw [Nat.add_sub_cancel_left]; field_simp [hfj, hfm, hfjm]; linear_combination (-y (j + m) * (-x0) ^ m) * hch
    · intro i _ hij; rw [Polynomial.coeff_X_pow, ite_eq_right (Ne.symm hij), mul_zero]
    · intro hnj; exact (hnj (Finset.mem_range.mpr (by omega))).elim
  · rw [Finset.sum_eq_zero fun i hi => by
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero]]
    symm; refine Finset.sum_eq_zero fun r hr => ?_
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hdeg : ((Polynomial.X - Polynomial.C x0) ^ r).natDegree ≤ r :=
      Polynomial.natDegree_pow_le.trans (by rw [Polynomial.natDegree_X_sub_C, mul_one])
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]

private lemma poly_taylor_recover_coeffA3 {F : Type*} [Field F] [CharP F p7000]
    {k : ℕ} (hk : k < p7000) (p : Polynomial F) (hdeg : p.natDegree ≤ k) (j : ℕ) (hj : j ≤ k) :
    Polynomial.C ((j.factorial : ℕ) : F)⁻¹ *
      ∑ m ∈ Finset.range (k + 1 - j),
        (-Polynomial.X) ^ m * Polynomial.C ((m.factorial : ℕ) : F)⁻¹ * (Polynomial.derivative^[j + m] p) =
      Polynomial.C (p.coeff j) := by
  have hfac_ne : ∀ n ≤ k, ((n.factorial : ℕ) : F) ≠ 0 := fun n hn h0 => by
    have := p7000_prime_supp.dvd_factorial.mp ((CharP.cast_eq_zero_iff F p7000 n.factorial).mp h0); omega
  have hmon : ∀ (d : ℕ) (a : F), d ≤ k →
      Polynomial.C ((j.factorial : ℕ) : F)⁻¹ *
        ∑ m ∈ Finset.range (k + 1 - j),
          (-Polynomial.X) ^ m * Polynomial.C ((m.factorial : ℕ) : F)⁻¹ *
            (Polynomial.derivative^[j + m] (Polynomial.C a * Polynomial.X ^ d)) =
        Polynomial.C (if d = j then a else 0) := fun d a hd => by
    have hder : ∀ r : ℕ, Polynomial.derivative^[r] (Polynomial.C a * Polynomial.X ^ d) =
        if r ≤ d then Polynomial.C (a * ((d.choose r : ℕ) : F) * ((r.factorial : ℕ) : F)) * Polynomial.X ^ (d - r)
        else 0 := fun r => by
      have hhd := congrFun (Polynomial.factorial_smul_hasseDeriv (R := F) r) (Polynomial.C a * Polynomial.X ^ d)
      rw [← hhd, LinearMap.smul_apply, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.hasseDeriv_monomial, nsmul_eq_mul]
      by_cases hrd : r ≤ d
      · rw [ite_eq_left hrd, ← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_eq_natCast]; simp only [map_mul]; ring
      · rw [ite_eq_right hrd, Nat.choose_eq_zero_of_lt (by omega)]; simp
    simp_rw [hder]
    by_cases hdj : d < j
    · rw [ite_eq_right (by omega : d ≠ j), map_zero,
        Finset.sum_eq_zero fun m _ => by rw [ite_eq_right (by omega), mul_zero], mul_zero]
    · by_cases hdeq : d = j
      · subst hdeq; rw [ite_eq_left rfl, Finset.sum_eq_single 0]
        · simp only [Nat.add_zero, le_refl, ite_true, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one,
            inv_one, map_one, Nat.choose_self, Nat.sub_self, mul_one]
          rw [← map_mul, mul_comm, mul_assoc, mul_inv_cancel₀ (hfac_ne d hd), mul_one]
        · intro m _ hm0; rw [ite_eq_right (by omega), mul_zero]
        · intro h0; exact (h0 (Finset.mem_range.mpr (by omega))).elim
      · have hjlt : j < d := by omega
        rw [ite_eq_right hdeq, map_zero]
        have hsub : ∑ m ∈ Finset.range (k + 1 - j),
            (-Polynomial.X) ^ m * Polynomial.C ((m.factorial : ℕ) : F)⁻¹ *
              (if j + m ≤ d then Polynomial.C (a * ((d.choose (j + m) : ℕ) : F) * (((j + m).factorial : ℕ) : F)) *
                Polynomial.X ^ (d - (j + m)) else 0) =
            ∑ m ∈ Finset.range (d - j + 1),
              Polynomial.C (a * ((d.factorial : ℕ) : F) * (((d - j).factorial : ℕ) : F)⁻¹ *
                (((d - j).choose m : ℕ) : F) * (-1 : F) ^ m) * Polynomial.X ^ (d - j) := by
          rw [← Finset.sum_subset (Finset.range_mono (show d - j + 1 ≤ k + 1 - j by omega))]
          · refine Finset.sum_congr rfl fun m hm => ?_
            have hmd : m ≤ d - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
            rw [ite_eq_left (by omega)]
            have hpowX : (-Polynomial.X : Polynomial F) ^ m * Polynomial.X ^ (d - (j + m)) =
                Polynomial.C ((-1 : F) ^ m) * Polynomial.X ^ (d - j) := by
              rw [show (-Polynomial.X : Polynomial F) = Polynomial.C (-1 : F) * Polynomial.X by simp,
                mul_pow, ← map_pow, mul_assoc, ← pow_add, show m + (d - (j + m)) = d - j by omega]
            have h1F : ((d.choose (j + m) : ℕ) : F) * (((j + m).factorial : ℕ) : F) *
                (((d - (j + m)).factorial : ℕ) : F) = ((d.factorial : ℕ) : F) := by
              simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → F) (Nat.choose_mul_factorial_mul_factorial (show j + m ≤ d by omega))
            have h2F : (((d - j).choose m : ℕ) : F) * ((m.factorial : ℕ) : F) *
                (((d - (j + m)).factorial : ℕ) : F) = (((d - j).factorial : ℕ) : F) := by
              rw [show d - (j + m) = d - j - m by omega]
              simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → F) (Nat.choose_mul_factorial_mul_factorial hmd)
            have hfm := hfac_ne m (by omega); have hfdj := hfac_ne (d - j) (by omega); have hfdjm := hfac_ne (d - (j + m)) (by omega)
            have hnum : ((d.choose (j + m) : ℕ) : F) * (((j + m).factorial : ℕ) : F) * (((d - j).factorial : ℕ) : F) =
                ((d.factorial : ℕ) : F) * (((d - j).choose m : ℕ) : F) * ((m.factorial : ℕ) : F) :=
              mul_right_cancel₀ hfdjm (by linear_combination (((d - j).factorial : ℕ) : F) * h1F - ((d.factorial : ℕ) : F) * h2F)
            have hfac_id : ((d.choose (j + m) : ℕ) : F) * (((j + m).factorial : ℕ) : F) * ((m.factorial : ℕ) : F)⁻¹ =
                ((d.factorial : ℕ) : F) * (((d - j).factorial : ℕ) : F)⁻¹ * (((d - j).choose m : ℕ) : F) := by
              field_simp [hfm, hfdj]; linear_combination hnum
            calc (-Polynomial.X : Polynomial F) ^ m * Polynomial.C ((m.factorial : ℕ) : F)⁻¹ *
                    (Polynomial.C (a * ((d.choose (j + m) : ℕ) : F) * (((j + m).factorial : ℕ) : F)) * Polynomial.X ^ (d - (j + m)))
                = Polynomial.C (a * (((d.choose (j + m) : ℕ) : F) * (((j + m).factorial : ℕ) : F) *
                    ((m.factorial : ℕ) : F)⁻¹)) * ((-Polynomial.X) ^ m * Polynomial.X ^ (d - (j + m))) := by
                      simp only [map_mul]; ring
              _ = _ := by rw [hfac_id, hpowX]; simp only [map_mul]; ring
          · intro m _ hm; rw [Finset.mem_range] at hm; rw [ite_eq_right (by omega), mul_zero]
        rw [hsub, ← Finset.sum_mul, ← map_sum]
        have hbin0 : ∑ m ∈ Finset.range (d - j + 1),
            a * ((d.factorial : ℕ) : F) * (((d - j).factorial : ℕ) : F)⁻¹ * (((d - j).choose m : ℕ) : F) * (-1 : F) ^ m = 0 := by
          have hfact : ∑ m ∈ Finset.range (d - j + 1),
              a * ((d.factorial : ℕ) : F) * (((d - j).factorial : ℕ) : F)⁻¹ * (((d - j).choose m : ℕ) : F) * (-1 : F) ^ m =
              (a * ((d.factorial : ℕ) : F) * (((d - j).factorial : ℕ) : F)⁻¹) *
                ∑ m ∈ Finset.range (d - j + 1), (-1 : F) ^ m * (1 : F) ^ (d - j - m) * (((d - j).choose m : ℕ) : F) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by rw [one_pow, mul_one]; ring
          rw [hfact, ← add_pow, show (-1 : F) + 1 = 0 by ring, zero_pow (by omega), mul_zero]
        rw [hbin0, map_zero, zero_mul, mul_zero]
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' (p := p) (Nat.lt_succ_of_le hdeg)]
  have hlin : ∀ r : ℕ, Polynomial.derivative^[r] (∑ d ∈ Finset.range (k + 1), Polynomial.C (p.coeff d) * Polynomial.X ^ d) =
      ∑ d ∈ Finset.range (k + 1), Polynomial.derivative^[r] (Polynomial.C (p.coeff d) * Polynomial.X ^ d) := by
    intro r; induction r with
    | zero => simp
    | succ r ih => rw [Function.iterate_succ_apply', ih, map_sum]; simp_rw [← Function.iterate_succ_apply']
  simp_rw [hlin, Finset.mul_sum]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
  rw [Finset.mul_sum, Finset.sum_congr rfl fun d hd => hmon d (p.coeff d) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)),
    Finset.sum_eq_single j]
  · rw [ite_eq_left rfl]
  · intro d _ hdj; rw [ite_eq_right hdj, map_zero]
  · intro hnj; exact (hnj (Finset.mem_range.mpr (by omega))).elim

private def clearDenomA3 {F R σ : Type*} [CommRing F] [CommRing R] [Algebra F R] [Fintype σ]
    (S_pow : R) (num : σ → R) (p : MvPolynomial σ F) : R :=
  ∑ m ∈ p.support, algebraMap F R (p.coeff m) * S_pow ^ (p.totalDegree - m.sum fun _ e => e) * ∏ j : σ, num j ^ m j

private lemma map_clearDenomA3 {F R K0 σ : Type*} [CommRing F] [CommRing R] [CommRing K0]
    [Algebra F R] [Algebra F K0] [Fintype σ] (ψ : R →+* K0)
    (hψF : ∀ b : F, ψ (algebraMap F R b) = algebraMap F K0 b)
    (S_pow : R) (num : σ → R) (pt : σ → K0) (hnum : ∀ j, ψ (num j) = ψ S_pow * pt j)
    (p : MvPolynomial σ F) :
    ψ (clearDenomA3 S_pow num p) = ψ S_pow ^ p.totalDegree * MvPolynomial.eval₂ (algebraMap F K0) pt p := by
  classical
  dsimp only [clearDenomA3]; rw [map_sum, MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [map_mul, map_mul, hψF, map_pow, map_prod]
  have hprod : ∏ j : σ, ψ (num j ^ m j) = ψ S_pow ^ (m.sum fun _ e => e) * ∏ j : σ, pt j ^ m j := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => by rw [map_pow, hnum j, mul_pow]
  rw [hprod]
  have hle : (m.sum fun _ e => e) ≤ p.totalDegree := Finset.le_sup (f := fun s : σ →₀ ℕ => s.sum fun _ e => e) hm
  have hpow : ψ S_pow ^ (p.totalDegree - m.sum fun _ e => e) * ψ S_pow ^ (m.sum fun _ e => e) = ψ S_pow ^ p.totalDegree := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  calc algebraMap F K0 (p.coeff m) * ψ S_pow ^ (p.totalDegree - m.sum fun _ e => e) *
        (ψ S_pow ^ (m.sum fun _ e => e) * ∏ j : σ, pt j ^ m j)
      = algebraMap F K0 (p.coeff m) *
          (ψ S_pow ^ (p.totalDegree - m.sum fun _ e => e) * ψ S_pow ^ (m.sum fun _ e => e)) *
          ∏ j : σ, pt j ^ m j := by ring
    _ = _ := by rw [hpow]; ring

private lemma finrank_quot_le_of_away_genA3 {F R σ : Type*} [Field F] [CommRing R] [Algebra F R]
    (I : Ideal R) (A : Ideal (MvPolynomial σ F))
    (φ : R →ₐ[F] MvPolynomial σ F) (hker : ∀ r ∈ I, Ideal.Quotient.mk A (φ r) = 0)
    (S_el : R) (N : ℕ) (huS : IsUnit (Ideal.Quotient.mk A (φ S_el)))
    (num : σ → R) (hgen_rel : ∀ j : σ, φ (num j) - φ S_el ^ N * MvPolynomial.X j ∈ A)
    [Module.Finite F (R ⧸ I)] :
    Module.finrank F (MvPolynomial σ F ⧸ A) ≤ Module.finrank F (R ⧸ I) := by
  let B := MvPolynomial σ F ⧸ A
  let π : R →ₐ[F] B := (Ideal.Quotient.mkₐ F A).comp φ
  let πQ : (R ⧸ I) →ₐ[F] B := Ideal.Quotient.liftₐ I π hker
  let S1 : R ⧸ I := Ideal.Quotient.mk I S_el
  let πLoc : Localization.Away S1 →ₐ[F] B :=
    { toRingHom := IsLocalization.Away.lift S1 (g := πQ.toRingHom) (show IsUnit (πQ S1) from huS)
      commutes' := fun b => by
        change IsLocalization.Away.lift S1 (g := πQ.toRingHom) (show IsUnit (πQ S1) from huS)
          (algebraMap (R ⧸ I) _ (algebraMap F (R ⧸ I) b)) = _
        rw [IsLocalization.Away.lift_eq]; exact πQ.commutes b }
  have hπLoc_eq : ∀ x : R ⧸ I, πLoc (algebraMap (R ⧸ I) (Localization.Away S1) x) = πQ x := fun x =>
    IsLocalization.Away.lift_eq (x := S1) (show IsUnit (πQ S1) from huS) x
  have hsurj : Function.Surjective πLoc := by
    intro y; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hgen : ∀ j : σ, Ideal.Quotient.mk A (MvPolynomial.X j) ∈ Set.range πLoc := fun j => by
      let sN : Submonoid.powers S1 := ⟨S1 ^ N, ⟨N, rfl⟩⟩
      refine ⟨IsLocalization.mk' (Localization.Away S1) (Ideal.Quotient.mk I (num j)) sN, ?_⟩
      have hu_pow : IsUnit (Ideal.Quotient.mk A (φ S_el ^ N)) := by rw [map_pow]; exact huS.pow N
      apply hu_pow.mul_left_cancel
      have hspec := congrArg πLoc (IsLocalization.mk'_spec' (Localization.Away S1) (Ideal.Quotient.mk I (num j)) sN)
      rw [map_mul, hπLoc_eq, hπLoc_eq, show πQ (S1 ^ N) = Ideal.Quotient.mk A (φ S_el ^ N) by rw [map_pow, map_pow]; rfl] at hspec
      rw [hspec]
      change Ideal.Quotient.mk A (φ (num j)) = Ideal.Quotient.mk A (φ S_el ^ N) * Ideal.Quotient.mk A (MvPolynomial.X j)
      rw [← map_mul, Ideal.Quotient.eq]; exact hgen_rel j
    induction p using MvPolynomial.induction_on with
    | C b => refine ⟨algebraMap F _ b, ?_⟩; rw [AlgHom.commutes]; rfl
    | add a b ha hb => obtain ⟨xa, hxa⟩ := ha; obtain ⟨xb, hxb⟩ := hb; exact ⟨xa + xb, by rw [map_add, map_add, hxa, hxb]⟩
    | mul_X a j ha => obtain ⟨xa, hxa⟩ := ha; obtain ⟨xj, hxj⟩ := hgen j; exact ⟨xa * xj, by rw [map_mul, map_mul, hxa, hxj]⟩
  have hπQ_surj : Function.Surjective πQ := fun y => by
    obtain ⟨z, rfl⟩ := hsurj y
    obtain ⟨x, rfl⟩ := localization_away_surjective (F := F) S1 z
    exact ⟨x, (hπLoc_eq x).symm⟩
  exact LinearMap.finrank_le_finrank_of_surjective (f := πQ.toLinearMap) hπQ_surj

private lemma faithfulSMul_of_inj (R A : Type*) [CommRing R] [Ring A] [Algebra R A]
    (hinj : Function.Injective (algebraMap R A)) : FaithfulSMul R A :=
  ⟨fun {a b} hab => hinj (by have h1 := hab 1; rw [Algebra.smul_def, Algebra.smul_def, mul_one, mul_one] at h1; exact h1)⟩

private def embBTA3 (E : Type*) [Field E] [Algebra L E] : BaseField →+* FractionRing (Polynomial E) :=
  IsFractionRing.lift
    (g := (algebraMap (Polynomial E) (FractionRing (Polynomial E))).comp (Polynomial.mapRingHom (algebraMap L E)))
    ((IsFractionRing.injective (Polynomial E) (FractionRing (Polynomial E))).comp
      (Polynomial.map_injective _ (RingHom.injective (algebraMap L E))))

private lemma embBTA3_poly (E : Type*) [Field E] [Algebra L E] (p : Polynomial L) :
    embBTA3 E (algebraMap (Polynomial L) BaseField p) =
      algebraMap (Polynomial E) (FractionRing (Polynomial E)) (p.map (algebraMap L E)) := by
  dsimp only [embBTA3]
  have h1 := IsFractionRing.lift_algebraMap (K := BaseField)
    (g := (algebraMap (Polynomial E) (FractionRing (Polynomial E))).comp (Polynomial.mapRingHom (algebraMap L E)))
    ((IsFractionRing.injective (Polynomial E) (FractionRing (Polynomial E))).comp
      (Polynomial.map_injective _ (RingHom.injective (algebraMap L E)))) p
  rw [h1, RingHom.comp_apply, Polynomial.coe_mapRingHom]

private def evalPolyE5A3 (E : Type*) [Field E] [Algebra L E] (U : Polynomial E) :
    MvPolynomial (Fin 5) L →+* Polynomial E :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap L E))
    ![U, U.derivative, Polynomial.C (2 : E)⁻¹ * U.derivative.derivative,
      Polynomial.C (6 : E)⁻¹ * Polynomial.derivative^[3] U, Polynomial.X]

private def evalPolyE4A3 (E : Type*) [Field E] [Algebra L E] (U : Polynomial E) :
    MvPolynomial (Fin 4) L →+* Polynomial E :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap L E))
    ![U, U.derivative, Polynomial.C (2 : E)⁻¹ * U.derivative.derivative, Polynomial.X]

private def ptTA3 (E : Type*) [Field E] (U : Polynomial E) : Fin 4 → FractionRing (Polynomial E) :=
  ![algebraMap (Polynomial E) (FractionRing (Polynomial E)) U,
    algebraMap (Polynomial E) (FractionRing (Polynomial E)) U.derivative,
    algebraMap (Polynomial E) (FractionRing (Polynomial E)) (Polynomial.C (2 : E)⁻¹ * U.derivative.derivative),
    0]

private def evτA3 (E : Type*) [Field E] [Algebra L E] (U : Polynomial E) :
    Poly4 →+* FractionRing (Polynomial E) :=
  MvPolynomial.eval₂Hom (embBTA3 E) (ptTA3 E U)

private lemma evτA3_C (E : Type*) [Field E] [Algebra L E] (U : Polynomial E) (c : BaseField) :
    evτA3 E U (MvPolynomial.C c) = embBTA3 E c := MvPolynomial.eval₂Hom_C _ _ c

private lemma evτA3_X (E : Type*) [Field E] [Algebra L E] (U : Polynomial E) (i : Fin 4) :
    evτA3 E U (MvPolynomial.X i) = ptTA3 E U i := MvPolynomial.eval₂Hom_X' _ _ i

private lemma evτA3_embedL4 {E : Type*} [Field E] [Algebra L E] (U : Polynomial E) (q : MvPolynomial (Fin 4) L) :
    evτA3 E U (embedL4 q) = algebraMap (Polynomial E) (FractionRing (Polynomial E)) (evalPolyE4A3 E U q) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    rw [embedL4, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, evτA3_C,
      show algebraMap L BaseField a = algebraMap (Polynomial L) BaseField (Polynomial.C a) from rfl,
      embBTA3_poly, Polynomial.map_C]
    simp [evalPolyE4A3]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | mul_X a i ha =>
    rw [map_mul, map_mul, map_mul, map_mul, ha]; congr 1
    fin_cases i
    · simp [embedL4, evτA3, ptTA3, evalPolyE4A3]
    · simp [embedL4, evτA3, ptTA3, evalPolyE4A3]
    · simp [embedL4, evτA3, ptTA3, evalPolyE4A3]
    · dsimp only
      rw [embedL4, evalPolyE4A3, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
      change evτA3 E U (MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X)) =
        algebraMap (Polynomial E) (FractionRing (Polynomial E)) Polynomial.X
      rw [evτA3_C, embBTA3_poly, Polynomial.map_X]

private lemma evalPolyE5A3_natDegree_lt {E : Type*} [Field E] [Algebra L E]
    {k : ℕ} {U : Polynomial E} (hU : U.natDegree ≤ k) {F0 : MvPolynomial (Fin 5) L}
    (hwt : ∀ u ∈ F0.support, u 4 + k * u 0 + (k - 1) * u 1 + (k - 2) * u 2 + (k - 3) * u 3 < p7000) :
    (evalPolyE5A3 E U F0).natDegree < p7000 := by
  rw [← F0.support_sum_monomial_coeff, map_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
  change F0.support.sup (fun u => (evalPolyE5A3 E U (MvPolynomial.monomial u (F0.coeff u))).natDegree) < p7000
  rw [Finset.sup_lt_iff (show 0 < p7000 by decide)]
  intro u hu; have hu_wt := hwt u hu
  rw [MvPolynomial.monomial_eq, map_mul,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _), Fin.prod_univ_five]
  simp only [evalPolyE5A3, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, map_mul, map_pow, MvPolynomial.eval₂Hom_X',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hd0 : (U ^ u 0).natDegree ≤ k * u 0 :=
    Polynomial.natDegree_pow_le.trans (by rw [mul_comm]; exact Nat.mul_le_mul_right _ hU)
  have hd1 : (U.derivative ^ u 1).natDegree ≤ (k - 1) * u 1 :=
    Polynomial.natDegree_pow_le.trans (by rw [mul_comm]; exact Nat.mul_le_mul_right _ ((Polynomial.natDegree_derivative_le _).trans (by omega)))
  have hd2 : ((Polynomial.C (2 : E)⁻¹ * U.derivative.derivative) ^ u 2).natDegree ≤ (k - 2) * u 2 :=
    Polynomial.natDegree_pow_le.trans (by
      have hdd : (Polynomial.C (2 : E)⁻¹ * U.derivative.derivative).natDegree ≤ k - 2 :=
        (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_derivative_le _).trans
          (Nat.sub_le_sub_right ((Polynomial.natDegree_derivative_le _).trans (Nat.sub_le_sub_right hU 1)) 1))
      rw [mul_comm]; exact Nat.mul_le_mul_right _ hdd)
  have hd3 : ((Polynomial.C (6 : E)⁻¹ * Polynomial.derivative^[3] U) ^ u 3).natDegree ≤ (k - 3) * u 3 :=
    Polynomial.natDegree_pow_le.trans (by
      have hddd : (Polynomial.C (6 : E)⁻¹ * Polynomial.derivative^[3] U).natDegree ≤ k - 3 :=
        (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_derivative_le _).trans
          (Nat.sub_le_sub_right ((Polynomial.natDegree_derivative_le _).trans
            (Nat.sub_le_sub_right ((Polynomial.natDegree_derivative_le _).trans (Nat.sub_le_sub_right hU 1)) 1)) 1))
      rw [mul_comm]; exact Nat.mul_le_mul_right _ hddd)
  have hd4 : (Polynomial.X ^ u 4 : Polynomial E).natDegree ≤ u 4 := Polynomial.natDegree_X_pow_le (u 4)
  calc (Polynomial.C (algebraMap L E (F0.coeff u)) *
          (U ^ u 0 * U.derivative ^ u 1 * (Polynomial.C (2 : E)⁻¹ * U.derivative.derivative) ^ u 2 *
            (Polynomial.C (6 : E)⁻¹ * Polynomial.derivative^[3] U) ^ u 3 * Polynomial.X ^ u 4)).natDegree
      ≤ (U ^ u 0 * U.derivative ^ u 1 * (Polynomial.C (2 : E)⁻¹ * U.derivative.derivative) ^ u 2 *
          (Polynomial.C (6 : E)⁻¹ * Polynomial.derivative^[3] U) ^ u 3 * Polynomial.X ^ u 4).natDegree := Polynomial.natDegree_C_mul_le _ _
    _ ≤ (U ^ u 0 * U.derivative ^ u 1 * (Polynomial.C (2 : E)⁻¹ * U.derivative.derivative) ^ u 2 *
          (Polynomial.C (6 : E)⁻¹ * Polynomial.derivative^[3] U) ^ u 3).natDegree + (Polynomial.X ^ u 4 : Polynomial E).natDegree := Polynomial.natDegree_mul_le
    _ ≤ (U ^ u 0 * U.derivative ^ u 1 * (Polynomial.C (2 : E)⁻¹ * U.derivative.derivative) ^ u 2).natDegree +
          ((Polynomial.C (6 : E)⁻¹ * Polynomial.derivative^[3] U) ^ u 3).natDegree + (Polynomial.X ^ u 4 : Polynomial E).natDegree := Nat.add_le_add_right Polynomial.natDegree_mul_le _
    _ ≤ (U ^ u 0 * U.derivative ^ u 1).natDegree + ((Polynomial.C (2 : E)⁻¹ * U.derivative.derivative) ^ u 2).natDegree +
          ((Polynomial.C (6 : E)⁻¹ * Polynomial.derivative^[3] U) ^ u 3).natDegree + (Polynomial.X ^ u 4 : Polynomial E).natDegree := Nat.add_le_add_right (Nat.add_le_add_right Polynomial.natDegree_mul_le _) _
    _ ≤ (U ^ u 0).natDegree + (U.derivative ^ u 1).natDegree + ((Polynomial.C (2 : E)⁻¹ * U.derivative.derivative) ^ u 2).natDegree +
          ((Polynomial.C (6 : E)⁻¹ * Polynomial.derivative^[3] U) ^ u 3).natDegree + (Polynomial.X ^ u 4 : Polynomial E).natDegree := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right Polynomial.natDegree_mul_le _) _) _
    _ < p7000 := by omega

private lemma evalT_flowA3_and_prolong3 {E : Type*} [Field E] [Algebra L E]
    {a Fp : Poly4} (haE : ∀ m ∈ a.support, m 2 = 0)
    {k : ℕ} (hk : 3 ≤ k) (U : Polynomial E) :
    let KT := FractionRing (Polynomial E)
    let ιT := algebraMap (Polynomial E) KT
    let evτ : Poly4 →+* KT := evτA3 E U
    evτ a * ιT (Polynomial.derivative^[3] U) = evτ (6 * Fp) →
    (∀ f : Poly4, evτ f = 0 → evτ (flowA3 a Fp f) = 0) ∧
    (∀ j : ℕ, 3 ≤ j → evτ (prolong3 a Fp j) = evτ a ^ (j - 2) * ιT (Polynomial.derivative^[j] U)) ∧
    (∀ r : ℕ, r ≤ k → evτ (clearedDerivA3 a Fp k r) = evτ a ^ (k - 2) * ιT (Polynomial.derivative^[r] U)) := by
  intro KT ιT evτ hODE
  have h2E : (2 : E) ≠ 0 := by
    rw [show (2 : E) = algebraMap L E 2 by rw [map_ofNat]]
    exact (map_ne_zero_iff (algebraMap L E) (RingHom.injective _)).mpr (by
      rw [show (2 : L) = algebraMap K L 2 by rw [map_ofNat]]
      exact (map_ne_zero_iff (algebraMap K L) (RingHom.injective _)).mpr (by decide))
  have h2KT : (2 : KT) ≠ 0 := by
    rw [show (2 : KT) = ιT (Polynomial.C (2 : E)) by rw [map_ofNat, map_ofNat]]
    exact (map_ne_zero_iff ιT (IsFractionRing.injective (Polynomial E) KT)).mpr (Polynomial.C_ne_zero.mpr h2E)
  have h2inv_KT : ιT (Polynomial.C (2 : E)⁻¹) = (2 : KT)⁻¹ := by
    apply mul_left_cancel₀ h2KT
    rw [mul_inv_cancel₀ h2KT, show (2 : KT) = ιT (Polynomial.C (2 : E)) by rw [map_ofNat, map_ofNat],
      ← map_mul, ← map_mul, mul_inv_cancel₀ h2E, map_one, map_one]
  let δR : Polynomial E → KT := fun p => ιT p.derivative
  have hδR_add : ∀ x y, δR (x + y) = δR x + δR y := fun x y => by simp [δR]
  have hδR_mul : ∀ x y, δR (x * y) = ιT x * δR y + ιT y * δR x := fun x y => by
    simp only [δR, Polynomial.derivative_mul, map_add, map_mul]; ring
  let dT : KT → KT := derivFracA3 δR hδR_add hδR_mul
  have hdT_add : ∀ x y : KT, dT (x + y) = dT x + dT y := derivFracA3_add δR hδR_add hδR_mul
  have hdT_mul : ∀ x y : KT, dT (x * y) = x * dT y + y * dT x := derivFracA3_mul δR hδR_add hδR_mul
  have hdT_zero : dT 0 = 0 := derivFracA3_zero δR hδR_add hδR_mul
  have hdT_pow : ∀ (x : KT) (n : ℕ), dT (x ^ n) = (n : KT) * x ^ (n - 1) * dT x := derivFracA3_pow δR hδR_add hδR_mul
  have hdT_ι : ∀ p : Polynomial E, dT (ιT p) = ιT p.derivative := derivFracA3_algebraMap δR hδR_add hδR_mul
  have hdT_emb : ∀ c : BaseField, dT (embBTA3 E c) = embBTA3 E (dX c) := by
    intro c; refine Localization.induction_on c fun ⟨num, den⟩ => ?_
    have hb0 : den.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp den.2
    have hbB : algebraMap (Polynomial L) BaseField den.1 ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial L) BaseField)).mpr hb0
    have hmk : Localization.mk num den = algebraMap (Polynomial L) BaseField num * (algebraMap (Polynomial L) BaseField den.1)⁻¹ := by
      rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one]; congr 1; apply mul_left_cancel₀ hbB
      rw [mul_inv_cancel₀ hbB, ← map_one (algebraMap (Polynomial L) BaseField)]; exact IsLocalization.mk'_spec' _ _ den
    have hdT_inv : ∀ x : KT, x ≠ 0 → dT x⁻¹ = -(x * x)⁻¹ * dT x := fun x hx => by
      have h1 := hdT_mul x x⁻¹; rw [mul_inv_cancel₀ hx, ← map_one ιT, hdT_ι, Polynomial.derivative_one, map_zero] at h1
      apply mul_left_cancel₀ (mul_ne_zero hx hx)
      calc (x * x) * dT x⁻¹ = x * (x * dT x⁻¹) := by ring
        _ = x * (-(x⁻¹ * dT x)) := by congr 1; linear_combination -h1
        _ = -((x * x⁻¹) * dT x) := by ring
        _ = -dT x := by rw [mul_inv_cancel₀ hx, one_mul]
        _ = (x * x) * (-(x * x)⁻¹ * dT x) := by rw [neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hx hx), one_mul]
    rw [dX_mk, hmk, map_mul, map_inv₀, hdT_mul, embBTA3_poly, embBTA3_poly]
    have hneT : ιT (den.1.map (algebraMap L E)) ≠ 0 :=
      (map_ne_zero_iff ιT (IsFractionRing.injective (Polynomial E) KT)).mpr
        ((Polynomial.map_ne_zero_iff (RingHom.injective (algebraMap L E))).mpr hb0)
    rw [hdT_inv _ hneT, hdT_ι, hdT_ι, Polynomial.derivative_map, Polynomial.derivative_map,
      map_div₀, map_sub, map_mul, map_mul, map_pow, embBTA3_poly, embBTA3_poly, embBTA3_poly, embBTA3_poly]
    dsimp only [ιT, KT] at hneT ⊢
    field_simp [hneT]; ring
  have hdT_ev : ∀ f : Poly4, evτ (flowA3 a Fp f) = evτ a * dT (evτ f) := by
    intro f
    have hgen : ∀ g : Poly4, dT (evτ g) = evτ (pderivX g) + ∑ i : Fin 4, evτ (MvPolynomial.pderiv i g) * dT (ptTA3 E U i) := by
      intro g; induction g using MvPolynomial.induction_on with
      | C c =>
        simp only [pderivX_C, MvPolynomial.pderiv_C, map_zero, zero_mul, Finset.sum_const_zero, add_zero]
        change dT (evτA3 E U (MvPolynomial.C c)) = evτA3 E U (MvPolynomial.C (dX c))
        rw [evτA3_C, evτA3_C]; exact hdT_emb c
      | add x y hx hy => rw [map_add, hdT_add, hx, hy, pderivX_add, map_add]; simp_rw [map_add, add_mul, Finset.sum_add_distrib]; ring
      | mul_X x i hx =>
        rw [map_mul, hdT_mul, hx, pderivX_mul, pderivX_X, mul_zero, add_zero, map_mul]
        simp_rw [Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_X, Pi.single_apply, map_add, map_mul, add_mul, Finset.sum_add_distrib]
        have hxi : ∑ j : Fin 4, evτ x * evτ (if i = j then (1 : Poly4) else 0) * dT (ptTA3 E U j) = evτ x * dT (ptTA3 E U i) := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Ne.symm hji]
          · intro h; exact (h (Finset.mem_univ i)).elim
        rw [hxi]
        have hsm : ∑ j : Fin 4, evτ (MvPolynomial.X i) * evτ (MvPolynomial.pderiv j x) * dT (ptTA3 E U j) =
            evτ (MvPolynomial.X i) * ∑ j : Fin 4, evτ (MvPolynomial.pderiv j x) * dT (ptTA3 E U j) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        rw [hsm, show evτ (MvPolynomial.X i) = ptTA3 E U i from evτA3_X E U i]; ring
    rw [hgen f, Fin.sum_univ_four]
    have hd0 : dT (ptTA3 E U 0) = evτ (MvPolynomial.X 1) := by
      rw [evτA3_X]; change dT (ιT U) = ιT U.derivative; exact hdT_ι U
    have hd1 : dT (ptTA3 E U 1) = 2 * evτ (MvPolynomial.X 2) := by
      rw [evτA3_X]; change dT (ιT U.derivative) = 2 * ιT (Polynomial.C (2 : E)⁻¹ * U.derivative.derivative)
      rw [hdT_ι, map_mul, h2inv_KT]; field_simp [h2KT]
    have hd2 : dT (ptTA3 E U 2) = (2 : KT)⁻¹ * ιT (Polynomial.derivative^[3] U) := by
      change dT (ιT (Polynomial.C (2 : E)⁻¹ * U.derivative.derivative)) = _
      rw [hdT_ι, Polynomial.derivative_C_mul, map_mul, h2inv_KT]; rfl
    have hd3 : dT (ptTA3 E U 3) = 0 := by change dT 0 = 0; exact hdT_zero
    rw [hd0, hd1, hd2, hd3, mul_zero, add_zero]
    simp only [flowA3, D0_4, map_add, map_mul, map_ofNat] at hODE ⊢
    field_simp [h2KT]
    linear_combination -evτ (MvPolynomial.pderiv 2 f) * hODE
  have hprol : ∀ j : ℕ, 3 ≤ j → evτ (prolong3 a Fp j) = evτ a ^ (j - 2) * ιT (Polynomial.derivative^[j] U) := by
    intro j hj
    induction j with
    | zero => omega
    | succ j ih =>
      match j with
      | 0 => omega
      | 1 => omega
      | 2 => simpa [prolong3] using hODE.symm
      | n + 3 =>
        have hprev := ih (by omega)
        simp only [prolong3, map_sub, map_mul]
        rw [hdT_ev, hprev, hdT_mul, hdT_pow, hdT_ι,
          show (Polynomial.derivative^[n + 3] U).derivative = Polynomial.derivative^[n + 4] U from
            (Function.iterate_succ_apply' Polynomial.derivative (n + 3) U).symm]
        have hda : evτ a * dT (evτ a) = evτ a * evτ (D0_4 a) := by
          rw [← hdT_ev a, flowA3_self_a haE, map_mul]
        have hembN : evτ (MvPolynomial.C ((n + 1 : ℕ) : BaseField)) = ((n + 1 : ℕ) : KT) := by
          change evτA3 E U _ = _; rw [evτA3_C, map_natCast]
        rw [hembN]
        simp only [show n + 3 - 2 = n + 1 by omega, show n + 4 - 2 = n + 2 by omega, Nat.add_sub_cancel]
        rw [pow_succ _ (n + 1)]
        linear_combination ((n + 1 : ℕ) : KT) * evτ a ^ n * ιT (Polynomial.derivative^[n + 3] U) * hda
  refine ⟨fun f hf0 => by rw [hdT_ev, hf0, hdT_zero, mul_zero], hprol, fun r hr => ?_⟩
  match r with
  | 0 =>
    change evτ (a ^ (k - 2) * MvPolynomial.X 0) = _
    rw [map_mul, map_pow, evτA3_X]; rfl
  | 1 =>
    change evτ (a ^ (k - 2) * MvPolynomial.X 1) = _
    rw [map_mul, map_pow, evτA3_X]; rfl
  | 2 =>
    simp only [clearedDerivA3, map_mul, map_pow, map_ofNat]
    rw [evτA3_X]
    change evτ a ^ (k - 2) * (2 * ιT (Polynomial.C (2 : E)⁻¹ * U.derivative.derivative)) =
      evτ a ^ (k - 2) * ιT U.derivative.derivative
    rw [map_mul, h2inv_KT]; field_simp [h2KT]
  | r + 3 =>
    simp only [clearedDerivA3, map_mul, map_pow]
    rw [hprol (r + 3) (by omega), ← mul_assoc, ← pow_add, show k - (r + 3) + (r + 3 - 2) = k - 2 by omega]

/-! ### Section 2: Unified `A^3` Char-`p` Differential-Invariant Trajectory Theorem -/

private lemma ker_evτA3_le_I0_of_UE {I0 : Ideal Poly4} [I0.IsPrime]
    (hX3_in : MvPolynomial.X 3 ∈ I0)
    (Esub : IntermediateField L (FractionRing (Poly4 ⧸ I0))) (UE : Polynomial Esub)
    (hUE_eval_xK : Polynomial.aeval
      (mkQuotAlgHomA3 (R := BaseField) I0 (MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X))) UE =
      mkQuotAlgHomA3 (R := BaseField) I0 (MvPolynomial.X 0))
    (hUE_der_xK : Polynomial.aeval
      (mkQuotAlgHomA3 (R := BaseField) I0 (MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X))) UE.derivative =
      mkQuotAlgHomA3 (R := BaseField) I0 (MvPolynomial.X 1))
    (hUE_der2_xK : Polynomial.aeval
      (mkQuotAlgHomA3 (R := BaseField) I0 (MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X)))
        (Polynomial.C (2 : Esub)⁻¹ * UE.derivative.derivative) =
      mkQuotAlgHomA3 (R := BaseField) I0 (MvPolynomial.X 2)) :
    RingHom.ker (evτA3 Esub UE) ≤ I0 := by
  classical
  let Q0 := Poly4 ⧸ I0
  have : IsDomain Q0 := Ideal.Quotient.isDomain I0
  let K0 := FractionRing Q0
  let mk0 : Poly4 →+* K0 := mkQuotAlgHomA3 (R := BaseField) I0
  have hmk0_eq : ∀ f : Poly4, mk0 f = algebraMap Q0 K0 (Ideal.Quotient.mk I0 f) := fun _ => rfl
  have hmk0_zero : ∀ f : Poly4, mk0 f = 0 ↔ f ∈ I0 := fun f => by
    rw [hmk0_eq, map_eq_zero_iff _ (IsFractionRing.injective Q0 K0), Ideal.Quotient.eq_zero_iff_mem]
  let xB : BaseField := algebraMap (Polynomial L) BaseField Polynomial.X
  let xK : K0 := mk0 (MvPolynomial.C xB)
  let KT := FractionRing (Polynomial Esub)
  let ιT := algebraMap (Polynomial Esub) KT
  let evτ : Poly4 →+* KT := evτA3 Esub UE
  have hX3_ev : evτ (MvPolynomial.X 3) = 0 := by simp [evτ, evτA3, ptTA3]
  have hev_evalPoly4 : ∀ q : MvPolynomial (Fin 4) L, Polynomial.aeval xK (evalPolyE4A3 Esub UE q) = mk0 (embedL4 q) := fun q => by
    induction q using MvPolynomial.induction_on with
    | C b =>
      simp only [evalPolyE4A3, embedL4, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Polynomial.aeval_C, hmk0_eq]
      rw [← IsScalarTower.algebraMap_apply L Esub K0, IsScalarTower.algebraMap_apply L (Polynomial L) BaseField,
        IsScalarTower.algebraMap_apply L BaseField K0]; rfl
    | add p1 p2 h1 h2 => rw [map_add, map_add, map_add, map_add, h1, h2]
    | mul_X p1 i h1 =>
      rw [map_mul, map_mul, map_mul, map_mul, h1]; congr 1
      fin_cases i
      · dsimp only; rw [evalPolyE4A3, embedL4, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']; exact hUE_eval_xK
      · dsimp only; rw [evalPolyE4A3, embedL4, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']; exact hUE_der_xK
      · dsimp only; rw [evalPolyE4A3, embedL4, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']; exact hUE_der2_xK
      · simp [evalPolyE4A3, embedL4, xK, xB, hmk0_eq]
  intro f hf
  let low4 : Poly4 →ₐ[BaseField] Poly4 := MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 0]
  have hlow_zf : ∀ p : Poly4, IsZFree (low4 p) := fun p => by
    induction p using MvPolynomial.induction_on with
    | C c => simp [low4, isZFree_C]
    | add p1 p2 h1 h2 => rw [map_add]; exact isZFree_add h1 h2
    | mul_X p1 i h1 =>
      rw [map_mul]; refine isZFree_mul h1 ?_
      fin_cases i <;> simp [low4]
      · exact fun m hm => by rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; simp
      · exact fun m hm => by rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; simp
      · exact fun m hm => by rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; simp
      · exact isZFree_zero
  have hlow_diff : ∀ p : Poly4, p - low4 p ∈ Ideal.span {MvPolynomial.X 3} := fun p => by
    induction p using MvPolynomial.induction_on with
    | C c => simp [low4]
    | add p1 p2 h1 h2 =>
      rw [map_add, show p1 + p2 - (low4 p1 + low4 p2) = (p1 - low4 p1) + (p2 - low4 p2) by ring]
      exact Ideal.add_mem _ h1 h2
    | mul_X p1 i h1 =>
      rw [map_mul]
      have hi : MvPolynomial.X i - low4 (MvPolynomial.X i) ∈ Ideal.span {MvPolynomial.X 3} := by
        fin_cases i <;> simp [low4]
      rw [show p1 * MvPolynomial.X i - low4 p1 * low4 (MvPolynomial.X i) =
        (p1 - low4 p1) * MvPolynomial.X i + low4 p1 * (MvPolynomial.X i - low4 (MvPolynomial.X i)) by ring]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ h1) (Ideal.mul_mem_left _ _ hi)
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp (hlow_diff f)
  have hlow_ker : evτ (low4 f) = 0 := by
    have h1 := congrArg evτ (show low4 f = f - MvPolynomial.X 3 * t by rw [← ht]; ring)
    rw [map_sub, map_mul, RingHom.mem_ker.mp hf, hX3_ev, zero_mul, sub_zero] at h1; exact h1
  have hcf : ∀ u ∈ (low4 f).support, ∃ num den : Polynomial L, den ≠ 0 ∧
      algebraMap (Polynomial L) BaseField den * (low4 f).coeff u = algebraMap (Polynomial L) BaseField num := fun u _ => by
    obtain ⟨⟨num, den, hden⟩, hmk⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial L)) ((low4 f).coeff u)
    exact ⟨num, den, mem_nonZeroDivisors_iff_ne_zero.mp hden, by rw [← hmk]; exact IsLocalization.mk'_spec' BaseField num ⟨den, hden⟩⟩
  choose num den hden_ne hden_eq using fun u : (low4 f).support => hcf u.1 u.2
  let D : Polynomial L := ∏ u ∈ (low4 f).support.attach, den u
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u _ => hden_ne u
  let coeffP (u : (low4 f).support) : Polynomial L := (∏ v ∈ (low4 f).support.attach.erase u, den v) * num u
  have hcoeffP_eq : ∀ u : (low4 f).support,
      algebraMap (Polynomial L) BaseField D * (low4 f).coeff u.1 = algebraMap (Polynomial L) BaseField (coeffP u) := fun u => by
    dsimp only [D, coeffP]
    rw [(Finset.prod_erase_mul _ _ (Finset.mem_attach _ u)).symm, map_mul, mul_assoc, hden_eq u, ← map_mul]
  let f0 : MvPolynomial (Fin 4) L :=
    ∑ u ∈ (low4 f).support.attach,
      ∑ i ∈ (coeffP u).support, MvPolynomial.monomial (u.1 + Finsupp.single 3 i) ((coeffP u).coeff i)
  have hf0_eq : MvPolynomial.C (algebraMap (Polynomial L) BaseField D) * low4 f = embedL4 f0 := by
    dsimp only [f0]; rw [map_sum]
    conv_lhs => rw [← (low4 f).support_sum_monomial_coeff, Finset.mul_sum, ← Finset.sum_attach (low4 f).support]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_sum, MvPolynomial.C_mul_monomial, hcoeffP_eq u]
    have hpoly_eq : algebraMap (Polynomial L) BaseField (coeffP u) =
        ∑ i ∈ (coeffP u).support, algebraMap L BaseField ((coeffP u).coeff i) * xB ^ i := by
      conv_lhs => rw [(coeffP u).as_sum_support_C_mul_X_pow]
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_mul, map_pow]; rfl
    rw [hpoly_eq, map_sum (MvPolynomial.monomial u.1)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hu3 : u.1 3 = 0 := hlow_zf f u.1 u.2
    rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, map_mul,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      Fin.prod_univ_four, Fin.prod_univ_four, hu3, pow_zero, mul_one]
    simp only [embedL4, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, map_mul, map_pow, MvPolynomial.eval₂Hom_X',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Finsupp.add_apply, Finsupp.single_apply,
      Fin.reduceEq, ite_true, ite_false, add_zero, zero_add, hu3]
    ring
  have hPoly_f0 : evalPolyE4A3 Esub UE f0 = 0 :=
    (map_eq_zero_iff ιT (IsFractionRing.injective (Polynomial Esub) KT)).mp
      (by rw [← evτA3_embedL4 UE f0, ← hf0_eq, map_mul, hlow_ker, mul_zero])
  have hmk_f0 : mk0 (MvPolynomial.C (algebraMap (Polynomial L) BaseField D) * low4 f) = 0 := by
    rw [hf0_eq, ← hev_evalPoly4 f0, hPoly_f0, map_zero]
  have hDB_ne : algebraMap (Polynomial L) BaseField D ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial L) BaseField)).mpr hD_ne
  have hD_mk_ne : mk0 (MvPolynomial.C (algebraMap (Polynomial L) BaseField D)) ≠ 0 := mt (hmk0_zero _).mp fun h =>
    (inferInstance : I0.IsPrime).ne_top (Ideal.eq_top_of_isUnit_mem I0 h ((isUnit_iff_ne_zero.mpr hDB_ne).map MvPolynomial.C))
  have hlow_I0 : low4 f ∈ I0 := (hmk0_zero _).mp ((mul_eq_zero.mp (by rwa [map_mul] at hmk_f0)).resolve_left hD_mk_ne)
  have hsum := I0.add_mem (Ideal.mul_mem_right t I0 hX3_in) hlow_I0
  rwa [← ht, sub_add_cancel] at hsum

private lemma evτA3_fracLift_surjective {K0 : Type*} [Field K0] [Algebra L K0]
    {k : ℕ} (hkp : k < p7000) {a Fp : Poly4}
    (c : Fin (k + 1) → K0)
    (Esub : IntermediateField L K0) (hEsub : Esub = IntermediateField.adjoin L (Set.range c))
    (cE : Fin (k + 1) → Esub) (hcE : ∀ j, (cE j : K0) = c j)
    (UE : Polynomial Esub) (hUE_deg : UE.natDegree ≤ k) (hUE_coeff : ∀ j : Fin (k + 1), UE.coeff j.1 = cE j)
    (hevτ_cl : ∀ r : ℕ, r ≤ k →
      evτA3 Esub UE (clearedDerivA3 a Fp k r) =
        evτA3 Esub UE a ^ (k - 2) * algebraMap (Polynomial Esub) (FractionRing (Polynomial Esub)) (Polynomial.derivative^[r] UE))
    (hevτ_a_ne : evτA3 Esub UE a ≠ 0) :
    Function.Surjective (letI : (RingHom.ker (evτA3 Esub UE)).IsPrime := RingHom.ker_isPrime (evτA3 Esub UE)
      fracLiftQuotA3 (RingHom.ker (evτA3 Esub UE)) (evτA3 Esub UE)
        (fun _ hf => RingHom.mem_ker.mp hf) (fun _ hf => RingHom.mem_ker.mpr hf)) := by
  classical
  let KT := FractionRing (Polynomial Esub)
  let ιT := algebraMap (Polynomial Esub) KT
  let evτ : Poly4 →+* KT := evτA3 Esub UE
  let Pτ : Ideal Poly4 := RingHom.ker evτ
  have : Pτ.IsPrime := RingHom.ker_isPrime evτ
  have : IsDomain (Poly4 ⧸ Pτ) := Ideal.Quotient.isDomain Pτ
  have : CharP L p7000 := charP_of_injective_algebraMap (algebraMap K L).injective p7000
  have : CharP Esub p7000 := charP_of_injective_algebraMap (algebraMap L Esub).injective p7000
  have hevτ_a_ne' : evτ a ≠ 0 := hevτ_a_ne
  let xB : BaseField := algebraMap (Polynomial L) BaseField Polynomial.X
  have hPτ_mem : ∀ x, x ∈ Pτ → evτ x = 0 := fun _ hf => RingHom.mem_ker.mp hf
  have hPτ_ker : ∀ x, evτ x = 0 → x ∈ Pτ := fun _ hf => RingHom.mem_ker.mpr hf
  let evτK : FractionRing (Poly4 ⧸ Pτ) →+* KT := fracLiftQuotA3 Pτ evτ hPτ_mem hPτ_ker
  let Rng : Subfield KT := evτK.fieldRange
  have hmk_mem : ∀ f : Poly4, evτ f ∈ Rng := fun f =>
    RingHom.mem_fieldRange.mpr ⟨algebraMap (Poly4 ⧸ Pτ) _ (Ideal.Quotient.mk Pτ f), fracLiftQuotA3_mk Pτ evτ hPτ_mem hPτ_ker f⟩
  have hT_mem : ιT Polynomial.X ∈ Rng := by
    rw [show ιT Polynomial.X = evτ (MvPolynomial.C xB) by
      dsimp only [evτ, xB, ιT]; rw [evτA3_C, embBTA3_poly, Polynomial.map_X]]
    exact hmk_mem _
  have hL_mem : ∀ b : L, ιT (Polynomial.C (algebraMap L Esub b)) ∈ Rng := fun b => by
    rw [show ιT (Polynomial.C (algebraMap L Esub b)) = evτ (MvPolynomial.C (algebraMap L BaseField b)) by
      dsimp only [evτ, ιT]; rw [evτA3_C]
      change _ = embBTA3 Esub (algebraMap (Polynomial L) BaseField (Polynomial.C b))
      rw [embBTA3_poly, Polynomial.map_C]]
    exact hmk_mem _
  have hfac : ∀ n : ℕ, evτ (MvPolynomial.C ((n.factorial : ℕ) : BaseField)⁻¹) = ιT (Polynomial.C ((n.factorial : ℕ) : Esub)⁻¹) := fun n => by
    dsimp only [evτ, ιT]; rw [evτA3_C, map_inv₀, map_natCast,
      show algebraMap (Polynomial Esub) KT (Polynomial.C ((n.factorial : ℕ) : Esub)⁻¹) =
        ((algebraMap (Polynomial Esub) KT).comp Polynomial.C) ((n.factorial : ℕ) : Esub)⁻¹ from rfl,
      map_inv₀, map_natCast]
  have hx : evτ (MvPolynomial.C (-xB)) = ιT (-Polynomial.X) := by
    dsimp only [evτ, xB, ιT]; rw [evτA3_C, map_neg, embBTA3_poly, Polynomial.map_X, map_neg]
  have hc_mem : ∀ j : Fin (k + 1), ιT (Polynomial.C (cE j)) ∈ Rng := fun j => by
    have hev_cnum : evτ (coeffNumA3 a Fp k j.1) = evτ a ^ (k - 2) * ιT (Polynomial.C (UE.coeff j.1)) := by
      dsimp only [coeffNumA3]; rw [map_mul, map_sum, hfac j.1]
      have hs : ∑ m ∈ Finset.range (k + 1 - j.1),
          evτ (MvPolynomial.C ((-xB) ^ m * ((m.factorial : ℕ) : BaseField)⁻¹) * clearedDerivA3 a Fp k (j.1 + m)) =
          evτ a ^ (k - 2) * ιT (∑ m ∈ Finset.range (k + 1 - j.1),
            (-Polynomial.X) ^ m * Polynomial.C ((m.factorial : ℕ) : Esub)⁻¹ * Polynomial.derivative^[j.1 + m] UE) := by
        rw [map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm => ?_
        rw [map_mul, hevτ_cl (j.1 + m) (by rw [Finset.mem_range] at hm; omega),
          MvPolynomial.C_mul, MvPolynomial.C_pow, map_mul, map_pow, hx, hfac m, map_mul, map_mul, map_pow]
        exact mul_left_comm _ _ _
      rw [hs, mul_left_comm]
      congr 1; rw [← map_mul, poly_taylor_recover_coeffA3 hkp UE hUE_deg j.1 (Nat.lt_succ_iff.mp j.2)]
    have heq_c : evτ (coeffNumA3 a Fp k j.1) * (evτ (a ^ (k - 2)))⁻¹ = ιT (Polynomial.C (cE j)) := by
      rw [hev_cnum, hUE_coeff j, map_pow]; field_simp [hevτ_a_ne']
    rw [← heq_c]; exact Rng.mul_mem (hmk_mem _) (Rng.inv_mem (hmk_mem _))
  let ιC : Esub →+* KT := ιT.comp Polynomial.C
  have hEsub_all : ∀ e : Esub, ιC e ∈ Rng := by
    let S1 : Subfield Esub := Rng.comap ιC
    let S0 : IntermediateField L K0 :=
      { S1.map Esub.val.toRingHom with
        algebraMap_mem' := fun b => ⟨algebraMap L Esub b, hL_mem b, AlgHom.commutes Esub.val b⟩ }
    have hle : Esub ≤ S0 := by
      rw [hEsub]; exact IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨j, rfl⟩; exact ⟨cE j, hc_mem j, hcE j⟩)
    intro e; obtain ⟨e', he'S1, he'_eq⟩ := hle e.2; exact (Subtype.ext he'_eq : e' = e) ▸ he'S1
  have hpoly_mem : ∀ p : Polynomial Esub, ιT p ∈ Rng := fun p => by
    induction p using Polynomial.induction_on' with
    | add p1 p2 h1 h2 => rw [ιT.map_add]; exact Rng.add_mem h1 h2
    | monomial n b => rw [← Polynomial.C_mul_X_pow_eq_monomial, ιT.map_mul, ιT.map_pow]; exact Rng.mul_mem (hEsub_all b) (Rng.pow_mem hT_mem n)
  intro z; refine Localization.induction_on z fun ⟨num, den⟩ => ?_
  have hb_ne : ιT den.1 ≠ 0 := (map_ne_zero_iff ιT (IsFractionRing.injective (Polynomial Esub) KT)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp den.2)
  have hmk : Localization.mk num den = ιT num * (ιT den.1)⁻¹ := by
    rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one]; congr 1; apply mul_left_cancel₀ hb_ne
    rw [mul_inv_cancel₀ hb_ne, ← map_one ιT]; exact IsLocalization.mk'_spec' KT (1 : Polynomial Esub) den
  rw [hmk]; exact Rng.mul_mem (hpoly_mem num) (Rng.inv_mem (hpoly_mem den.1))

private lemma alg_K0_over_Esub_A3 {I0 : Ideal Poly4} [I0.IsPrime]
    (hX3_in : MvPolynomial.X 3 ∈ I0)
    (Esub : IntermediateField L (FractionRing (Poly4 ⧸ I0))) (UE : Polynomial Esub)
    (halg : IsAlgebraic Esub
      (mkQuotAlgHomA3 (R := BaseField) I0 (MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X))))
    (hUE_eval_xK : Polynomial.aeval
      (mkQuotAlgHomA3 (R := BaseField) I0 (MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X))) UE =
      mkQuotAlgHomA3 (R := BaseField) I0 (MvPolynomial.X 0))
    (hUE_der_xK : Polynomial.aeval
      (mkQuotAlgHomA3 (R := BaseField) I0 (MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X))) UE.derivative =
      mkQuotAlgHomA3 (R := BaseField) I0 (MvPolynomial.X 1))
    (hUE_der2_xK : Polynomial.aeval
      (mkQuotAlgHomA3 (R := BaseField) I0 (MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X)))
        (Polynomial.C (2 : Esub)⁻¹ * UE.derivative.derivative) =
      mkQuotAlgHomA3 (R := BaseField) I0 (MvPolynomial.X 2)) :
    Algebra.IsAlgebraic Esub (FractionRing (Poly4 ⧸ I0)) := by
  let Q0 := Poly4 ⧸ I0
  have : IsDomain Q0 := Ideal.Quotient.isDomain I0
  let K0 := FractionRing Q0
  let mk0 : Poly4 →+* K0 := mkQuotAlgHomA3 (R := BaseField) I0
  have hmk0_eq : ∀ f : Poly4, mk0 f = algebraMap Q0 K0 (Ideal.Quotient.mk I0 f) := fun _ => rfl
  have hmk0_zero : ∀ f : Poly4, mk0 f = 0 ↔ f ∈ I0 := fun f => by
    rw [hmk0_eq, map_eq_zero_iff _ (IsFractionRing.injective Q0 K0), Ideal.Quotient.eq_zero_iff_mem]
  let xB : BaseField := algebraMap (Polynomial L) BaseField Polynomial.X
  let xK : K0 := mk0 (MvPolynomial.C xB)
  have hgens : ∀ f : Poly4, IsAlgebraic Esub (mk0 f) := by
    intro f; induction f using MvPolynomial.induction_on with
    | C b =>
      refine Localization.induction_on b fun ⟨num, den⟩ => ?_
      have hpoly : ∀ s : Polynomial L, IsAlgebraic Esub (mk0 (MvPolynomial.C (algebraMap (Polynomial L) BaseField s))) := fun s => by
        induction s using Polynomial.induction_on' with
        | add s1 s2 h1 h2 => rw [map_add, map_add, map_add]; exact h1.add h2
        | monomial n b =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, map_mul, map_pow]
          have hbL : mk0 (MvPolynomial.C (algebraMap (Polynomial L) BaseField (Polynomial.C b))) =
              algebraMap Esub K0 (algebraMap L Esub b) := by
            rw [← IsScalarTower.algebraMap_apply L Esub K0, hmk0_eq, IsScalarTower.algebraMap_apply L Q0 K0]; rfl
          rw [hbL]; exact (isAlgebraic_algebraMap (algebraMap L Esub b)).mul (halg.pow n)
      have hden_ne : mk0 (MvPolynomial.C (algebraMap (Polynomial L) BaseField den.1)) ≠ 0 := by
        have hdB : algebraMap (Polynomial L) BaseField den.1 ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial L) BaseField)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp den.2)
        exact (isUnit_iff_ne_zero.mpr hdB |>.map (mk0.comp MvPolynomial.C)).ne_zero
      have hmk : mk0 (MvPolynomial.C (Localization.mk num den)) =
          mk0 (MvPolynomial.C (algebraMap (Polynomial L) BaseField num)) *
            (mk0 (MvPolynomial.C (algebraMap (Polynomial L) BaseField den.1)))⁻¹ := by
        rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one, map_mul, map_mul]
        congr 1; apply mul_left_cancel₀ hden_ne
        rw [mul_inv_cancel₀ hden_ne, ← map_mul, ← map_mul, IsLocalization.mk'_spec', map_one, map_one, map_one]
      rw [hmk]; exact (hpoly num).mul (hpoly den.1).inv
    | add f1 f2 h1 h2 => rw [map_add]; exact h1.add h2
    | mul_X f1 i h1 =>
      rw [map_mul]; refine h1.mul ?_
      have haev : ∀ p : Polynomial Esub, IsAlgebraic Esub (Polynomial.aeval xK p) := fun p => by
        induction p using Polynomial.induction_on' with
        | add p1 p2 h1 h2 => rw [map_add]; exact h1.add h2
        | monomial n c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
          exact (isAlgebraic_algebraMap c).mul (halg.pow n)
      fin_cases i
      · exact hUE_eval_xK ▸ haev UE
      · exact hUE_der_xK ▸ haev UE.derivative
      · exact hUE_der2_xK ▸ haev (Polynomial.C (2 : Esub)⁻¹ * UE.derivative.derivative)
      · change IsAlgebraic Esub (mk0 (MvPolynomial.X 3))
        rw [(hmk0_zero _).mpr hX3_in]; exact isAlgebraic_zero
  refine ⟨fun z => ?_⟩; refine Localization.induction_on z fun ⟨num, den⟩ => ?_
  obtain ⟨fa, rfl⟩ := Ideal.Quotient.mk_surjective num; obtain ⟨fb, hfb⟩ := Ideal.Quotient.mk_surjective den.1
  rw [fracQuotA3_localization_mk I0 (Ideal.Quotient.mk I0 fa) den, ← hfb]; exact (hgens fa).mul (hgens fb).inv

private lemma evalPolyE5A3_eq_zero_of_alg_xK_A3 {k : ℕ} {R : Poly5s} {a Fp : Poly4}
    (haZ : IsZFree a) (hFZ : IsZFree Fp)
    (hReq : R = emb4to5 a * MvPolynomial.X 3 - emb4to5 Fp)
    {R0 : MvPolynomial (Fin 5) L} {cR : BaseField} (hcR_ne : cR ≠ 0)
    (hR_eq : R = MvPolynomial.C cR * embedL5 R0)
    (hR0_wt : ∀ u ∈ R0.support, u 4 + k * u 0 + (k - 1) * u 1 + (k - 2) * u 2 + (k - 3) * u 3 < p7000)
    {I0 : Ideal Poly4} [I0.IsPrime] (ha_not : a ∉ I0)
    (δQ : (Poly4 ⧸ I0) → FractionRing (Poly4 ⧸ I0))
    (hδQ_add : ∀ x y, δQ (x + y) = δQ x + δQ y)
    (hδQ_mul : ∀ x y, δQ (x * y) = algebraMap (Poly4 ⧸ I0) _ x * δQ y + algebraMap (Poly4 ⧸ I0) _ y * δQ x)
    (hδ_xK : derivFracA3 δQ hδQ_add hδQ_mul
      (mkQuotAlgHomA3 (R := BaseField) I0 (MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X))) = 1)
    (Esub : IntermediateField L (FractionRing (Poly4 ⧸ I0)))
    (hEsub_const : ∀ z : Esub, derivFracA3 δQ hδQ_add hδQ_mul (algebraMap Esub _ z) = 0)
    (UE : Polynomial Esub) (hUE_deg : UE.natDegree ≤ k)
    (halg : IsAlgebraic Esub
      (mkQuotAlgHomA3 (R := BaseField) I0 (MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X))))
    (hUE_eval_xK : Polynomial.aeval
      (mkQuotAlgHomA3 (R := BaseField) I0 (MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X))) UE =
      mkQuotAlgHomA3 (R := BaseField) I0 (MvPolynomial.X 0))
    (hUE_der_xK : Polynomial.aeval
      (mkQuotAlgHomA3 (R := BaseField) I0 (MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X))) UE.derivative =
      mkQuotAlgHomA3 (R := BaseField) I0 (MvPolynomial.X 1))
    (hUE_der2_xK : Polynomial.aeval
      (mkQuotAlgHomA3 (R := BaseField) I0 (MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X)))
        (Polynomial.C (2 : Esub)⁻¹ * UE.derivative.derivative) =
      mkQuotAlgHomA3 (R := BaseField) I0 (MvPolynomial.X 2))
    (hUE_der3_xK : Polynomial.aeval
      (mkQuotAlgHomA3 (R := BaseField) I0 (MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X)))
        (Polynomial.C (6 : Esub)⁻¹ * Polynomial.derivative^[3] UE) =
      mkQuotAlgHomA3 (R := BaseField) I0 Fp * (mkQuotAlgHomA3 (R := BaseField) I0 a)⁻¹) :
    evalPolyE5A3 Esub UE R0 = 0 := by
  classical
  let Q0 := Poly4 ⧸ I0
  have : IsDomain Q0 := Ideal.Quotient.isDomain I0
  let K0 := FractionRing Q0
  let mk0 : Poly4 →+* K0 := mkQuotAlgHomA3 (R := BaseField) I0
  have hmk0_eq : ∀ f : Poly4, mk0 f = algebraMap Q0 K0 (Ideal.Quotient.mk I0 f) := fun _ => rfl
  have hmk0_zero : ∀ f : Poly4, mk0 f = 0 ↔ f ∈ I0 := fun f => by
    rw [hmk0_eq, map_eq_zero_iff _ (IsFractionRing.injective Q0 K0), Ideal.Quotient.eq_zero_iff_mem]
  have : CharP L p7000 := charP_of_injective_algebraMap (algebraMap K L).injective p7000
  have : CharP Esub p7000 := charP_of_injective_algebraMap (algebraMap L Esub).injective p7000
  let xB : BaseField := algebraMap (Polynomial L) BaseField Polynomial.X
  let xK : K0 := mk0 (MvPolynomial.C xB)
  have ha0 : mk0 a ≠ 0 := mt (hmk0_zero _).mp ha_not
  let m : Polynomial Esub := minpoly Esub xK
  have hm_mon : m.Monic := minpoly.monic halg.isIntegral
  have hm_pos : 0 < m.natDegree := minpoly.natDegree_pos halg.isIntegral
  have hm_der0 : m.derivative = 0 := by
    have hev : Polynomial.aeval xK m.derivative = 0 := by
      rw [← derivFracA3_eval_constPoly δQ hδQ_add hδQ_mul hEsub_const xK hδ_xK m, minpoly.aeval Esub xK, derivFracA3_zero]
    by_contra hne
    have hle : m.natDegree ≤ m.derivative.natDegree := Polynomial.natDegree_le_of_dvd (minpoly.dvd Esub xK hev) hne
    have hlt : m.derivative.natDegree < m.natDegree := Polynomial.natDegree_derivative_lt (by omega)
    omega
  have hm_ge_p : p7000 ≤ m.natDegree := by
    have hc := congrArg (fun q : Polynomial Esub => q.coeff (m.natDegree - 1)) hm_der0
    rw [Polynomial.coeff_zero, Polynomial.coeff_derivative, Nat.sub_add_cancel hm_pos,
      show m.coeff m.natDegree = 1 from hm_mon.leadingCoeff, one_mul,
      ← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hm_pos] at hc
    exact Nat.le_of_dvd hm_pos ((CharP.cast_eq_zero_iff Esub p7000 m.natDegree).mp hc)
  let ev5K0 : Poly5s →+* K0 := MvPolynomial.eval₂Hom (algebraMap BaseField K0)
    ![mk0 (MvPolynomial.X 0), mk0 (MvPolynomial.X 1), mk0 (MvPolynomial.X 2), mk0 Fp * (mk0 a)⁻¹, 0]
  have hev5_emb4 : ∀ f : Poly4, IsZFree f → ev5K0 (emb4to5 f) = mk0 f := fun f hfZ => by
    conv_lhs => rw [← f.support_sum_monomial_coeff, map_sum, map_sum]
    conv_rhs => rw [← f.support_sum_monomial_coeff, map_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu3 : u 3 = 0 := hfZ u hu
    rw [MvPolynomial.monomial_eq, map_mul, map_mul, map_mul,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _), Fin.prod_univ_four,
      hu3, pow_zero, mul_one]
    simp only [map_mul, map_pow, emb4to5, MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq,
      ev5K0, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rfl
  have hev5_R : ev5K0 R = 0 := by
    rw [hReq, map_sub, map_mul, hev5_emb4 a haZ, hev5_emb4 Fp hFZ]
    have hX3 : ev5K0 (MvPolynomial.X 3) = mk0 Fp * (mk0 a)⁻¹ := MvPolynomial.eval₂Hom_X' _ _ 3
    rw [hX3]; field_simp [ha0]; ring
  have hev_evalPoly5 : ∀ q : MvPolynomial (Fin 5) L, Polynomial.aeval xK (evalPolyE5A3 Esub UE q) = ev5K0 (embedL5 q) := fun q => by
    induction q using MvPolynomial.induction_on with
    | C b =>
      simp only [evalPolyE5A3, embedL5, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Polynomial.aeval_C, ev5K0]
      rw [← IsScalarTower.algebraMap_apply L Esub K0, IsScalarTower.algebraMap_apply L (Polynomial L) BaseField,
        IsScalarTower.algebraMap_apply L BaseField K0]; rfl
    | add p1 p2 h1 h2 => rw [map_add, map_add, map_add, map_add, h1, h2]
    | mul_X p1 i h1 =>
      rw [map_mul, map_mul, map_mul, map_mul, h1]; congr 1
      fin_cases i
      · dsimp only; rw [evalPolyE5A3, embedL5, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
        change Polynomial.aeval xK UE = ev5K0 (MvPolynomial.X 0); rw [MvPolynomial.eval₂Hom_X']; exact hUE_eval_xK
      · dsimp only; rw [evalPolyE5A3, embedL5, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
        change Polynomial.aeval xK UE.derivative = ev5K0 (MvPolynomial.X 1); rw [MvPolynomial.eval₂Hom_X']; exact hUE_der_xK
      · dsimp only; rw [evalPolyE5A3, embedL5, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
        change Polynomial.aeval xK (Polynomial.C (2 : Esub)⁻¹ * UE.derivative.derivative) = ev5K0 (MvPolynomial.X 2)
        rw [MvPolynomial.eval₂Hom_X']; exact hUE_der2_xK
      · dsimp only; rw [evalPolyE5A3, embedL5, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
        change Polynomial.aeval xK (Polynomial.C (6 : Esub)⁻¹ * Polynomial.derivative^[3] UE) = ev5K0 (MvPolynomial.X 3)
        rw [MvPolynomial.eval₂Hom_X']; exact hUE_der3_xK
      · simp [evalPolyE5A3, embedL5, ev5K0, xK, xB, hmk0_eq]; rfl
  have hdeg_lt := evalPolyE5A3_natDegree_lt hUE_deg hR0_wt
  have hax : Polynomial.aeval xK (evalPolyE5A3 Esub UE R0) = 0 := by
    rw [hev_evalPoly5 R0]
    have h0 : ev5K0 (MvPolynomial.C cR * embedL5 R0) = 0 := hR_eq ▸ hev5_R
    rw [map_mul] at h0
    have hc_ne : ev5K0 (MvPolynomial.C cR) ≠ 0 := by
      dsimp only [ev5K0]; rw [MvPolynomial.eval₂Hom_C]
      exact (map_ne_zero_iff _ (RingHom.injective _)).mpr hcR_ne
    exact (mul_eq_zero.mp h0).resolve_left hc_ne
  by_contra hne
  have hle : m.natDegree ≤ (evalPolyE5A3 Esub UE R0).natDegree :=
    Polynomial.natDegree_le_of_dvd (minpoly.dvd Esub xK hax) hne
  omega

private lemma ode_T_of_evalPolyE5A3_eq_zero {E : Type*} [Field E] [Algebra L E]
    {R : Poly5s} {a Fp : Poly4} (haZ : IsZFree a) (hFZ : IsZFree Fp)
    (hReq : R = emb4to5 a * MvPolynomial.X 3 - emb4to5 Fp)
    {R0 : MvPolynomial (Fin 5) L} {cR : BaseField}
    (hR_eq : R = MvPolynomial.C cR * embedL5 R0)
    (UE : Polynomial E) (hΦR_zero : evalPolyE5A3 E UE R0 = 0) :
    evτA3 E UE a * algebraMap (Polynomial E) (FractionRing (Polynomial E)) (Polynomial.derivative^[3] UE) =
      evτA3 E UE (6 * Fp) := by
  let KT := FractionRing (Polynomial E)
  let ιT := algebraMap (Polynomial E) KT
  let evτ : Poly4 →+* KT := evτA3 E UE
  let evτ5 : Poly5s →+* KT := MvPolynomial.eval₂Hom (embBTA3 E)
    ![ιT UE, ιT UE.derivative, ιT (Polynomial.C (2 : E)⁻¹ * UE.derivative.derivative),
      ιT (Polynomial.C (6 : E)⁻¹ * Polynomial.derivative^[3] UE), 0]
  have hevτ5_emb4 : ∀ f : Poly4, IsZFree f → evτ5 (emb4to5 f) = evτ f := fun f hfZ => by
    conv_lhs => rw [← f.support_sum_monomial_coeff, map_sum, map_sum]
    conv_rhs => rw [← f.support_sum_monomial_coeff, map_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu3 : u 3 = 0 := hfZ u hu
    rw [MvPolynomial.monomial_eq, map_mul, map_mul, map_mul,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _), Fin.prod_univ_four,
      hu3, pow_zero, mul_one, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul,
      map_pow, map_pow, map_pow, map_pow, map_pow, map_pow, map_pow, map_pow, map_pow]
    simp only [emb4to5, MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq,
      evτ5, evτ, evτA3, ptTA3, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ιT, KT]
  have hevτ5_embedL5 : ∀ q : MvPolynomial (Fin 5) L, evτ5 (embedL5 q) = ιT (evalPolyE5A3 E UE q) := fun q => by
    induction q using MvPolynomial.induction_on with
    | C b =>
      simp only [embedL5, evalPolyE5A3, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, evτ5, ιT]
      change embBTA3 E (algebraMap (Polynomial L) BaseField (Polynomial.C b)) = _
      rw [embBTA3_poly, Polynomial.map_C]
    | add p1 p2 h1 h2 => rw [map_add, map_add, map_add, map_add, h1, h2]
    | mul_X p1 i h1 =>
      rw [map_mul, map_mul, map_mul, map_mul, h1]; congr 1
      fin_cases i
      · simp [evτ5, embedL5, evalPolyE5A3, ιT]
      · simp [evτ5, embedL5, evalPolyE5A3, ιT]
      · simp [evτ5, embedL5, evalPolyE5A3, ιT]
      · simp [evτ5, embedL5, evalPolyE5A3, ιT]
      · dsimp only
        rw [embedL5, evalPolyE5A3, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
        change evτ5 (MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X)) = ιT Polynomial.X
        dsimp only [evτ5, ιT]; rw [MvPolynomial.eval₂Hom_C, embBTA3_poly, Polynomial.map_X]
  have hR0_T : evτ5 R = 0 := by rw [hR_eq, map_mul, hevτ5_embedL5, hΦR_zero, map_zero, mul_zero]
  rw [hReq, map_sub, map_mul, hevτ5_emb4 a haZ, hevτ5_emb4 Fp hFZ] at hR0_T
  have hX3 : evτ5 (MvPolynomial.X 3) = ιT (Polynomial.C (6 : E)⁻¹ * Polynomial.derivative^[3] UE) :=
    MvPolynomial.eval₂Hom_X' _ _ 3
  rw [hX3, map_mul, sub_eq_zero] at hR0_T
  have h6E : (6 : E) ≠ 0 := by
    rw [show (6 : E) = algebraMap L E 6 by rw [map_ofNat]]
    exact (map_ne_zero_iff (algebraMap L E) (RingHom.injective _)).mpr (by
      rw [show (6 : L) = algebraMap K L 6 by rw [map_ofNat]]; exact (map_ne_zero_iff _ (RingHom.injective _)).mpr (by decide))
  have h6KT : (6 : KT) ≠ 0 := by
    rw [show (6 : KT) = ιT (Polynomial.C (6 : E)) by rw [map_ofNat, map_ofNat]]
    exact (map_ne_zero_iff ιT (IsFractionRing.injective (Polynomial E) KT)).mpr (Polynomial.C_ne_zero.mpr h6E)
  have h6inv : ιT (Polynomial.C (6 : E)⁻¹) = (6 : KT)⁻¹ := by
    apply mul_left_cancel₀ h6KT
    rw [mul_inv_cancel₀ h6KT, show (6 : KT) = ιT (Polynomial.C (6 : E)) by rw [map_ofNat, map_ofNat],
      ← map_mul, ← map_mul, mul_inv_cancel₀ h6E, map_one, map_one]
  rw [h6inv] at hR0_T
  calc evτ a * ιT (Polynomial.derivative^[3] UE)
      = (6 : KT) * (evτ a * ((6 : KT)⁻¹ * ιT (Polynomial.derivative^[3] UE))) := by
          rw [mul_left_comm (6 : KT), ← mul_assoc (6 : KT), mul_inv_cancel₀ h6KT, one_mul]
    _ = (6 : KT) * evτ Fp := congrArg ((6 : KT) * ·) hR0_T
    _ = evτ (6 * Fp) := by rw [map_mul, map_ofNat]

private lemma trdeg_fractionRing_poly_towerA3.{u} {L0 E : Type u} [Field L0] [Field E] [Algebra L0 E] :
    Algebra.trdeg L0 (FractionRing (Polynomial E)) = Algebra.trdeg L0 E + 1 := by
  have : FaithfulSMul L0 E := faithfulSMul_of_inj L0 E (algebraMap L0 E).injective
  have : FaithfulSMul E (FractionRing (Polynomial E)) :=
    faithfulSMul_of_inj E _ (algebraMap E (FractionRing (Polynomial E))).injective
  have h1 := trdeg_add_eq (A := FractionRing (Polynomial E)) L0 E
  rw [trdeg_fractionRing_polynomialA3 E] at h1
  exact h1.symm

private lemma transcendental_xK_of_invariant_flowA3 {k r : ℕ} (hkp : k < p7000) (hk3 : 3 ≤ k)
    {R : Poly5s} {a Fp : Poly4}
    (haZ : IsZFree a) (hFZ : IsZFree Fp) (haE : ∀ m ∈ a.support, m 2 = 0)
    (hReq : R = emb4to5 a * MvPolynomial.X 3 - emb4to5 Fp)
    (hwtR : TrueWeightLT5 R k p7000)
    {I0 : Ideal Poly4} [I0.IsPrime]
    (hX3_in : MvPolynomial.X 3 ∈ I0)
    (ha_not : a ∉ I0)
    (hI0_dim : (MvPolynomial.affineHilbertPolynomial I0).natDegree = r)
    (hdrop : ∀ (Pτ : Ideal Poly4), Pτ.IsPrime → MvPolynomial.X 3 ∈ Pτ → Pτ ≤ I0 →
      (∀ f ∈ Pτ, flowA3 a Fp f ∈ Pτ) →
      prolong3 a Fp (k + 1) ∈ Pτ →
      (MvPolynomial.affineHilbertPolynomial Pτ).natDegree ≤ r)
    (δQ : (Poly4 ⧸ I0) → FractionRing (Poly4 ⧸ I0))
    (hδQ_add : ∀ x y, δQ (x + y) = δQ x + δQ y)
    (hδQ_mul : ∀ x y, δQ (x * y) = algebraMap (Poly4 ⧸ I0) _ x * δQ y + algebraMap (Poly4 ⧸ I0) _ y * δQ x)
    (hδ_xK : derivFracA3 δQ hδQ_add hδQ_mul
      (mkQuotAlgHomA3 (R := BaseField) I0 (MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X))) = 1)
    (c : Fin (k + 1) → FractionRing (Poly4 ⧸ I0))
    (Esub : IntermediateField L (FractionRing (Poly4 ⧸ I0)))
    (hEsub : Esub = IntermediateField.adjoin L (Set.range c))
    (hEsub_const : ∀ z : Esub, derivFracA3 δQ hδQ_add hδQ_mul (algebraMap Esub _ z) = 0)
    (cE : Fin (k + 1) → Esub) (hcE : ∀ j, (cE j : FractionRing (Poly4 ⧸ I0)) = c j)
    (UE : Polynomial Esub) (hUE_deg : UE.natDegree ≤ k) (hUE_coeff : ∀ j : Fin (k + 1), UE.coeff j.1 = cE j)
    (hUE_eval_xK : Polynomial.aeval
      (mkQuotAlgHomA3 (R := BaseField) I0 (MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X))) UE =
      mkQuotAlgHomA3 (R := BaseField) I0 (MvPolynomial.X 0))
    (hUE_der_xK : Polynomial.aeval
      (mkQuotAlgHomA3 (R := BaseField) I0 (MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X))) UE.derivative =
      mkQuotAlgHomA3 (R := BaseField) I0 (MvPolynomial.X 1))
    (hUE_der2_xK : Polynomial.aeval
      (mkQuotAlgHomA3 (R := BaseField) I0 (MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X)))
        (Polynomial.C (2 : Esub)⁻¹ * UE.derivative.derivative) =
      mkQuotAlgHomA3 (R := BaseField) I0 (MvPolynomial.X 2))
    (hUE_der3_xK : Polynomial.aeval
      (mkQuotAlgHomA3 (R := BaseField) I0 (MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X)))
        (Polynomial.C (6 : Esub)⁻¹ * Polynomial.derivative^[3] UE) =
      mkQuotAlgHomA3 (R := BaseField) I0 Fp * (mkQuotAlgHomA3 (R := BaseField) I0 a)⁻¹) :
    Transcendental Esub (mkQuotAlgHomA3 (R := BaseField) I0 (MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X))) := by
  classical
  let K0 := FractionRing (Poly4 ⧸ I0)
  intro halg
  obtain ⟨R0, cR, hcR_ne, hR_eq, hR0_wt⟩ := hwtR
  have hΦR_zero := evalPolyE5A3_eq_zero_of_alg_xK_A3 haZ hFZ hReq hcR_ne hR_eq hR0_wt ha_not
    δQ hδQ_add hδQ_mul hδ_xK Esub hEsub_const UE hUE_deg halg hUE_eval_xK hUE_der_xK hUE_der2_xK hUE_der3_xK
  have hODE_T := ode_T_of_evalPolyE5A3_eq_zero haZ hFZ hReq hR_eq UE hΦR_zero
  let KT := FractionRing (Polynomial Esub)
  let evτ : Poly4 →+* KT := evτA3 Esub UE
  obtain ⟨hevτ_flow, hevτ_prol, hevτ_cl⟩ := evalT_flowA3_and_prolong3 haE hk3 UE hODE_T
  let Pτ : Ideal Poly4 := RingHom.ker evτ
  have hPτ_prime : Pτ.IsPrime := RingHom.ker_isPrime evτ
  have hX3_Pτ : MvPolynomial.X 3 ∈ Pτ := by change evτ (MvPolynomial.X 3) = 0; simp [evτ, evτA3, ptTA3]
  have hPτ_le_I0 : Pτ ≤ I0 := ker_evτA3_le_I0_of_UE hX3_in Esub UE hUE_eval_xK hUE_der_xK hUE_der2_xK
  have hP_Pτ : prolong3 a Fp (k + 1) ∈ Pτ := by
    change evτ (prolong3 a Fp (k + 1)) = 0
    rw [hevτ_prol (k + 1) (by omega),
      Polynomial.iterate_derivative_eq_zero (lt_of_le_of_lt hUE_deg (Nat.lt_succ_self k)), map_zero, mul_zero]
  have hPτ_dim_le : (MvPolynomial.affineHilbertPolynomial Pτ).natDegree ≤ r :=
    hdrop Pτ hPτ_prime hX3_Pτ hPτ_le_I0 hevτ_flow hP_Pτ
  have hevτ_a_ne : evτ a ≠ 0 := fun h0 => ha_not (hPτ_le_I0 (RingHom.mem_ker.mpr h0))
  have hPτ_mem : ∀ x, x ∈ Pτ → evτ x = 0 := fun _ hf => RingHom.mem_ker.mp hf
  have hPτ_ker : ∀ x, evτ x = 0 → x ∈ Pτ := fun _ hf => RingHom.mem_ker.mpr hf
  have hsurj : Function.Surjective (fracLiftQuotA3 Pτ evτ hPτ_mem hPτ_ker) :=
    evτA3_fracLift_surjective hkp c Esub hEsub cE hcE UE hUE_deg hUE_coeff hevτ_cl hevτ_a_ne
  have hK0_eq : Algebra.trdeg L K0 = ((1 + r : ℕ) : Cardinal) := by
    have : FaithfulSMul L BaseField := faithfulSMul_of_inj L BaseField (algebraMap L BaseField).injective
    have : FaithfulSMul BaseField K0 := faithfulSMul_of_inj BaseField K0 (algebraMap BaseField K0).injective
    have h1 := trdeg_add_eq (A := K0) L BaseField
    rw [trdeg_fractionRing_polynomialA3 L, trdeg_fractionRing_quotientA3 (inferInstance : I0.IsPrime), hI0_dim] at h1
    rw [← h1]; push_cast; rfl
  have hK0_alg_Esub : Algebra.IsAlgebraic Esub K0 :=
    alg_K0_over_Esub_A3 hX3_in Esub UE halg hUE_eval_xK hUE_der_xK hUE_der2_xK
  have hEsub_trdeg : Algebra.trdeg L Esub = ((1 + r : ℕ) : Cardinal) := by
    have : FaithfulSMul L Esub := faithfulSMul_of_inj L Esub (algebraMap L Esub).injective
    have : FaithfulSMul Esub K0 := faithfulSMul_of_inj Esub K0 (algebraMap Esub K0).injective
    have h1 := trdeg_add_eq (A := K0) L Esub
    have h0 : Algebra.trdeg Esub K0 = 0 := trdeg_eq_zero
    rw [h0, add_zero] at h1; rw [h1, hK0_eq]
  have hKT_trdeg : Algebra.trdeg L KT = ((2 + r : ℕ) : Cardinal) := by
    dsimp only [KT]
    rw [trdeg_fractionRing_poly_towerA3, hEsub_trdeg]
    push_cast; ring
  have heq_tr : Algebra.trdeg L (FractionRing (Poly4 ⧸ Pτ)) = Algebra.trdeg L KT :=
    trdeg_eq_of_fracLiftQuotA3 Pτ evτ hPτ_mem hPτ_ker hsurj fun b => by
      dsimp only [evτ]; rw [evτA3_C]
      change embBTA3 Esub (algebraMap (Polynomial L) BaseField (Polynomial.C b)) = _
      rw [embBTA3_poly, Polynomial.map_C, IsScalarTower.algebraMap_apply L Esub KT,
        IsScalarTower.algebraMap_apply Esub (Polynomial Esub) KT, Polynomial.algebraMap_eq]
  have hKτ_le : Algebra.trdeg L (FractionRing (Poly4 ⧸ Pτ)) ≤ ((1 + r : ℕ) : Cardinal) := by
    have : FaithfulSMul L BaseField := faithfulSMul_of_inj L BaseField (algebraMap L BaseField).injective
    have : FaithfulSMul BaseField (FractionRing (Poly4 ⧸ Pτ)) :=
      faithfulSMul_of_inj BaseField _ (algebraMap BaseField (FractionRing (Poly4 ⧸ Pτ))).injective
    have h1 := trdeg_add_eq (A := FractionRing (Poly4 ⧸ Pτ)) L BaseField
    rw [trdeg_fractionRing_polynomialA3 L, trdeg_fractionRing_quotientA3 hPτ_prime] at h1
    rw [← h1]; calc (1 : Cardinal) + ((MvPolynomial.affineHilbertPolynomial Pτ).natDegree : Cardinal)
        ≤ 1 + (r : Cardinal) := add_le_add le_rfl (Nat.cast_le.mpr hPτ_dim_le)
      _ = ((1 + r : ℕ) : Cardinal) := by push_cast; rfl
  rw [heq_tr, hKT_trdeg] at hKτ_le
  have hnat : 2 + r ≤ 1 + r := Nat.cast_le.mp hKτ_le; omega

set_option maxHeartbeats 2000000 in
/-- **Unified `A^3` Differential-Invariant Trajectory Theorem (`invariant_trajectory_char_p_A3`):**
For ANY `flowA3 a Fp`-invariant prime `I0 : Ideal Poly4` of dimension `r` containing `X 3`
with `a ∉ I0`, `prolong3 a Fp (k + 1) ∈ I0`, and `R = emb4to5 a * W - emb4to5 Fp` satisfying
`TrueWeightLT5 R k p7000`, assuming `hdrop` drops `dim(ker evτ) <= r`, produces the coefficient-space
prime `A_L ⊆ L[c_0, ..., c_k]` (with `A = A_L.map`) of exact dimension `r`, capturing every regular
shift on `I0` and giving both single-cut (`r = 1`) and double-cut (`r = 2`) Artinian finrank bounds! -/
theorem invariant_trajectory_char_p_A3 {h_cap T : ℕ} {u del} (M : P1.ModelAt h_cap u del)
    {Γ : Finset K} (F : P1.FamilyAt T M Γ)
    (hkp : b7000 + M.overhead.toNat < p7000)
    {R : Poly5s} {a Fp : Poly4}
    (haZ : IsZFree a) (hFZ : IsZFree Fp) (haE : ∀ m ∈ a.support, m 2 = 0)
    (hReq : R = emb4to5 a * MvPolynomial.X 3 - emb4to5 Fp)
    (hwtR : TrueWeightLT5 R (b7000 + M.overhead.toNat) p7000)
    {I0 : Ideal Poly4} (hI0_prime : I0.IsPrime)
    (hX3_in : MvPolynomial.X 3 ∈ I0)
    (ha_not : a ∉ I0)
    (hP_in : prolong3 a Fp (b7000 + M.overhead.toNat + 1) ∈ I0)
    (hflow : ∀ f ∈ I0, flowA3 a Fp f ∈ I0)
    {r : ℕ} (hI0_dim : (MvPolynomial.affineHilbertPolynomial I0).natDegree = r)
    (hdrop : ∀ (Pτ : Ideal Poly4), Pτ.IsPrime → MvPolynomial.X 3 ∈ Pτ → Pτ ≤ I0 →
      (∀ f ∈ Pτ, flowA3 a Fp f ∈ Pτ) →
      prolong3 a Fp (b7000 + M.overhead.toNat + 1) ∈ Pτ →
      (MvPolynomial.affineHilbertPolynomial Pτ).natDegree ≤ r) :
    let k := b7000 + M.overhead.toNat
    let xB : BaseField := algebraMap (Polynomial L) BaseField Polynomial.X
    let LX : MvPolynomial (Fin (k + 1)) BaseField :=
      ∑ j : Fin (k + 1), MvPolynomial.C (xB ^ (j : ℕ)) * MvPolynomial.X j
    ∃ (A_L : Ideal (MvPolynomial (Fin (k + 1)) L)),
      let A := A_L.map (MvPolynomial.map (algebraMap L BaseField))
      A.IsPrime ∧
      (MvPolynomial.affineHilbertPolynomial A).natDegree = r ∧
      jetCoeffAlgHom k a ∉ A ∧
      (∀ γ ∈ Γ, I0 ≤ pointKer4 (staticJetPoint M F γ) →
        MvPolynomial.eval (staticJetPoint M F γ) a ≠ 0 →
        MvPolynomial.eval (staticJetPoint5 M F γ) R = 0 →
        coeffPoint M F k γ ∈ MvPolynomial.zeroLocus BaseField A) ∧
      (∀ a1 : BaseField,
        IsUnit (Ideal.Quotient.mk (A ⊔ Ideal.span {LX - MvPolynomial.C a1}) (jetCoeffAlgHom k a)) →
        Module.Finite BaseField (Poly4 ⧸ (I0 ⊔ Ideal.span {MvPolynomial.X 0 - MvPolynomial.C a1})) →
        Module.finrank BaseField (MvPolynomial (Fin (k + 1)) BaseField ⧸ (A ⊔ Ideal.span {LX - MvPolynomial.C a1})) ≤
          Module.finrank BaseField (Poly4 ⧸ (I0 ⊔ Ideal.span {MvPolynomial.X 0 - MvPolynomial.C a1}))) ∧
      (∀ (a1 t2 a2 : BaseField) (I1 : Ideal Poly4),
        let Lt2 : MvPolynomial (Fin (k + 1)) BaseField :=
          ∑ j : Fin (k + 1), MvPolynomial.C (t2 ^ (j : ℕ)) * MvPolynomial.X j
        let A2 := A ⊔ Ideal.span {LX - MvPolynomial.C a1, Lt2 - MvPolynomial.C a2}
        let I2 := I1 ⊔ Ideal.span {cutA3 a Fp k t2 a2}
        I0 ⊔ Ideal.span {MvPolynomial.X 0 - MvPolynomial.C a1} ≤ I1 →
        I1 ≤ satBy (I0 ⊔ Ideal.span {MvPolynomial.X 0 - MvPolynomial.C a1}) a →
        IsUnit (Ideal.Quotient.mk A2 (jetCoeffAlgHom k a)) →
        Module.Finite BaseField (Poly4 ⧸ I2) →
        Module.finrank BaseField (MvPolynomial (Fin (k + 1)) BaseField ⧸ A2) ≤
          Module.finrank BaseField (Poly4 ⧸ I2)) ∧
      (∀ (a1 t2 a2 t3 a3 : BaseField) (I1 I2 : Ideal Poly4),
        let Lt2 : MvPolynomial (Fin (k + 1)) BaseField :=
          ∑ j : Fin (k + 1), MvPolynomial.C (t2 ^ (j : ℕ)) * MvPolynomial.X j
        let Lt3 : MvPolynomial (Fin (k + 1)) BaseField :=
          ∑ j : Fin (k + 1), MvPolynomial.C (t3 ^ (j : ℕ)) * MvPolynomial.X j
        let A3 := A ⊔ Ideal.span {LX - MvPolynomial.C a1, Lt2 - MvPolynomial.C a2, Lt3 - MvPolynomial.C a3}
        let I3 := I2 ⊔ Ideal.span {cutA3 a Fp k t3 a3}
        I0 ⊔ Ideal.span {MvPolynomial.X 0 - MvPolynomial.C a1} ≤ I1 →
        I1 ≤ satBy (I0 ⊔ Ideal.span {MvPolynomial.X 0 - MvPolynomial.C a1}) a →
        I1 ⊔ Ideal.span {cutA3 a Fp k t2 a2} ≤ I2 →
        I2 ≤ satBy (I1 ⊔ Ideal.span {cutA3 a Fp k t2 a2}) a →
        IsUnit (Ideal.Quotient.mk A3 (jetCoeffAlgHom k a)) →
        Module.Finite BaseField (Poly4 ⧸ I3) →
        Module.finrank BaseField (MvPolynomial (Fin (k + 1)) BaseField ⧸ A3) ≤
          Module.finrank BaseField (Poly4 ⧸ I3)) := by
  classical
  set k := b7000 + M.overhead.toNat
  have hk3 : 3 ≤ k := by dsimp only [k, b7000]; omega
  let xB : BaseField := algebraMap (Polynomial L) BaseField Polynomial.X
  let LX : MvPolynomial (Fin (k + 1)) BaseField :=
    ∑ j : Fin (k + 1), MvPolynomial.C (xB ^ (j : ℕ)) * MvPolynomial.X j
  let Q0 := Poly4 ⧸ I0
  have : IsDomain Q0 := Ideal.Quotient.isDomain I0
  let K0 := FractionRing Q0
  let mk0 : Poly4 →+* K0 := mkQuotAlgHomA3 (R := BaseField) I0
  have hmk0_eq : ∀ f : Poly4, mk0 f = algebraMap Q0 K0 (Ideal.Quotient.mk I0 f) := fun _ => rfl
  have hmk0_zero : ∀ f : Poly4, mk0 f = 0 ↔ f ∈ I0 := fun f => by
    rw [hmk0_eq, map_eq_zero_iff _ (IsFractionRing.injective Q0 K0), Ideal.Quotient.eq_zero_iff_mem]
  have : CharP L p7000 := charP_of_injective_algebraMap (algebraMap K L).injective p7000
  have : CharP BaseField p7000 := charP_of_injective_algebraMap (IsFractionRing.injective (Polynomial L) BaseField) p7000
  have : CharP K0 p7000 := charP_of_injective_algebraMap (algebraMap BaseField K0).injective p7000
  have ha0 : mk0 a ≠ 0 := mt (hmk0_zero _).mp ha_not
  -- Step 1: Derivation `δ : K0 → K0` induced by `(mk0 a)⁻¹ * flowA3 a Fp`.
  let δ0 : Poly4 → K0 := fun f => mk0 (flowA3 a Fp f) * (mk0 a)⁻¹
  have hδ0_zero_I0 : ∀ f ∈ I0, δ0 f = 0 := fun f hf => by dsimp only [δ0]; rw [(hmk0_zero _).mpr (hflow f hf), zero_mul]
  let δQ : Q0 → K0 := fun q =>
    Quotient.liftOn' q δ0 fun x y hxy => by
      have hsub : y - x ∈ I0 := by rw [Submodule.quotientRel_def] at hxy; simpa using Submodule.neg_mem I0 hxy
      have h1 : δ0 (y - x) = 0 := hδ0_zero_I0 (y - x) hsub
      have heq : δ0 (y - x) = δ0 y - δ0 x := by dsimp only [δ0]; rw [flowA3_sub, map_sub]; ring
      rw [heq, sub_eq_zero] at h1; exact h1.symm
  have hδQ_mk : ∀ f : Poly4, δQ (Ideal.Quotient.mk I0 f) = δ0 f := fun _ => rfl
  have hδQ_add : ∀ x y : Q0, δQ (x + y) = δQ x + δQ y := fun x y => by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x; obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_add, hδQ_mk, hδQ_mk, hδQ_mk]; dsimp only [δ0]; rw [flowA3_add, map_add, add_mul]
  have hδQ_mul : ∀ x y : Q0, δQ (x * y) = algebraMap Q0 K0 x * δQ y + algebraMap Q0 K0 y * δQ x := fun x y => by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x; obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, hδQ_mk, hδQ_mk, hδQ_mk, ← hmk0_eq, ← hmk0_eq]; dsimp only [δ0]; rw [flowA3_mul, map_add, map_mul, map_mul]; ring
  let δ : K0 → K0 := derivFracA3 δQ hδQ_add hδQ_mul
  have hδ_add : ∀ x y : K0, δ (x + y) = δ x + δ y := derivFracA3_add δQ hδQ_add hδQ_mul
  have hδ_mul : ∀ x y : K0, δ (x * y) = x * δ y + y * δ x := derivFracA3_mul δQ hδQ_add hδQ_mul
  have hδ_zero : δ 0 = 0 := derivFracA3_zero δQ hδQ_add hδQ_mul
  have hδ_neg : ∀ x : K0, δ (-x) = -δ x := derivFracA3_neg δQ hδQ_add hδQ_mul
  have hδ_pow : ∀ (x : K0) (n : ℕ), δ (x ^ n) = (n : K0) * x ^ (n - 1) * δ x := derivFracA3_pow δQ hδQ_add hδQ_mul
  have hδ_sum : ∀ (s : Finset ℕ) (f : ℕ → K0), δ (∑ i ∈ s, f i) = ∑ i ∈ s, δ (f i) :=
    fun s f => derivFracA3_sum δQ hδQ_add hδQ_mul s f
  have hδ_mk0 : ∀ f : Poly4, δ (mk0 f) = mk0 (flowA3 a Fp f) * (mk0 a)⁻¹ := fun f => by
    rw [hmk0_eq]; exact (derivFracA3_algebraMap δQ hδQ_add hδQ_mul _).trans (hδQ_mk f)
  let xK : K0 := mk0 (MvPolynomial.C xB)
  have hδ_C : ∀ c : BaseField, δ (mk0 (MvPolynomial.C c)) = mk0 (MvPolynomial.C (dX c)) := fun c => by
    rw [hδ_mk0, flowA3_C, map_mul, mul_comm (mk0 a), mul_assoc, mul_inv_cancel₀ ha0, mul_one]
  have hδ_xK : δ xK = 1 := by
    rw [hδ_C, show dX xB = 1 by dsimp only [xB]; rw [dX_algebraMap, Polynomial.derivative_X, map_one], map_one, map_one]
  have hδ_L : ∀ c : L, δ (algebraMap L K0 c) = 0 := fun c => by
    have h1 : algebraMap L K0 c = mk0 (MvPolynomial.C (algebraMap L BaseField c)) := by rw [hmk0_eq]; rfl
    rw [h1, hδ_C, show algebraMap L BaseField c = algebraMap (Polynomial L) BaseField (Polynomial.C c) from rfl,
      dX_C, map_zero, map_zero]
  have h2K0 : (2 : K0) ≠ 0 := by
    rw [show (2 : K0) = algebraMap L K0 2 by rw [map_ofNat]]
    exact (map_ne_zero_iff (algebraMap L K0) (RingHom.injective _)).mpr (by
      rw [show (2 : L) = algebraMap K L 2 by rw [map_ofNat]]; exact (map_ne_zero_iff _ (RingHom.injective _)).mpr (by decide))
  have h6K0 : (6 : K0) ≠ 0 := by
    rw [show (6 : K0) = algebraMap L K0 6 by rw [map_ofNat]]
    exact (map_ne_zero_iff (algebraMap L K0) (RingHom.injective _)).mpr (by
      rw [show (6 : L) = algebraMap K L 6 by rw [map_ofNat]]; exact (map_ne_zero_iff _ (RingHom.injective _)).mpr (by decide))
  have hδ_inv : ∀ x : K0, x ≠ 0 → δ x⁻¹ = -(x * x)⁻¹ * δ x := fun x hx => by
    have h1 := hδ_mul x x⁻¹; rw [mul_inv_cancel₀ hx, show δ 1 = 0 by simpa using hδ_L 1] at h1
    apply mul_left_cancel₀ (mul_ne_zero hx hx)
    calc (x * x) * δ x⁻¹ = x * (x * δ x⁻¹) := by ring
      _ = x * (-(x⁻¹ * δ x)) := by congr 1; linear_combination -h1
      _ = -((x * x⁻¹) * δ x) := by ring
      _ = -δ x := by rw [mul_inv_cancel₀ hx, one_mul]
      _ = (x * x) * (-(x * x)⁻¹ * δ x) := by rw [neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hx hx), one_mul]
  let aPow : K0 := mk0 a ^ (k - 2)
  have haPow_ne : aPow ≠ 0 := pow_ne_zero _ ha0
  let y : ℕ → K0 := fun j => mk0 (clearedDerivA3 a Fp k j) * aPow⁻¹
  have hy0 : y 0 = mk0 (MvPolynomial.X 0) := by
    dsimp only [y, aPow, clearedDerivA3]; rw [map_mul, map_pow, mul_comm, ← mul_assoc, inv_mul_cancel₀ haPow_ne, one_mul]
  have hy1 : y 1 = mk0 (MvPolynomial.X 1) := by
    dsimp only [y, aPow, clearedDerivA3]; rw [map_mul, map_pow, mul_comm, ← mul_assoc, inv_mul_cancel₀ haPow_ne, one_mul]
  have hy2 : y 2 = 2 * mk0 (MvPolynomial.X 2) := by
    dsimp only [y, aPow, clearedDerivA3]; rw [map_mul, map_mul, map_ofNat, map_pow]; field_simp [haPow_ne]
  have hy3 : y 3 = 6 * mk0 Fp * (mk0 a)⁻¹ := by
    dsimp only [y, aPow, clearedDerivA3, prolong3]
    rw [map_mul, map_pow, map_mul, map_ofNat,
      show mk0 a ^ (k - 2) = mk0 a ^ (k - 3) * mk0 a by rw [← pow_succ, show k - 3 + 1 = k - 2 by omega]]
    field_simp [ha0]
  have hδ_a : δ (mk0 a) = mk0 (D0_4 a) := by
    rw [hδ_mk0, flowA3_self_a haE, map_mul, mul_comm (mk0 a), mul_assoc, mul_inv_cancel₀ ha0, mul_one]
  have hδ_y_all : ∀ j : ℕ, j ≤ k → δ (y j) = if j < k then y (j + 1) else 0 := fun j hj => by
    have hpow_ne : mk0 a ^ (k - 2) ≠ 0 := haPow_ne
    dsimp only [y, aPow]
    rw [hδ_mul, hδ_inv _ hpow_ne, hδ_pow, hδ_a, hδ_mk0, flowA3_clearedDerivA3 haE hk3 hj, map_add, map_mul, map_mul,
      show mk0 (MvPolynomial.C ((k - 2 : ℕ) : BaseField)) = ((k - 2 : ℕ) : K0) by rw [map_natCast, map_natCast]]
    have hpow_split : mk0 a ^ (k - 2) = mk0 a ^ (k - 2 - 1) * mk0 a := by
      rw [← pow_succ, show k - 2 - 1 + 1 = k - 2 by omega]
    by_cases hlt : j < k
    · rw [ite_eq_left hlt, ite_eq_left hlt, map_mul]
      field_simp [ha0]; rw [hpow_split]; ring
    · rw [ite_eq_right hlt, ite_eq_right hlt, (hmk0_zero _).mpr hP_in, add_zero]
      field_simp [ha0]; rw [hpow_split]; ring
  -- Step 2: Constants `c : Fin (k + 1) → K0` with `δ (c j) = 0`, `Esub`, and `UE ∈ Esub[T]`.
  let cNat : ℕ → K0 := fun j =>
    ((j.factorial : ℕ) : K0)⁻¹ *
      ∑ m ∈ Finset.range (k + 1 - j), (-xK) ^ m * ((m.factorial : ℕ) : K0)⁻¹ * y (j + m)
  let c : Fin (k + 1) → K0 := fun j => cNat j.1
  have hδ_c : ∀ j : Fin (k + 1), δ (c j) = 0 := fun j => by
    dsimp only [c, cNat]
    have hδ_fac : δ ((j.1.factorial : ℕ) : K0)⁻¹ = 0 := by
      rw [show ((j.1.factorial : ℕ) : K0)⁻¹ = algebraMap L K0 ((j.1.factorial : ℕ) : L)⁻¹ by simp]; exact hδ_L _
    rw [hδ_mul, hδ_fac, mul_zero, add_zero, hδ_sum (Finset.range (k + 1 - j.1))]
    have hterm : ∀ m ∈ Finset.range (k + 1 - j.1),
        δ ((-xK) ^ m * ((m.factorial : ℕ) : K0)⁻¹ * y (j.1 + m)) =
          (if m = 0 then 0 else -((-xK) ^ (m - 1) * (((m - 1).factorial : ℕ) : K0)⁻¹ * y (j.1 + m))) +
          (if j.1 + m < k then (-xK) ^ m * ((m.factorial : ℕ) : K0)⁻¹ * y (j.1 + m + 1) else 0) := fun m hm => by
      have hmk : j.1 + m ≤ k := by rw [Finset.mem_range] at hm; omega
      have hδ_mf : δ ((m.factorial : ℕ) : K0)⁻¹ = 0 := by
        rw [show ((m.factorial : ℕ) : K0)⁻¹ = algebraMap L K0 ((m.factorial : ℕ) : L)⁻¹ by simp]; exact hδ_L _
      rw [hδ_mul ((-xK) ^ m * ((m.factorial : ℕ) : K0)⁻¹) (y (j.1 + m)),
        hδ_mul ((-xK) ^ m) ((m.factorial : ℕ) : K0)⁻¹, hδ_mf, mul_zero, zero_add, hδ_pow, hδ_neg, hδ_xK,
        hδ_y_all (j.1 + m) hmk]
      have h1 : (m : K0) * (-xK) ^ (m - 1) * (-1) * ((m.factorial : ℕ) : K0)⁻¹ * y (j.1 + m) =
          if m = 0 then 0 else -((-xK) ^ (m - 1) * (((m - 1).factorial : ℕ) : K0)⁻¹ * y (j.1 + m)) := by
        cases m with
        | zero => simp
        | succ m =>
          rw [ite_eq_right (Nat.succ_ne_zero m), Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul, mul_inv]
          have hm1 : ((m + 1 : ℕ) : K0) ≠ 0 := fun h0 => by
            have := Nat.le_of_dvd (Nat.succ_pos m) ((CharP.cast_eq_zero_iff K0 p7000 (m + 1)).mp h0); omega
          field_simp [hm1]
      rw [add_comm]; congr 1
      · rw [← h1]; ring
      · split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    let f : ℕ → K0 := fun m => (-xK) ^ m * ((m.factorial : ℕ) : K0)⁻¹ * y (j.1 + m + 1)
    have hS1 : ∑ m ∈ Finset.range (k + 1 - j.1),
        (if m = 0 then 0 else -((-xK) ^ (m - 1) * (((m - 1).factorial : ℕ) : K0)⁻¹ * y (j.1 + m))) =
        - ∑ m ∈ Finset.range (k - j.1), f m := by
      rw [show k + 1 - j.1 = (k - j.1) + 1 by omega, Finset.sum_range_succ', ite_eq_left rfl, add_zero, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun m _ => by
        rw [ite_eq_right (Nat.succ_ne_zero m), Nat.succ_sub_one]; dsimp only [f]; rw [show j.1 + (m + 1) = j.1 + m + 1 by omega]
    have hS2 : ∑ m ∈ Finset.range (k + 1 - j.1),
        (if j.1 + m < k then (-xK) ^ m * ((m.factorial : ℕ) : K0)⁻¹ * y (j.1 + m + 1) else 0) =
        ∑ m ∈ Finset.range (k - j.1), f m := by
      rw [show k + 1 - j.1 = (k - j.1) + 1 by omega, Finset.sum_range_succ, ite_eq_right (by omega), add_zero]
      exact Finset.sum_congr rfl fun m hm => by rw [ite_eq_left (by rw [Finset.mem_range] at hm; omega)]
    rw [hS1, hS2, neg_add_cancel, mul_zero]
  let Esub : IntermediateField L K0 := IntermediateField.adjoin L (Set.range c)
  have hEsub_const : ∀ z : Esub, derivFracA3 δQ hδQ_add hδQ_mul (algebraMap Esub K0 z) = 0 := by
    let constSF : Subfield K0 :=
      { carrier := { x | δ x = 0 }
        zero_mem' := hδ_zero
        one_mem' := by simpa using hδ_L 1
        add_mem' := fun hx hy => by change δ (_ + _) = 0; rw [hδ_add, hx, hy, add_zero]
        neg_mem' := fun hx => by change δ (-_) = 0; rw [hδ_neg, hx, neg_zero]
        mul_mem' := fun hx hy => by change δ (_ * _) = 0; rw [hδ_mul, hx, hy]; ring
        inv_mem' := fun {x} hx => by
          change δ x⁻¹ = 0
          by_cases hx0 : x = 0
          · rw [hx0, inv_zero, hδ_zero]
          · rw [hδ_inv x hx0, hx, mul_zero] }
    let constIF : IntermediateField L K0 := { constSF with algebraMap_mem' := fun a => hδ_L a }
    have hle : Esub ≤ constIF := IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨j, rfl⟩; exact hδ_c j)
    exact fun z => hle z.2
  let cE : Fin (k + 1) → Esub := fun j => ⟨c j, IntermediateField.subset_adjoin L _ ⟨j, rfl⟩⟩
  let UE : Polynomial Esub := ∑ j : Fin (k + 1), Polynomial.C (cE j) * Polynomial.X ^ (j : ℕ)
  have hUE_deg : UE.natDegree ≤ k :=
    (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ =>
      ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le (j : ℕ))).trans (Nat.lt_succ_iff.mp j.2))
  have hUE_coeff : ∀ j : Fin (k + 1), UE.coeff j.1 = cE j := fun j => by
    dsimp only [UE]; rw [← Polynomial.lcoeff_apply, map_sum]; simp_rw [Polynomial.lcoeff_apply]
    rw [Finset.sum_eq_single j]
    · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
    · intro l _ hlj; rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right fun h => hlj (Fin.ext h.symm)]
    · intro h; exact (h (Finset.mem_univ j)).elim
  have hUE_map : UE.map (algebraMap Esub K0) =
      ∑ r ∈ Finset.range (k + 1),
        Polynomial.C (y r * ((r.factorial : ℕ) : K0)⁻¹) * (Polynomial.X - Polynomial.C xK) ^ r := by
    rw [show UE.map (algebraMap Esub K0) = ∑ j ∈ Finset.range (k + 1), Polynomial.C (cNat j) * Polynomial.X ^ j by
      dsimp only [UE]; rw [Polynomial.map_sum, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ => by simp [cE, c]]
    exact poly_taylor_from_jetsA3 hkp xK y
  have hUE_eval_xK : Polynomial.aeval xK UE = mk0 (MvPolynomial.X 0) := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hUE_map, ← Polynomial.coe_evalRingHom, map_sum, Finset.sum_eq_single 0]
    · simp [hy0]
    · intro i _ hi0; simp [zero_pow hi0]
    · intro h0; exact (h0 (Finset.mem_range.mpr (by omega))).elim
  have hUE_der_xK : Polynomial.aeval xK UE.derivative = mk0 (MvPolynomial.X 1) := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← Polynomial.derivative_map, hUE_map, map_sum,
      ← Polynomial.coe_evalRingHom, map_sum, Finset.sum_eq_single 1]
    · simp [hy1]
    · intro i _ hi1
      simp only [Polynomial.coe_evalRingHom, Polynomial.derivative_C_mul, Polynomial.derivative_pow,
        Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
      cases i with | zero => simp | succ i => rw [Nat.succ_sub_one, zero_pow (by omega), mul_zero, mul_zero]
    · intro h1; exact (h1 (Finset.mem_range.mpr (by omega))).elim
  have hUE_der2_xK : Polynomial.aeval xK (Polynomial.C (2 : Esub)⁻¹ * UE.derivative.derivative) = mk0 (MvPolynomial.X 2) := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_mul, Polynomial.map_C,
      ← Polynomial.derivative_map, ← Polynomial.derivative_map, hUE_map, map_sum, map_sum,
      Polynomial.eval_mul, Polynomial.eval_C, ← Polynomial.coe_evalRingHom, map_sum, Finset.sum_eq_single 2]
    · rw [Polynomial.coe_evalRingHom, Nat.factorial_two, Nat.cast_ofNat, hy2, Polynomial.derivative_C_mul,
        Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
        sub_zero, mul_one, show (2 : ℕ) - 1 = 1 by decide, pow_one, Polynomial.derivative_C_mul,
        Polynomial.derivative_C_mul, Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
        sub_zero, mul_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C, map_inv₀, map_ofNat]
      field_simp [h2K0]; push_cast; ring
    · intro i _ hi2
      match i with
      | 0 => simp | 1 => simp | 2 => exact (hi2 rfl).elim
      | i + 3 =>
        rw [Polynomial.coe_evalRingHom, Polynomial.derivative_C_mul, Polynomial.derivative_pow,
          Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one,
          Polynomial.derivative_C_mul, Polynomial.derivative_C_mul, Polynomial.derivative_pow,
          Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          sub_self, show i + 3 - 1 - 1 = i + 1 by omega, zero_pow (Nat.succ_ne_zero i)]; ring
    · intro h2; exact (h2 (Finset.mem_range.mpr (by omega))).elim
  have hUE_der3_xK : Polynomial.aeval xK (Polynomial.C (6 : Esub)⁻¹ * Polynomial.derivative^[3] UE) = mk0 Fp * (mk0 a)⁻¹ := by
    rw [show Polynomial.derivative^[3] UE = UE.derivative.derivative.derivative from rfl,
      Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_mul, Polynomial.map_C,
      ← Polynomial.derivative_map, ← Polynomial.derivative_map, ← Polynomial.derivative_map, hUE_map,
      map_sum, map_sum, map_sum, Polynomial.eval_mul, Polynomial.eval_C, ← Polynomial.coe_evalRingHom, map_sum,
      Finset.sum_eq_single 3]
    · have h3der : ((Polynomial.X - Polynomial.C xK) ^ 3).derivative.derivative.derivative = Polynomial.C (6 : K0) := by
        have h : ((Polynomial.X - Polynomial.C xK) ^ 3).derivative.derivative.derivative = (6 : Polynomial K0) := by
          simp [pow_succ, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
            Polynomial.derivative_C]; ring
        rw [h]; exact (map_ofNat Polynomial.C 6).symm
      rw [Polynomial.coe_evalRingHom, show Nat.factorial 3 = 6 by decide, Nat.cast_ofNat, hy3,
        Polynomial.derivative_C_mul, Polynomial.derivative_C_mul, Polynomial.derivative_C_mul, h3der,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C, map_inv₀, map_ofNat]
      field_simp [h6K0, ha0]
    · intro i _ hi3
      match i with
      | 0 => simp | 1 => simp
      | 2 => simp [Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C]
      | 3 => exact (hi3 rfl).elim
      | i + 4 =>
        simp only [Polynomial.coe_evalRingHom, Polynomial.derivative_C_mul, Polynomial.derivative_pow,
          Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
          sub_self, show i + 4 - 1 - 1 - 1 = i + 1 by omega, zero_pow (Nat.succ_ne_zero i)]; ring
    · intro h3; exact (h3 (Finset.mem_range.mpr (by omega))).elim
  -- Step 3: Prove `xK` is TRANSCENDENTAL over `Esub` via factored lemma!
  have hxK_trans : Transcendental Esub xK :=
    transcendental_xK_of_invariant_flowA3 hkp hk3 haZ hFZ haE hReq hwtR hX3_in ha_not hI0_dim hdrop
      δQ hδQ_add hδQ_mul hδ_xK c Esub rfl hEsub_const cE (fun _ => rfl) UE hUE_deg hUE_coeff
      hUE_eval_xK hUE_der_xK hUE_der2_xK hUE_der3_xK
  -- Step 4: Construct `A_L = ker (aeval c)` and prove all 6 conclusions!
  let ψL : MvPolynomial (Fin (k + 1)) L →+* K0 := (MvPolynomial.aeval c).toRingHom
  let A_L : Ideal (MvPolynomial (Fin (k + 1)) L) := RingHom.ker ψL
  let ιLB : L →+* BaseField := algebraMap L BaseField
  let A : Ideal (MvPolynomial (Fin (k + 1)) BaseField) := A_L.map (MvPolynomial.map ιLB)
  let ψB : MvPolynomial (Fin (k + 1)) BaseField →ₐ[BaseField] K0 := MvPolynomial.aeval c
  have hker_ψB : RingHom.ker ψB.toRingHom = A := ker_aeval_baseField_eq_mapA3 c Esub (fun j => (cE j).2) hxK_trans
  have hA_prime : A.IsPrime := hker_ψB ▸ RingHom.ker_isPrime ψB.toRingHom
  let φP := jetCoeffAlgHom k
  have hUE_map_c : UE.map (algebraMap Esub K0) = ∑ j : Fin (k + 1), Polynomial.C (c j) * Polynomial.X ^ (j : ℕ) := by
    dsimp only [UE]; rw [Polynomial.map_sum]; exact Finset.sum_congr rfl fun j _ => by simp [cE, c]
  have hψB_φP : ∀ f : Poly4, ψB (φP f) = mk0 f := by
    intro f; induction f using MvPolynomial.induction_on with
    | C b => simp [ψB, φP, jetCoeffAlgHom, hmk0_eq]; rfl
    | add p1 p2 h1 h2 => rw [map_add, map_add, map_add, h1, h2]
    | mul_X p1 i h1 =>
      rw [map_mul, map_mul, map_mul, h1]; congr 1
      fin_cases i
      · change ψB (φP (MvPolynomial.X 0)) = mk0 (MvPolynomial.X 0)
        simp only [ψB, φP, jetCoeffAlgHom, MvPolynomial.aeval_X, Matrix.cons_val_zero, map_sum, map_mul, MvPolynomial.aeval_C]
        rw [← hUE_eval_xK, Polynomial.aeval_def, ← Polynomial.eval_map, hUE_map_c, ← Polynomial.coe_evalRingHom, map_sum]
        refine Finset.sum_congr rfl fun j _ => by
          rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
            show algebraMap BaseField K0 (xB ^ (j : ℕ)) = xK ^ (j : ℕ) by rw [map_pow]; rfl, mul_comm]
      · change ψB (φP (MvPolynomial.X 1)) = mk0 (MvPolynomial.X 1)
        simp only [ψB, φP, jetCoeffAlgHom, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, map_sum, map_mul, MvPolynomial.aeval_C]
        rw [← hUE_der_xK, Polynomial.aeval_def, ← Polynomial.eval_map, ← Polynomial.derivative_map, hUE_map_c, map_sum, ← Polynomial.coe_evalRingHom, map_sum]
        refine Finset.sum_congr rfl fun j _ => by
          rw [Polynomial.coe_evalRingHom, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, map_natCast, map_pow]
          change (j : K0) * xK ^ ((j : ℕ) - 1) * c j = c j * ((j : K0) * xK ^ ((j : ℕ) - 1)); ring
      · change ψB (φP (MvPolynomial.X 2)) = mk0 (MvPolynomial.X 2)
        simp only [ψB, φP, jetCoeffAlgHom, MvPolynomial.aeval_X, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_sum, map_mul, MvPolynomial.aeval_C]
        rw [← hUE_der2_xK, Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_mul, Polynomial.map_C,
          ← Polynomial.derivative_map, ← Polynomial.derivative_map, hUE_map_c, map_sum, map_sum,
          Polynomial.eval_mul, Polynomial.eval_C, ← Polynomial.coe_evalRingHom, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by
          rw [Polynomial.coe_evalRingHom, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow,
            Polynomial.derivative_C_mul, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
            Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
            map_inv₀, map_ofNat, map_natCast, map_natCast, map_pow, map_inv₀, map_ofNat,
            show (j : ℕ) - 1 - 1 = (j : ℕ) - 2 by omega,
            show algebraMap BaseField K0 (algebraMap (Polynomial L) BaseField Polynomial.X) = xK from rfl]; ring
      · change ψB (φP (MvPolynomial.X 3)) = mk0 (MvPolynomial.X 3)
        simp only [φP, jetCoeffAlgHom, MvPolynomial.aeval_X, Matrix.cons_val_three]
        exact ((hmk0_zero _).mpr hX3_in).symm
  have ha_not_A : φP a ∉ A := fun h => ha0 (by rw [← hψB_φP]; exact RingHom.mem_ker.mp (hker_ψB.symm ▸ h))
  have hA_dim : (MvPolynomial.affineHilbertPolynomial A).natDegree = r := by
    let QA := MvPolynomial (Fin (k + 1)) BaseField ⧸ A
    have : IsDomain QA := Ideal.Quotient.isDomain A
    let KA := FractionRing QA
    have hA_mem : ∀ x, x ∈ A → ψB.toRingHom x = 0 := fun _ hf => RingHom.mem_ker.mp (hker_ψB.symm ▸ hf)
    have hA_ker : ∀ x, ψB.toRingHom x = 0 → x ∈ A := fun _ hf => hker_ψB ▸ RingHom.mem_ker.mpr hf
    let ψK : KA →+* K0 := fracLiftQuotA3 A ψB.toRingHom hA_mem hA_ker
    have hψK_surj : Function.Surjective ψK := by
      let Rng : Subfield K0 := ψK.fieldRange
      have hmk_mem : ∀ f : Poly4, mk0 f ∈ Rng := fun f =>
        ⟨algebraMap QA KA (Ideal.Quotient.mk A (φP f)), (fracLiftQuotA3_mk A ψB.toRingHom hA_mem hA_ker (φP f)).trans (hψB_φP f)⟩
      intro z; refine Localization.induction_on z fun ⟨num, den⟩ => ?_
      obtain ⟨fa, rfl⟩ := Ideal.Quotient.mk_surjective num; obtain ⟨fb, hfb⟩ := Ideal.Quotient.mk_surjective den.1
      rw [fracQuotA3_localization_mk I0 (Ideal.Quotient.mk I0 fa) den, ← hfb]
      exact Rng.mul_mem (hmk_mem fa) (Rng.inv_mem (hmk_mem fb))
    have htr := trdeg_eq_of_fracLiftQuotA3 A ψB.toRingHom hA_mem hA_ker hψK_surj fun b => MvPolynomial.aeval_C c b
    rw [trdeg_fractionRing_quotientA3 hA_prime, trdeg_fractionRing_quotientA3 hI0_prime, hI0_dim] at htr
    exact Nat.cast_injective htr
  have hcoeffNum_modA : ∀ j : Fin (k + 1),
      φP (coeffNumA3 a Fp k j.1) - φP a ^ (k - 2) * MvPolynomial.X j ∈ A := fun j => by
    rw [← hker_ψB, RingHom.mem_ker]
    change ψB (φP (coeffNumA3 a Fp k j.1) - φP a ^ (k - 2) * MvPolynomial.X j) = 0
    rw [map_sub, map_mul, map_pow, hψB_φP, hψB_φP, show ψB (MvPolynomial.X j) = c j from MvPolynomial.aeval_X c j, sub_eq_zero]
    dsimp only [coeffNumA3, c, cNat, y, aPow]
    rw [map_mul, map_sum, Finset.mul_sum, Finset.mul_sum]
    have hC_eq : ∀ b : BaseField, mk0 (MvPolynomial.C b) = algebraMap BaseField K0 b := fun _ => rfl
    rw [hC_eq, show algebraMap BaseField K0 ((j.1.factorial : ℕ) : BaseField)⁻¹ = ((j.1.factorial : ℕ) : K0)⁻¹ by simp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, hC_eq, map_mul, map_pow, map_neg, show algebraMap BaseField K0 xB = xK from rfl,
      show algebraMap BaseField K0 ((m.factorial : ℕ) : BaseField)⁻¹ = ((m.factorial : ℕ) : K0)⁻¹ by simp]
    field_simp [haPow_ne]
  have hcutA3_modA : ∀ (t2 a2 : BaseField),
      let Lt2 : MvPolynomial (Fin (k + 1)) BaseField := ∑ j : Fin (k + 1), MvPolynomial.C (t2 ^ (j : ℕ)) * MvPolynomial.X j
      φP (cutA3 a Fp k t2 a2) - φP a ^ (k - 2) * (Lt2 - MvPolynomial.C a2) ∈ A := by
    intro t2 a2; dsimp only
    let Lt2 : MvPolynomial (Fin (k + 1)) BaseField := ∑ j : Fin (k + 1), MvPolynomial.C (t2 ^ (j : ℕ)) * MvPolynomial.X j
    rw [← hker_ψB, RingHom.mem_ker]
    change ψB (φP (cutA3 a Fp k t2 a2) - φP a ^ (k - 2) * (Lt2 - MvPolynomial.C a2)) = 0
    rw [map_sub, map_mul, map_pow, hψB_φP, hψB_φP, sub_eq_zero]
    have ht2_eval : ψB Lt2 = Polynomial.eval (algebraMap BaseField K0 t2) (UE.map (algebraMap Esub K0)) := by
      dsimp only [Lt2, UE]; rw [map_sum, Polynomial.map_sum, ← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.coe_evalRingHom, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Algebra.algebraMap_eq_smul_one, Algebra.smul_def, mul_one, map_pow, mul_comm]; rfl
    rw [map_sub, MvPolynomial.aeval_C, ht2_eval, hUE_map, ← Polynomial.coe_evalRingHom, map_sum]
    dsimp only [cutA3]; rw [map_sub, map_sum, map_mul, map_pow, show mk0 (MvPolynomial.C a2) = algebraMap BaseField K0 a2 from rfl,
      mul_sub, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.coe_evalRingHom, map_mul,
        show mk0 (MvPolynomial.C ((t2 - xB) ^ j * ((j.factorial : ℕ) : BaseField)⁻¹)) =
          (algebraMap BaseField K0 t2 - xK) ^ j * ((j.factorial : ℕ) : K0)⁻¹ by
            change algebraMap BaseField K0 _ = _
            rw [map_mul, map_pow, map_sub, map_inv₀, map_natCast, show algebraMap BaseField K0 xB = xK from rfl],
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      dsimp only [y, aPow]; field_simp [haPow_ne]
    · ring
  refine ⟨A_L, hA_prime, hA_dim, ha_not_A, ?_, ?_, ?_, ?_⟩
  · -- (a) Regular shifts on `I0` map into `zeroLocus BaseField A`.
    intro γ hγ honI0 hane hRγ
    let g := liftPoly (F.scalar γ)
    have hg_deg : g.natDegree ≤ k := by
      have hm := (F.mark γ hγ).scalar_degree; dsimp only [g, liftPoly]; rw [Polynomial.natDegree_map]
      rcases hm with h0 | hle
      · simp [h0]
      · have hpk : (P1.k : ℤ) - 1 = (b7000 : ℤ) := by decide
        dsimp only [k]; omega
    have hODE_g : MvPolynomial.eval (polyJetPoint g) a *
        algebraMap (Polynomial L) BaseField (Polynomial.derivative^[3] g) =
        MvPolynomial.eval (polyJetPoint g) (6 * Fp) := by
      have h0 : MvPolynomial.eval (polyJetPoint5 g) R = 0 := hRγ
      rw [hReq, map_sub, map_mul, eval_polyJetPoint5_emb4to5, eval_polyJetPoint5_emb4to5, MvPolynomial.eval_X, sub_eq_zero] at h0
      have h3 : (6 : BaseField) * polyJetPoint5 g 3 = algebraMap (Polynomial L) BaseField (Polynomial.derivative^[3] g) := by
        have h6 := congrArg (algebraMap (Polynomial L) BaseField) (six_mul_hasse3 g)
        simpa only [polyJetPoint5, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, map_mul, map_ofNat] using h6
      rw [map_mul, map_ofNat, ← h0, ← h3]; ring
    have hev_cnum : ∀ j : Fin (k + 1),
        MvPolynomial.eval (polyJetPoint g) (coeffNumA3 a Fp k j.1) =
          MvPolynomial.eval (polyJetPoint g) a ^ (k - 2) * coeffPoint M F k γ j := fun j => by
      dsimp only [coeffNumA3, coeffPoint]; rw [map_mul, map_sum, MvPolynomial.eval_C]
      have hsum : ∑ m ∈ Finset.range (k + 1 - j.1),
          MvPolynomial.eval (polyJetPoint g)
            (MvPolynomial.C ((-xB) ^ m * ((m.factorial : ℕ) : BaseField)⁻¹) * clearedDerivA3 a Fp k (j.1 + m)) =
          MvPolynomial.eval (polyJetPoint g) a ^ (k - 2) *
            algebraMap (Polynomial L) BaseField
              (∑ m ∈ Finset.range (k + 1 - j.1),
                (-Polynomial.X) ^ m * Polynomial.C ((m.factorial : ℕ) : L)⁻¹ * Polynomial.derivative^[j.1 + m] g) := by
        rw [map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm => ?_
        rw [map_mul, MvPolynomial.eval_C, eval_clearedDerivA3_polyJetPoint haZ hFZ haE hk3 g hODE_g
          (by rw [Finset.mem_range] at hm; omega), map_mul, map_mul, map_pow, map_neg,
          show algebraMap (Polynomial L) BaseField Polynomial.X = xB from rfl,
          show algebraMap (Polynomial L) BaseField (Polynomial.C ((m.factorial : ℕ) : L)⁻¹) = ((m.factorial : ℕ) : BaseField)⁻¹ by
            change algebraMap L BaseField ((m.factorial : ℕ) : L)⁻¹ = _; rw [map_inv₀, map_natCast]]; ring
      rw [hsum, mul_left_comm, show ((j.1.factorial : ℕ) : BaseField)⁻¹ =
          algebraMap (Polynomial L) BaseField (Polynomial.C ((j.1.factorial : ℕ) : L)⁻¹) by
            change _ = algebraMap L BaseField ((j.1.factorial : ℕ) : L)⁻¹; rw [map_inv₀, map_natCast],
        ← map_mul, poly_taylor_recover_coeffA3 hkp g hg_deg j.1 (Nat.lt_succ_iff.mp j.2)]; rfl
    intro p hpA; rw [MvPolynomial.aeval_def]
    let S_pow : Poly4 := a ^ (k - 2)
    let num : Fin (k + 1) → Poly4 := fun j => coeffNumA3 a Fp k j.1
    have hnum_K0 : ∀ j : Fin (k + 1), mk0 (num j) = mk0 S_pow * c j := fun j => by
      have hmem := hcoeffNum_modA j; rw [← hker_ψB, RingHom.mem_ker] at hmem
      change ψB (φP (coeffNumA3 a Fp k j.1) - φP a ^ (k - 2) * MvPolynomial.X j) = 0 at hmem
      rw [map_sub, map_mul, map_pow, hψB_φP, hψB_φP, show ψB (MvPolynomial.X j) = c j from MvPolynomial.aeval_X c j, sub_eq_zero] at hmem
      dsimp only [num, S_pow]; rw [map_pow]; exact hmem
    have hnum_ev : ∀ j : Fin (k + 1), MvPolynomial.eval (polyJetPoint g) (num j) =
        MvPolynomial.eval (polyJetPoint g) S_pow * coeffPoint M F k γ j := fun j => by
      dsimp only [num, S_pow]; rw [map_pow]; exact hev_cnum j
    have hcd_K0 : mk0 (clearDenomA3 S_pow num p) = 0 := by
      rw [map_clearDenomA3 (F := BaseField) mk0 (fun _ => rfl) S_pow num c hnum_K0 p]
      have hp0 : MvPolynomial.eval₂ (algebraMap BaseField K0) c p = 0 := by change ψB p = 0; exact RingHom.mem_ker.mp (hker_ψB.symm ▸ hpA)
      rw [hp0, mul_zero]
    have hcd_ev0 : MvPolynomial.eval (polyJetPoint g) (clearDenomA3 S_pow num p) = 0 :=
      RingHom.mem_ker.mp (honI0 ((hmk0_zero _).mp hcd_K0))
    rw [map_clearDenomA3 (F := BaseField) (MvPolynomial.eval (polyJetPoint g)) (fun b => MvPolynomial.eval_C b)
      S_pow num (coeffPoint M F k γ) hnum_ev p] at hcd_ev0
    exact (mul_eq_zero.mp hcd_ev0).resolve_left (by dsimp only [S_pow]; rw [map_pow]; exact pow_ne_zero _ (pow_ne_zero _ hane))
  · -- (b) Single-cut finrank bound (`r = 1`).
    intro a1 huS hfinI1
    let A1 := A ⊔ Ideal.span {LX - MvPolynomial.C a1}
    let I1 := I0 ⊔ Ideal.span {MvPolynomial.X 0 - MvPolynomial.C a1}
    refine finrank_quot_le_of_away_genA3 I1 A1 φP ?_ a (k - 2) huS
      (fun j => coeffNumA3 a Fp k j.1) (fun j => Ideal.mem_sup_left (hcoeffNum_modA j))
    intro f hf; obtain ⟨u, huI0, v, hvX, rfl⟩ := Submodule.mem_sup.mp hf
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hvX
    rw [map_add, map_mul, map_add, map_mul]
    have hu0 : Ideal.Quotient.mk A1 (φP u) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left (by
      rw [← hker_ψB, RingHom.mem_ker]; change ψB (φP u) = 0; rw [hψB_φP, (hmk0_zero _).mpr huI0]))
    have hX0 : Ideal.Quotient.mk A1 (φP (MvPolynomial.X 0 - MvPolynomial.C a1)) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem, map_sub,
        show φP (MvPolynomial.X 0) = LX by simp only [φP, jetCoeffAlgHom, MvPolynomial.aeval_X, Matrix.cons_val_zero, LX, xB],
        show φP (MvPolynomial.C a1) = MvPolynomial.C a1 by simp [φP, jetCoeffAlgHom]]
      exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
    rw [hu0, hX0, zero_mul, add_zero]
  · -- (c) Double-cut finrank bound (`r = 2`).
    intro a1 t2 a2 I1 Lt2 A2 I2 hI0_le hI1_sat huS hfinI2
    refine finrank_quot_le_of_away_genA3 I2 A2 φP ?_ a (k - 2) huS
      (fun j => coeffNumA3 a Fp k j.1) (fun j => Ideal.mem_sup_left (hcoeffNum_modA j))
    have hI01_ker : ∀ f ∈ I0 ⊔ Ideal.span {MvPolynomial.X 0 - MvPolynomial.C a1}, Ideal.Quotient.mk A2 (φP f) = 0 := fun f hf => by
      obtain ⟨u, huI0, v, hvX, rfl⟩ := Submodule.mem_sup.mp hf
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hvX
      rw [map_add, map_mul, map_add, map_mul]
      have hu0 : Ideal.Quotient.mk A2 (φP u) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left (by
        change φP u ∈ A; rw [← hker_ψB, RingHom.mem_ker]; change ψB (φP u) = 0; rw [hψB_φP, (hmk0_zero _).mpr huI0]))
      have hX0 : Ideal.Quotient.mk A2 (φP (MvPolynomial.X 0 - MvPolynomial.C a1)) = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem, map_sub,
          show φP (MvPolynomial.X 0) = LX by simp only [φP, jetCoeffAlgHom, MvPolynomial.aeval_X, Matrix.cons_val_zero, LX, xB],
          show φP (MvPolynomial.C a1) = MvPolynomial.C a1 by simp [φP, jetCoeffAlgHom]]
        exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert _ _))
      rw [hu0, hX0, zero_mul, add_zero]
    intro f hf; obtain ⟨u, huI1, v, hvT, rfl⟩ := Submodule.mem_sup.mp hf
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hvT
    rw [map_add, map_mul, map_add, map_mul]
    have hu0 : Ideal.Quotient.mk A2 (φP u) = 0 := by
      obtain ⟨n, hn⟩ := hI1_sat huI1
      have hpow0 := hI01_ker _ hn
      rw [map_mul, map_pow, map_mul, map_pow] at hpow0
      exact (huS.pow n).mul_left_cancel (hpow0.trans (mul_zero _).symm)
    have hT0 : Ideal.Quotient.mk A2 (φP (cutA3 a Fp k t2 a2)) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem]
      have hdiff : φP (cutA3 a Fp k t2 a2) - φP a ^ (k - 2) * (Lt2 - MvPolynomial.C a2) ∈ A2 :=
        Ideal.mem_sup_left (hcutA3_modA t2 a2)
      have hlt2 : φP a ^ (k - 2) * (Lt2 - MvPolynomial.C a2) ∈ A2 :=
        Ideal.mul_mem_left A2 _ (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
      have : φP (cutA3 a Fp k t2 a2) =
          (φP (cutA3 a Fp k t2 a2) - φP a ^ (k - 2) * (Lt2 - MvPolynomial.C a2)) +
          φP a ^ (k - 2) * (Lt2 - MvPolynomial.C a2) := by ring
      rw [this]; exact Ideal.add_mem A2 hdiff hlt2
    rw [hu0, hT0, zero_mul, add_zero]
  · -- (d) Triple-cut finrank bound (`r = 3`).
    intro a1 t2 a2 t3 a3 I1 I2 Lt2 Lt3 A3 I3 hI0_le hI1_sat hI1_le hI2_sat huS hfinI3
    refine finrank_quot_le_of_away_genA3 I3 A3 φP ?_ a (k - 2) huS
      (fun j => coeffNumA3 a Fp k j.1) (fun j => Ideal.mem_sup_left (hcoeffNum_modA j))
    have hI01_ker : ∀ f ∈ I0 ⊔ Ideal.span {MvPolynomial.X 0 - MvPolynomial.C a1}, Ideal.Quotient.mk A3 (φP f) = 0 := fun f hf => by
      obtain ⟨u, huI0, v, hvX, rfl⟩ := Submodule.mem_sup.mp hf
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hvX
      rw [map_add, map_mul, map_add, map_mul]
      have hu0 : Ideal.Quotient.mk A3 (φP u) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left (by
        change φP u ∈ A; rw [← hker_ψB, RingHom.mem_ker]; change ψB (φP u) = 0; rw [hψB_φP, (hmk0_zero _).mpr huI0]))
      have hX0 : Ideal.Quotient.mk A3 (φP (MvPolynomial.X 0 - MvPolynomial.C a1)) = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem, map_sub,
          show φP (MvPolynomial.X 0) = LX by simp only [φP, jetCoeffAlgHom, MvPolynomial.aeval_X, Matrix.cons_val_zero, LX, xB],
          show φP (MvPolynomial.C a1) = MvPolynomial.C a1 by simp [φP, jetCoeffAlgHom]]
        exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert _ _))
      rw [hu0, hX0, zero_mul, add_zero]
    have hI1_ker : ∀ f ∈ I1, Ideal.Quotient.mk A3 (φP f) = 0 := fun f hf => by
      obtain ⟨n, hn⟩ := hI1_sat hf
      have hpow0 := hI01_ker _ hn
      rw [map_mul, map_pow, map_mul, map_pow] at hpow0
      exact (huS.pow n).mul_left_cancel (hpow0.trans (mul_zero _).symm)
    have hT2_0 : Ideal.Quotient.mk A3 (φP (cutA3 a Fp k t2 a2)) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem]
      have hdiff : φP (cutA3 a Fp k t2 a2) - φP a ^ (k - 2) * (Lt2 - MvPolynomial.C a2) ∈ A3 :=
        Ideal.mem_sup_left (hcutA3_modA t2 a2)
      have hlt2 : φP a ^ (k - 2) * (Lt2 - MvPolynomial.C a2) ∈ A3 :=
        Ideal.mul_mem_left A3 _ (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
      have : φP (cutA3 a Fp k t2 a2) =
          (φP (cutA3 a Fp k t2 a2) - φP a ^ (k - 2) * (Lt2 - MvPolynomial.C a2)) +
          φP a ^ (k - 2) * (Lt2 - MvPolynomial.C a2) := by ring
      rw [this]; exact Ideal.add_mem A3 hdiff hlt2
    have hI12_ker : ∀ f ∈ I1 ⊔ Ideal.span {cutA3 a Fp k t2 a2}, Ideal.Quotient.mk A3 (φP f) = 0 := fun f hf => by
      obtain ⟨u, huI1, v, hvT, rfl⟩ := Submodule.mem_sup.mp hf
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hvT
      rw [map_add, map_mul, map_add, map_mul, hI1_ker u huI1, hT2_0, zero_mul, add_zero]
    have hI2_ker : ∀ f ∈ I2, Ideal.Quotient.mk A3 (φP f) = 0 := fun f hf => by
      obtain ⟨n, hn⟩ := hI2_sat hf
      have hpow0 := hI12_ker _ hn
      rw [map_mul, map_pow, map_mul, map_pow] at hpow0
      exact (huS.pow n).mul_left_cancel (hpow0.trans (mul_zero _).symm)
    have hT3_0 : Ideal.Quotient.mk A3 (φP (cutA3 a Fp k t3 a3)) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem]
      have hdiff : φP (cutA3 a Fp k t3 a3) - φP a ^ (k - 2) * (Lt3 - MvPolynomial.C a3) ∈ A3 :=
        Ideal.mem_sup_left (hcutA3_modA t3 a3)
      have hlt3 : φP a ^ (k - 2) * (Lt3 - MvPolynomial.C a3) ∈ A3 :=
        Ideal.mul_mem_left A3 _ (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))))
      have : φP (cutA3 a Fp k t3 a3) =
          (φP (cutA3 a Fp k t3 a3) - φP a ^ (k - 2) * (Lt3 - MvPolynomial.C a3)) +
          φP a ^ (k - 2) * (Lt3 - MvPolynomial.C a3) := by ring
      rw [this]; exact Ideal.add_mem A3 hdiff hlt3
    intro f hf; obtain ⟨u, huI2, v, hvT, rfl⟩ := Submodule.mem_sup.mp hf
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hvT
    rw [map_add, map_mul, map_add, map_mul, hI2_ker u huI2, hT3_0, zero_mul, add_zero]

/-! ### Section 3: Public Ideal-Cut Helpers for `QuadSupport7065.lean` -/

/-- If `natDegree (affineHilbertPolynomial I) <= r` (`1 <= r`) and `H` avoids every minimal prime
of `I`, then `natDegree (affineHilbertPolynomial (I ⊔ ⟨H⟩)) <= r - 1`. -/
lemma natDegree_cut_le_pred4 {F σ : Type*} [Field F] [Finite σ]
    {I : Ideal (MvPolynomial σ F)} {r : ℕ} (hr : 1 ≤ r)
    (hI : (MvPolynomial.affineHilbertPolynomial I).natDegree ≤ r)
    {H : MvPolynomial σ F} (hH : ∀ P ∈ I.minimalPrimes, H ∉ P) :
    (MvPolynomial.affineHilbertPolynomial (I ⊔ Ideal.span {H})).natDegree ≤ r - 1 := by
  classical
  let J := I ⊔ Ideal.span {H}
  by_cases hJ : J = ⊤
  · change (MvPolynomial.affineHilbertPolynomial J).natDegree ≤ r - 1
    rw [hJ, MvPolynomial.affineHilbertPolynomial_top, Polynomial.natDegree_zero]; exact Nat.zero_le _
  let S := J.minimalPrimesFinset
  have hQ_deg : ∀ Q ∈ S, (MvPolynomial.affineHilbertPolynomial Q).natDegree ≤ r - 1 := fun Q hQ => by
    have hQm : J.IsMinimalPrime Q := Ideal.mem_minimalPrimesFinset.mp hQ
    have : Q.IsPrime := hQm.1.1
    obtain ⟨P, hPmin, hPQ⟩ := Ideal.exists_minimalPrimes_le (show I ≤ Q from le_sup_left.trans hQm.1.2)
    have hPH_le : P ⊔ Ideal.span {H} ≤ Q :=
      sup_le hPQ ((Ideal.span_singleton_le_iff_mem _).mpr (hQm.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self H))))
    have hP_deg : (MvPolynomial.affineHilbertPolynomial P).natDegree ≤ r :=
      (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hPmin.1.2).trans hI
    have hcut := (MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
      hPmin.1.1 (hH P hPmin) (b := H.totalDegree) le_rfl).1
    exact (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hPH_le).trans (by omega)
  have hrad_eq : J.radical = ⨅ Q ∈ S, Q := by
    apply le_antisymm
    · refine le_iInf₂ fun Q hQ => (Ideal.mem_minimalPrimesFinset.mp hQ).1.1.radical_le_iff.mpr (Ideal.mem_minimalPrimesFinset.mp hQ).1.2
    · rw [Ideal.radical_eq_sInf]; refine le_sInf fun Q hQ => ?_
      have : Q.IsPrime := hQ.2
      obtain ⟨P, hPmin, hPQ⟩ := Ideal.exists_minimalPrimes_le hQ.1
      exact (iInf₂_le P (Ideal.mem_minimalPrimesFinset.mpr hPmin)).trans hPQ
  have hfunc_le : ∀ N : ℕ, MvPolynomial.affineHilbertFunction J.radical N ≤
      ∑ Q ∈ S, MvPolynomial.affineHilbertFunction Q N := fun N => by
    let φ : MvPolynomial.quotientDegreeLE J.radical N →ₗ[F] (Q : S) → MvPolynomial.quotientDegreeLE Q.1 N :=
      { toFun := fun x Q =>
          ⟨Ideal.Quotient.factor (hrad_eq ▸ iInf₂_le Q.1 Q.2) x.1, by
            obtain ⟨p, hp, hpx⟩ := x.2; exact ⟨p, hp, by rw [← hpx]; rfl⟩⟩
        map_add' := fun x y => by ext Q; exact map_add _ _ _
        map_smul' := fun c x => by
          ext Q; change Ideal.Quotient.factor _ (c • x.1) = c • Ideal.Quotient.factor _ x.1
          rw [Algebra.smul_def, Algebra.smul_def, map_mul]; rfl }
    have hφ_inj : Function.Injective φ := fun x y hxy => by
      apply Subtype.ext
      obtain ⟨px, hpx⟩ := Ideal.Quotient.mk_surjective x.1
      obtain ⟨py, hpy⟩ := Ideal.Quotient.mk_surjective y.1
      rw [← hpx, ← hpy, Ideal.Quotient.eq, hrad_eq, Ideal.mem_iInf]
      intro Q; rw [Ideal.mem_iInf]; intro hQ
      have hQeq := congrArg (fun f : (Q : S) → MvPolynomial.quotientDegreeLE Q.1 N => (f ⟨Q, hQ⟩).1) hxy
      change Ideal.Quotient.factor _ x.1 = Ideal.Quotient.factor _ y.1 at hQeq
      rw [← hpx, ← hpy] at hQeq; exact Ideal.Quotient.eq.mp hQeq
    have : ∀ Q : S, Module.Free F (MvPolynomial.quotientDegreeLE Q.1 N) := fun _ => Module.Free.of_divisionRing _ _
    have hfin := LinearMap.finrank_le_finrank_of_injective hφ_inj
    rw [Module.finrank_pi_fintype] at hfin
    exact hfin.trans_eq (Finset.sum_coe_sort S (fun Q => Module.finrank F (MvPolynomial.quotientDegreeLE Q N)))
  rw [← MvPolynomial.natDegree_affineHilbertPolynomial_radical J]
  have hrad_ne_top : J.radical ≠ ⊤ := fun htop => hJ (Ideal.radical_eq_top.mp htop)
  let PR := MvPolynomial.affineHilbertPolynomial J.radical
  let PS := ∑ Q ∈ S, MvPolynomial.affineHilbertPolynomial Q
  have hPS_deg : PS.natDegree ≤ r - 1 :=
    (Polynomial.natDegree_sum_le S _).trans (Finset.sup_le fun Q hQ => hQ_deg Q hQ)
  have hev_PR := MvPolynomial.eventually_eval_affineHilbertPolynomial J.radical
  have hev_PS : ∀ᶠ N : ℕ in Filter.atTop, PS.eval (N : ℚ) = ∑ Q ∈ S, (MvPolynomial.affineHilbertFunction Q N : ℚ) := by
    have hall : ∀ᶠ N : ℕ in Filter.atTop, ∀ Q ∈ S,
        (MvPolynomial.affineHilbertPolynomial Q).eval (N : ℚ) = (MvPolynomial.affineHilbertFunction Q N : ℚ) :=
      Filter.eventually_all_finset S |>.mpr fun Q _ => MvPolynomial.eventually_eval_affineHilbertPolynomial Q
    filter_upwards [hall] with N hN
    dsimp only [PS]; rw [← Polynomial.coe_evalRingHom, map_sum]; exact Finset.sum_congr rfl fun Q hQ => hN Q hQ
  have hev_le : ∀ᶠ N : ℕ in Filter.atTop, PR.eval (N : ℚ) ≤ PS.eval (N : ℚ) := by
    filter_upwards [hev_PR, hev_PS] with N hPR hPS; rw [hPR, hPS]; exact_mod_cast hfunc_le N
  by_contra hgt; push Not at hgt; change r - 1 < PR.natDegree at hgt
  have hlt_deg : PS.degree < PR.degree := Polynomial.degree_lt_degree (by omega)
  have hdiff_lc : (PR - PS).leadingCoeff = PR.leadingCoeff := Polynomial.leadingCoeff_sub_of_degree_lt hlt_deg
  have hdiff_pos : 0 < (PR - PS).leadingCoeff := hdiff_lc ▸ MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos hrad_ne_top
  have hdiff_natDeg : (PR - PS).natDegree = PR.natDegree := Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega)
  have htend : Filter.Tendsto (fun N : ℕ => (PR - PS).eval (N : ℚ)) Filter.atTop Filter.atTop :=
    (Polynomial.tendsto_atTop_of_leadingCoeff_nonneg (P := PR - PS) (by
      rw [Polynomial.degree_eq_natDegree (fun h0 => by rw [h0, Polynomial.leadingCoeff_zero] at hdiff_pos; linarith),
        hdiff_natDeg]; exact_mod_cast (show 1 ≤ PR.natDegree by omega)) hdiff_pos.le).comp
      (Filter.tendsto_atTop_atTop.mpr fun q : ℚ => ⟨Nat.ceil q, fun n hn => (Nat.le_ceil q).trans (by exact_mod_cast hn)⟩)
  obtain ⟨N, hNle, hNpos⟩ := (hev_le.and (htend.eventually (Filter.eventually_gt_atTop 0))).exists
  rw [Polynomial.eval_sub] at hNpos; linarith

/-- Over any infinite field `F`, avoiding a finite set `bad`, every `L - C a * s` avoids all primes `P ∈ Ps`
where `s ∉ P`. -/
lemma exists_scalar_avoiding_primes4 {F σ : Type*} [Field F] [Infinite F]
    (Ps : Finset (Ideal (MvPolynomial σ F))) (hPs : ∀ P ∈ Ps, P.IsPrime)
    (L0 s : MvPolynomial σ F) (hs : ∀ P ∈ Ps, s ∉ P) :
    ∃ bad : Finset F, ∀ a : F, a ∉ bad → ∀ P ∈ Ps, L0 - MvPolynomial.C a * s ∉ P := by
  classical
  have huniq : ∀ P ∈ Ps, ∀ a1 a2 : F, L0 - MvPolynomial.C a1 * s ∈ P → L0 - MvPolynomial.C a2 * s ∈ P → a1 = a2 := by
    intro P hP a1 a2 h1 h2
    have hdiff : MvPolynomial.C (a2 - a1) * s ∈ P := by
      have : MvPolynomial.C (a2 - a1) * s = (L0 - MvPolynomial.C a1 * s) - (L0 - MvPolynomial.C a2 * s) := by
        rw [map_sub]; ring
      rw [this]; exact Ideal.sub_mem P h1 h2
    rcases (hPs P hP).mem_or_mem hdiff with hC | hsP
    · by_contra hne
      have hu : IsUnit (MvPolynomial.C (a2 - a1) : MvPolynomial σ F) :=
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hne))).map MvPolynomial.C
      exact (hPs P hP).ne_top (Ideal.eq_top_of_isUnit_mem P hC hu)
    · exact (hs P hP hsP).elim
  let pick (P : Ideal (MvPolynomial σ F)) : Finset F :=
    if h : ∃ a : F, L0 - MvPolynomial.C a * s ∈ P then {Classical.choose h} else ∅
  refine ⟨Ps.biUnion pick, fun a ha P hP hmem => ha ?_⟩
  refine Finset.mem_biUnion.mpr ⟨P, hP, ?_⟩
  have hex : ∃ b : F, L0 - MvPolynomial.C b * s ∈ P := ⟨a, hmem⟩
  dsimp only [pick]
  rw [dite_eq_left hex, Finset.mem_singleton]
  exact huniq P hP a (Classical.choose hex) hmem (Classical.choose_spec hex)

end

end Koala7065.QuadSupport

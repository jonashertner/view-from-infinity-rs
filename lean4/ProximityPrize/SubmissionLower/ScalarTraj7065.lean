import ProximityPrize.SubmissionLower.StaticSurface7000

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

/-!
# Scalar Trajectory Ideal Reconstruction (`ScalarTraj7065.lean`)
Provides the polynomial-input version `invariant_trajectory_char_p_poly` of
`StaticSurface7000.invariant_trajectory_char_p` and `coeffPointPoly`,
for downstream `GraphSurface7044` scalar list-decoding closure at `70.65` (`A = 178,808`).
-/

namespace Koala7065.ScalarTraj
set_option linter.style.haveILetI false

open Polynomial MvPolynomial Finset
open K1 (I K node)
open K1_14 (L liftPoly)
open K1_14_1 (nodeL)
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (OfDim sectionIdeal)
open K1_13_6_2_4_1 (positiveDiagonal positiveDiagonal_apply)
open Low48BentCycle (diagonalExponents mixedDegree)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 jetPoint)
open Koala7000.Bezout3Cap (toGeo5 ext5 ext5_colon ext5_sup_span LengthAt4 DimLE4 OfDim4
  dimLE4_bot dimLE4_of_le dimLE4_after_section one_le_lengthAt4 pointKer4 pointKer4_injective)
open Koala7014.Bezout4Cap
open Koala7000.StaticDiff
open Koala7000.StaticSurface
open scoped Polynomial BigOperators

noncomputable section

noncomputable local instance : CommRing Poly4 := inferInstance

private def mkQuotAlgHom {R S : Type*} [CommRing R] [CommRing S]
    (I : Ideal R) [Algebra (R ⧸ I) S] : R →+* S :=
  (algebraMap (R ⧸ I) S).comp (Ideal.Quotient.mk I)

private lemma mkQuotAlgHom_apply {R S : Type*} [CommRing R] [CommRing S]
    (I : Ideal R) [Algebra (R ⧸ I) S] (u : R) :
    mkQuotAlgHom (S := S) I u = algebraMap (R ⧸ I) S (Ideal.Quotient.mk I u) := rfl

private noncomputable def fracLiftQuot {R S : Type*} [CommRing R] [Field S]
    (P : Ideal R) [P.IsPrime] (f : R →+* S) (hf : ∀ x ∈ P, f x = 0)
    (hinj : ∀ x, f x = 0 → x ∈ P) : FractionRing (R ⧸ P) →+* S :=
  letI : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
  IsFractionRing.lift (g := Ideal.Quotient.lift P f hf) fun a b hab => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [Ideal.Quotient.eq]; exact hinj (x - y) (by rw [map_sub, sub_eq_zero]; exact hab)

private lemma fracLiftQuot_mk {R S : Type*} [CommRing R] [Field S]
    (P : Ideal R) [P.IsPrime] (f : R →+* S) (hf : ∀ x ∈ P, f x = 0)
    (hinj : ∀ x, f x = 0 → x ∈ P) (x : R) :
    fracLiftQuot P f hf hinj (algebraMap (R ⧸ P) (FractionRing (R ⧸ P)) (Ideal.Quotient.mk P x)) = f x := by
  letI : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
  exact IsFractionRing.lift_algebraMap _ (Ideal.Quotient.mk P x)

private lemma fracQuot_algebraMap_apply {R : Type*} [CommRing R] (P : Ideal R) [P.IsPrime]
    {L : Type*} [CommRing L] [Algebra L R] (a : L) :
    algebraMap L (FractionRing (R ⧸ P)) a =
      algebraMap (R ⧸ P) (FractionRing (R ⧸ P)) (Ideal.Quotient.mk P (algebraMap L R a)) := by
  letI : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
  rw [IsScalarTower.algebraMap_apply L (R ⧸ P) (FractionRing (R ⧸ P))]
  rfl

private lemma fracQuot_algebraMap_mvPoly {L B σ : Type*} [CommRing L] [CommRing B] [Algebra L B]
    (P : Ideal (MvPolynomial σ B)) [P.IsPrime] (a : L) :
    letI : IsDomain (MvPolynomial σ B ⧸ P) := Ideal.Quotient.isDomain P
    algebraMap L (FractionRing (MvPolynomial σ B ⧸ P)) a =
      algebraMap (MvPolynomial σ B ⧸ P) (FractionRing (MvPolynomial σ B ⧸ P))
        (Ideal.Quotient.mk P (MvPolynomial.C (algebraMap L B a))) := by
  letI : IsDomain (MvPolynomial σ B ⧸ P) := Ideal.Quotient.isDomain P
  rw [IsScalarTower.algebraMap_apply L B (FractionRing (MvPolynomial σ B ⧸ P)),
    IsScalarTower.algebraMap_apply B (MvPolynomial σ B ⧸ P) (FractionRing (MvPolynomial σ B ⧸ P))]
  rfl

private lemma fracPoly_algebraMap_apply {L E : Type*} [CommRing L] [Field E] [Algebra L E] (a : L) :
    algebraMap L (FractionRing (Polynomial E)) a =
      algebraMap (Polynomial E) (FractionRing (Polynomial E)) (Polynomial.C (algebraMap L E a)) := by
  rw [IsScalarTower.algebraMap_apply L E (FractionRing (Polynomial E)),
    IsScalarTower.algebraMap_apply E (Polynomial E) (FractionRing (Polynomial E)),
    Polynomial.algebraMap_eq]

private lemma fracQuot_localization_mk {R : Type*} [CommRing R] (P : Ideal R) [P.IsPrime]
    (a : R ⧸ P) (b : nonZeroDivisors (R ⧸ P)) :
    letI : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
    Localization.mk a b =
      algebraMap (R ⧸ P) (FractionRing (R ⧸ P)) a *
        (algebraMap (R ⧸ P) (FractionRing (R ⧸ P)) b.1)⁻¹ := by
  letI : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
  have hb : algebraMap (R ⧸ P) (FractionRing (R ⧸ P)) b.1 ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (R ⧸ P) (FractionRing (R ⧸ P)))).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp b.2)
  rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one]
  congr 1; apply mul_left_cancel₀ hb
  rw [mul_inv_cancel₀ hb, ← map_one (algebraMap (R ⧸ P) (FractionRing (R ⧸ P)))]
  exact IsLocalization.mk'_spec' (FractionRing (R ⧸ P)) (1 : R ⧸ P) b

private lemma trdeg_eq_of_ringEquiv.{u, v} {L : Type v} {K1 K2 : Type u} [Field L] [Field K1] [Field K2]
    [Algebra L K1] [Algebra L K2] (f : K1 →+* K2) (hbij : Function.Bijective f)
    (hcomm : ∀ a : L, f (algebraMap L K1 a) = algebraMap L K2 a) :
    Algebra.trdeg L K1 = Algebra.trdeg L K2 :=
  (AlgEquiv.ofBijective { toRingHom := f, commutes' := hcomm } hbij).trdeg_eq

private lemma trdeg_eq_of_fracLiftQuot.{u} {L B σ KT : Type u}
    [Field L] [CommRing B] [Field KT] [Algebra L B] [Algebra L KT]
    (P : Ideal (MvPolynomial σ B)) [P.IsPrime]
    (f : MvPolynomial σ B →+* KT) (hf : ∀ x ∈ P, f x = 0) (hinj : ∀ x, f x = 0 → x ∈ P)
    (hsurj : Function.Surjective (fracLiftQuot P f hf hinj))
    (hcomm : ∀ a : L, f (MvPolynomial.C (algebraMap L B a)) = algebraMap L KT a) :
    Algebra.trdeg L (FractionRing (MvPolynomial σ B ⧸ P)) = Algebra.trdeg L KT := by
  letI : IsDomain (MvPolynomial σ B ⧸ P) := Ideal.Quotient.isDomain P
  exact trdeg_eq_of_ringEquiv (fracLiftQuot P f hf hinj)
    ⟨RingHom.injective _, hsurj⟩ fun a => by
      rw [fracQuot_algebraMap_mvPoly P a, fracLiftQuot_mk, hcomm a]

private lemma isAlgebraic_aeval {E K : Type*} [Field E] [Field K] [Algebra E K]
    {x : K} (hx : IsAlgebraic E x) (p : Polynomial E) :
    IsAlgebraic E (Polynomial.aeval x p) := by
  induction p using Polynomial.induction_on' with
  | add p1 p2 h1 h2 => rw [map_add]; exact h1.add h2
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    exact (isAlgebraic_algebraMap c).mul (hx.pow n)

private lemma isAlgebraic_poly4_of_gens {K : Type*} [Field K] [Algebra L K]
    (E : IntermediateField L K) (f : Poly4 →+* K)
    (hL : ∀ a : L, f (MvPolynomial.C (algebraMap (Polynomial L) BaseField (Polynomial.C a))) =
      algebraMap E K (algebraMap L E a))
    (hX : IsAlgebraic E (f (MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X))))
    (h0 : IsAlgebraic E (f (MvPolynomial.X 0)))
    (h1 : IsAlgebraic E (f (MvPolynomial.X 1)))
    (h2 : IsAlgebraic E (f (MvPolynomial.X 2)))
    (h3 : IsAlgebraic E (f (MvPolynomial.X 3)))
    (p : Poly4) : IsAlgebraic E (f p) := by
  induction p using MvPolynomial.induction_on with
  | C b =>
    refine Localization.induction_on b fun ⟨num, den⟩ => ?_
    have hpoly : ∀ s : Polynomial L,
        IsAlgebraic E (f (MvPolynomial.C (algebraMap (Polynomial L) BaseField s))) := by
      intro s
      induction s using Polynomial.induction_on' with
      | add a1 a2 h1 h2 => rw [map_add, map_add, map_add]; exact h1.add h2
      | monomial n a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, map_mul, map_pow, hL a]
        exact (isAlgebraic_algebraMap (algebraMap L E a)).mul (hX.pow n)
    have hden_ne : f (MvPolynomial.C (algebraMap (Polynomial L) BaseField den.1)) ≠ 0 := by
      have hdB : algebraMap (Polynomial L) BaseField den.1 ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial L) BaseField)).mpr
          (mem_nonZeroDivisors_iff_ne_zero.mp den.2)
      exact (isUnit_iff_ne_zero.mpr hdB |>.map (f.comp MvPolynomial.C)).ne_zero
    have hmk : f (MvPolynomial.C (Localization.mk num den)) =
        f (MvPolynomial.C (algebraMap (Polynomial L) BaseField num)) *
          (f (MvPolynomial.C (algebraMap (Polynomial L) BaseField den.1)))⁻¹ := by
      rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one, map_mul, map_mul]
      congr 1; apply mul_left_cancel₀ hden_ne
      rw [mul_inv_cancel₀ hden_ne, ← map_mul, ← map_mul, IsLocalization.mk'_spec', map_one, map_one, map_one]
    rw [hmk]
    exact (hpoly num).mul (hpoly den.1).inv
  | add a b ha hb => rw [map_add]; exact ha.add hb
  | mul_X a i ha =>
    rw [map_mul]; refine ha.mul ?_
    match i with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | 3 => exact h3

private lemma isAlgebraic_fractionRing_quot {E R : Type*} [Field E] [CommRing R]
    (P : Ideal R) [P.IsPrime]
    [Algebra E (FractionRing (R ⧸ P))]
    (h : ∀ f : R, IsAlgebraic E (algebraMap (R ⧸ P) (FractionRing (R ⧸ P)) (Ideal.Quotient.mk P f))) :
    Algebra.IsAlgebraic E (FractionRing (R ⧸ P)) := by
  letI : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
  refine ⟨fun z => ?_⟩
  refine Localization.induction_on z fun ⟨a, b⟩ => ?_
  obtain ⟨fa, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨fb, hfb⟩ := Ideal.Quotient.mk_surjective b.1
  rw [fracQuot_localization_mk P (Ideal.Quotient.mk P fa) b, ← hfb]
  exact (h fa).mul (h fb).inv

private lemma subfield_eq_top_of_fracQuot_mk {R : Type*} [CommRing R] (P : Ideal R) [P.IsPrime]
    (Rng : Subfield (FractionRing (R ⧸ P)))
    (h : ∀ r : R, algebraMap (R ⧸ P) (FractionRing (R ⧸ P)) (Ideal.Quotient.mk P r) ∈ Rng) :
    ∀ z : FractionRing (R ⧸ P), z ∈ Rng := by
  letI : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
  intro z
  refine Localization.induction_on z fun ⟨a, b⟩ => ?_
  obtain ⟨fa, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨fb, hfb⟩ := Ideal.Quotient.mk_surjective b.1
  rw [fracQuot_localization_mk P (Ideal.Quotient.mk P fa) b, ← hfb]
  exact Rng.mul_mem (h fa) (Rng.inv_mem (h fb))

private lemma adjoin_ringHom_mem_subfield {L K KT : Type*} [Field L] [Field K] [Field KT]
    [Algebra L K] (s : Set K) (φ : IntermediateField.adjoin L s →+* KT) (Rng : Subfield KT)
    (hL : ∀ a : L, φ (algebraMap L _ a) ∈ Rng)
    (hs : ∀ x (hx : x ∈ s), φ ⟨x, IntermediateField.subset_adjoin L s hx⟩ ∈ Rng)
    (e : IntermediateField.adjoin L s) : φ e ∈ Rng := by
  let E := IntermediateField.adjoin L s
  let S0_sf : Subfield K :=
    { carrier := { x | ∃ hx : x ∈ E, φ ⟨x, hx⟩ ∈ Rng }
      zero_mem' := ⟨E.zero_mem, by change φ 0 ∈ Rng; rw [map_zero]; exact Rng.zero_mem⟩
      one_mem' := ⟨E.one_mem, by change φ 1 ∈ Rng; rw [map_one]; exact Rng.one_mem⟩
      add_mem' := fun {x y} ⟨hx, hxR⟩ ⟨hy, hyR⟩ => ⟨E.add_mem hx hy, by
        change φ (⟨x, hx⟩ + ⟨y, hy⟩) ∈ Rng; rw [map_add]; exact Rng.add_mem hxR hyR⟩
      neg_mem' := fun {x} ⟨hx, hxR⟩ => ⟨E.neg_mem hx, by
        change φ (-⟨x, hx⟩) ∈ Rng; rw [map_neg]; exact Rng.neg_mem hxR⟩
      mul_mem' := fun {x y} ⟨hx, hxR⟩ ⟨hy, hyR⟩ => ⟨E.mul_mem hx hy, by
        change φ (⟨x, hx⟩ * ⟨y, hy⟩) ∈ Rng; rw [map_mul]; exact Rng.mul_mem hxR hyR⟩
      inv_mem' := fun {x} ⟨hx, hxR⟩ => ⟨E.inv_mem hx, by
        change φ (⟨x, hx⟩⁻¹) ∈ Rng; rw [map_inv₀]; exact Rng.inv_mem hxR⟩ }
  let S0 : IntermediateField L K :=
    { S0_sf with algebraMap_mem' := fun a => ⟨E.algebraMap_mem a, hL a⟩ }
  have hle : E ≤ S0 := IntermediateField.adjoin_le_iff.mpr fun x hx =>
    ⟨IntermediateField.subset_adjoin L s hx, hs x hx⟩
  exact (hle e.2).2

private lemma trdeg_intermediate_of_isAlgebraic.{u} {L K : Type u} [Field L] [Field K] [Algebra L K]
    (E : IntermediateField L K) (hE : Algebra.IsAlgebraic E K) :
    Algebra.trdeg L E = Algebra.trdeg L K := by
  have : FaithfulSMul L E :=
    ⟨fun {a b} hab => (algebraMap L E).injective (by simpa [Algebra.smul_def] using hab (1 : E))⟩
  have : FaithfulSMul E K :=
    ⟨fun {a b} hab => (algebraMap E K).injective (by simpa [Algebra.smul_def] using hab (1 : K))⟩
  have h1 := trdeg_add_eq (A := K) L E
  have h0 : Algebra.trdeg E K = 0 := trdeg_eq_zero
  rw [h0, add_zero] at h1
  exact h1

private noncomputable def clearDenom {F R σ : Type*} [CommRing F] [CommRing R] [Algebra F R] [Fintype σ]
    (S_pow : R) (num : σ → R) (p : MvPolynomial σ F) : R :=
  ∑ m ∈ p.support, algebraMap F R (p.coeff m) * S_pow ^ (p.totalDegree - m.sum fun _ e => e) *
    ∏ j : σ, num j ^ m j

private lemma map_clearDenom {F R K σ : Type*} [CommRing F] [CommRing R] [CommRing K]
    [Algebra F R] [Algebra F K] [Fintype σ] (ψ : R →+* K)
    (hψF : ∀ b : F, ψ (algebraMap F R b) = algebraMap F K b)
    (S_pow : R) (num : σ → R) (pt : σ → K) (hnum : ∀ j, ψ (num j) = ψ S_pow * pt j)
    (p : MvPolynomial σ F) :
    ψ (clearDenom S_pow num p) = ψ S_pow ^ p.totalDegree * MvPolynomial.eval₂ (algebraMap F K) pt p := by
  classical
  dsimp only [clearDenom]
  rw [map_sum, MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [map_mul, map_mul, hψF, map_pow, map_prod]
  have hprod : ∏ j : σ, ψ (num j ^ m j) =
      ψ S_pow ^ (m.sum fun _ e => e) * ∏ j : σ, pt j ^ m j := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_pow, hnum j, mul_pow]
  rw [hprod]
  have hle : (m.sum fun _ e => e) ≤ p.totalDegree := Finset.le_sup (f := fun s : σ →₀ ℕ => s.sum fun _ e => e) hm
  have hpow : ψ S_pow ^ (p.totalDegree - m.sum fun _ e => e) * ψ S_pow ^ (m.sum fun _ e => e) =
      ψ S_pow ^ p.totalDegree := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  calc algebraMap F K (p.coeff m) * ψ S_pow ^ (p.totalDegree - m.sum fun _ e => e) *
        (ψ S_pow ^ (m.sum fun _ e => e) * ∏ j : σ, pt j ^ m j)
      = algebraMap F K (p.coeff m) *
          (ψ S_pow ^ (p.totalDegree - m.sum fun _ e => e) * ψ S_pow ^ (m.sum fun _ e => e)) *
          ∏ j : σ, pt j ^ m j := by ring
    _ = algebraMap F K (p.coeff m) * ψ S_pow ^ p.totalDegree * ∏ j : σ, pt j ^ m j := by rw [hpow]
    _ = ψ S_pow ^ p.totalDegree * (algebraMap F K (p.coeff m) * ∏ j : σ, pt j ^ m j) := by ring

private lemma finrank_quot_le_of_away_gen {F R σ : Type*}
    [Field F] [CommRing R] [Algebra F R]
    (I : Ideal R) (A : Ideal (MvPolynomial σ F))
    (φ : R →ₐ[F] MvPolynomial σ F) (hker : ∀ r ∈ I, Ideal.Quotient.mk A (φ r) = 0)
    (S_el : R) (N : ℕ) (huS : IsUnit (Ideal.Quotient.mk A (φ S_el)))
    (num : σ → R)
    (hgen_rel : ∀ j : σ, φ (num j) - φ S_el ^ N * MvPolynomial.X j ∈ A)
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
    intro y
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hgen : ∀ j : σ, Ideal.Quotient.mk A (MvPolynomial.X j) ∈ Set.range πLoc := fun j => by
      let sN : Submonoid.powers S1 := ⟨S1 ^ N, ⟨N, rfl⟩⟩
      refine ⟨IsLocalization.mk' (Localization.Away S1) (Ideal.Quotient.mk I (num j)) sN, ?_⟩
      have hu_pow : IsUnit (Ideal.Quotient.mk A (φ S_el ^ N)) := by rw [map_pow]; exact huS.pow N
      apply hu_pow.mul_left_cancel
      have hspec := congrArg πLoc (IsLocalization.mk'_spec' (Localization.Away S1)
        (Ideal.Quotient.mk I (num j)) sN)
      rw [map_mul, hπLoc_eq, hπLoc_eq] at hspec
      have hSp : πQ (S1 ^ N) = Ideal.Quotient.mk A (φ S_el ^ N) := by rw [map_pow, map_pow]; rfl
      rw [hSp] at hspec
      rw [hspec]
      change Ideal.Quotient.mk A (φ (num j)) =
        Ideal.Quotient.mk A (φ S_el ^ N) * Ideal.Quotient.mk A (MvPolynomial.X j)
      rw [← map_mul, Ideal.Quotient.eq]
      exact hgen_rel j
    induction p using MvPolynomial.induction_on with
    | C b => refine ⟨algebraMap F _ b, ?_⟩; rw [AlgHom.commutes]; rfl
    | add a b ha hb =>
      obtain ⟨xa, hxa⟩ := ha; obtain ⟨xb, hxb⟩ := hb
      exact ⟨xa + xb, by rw [map_add, map_add, hxa, hxb]⟩
    | mul_X a j ha =>
      obtain ⟨xa, hxa⟩ := ha; obtain ⟨xj, hxj⟩ := hgen j
      exact ⟨xa * xj, by rw [map_mul, map_mul, hxa, hxj]⟩
  have hπQ_surj : Function.Surjective πQ := by
    intro y
    obtain ⟨z, rfl⟩ := hsurj y
    obtain ⟨x, rfl⟩ := localization_away_surjective (F := F) S1 z
    exact ⟨x, (hπLoc_eq x).symm⟩
  exact LinearMap.finrank_le_finrank_of_surjective (f := πQ.toLinearMap) hπQ_surj

private def derivFrac {R : Type*} [CommRing R] [IsDomain R]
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
      apply mul_right_cancel₀ hden1
      apply mul_right_cancel₀ hden2
      have h1 : (algebraMap R (FractionRing R) b1.1 * δR a1 - algebraMap R (FractionRing R) a1 * δR b1.1) *
          (algebraMap R (FractionRing R) b1.1 * algebraMap R (FractionRing R) b1.1)⁻¹ *
          (algebraMap R (FractionRing R) b1.1 * algebraMap R (FractionRing R) b1.1) =
          algebraMap R (FractionRing R) b1.1 * δR a1 - algebraMap R (FractionRing R) a1 * δR b1.1 :=
        inv_mul_cancel_right₀ hden1 _
      have h2 : (algebraMap R (FractionRing R) b2.1 * δR a2 - algebraMap R (FractionRing R) a2 * δR b2.1) *
          (algebraMap R (FractionRing R) b2.1 * algebraMap R (FractionRing R) b2.1)⁻¹ *
          (algebraMap R (FractionRing R) b2.1 * algebraMap R (FractionRing R) b2.1) =
          algebraMap R (FractionRing R) b2.1 * δR a2 - algebraMap R (FractionRing R) a2 * δR b2.1 :=
        inv_mul_cancel_right₀ hden2 _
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
        _ = (algebraMap R (FractionRing R) b2.1 * δR a2 - algebraMap R (FractionRing R) a2 * δR b2.1) *
              (algebraMap R (FractionRing R) b2.1 * algebraMap R (FractionRing R) b2.1)⁻¹ *
              (algebraMap R (FractionRing R) b1.1 * algebraMap R (FractionRing R) b1.1) *
              (algebraMap R (FractionRing R) b2.1 * algebraMap R (FractionRing R) b2.1) := by
            rw [mul_right_comm _ (algebraMap R (FractionRing R) b1.1 * _), h2])

private lemma derivFrac_mk {R : Type*} [CommRing R] [IsDomain R]
    (δR : R → FractionRing R)
    (hadd : ∀ a b, δR (a + b) = δR a + δR b)
    (hmul : ∀ a b, δR (a * b) = algebraMap R (FractionRing R) a * δR b + algebraMap R (FractionRing R) b * δR a)
    (a : R) (b : nonZeroDivisors R) :
    derivFrac δR hadd hmul (Localization.mk a b) =
      (algebraMap R (FractionRing R) b.1 * δR a - algebraMap R (FractionRing R) a * δR b.1) *
        (algebraMap R (FractionRing R) b.1 * algebraMap R (FractionRing R) b.1)⁻¹ :=
  rfl

private lemma derivFrac_one_R {R : Type*} [CommRing R] [IsDomain R]
    (δR : R → FractionRing R)
    (hmul : ∀ a b, δR (a * b) = algebraMap R (FractionRing R) a * δR b + algebraMap R (FractionRing R) b * δR a) :
    δR 1 = 0 := by
  have h := hmul 1 1
  simp only [mul_one, map_one, one_mul] at h
  have : δR 1 + 0 = δR 1 + δR 1 := by rw [add_zero]; exact h
  exact (add_left_cancel this).symm

private lemma derivFrac_algebraMap {R : Type*} [CommRing R] [IsDomain R]
    (δR : R → FractionRing R)
    (hadd : ∀ a b, δR (a + b) = δR a + δR b)
    (hmul : ∀ a b, δR (a * b) = algebraMap R (FractionRing R) a * δR b + algebraMap R (FractionRing R) b * δR a)
    (a : R) :
    derivFrac δR hadd hmul (algebraMap R (FractionRing R) a) = δR a := by
  change derivFrac δR hadd hmul (Localization.mk a 1) = δR a
  rw [derivFrac_mk, Submonoid.coe_one, map_one, derivFrac_one_R δR hmul]
  simp

private lemma derivFrac_add {R : Type*} [CommRing R] [IsDomain R]
    (δR : R → FractionRing R)
    (hadd : ∀ a b, δR (a + b) = δR a + δR b)
    (hmul : ∀ a b, δR (a * b) = algebraMap R (FractionRing R) a * δR b + algebraMap R (FractionRing R) b * δR a)
    (x y : FractionRing R) :
    derivFrac δR hadd hmul (x + y) = derivFrac δR hadd hmul x + derivFrac δR hadd hmul y := by
  refine Localization.induction_on₂ x y fun ⟨a1, b1⟩ ⟨a2, b2⟩ => ?_
  rw [Localization.add_mk, derivFrac_mk, derivFrac_mk, derivFrac_mk]
  dsimp only
  have hb1 : algebraMap R (FractionRing R) b1.1 ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr (mem_nonZeroDivisors_iff_ne_zero.mp b1.2)
  have hb2 : algebraMap R (FractionRing R) b2.1 ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr (mem_nonZeroDivisors_iff_ne_zero.mp b2.2)
  simp only [Submonoid.coe_mul, map_mul, map_add]
  rw [hadd, hmul, hmul, hmul]
  field_simp [hb1, hb2]
  ring

private lemma derivFrac_mul {R : Type*} [CommRing R] [IsDomain R]
    (δR : R → FractionRing R)
    (hadd : ∀ a b, δR (a + b) = δR a + δR b)
    (hmul : ∀ a b, δR (a * b) = algebraMap R (FractionRing R) a * δR b + algebraMap R (FractionRing R) b * δR a)
    (x y : FractionRing R) :
    derivFrac δR hadd hmul (x * y) = x * derivFrac δR hadd hmul y + y * derivFrac δR hadd hmul x := by
  refine Localization.induction_on₂ x y fun ⟨a1, b1⟩ ⟨a2, b2⟩ => ?_
  rw [Localization.mk_mul, derivFrac_mk, derivFrac_mk, derivFrac_mk]
  dsimp only
  have hb1 : algebraMap R (FractionRing R) b1.1 ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr (mem_nonZeroDivisors_iff_ne_zero.mp b1.2)
  have hb2 : algebraMap R (FractionRing R) b2.1 ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr (mem_nonZeroDivisors_iff_ne_zero.mp b2.2)
  have hmk1 : Localization.mk a1 b1 = algebraMap R (FractionRing R) a1 * (algebraMap R (FractionRing R) b1.1)⁻¹ := by
    rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one]
    congr 1; apply mul_left_cancel₀ hb1
    rw [mul_inv_cancel₀ hb1, ← map_one (algebraMap R (FractionRing R))]
    exact IsLocalization.mk'_spec' (FractionRing R) (1 : R) b1
  have hmk2 : Localization.mk a2 b2 = algebraMap R (FractionRing R) a2 * (algebraMap R (FractionRing R) b2.1)⁻¹ := by
    rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one]
    congr 1; apply mul_left_cancel₀ hb2
    rw [mul_inv_cancel₀ hb2, ← map_one (algebraMap R (FractionRing R))]
    exact IsLocalization.mk'_spec' (FractionRing R) (1 : R) b2
  rw [hmk1, hmk2]
  simp only [Submonoid.coe_mul, map_mul]
  rw [hmul, hmul]
  field_simp [hb1, hb2]
  ring

private lemma derivFrac_zero {R : Type*} [CommRing R] [IsDomain R]
    (δR : R → FractionRing R)
    (hadd : ∀ a b, δR (a + b) = δR a + δR b)
    (hmul : ∀ a b, δR (a * b) = algebraMap R (FractionRing R) a * δR b + algebraMap R (FractionRing R) b * δR a) :
    derivFrac δR hadd hmul 0 = 0 := by
  have h := derivFrac_add δR hadd hmul 0 0
  rw [add_zero] at h
  have : derivFrac δR hadd hmul 0 + 0 = derivFrac δR hadd hmul 0 + derivFrac δR hadd hmul 0 := by
    rw [add_zero]; exact h
  exact (add_left_cancel this).symm

private lemma derivFrac_neg {R : Type*} [CommRing R] [IsDomain R]
    (δR : R → FractionRing R)
    (hadd : ∀ a b, δR (a + b) = δR a + δR b)
    (hmul : ∀ a b, δR (a * b) = algebraMap R (FractionRing R) a * δR b + algebraMap R (FractionRing R) b * δR a)
    (x : FractionRing R) :
    derivFrac δR hadd hmul (-x) = -derivFrac δR hadd hmul x := by
  have h := derivFrac_add δR hadd hmul x (-x)
  rw [add_neg_cancel, derivFrac_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma derivFrac_sum {R : Type*} [CommRing R] [IsDomain R]
    (δR : R → FractionRing R)
    (hadd : ∀ a b, δR (a + b) = δR a + δR b)
    (hmul : ∀ a b, δR (a * b) = algebraMap R (FractionRing R) a * δR b + algebraMap R (FractionRing R) b * δR a)
    {ι : Type*} (s : Finset ι) (f : ι → FractionRing R) :
    derivFrac δR hadd hmul (∑ i ∈ s, f i) = ∑ i ∈ s, derivFrac δR hadd hmul (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using derivFrac_zero δR hadd hmul
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, derivFrac_add, ih]

private lemma derivFrac_pow {R : Type*} [CommRing R] [IsDomain R]
    (δR : R → FractionRing R)
    (hadd : ∀ a b, δR (a + b) = δR a + δR b)
    (hmul : ∀ a b, δR (a * b) = algebraMap R (FractionRing R) a * δR b + algebraMap R (FractionRing R) b * δR a)
    (x : FractionRing R) : ∀ n : ℕ,
    derivFrac δR hadd hmul (x ^ n) = (n : FractionRing R) * x ^ (n - 1) * derivFrac δR hadd hmul x
  | 0 => by
    rw [pow_zero, Nat.cast_zero, zero_mul, zero_mul, ← map_one (algebraMap R (FractionRing R)),
      derivFrac_algebraMap, derivFrac_one_R δR hmul]
  | n + 1 => by
    rw [pow_succ, derivFrac_mul, derivFrac_pow δR hadd hmul x n]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [pow_succ x m]; ring

private def derivFracConstSubfield {R : Type*} [CommRing R] [IsDomain R]
    (δR : R → FractionRing R)
    (hadd : ∀ a b, δR (a + b) = δR a + δR b)
    (hmul : ∀ a b, δR (a * b) = algebraMap R (FractionRing R) a * δR b + algebraMap R (FractionRing R) b * δR a) :
    Subfield (FractionRing R) where
  carrier := { x | derivFrac δR hadd hmul x = 0 }
  zero_mem' := derivFrac_zero δR hadd hmul
  one_mem' := by
    change derivFrac δR hadd hmul 1 = 0
    rw [← map_one (algebraMap R (FractionRing R)), derivFrac_algebraMap, derivFrac_one_R δR hmul]
  add_mem' := fun hx hy => by change derivFrac δR hadd hmul (_ + _) = 0; rw [derivFrac_add, hx, hy, add_zero]
  neg_mem' := fun hx => by change derivFrac δR hadd hmul (-_) = 0; rw [derivFrac_neg, hx, neg_zero]
  mul_mem' := fun hx hy => by change derivFrac δR hadd hmul (_ * _) = 0; rw [derivFrac_mul, hx, hy]; ring
  inv_mem' := fun {x} hx => by
    change derivFrac δR hadd hmul x⁻¹ = 0
    by_cases hx0 : x = 0
    · rw [hx0, inv_zero, derivFrac_zero]
    · have h1 := derivFrac_mul δR hadd hmul x x⁻¹
      rw [mul_inv_cancel₀ hx0, ← map_one (algebraMap R (FractionRing R)), derivFrac_algebraMap,
        derivFrac_one_R δR hmul, hx, mul_zero, add_zero] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left hx0

/-- Evaluating a univariate polynomial over any subfield of constants of a derivation `δ` at `x` with `δ(x) = 1`. -/
private lemma derivFrac_eval_constPoly {R E : Type*} [CommRing R] [IsDomain R]
    [Field E] [Algebra E (FractionRing R)]
    (δR : R → FractionRing R)
    (hadd : ∀ a b, δR (a + b) = δR a + δR b)
    (hmul : ∀ a b, δR (a * b) = algebraMap R (FractionRing R) a * δR b + algebraMap R (FractionRing R) b * δR a)
    (hE : ∀ c : E, derivFrac δR hadd hmul (algebraMap E (FractionRing R) c) = 0)
    (x : FractionRing R) (hx : derivFrac δR hadd hmul x = 1) (p : Polynomial E) :
    derivFrac δR hadd hmul (Polynomial.aeval x p) = Polynomial.aeval x p.derivative := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, Polynomial.derivative_add, map_add, derivFrac_add, ha, hb]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial,
      derivFrac_mul, derivFrac_pow, hx, mul_one, hE c, mul_zero, add_zero]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, map_mul, map_natCast]
      ring

/-- Transcendence degree of `FractionRing (MvPolynomial (Fin m) BaseField ⧸ P)` over `BaseField`
equals `(affineHilbertPolynomial P).natDegree`. -/
private lemma trdeg_fractionRing_quotient {F : Type} [Field F] {m : ℕ} {P : Ideal (MvPolynomial (Fin m) F)}
    (hP : P.IsPrime) :
    Algebra.trdeg F (FractionRing (MvPolynomial (Fin m) F ⧸ P)) =
      ((MvPolynomial.affineHilbertPolynomial P).natDegree : Cardinal) := by
  let Q := MvPolynomial (Fin m) F ⧸ P
  have : IsDomain Q := Ideal.Quotient.isDomain P
  obtain ⟨d, ψ, hψ_inj, hψ_fin⟩ := exists_finite_inj_algHom_of_fg F Q
  have hd : (MvPolynomial.affineHilbertPolynomial P).natDegree = d := by
    have h1 := MvPolynomial.natDegree_affineHilbertPolynomial_eq_card_of_finite_of_injective ψ hψ_fin hψ_inj
    simpa [Nat.card_fin] using h1
  let ιQ : Q →+* FractionRing Q := algebraMap Q (FractionRing Q)
  let t : Fin d → FractionRing Q := fun i => ιQ (ψ (MvPolynomial.X i))
  have ht_ind : AlgebraicIndependent F t := by
    rw [algebraicIndependent_iff_injective_aeval]
    have heq : (MvPolynomial.aeval t).toRingHom = ιQ.comp ψ.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [ιQ, Algebra.algebraMap_eq_smul_one]
      · intro i; simp [t]
    change Function.Injective (MvPolynomial.aeval t).toRingHom
    rw [heq]
    exact (IsFractionRing.injective Q (FractionRing Q)).comp hψ_inj
  have hQ_int : ∀ q : Q,
      IsAlgebraic (Algebra.adjoin F (Set.range t)) (ιQ q) := by
    intro q
    let _ : Algebra (MvPolynomial (Fin d) F) Q := ψ.toRingHom.toAlgebra
    have : Module.Finite (MvPolynomial (Fin d) F) Q := hψ_fin
    obtain ⟨p, hp_mon, hp_ev⟩ :=
      (Algebra.IsIntegral.of_finite (MvPolynomial (Fin d) F) Q).isIntegral q
    let toAdj : MvPolynomial (Fin d) F →ₐ[F] Algebra.adjoin F (Set.range t) :=
      MvPolynomial.aeval (fun i : Fin d => (⟨t i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin F (Set.range t)))
    refine ⟨p.map toAdj.toRingHom, (hp_mon.map toAdj.toRingHom).ne_zero, ?_⟩
    have hcomp : ∀ r : MvPolynomial (Fin d) F,
        ((toAdj r : Algebra.adjoin F (Set.range t)) : FractionRing Q) = ιQ (ψ r) := by
      intro r
      induction r using MvPolynomial.induction_on with
      | C c => simp [toAdj, ιQ, Algebra.algebraMap_eq_smul_one]
      | add a b ha hb => simp [map_add, ha, hb]
      | mul_X a i ha =>
        rw [map_mul, Subalgebra.coe_mul, ha, map_mul, map_mul]
        congr 1; simp [toAdj, t]
    have hev : ∀ p0 : Polynomial (MvPolynomial (Fin d) F),
        Polynomial.aeval (ιQ q) (p0.map toAdj.toRingHom) = ιQ (Polynomial.aeval q p0) := by
      intro p0
      induction p0 using Polynomial.induction_on' with
      | add a b ha hb => rw [Polynomial.map_add, map_add, map_add, ha, hb, map_add]
      | monomial n c =>
        rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial, map_mul, map_pow]
        congr 1; exact hcomp c
    have hp_ev' : Polynomial.aeval q p = 0 := hp_ev
    rw [hev p, hp_ev', map_zero]
  have hKQ_alg : Algebra.IsAlgebraic (Algebra.adjoin F (Set.range t)) (FractionRing Q) := by
    refine ⟨fun x => ?_⟩
    refine Localization.induction_on x fun ⟨a, b⟩ => ?_
    have hb_ne : ιQ b.1 ≠ 0 :=
      (map_ne_zero_iff ιQ (IsFractionRing.injective Q (FractionRing Q))).mpr (mem_nonZeroDivisors_iff_ne_zero.mp b.2)
    have hmk : Localization.mk a b = ιQ a * (ιQ b.1)⁻¹ := by
      rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one]
      congr 1; apply mul_left_cancel₀ hb_ne
      rw [mul_inv_cancel₀ hb_ne, ← map_one ιQ]
      exact IsLocalization.mk'_spec' (FractionRing Q) (1 : Q) b
    rw [hmk]
    have ha := hQ_int a
    have hb := hQ_int b.1
    have hbinv : IsAlgebraic (Algebra.adjoin F (Set.range t)) (ιQ b.1)⁻¹ := by
      obtain ⟨p, hp_ne, hp_ev⟩ := hb
      refine ⟨p.reverse, mt Polynomial.reverse_eq_zero.mp hp_ne, ?_⟩
      haveI : Invertible (ιQ b.1) := invertibleOfNonzero hb_ne
      have hrev := Polynomial.eval₂_reverse_eq_zero_iff
        (algebraMap (Algebra.adjoin F (Set.range t)) (FractionRing Q)) (ιQ b.1) p
      rw [invOf_eq_inv] at hrev
      rw [Polynomial.aeval_def] at hp_ev ⊢
      exact hrev.mpr hp_ev
    exact ha.mul hbinv
  have htb : IsTranscendenceBasis F t :=
    ht_ind.isTranscendenceBasis_iff_isAlgebraic.mpr hKQ_alg
  have hcard := htb.lift_cardinalMk_eq_trdeg
  simp only [Cardinal.mk_fintype, Fintype.card_fin, Cardinal.lift_id] at hcard
  rw [hd, ← hcard]

/-- `trdeg F (FractionRing (Polynomial F)) = 1` for any field `F`. -/
private lemma trdeg_fractionRing_polynomial.{u} (F : Type u) [Field F] :
    Algebra.trdeg F (FractionRing (Polynomial F)) = 1 := by
  have halg : Algebra.IsAlgebraic (Polynomial F) (FractionRing (Polynomial F)) := by
    refine ⟨fun x => ?_⟩
    refine Localization.induction_on x fun ⟨a, b⟩ => ?_
    refine ⟨Polynomial.C b.1 * Polynomial.X - Polynomial.C a, ?_, ?_⟩
    · intro h0
      have hc := congrArg (fun p : Polynomial (Polynomial F) => p.coeff 1) h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
        Polynomial.coeff_C, one_ne_zero, ite_false, sub_zero, Polynomial.coeff_zero] at hc
      exact mem_nonZeroDivisors_iff_ne_zero.mp b.2 hc
    · rw [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C,
        Localization.mk_eq_mk', IsLocalization.mk'_spec', sub_self]
  have htb := (IsTranscendenceBasis.polynomial PUnit.{u + 1} F).algebraMap_comp (A := FractionRing (Polynomial F))
  have hc := htb.lift_cardinalMk_eq_trdeg
  simp only [Cardinal.mk_fintype, Fintype.card_punit, Nat.cast_one, Cardinal.lift_id] at hc
  exact hc.symm

private lemma trdeg_fractionRing_poly_tower.{u} {L E : Type u} [Field L] [Field E] [Algebra L E] :
    Algebra.trdeg L (FractionRing (Polynomial E)) = Algebra.trdeg L E + 1 := by
  have : FaithfulSMul L E :=
    ⟨fun {a b} hab => (algebraMap L E).injective (by simpa [Algebra.smul_def] using hab (1 : E))⟩
  have : FaithfulSMul E (FractionRing (Polynomial E)) :=
    ⟨fun {a b} hab => (algebraMap E (FractionRing (Polynomial E))).injective
      (by simpa [Algebra.smul_def] using hab (1 : FractionRing (Polynomial E)))⟩
  have h1 := trdeg_add_eq (A := FractionRing (Polynomial E)) L E
  rw [trdeg_fractionRing_polynomial E] at h1
  exact h1.symm

private lemma ker_aeval_baseField_eq_map {σ K0 : Type*} [Field K0]
    [Algebra BaseField K0] [Algebra L K0] [IsScalarTower L BaseField K0]
    (c : σ → K0) (Esub : IntermediateField L K0) (hcE : ∀ j, c j ∈ Esub)
    (hxK_trans : ¬ IsAlgebraic Esub
      (algebraMap BaseField K0 (algebraMap (Polynomial L) BaseField Polynomial.X))) :
    RingHom.ker (MvPolynomial.aeval (R := BaseField) c).toRingHom =
      (RingHom.ker (MvPolynomial.aeval (R := L) c).toRingHom).map
        (MvPolynomial.map (algebraMap L BaseField)) := by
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
        algebraMap (Polynomial L) BaseField den * f.coeff u = algebraMap (Polynomial L) BaseField num := by
      intro u _
      obtain ⟨⟨num, den, hden⟩, hmk⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial L)) (f.coeff u)
      refine ⟨num, den, mem_nonZeroDivisors_iff_ne_zero.mp hden, ?_⟩
      rw [← hmk]; exact IsLocalization.mk'_spec' BaseField num ⟨den, hden⟩
    choose num den hden_ne hden_eq using fun u : f.support => hcoeff_frac u.1 u.2
    let D : Polynomial L := ∏ u ∈ f.support.attach, den u
    have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u _ => hden_ne u
    let coeffP (u : f.support) : Polynomial L := (∏ v ∈ f.support.attach.erase u, den v) * num u
    have hcoeffP_eq : ∀ u : f.support,
        algebraMap (Polynomial L) BaseField D * f.coeff u.1 = algebraMap (Polynomial L) BaseField (coeffP u) := fun u => by
      have hDsplit : D = (∏ v ∈ f.support.attach.erase u, den v) * den u :=
        (Finset.prod_erase_mul _ _ (Finset.mem_attach _ u)).symm
      rw [hDsplit, map_mul, mul_assoc, hden_eq u, ← map_mul]
    let fP : Polynomial (MvPolynomial σ L) :=
      ∑ u ∈ f.support.attach,
        ∑ i ∈ (coeffP u).support, Polynomial.monomial i (MvPolynomial.monomial u.1 ((coeffP u).coeff i))
    have hfP_eq : MvPolynomial.C (algebraMap (Polynomial L) BaseField D) * f =
        Polynomial.eval₂ (MvPolynomial.map ιLB) (MvPolynomial.C xB) fP := by
      dsimp only [fP]
      rw [← Polynomial.coe_eval₂RingHom, map_sum]
      conv_lhs => rw [← f.support_sum_monomial_coeff, Finset.mul_sum, ← Finset.sum_attach f.support]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_sum, MvPolynomial.C_mul_monomial, hcoeffP_eq u]
      have hpoly_eq : algebraMap (Polynomial L) BaseField (coeffP u) =
          ∑ i ∈ (coeffP u).support, ιLB ((coeffP u).coeff i) * xB ^ i := by
        conv_lhs => rw [(coeffP u).as_sum_support_C_mul_X_pow]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [map_mul, map_pow]; rfl
      rw [hpoly_eq, map_sum (MvPolynomial.monomial u.1)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, MvPolynomial.map_monomial,
        ← MvPolynomial.C_pow, mul_comm (MvPolynomial.monomial u.1 _), MvPolynomial.C_mul_monomial, mul_comm]
    let ψE : MvPolynomial σ L →+* Esub := (MvPolynomial.aeval cE).toRingHom
    let pE : Polynomial Esub := fP.map ψE
    have hpE_xK : Polynomial.aeval xK pE = 0 := by
      have hev : ∀ q : Polynomial (MvPolynomial σ L),
          Polynomial.aeval xK (q.map ψE) =
            ψB (Polynomial.eval₂ (MvPolynomial.map ιLB) (MvPolynomial.C xB) q) := by
        intro q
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
            | mul_X a j ha =>
              rw [map_mul, map_mul, map_mul, map_mul, ha]
              congr 1; simp [ψE, ψB, cE]
          have h2 : ψB (MvPolynomial.C xB) = xK := MvPolynomial.aeval_C c xB
          rw [h1, h2]
      have hf0 : ψB f = 0 := RingHom.mem_ker.mp hf
      rw [hev fP, ← hfP_eq, map_mul, hf0, mul_zero]
    have hpE_zero : pE = 0 := by
      by_contra hne
      exact hxK_trans ⟨pE, hne, hpE_xK⟩
    have hψE_val : ∀ g : MvPolynomial σ L, (ψE g : K0) = ψL g := fun g => by
      induction g using MvPolynomial.induction_on with
      | C a => simp [ψE, ψL]
      | add a b ha hb => rw [map_add, IntermediateField.coe_add, ha, hb, map_add]
      | mul_X a j ha => rw [map_mul, IntermediateField.coe_mul, ha, map_mul]; congr 1; simp [ψE, ψL, cE]
    have hfP_AL : ∀ i : ℕ, fP.coeff i ∈ A_L := fun i => by
      have hc := congrArg (fun p : Polynomial Esub => p.coeff i) hpE_zero
      rw [Polynomial.coeff_zero, Polynomial.coeff_map] at hc
      have hval := congrArg Subtype.val hc
      rw [hψE_val] at hval
      exact RingHom.mem_ker.mpr hval
    have hDf_A : MvPolynomial.C (algebraMap (Polynomial L) BaseField D) * f ∈ A := by
      rw [hfP_eq, Polynomial.eval₂_eq_sum_range]
      refine Ideal.sum_mem A fun i _ => Ideal.mul_mem_right _ A (Ideal.mem_map_of_mem _ (hfP_AL i))
    have hDB_ne : algebraMap (Polynomial L) BaseField D ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial L) BaseField)).mpr hD_ne
    have hf_eq : f = MvPolynomial.C (algebraMap (Polynomial L) BaseField D)⁻¹ *
        (MvPolynomial.C (algebraMap (Polynomial L) BaseField D) * f) := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hDB_ne, map_one, one_mul]
    rw [hf_eq]; exact Ideal.mul_mem_left A _ hDf_A
  · rw [Ideal.map_le_iff_le_comap]
    have heq : ∀ g : MvPolynomial σ L, ψB (MvPolynomial.map ιLB g) = ψL g := by
      intro g
      induction g using MvPolynomial.induction_on with
      | C a =>
        change MvPolynomial.aeval c (MvPolynomial.map ιLB (MvPolynomial.C a)) = MvPolynomial.aeval c (MvPolynomial.C a)
        rw [MvPolynomial.map_C, MvPolynomial.aeval_C, MvPolynomial.aeval_C, ← IsScalarTower.algebraMap_apply L BaseField K0]
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | mul_X a j ha => rw [map_mul, map_mul, map_mul, ha]; congr 1; simp [ψB, ψL]
    intro g hg
    change ψB (MvPolynomial.map ιLB g) = 0
    rw [heq g]; exact RingHom.mem_ker.mp hg

private lemma trdeg_contradiction_of_surj.{u} {L B σ E : Type u}
    [Field L] [Field B] [Field E] [Algebra L B] [Algebra L E]
    (Pτ : Ideal (MvPolynomial σ B)) [Pτ.IsPrime]
    (evτ : MvPolynomial σ B →+* FractionRing (Polynomial E))
    (hPτ_mem : ∀ x ∈ Pτ, evτ x = 0)
    (hPτ_ker : ∀ x, evτ x = 0 → x ∈ Pτ)
    (hsurj : Function.Surjective (fracLiftQuot Pτ evτ hPτ_mem hPτ_ker))
    (hcomm : ∀ a : L, evτ (MvPolynomial.C (algebraMap L B a)) =
      algebraMap (Polynomial E) (FractionRing (Polynomial E)) (Polynomial.C (algebraMap L E a)))
    {r : ℕ}
    (hB : Algebra.trdeg L B = 1)
    (hE : Algebra.trdeg L E = ((1 + r : ℕ) : Cardinal))
    (hPτ : Algebra.trdeg B (FractionRing (MvPolynomial σ B ⧸ Pτ)) ≤ (r : Cardinal)) :
    False := by
  letI : IsDomain (MvPolynomial σ B ⧸ Pτ) := Ideal.Quotient.isDomain Pτ
  let Kτ := FractionRing (MvPolynomial σ B ⧸ Pτ)
  let KT := FractionRing (Polynomial E)
  have hKT : Algebra.trdeg L KT = ((2 + r : ℕ) : Cardinal) := by
    rw [trdeg_fractionRing_poly_tower (L := L) (E := E), hE]
    push_cast; ring
  have heq : Algebra.trdeg L Kτ = Algebra.trdeg L KT :=
    trdeg_eq_of_fracLiftQuot Pτ evτ hPτ_mem hPτ_ker hsurj fun a => by
      rw [fracPoly_algebraMap_apply a, hcomm a]
  have hKτ : Algebra.trdeg L Kτ ≤ ((1 + r : ℕ) : Cardinal) := by
    have : FaithfulSMul L B :=
      ⟨fun {a b} hab => (algebraMap L B).injective (by simpa [Algebra.smul_def] using hab (1 : B))⟩
    have : FaithfulSMul B Kτ :=
      ⟨fun {a b} hab => (algebraMap B Kτ).injective (by simpa [Algebra.smul_def] using hab (1 : Kτ))⟩
    have h1 := trdeg_add_eq (A := Kτ) L B
    rw [hB] at h1
    rw [← h1]
    calc (1 : Cardinal) + Algebra.trdeg B Kτ
        ≤ 1 + (r : Cardinal) := add_le_add le_rfl hPτ
      _ = ((1 + r : ℕ) : Cardinal) := by push_cast; rfl
  rw [hKT] at heq
  rw [heq] at hKτ
  have hnat : 2 + r ≤ 1 + r := Nat.cast_le.mp hKτ
  omega

private lemma p7000_prime : Nat.Prime p7000 :=
  (CharP.char_is_prime_or_zero K p7000).resolve_right (by decide)

private lemma clearedDeriv_zero (R : Poly4) (k : ℕ) :
    clearedDeriv 2 R k 0 = sepH 2 R ^ (2 * (k - 2) - 1) * MvPolynomial.X 0 := by
  unfold clearedDeriv; simp

private lemma clearedDeriv_one (R : Poly4) (k : ℕ) :
    clearedDeriv 2 R k 1 = sepH 2 R ^ (2 * (k - 2) - 1) * MvPolynomial.X 1 := by
  unfold clearedDeriv; simp

private lemma clearedDeriv_two (R : Poly4) (k : ℕ) :
    clearedDeriv 2 R k 2 = sepH 2 R ^ (2 * (k - 2) - 1) * (2 * MvPolynomial.X 2) := by
  unfold clearedDeriv; simp

private lemma clearedDeriv_add_three (R : Poly4) (k r : ℕ) :
    clearedDeriv 2 R k (r + 3) =
      sepH 2 R ^ (2 * (k - 2) - 1 - (2 * (r + 1) - 1)) * numH 2 R (r + 1) := by
  unfold clearedDeriv
  simp only [show r + 3 ≠ 0 by omega, show r + 3 ≠ 1 by omega, show r + 3 ≠ 2 by omega,
    false_and, ite_false, show r + 3 - 2 = r + 1 by omega]

/-- Polynomial-ring derivative evaluation of `numH 2 R j` and `clearedDeriv 2 R k j` over any field `E`
extending `L` (`CharP E p7000`). -/
private lemma evalT_clearedDeriv_and_numH {E : Type*} [Field E] [Algebra L E]
    {R : Poly4} (hRZ : IsZFree R) {k : ℕ} (hk : 3 ≤ k)
    (U : Polynomial E) :
    let KT := FractionRing (Polynomial E)
    let ιT := algebraMap (Polynomial E) KT
    let embBT : BaseField →+* KT :=
      IsFractionRing.lift (g := ιT.comp (Polynomial.mapRingHom (algebraMap L E)))
        ((IsFractionRing.injective (Polynomial E) KT).comp
          (Polynomial.map_injective _ (RingHom.injective (algebraMap L E))))
    let ptT : Fin 4 → KT := ![ιT U, ιT U.derivative, ιT (Polynomial.C (2 : E)⁻¹ * U.derivative.derivative), 0]
    let evτ : Poly4 →+* KT := MvPolynomial.eval₂Hom embBT ptT
    evτ R = 0 →
    (∀ j : ℕ, 1 ≤ j →
      evτ (numH 2 R j) = evτ (sepH 2 R) ^ (2 * j - 1) * ιT (Polynomial.derivative^[j + 2] U)) ∧
    (∀ r : ℕ, r ≤ k →
      evτ (clearedDeriv 2 R k r) = evτ (sepH 2 R) ^ (2 * (k - 2) - 1) * ιT (Polynomial.derivative^[r] U)) := by
  intro KT ιT embBT ptT evτ hR0
  have h2E : (2 : E) ≠ 0 := by
    have h2L : (2 : L) ≠ 0 := by
      have h2K : (2 : K) ≠ 0 := by decide
      rw [show (2 : L) = algebraMap K L 2 by rw [map_ofNat]]
      exact (map_ne_zero_iff (algebraMap K L) (RingHom.injective _)).mpr h2K
    rw [show (2 : E) = algebraMap L E 2 by rw [map_ofNat]]
    exact (map_ne_zero_iff (algebraMap L E) (RingHom.injective _)).mpr h2L
  have h2KT_eq : (2 : KT) = ιT (Polynomial.C (2 : E)) := by rw [map_ofNat, map_ofNat]
  have h2KT : (2 : KT) ≠ 0 := by
    rw [h2KT_eq]
    exact (map_ne_zero_iff ιT (IsFractionRing.injective (Polynomial E) KT)).mpr
      (Polynomial.C_ne_zero.mpr h2E)
  have h2inv_KT : ιT (Polynomial.C (2 : E)⁻¹) = (2 : KT)⁻¹ := by
    apply mul_left_cancel₀ h2KT
    rw [mul_inv_cancel₀ h2KT, h2KT_eq, ← map_mul, ← map_mul, mul_inv_cancel₀ h2E, map_one, map_one]
  let δR : Polynomial E → KT := fun p => ιT p.derivative
  have hδR_add : ∀ a b, δR (a + b) = δR a + δR b := fun a b => by simp [δR]
  have hδR_mul : ∀ a b, δR (a * b) = ιT a * δR b + ιT b * δR a := fun a b => by
    simp only [δR, Polynomial.derivative_mul, map_add, map_mul]; ring
  let dT : KT → KT := derivFrac δR hδR_add hδR_mul
  have hdT_add : ∀ x y : KT, dT (x + y) = dT x + dT y := derivFrac_add δR hδR_add hδR_mul
  have hdT_mul : ∀ x y : KT, dT (x * y) = x * dT y + y * dT x := derivFrac_mul δR hδR_add hδR_mul
  have hdT_zero : dT 0 = 0 := derivFrac_zero δR hδR_add hδR_mul
  have hdT_pow : ∀ (x : KT) (n : ℕ), dT (x ^ n) = (n : KT) * x ^ (n - 1) * dT x := derivFrac_pow δR hδR_add hδR_mul
  have hdT_ι : ∀ p : Polynomial E, dT (ιT p) = ιT p.derivative :=
    fun p => derivFrac_algebraMap δR hδR_add hδR_mul p
  have hdT_emb : ∀ c : BaseField, dT (embBT c) = embBT (dX c) := by
    intro c
    refine Localization.induction_on c fun ⟨a, b⟩ => ?_
    have hb0 : b.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
    have hbB : algebraMap (Polynomial L) BaseField b.1 ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial L) BaseField)).mpr hb0
    have hmk : Localization.mk a b = algebraMap (Polynomial L) BaseField a * (algebraMap (Polynomial L) BaseField b.1)⁻¹ := by
      rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one]
      congr 1; apply mul_left_cancel₀ hbB
      rw [mul_inv_cancel₀ hbB, ← map_one (algebraMap (Polynomial L) BaseField)]
      exact IsLocalization.mk'_spec' BaseField (1 : Polynomial L) b
    have hemb_alg : ∀ p : Polynomial L, embBT (algebraMap (Polynomial L) BaseField p) =
        ιT (p.map (algebraMap L E)) := fun p => IsFractionRing.lift_algebraMap _ p
    have hdT_inv : ∀ x : KT, x ≠ 0 → dT x⁻¹ = - (x * x)⁻¹ * dT x := by
      intro x hx
      have h1 := hdT_mul x x⁻¹
      rw [mul_inv_cancel₀ hx, ← map_one ιT, hdT_ι, Polynomial.derivative_one, map_zero] at h1
      apply mul_left_cancel₀ (mul_ne_zero hx hx)
      calc (x * x) * dT x⁻¹ = x * (x * dT x⁻¹) := by ring
        _ = x * (- (x⁻¹ * dT x)) := by congr 1; linear_combination -h1
        _ = - ((x * x⁻¹) * dT x) := by ring
        _ = - dT x := by rw [mul_inv_cancel₀ hx, one_mul]
        _ = (x * x) * (-(x * x)⁻¹ * dT x) := by
          rw [neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hx hx), one_mul]
    rw [dX_mk, hmk, map_mul, map_inv₀, hdT_mul, hemb_alg, hemb_alg]
    have hneT : ιT (b.1.map (algebraMap L E)) ≠ 0 :=
      (map_ne_zero_iff ιT (IsFractionRing.injective (Polynomial E) KT)).mpr
        ((Polynomial.map_ne_zero_iff (RingHom.injective (algebraMap L E))).mpr hb0)
    rw [hdT_inv _ hneT, hdT_ι, hdT_ι, Polynomial.derivative_map, Polynomial.derivative_map,
      map_div₀, map_sub, map_mul, map_mul, map_pow, hemb_alg, hemb_alg, hemb_alg, hemb_alg]
    field_simp [hneT]
    ring
  have hdT_ev : ∀ f : Poly4, IsZFree f →
      dT (evτ f) = evτ (D2 f) + evτ (sepH 2 f) * ιT (Polynomial.derivative^[3] U) := by
    intro f hfZ
    have hgen : ∀ g : Poly4, dT (evτ g) = evτ (pderivX g) +
        ∑ i : Fin 4, evτ (MvPolynomial.pderiv i g) * dT (ptT i) := by
      intro g
      induction g using MvPolynomial.induction_on with
      | C c =>
        simp only [evτ, MvPolynomial.eval₂Hom_C, pderivX_C, MvPolynomial.pderiv_C, map_zero,
          zero_mul, Finset.sum_const_zero, add_zero]
        exact hdT_emb c
      | add a b ha hb =>
        rw [map_add, hdT_add, ha, hb, pderivX_add, map_add]
        simp_rw [map_add, add_mul, Finset.sum_add_distrib]
        ring
      | mul_X a i ha =>
        rw [map_mul, hdT_mul, ha, pderivX_mul, pderivX_X, mul_zero, add_zero, map_mul]
        simp_rw [Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_X, Pi.single_apply,
          map_add, map_mul, add_mul, Finset.sum_add_distrib]
        have hxi : ∑ j : Fin 4, evτ a * evτ (if i = j then (1 : Poly4) else 0) * dT (ptT j) =
            evτ a * dT (ptT i) := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Ne.symm hji]
          · intro h; exact (h (Finset.mem_univ i)).elim
        rw [hxi]
        have hsum_mul : ∑ j : Fin 4, evτ (MvPolynomial.X i) * evτ (MvPolynomial.pderiv j a) * dT (ptT j) =
            evτ (MvPolynomial.X i) * ∑ j : Fin 4, evτ (MvPolynomial.pderiv j a) * dT (ptT j) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hsum_mul, show evτ (MvPolynomial.X i) = ptT i from MvPolynomial.eval₂Hom_X' _ _ i]
        ring
    rw [hgen f, Fin.sum_univ_four]
    have hp3 : MvPolynomial.pderiv 3 f = 0 := by
      ext m; rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      by_cases hmem : m + Finsupp.single 3 1 ∈ f.support
      · have := hfZ _ hmem; simp at this
      · rw [MvPolynomial.notMem_support_iff.mp hmem]; simp
    have hd0 : dT (ptT 0) = ptT 1 := by simp [ptT, hdT_ι]
    have hd1 : dT (ptT 1) = 2 * ptT 2 := by
      simp only [ptT, Matrix.cons_val_one, Matrix.cons_val, hdT_ι]
      rw [map_mul, h2inv_KT]
      field_simp [h2KT]
    have hd2 : dT (ptT 2) = (2 : KT)⁻¹ * ιT (Polynomial.derivative^[3] U) := by
      change dT (ιT (Polynomial.C (2 : E)⁻¹ * U.derivative.derivative)) = _
      rw [hdT_ι, Polynomial.derivative_C_mul, map_mul, h2inv_KT]; rfl
    rw [hp3, map_zero, zero_mul, add_zero, hd0, hd1, hd2]
    have hX1 : ptT 1 = evτ (MvPolynomial.X 1) := (MvPolynomial.eval₂Hom_X' _ _ 1).symm
    have hX2 : ptT 2 = evτ (MvPolynomial.X 2) := (MvPolynomial.eval₂Hom_X' _ _ 2).symm
    have h2inv : embBT (2 : BaseField)⁻¹ = (2 : KT)⁻¹ := by rw [map_inv₀, map_ofNat]
    simp only [D2, sepH, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, map_add, map_mul, map_ofNat,
      evτ, MvPolynomial.eval₂Hom_C, h2inv]
    rw [hX1, hX2]; ring
  have hflow_ev : ∀ f : Poly4, IsZFree f → evτ (flowH 2 R f) = evτ (sepH 2 R) * dT (evτ f) := by
    intro f hfZ
    have hRder := hdT_ev R hRZ
    rw [hR0, hdT_zero] at hRder
    have hB1 : evτ (B1H 2 R) = evτ (sepH 2 R) * ιT (Polynomial.derivative^[3] U) := by
      rw [B1H, Dh, ite_eq_right (by decide), map_neg]
      linear_combination hRder
    rw [flowH, Dh, ite_eq_right (by decide), map_add, map_mul, map_mul, hB1, hdT_ev f hfZ]
    ring
  have hnum : ∀ j : ℕ, 1 ≤ j →
      evτ (numH 2 R j) = evτ (sepH 2 R) ^ (2 * j - 1) * ιT (Polynomial.derivative^[j + 2] U) := by
    intro j hj
    induction j with
    | zero => omega
    | succ j ih =>
      cases j with
      | zero =>
        simp only [Nat.zero_add, Nat.mul_one, show 2 - 1 = 1 by decide, pow_one, numH]
        have hRder := hdT_ev R hRZ
        rw [hR0, hdT_zero] at hRder
        rw [B1H, Dh, ite_eq_right (by decide), map_neg]
        linear_combination hRder
      | succ j =>
        have hprev := ih (Nat.succ_pos j)
        rw [numH, map_sub, map_mul, map_mul, map_mul,
          hflow_ev _ (isZFree_numH 2 hRZ (j + 1)), hflow_ev _ (isZFree_sepH 2 hRZ), hprev,
          hdT_mul, hdT_pow, hdT_ι]
        have hembN : evτ (MvPolynomial.C ((2 * (j + 1) - 1 : ℕ) : BaseField)) = ((2 * (j + 1) - 1 : ℕ) : KT) := by
          dsimp only [evτ]; rw [MvPolynomial.eval₂Hom_C, map_natCast]
        rw [hembN]
        have hiter : (Polynomial.derivative^[j + 1 + 2] U).derivative =
            Polynomial.derivative^[j + 1 + 1 + 2] U := by
          change (Polynomial.derivative^[j + 3] U).derivative = Polynomial.derivative^[j + 4] U
          exact (Function.iterate_succ_apply' Polynomial.derivative (j + 3) U).symm
        let m := 2 * (j + 1) - 2
        have hm1 : 2 * (j + 1) - 1 = m + 1 := by omega
        have hm2 : 2 * (j + 1 + 1) - 1 = m + 3 := by omega
        rw [hiter, hm1, hm2, Nat.add_sub_cancel]
        ring
  refine ⟨hnum, fun r hr => ?_⟩
  have hS2 : ∀ m n : ℕ, m ≤ n → evτ (sepH 2 R) ^ (n - m) * evτ (sepH 2 R) ^ m = evτ (sepH 2 R) ^ n := fun m n hmn => by
    rw [← pow_add, Nat.sub_add_cancel hmn]
  match r with
  | 0 =>
    rw [clearedDeriv_zero, map_mul, map_pow]
    simp only [Function.iterate_zero, id_eq, evτ, MvPolynomial.eval₂Hom_X', ptT, Matrix.cons_val_zero]
  | 1 =>
    rw [clearedDeriv_one, map_mul, map_pow]
    simp only [Function.iterate_one, evτ, MvPolynomial.eval₂Hom_X', ptT, Matrix.cons_val_one, Matrix.cons_val_zero]
  | 2 =>
    rw [clearedDeriv_two, map_mul, map_mul, map_ofNat, map_pow,
      show evτ (MvPolynomial.X 2) = ptT 2 from MvPolynomial.eval₂Hom_X' _ _ 2]
    change evτ (sepH 2 R) ^ (2 * (k - 2) - 1) * (2 * ιT (Polynomial.C (2 : E)⁻¹ * U.derivative.derivative)) =
      evτ (sepH 2 R) ^ (2 * (k - 2) - 1) * ιT U.derivative.derivative
    rw [map_mul, h2inv_KT]
    field_simp [h2KT]
  | r + 3 =>
    have hj_pos : 1 ≤ r + 1 := Nat.succ_pos r
    have hj_le : 2 * (r + 1) - 1 ≤ 2 * (k - 2) - 1 := by omega
    rw [clearedDeriv_add_three, map_mul, map_pow, hnum (r + 1) hj_pos, ← mul_assoc, hS2 _ _ hj_le]

/-- Polynomial Taylor identity over any field `F` with `CharP F p7000`: for `k < p7000`, `x0 : F`,
and any jet values `y : ℕ → F`, defining `c j = (j!)⁻¹ * ∑_{m=0}^{k-j} ((-x0)^m / m!) * y(j + m)`
gives `∑_{j=0}^k C (c j) * X^j = ∑_{r=0}^k C (y r / r!) * (X - C x0)^r` in `F[X]`. -/
private lemma poly_taylor_from_jets {F : Type*} [Field F] [CharP F p7000]
    {k : ℕ} (hk : k < p7000) (x0 : F) (y : ℕ → F) :
    let c : ℕ → F := fun j =>
      ((j.factorial : ℕ) : F)⁻¹ *
        ∑ m ∈ Finset.range (k + 1 - j), (-x0) ^ m * ((m.factorial : ℕ) : F)⁻¹ * y (j + m)
    ∑ j ∈ Finset.range (k + 1), Polynomial.C (c j) * Polynomial.X ^ j =
      ∑ r ∈ Finset.range (k + 1),
        Polynomial.C (y r * ((r.factorial : ℕ) : F)⁻¹) * (Polynomial.X - Polynomial.C x0) ^ r := by
  intro c
  have hfac_ne : ∀ n ≤ k, ((n.factorial : ℕ) : F) ≠ 0 := fun n hn => by
    have hlt : n < p7000 := lt_of_le_of_lt hn hk
    intro h0
    have hdvd : p7000 ∣ n.factorial := (CharP.cast_eq_zero_iff F p7000 n.factorial).mp h0
    have hle : p7000 ≤ n := p7000_prime.dvd_factorial.mp hdvd
    omega
  apply AddMonoidAlgebra.ext; ext j
  change (∑ i ∈ Finset.range (k + 1), Polynomial.C (c i) * Polynomial.X ^ i).coeff j =
    (∑ r ∈ Finset.range (k + 1),
      Polynomial.C (y r * ((r.factorial : ℕ) : F)⁻¹) * (Polynomial.X - Polynomial.C x0) ^ r).coeff j
  rw [← Polynomial.lcoeff_apply, map_sum, ← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
  by_cases hj : j ≤ k
  · rw [Finset.sum_eq_single j]
    · rw [Polynomial.coeff_X_pow_self, mul_one]
      have hpow_coeff : ∀ r : ℕ, ((Polynomial.X - Polynomial.C x0) ^ r).coeff j =
          if j ≤ r then ((r.choose j : ℕ) : F) * (-x0) ^ (r - j) else 0 := by
        intro r
        rw [sub_eq_add_neg, add_pow, ← Polynomial.lcoeff_apply, map_sum]
        simp_rw [Polynomial.lcoeff_apply]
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
        · rw [ite_eq_right hjr]
          refine Finset.sum_eq_zero fun i hi => ?_
          have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [show Polynomial.X ^ i * (-Polynomial.C x0) ^ (r - i) * ((r.choose i : ℕ) : Polynomial F) =
              Polynomial.C (((r.choose i : ℕ) : F) * (-x0) ^ (r - i)) * Polynomial.X ^ i by
              simp only [← map_neg, ← map_pow, ← Polynomial.C_eq_natCast, map_mul]; ring,
            Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
      simp_rw [hpow_coeff]
      dsimp only [c]
      rw [Finset.mul_sum]
      -- Reindex `r = j + m` (`m ∈ range (k + 1 - j)`).
      rw [show ∑ r ∈ Finset.range (k + 1),
          y r * ((r.factorial : ℕ) : F)⁻¹ * (if j ≤ r then ((r.choose j : ℕ) : F) * (-x0) ^ (r - j) else 0) =
          ∑ r ∈ (Finset.range (k + 1)).filter (fun r => j ≤ r),
            y r * ((r.factorial : ℕ) : F)⁻¹ * (((r.choose j : ℕ) : F) * (-x0) ^ (r - j)) by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun r _ => by split_ifs <;> ring]
      refine Finset.sum_nbij (fun m => j + m) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_filter, Finset.mem_range]; omega
      · intro m1 _ m2 _ h; dsimp only at h; omega
      · intro r hr; rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr
        exact ⟨r - j, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), show j + (r - j) = r by omega⟩
      · intro m hm
        have hmk : j + m ≤ k := by rw [Finset.mem_range] at hm; omega
        have hch : (((j + m).choose j : ℕ) : F) * ((j.factorial : ℕ) : F) * ((m.factorial : ℕ) : F) =
            (((j + m).factorial : ℕ) : F) := by
          have hnat : (j + m).choose j * j.factorial * m.factorial = (j + m).factorial := by
            have := Nat.choose_mul_factorial_mul_factorial (show j ≤ j + m by omega)
            simpa [Nat.add_sub_cancel_left] using this
          have hc := congrArg (Nat.cast : ℕ → F) hnat
          simpa only [Nat.cast_mul] using hc
        have hfj := hfac_ne j hj
        have hfm := hfac_ne m (by omega)
        have hfjm := hfac_ne (j + m) hmk
        rw [Nat.add_sub_cancel_left]
        have hratio : (((j + m).factorial : ℕ) : F)⁻¹ * (((j + m).choose j : ℕ) : F) =
            ((j.factorial : ℕ) : F)⁻¹ * ((m.factorial : ℕ) : F)⁻¹ := by
          field_simp [hfj, hfm, hfjm]
          linear_combination hch
        calc ((j.factorial : ℕ) : F)⁻¹ * ((-x0) ^ m * ((m.factorial : ℕ) : F)⁻¹ * y (j + m))
            = y (j + m) * (((j.factorial : ℕ) : F)⁻¹ * ((m.factorial : ℕ) : F)⁻¹) * (-x0) ^ m := by ring
          _ = y (j + m) * ((((j + m).factorial : ℕ) : F)⁻¹ * (((j + m).choose j : ℕ) : F)) * (-x0) ^ m := by
                rw [hratio]
          _ = y (j + m) * (((j + m).factorial : ℕ) : F)⁻¹ * ((((j + m).choose j : ℕ) : F) * (-x0) ^ m) := by ring
    · intro i _ hij; rw [Polynomial.coeff_X_pow, ite_eq_right (Ne.symm hij), mul_zero]
    · intro hnj; exact (hnj (Finset.mem_range.mpr (by omega))).elim
  · rw [Finset.sum_eq_zero (fun i hi => by
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero])]
    symm
    refine Finset.sum_eq_zero fun r hr => ?_
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hdeg : ((Polynomial.X - Polynomial.C x0) ^ r).natDegree ≤ r :=
      Polynomial.natDegree_pow_le.trans (by rw [Polynomial.natDegree_X_sub_C, mul_one])
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]

/-- Reverse Taylor identity: for any polynomial `p : Polynomial F` (`CharP F p7000`, `p.natDegree ≤ k < p7000`),
evaluating `((j!)⁻¹) * ∑_{m=0}^{k-j} ((-T)^m / m!) * p^{(j+m)}(T)` in `F[T]` recovers `C (p.coeff j)`. -/
private lemma poly_taylor_recover_coeff {F : Type*} [Field F] [CharP F p7000]
    {k : ℕ} (hk : k < p7000) (p : Polynomial F) (hdeg : p.natDegree ≤ k) (j : ℕ) (hj : j ≤ k) :
    Polynomial.C ((j.factorial : ℕ) : F)⁻¹ *
      ∑ m ∈ Finset.range (k + 1 - j),
        (-Polynomial.X) ^ m * Polynomial.C ((m.factorial : ℕ) : F)⁻¹ * (Polynomial.derivative^[j + m] p) =
      Polynomial.C (p.coeff j) := by
  have hfac_ne : ∀ n ≤ k, ((n.factorial : ℕ) : F) ≠ 0 := fun n hn => by
    have hlt : n < p7000 := lt_of_le_of_lt hn hk
    intro h0
    have hdvd : p7000 ∣ n.factorial := (CharP.cast_eq_zero_iff F p7000 n.factorial).mp h0
    have hle : p7000 ≤ n := p7000_prime.dvd_factorial.mp hdvd
    omega
  -- Prove term-by-term for each monomial `C a * X^d` (`d ≤ k`) and sum over `d ∈ range (k + 1)`!
  have hmon : ∀ (d : ℕ) (a : F), d ≤ k →
      Polynomial.C ((j.factorial : ℕ) : F)⁻¹ *
        ∑ m ∈ Finset.range (k + 1 - j),
          (-Polynomial.X) ^ m * Polynomial.C ((m.factorial : ℕ) : F)⁻¹ *
            (Polynomial.derivative^[j + m] (Polynomial.C a * Polynomial.X ^ d)) =
        Polynomial.C (if d = j then a else 0) := by
    intro d a hd
    have hder : ∀ r : ℕ, Polynomial.derivative^[r] (Polynomial.C a * Polynomial.X ^ d) =
        if r ≤ d then Polynomial.C (a * ((d.choose r : ℕ) : F) * ((r.factorial : ℕ) : F)) * Polynomial.X ^ (d - r)
        else 0 := by
      intro r
      have hhd := congrFun (Polynomial.factorial_smul_hasseDeriv (R := F) r) (Polynomial.C a * Polynomial.X ^ d)
      rw [← hhd, LinearMap.smul_apply, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.hasseDeriv_monomial, nsmul_eq_mul]
      by_cases hrd : r ≤ d
      · rw [ite_eq_left hrd, ← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_eq_natCast]
        simp only [map_mul]; ring
      · rw [ite_eq_right hrd, Nat.choose_eq_zero_of_lt (by omega)]
        simp
    simp_rw [hder]
    by_cases hdj : d < j
    · rw [ite_eq_right (by omega : d ≠ j), map_zero]
      have h0 : ∑ m ∈ Finset.range (k + 1 - j),
          (-Polynomial.X) ^ m * Polynomial.C ((m.factorial : ℕ) : F)⁻¹ *
            (if j + m ≤ d then Polynomial.C (a * ((d.choose (j + m) : ℕ) : F) * (((j + m).factorial : ℕ) : F)) *
              Polynomial.X ^ (d - (j + m)) else 0) = 0 := by
        refine Finset.sum_eq_zero fun m _ => ?_
        rw [ite_eq_right (by omega), mul_zero]
      rw [h0, mul_zero]
    · by_cases hdeq : d = j
      · subst hdeq
        rw [ite_eq_left rfl, Finset.sum_eq_single 0]
        · simp only [Nat.add_zero, le_refl, ite_true, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one,
            inv_one, map_one, Nat.choose_self, Nat.sub_self, mul_one]
          rw [← map_mul, mul_comm, mul_assoc, mul_inv_cancel₀ (hfac_ne d hd), mul_one]
        · intro m _ hm0; rw [ite_eq_right (by omega), mul_zero]
        · intro h0; exact (h0 (Finset.mem_range.mpr (by omega))).elim
      · have hjlt : j < d := by omega
        rw [ite_eq_right hdeq, map_zero]
        -- For `j < d`, the sum over `m ∈ range (d - j + 1)` is `C (a * d! / (d-j)!) * X^{d-j} * (1 - 1)^{d-j} = 0`!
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
            have hfac_id : ((d.choose (j + m) : ℕ) : F) * (((j + m).factorial : ℕ) : F) *
                ((m.factorial : ℕ) : F)⁻¹ =
                ((d.factorial : ℕ) : F) * (((d - j).factorial : ℕ) : F)⁻¹ * (((d - j).choose m : ℕ) : F) := by
              have h1 : (d.choose (j + m) * (j + m).factorial * (d - (j + m)).factorial : ℕ) = d.factorial :=
                Nat.choose_mul_factorial_mul_factorial (by omega)
              have h2 : ((d - j).choose m * m.factorial * (d - j - m).factorial : ℕ) = (d - j).factorial :=
                Nat.choose_mul_factorial_mul_factorial (by omega)
              have h1F : ((d.choose (j + m) : ℕ) : F) * (((j + m).factorial : ℕ) : F) *
                  (((d - (j + m)).factorial : ℕ) : F) = ((d.factorial : ℕ) : F) := by
                have hc := congrArg (Nat.cast : ℕ → F) h1
                simpa only [Nat.cast_mul] using hc
              have h2F : (((d - j).choose m : ℕ) : F) * ((m.factorial : ℕ) : F) *
                  (((d - (j + m)).factorial : ℕ) : F) = (((d - j).factorial : ℕ) : F) := by
                rw [show d - (j + m) = d - j - m by omega]
                have hc := congrArg (Nat.cast : ℕ → F) h2
                simpa only [Nat.cast_mul] using hc
              have hfm := hfac_ne m (by omega)
              have hfdj := hfac_ne (d - j) (by omega)
              have hfdjm := hfac_ne (d - (j + m)) (by omega)
              have hnum : ((d.choose (j + m) : ℕ) : F) * (((j + m).factorial : ℕ) : F) *
                  (((d - j).factorial : ℕ) : F) =
                  ((d.factorial : ℕ) : F) * (((d - j).choose m : ℕ) : F) * ((m.factorial : ℕ) : F) :=
                mul_right_cancel₀ hfdjm (by
                  linear_combination (((d - j).factorial : ℕ) : F) * h1F - ((d.factorial : ℕ) : F) * h2F)
              field_simp [hfm, hfdj]
              linear_combination hnum
            calc (-Polynomial.X : Polynomial F) ^ m * Polynomial.C ((m.factorial : ℕ) : F)⁻¹ *
                    (Polynomial.C (a * ((d.choose (j + m) : ℕ) : F) * (((j + m).factorial : ℕ) : F)) *
                      Polynomial.X ^ (d - (j + m)))
                = Polynomial.C (a * (((d.choose (j + m) : ℕ) : F) * (((j + m).factorial : ℕ) : F) *
                    ((m.factorial : ℕ) : F)⁻¹)) * ((-Polynomial.X) ^ m * Polynomial.X ^ (d - (j + m))) := by
                      simp only [map_mul]; ring
              _ = Polynomial.C (a * ((d.factorial : ℕ) : F) * (((d - j).factorial : ℕ) : F)⁻¹ *
                    (((d - j).choose m : ℕ) : F) * (-1 : F) ^ m) * Polynomial.X ^ (d - j) := by
                      rw [hfac_id, hpowX]; simp only [map_mul]; ring
          · intro m _ hm; rw [Finset.mem_range] at hm; rw [ite_eq_right (by omega), mul_zero]
        rw [hsub, ← Finset.sum_mul, ← map_sum]
        have hbin0 : ∑ m ∈ Finset.range (d - j + 1),
            a * ((d.factorial : ℕ) : F) * (((d - j).factorial : ℕ) : F)⁻¹ *
              (((d - j).choose m : ℕ) : F) * (-1 : F) ^ m = 0 := by
          have hfact : ∑ m ∈ Finset.range (d - j + 1),
              a * ((d.factorial : ℕ) : F) * (((d - j).factorial : ℕ) : F)⁻¹ *
                (((d - j).choose m : ℕ) : F) * (-1 : F) ^ m =
              (a * ((d.factorial : ℕ) : F) * (((d - j).factorial : ℕ) : F)⁻¹) *
                ∑ m ∈ Finset.range (d - j + 1), (-1 : F) ^ m * (1 : F) ^ (d - j - m) * (((d - j).choose m : ℕ) : F) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by rw [one_pow, mul_one]; ring
          rw [hfact, ← add_pow, show (-1 : F) + 1 = 0 by ring, zero_pow (by omega), mul_zero]
        rw [hbin0, map_zero, zero_mul, mul_zero]
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' (p := p) (Nat.lt_succ_of_le hdeg)]
  have hlin : ∀ r : ℕ, Polynomial.derivative^[r] (∑ d ∈ Finset.range (k + 1), Polynomial.C (p.coeff d) * Polynomial.X ^ d) =
      ∑ d ∈ Finset.range (k + 1), Polynomial.derivative^[r] (Polynomial.C (p.coeff d) * Polynomial.X ^ d) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih => rw [Function.iterate_succ_apply', ih, map_sum]; simp_rw [← Function.iterate_succ_apply']
  simp_rw [hlin, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have hsum_eq : ∑ d ∈ Finset.range (k + 1),
      Polynomial.C ((j.factorial : ℕ) : F)⁻¹ *
        ∑ m ∈ Finset.range (k + 1 - j),
          (-Polynomial.X) ^ m * Polynomial.C ((m.factorial : ℕ) : F)⁻¹ *
            Polynomial.derivative^[j + m] (Polynomial.C (p.coeff d) * Polynomial.X ^ d) =
      ∑ d ∈ Finset.range (k + 1), Polynomial.C (if d = j then p.coeff d else 0) :=
    Finset.sum_congr rfl fun d hd => hmon d (p.coeff d) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd))
  rw [Finset.mul_sum, hsum_eq, Finset.sum_eq_single j]
  · rw [ite_eq_left rfl]
  · intro d _ hdj; rw [ite_eq_right hdj, map_zero]
  · intro hnj; exact (hnj (Finset.mem_range.mpr (by omega))).elim

/-- Coefficient point of `g : Polynomial L` in `Fin (k + 1) → BaseField`. -/
def coeffPointPoly (k : ℕ) (g : Polynomial L) : Fin (k + 1) → BaseField :=
  fun j => algebraMap L BaseField (g.coeff (j : ℕ))

private lemma transcendental_xK_step3 {k : ℕ} (hk3 : 3 ≤ k) (hkp : k < p7000)
    {R : Poly4} (hRirr : Irreducible R) (hRZ : IsZFree R) (hwt : TrueWeightLT R k p7000)
    {I0 : Ideal Poly4} [hI0_prime : I0.IsPrime] [IsDomain (Poly4 ⧸ I0)]
    (hSR_le : staticSurfaceIdeal R ≤ I0) (hS_not : sepH 2 R ∉ I0)
    {r : ℕ} (hr12 : r = 1 ∨ r = 2)
    (hI0_dim : (MvPolynomial.affineHilbertPolynomial I0).natDegree = r)
    (hcase1 : r = 1 → numH 2 R (k - 1) ∉ staticSurfaceIdeal R)
    (δQ : (Poly4 ⧸ I0) → FractionRing (Poly4 ⧸ I0))
    (hδQ_add : ∀ a b, δQ (a + b) = δQ a + δQ b)
    (hδQ_mul : ∀ a b, δQ (a * b) =
      algebraMap (Poly4 ⧸ I0) (FractionRing (Poly4 ⧸ I0)) a * δQ b +
      algebraMap (Poly4 ⧸ I0) (FractionRing (Poly4 ⧸ I0)) b * δQ a)
    (c : Fin (k + 1) → FractionRing (Poly4 ⧸ I0))
    (hδ_xK : derivFrac δQ hδQ_add hδQ_mul
      (mkQuotAlgHom (S := FractionRing (Poly4 ⧸ I0)) I0
        (MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X))) = 1)
    (hEsub_const : ∀ z : IntermediateField.adjoin L (Set.range c),
      derivFrac δQ hδQ_add hδQ_mul (algebraMap _ _ z) = 0)
    (UE : Polynomial (IntermediateField.adjoin L (Set.range c)))
    (hUE_eq : UE = ∑ j : Fin (k + 1),
      Polynomial.C (⟨c j, IntermediateField.subset_adjoin L _ ⟨j, rfl⟩⟩ :
        IntermediateField.adjoin L (Set.range c)) * Polynomial.X ^ (j : ℕ))
    (hUE_eval_xK :
      Polynomial.aeval (mkQuotAlgHom (S := FractionRing (Poly4 ⧸ I0)) I0
        (MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X))) UE =
        mkQuotAlgHom (S := FractionRing (Poly4 ⧸ I0)) I0 (MvPolynomial.X 0))
    (hUE_der_xK :
      Polynomial.aeval (mkQuotAlgHom (S := FractionRing (Poly4 ⧸ I0)) I0
        (MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X))) UE.derivative =
        mkQuotAlgHom (S := FractionRing (Poly4 ⧸ I0)) I0 (MvPolynomial.X 1))
    (hUE_der2_xK :
      Polynomial.aeval (mkQuotAlgHom (S := FractionRing (Poly4 ⧸ I0)) I0
        (MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X)))
          (Polynomial.C (2 : IntermediateField.adjoin L (Set.range c))⁻¹ * UE.derivative.derivative) =
        mkQuotAlgHom (S := FractionRing (Poly4 ⧸ I0)) I0 (MvPolynomial.X 2)) :
    Transcendental (IntermediateField.adjoin L (Set.range c))
      (mkQuotAlgHom (S := FractionRing (Poly4 ⧸ I0)) I0
        (MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X))) := by
  classical
  let xB : BaseField := algebraMap (Polynomial L) BaseField Polynomial.X
  let Q0 := Poly4 ⧸ I0
  let K0 := FractionRing Q0
  let mk0 : Poly4 →+* K0 := mkQuotAlgHom I0
  have hmk0_eq : ∀ f : Poly4, mk0 f = algebraMap Q0 K0 (Ideal.Quotient.mk I0 f) := fun f => mkQuotAlgHom_apply I0 f
  have hmk0_zero : ∀ f : Poly4, mk0 f = 0 ↔ f ∈ I0 := fun f => by
    rw [hmk0_eq, map_eq_zero_iff _ (IsFractionRing.injective Q0 K0), Ideal.Quotient.eq_zero_iff_mem]
  have hS0 : mk0 (sepH 2 R) ≠ 0 := mt (hmk0_zero _).mp hS_not
  let xK : K0 := mk0 (MvPolynomial.C xB)
  let Esub : IntermediateField L K0 := IntermediateField.adjoin L (Set.range c)
  let cE : Fin (k + 1) → Esub := fun j => ⟨c j, IntermediateField.subset_adjoin L _ ⟨j, rfl⟩⟩
  subst hUE_eq
  have hUE_deg : (∑ j : Fin (k + 1), Polynomial.C (cE j) * Polynomial.X ^ (j : ℕ)).natDegree ≤ k := by
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ => ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_X_pow_le j.1).trans (Nat.lt_succ_iff.mp j.2))
  set UE : Polynomial Esub := ∑ j : Fin (k + 1), Polynomial.C (cE j) * Polynomial.X ^ (j : ℕ)
  intro halg
  let m : Polynomial Esub := minpoly Esub xK
  have hm_mon : m.Monic := minpoly.monic halg.isIntegral
  have hm_ev : Polynomial.aeval xK m = 0 := minpoly.aeval Esub xK
  have hm_pos : 0 < m.natDegree := minpoly.natDegree_pos halg.isIntegral
  have hm_der0 : m.derivative = 0 := by
    have hev : Polynomial.aeval xK m.derivative = 0 := by
      rw [← derivFrac_eval_constPoly δQ hδQ_add hδQ_mul hEsub_const xK hδ_xK m, hm_ev, derivFrac_zero]
    by_contra hne
    have hdvd : m ∣ m.derivative := minpoly.dvd Esub xK hev
    have hle := Polynomial.natDegree_le_of_dvd hdvd hne
    have hlt : m.derivative.natDegree < m.natDegree := Polynomial.natDegree_derivative_lt (by omega)
    omega
  have hcharE : CharP Esub p7000 := charP_of_injective_algebraMap (algebraMap L Esub).injective p7000
  have hm_ge_p : p7000 ≤ m.natDegree := by
    have hc := congrArg (fun q : Polynomial Esub => q.coeff (m.natDegree - 1)) hm_der0
    rw [Polynomial.coeff_zero, Polynomial.coeff_derivative, Nat.sub_add_cancel hm_pos,
      show m.coeff m.natDegree = 1 from hm_mon.leadingCoeff, one_mul,
      ← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hm_pos] at hc
    have hdvd : p7000 ∣ m.natDegree := (CharP.cast_eq_zero_iff Esub p7000 m.natDegree).mp hc
    exact Nat.le_of_dvd hm_pos hdvd
  -- Build `Φ(T) = R0(U_E, U_E', 2⁻¹ U_E'', T) ∈ Esub[T]` with `Φ.natDegree < p7000 ≤ m.natDegree` and `aeval xK Φ = 0`!
  obtain ⟨R0, cR, hcR_ne, hR_eq, hR0_wt⟩ := hwt
  let evalPolyE : MvPolynomial (Fin 4) L →+* Polynomial Esub :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap L Esub))
      ![UE, UE.derivative, Polynomial.C (2 : Esub)⁻¹ * UE.derivative.derivative, Polynomial.X]
  let Φ : Polynomial Esub := evalPolyE R0
  have hΦ_deg : Φ.natDegree < p7000 := by
    dsimp only [Φ]
    rw [← R0.support_sum_monomial_coeff, map_sum]
    refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
    change R0.support.sup (fun x => (evalPolyE (MvPolynomial.monomial x (R0.coeff x))).natDegree) < p7000
    rw [Finset.sup_lt_iff (show 0 < p7000 by decide)]
    intro u hu
    have hu_wt := hR0_wt u hu
    dsimp only [evalPolyE]
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      Fin.prod_univ_four]
    simp only [map_mul, map_pow, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    have hd0 : (UE ^ u 0).natDegree ≤ k * u 0 :=
      Polynomial.natDegree_pow_le.trans (by rw [mul_comm]; exact Nat.mul_le_mul_right _ hUE_deg)
    have hd1 : (UE.derivative ^ u 1).natDegree ≤ (k - 1) * u 1 :=
      Polynomial.natDegree_pow_le.trans (by
        have : UE.derivative.natDegree ≤ k - 1 := (Polynomial.natDegree_derivative_le UE).trans (by omega)
        rw [mul_comm]; exact Nat.mul_le_mul_right _ this)
    have hd2 : ((Polynomial.C (2 : Esub)⁻¹ * UE.derivative.derivative) ^ u 2).natDegree ≤ (k - 2) * u 2 :=
      Polynomial.natDegree_pow_le.trans (by
        have hdd : (Polynomial.C (2 : Esub)⁻¹ * UE.derivative.derivative).natDegree ≤ k - 2 :=
          (Polynomial.natDegree_C_mul_le _ _).trans
            ((Polynomial.natDegree_derivative_le UE.derivative).trans
              (Nat.sub_le_sub_right ((Polynomial.natDegree_derivative_le UE).trans (Nat.sub_le_sub_right hUE_deg 1)) 1))
        rw [mul_comm]; exact Nat.mul_le_mul_right _ hdd)
    have hd3 : (Polynomial.X ^ u 3 : Polynomial Esub).natDegree ≤ u 3 := Polynomial.natDegree_X_pow_le (u 3)
    calc (Polynomial.C (algebraMap L Esub (R0.coeff u)) *
            (UE ^ u 0 * UE.derivative ^ u 1 * (Polynomial.C (2 : Esub)⁻¹ * UE.derivative.derivative) ^ u 2 *
              Polynomial.X ^ u 3)).natDegree
        ≤ (UE ^ u 0 * UE.derivative ^ u 1 * (Polynomial.C (2 : Esub)⁻¹ * UE.derivative.derivative) ^ u 2 *
            Polynomial.X ^ u 3).natDegree := Polynomial.natDegree_C_mul_le _ _
      _ ≤ (UE ^ u 0 * UE.derivative ^ u 1 * (Polynomial.C (2 : Esub)⁻¹ * UE.derivative.derivative) ^ u 2).natDegree +
            (Polynomial.X ^ u 3 : Polynomial Esub).natDegree := Polynomial.natDegree_mul_le
      _ ≤ (UE ^ u 0 * UE.derivative ^ u 1).natDegree +
            ((Polynomial.C (2 : Esub)⁻¹ * UE.derivative.derivative) ^ u 2).natDegree +
            (Polynomial.X ^ u 3 : Polynomial Esub).natDegree :=
            Nat.add_le_add_right Polynomial.natDegree_mul_le _
      _ ≤ (UE ^ u 0).natDegree + (UE.derivative ^ u 1).natDegree +
            ((Polynomial.C (2 : Esub)⁻¹ * UE.derivative.derivative) ^ u 2).natDegree +
            (Polynomial.X ^ u 3 : Polynomial Esub).natDegree :=
            Nat.add_le_add_right (Nat.add_le_add_right Polynomial.natDegree_mul_le _) _
      _ < p7000 := by omega
  have hev_evalPolyE : ∀ q : MvPolynomial (Fin 4) L, Polynomial.aeval xK (evalPolyE q) = mk0 (embedL4 q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a =>
      dsimp only [evalPolyE]
      rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Polynomial.aeval_C, embedL4,
        MvPolynomial.eval₂Hom_C, RingHom.comp_apply, hmk0_eq]; rfl
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | mul_X a i ha =>
      rw [map_mul, map_mul, map_mul, map_mul, ha]; congr 1
      fin_cases i
      · simpa [evalPolyE, embedL4] using hUE_eval_xK
      · simpa [evalPolyE, embedL4] using hUE_der_xK
      · simpa [evalPolyE, embedL4] using hUE_der2_xK
      · simp [evalPolyE, embedL4, xK, xB]
  have hΦ_xK : Polynomial.aeval xK Φ = 0 := by
    rw [hev_evalPolyE R0]
    have hR0_K0 : mk0 R = 0 := (hmk0_zero R).mpr (hSR_le (Ideal.subset_span (Set.mem_insert _ _)))
    rw [hR_eq, map_mul] at hR0_K0
    have hcR_K0 : mk0 (MvPolynomial.C cR) ≠ 0 := mt (hmk0_zero _).mp fun h =>
      hI0_prime.ne_top (Ideal.eq_top_of_isUnit_mem I0 h ((isUnit_iff_ne_zero.mpr hcR_ne).map MvPolynomial.C))
    exact (mul_eq_zero.mp hR0_K0).resolve_left hcR_K0
  have hΦ_zero : Φ = 0 := by
    by_contra hne
    have hdvd : m ∣ Φ := minpoly.dvd Esub xK hΦ_xK
    have hle := Polynomial.natDegree_le_of_dvd hdvd hne
    omega
  -- Construct `evτ : Poly4 →+* KT = Frac(Esub[T])` with kernel `Pτ`!
  let KT := FractionRing (Polynomial Esub)
  let ιT := algebraMap (Polynomial Esub) KT
  let embBT : BaseField →+* KT :=
    IsFractionRing.lift (g := ιT.comp (Polynomial.mapRingHom (algebraMap L Esub)))
      ((IsFractionRing.injective (Polynomial Esub) KT).comp
        (Polynomial.map_injective _ (RingHom.injective (algebraMap L Esub))))
  have hembBT_poly : ∀ p : Polynomial L,
      embBT (algebraMap (Polynomial L) BaseField p) = ιT (p.map (algebraMap L Esub)) := fun p => by
    have h1 := IsFractionRing.lift_algebraMap (K := BaseField)
      (g := ιT.comp (Polynomial.mapRingHom (algebraMap L Esub)))
      ((IsFractionRing.injective (Polynomial Esub) KT).comp
        (Polynomial.map_injective _ (RingHom.injective (algebraMap L Esub)))) p
    rw [h1, RingHom.comp_apply, Polynomial.coe_mapRingHom]
  let ptT : Fin 4 → KT := ![ιT UE, ιT UE.derivative, ιT (Polynomial.C (2 : Esub)⁻¹ * UE.derivative.derivative), 0]
  let evτ : Poly4 →+* KT := MvPolynomial.eval₂Hom embBT ptT
  have hevτ_embedL4 : ∀ q : MvPolynomial (Fin 4) L, evτ (embedL4 q) = ιT (evalPolyE q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a =>
      dsimp only [evτ, evalPolyE]
      rw [embedL4, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, MvPolynomial.eval₂Hom_C,
        MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
      change embBT (algebraMap (Polynomial L) BaseField (Polynomial.C a)) = ιT (Polynomial.C (algebraMap L Esub a))
      rw [hembBT_poly, Polynomial.map_C]
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | mul_X a i ha =>
      rw [map_mul, map_mul, map_mul, map_mul, ha]; congr 1
      fin_cases i
      · simp [embedL4, evτ, ptT, evalPolyE]
      · simp [embedL4, evτ, ptT, evalPolyE]
      · simp [embedL4, evτ, ptT, evalPolyE]
      · change evτ (embedL4 (MvPolynomial.X 3)) = ιT (evalPolyE (MvPolynomial.X 3))
        have h3a : embedL4 (MvPolynomial.X 3) = MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X) := by
          simp [embedL4]
        have h3b : evalPolyE (MvPolynomial.X 3) = Polynomial.X := by
          simp [evalPolyE]
        rw [h3a, h3b]
        dsimp only [evτ]; rw [MvPolynomial.eval₂Hom_C, hembBT_poly, Polynomial.map_X]
  have hevτ_R : evτ R = 0 := by
    rw [hR_eq, map_mul, hevτ_embedL4, show evalPolyE R0 = Φ from rfl, hΦ_zero, map_zero, mul_zero]
  have hevτ_S_ne : evτ (sepH 2 R) ≠ 0 := by
    intro h0
    have hpderiv_emb : ∀ q : MvPolynomial (Fin 4) L,
        MvPolynomial.pderiv 2 (embedL4 q) = embedL4 (MvPolynomial.pderiv 2 q) := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C a => simp [embedL4]
      | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
      | mul_X a i ha =>
        rw [map_mul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          map_add, map_mul, map_mul, ha]
        congr 1
        fin_cases i <;> simp [embedL4, MvPolynomial.pderiv_X]
    have hsep_eq : sepH 2 R = MvPolynomial.C ((2 : BaseField)⁻¹ * cR) * embedL4 (MvPolynomial.pderiv 2 R0) := by
      rw [hR_eq, sepH, ite_eq_right (by decide), Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        MvPolynomial.pderiv_C, mul_zero, add_zero, hpderiv_emb R0, map_mul]; ring
    rw [hsep_eq, map_mul, MvPolynomial.eval₂Hom_C, hevτ_embedL4] at h0
    have hc2 : embBT ((2 : BaseField)⁻¹ * cR) ≠ 0 :=
      (map_ne_zero_iff embBT (RingHom.injective embBT)).mpr (mul_ne_zero (inv_ne_zero two_ne_zero_baseField) hcR_ne)
    have hΨ0 : evalPolyE (MvPolynomial.pderiv 2 R0) = 0 :=
      (map_eq_zero_iff ιT (IsFractionRing.injective (Polynomial Esub) KT)).mp
        ((mul_eq_zero.mp h0).resolve_left hc2)
    have hmk0_S : mk0 (sepH 2 R) = 0 := by
      rw [hsep_eq, map_mul, ← hev_evalPolyE, hΨ0, map_zero, mul_zero]
    exact hS0 hmk0_S
  obtain ⟨hevτ_num, hevτ_cl⟩ := evalT_clearedDeriv_and_numH hRZ hk3 UE hevτ_R
  let Pτ : Ideal Poly4 := RingHom.ker evτ
  have hPτ_prime : Pτ.IsPrime := RingHom.ker_isPrime evτ
  have hSR_le_Pτ : staticSurfaceIdeal R ≤ Pτ := by
    rw [staticSurfaceIdeal, Ideal.span_le]
    rintro _ (rfl | rfl)
    · exact RingHom.mem_ker.mpr hevτ_R
    · exact RingHom.mem_ker.mpr (by simp [evτ, ptT])
  have hBk1_Pτ : numH 2 R (k - 1) ∈ Pτ := by
    rw [RingHom.mem_ker, hevτ_num (k - 1) (by omega), show k - 1 + 2 = k + 1 by omega,
      Polynomial.iterate_derivative_eq_zero (lt_of_le_of_lt hUE_deg (Nat.lt_succ_self k)), map_zero, mul_zero]
  have hPτ_dim_le : (MvPolynomial.affineHilbertPolynomial Pτ).natDegree ≤ r := by
    have hSR_dim := (staticSurfaceIdeal_isPrime_and_dim hRirr hRZ).2.1
    rcases hr12 with rfl | rfl
    · have hnot := hcase1 rfl
      have hle : staticSurfaceIdeal R ⊔ Ideal.span {numH 2 R (k - 1)} ≤ Pτ :=
        sup_le hSR_le_Pτ ((Ideal.span_singleton_le_iff_mem _).mpr hBk1_Pτ)
      have hdrop := (MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
        (staticSurfaceIdeal_isPrime_and_dim hRirr hRZ).1 hnot (b := (numH 2 R (k - 1)).totalDegree) le_rfl).1
      exact (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hle).trans (by omega)
    · exact (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hSR_le_Pτ).trans (by omega)
  -- Show `K_τ := Frac(Poly4 ⧸ Pτ)` embeds surjectively onto `KT` as `L`-algebras!
  let Qτ := Poly4 ⧸ Pτ
  have : IsDomain Qτ := Ideal.Quotient.isDomain Pτ
  let Kτ := FractionRing Qτ
  have hPτ_mem : ∀ x, x ∈ Pτ → evτ x = 0 := fun _ hf => RingHom.mem_ker.mp hf
  have hPτ_ker : ∀ x, evτ x = 0 → x ∈ Pτ := fun _ hf => RingHom.mem_ker.mpr hf
  let evτK : Kτ →+* KT := fracLiftQuot Pτ evτ hPτ_mem hPτ_ker
  have hevτK_mk : ∀ f : Poly4, evτK (algebraMap Qτ Kτ (Ideal.Quotient.mk Pτ f)) = evτ f :=
    fun f => fracLiftQuot_mk Pτ evτ hPτ_mem hPτ_ker f
  have hevτK_inj : Function.Injective evτK := RingHom.injective evτK
  have hL_ev : ∀ a : L, evτ (MvPolynomial.C (algebraMap L BaseField a)) =
      ιT (Polynomial.C (algebraMap L Esub a)) := fun a => by
    dsimp only [evτ]; rw [MvPolynomial.eval₂Hom_C,
      IsScalarTower.algebraMap_apply L (Polynomial L) BaseField, Polynomial.algebraMap_eq,
      hembBT_poly, Polynomial.map_C]
  have hevτK_surj : Function.Surjective evτK := by
    let Rng : Subfield KT := evτK.fieldRange
    have hmk_mem : ∀ f : Poly4, evτ f ∈ Rng := fun f =>
      RingHom.mem_fieldRange.mpr ⟨algebraMap Qτ Kτ (Ideal.Quotient.mk Pτ f), hevτK_mk f⟩
    have hT_mem : ιT Polynomial.X ∈ Rng := by
      have h1 : evτ (MvPolynomial.C xB) = ιT Polynomial.X := by
        dsimp only [evτ, xB]; rw [MvPolynomial.eval₂Hom_C, hembBT_poly, Polynomial.map_X]
      rw [← h1]; exact hmk_mem _
    have hL_mem : ∀ a : L, ιT (Polynomial.C (algebraMap L Esub a)) ∈ Rng := fun a => by
      rw [← hL_ev a]; exact hmk_mem _
    have hc_mem : ∀ j : Fin (k + 1), ιT (Polynomial.C (cE j)) ∈ Rng := fun j => by
      let num := coeffNum R k j.1
      let den := sepH 2 R ^ (2 * (k - 2) - 1)
      have hden_ev : evτ den = evτ (sepH 2 R) ^ (2 * (k - 2) - 1) := map_pow _ _ _
      have hden_ev_ne : evτ den ≠ 0 := hden_ev ▸ pow_ne_zero _ hevτ_S_ne
      have hnum_ev : evτ num = evτ den * ιT (Polynomial.C (UE.coeff j.1)) := by
        dsimp only [num, coeffNum]
        rw [map_mul, map_sum, hden_ev]
        have hfac_emb : ∀ n : ℕ, evτ (MvPolynomial.C ((n.factorial : ℕ) : BaseField)⁻¹) =
            ιT (Polynomial.C ((n.factorial : ℕ) : Esub)⁻¹) := fun n => by
          dsimp only [evτ]
          rw [MvPolynomial.eval₂Hom_C, map_inv₀, map_natCast,
            show ιT (Polynomial.C ((n.factorial : ℕ) : Esub)⁻¹) =
              (ιT.comp Polynomial.C) ((n.factorial : ℕ) : Esub)⁻¹ from rfl,
            map_inv₀, map_natCast]
        have hx_emb : evτ (MvPolynomial.C (-xB)) = ιT (-Polynomial.X) := by
          dsimp only [evτ, xB]
          rw [MvPolynomial.eval₂Hom_C, map_neg, hembBT_poly, Polynomial.map_X, map_neg]
        rw [hfac_emb j.1]
        have hsum : ∑ m ∈ Finset.range (k + 1 - j.1),
            evτ (MvPolynomial.C ((-xB) ^ m * ((m.factorial : ℕ) : BaseField)⁻¹) * clearedDeriv 2 R k (j.1 + m)) =
            evτ (sepH 2 R) ^ (2 * (k - 2) - 1) *
              ιT (∑ m ∈ Finset.range (k + 1 - j.1),
                (-Polynomial.X) ^ m * Polynomial.C ((m.factorial : ℕ) : Esub)⁻¹ *
                  Polynomial.derivative^[j.1 + m] UE) := by
          rw [map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hmk : j.1 + m ≤ k := by rw [Finset.mem_range] at hm; omega
          have hcl_m : evτ (clearedDeriv 2 R k (j.1 + m)) =
              evτ (sepH 2 R) ^ (2 * (k - 2) - 1) * ιT (Polynomial.derivative^[j.1 + m] UE) :=
            hevτ_cl (j.1 + m) hmk
          rw [map_mul, MvPolynomial.C_mul, MvPolynomial.C_pow, map_mul, map_pow, hx_emb,
            hfac_emb m, hcl_m]
          simp only [map_mul, map_pow]; ring
        rw [hsum, mul_left_comm, ← map_mul,
          poly_taylor_recover_coeff hkp UE hUE_deg j.1 (Nat.lt_succ_iff.mp j.2)]
      have hUE_coeff : UE.coeff j.1 = cE j := by
        dsimp only [UE]; rw [← Polynomial.lcoeff_apply, map_sum]; simp_rw [Polynomial.lcoeff_apply]
        rw [Finset.sum_eq_single j]
        · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
        · intro l _ hlj; rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (fun h => hlj (Fin.ext h.symm))]
        · intro h; exact (h (Finset.mem_univ j)).elim
      have heq_c : evτ num * (evτ den)⁻¹ = ιT (Polynomial.C (cE j)) := by
        rw [hnum_ev, hUE_coeff, mul_comm, ← mul_assoc, inv_mul_cancel₀ hden_ev_ne, one_mul]
      rw [← heq_c]; exact Rng.mul_mem (hmk_mem num) (Rng.inv_mem (hmk_mem den))
    -- Since `Rng` contains `ιT (C e)` for all `e ∈ L ∪ range c`, it contains `ιT (C e)` for all `e ∈ Esub`!
    let ιC : Esub →+* KT := ιT.comp Polynomial.C
    have hEsub_all : ∀ e : Esub, ιC e ∈ Rng := fun e =>
      adjoin_ringHom_mem_subfield (Set.range c) ιC Rng hL_mem
        (by rintro _ ⟨j, rfl⟩; exact hc_mem j) e
    have hpoly_mem : ∀ p : Polynomial Esub, ιT p ∈ Rng := fun p => by
      induction p using Polynomial.induction_on' with
      | add a b ha hb => rw [map_add]; exact Rng.add_mem ha hb
      | monomial n a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
        exact Rng.mul_mem (hEsub_all a) (Rng.pow_mem hT_mem n)
    intro z
    refine Localization.induction_on z fun ⟨a, b⟩ => ?_
    have hb_ne : ιT b.1 ≠ 0 :=
      (map_ne_zero_iff ιT (IsFractionRing.injective (Polynomial Esub) KT)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp b.2)
    have hmk : Localization.mk a b = ιT a * (ιT b.1)⁻¹ := by
      rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one]
      congr 1; apply mul_left_cancel₀ hb_ne
      rw [mul_inv_cancel₀ hb_ne, ← map_one ιT]
      exact IsLocalization.mk'_spec' KT (1 : Polynomial Esub) b
    rw [hmk]
    exact Rng.mul_mem (hpoly_mem a) (Rng.inv_mem (hpoly_mem b.1))
  -- Transcendence degree contradiction: `r + 2 = trdeg L KT = trdeg L Kτ ≤ r + 1`!
  have hK0_eq : Algebra.trdeg L K0 = ((1 + r : ℕ) : Cardinal) := by
    have h1 := trdeg_add_eq (A := K0) L BaseField
    have h2 := trdeg_fractionRing_polynomial L
    have h3 := trdeg_fractionRing_quotient hI0_prime
    rw [h2, h3, hI0_dim] at h1
    rw [← h1]; push_cast; rfl
  have hK0_alg_Esub : Algebra.IsAlgebraic Esub K0 := by
    have hL_mk0 : ∀ a : L,
        mk0 (MvPolynomial.C (algebraMap (Polynomial L) BaseField (Polynomial.C a))) =
          algebraMap Esub K0 (algebraMap L Esub a) := fun a => by
      rw [← IsScalarTower.algebraMap_apply L Esub K0, hmk0_eq,
        fracQuot_algebraMap_apply I0 a, IsScalarTower.algebraMap_apply L BaseField Poly4,
        MvPolynomial.algebraMap_eq, IsScalarTower.algebraMap_apply L (Polynomial L) BaseField,
        Polynomial.algebraMap_eq]
    have h0_alg : IsAlgebraic Esub (mk0 (MvPolynomial.X 0)) := by
      rw [← hUE_eval_xK]; exact isAlgebraic_aeval halg UE
    have h1_alg : IsAlgebraic Esub (mk0 (MvPolynomial.X 1)) := by
      rw [← hUE_der_xK]; exact isAlgebraic_aeval halg UE.derivative
    have h2_alg : IsAlgebraic Esub (mk0 (MvPolynomial.X 2)) := by
      rw [← hUE_der2_xK]; exact isAlgebraic_aeval halg (Polynomial.C (2 : Esub)⁻¹ * UE.derivative.derivative)
    have h3_alg : IsAlgebraic Esub (mk0 (MvPolynomial.X 3)) := by
      have hX3 : mk0 (MvPolynomial.X 3) = 0 :=
        (hmk0_zero _).mpr (hSR_le (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
      rw [hX3]; exact isAlgebraic_zero
    exact isAlgebraic_fractionRing_quot I0 fun f => by
      rw [← hmk0_eq]
      exact isAlgebraic_poly4_of_gens Esub mk0 hL_mk0 halg h0_alg h1_alg h2_alg h3_alg f
  have hEsub_trdeg : Algebra.trdeg L Esub = ((1 + r : ℕ) : Cardinal) := by
    rw [trdeg_intermediate_of_isAlgebraic Esub hK0_alg_Esub, hK0_eq]
  have hPτ_trdeg : Algebra.trdeg BaseField (FractionRing (Poly4 ⧸ Pτ)) ≤ (r : Cardinal) := by
    rw [trdeg_fractionRing_quotient hPτ_prime]
    exact Nat.cast_le.mpr hPτ_dim_le
  exact trdeg_contradiction_of_surj Pτ evτ hPτ_mem hPτ_ker hevτK_surj hL_ev
    (trdeg_fractionRing_polynomial L) hEsub_trdeg hPτ_trdeg

theorem invariant_trajectory_char_p_poly {k : ℕ} (hk3 : 3 ≤ k) (hkp : k < p7000)
    {R : Poly4} (hRirr : Irreducible R) (hRZ : IsZFree R)
    (hwt : TrueWeightLT R k p7000)
    {I0 : Ideal Poly4} (hI0_prime : I0.IsPrime)
    (hSR_le : staticSurfaceIdeal R ≤ I0)
    (hS_not : sepH 2 R ∉ I0)
    (hBk1 : numH 2 R (k - 1) ∈ I0)
    (hflow : ∀ f ∈ I0, flowH 2 R f ∈ I0)
    {r : ℕ} (hr12 : r = 1 ∨ r = 2)
    (hI0_dim : (MvPolynomial.affineHilbertPolynomial I0).natDegree = r)
    (hcase1 : r = 1 → numH 2 R (k - 1) ∉ staticSurfaceIdeal R) :
    let xB : BaseField := algebraMap (Polynomial L) BaseField Polynomial.X
    let LX : MvPolynomial (Fin (k + 1)) BaseField :=
      ∑ j : Fin (k + 1), MvPolynomial.C (xB ^ (j : ℕ)) * MvPolynomial.X j
    ∃ (A_L : Ideal (MvPolynomial (Fin (k + 1)) L)),
      let A := A_L.map (MvPolynomial.map (algebraMap L BaseField))
      A.IsPrime ∧
      (MvPolynomial.affineHilbertPolynomial A).natDegree = r ∧
      jetCoeffAlgHom k (sepH 2 R) ∉ A ∧
      (∀ g : Polynomial L, g.natDegree ≤ k → I0 ≤ pointKer4 (polyJetPoint g) →
        MvPolynomial.eval (polyJetPoint g) (sepH 2 R) ≠ 0 →
        coeffPointPoly k g ∈ MvPolynomial.zeroLocus BaseField A) ∧
      (∀ a1 : BaseField,
        IsUnit (Ideal.Quotient.mk (A ⊔ Ideal.span {LX - MvPolynomial.C a1}) (jetCoeffAlgHom k (sepH 2 R))) →
        Module.Finite BaseField (Poly4 ⧸ (I0 ⊔ Ideal.span {MvPolynomial.X 0 - MvPolynomial.C a1})) →
        Module.finrank BaseField (MvPolynomial (Fin (k + 1)) BaseField ⧸ (A ⊔ Ideal.span {LX - MvPolynomial.C a1})) ≤
          Module.finrank BaseField (Poly4 ⧸ (I0 ⊔ Ideal.span {MvPolynomial.X 0 - MvPolynomial.C a1}))) ∧
      (∀ (a1 t2 a2 : BaseField) (I1 : Ideal Poly4),
        let Lt2 : MvPolynomial (Fin (k + 1)) BaseField :=
          ∑ j : Fin (k + 1), MvPolynomial.C (t2 ^ (j : ℕ)) * MvPolynomial.X j
        let A2 := A ⊔ Ideal.span {LX - MvPolynomial.C a1, Lt2 - MvPolynomial.C a2}
        let I2 := I1 ⊔ Ideal.span {taylorCutB 2 R k t2 a2}
        I0 ⊔ Ideal.span {MvPolynomial.X 0 - MvPolynomial.C a1} ≤ I1 →
        I1 ≤ satBy (I0 ⊔ Ideal.span {MvPolynomial.X 0 - MvPolynomial.C a1}) (sepH 2 R) →
        IsUnit (Ideal.Quotient.mk A2 (jetCoeffAlgHom k (sepH 2 R))) →
        Module.Finite BaseField (Poly4 ⧸ I2) →
        Module.finrank BaseField (MvPolynomial (Fin (k + 1)) BaseField ⧸ A2) ≤
          Module.finrank BaseField (Poly4 ⧸ I2)) := by
  classical
  let xB : BaseField := algebraMap (Polynomial L) BaseField Polynomial.X
  let LX : MvPolynomial (Fin (k + 1)) BaseField :=
    ∑ j : Fin (k + 1), MvPolynomial.C (xB ^ (j : ℕ)) * MvPolynomial.X j
  let Q0 := Poly4 ⧸ I0
  have : IsDomain Q0 := Ideal.Quotient.isDomain I0
  let K0 := FractionRing Q0
  let mk0 : Poly4 →+* K0 := mkQuotAlgHom I0
  have hmk0_eq : ∀ f : Poly4, mk0 f = algebraMap Q0 K0 (Ideal.Quotient.mk I0 f) := fun f => mkQuotAlgHom_apply I0 f
  have hmk0_zero : ∀ f : Poly4, mk0 f = 0 ↔ f ∈ I0 := fun f => by
    rw [hmk0_eq, map_eq_zero_iff _ (IsFractionRing.injective Q0 K0), Ideal.Quotient.eq_zero_iff_mem]
  have hcharB : CharP BaseField p7000 := by
    have hK : CharP K p7000 := by unfold p7000; infer_instance
    have hL : CharP L p7000 := charP_of_injective_algebraMap (algebraMap K L).injective p7000
    have hLP : CharP (Polynomial L) p7000 := inferInstance
    exact charP_of_injective_algebraMap (IsFractionRing.injective (Polynomial L) BaseField) p7000
  have hcharK0 : CharP K0 p7000 := charP_of_injective_algebraMap (algebraMap BaseField K0).injective p7000
  have hS0 : mk0 (sepH 2 R) ≠ 0 := mt (hmk0_zero _).mp hS_not
  -- Step 1: Construct the flow derivation `δ : K0 → K0` with `δ(xK) = 1`, `δ(L) = 0`, `δ(y_j) = y_{j+1}`, `δ(y_k) = 0`.
  let δ0 : Poly4 → K0 := fun f => mk0 (flowH 2 R f) * (mk0 (sepH 2 R))⁻¹
  have hδ0_zero_I0 : ∀ f ∈ I0, δ0 f = 0 := fun f hf => by
    dsimp only [δ0]; rw [(hmk0_zero _).mpr (hflow f hf), zero_mul]
  let δQ : Q0 → K0 := fun q =>
    Quotient.liftOn' q δ0 fun a b hab => by
      have hsub : b - a ∈ I0 := by
        rw [Submodule.quotientRel_def] at hab
        have := Submodule.neg_mem I0 hab
        simpa using this
      have h1 : δ0 (b - a) = 0 := hδ0_zero_I0 (b - a) hsub
      have hsub_eq : δ0 (b - a) = δ0 b - δ0 a := by
        dsimp only [δ0]
        rw [sub_eq_add_neg, flowH_add, show flowH 2 R (-a) = -flowH 2 R a by
          have := flowH_add 2 R a (-a); rw [add_neg_cancel, show flowH 2 R 0 = 0 by simp [flowH, Dh, D2, sepH, pderivX_zero]] at this
          exact eq_neg_of_add_eq_zero_right this.symm, map_add, map_neg]
        ring
      rw [hsub_eq, sub_eq_zero] at h1
      exact h1.symm
  have hδQ_mk : ∀ f : Poly4, δQ (Ideal.Quotient.mk I0 f) = δ0 f := fun _ => rfl
  have hδQ_add : ∀ a b : Q0, δQ (a + b) = δQ a + δQ b := fun a b => by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_add, hδQ_mk, hδQ_mk, hδQ_mk]; dsimp only [δ0]
    rw [flowH_add, map_add, add_mul]
  have hδQ_mul : ∀ a b : Q0, δQ (a * b) = algebraMap Q0 K0 a * δQ b + algebraMap Q0 K0 b * δQ a := fun a b => by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul, hδQ_mk, hδQ_mk, hδQ_mk, ← hmk0_eq, ← hmk0_eq]; dsimp only [δ0]
    rw [flowH_mul, map_add, map_mul, map_mul]; ring
  let δ : K0 → K0 := derivFrac δQ hδQ_add hδQ_mul
  have hδ_add : ∀ x y : K0, δ (x + y) = δ x + δ y := derivFrac_add δQ hδQ_add hδQ_mul
  have hδ_mul : ∀ x y : K0, δ (x * y) = x * δ y + y * δ x := derivFrac_mul δQ hδQ_add hδQ_mul
  have hδ_zero : δ 0 = 0 := derivFrac_zero δQ hδQ_add hδQ_mul
  have hδ_neg : ∀ x : K0, δ (-x) = -δ x := derivFrac_neg δQ hδQ_add hδQ_mul
  have hδ_pow : ∀ (x : K0) (n : ℕ), δ (x ^ n) = (n : K0) * x ^ (n - 1) * δ x := derivFrac_pow δQ hδQ_add hδQ_mul
  have hδ_sum : ∀ (s : Finset ℕ) (f : ℕ → K0), δ (∑ i ∈ s, f i) = ∑ i ∈ s, δ (f i) :=
    fun s f => derivFrac_sum δQ hδQ_add hδQ_mul s f
  have hδ_mk0 : ∀ f : Poly4, δ (mk0 f) = mk0 (flowH 2 R f) * (mk0 (sepH 2 R))⁻¹ := fun f => by
    rw [hmk0_eq]; exact (derivFrac_algebraMap δQ hδQ_add hδQ_mul _).trans (hδQ_mk f)
  let xK : K0 := mk0 (MvPolynomial.C xB)
  have hδ_C : ∀ c : BaseField, δ (mk0 (MvPolynomial.C c)) = mk0 (MvPolynomial.C (dX c)) := fun c => by
    rw [hδ_mk0, flowH_C, map_mul, mul_comm (mk0 (sepH 2 R)), mul_assoc, mul_inv_cancel₀ hS0, mul_one]
  have hδ_xK : δ xK = 1 := by
    rw [hδ_C, show dX xB = 1 by rw [show xB = algebraMap (Polynomial L) BaseField Polynomial.X from rfl,
      dX_algebraMap, Polynomial.derivative_X, map_one], map_one, map_one]
  have hδ_L : ∀ c : L, δ (algebraMap L K0 c) = 0 := fun c => by
    have h1 : algebraMap L K0 c = mk0 (MvPolynomial.C (algebraMap L BaseField c)) := by
      rw [hmk0_eq]; rfl
    rw [h1, hδ_C, show algebraMap L BaseField c = algebraMap (Polynomial L) BaseField (Polynomial.C c) from rfl,
      dX_C, map_zero, map_zero]
  -- Define jet values `y j = mk0 (clearedDeriv 2 R k j) / S^{2(k-2)-1}` (`0 ≤ j ≤ k`).
  let sPow : K0 := mk0 (sepH 2 R) ^ (2 * (k - 2) - 1)
  have hsPow_ne : sPow ≠ 0 := pow_ne_zero _ hS0
  let y : ℕ → K0 := fun j => mk0 (clearedDeriv 2 R k j) * sPow⁻¹
  have hy0 : y 0 = mk0 (MvPolynomial.X 0) := by
    dsimp only [y, sPow]; rw [clearedDeriv_zero, map_mul, map_pow, mul_comm, ← mul_assoc, inv_mul_cancel₀ hsPow_ne, one_mul]
  have hy1 : y 1 = mk0 (MvPolynomial.X 1) := by
    dsimp only [y, sPow]; rw [clearedDeriv_one, map_mul, map_pow, mul_comm, ← mul_assoc, inv_mul_cancel₀ hsPow_ne, one_mul]
  have hy2 : y 2 = 2 * mk0 (MvPolynomial.X 2) := by
    dsimp only [y, sPow]
    rw [clearedDeriv_two, map_mul, map_mul, map_ofNat, map_pow]
    field_simp [hsPow_ne]
  have hδ_y : ∀ j : ℕ, j < k → δ (y j) = y (j + 1) := by
    intro j hj
    match j with
    | 0 =>
      rw [hy0, hy1, hδ_mk0]
      have hf : flowH 2 R (MvPolynomial.X 0) = sepH 2 R * MvPolynomial.X 1 := by
        unfold flowH Dh D2 sepH; simp [pderivX_X]
      rw [hf, map_mul, mul_comm (mk0 (sepH 2 R)), mul_assoc, mul_inv_cancel₀ hS0, mul_one]
    | 1 =>
      rw [hy1, hy2, hδ_mk0]
      have hf : flowH 2 R (MvPolynomial.X 1) = sepH 2 R * (2 * MvPolynomial.X 2) := by
        unfold flowH Dh D2 sepH; simp [pderivX_X]
      rw [hf, map_mul, map_mul, map_ofNat, mul_comm (mk0 (sepH 2 R)), mul_assoc, mul_inv_cancel₀ hS0, mul_one]
    | 2 =>
      rw [hy2, hδ_mul, show δ 2 = 0 by
        have : (2 : K0) = algebraMap L K0 2 := by rw [map_ofNat]
        rw [this]; exact hδ_L 2, mul_zero, add_zero, hδ_mk0]
      have hf : flowH 2 R (MvPolynomial.X 2) = MvPolynomial.C (2 : BaseField)⁻¹ * numH 2 R 1 := by
        unfold flowH Dh D2 sepH numH; simp [pderivX_X, mul_comm]
      rw [hf, map_mul]
      have h2K0 : (2 : K0) ≠ 0 := by
        have h2B : (2 : BaseField) ≠ 0 := two_ne_zero_baseField
        have : (2 : K0) = mk0 (MvPolynomial.C 2) := by rw [map_ofNat, map_ofNat]
        rw [this]; exact mt (hmk0_zero _).mp (fun h => hI0_prime.ne_top (Ideal.eq_top_of_isUnit_mem I0 h
          ((isUnit_iff_ne_zero.mpr h2B).map MvPolynomial.C)))
      have hC2inv : mk0 (MvPolynomial.C (2 : BaseField)⁻¹) = (2 : K0)⁻¹ := by
        apply mul_left_cancel₀ h2K0
        rw [mul_inv_cancel₀ h2K0, show (2 : K0) = mk0 (MvPolynomial.C 2) by rw [map_ofNat, map_ofNat],
          ← map_mul, ← map_mul, mul_inv_cancel₀ two_ne_zero_baseField, map_one, map_one]
      rw [hC2inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h2K0, one_mul]
      dsimp only [y, sPow]
      rw [show (2 + 1 : ℕ) = 0 + 3 from rfl, clearedDeriv_add_three, map_mul, map_pow]
      let m := 2 * (k - 2) - 2
      have hm : 2 * (k - 2) - 1 = m + 1 := by omega
      rw [hm, show 2 * (0 + 1) - 1 = 1 by decide, Nat.add_sub_cancel]
      field_simp [hS0]
      ring
    | j + 3 =>
      have hj1 : 2 * (j + 1) - 1 ≤ 2 * (k - 2) - 1 := by omega
      have hj2 : 2 * (j + 2) - 1 ≤ 2 * (k - 2) - 1 := by omega
      have hy_eq : ∀ m : ℕ, 1 ≤ m → 2 * m - 1 ≤ 2 * (k - 2) - 1 →
          y (m + 2) = mk0 (numH 2 R m) * (mk0 (sepH 2 R) ^ (2 * m - 1))⁻¹ := by
        intro m hm1 hml
        have hm' : m + 2 = (m - 1) + 3 := by omega
        rw [hm']; dsimp only [y, sPow]
        rw [clearedDeriv_add_three, show m - 1 + 1 = m by omega, map_mul, map_pow]
        have hsp : mk0 (sepH 2 R) ^ (2 * (k - 2) - 1) =
            mk0 (sepH 2 R) ^ (2 * (k - 2) - 1 - (2 * m - 1)) * mk0 (sepH 2 R) ^ (2 * m - 1) := by
          rw [← pow_add, Nat.sub_add_cancel hml]
        rw [hsp]; field_simp [hS0]
      rw [show j + 3 = (j + 1) + 2 by omega, show (j + 1) + 2 + 1 = (j + 2) + 2 by omega,
        hy_eq (j + 1) (by omega) hj1, hy_eq (j + 2) (by omega) hj2]
      have hδ_inv : ∀ x : K0, x ≠ 0 → δ x⁻¹ = -(x * x)⁻¹ * δ x := fun x hx => by
        have h1 := hδ_mul x x⁻¹
        rw [mul_inv_cancel₀ hx, show δ 1 = 0 by simpa using hδ_L 1] at h1
        apply mul_left_cancel₀ (mul_ne_zero hx hx)
        calc (x * x) * δ x⁻¹ = x * (x * δ x⁻¹) := by ring
          _ = x * (-(x⁻¹ * δ x)) := by congr 1; linear_combination -h1
          _ = -((x * x⁻¹) * δ x) := by ring
          _ = -δ x := by rw [mul_inv_cancel₀ hx, one_mul]
          _ = (x * x) * (-(x * x)⁻¹ * δ x) := by
            rw [neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hx hx), one_mul]
      rw [hδ_mul, hδ_inv _ (pow_ne_zero _ hS0), hδ_pow, hδ_mk0, hδ_mk0, numH,
        map_sub, map_mul, map_mul, map_mul, show mk0 (MvPolynomial.C ((2 * (j + 1) - 1 : ℕ) : BaseField)) =
          ((2 * (j + 1) - 1 : ℕ) : K0) by rw [map_natCast, map_natCast]]
      let m := 2 * (j + 1) - 2
      have hm1 : 2 * (j + 1) - 1 = m + 1 := by omega
      have hm2 : 2 * (j + 2) - 1 = m + 3 := by omega
      rw [hm1, hm2, Nat.add_sub_cancel]
      field_simp [hS0]
      ring
  have hδ_yk : δ (y k) = 0 := by
    have hyk : y k = mk0 (numH 2 R (k - 2)) * (mk0 (sepH 2 R) ^ (2 * (k - 2) - 1))⁻¹ := by
      have hk_eq : k = (k - 3) + 3 := by omega
      conv_lhs => rw [hk_eq]
      dsimp only [y, sPow]
      rw [clearedDeriv_add_three, show k - 3 + 1 = k - 2 by omega, Nat.sub_self, pow_zero, one_mul]
    rw [hyk]
    have hδ_inv : ∀ x : K0, x ≠ 0 → δ x⁻¹ = -(x * x)⁻¹ * δ x := fun x hx => by
      have h1 := hδ_mul x x⁻¹
      rw [mul_inv_cancel₀ hx, show δ 1 = 0 by simpa using hδ_L 1] at h1
      apply mul_left_cancel₀ (mul_ne_zero hx hx)
      calc (x * x) * δ x⁻¹ = x * (x * δ x⁻¹) := by ring
        _ = x * (-(x⁻¹ * δ x)) := by congr 1; linear_combination -h1
        _ = -((x * x⁻¹) * δ x) := by ring
        _ = -δ x := by rw [mul_inv_cancel₀ hx, one_mul]
        _ = (x * x) * (-(x * x)⁻¹ * δ x) := by
          rw [neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hx hx), one_mul]
    rw [hδ_mul, hδ_inv _ (pow_ne_zero _ hS0), hδ_pow, hδ_mk0, hδ_mk0]
    have hnum_zero : mk0 (numH 2 R (k - 1)) = 0 := (hmk0_zero _).mpr hBk1
    have hnum_eq : numH 2 R (k - 1) =
        sepH 2 R * flowH 2 R (numH 2 R (k - 2)) -
          MvPolynomial.C ((2 * (k - 2) - 1 : ℕ) : BaseField) * numH 2 R (k - 2) * flowH 2 R (sepH 2 R) := by
      have hk_eq : k - 1 = (k - 3) + 2 := by omega
      conv_lhs => rw [hk_eq, numH]
      rw [show k - 3 + 1 = k - 2 by omega]
    rw [hnum_eq, map_sub, map_mul, map_mul, map_mul,
      show mk0 (MvPolynomial.C ((2 * (k - 2) - 1 : ℕ) : BaseField)) = ((2 * (k - 2) - 1 : ℕ) : K0) by
        rw [map_natCast, map_natCast]] at hnum_zero
    let m := 2 * (k - 2) - 2
    have hm1 : 2 * (k - 2) - 1 = m + 1 := by omega
    rw [hm1, Nat.add_sub_cancel]
    rw [hm1] at hnum_zero
    field_simp [hS0]
    linear_combination mk0 (sepH 2 R) ^ m * hnum_zero
  -- Step 2: Define `c : Fin (k + 1) → K0` with `δ (c j) = 0`, and `E_sub := IntermediateField.adjoin L (range c)`.
  let cNat : ℕ → K0 := fun j =>
    ((j.factorial : ℕ) : K0)⁻¹ *
      ∑ m ∈ Finset.range (k + 1 - j), (-xK) ^ m * ((m.factorial : ℕ) : K0)⁻¹ * y (j + m)
  let c : Fin (k + 1) → K0 := fun j => cNat j.1
  have hfacK0 : ∀ n ≤ k, ((n.factorial : ℕ) : K0) ≠ 0 := fun n hn => by
    intro h0
    have hdvd : p7000 ∣ n.factorial := (CharP.cast_eq_zero_iff K0 p7000 n.factorial).mp h0
    have hle : p7000 ≤ n := p7000_prime.dvd_factorial.mp hdvd
    omega
  have hδ_c : ∀ j : Fin (k + 1), δ (c j) = 0 := by
    intro j
    dsimp only [c, cNat]
    have hδ_fac : δ ((j.1.factorial : ℕ) : K0)⁻¹ = 0 := by
      have hconst : ((j.1.factorial : ℕ) : K0)⁻¹ = algebraMap L K0 ((j.1.factorial : ℕ) : L)⁻¹ := by simp
      rw [hconst]; exact hδ_L _
    rw [hδ_mul, hδ_fac, mul_zero, add_zero, hδ_sum]
    have hterm : ∀ m ∈ Finset.range (k + 1 - j.1),
        δ ((-xK) ^ m * ((m.factorial : ℕ) : K0)⁻¹ * y (j.1 + m)) =
          (if m = 0 then 0 else -((-xK) ^ (m - 1) * (((m - 1).factorial : ℕ) : K0)⁻¹ * y (j.1 + m))) +
          (if j.1 + m < k then (-xK) ^ m * ((m.factorial : ℕ) : K0)⁻¹ * y (j.1 + m + 1) else 0) := by
      intro m hm
      have hmk : j.1 + m ≤ k := by rw [Finset.mem_range] at hm; omega
      have hδ_mf : δ ((m.factorial : ℕ) : K0)⁻¹ = 0 := by
        have : ((m.factorial : ℕ) : K0)⁻¹ = algebraMap L K0 ((m.factorial : ℕ) : L)⁻¹ := by simp
        rw [this]; exact hδ_L _
      rw [hδ_mul ((-xK) ^ m * ((m.factorial : ℕ) : K0)⁻¹) (y (j.1 + m)),
        hδ_mul ((-xK) ^ m) ((m.factorial : ℕ) : K0)⁻¹, hδ_mf, mul_zero, zero_add, hδ_pow, hδ_neg, hδ_xK]
      have h1 : (m : K0) * (-xK) ^ (m - 1) * (-1) * ((m.factorial : ℕ) : K0)⁻¹ * y (j.1 + m) =
          if m = 0 then 0 else -((-xK) ^ (m - 1) * (((m - 1).factorial : ℕ) : K0)⁻¹ * y (j.1 + m)) := by
        cases m with
        | zero => simp
        | succ m =>
          rw [ite_eq_right (Nat.succ_ne_zero m), Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul, mul_inv]
          have hm1 : ((m + 1 : ℕ) : K0) ≠ 0 := by
            intro h0
            have hdvd := (CharP.cast_eq_zero_iff K0 p7000 (m + 1)).mp h0
            have := Nat.le_of_dvd (Nat.succ_pos m) hdvd; omega
          field_simp [hm1]
      have h2 : (-xK) ^ m * ((m.factorial : ℕ) : K0)⁻¹ * δ (y (j.1 + m)) =
          if j.1 + m < k then (-xK) ^ m * ((m.factorial : ℕ) : K0)⁻¹ * y (j.1 + m + 1) else 0 := by
        by_cases hlt : j.1 + m < k
        · rw [ite_eq_left hlt, hδ_y (j.1 + m) hlt]
        · have heq : j.1 + m = k := by omega
          rw [ite_eq_right hlt, heq, hδ_yk, mul_zero]
      rw [add_comm]
      congr 1
      rw [← h1]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    let f : ℕ → K0 := fun m => (-xK) ^ m * ((m.factorial : ℕ) : K0)⁻¹ * y (j.1 + m + 1)
    have hS1 : ∑ m ∈ Finset.range (k + 1 - j.1),
        (if m = 0 then 0 else -((-xK) ^ (m - 1) * (((m - 1).factorial : ℕ) : K0)⁻¹ * y (j.1 + m))) =
        - ∑ m ∈ Finset.range (k - j.1), f m := by
      have hr : k + 1 - j.1 = (k - j.1) + 1 := by omega
      rw [hr, Finset.sum_range_succ', ite_eq_left rfl, add_zero, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [ite_eq_right (Nat.succ_ne_zero m), Nat.succ_sub_one]
      dsimp only [f]; rw [show j.1 + (m + 1) = j.1 + m + 1 by omega]
    have hS2 : ∑ m ∈ Finset.range (k + 1 - j.1),
        (if j.1 + m < k then (-xK) ^ m * ((m.factorial : ℕ) : K0)⁻¹ * y (j.1 + m + 1) else 0) =
        ∑ m ∈ Finset.range (k - j.1), f m := by
      have hr : k + 1 - j.1 = (k - j.1) + 1 := by omega
      rw [hr, Finset.sum_range_succ, ite_eq_right (by omega), add_zero]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmlt : j.1 + m < k := by rw [Finset.mem_range] at hm; omega
      rw [ite_eq_left hmlt]
    rw [hS1, hS2, neg_add_cancel, mul_zero]
  let Esub : IntermediateField L K0 := IntermediateField.adjoin L (Set.range c)
  have hEsub_const : ∀ z : Esub, derivFrac δQ hδQ_add hδQ_mul (algebraMap Esub K0 z) = 0 := by
    let constIF : IntermediateField L K0 :=
      { derivFracConstSubfield δQ hδQ_add hδQ_mul with
        algebraMap_mem' := fun a => hδ_L a }
    have hle : Esub ≤ constIF := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      exact hδ_c j
    exact fun z => hle z.2
  -- Polynomial `U_E ∈ Esub[T]` with coefficients `c j`, satisfying `U_E(xK) = Y`, `U_E'(xK) = Z`, `2⁻¹ U_E''(xK) = E`!
  let cE : Fin (k + 1) → Esub := fun j => ⟨c j, IntermediateField.subset_adjoin L _ ⟨j, rfl⟩⟩
  let UE : Polynomial Esub := ∑ j : Fin (k + 1), Polynomial.C (cE j) * Polynomial.X ^ (j : ℕ)
  have hUE_deg : UE.natDegree ≤ k := by
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ => ?_)
    exact ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le (j : ℕ))).trans
      (Nat.lt_succ_iff.mp j.2)
  have hUE_map : UE.map (algebraMap Esub K0) =
      ∑ r ∈ Finset.range (k + 1),
        Polynomial.C (y r * ((r.factorial : ℕ) : K0)⁻¹) * (Polynomial.X - Polynomial.C xK) ^ r := by
    have h1 : UE.map (algebraMap Esub K0) =
        ∑ j ∈ Finset.range (k + 1), Polynomial.C (cNat j) * Polynomial.X ^ j := by
      dsimp only [UE]
      rw [Polynomial.map_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => by simp [cE, c]
    rw [h1]
    exact poly_taylor_from_jets hkp xK y
  have hUE_eval_xK : Polynomial.aeval xK UE = mk0 (MvPolynomial.X 0) := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hUE_map, ← Polynomial.coe_evalRingHom, map_sum,
      Finset.sum_eq_single 0]
    · simp [hy0]
    · intro i _ hi0
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_pow hi0, mul_zero]
    · intro h0; exact (h0 (Finset.mem_range.mpr (by omega))).elim
  have hUE_der_xK : Polynomial.aeval xK UE.derivative = mk0 (MvPolynomial.X 1) := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← Polynomial.derivative_map, hUE_map,
      map_sum, ← Polynomial.coe_evalRingHom, map_sum, Finset.sum_eq_single 1]
    · simp [hy1]
    · intro i _ hi1
      simp only [Polynomial.coe_evalRingHom, Polynomial.derivative_C_mul, Polynomial.derivative_pow,
        Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
      cases i with
      | zero => simp
      | succ i =>
        rw [Nat.succ_sub_one, zero_pow (by omega), mul_zero, mul_zero]
    · intro h1; exact (h1 (Finset.mem_range.mpr (by omega))).elim
  have hUE_der2_xK : Polynomial.aeval xK (Polynomial.C (2 : Esub)⁻¹ * UE.derivative.derivative) =
      mk0 (MvPolynomial.X 2) := by
    have h2K0 : (2 : K0) ≠ 0 := by
      have h2L : (2 : L) ≠ 0 := by
        have h2K : (2 : K) ≠ 0 := by decide
        rw [show (2 : L) = algebraMap K L 2 by rw [map_ofNat]]
        exact (map_ne_zero_iff (algebraMap K L) (RingHom.injective _)).mpr h2K
      rw [show (2 : K0) = algebraMap L K0 2 by rw [map_ofNat]]
      exact (map_ne_zero_iff (algebraMap L K0) (RingHom.injective _)).mpr h2L
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_mul, Polynomial.map_C,
      ← Polynomial.derivative_map, ← Polynomial.derivative_map, hUE_map, map_sum, map_sum,
      Polynomial.eval_mul, Polynomial.eval_C, ← Polynomial.coe_evalRingHom, map_sum, Finset.sum_eq_single 2]
    · rw [Polynomial.coe_evalRingHom, Nat.factorial_two, Nat.cast_ofNat, hy2,
        Polynomial.derivative_C_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one,
        show (2 : ℕ) - 1 = 1 by decide, pow_one, Polynomial.derivative_C_mul, Polynomial.derivative_C_mul,
        Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C, map_inv₀, map_ofNat]
      field_simp [h2K0]; push_cast; ring
    · intro i _ hi2
      match i with
      | 0 => simp
      | 1 => simp
      | 2 => exact (hi2 rfl).elim
      | i + 3 =>
        rw [Polynomial.coe_evalRingHom, Polynomial.derivative_C_mul, Polynomial.derivative_pow,
          Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one,
          Polynomial.derivative_C_mul, Polynomial.derivative_C_mul, Polynomial.derivative_pow,
          Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, sub_self, show i + 3 - 1 - 1 = i + 1 by omega,
          zero_pow (Nat.succ_ne_zero i)]
        ring
    · intro h2; exact (h2 (Finset.mem_range.mpr (by omega))).elim
  have hxK_trans : Transcendental Esub xK :=
    @transcendental_xK_step3 k hk3 hkp R hRirr hRZ hwt I0 hI0_prime _ hSR_le hS_not r hr12 hI0_dim hcase1
      δQ hδQ_add hδQ_mul c hδ_xK hEsub_const UE rfl hUE_eval_xK hUE_der_xK hUE_der2_xK
  -- Step 4: Define `A_L = ker (aeval c : L[c] →+* K0)` and `A = A_L.map (map ιLB) = ker (eval₂Hom ιBK0 c)`.
  let ψL : MvPolynomial (Fin (k + 1)) L →+* K0 := MvPolynomial.aeval c |>.toRingHom
  let A_L : Ideal (MvPolynomial (Fin (k + 1)) L) := RingHom.ker ψL
  let ιLB : L →+* BaseField := algebraMap L BaseField
  let A : Ideal (MvPolynomial (Fin (k + 1)) BaseField) := A_L.map (MvPolynomial.map ιLB)
  let ιBK0 : BaseField →+* K0 := algebraMap BaseField K0
  let ψB : MvPolynomial (Fin (k + 1)) BaseField →ₐ[BaseField] K0 := MvPolynomial.aeval c
  -- Because `xK` is transcendental over `Esub`, `ker ψB = A`!
  have hker_ψB : RingHom.ker ψB.toRingHom = A :=
    ker_aeval_baseField_eq_map c Esub (fun j => (cE j).2) hxK_trans
  have hA_prime : A.IsPrime := hker_ψB ▸ RingHom.ker_isPrime ψB.toRingHom
  -- Step 5: Compute `dim A = r` via `K_A ≃ₐ[BaseField] K0` (`ψB ∘ φP = mk0`)!
  let φP := jetCoeffAlgHom k
  have hψB_φP : ∀ f : Poly4, ψB (φP f) = mk0 f := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C b => simp [ψB, φP, jetCoeffAlgHom, hmk0_eq]; rfl
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | mul_X a i ha =>
      rw [map_mul, map_mul, map_mul, ha]; congr 1
      fin_cases i
      · change ψB (φP (MvPolynomial.X 0)) = mk0 (MvPolynomial.X 0)
        simp only [ψB, φP, jetCoeffAlgHom, MvPolynomial.aeval_X, Matrix.cons_val_zero, map_sum, map_mul,
          MvPolynomial.aeval_C]
        rw [← hUE_eval_xK, Polynomial.aeval_def, ← Polynomial.eval_map,
          show UE.map (algebraMap Esub K0) = ∑ j : Fin (k + 1), Polynomial.C (c j) * Polynomial.X ^ (j : ℕ) by
            dsimp only [UE]; rw [Polynomial.map_sum]; refine Finset.sum_congr rfl fun j _ => by simp [cE, c],
          ← Polynomial.coe_evalRingHom, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          show algebraMap BaseField K0 (xB ^ (j : ℕ)) = xK ^ (j : ℕ) by rw [map_pow]; rfl,
          mul_comm]
      · change ψB (φP (MvPolynomial.X 1)) = mk0 (MvPolynomial.X 1)
        simp only [ψB, φP, jetCoeffAlgHom, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, map_sum, map_mul,
          MvPolynomial.aeval_C]
        rw [← hUE_der_xK, Polynomial.aeval_def, ← Polynomial.eval_map, ← Polynomial.derivative_map,
          show UE.map (algebraMap Esub K0) = ∑ j : Fin (k + 1), Polynomial.C (c j) * Polynomial.X ^ (j : ℕ) by
            dsimp only [UE]; rw [Polynomial.map_sum]; refine Finset.sum_congr rfl fun j _ => by simp [cE, c],
          map_sum, ← Polynomial.coe_evalRingHom, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Polynomial.coe_evalRingHom, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          map_natCast, map_pow]
        change (j : K0) * xK ^ ((j : ℕ) - 1) * c j = c j * ((j : K0) * xK ^ ((j : ℕ) - 1))
        ring
      · change ψB (φP (MvPolynomial.X 2)) = mk0 (MvPolynomial.X 2)
        simp only [ψB, φP, jetCoeffAlgHom, MvPolynomial.aeval_X, Matrix.cons_val, map_sum, map_mul,
          MvPolynomial.aeval_C]
        rw [← hUE_der2_xK, Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_mul, Polynomial.map_C,
          ← Polynomial.derivative_map, ← Polynomial.derivative_map,
          show UE.map (algebraMap Esub K0) = ∑ j : Fin (k + 1), Polynomial.C (c j) * Polynomial.X ^ (j : ℕ) by
            dsimp only [UE]; rw [Polynomial.map_sum]; refine Finset.sum_congr rfl fun j _ => by simp [cE, c],
          map_sum, map_sum, Polynomial.eval_mul, Polynomial.eval_C, ← Polynomial.coe_evalRingHom, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Polynomial.coe_evalRingHom, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow,
          Polynomial.derivative_C_mul, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
          Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_X, map_inv₀, map_ofNat, map_natCast,
          map_natCast, map_pow, map_inv₀, map_ofNat, show ((j : ℕ) - 1 - 1) = (j : ℕ) - 2 by omega,
          show algebraMap BaseField K0 (algebraMap (Polynomial L) BaseField Polynomial.X) = xK from rfl]
        ring
      · change ψB (φP (MvPolynomial.X 3)) = mk0 (MvPolynomial.X 3)
        simp only [φP, jetCoeffAlgHom, MvPolynomial.aeval_X, Matrix.cons_val, map_zero]
        exact ((hmk0_zero _).mpr (hSR_le (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))).symm
  have hS_not_A : φP (sepH 2 R) ∉ A := fun h => hS0 (by rw [← hψB_φP]; exact RingHom.mem_ker.mp (hker_ψB.symm ▸ h))
  -- Build `BaseField`-algebra equivalence `Frac(BaseField[c] ⧸ A) ≃ₐ[BaseField] K0` -> `dim A = r`!
  have hA_dim : (MvPolynomial.affineHilbertPolynomial A).natDegree = r := by
    let QA := MvPolynomial (Fin (k + 1)) BaseField ⧸ A
    have : IsDomain QA := Ideal.Quotient.isDomain A
    let KA := FractionRing QA
    have hA_mem : ∀ x, x ∈ A → ψB.toRingHom x = 0 := fun _ hf => RingHom.mem_ker.mp (hker_ψB.symm ▸ hf)
    have hA_ker : ∀ x, ψB.toRingHom x = 0 → x ∈ A := fun _ hf => hker_ψB ▸ RingHom.mem_ker.mpr hf
    let ψK : KA →+* K0 := fracLiftQuot A ψB.toRingHom hA_mem hA_ker
    have hψK_mk : ∀ f : MvPolynomial (Fin (k + 1)) BaseField, ψK (algebraMap QA KA (Ideal.Quotient.mk A f)) = ψB f :=
      fun f => fracLiftQuot_mk A ψB.toRingHom hA_mem hA_ker f
    have hψK_surj : Function.Surjective ψK := by
      let Rng : Subfield K0 := ψK.fieldRange
      have hmk_mem : ∀ f : Poly4, mk0 f ∈ Rng := fun f =>
        ⟨algebraMap QA KA (Ideal.Quotient.mk A (φP f)), by
          rw [hψK_mk]
          exact hψB_φP f⟩
      exact subfield_eq_top_of_fracQuot_mk I0 Rng fun r => by rw [← hmk0_eq]; exact hmk_mem r
    have htr : Algebra.trdeg BaseField (FractionRing (MvPolynomial (Fin (k + 1)) BaseField ⧸ A)) =
        Algebra.trdeg BaseField K0 :=
      trdeg_eq_of_fracLiftQuot A ψB.toRingHom hA_mem hA_ker hψK_surj fun b => by
        change ψB (MvPolynomial.C b) = algebraMap BaseField K0 b
        exact MvPolynomial.aeval_C c b
    rw [trdeg_fractionRing_quotient hA_prime, trdeg_fractionRing_quotient hI0_prime, hI0_dim] at htr
    exact Nat.cast_injective htr
  -- Key identities modulo `A` (all checked in ONE line via `hker_ψB` + `hψB_φP`!):
  have hcoeffNum_modA : ∀ j : Fin (k + 1),
      φP (coeffNum R k j.1) - φP (sepH 2 R) ^ (2 * (k - 2) - 1) * MvPolynomial.X j ∈ A := by
    intro j
    rw [← hker_ψB, RingHom.mem_ker]
    change ψB (φP (coeffNum R k j.1) - φP (sepH 2 R) ^ (2 * (k - 2) - 1) * MvPolynomial.X j) = 0
    rw [map_sub, map_mul, map_pow, hψB_φP, hψB_φP,
      show ψB (MvPolynomial.X j) = c j from MvPolynomial.aeval_X c j, sub_eq_zero]
    dsimp only [coeffNum, c, cNat, y, sPow]
    rw [map_mul, map_sum, Finset.mul_sum, Finset.mul_sum]
    have hC_eq : ∀ b : BaseField, mk0 (MvPolynomial.C b) = algebraMap BaseField K0 b := fun _ => rfl
    rw [hC_eq, show algebraMap BaseField K0 ((j.1.factorial : ℕ) : BaseField)⁻¹ = ((j.1.factorial : ℕ) : K0)⁻¹ by simp]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, hC_eq, map_mul, map_pow, map_neg, show algebraMap BaseField K0 xB = xK from rfl,
      show algebraMap BaseField K0 ((m.factorial : ℕ) : BaseField)⁻¹ = ((m.factorial : ℕ) : K0)⁻¹ by simp]
    field_simp [hsPow_ne]
  have htaylor_modA : ∀ (t2 a2 : BaseField),
      let Lt2 : MvPolynomial (Fin (k + 1)) BaseField :=
        ∑ j : Fin (k + 1), MvPolynomial.C (t2 ^ (j : ℕ)) * MvPolynomial.X j
      φP (taylorCutB 2 R k t2 a2) - φP (sepH 2 R) ^ (2 * (k - 2) - 1) * (Lt2 - MvPolynomial.C a2) ∈ A := by
    intro t2 a2 Lt2
    rw [← hker_ψB, RingHom.mem_ker]
    change ψB (φP (taylorCutB 2 R k t2 a2) - φP (sepH 2 R) ^ (2 * (k - 2) - 1) * (Lt2 - MvPolynomial.C a2)) = 0
    rw [map_sub, map_mul, map_pow, hψB_φP, hψB_φP, sub_eq_zero]
    have ht2_eval : ψB Lt2 = Polynomial.eval (algebraMap BaseField K0 t2) (UE.map (algebraMap Esub K0)) := by
      dsimp only [Lt2, UE]
      rw [map_sum, Polynomial.map_sum, ← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.coe_evalRingHom, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Algebra.algebraMap_eq_smul_one, Algebra.smul_def, mul_one,
        map_pow, mul_comm]
      rfl
    rw [map_sub, MvPolynomial.aeval_C, ht2_eval, hUE_map, ← Polynomial.coe_evalRingHom, map_sum]
    dsimp only [taylorCutB]
    rw [map_sub, map_sum, map_mul, map_pow, show mk0 (MvPolynomial.C a2) = algebraMap BaseField K0 a2 from rfl,
      mul_sub, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [Polynomial.coe_evalRingHom, map_mul,
        show mk0 (MvPolynomial.C ((t2 - xB) ^ r * ((r.factorial : ℕ) : BaseField)⁻¹)) =
          (algebraMap BaseField K0 t2 - xK) ^ r * ((r.factorial : ℕ) : K0)⁻¹ by
            change algebraMap BaseField K0 _ = _
            rw [map_mul, map_pow, map_sub, map_inv₀, map_natCast, show algebraMap BaseField K0 xB = xK from rfl],
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
      dsimp only [y, sPow]
      field_simp [hsPow_ne]
    · ring
  -- Step 6: Package all 6 conclusions!
  refine ⟨A_L, hA_prime, hA_dim, hS_not_A, ?_, ?_, ?_⟩
  · -- (a) Every regular polynomial witness on `I0` has `coeffPointPoly k g ∈ zeroLocus BaseField A`.
    intro g hg_deg honI0 hSne
    have hR0_g : MvPolynomial.eval (polyJetPoint g) R = 0 :=
      RingHom.mem_ker.mp (honI0 (hSR_le (Ideal.subset_span (Set.mem_insert _ _))))
    have hS_g : MvPolynomial.eval (polyJetPoint g) (sepH 2 R) ≠ 0 := hSne
    -- Factor `MvPolynomial.eval (polyJetPoint g)` through `Q0` and into `K0`? Better: factor through `(Poly4 ⧸ I0)` into `BaseField`!
    let evQ : Q0 →+* BaseField :=
      Ideal.Quotient.lift I0 (MvPolynomial.eval (polyJetPoint g)) (fun _ hf => RingHom.mem_ker.mp (honI0 hf))
    -- Wait: we only need `∀ p ∈ A_L, MvPolynomial.eval (coeffPointPoly k g) (map ιLB p) = 0`!
    -- Even better: for EVERY `f ∈ A`, `eval (coeffPoint) f = 0`, proved by showing `eval (coeffPoint) ∘ φP = eval (polyJetPoint g)`
    -- and checking `c_j_num`!
    have hev_φP : ∀ f : Poly4, MvPolynomial.eval (coeffPointPoly k g) (φP f) = MvPolynomial.eval (polyJetPoint g) f := by
      intro f
      induction f using MvPolynomial.induction_on with
      | C b => simp [φP, jetCoeffAlgHom]
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | mul_X a i ha =>
        rw [map_mul, map_mul, map_mul, ha]; congr 1
        let ιPB := algebraMap (Polynomial L) BaseField
        fin_cases i
        · change MvPolynomial.eval (coeffPointPoly k g) (φP (MvPolynomial.X 0)) =
            MvPolynomial.eval (polyJetPoint g) (MvPolynomial.X 0)
          simp only [φP, jetCoeffAlgHom, MvPolynomial.aeval_X, Matrix.cons_val_zero, map_sum, map_mul,
            MvPolynomial.eval_C, MvPolynomial.eval_X, coeffPointPoly, polyJetPoint]
          conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow' (p := g) (Nat.lt_succ_of_le hg_deg),
            map_sum, ← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul, map_pow, mul_comm]; rfl
        · change MvPolynomial.eval (coeffPointPoly k g) (φP (MvPolynomial.X 1)) =
            MvPolynomial.eval (polyJetPoint g) (MvPolynomial.X 1)
          simp only [φP, jetCoeffAlgHom, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, map_sum,
            map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, coeffPointPoly, polyJetPoint]
          conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow' (p := g) (Nat.lt_succ_of_le hg_deg),
            map_sum, map_sum, ← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, map_mul, map_mul, Polynomial.C_eq_natCast,
            map_natCast, map_pow]
          change (j : BaseField) * xB ^ ((j : ℕ) - 1) * ιPB (Polynomial.C (g.coeff j.1)) =
            ιPB (Polynomial.C (g.coeff j.1)) * ((j : BaseField) * xB ^ ((j : ℕ) - 1))
          ring
        · change MvPolynomial.eval (coeffPointPoly k g) (φP (MvPolynomial.X 2)) =
            MvPolynomial.eval (polyJetPoint g) (MvPolynomial.X 2)
          simp only [φP, jetCoeffAlgHom, MvPolynomial.aeval_X, Matrix.cons_val, map_sum, map_mul,
            MvPolynomial.eval_C, MvPolynomial.eval_X, coeffPointPoly, polyJetPoint]
          have h2g : algebraMap (Polynomial L) BaseField (hasse2 g) =
              (2 : BaseField)⁻¹ * algebraMap (Polynomial L) BaseField (g.derivative.derivative) := by
            have h := congrArg (algebraMap (Polynomial L) BaseField) (two_mul_hasse2 g)
            rw [map_mul, map_ofNat] at h
            field_simp [two_ne_zero_baseField]; linear_combination h
          rw [h2g]
          conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow' (p := g) (Nat.lt_succ_of_le hg_deg),
            map_sum, map_sum, map_sum, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Polynomial.derivative_C_mul,
            Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
            Polynomial.derivative_X_pow, map_mul, map_mul, map_mul, Polynomial.C_eq_natCast,
            Polynomial.C_eq_natCast, map_natCast, map_natCast, map_pow,
            show (j : ℕ) - 1 - 1 = (j : ℕ) - 2 by omega,
            show algebraMap (Polynomial L) BaseField (Polynomial.C (g.coeff j.1)) =
              algebraMap L BaseField (g.coeff j.1) from rfl]
          ring
        · change MvPolynomial.eval (coeffPointPoly k g) (φP (MvPolynomial.X 3)) =
            MvPolynomial.eval (polyJetPoint g) (MvPolynomial.X 3)
          simp [φP, jetCoeffAlgHom, polyJetPoint]
    have hev_cnum : ∀ j : Fin (k + 1),
        MvPolynomial.eval (polyJetPoint g) (coeffNum R k j.1) =
          MvPolynomial.eval (polyJetPoint g) (sepH 2 R) ^ (2 * (k - 2) - 1) * coeffPointPoly k g j := by
      intro j
      dsimp only [coeffNum, coeffPointPoly]
      rw [map_mul, map_sum, MvPolynomial.eval_C]
      have hsum : ∑ m ∈ Finset.range (k + 1 - j.1),
          MvPolynomial.eval (polyJetPoint g)
            (MvPolynomial.C ((-xB) ^ m * ((m.factorial : ℕ) : BaseField)⁻¹) * clearedDeriv 2 R k (j.1 + m)) =
          MvPolynomial.eval (polyJetPoint g) (sepH 2 R) ^ (2 * (k - 2) - 1) *
            algebraMap (Polynomial L) BaseField
              (∑ m ∈ Finset.range (k + 1 - j.1),
                (-Polynomial.X) ^ m * Polynomial.C ((m.factorial : ℕ) : L)⁻¹ * Polynomial.derivative^[j.1 + m] g) := by
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmk : j.1 + m ≤ k := by rw [Finset.mem_range] at hm; omega
        rw [map_mul, MvPolynomial.eval_C,
          eval_clearedDeriv 2 (Or.inr rfl) hRZ (fun h => by omega) k (j.1 + m) (by omega) hmk g hR0_g,
          map_mul, map_mul, map_pow, map_neg, show algebraMap (Polynomial L) BaseField Polynomial.X = xB from rfl,
          show algebraMap (Polynomial L) BaseField (Polynomial.C ((m.factorial : ℕ) : L)⁻¹) =
            ((m.factorial : ℕ) : BaseField)⁻¹ by
              change algebraMap L BaseField ((m.factorial : ℕ) : L)⁻¹ = _
              rw [map_inv₀, map_natCast]]
        ring
      rw [hsum, mul_left_comm, show ((j.1.factorial : ℕ) : BaseField)⁻¹ =
          algebraMap (Polynomial L) BaseField (Polynomial.C ((j.1.factorial : ℕ) : L)⁻¹) by
            change _ = algebraMap L BaseField ((j.1.factorial : ℕ) : L)⁻¹
            rw [map_inv₀, map_natCast],
        ← map_mul, poly_taylor_recover_coeff hkp g hg_deg j.1 (Nat.lt_succ_iff.mp j.2)]
      rfl
    -- Now check `∀ p ∈ A, eval (coeffPointPoly k g) p = 0` via `clearDenom`:
    intro p hpA
    rw [MvPolynomial.aeval_def]
    let S_pow : Poly4 := sepH 2 R ^ (2 * (k - 2) - 1)
    let num : Fin (k + 1) → Poly4 := fun j => coeffNum R k j.1
    have hnum_K0 : ∀ j : Fin (k + 1), mk0 (num j) = mk0 S_pow * c j := fun j => by
      have hmem := hcoeffNum_modA j
      rw [← hker_ψB, RingHom.mem_ker] at hmem
      change ψB (φP (coeffNum R k j.1) - φP (sepH 2 R) ^ (2 * (k - 2) - 1) * MvPolynomial.X j) = 0 at hmem
      rw [map_sub, map_mul, map_pow, hψB_φP, hψB_φP,
        show ψB (MvPolynomial.X j) = c j from MvPolynomial.aeval_X c j, sub_eq_zero] at hmem
      dsimp only [num, S_pow]; rw [map_pow]; exact hmem
    have hnum_ev : ∀ j : Fin (k + 1),
        MvPolynomial.eval (polyJetPoint g) (num j) =
          MvPolynomial.eval (polyJetPoint g) S_pow * coeffPointPoly k g j := fun j => by
      dsimp only [num, S_pow]; rw [map_pow]; exact hev_cnum j
    have hcd_K0 : mk0 (clearDenom S_pow num p) = 0 := by
      rw [map_clearDenom (F := BaseField) mk0 (fun _ => rfl) S_pow num c hnum_K0 p]
      have hp0 : MvPolynomial.eval₂ (algebraMap BaseField K0) c p = 0 := by
        change ψB p = 0; exact RingHom.mem_ker.mp (hker_ψB.symm ▸ hpA)
      rw [hp0, mul_zero]
    have hcd_I0 : clearDenom S_pow num p ∈ I0 := (hmk0_zero _).mp hcd_K0
    have hcd_ev0 : MvPolynomial.eval (polyJetPoint g) (clearDenom S_pow num p) = 0 :=
      RingHom.mem_ker.mp (honI0 hcd_I0)
    rw [map_clearDenom (F := BaseField) (MvPolynomial.eval (polyJetPoint g)) (fun b => MvPolynomial.eval_C b)
      S_pow num (coeffPointPoly k g) hnum_ev p] at hcd_ev0
    have hSp_ne : MvPolynomial.eval (polyJetPoint g) S_pow ^ p.totalDegree ≠ 0 := by
      dsimp only [S_pow]; rw [map_pow]; exact pow_ne_zero _ (pow_ne_zero _ hS_g)
    exact (mul_eq_zero.mp hcd_ev0).resolve_left hSp_ne
  · -- (b) Case 1c single-cut finrank bound via surjective `IsLocalization.Away.lift` + `finrank_localization_le`!
    intro a1 huS hfinI1
    let A1 := A ⊔ Ideal.span {LX - MvPolynomial.C a1}
    let I1 := I0 ⊔ Ideal.span {MvPolynomial.X 0 - MvPolynomial.C a1}
    let B1 := MvPolynomial (Fin (k + 1)) BaseField ⧸ A1
    let π : Poly4 →ₐ[BaseField] B1 := (Ideal.Quotient.mkₐ BaseField A1).comp φP
    have hI1_ker : ∀ f ∈ I1, π f = 0 := by
      intro f hf
      obtain ⟨u, huI0, v, hvX, rfl⟩ := Submodule.mem_sup.mp hf
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hvX
      rw [map_add, map_mul]
      have hu0 : π u = 0 := by
        change Ideal.Quotient.mk A1 (φP u) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        refine Ideal.mem_sup_left (by
          rw [← hker_ψB, RingHom.mem_ker]
          change ψB (φP u) = 0
          rw [hψB_φP, (hmk0_zero _).mpr huI0])
      have hX0 : π (MvPolynomial.X 0 - MvPolynomial.C a1) = 0 := by
        change Ideal.Quotient.mk A1 (φP (MvPolynomial.X 0 - MvPolynomial.C a1)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, map_sub]
        have h1 : φP (MvPolynomial.X 0) = LX := by
          simp only [φP, jetCoeffAlgHom, MvPolynomial.aeval_X, Matrix.cons_val_zero, LX, xB]
        have h2 : φP (MvPolynomial.C a1) = MvPolynomial.C a1 := by simp [φP, jetCoeffAlgHom]
        rw [h1, h2]
        exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
      rw [hu0, hX0, zero_mul, add_zero]
    exact finrank_quot_le_of_away_gen I1 A1 φP (fun r hr => hI1_ker r hr) (sepH 2 R) (2 * (k - 2) - 1) huS
      (fun j => coeffNum R k j.1) (fun j => Ideal.mem_sup_left (hcoeffNum_modA j))
  · -- (c) Case 2 double-cut finrank bound via surjective `IsLocalization.Away.liftAlgHom` + `localization_away_surjective`!
    intro a1 t2 a2 I1 Lt2 A2 I2 hI0_le hI1_sat huS hfinI2
    let B2 := MvPolynomial (Fin (k + 1)) BaseField ⧸ A2
    let π : Poly4 →ₐ[BaseField] B2 := (Ideal.Quotient.mkₐ BaseField A2).comp φP
    have hI01_ker : ∀ f ∈ I0 ⊔ Ideal.span {MvPolynomial.X 0 - MvPolynomial.C a1}, π f = 0 := by
      intro f hf
      obtain ⟨u, huI0, v, hvX, rfl⟩ := Submodule.mem_sup.mp hf
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hvX
      rw [map_add, map_mul]
      have hu0 : π u = 0 := by
        change Ideal.Quotient.mk A2 (φP u) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        refine Ideal.mem_sup_left (by
          change φP u ∈ A
          rw [← hker_ψB, RingHom.mem_ker]
          change ψB (φP u) = 0
          rw [hψB_φP, (hmk0_zero _).mpr huI0])
      have hX0 : π (MvPolynomial.X 0 - MvPolynomial.C a1) = 0 := by
        change Ideal.Quotient.mk A2 (φP (MvPolynomial.X 0 - MvPolynomial.C a1)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, map_sub]
        have h1 : φP (MvPolynomial.X 0) = LX := by
          simp only [φP, jetCoeffAlgHom, MvPolynomial.aeval_X, Matrix.cons_val_zero, LX, xB]
        have h2 : φP (MvPolynomial.C a1) = MvPolynomial.C a1 := by simp [φP, jetCoeffAlgHom]
        rw [h1, h2]
        exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert _ _))
      rw [hu0, hX0, zero_mul, add_zero]
    have hI2_ker : ∀ f ∈ I2, π f = 0 := by
      intro f hf
      obtain ⟨u, huI1, v, hvT, rfl⟩ := Submodule.mem_sup.mp hf
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hvT
      rw [map_add, map_mul]
      have hu0 : π u = 0 := by
        obtain ⟨n, hn⟩ := hI1_sat huI1
        have hpow0 := hI01_ker _ hn
        rw [map_mul, map_pow] at hpow0
        have hu_pow : IsUnit (π (sepH 2 R) ^ n) := huS.pow n
        exact hu_pow.mul_left_cancel (hpow0.trans (mul_zero _).symm)
      have hT0 : π (taylorCutB 2 R k t2 a2) = 0 := by
        change Ideal.Quotient.mk A2 (φP (taylorCutB 2 R k t2 a2)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        have hdiff : φP (taylorCutB 2 R k t2 a2) - φP (sepH 2 R) ^ (2 * (k - 2) - 1) * (Lt2 - MvPolynomial.C a2) ∈ A2 :=
          Ideal.mem_sup_left (htaylor_modA t2 a2)
        have hlt2 : φP (sepH 2 R) ^ (2 * (k - 2) - 1) * (Lt2 - MvPolynomial.C a2) ∈ A2 :=
          Ideal.mul_mem_left A2 _ (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
        have : φP (taylorCutB 2 R k t2 a2) =
            (φP (taylorCutB 2 R k t2 a2) - φP (sepH 2 R) ^ (2 * (k - 2) - 1) * (Lt2 - MvPolynomial.C a2)) +
            φP (sepH 2 R) ^ (2 * (k - 2) - 1) * (Lt2 - MvPolynomial.C a2) := by ring
        rw [this]; exact Ideal.add_mem A2 hdiff hlt2
      rw [hu0, hT0, zero_mul, add_zero]
    exact finrank_quot_le_of_away_gen I2 A2 φP (fun r hr => hI2_ker r hr) (sepH 2 R) (2 * (k - 2) - 1) huS
      (fun j => coeffNum R k j.1) (fun j => Ideal.mem_sup_left (hcoeffNum_modA j))

end
end Koala7065.ScalarTraj

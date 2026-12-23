import ProximityPrize.SubmissionLower.QuadModRVand7065
import ProximityPrize.SubmissionLower.QuadColumns7065

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 24000

/-!
# Order-3 `mod-R` Gap A Foundation: `liftJet3`, Pole Factorizations, and Coalescing `V_sub` Bounds (`QuadModRPole7065.lean`)

Provides the exact Gap A algebraic foundation for Order-3 `mod-R` donors:
1. `liftJet3 : JetPolys3 L →ₐ[L] Source3` and exact commutativity with `seedSlice3`,
   `atPhysical3`, `sourceHasse3`, `otherSlice3`, `evalAt3`, `atL3`, `src3`, and `mixed3`.
2. Exact valuation additivity on `QuadWeightedAmbient` (`exists_div_of_mul_mem_QuadWeightedAmbient`).
3. `irreducible_map_seedField`, `PoleFactor3`, and `exists_poleFactor3` (non-squarefree-safe
   maximal monic pole divisor `M_i * Q_i = (D.block i) ^ Lpole` with exact quotient divisibility).
4. Unified specialization `specialize_pole_field` yielding both `shifted_pole3_of_monic` and
   `PoleFactor3.exists_pderivW_credit` (`M_i.natDegree - h ≤ G_i'.natDegree`).
5. Exact 4x4 inverse `forward3Raw_back_scaled`, `forward3Raw_injective`, `forward3Raw_comp_mul`,
   and `PoleFactor3.M_natDegree_le` (`M_i.natDegree ≤ (rb + rj) * h`).
6. Coalescing-safe `g = 0` `V_sub` upper bounds `finrank_sub_pole_le_two_pole` and
   `finrank_sub_pole_le_one_pole` over `BaseField = FractionRing (Polynomial L)`.
-/

namespace Koala7065.QuadModR

noncomputable section

open Polynomial MvPolynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open K1_14_1_7 (Seed SeedFrac Exponent)
open Koala6971.Order2 (hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul hasse2_map hasse2_natDegree_le
  evalSeedAt)
open Koala7000.TriNodeRank (RectParam)
open Koala7000.Plucker (singleLift)
open Koala7000.IsolatedJet22J (BaseField)
open Koala7065.QuadNodeRank (JetPolys3 quadGrade quadJetOrder QuadBox contactWeight quadCard
  quadSumQ quadSumV quadBoxFinset mem_quadBoxFinset_iff quadBoxFinset_moments quadBoxSubmodule
  coeff3 mono3 coeff3_zero coeff3_add coeff3_smul coeff3_sum coeff3_mono3 mono3_decomp
  jetPolys3_ext jetPolys3_as_sum mem_supp3_iff supp3 recenter3 recenter3_C recenter3_X0
  recenter3_X1 recenter3_X2 recenter3_X3 pureQuadShift pureQuadShift_C pureQuadShift_X0
  pureQuadShift_X1 pureQuadShift_X2 pureQuadShift_X3 quadShift quadShift_apply
  quadShift_injective contactIdeal mem_contactIdeal_iff evalAt3_contact evalAt3_contact_mod
  contactVal contactVal_le mem_contactIdeal_iff_contactVal TrueWeightLE quadSpace
  quadSpace_le_quadBoxSubmodule degQ degV degC degD trueWt degQ_mul degV_mul degC_mul degD_mul
  trueWt_mul mem_quadSpace_iff_caps box_inter_ideal_eq quadTrunc coeff3_quadTrunc ker_quadTrunc
  modRMap quotient_rank_le)
open Koala7065.QuadJetBase (hasse3)
open Koala7065.QuadSource (Source3 RawSource3 TrueSource3 jetMon4 jetMon4_zero jetMon4_one
  jetMon4_two jetMon4_three coeffAt3 sourceCoeff3 coeffAt3_zero coeffAt3_add coeffAt3_smul
  coeffAt3_monomial source3_ext seedSlice3 coeff3_seedSlice3 sourceHasse3 coeffAt3_sourceHasse3
  sourceHasse3_zero sourceHasse3_comm atPhysical3 seedSlice3_atPhysical3 QuadRectAmbient
  QuadWeightedAmbient quadWeightedAmbient_le_rect sourceHasse3_mem_quadWeightedAmbient
  quadWeightedAmbient_finite_and_finrank evalAt3_natDegree_lt_of_quadWeighted
  hasse3_natDegree_le hasse3_mul hasse3_map forward3Raw forward3Gen)
open Koala7065.QuadPlucker (hasse3_C' hasse3_X' hasse3_add' pluckerU3 pluckerG3
  atL3 atL3_liftPoly validAt3 singleBlockPoleSpace3 otherSlice3 coeffAt3_otherSlice3
  singleBlockPoleSliceSpace3 sourceHasse3_other_mem_singleBlockPoleSliceSpace3
  mem_singleBlockPoleSpace3_of_sliceSpace3 singleBlockPole_codim_le3
  simple_pole_kernel_finrank_ge3 singleSeedSlice3_finite_and_finrank)
open Koala7065.QuadColumns (src3 hasse3_seed mixed3 first_pole3 second_pole3 validAt3_of_slice
  mixed3_amb)
open scoped Polynomial BigOperators Classical

section GapAPoleShift

/-- Lift univariate `Polynomial L` into `Polynomial SeedPoly` as seed-constant polynomials. -/
def liftPoly3 : Polynomial L →ₐ[L] Polynomial SeedPoly :=
  Polynomial.mapAlgHom (Algebra.ofId L SeedPoly)

lemma poly_mapAlgHom_apply {R S T : Type*} [CommSemiring R] [CommSemiring S]
    [CommSemiring T] [Algebra R S] [Algebra R T] (f : S →ₐ[R] T) (p : Polynomial S) :
    Polynomial.mapAlgHom f p = p.map f.toRingHom := rfl

/-- Lift static Order-3 jet polynomials `JetPolys3 L` into seed-constant elements of `Source3`. -/
def liftJet3 : JetPolys3 L →ₐ[L] Source3 :=
  MvPolynomial.mapAlgHom liftPoly3

lemma coeffAt3_liftJet3 (R : JetPolys3 L) (e : Fin 4 →₀ ℕ) (a : ℕ) (u : Exponent) :
    coeffAt3 (liftJet3 R) e a u = if u = 0 then coeff3 R e a else 0 := by
  unfold coeffAt3 liftJet3 liftPoly3 coeff3
  rw [MvPolynomial.mapAlgHom_apply, MvPolynomial.coeff_map]
  change ((Polynomial.map (Algebra.ofId L SeedPoly).toRingHom (R.coeff e)).coeff a).coeff u = _
  rw [Polynomial.coeff_map]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.ofId_apply, MvPolynomial.algebraMap_eq,
    MvPolynomial.coeff_C]
  by_cases hu : u = 0
  · subst hu; simp
  · have hu' : (0 : Exponent) ≠ u := Ne.symm hu
    simp [hu, hu']

lemma liftJet3_injective : Function.Injective liftJet3 := by
  intro R₁ R₂ h
  apply jetPolys3_ext; intro e a
  have hc := congrArg (fun P => coeffAt3 P e a 0) h
  simpa [coeffAt3_liftJet3] using hc

lemma liftJet3_ne_zero {R : JetPolys3 L} (hR : R ≠ 0) : liftJet3 R ≠ 0 :=
  fun h => hR (liftJet3_injective (h.trans (map_zero liftJet3).symm))

lemma seedSlice3_liftJet3 (u : Exponent) (R : JetPolys3 L) :
    seedSlice3 u (liftJet3 R) = if u = 0 then R else 0 := by
  apply jetPolys3_ext; intro e a
  rw [coeff3_seedSlice3, coeffAt3_liftJet3]
  split_ifs <;> simp

lemma seedSlice3_mul_liftJet3 (u : Exponent) (R : JetPolys3 L) (H : Source3) :
    seedSlice3 u (liftJet3 R * H) = R * seedSlice3 u H := by
  apply jetPolys3_ext; intro e a
  rw [coeff3_seedSlice3]
  unfold coeffAt3 coeff3
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, Polynomial.finsetSum_coeff,
    Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun ee _ => ?_
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun aa _ => ?_
  rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (0, u)]
  · change coeffAt3 (liftJet3 R) ee.1 aa.1 0 * coeffAt3 H ee.2 aa.2 u =
      coeff3 R ee.1 aa.1 * coeff3 (seedSlice3 u H) ee.2 aa.2
    rw [coeffAt3_liftJet3, ite_eq_left_iff.mpr (fun h => (h rfl).elim), coeff3_seedSlice3]
  · rintro ⟨u₁, u₂⟩ hu hne
    have hu1 : u₁ ≠ 0 := by
      intro h0; subst h0; rw [Finset.mem_antidiagonal, zero_add] at hu
      exact hne (Prod.ext rfl hu)
    change coeffAt3 (liftJet3 R) ee.1 aa.1 u₁ * coeffAt3 H ee.2 aa.2 u₂ = 0
    rw [coeffAt3_liftJet3, ite_eq_right_iff.mpr (fun h => (hu1 h).elim), zero_mul]
  · intro hnot; exact (hnot (Finset.mem_antidiagonal.mpr (zero_add u))).elim

lemma atPhysical3_liftJet3 (x r : L) (R : JetPolys3 L) :
    atPhysical3 x r (liftJet3 R) = liftJet3 (quadShift x r R) := by
  apply source3_ext; intro e a u
  rw [← coeff3_seedSlice3, seedSlice3_atPhysical3, seedSlice3_liftJet3, coeffAt3_liftJet3]
  split_ifs <;> simp

lemma sourceHasse3_mul_liftJet3 (i : Fin 2) (r : ℕ) (R : JetPolys3 L) (H : Source3) :
    sourceHasse3 i r (liftJet3 R * H) = liftJet3 R * sourceHasse3 i r H := by
  apply source3_ext; intro e a u
  rw [coeffAt3_sourceHasse3, ← coeff3_seedSlice3, ← coeff3_seedSlice3,
    seedSlice3_mul_liftJet3, seedSlice3_mul_liftJet3]
  have hslice : seedSlice3 u (sourceHasse3 i r H) =
      ((u i + r).choose r : L) • seedSlice3 (u + Finsupp.single i r) H := by
    apply jetPolys3_ext; intro d b
    rw [coeff3_smul, coeff3_seedSlice3, coeff3_seedSlice3, coeffAt3_sourceHasse3]
  rw [hslice, mul_smul_comm, coeff3_smul]

lemma otherSlice3_mul_liftJet3 (i : Fin 2) (m : ℕ) (R : JetPolys3 L) (H : Source3) :
    otherSlice3 i m (liftJet3 R * H) = liftJet3 R * otherSlice3 i m H := by
  apply source3_ext; intro e a s
  have hslice : seedSlice3 s (otherSlice3 i m H) =
      if s (otherBlock i) = 0 then seedSlice3 (s + Finsupp.single (otherBlock i) m) H else 0 := by
    apply jetPolys3_ext; intro d b
    rw [coeff3_seedSlice3, coeffAt3_otherSlice3]
    split_ifs <;> simp [coeff3_seedSlice3]
  rw [coeffAt3_otherSlice3, ← coeff3_seedSlice3, seedSlice3_mul_liftJet3,
    ← coeff3_seedSlice3 s (liftJet3 R * otherSlice3 i m H), seedSlice3_mul_liftJet3, hslice]
  split_ifs <;> simp

lemma atL3_liftJet3 (R : JetPolys3 L) (z : K) (F : Polynomial L) :
    atL3 (liftJet3 R) z F = QuadNodeRank.evalAt3 R F := by
  let φ₁ : JetPolys3 L →+* Polynomial L :=
    (MvPolynomial.eval₂Hom (Polynomial.mapRingHom (evalSeedAt z))
      ![F, F.derivative, hasse2 F, hasse3 F]).comp liftJet3.toRingHom
  let φ₂ : JetPolys3 L →+* Polynomial L :=
    MvPolynomial.eval₂Hom (RingHom.id (Polynomial L)) ![F, F.derivative, hasse2 F, hasse3 F]
  have heq : φ₁ = φ₂ := by
    apply MvPolynomial.ringHom_ext
    · intro p
      simp only [φ₁, φ₂, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        liftJet3, liftPoly3, MvPolynomial.mapAlgHom_apply, MvPolynomial.map_C,
        MvPolynomial.eval₂Hom_C, Polynomial.coe_mapRingHom, poly_mapAlgHom_apply,
        RingHom.id_apply, Polynomial.map_map]
      have hcomp : (evalSeedAt z).comp (Algebra.ofId L SeedPoly).toRingHom = RingHom.id L := by
        ext c; simp [evalSeedAt]
      erw [hcomp]; exact Polynomial.map_id
    · intro j; fin_cases j <;> simp [φ₁, φ₂, liftJet3]
  exact RingHom.congr_fun heq R

lemma evalAt3_liftJet3 (R : JetPolys3 L) (z : K) (S : Polynomial K) :
    QuadSource.evalAt3 (liftJet3 R) z S = QuadNodeRank.evalAt3 R (liftPoly S) :=
  atL3_liftJet3 R z (liftPoly S)

lemma src3_mul_liftJet3 (i : Fin 2) (R : JetPolys3 L) (H : Source3) :
    src3 i (liftJet3 R * H) = liftJet3 R * src3 i H := by
  rw [← hasse3_seed, ← hasse3_seed]
  exact sourceHasse3_mul_liftJet3 i 1 R H

lemma mixed3_mul_liftJet3 (a b : ℕ) (R : JetPolys3 L) (H : Source3) :
    mixed3 a b (liftJet3 R * H) = liftJet3 R * mixed3 a b H := by
  have hiter (i : Fin 2) (n : ℕ) (Q : Source3) :
      (src3 i)^[n] (liftJet3 R * Q) = liftJet3 R * (src3 i)^[n] Q := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply' (src3 i) n (liftJet3 R * Q), ih, src3_mul_liftJet3,
        Function.iterate_succ_apply' (src3 i) n Q]
  unfold mixed3
  rw [hiter 0 a H, hiter 1 b]

/-- For `3 ≤ k`, every nonzero `R : JetPolys3 F` has `0 ≤ trueWt k R hR`. -/
lemma trueWt_nonneg_of_three_le {F : Type*} [Field F] {k : ℕ} (hk : 3 ≤ k)
    {R : JetPolys3 F} (hR : R ≠ 0) : 0 ≤ trueWt k R hR := by
  obtain ⟨⟨e, a⟩, hea⟩ := QuadNodeRank.supp3_nonempty_iff.mpr hR
  have hle := QuadNodeRank.le_maxWeight
    (w := fun e a => (a : ℤ) + (k : ℤ) * (quadGrade e : ℤ) - (quadJetOrder e : ℤ))
    hR (mem_supp3_iff.mp hea)
  dsimp only at hle
  have hkv : quadJetOrder e ≤ k * quadGrade e := by
    unfold quadJetOrder quadGrade
    have h1 : e 1 + 2 * e 2 + 3 * e 3 ≤ 3 * (e 0 + e 1 + e 2 + e 3) := by omega
    have h2 : 3 * (e 0 + e 1 + e 2 + e 3) ≤ k * (e 0 + e 1 + e 2 + e 3) :=
      Nat.mul_le_mul_right _ hk
    omega
  unfold trueWt; omega

/-- Slice characterization of `QuadWeightedAmbient` when `3 ≤ k` and `0 < W`. -/
lemma mem_quadWeightedAmbient_iff_seedSlice3 {B J C D A₀ A₁ k W : ℕ} (_hk : 3 ≤ k) (hW : 0 < W)
    (P : Source3) :
    P ∈ QuadWeightedAmbient B J C D A₀ A₁ k W ↔
      (∀ u, ¬ RectParam A₀ A₁ u → seedSlice3 u P = 0) ∧
      (∀ u, RectParam A₀ A₁ u → seedSlice3 u P ∈ quadSpace k (W - 1) B J C D) := by
  constructor
  · intro hP
    refine ⟨fun u hu => ?_, fun u hu => ⟨fun e a hnz => ?_, fun e a hnz => ?_⟩⟩
    · apply jetPolys3_ext; intro e a
      rw [coeff3_seedSlice3, coeff3_zero]
      exact hP e a u (fun hc => hu hc.2.1)
    · rw [coeff3_seedSlice3] at hnz
      by_contra hnot; exact hnz (hP e a u (fun hc => hnot hc.1))
    · rw [coeff3_seedSlice3] at hnz
      have hlt : a + k * quadGrade e < W + quadJetOrder e := by
        by_contra hnot; exact hnz (hP e a u (fun hc => hnot hc.2.2))
      omega
  · rintro ⟨hout, hin⟩ e a u hnot
    rw [← coeff3_seedSlice3]
    by_cases hu : RectParam A₀ A₁ u
    · by_contra hnz
      have hmem := hin u hu
      have hbox := hmem.1 e a hnz
      have hwt := hmem.2 e a hnz
      exact hnot ⟨hbox, hu, by omega⟩
    · rw [hout u hu, coeff3_zero]

/-- Exact valuation additivity on `QuadWeightedAmbient`. -/
theorem exists_div_of_mul_mem_QuadWeightedAmbient {B J C D A₀ A₁ k W : ℕ}
    (hk : 3 ≤ k) (hW : 0 < W) {R : JetPolys3 L} (hR : R ≠ 0)
    (hB : degQ R hR ≤ B) (hJ : degV R hR ≤ J) (hC : degC R hR ≤ C) (hD : degD R hR ≤ D)
    (hWR : trueWt k R hR ≤ (W - 1 : ℤ)) {H : Source3}
    (hRH : liftJet3 R * H ∈ QuadWeightedAmbient B J C D A₀ A₁ k W) :
    H ∈ QuadWeightedAmbient (B - degQ R hR) (J - degV R hR) (C - degC R hR) (D - degD R hR)
      A₀ A₁ k (W - (trueWt k R hR).toNat) := by
  have hWR0 : 0 ≤ trueWt k R hR := trueWt_nonneg_of_three_le hk hR
  have hWR' : trueWt k R hR ≤ ((W - 1 : ℕ) : ℤ) := by omega
  have hWsub_pos : 0 < W - (trueWt k R hR).toNat := by omega
  rw [mem_quadWeightedAmbient_iff_seedSlice3 hk hW] at hRH
  rw [mem_quadWeightedAmbient_iff_seedSlice3 hk hWsub_pos]
  refine ⟨fun u hu => ?_, fun u hu => ?_⟩
  · have hmul0 : R * seedSlice3 u H = 0 := by
      rw [← seedSlice3_mul_liftJet3]; exact hRH.1 u hu
    exact (mul_eq_zero.mp hmul0).resolve_left hR
  · have hmem : R * seedSlice3 u H ∈ quadSpace k (W - 1) B J C D := by
      rw [← seedSlice3_mul_liftJet3]; exact hRH.2 u hu
    have hbox := (box_inter_ideal_eq (k := k) (W := W - 1) (B := B) (J := J) (C := C) (D := D)
      hR hB hJ hC hD hWR0 hWR' (R * seedSlice3 u H)).mp ⟨hmem, ⟨seedSlice3 u H, rfl⟩⟩
    obtain ⟨H', hH', hEq⟩ := hbox
    have heq' : seedSlice3 u H = H' := mul_left_cancel₀ hR hEq
    rw [heq']
    have hsub_eq : W - (trueWt k R hR).toNat - 1 = W - 1 - (trueWt k R hR).toNat := by omega
    rw [hsub_eq]; exact hH'

/-- If `liftJet3 R * H ∈ QuadWeightedAmbient` and `trueWt k R hR > W - 1`, then `H = 0`. -/
lemma eq_zero_of_mul_mem_QuadWeightedAmbient_of_gt {B J C D A₀ A₁ k W : ℕ}
    (hk : 3 ≤ k) (hW : 0 < W) {R : JetPolys3 L} (hR : R ≠ 0)
    (hWR : (W - 1 : ℤ) < trueWt k R hR) {H : Source3}
    (hRH : liftJet3 R * H ∈ QuadWeightedAmbient B J C D A₀ A₁ k W) : H = 0 := by
  rw [mem_quadWeightedAmbient_iff_seedSlice3 hk hW] at hRH
  apply source3_ext; intro e a u
  rw [← coeff3_seedSlice3, coeffAt3_zero]
  by_cases hu : RectParam A₀ A₁ u
  · have hslice0 : seedSlice3 u H = 0 := by
      by_contra hne
      have hmem : R * seedSlice3 u H ∈ quadSpace k (W - 1) B J C D := by
        rw [← seedSlice3_mul_liftJet3]; exact hRH.2 u hu
      have hcaps := (mem_quadSpace_iff_caps (mul_ne_zero hR hne)).mp hmem
      have hmul := trueWt_mul k hR hne
      have hH0 := trueWt_nonneg_of_three_le hk hne
      omega
    rw [hslice0, coeff3_zero]
  · have hmul0 : R * seedSlice3 u H = 0 := by
      rw [← seedSlice3_mul_liftJet3]; exact hRH.1 u hu
    rw [(mul_eq_zero.mp hmul0).resolve_left hR, coeff3_zero]

/-! #### Irreducibility Preservation into `SeedField` and Maximal Monic Pole Divisor -/

private def swapPoly2 (F : Type*) [CommRing F] :
    Polynomial (Polynomial F) →+* Polynomial (Polynomial F) :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom (Polynomial.C.comp Polynomial.C) Polynomial.X)
    (Polynomial.C Polynomial.X)

private lemma swapPoly2_C (F : Type*) [CommRing F] (p : Polynomial F) :
    swapPoly2 F (Polynomial.C p) = p.map Polynomial.C := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => simp only [map_add, Polynomial.map_add, h₁, h₂]
  | monomial n c =>
    dsimp only [swapPoly2]
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_monomial, RingHom.comp_apply, Polynomial.map_monomial,
      Polynomial.C_mul_X_pow_eq_monomial]

private lemma swapPoly2_map_C (F : Type*) [CommRing F] (p : Polynomial F) :
    swapPoly2 F (p.map Polynomial.C) = Polynomial.C p := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => simp only [Polynomial.map_add, map_add, h₁, h₂]
  | monomial n c =>
    rw [Polynomial.map_monomial]
    dsimp only [swapPoly2]
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C, RingHom.comp_apply, ← Polynomial.C_pow, ← Polynomial.C_mul,
      Polynomial.C_mul_X_pow_eq_monomial]

private lemma swapPoly2_invol (F : Type*) [CommRing F] (P : Polynomial (Polynomial F)) :
    swapPoly2 F (swapPoly2 F P) = P := by
  have hhom : (swapPoly2 F).comp (swapPoly2 F) = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro p
      rw [RingHom.comp_apply, RingHom.id_apply, swapPoly2_C, swapPoly2_map_C]
    · simp [swapPoly2]
  exact RingHom.congr_fun hhom P

private lemma irreducible_map_fracPoly {F : Type*} [Field F] {q : Polynomial F}
    (hq : Irreducible q) :
    Irreducible (q.map ((algebraMap (Polynomial F) (FractionRing (Polynomial F))).comp Polynomial.C)) := by
  have hq_ne : q ≠ 0 := hq.ne_zero
  let u : F := q.leadingCoeff
  have hu : u ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
  let qm : Polynomial F := Polynomial.C u⁻¹ * q
  have hqm_monic : qm.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact inv_mul_cancel₀ hu
  have hqm_irr : Irreducible qm :=
    (associated_unit_mul_left q (Polynomial.C u⁻¹) (Polynomial.isUnit_C.mpr (inv_ne_zero hu).isUnit)).symm.irreducible hq
  have hqm_deg : 0 < qm.natDegree := by
    by_contra h0
    have hd0 : qm.natDegree = 0 := by omega
    exact hqm_irr.not_isUnit ((Polynomial.eq_one_of_monic_natDegree_zero hqm_monic hd0) ▸ isUnit_one)
  have hC_irr : Irreducible (qm.map Polynomial.C) := by
    constructor
    · intro hunit
      obtain ⟨r, _, hr⟩ := Polynomial.isUnit_iff.mp hunit
      have hdeg := congrArg Polynomial.natDegree hr
      rw [Polynomial.natDegree_C, Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective] at hdeg
      omega
    · intro a b hab
      have hsw := congrArg (swapPoly2 F) hab
      rw [swapPoly2_map_C, (swapPoly2 F).map_mul] at hsw
      have ha_ne : swapPoly2 F a ≠ 0 := fun h0 => by
        rw [h0, zero_mul] at hsw; exact hqm_monic.ne_zero (Polynomial.C_injective (hsw.trans (map_zero _).symm))
      have hb_ne : swapPoly2 F b ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at hsw; exact hqm_monic.ne_zero (Polynomial.C_injective (hsw.trans (map_zero _).symm))
      have hdeg := congrArg Polynomial.natDegree hsw
      rw [Polynomial.natDegree_C, Polynomial.natDegree_mul ha_ne hb_ne] at hdeg
      have haC : swapPoly2 F a = Polynomial.C ((swapPoly2 F a).coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (by omega)
      have hbC : swapPoly2 F b = Polynomial.C ((swapPoly2 F b).coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (by omega)
      rw [haC, hbC, ← map_mul] at hsw
      have hmul : qm = (swapPoly2 F a).coeff 0 * (swapPoly2 F b).coeff 0 :=
        Polynomial.C_injective hsw
      rcases hqm_irr.isUnit_or_isUnit hmul with h1 | h2
      · left
        have ha_eq : a = ((swapPoly2 F a).coeff 0).map Polynomial.C := by
          conv_lhs => rw [← swapPoly2_invol F a, haC, swapPoly2_C]
        rw [ha_eq]; simpa only [Polynomial.coe_mapRingHom] using h1.map (Polynomial.mapRingHom Polynomial.C)
      · right
        have hb_eq : b = ((swapPoly2 F b).coeff 0).map Polynomial.C := by
          conv_lhs => rw [← swapPoly2_invol F b, hbC, swapPoly2_C]
        rw [hb_eq]; simpa only [Polynomial.coe_mapRingHom] using h2.map (Polynomial.mapRingHom Polynomial.C)
  have hprim : (qm.map Polynomial.C).IsPrimitive := (hqm_monic.map Polynomial.C).isPrimitive
  have hirr_K : Irreducible ((qm.map Polynomial.C).map (algebraMap (Polynomial F) (FractionRing (Polynomial F)))) :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hprim).mp hC_irr
  rw [Polynomial.map_map] at hirr_K
  let ι : F →+* FractionRing (Polynomial F) :=
    (algebraMap (Polynomial F) (FractionRing (Polynomial F))).comp Polynomial.C
  have hq_eq : q = Polynomial.C u * qm := by
    dsimp only [qm]; rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hu, map_one, one_mul]
  rw [hq_eq, Polynomial.map_mul, Polynomial.map_C]
  have hu_unit : IsUnit (Polynomial.C (ι u)) :=
    Polynomial.isUnit_C.mpr ((map_ne_zero ι).mpr hu).isUnit
  exact (associated_unit_mul_left _ _ hu_unit).symm.irreducible hirr_K

/-- Every irreducible polynomial in `L[X]` remains irreducible in `SeedField[X]`. -/
theorem irreducible_map_seedField {q : Polynomial L} (hq : Irreducible q) :
    Irreducible (q.map (algebraMap L SeedField)) := by
  let K1F := FractionRing (Polynomial L)
  let ι1 : L →+* K1F := (algebraMap (Polynomial L) K1F).comp Polynomial.C
  let K2F := FractionRing (Polynomial K1F)
  let ι2 : K1F →+* K2F := (algebraMap (Polynomial K1F) K2F).comp Polynomial.C
  have hirr1 : Irreducible (q.map ι1) := irreducible_map_fracPoly hq
  have hirr2 : Irreducible (q.map (ι2.comp ι1)) := by
    rw [← Polynomial.map_map]; exact irreducible_map_fracPoly hirr1
  let ψPoly : SeedPoly →+* Polynomial (Polynomial L) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C) ![Polynomial.C Polynomial.X, Polynomial.X]
  have hψPoly_inj : Function.Injective ψPoly := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    apply MvPolynomial.ext; intro u
    have hcoeff : ((ψPoly f).coeff (u 1)).coeff (u 0) = f.coeff u := by
      rw [f.as_sum, map_sum, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
      have hterm : ∀ v ∈ f.support,
          ((ψPoly (MvPolynomial.monomial v (f.coeff v))).coeff (u 1)).coeff (u 0) =
            if v = u then f.coeff u else 0 := by
        intro v _
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro i; simp), Fin.prod_univ_two,
          map_mul, map_mul, map_pow, map_pow]
        simp only [ψPoly, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', RingHom.comp_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]
        by_cases h1 : v 1 = u 1
        · simp only [h1, ↓reduceIte, Polynomial.coeff_C_mul_X_pow]
          by_cases h0 : v 0 = u 0
          · have hvu : v = u := by ext j; fin_cases j <;> [exact h0; exact h1]
            simp [hvu]
          · have hvu : v ≠ u := fun h => h0 (by rw [h])
            simp [Ne.symm h0, hvu]
        · have hvu : v ≠ u := fun h => h1 (by rw [h])
          simp [Ne.symm h1, hvu]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      by_cases hu : u ∈ f.support
      · simp [hu]
      · simp [hu, MvPolynomial.notMem_support_iff.mp hu]
    simpa [← hcoeff, hf] using (rfl : (0 : L) = 0)
  let emb12 : Polynomial (Polynomial L) →+* K2F :=
    (algebraMap (Polynomial K1F) K2F).comp (Polynomial.mapRingHom (algebraMap (Polynomial L) K1F))
  have hemb12_inj : Function.Injective emb12 :=
    (IsFractionRing.injective (Polynomial K1F) K2F).comp
      (Polynomial.map_injective _ (IsFractionRing.injective (Polynomial L) K1F))
  let ψ : SeedPoly →+* K2F := emb12.comp ψPoly
  have hψ_inj : Function.Injective ψ := hemb12_inj.comp hψPoly_inj
  let φ : SeedField →+* K2F := IsFractionRing.lift hψ_inj
  have hφ_comp : φ.comp (algebraMap L SeedField) = ι2.comp ι1 := by
    ext c
    change φ (algebraMap SeedPoly SeedField (MvPolynomial.C c)) = ι2 (ι1 c)
    rw [IsFractionRing.lift_algebraMap]
    simp [ψ, ψPoly, emb12, ι1, ι2]
  constructor
  · intro hu
    have h := hu.map (Polynomial.mapRingHom φ)
    rw [Polynomial.coe_mapRingHom, Polynomial.map_map, hφ_comp] at h
    exact hirr2.not_isUnit h
  · intro f g hfg
    have hmap := congrArg (Polynomial.map φ) hfg
    rw [Polynomial.map_map, hφ_comp, Polynomial.map_mul] at hmap
    rcases hirr2.isUnit_or_isUnit hmap with hf | hg
    · left
      rw [Polynomial.isUnit_iff] at hf ⊢
      obtain ⟨r, hr_u, hr_eq⟩ := hf
      have hf_deg : f.natDegree = 0 := by
        have h1 := congrArg Polynomial.natDegree hr_eq
        rw [Polynomial.natDegree_C, Polynomial.natDegree_map_eq_of_injective φ.injective] at h1
        exact h1.symm
      have hf_ne : f ≠ 0 := fun h0 => by
        rw [h0, Polynomial.map_zero] at hr_eq
        exact hr_u.ne_zero (Polynomial.C_injective (hr_eq.trans (map_zero _).symm))
      refine ⟨f.coeff 0, (by
        intro h0; apply hf_ne; rw [Polynomial.eq_C_of_natDegree_eq_zero hf_deg, h0, map_zero] : f.coeff 0 ≠ 0).isUnit,
        (Polynomial.eq_C_of_natDegree_eq_zero hf_deg).symm⟩
    · right
      rw [Polynomial.isUnit_iff] at hg ⊢
      obtain ⟨r, hr_u, hr_eq⟩ := hg
      have hg_deg : g.natDegree = 0 := by
        have h1 := congrArg Polynomial.natDegree hr_eq
        rw [Polynomial.natDegree_C, Polynomial.natDegree_map_eq_of_injective φ.injective] at h1
        exact h1.symm
      have hg_ne : g ≠ 0 := fun h0 => by
        rw [h0, Polynomial.map_zero] at hr_eq
        exact hr_u.ne_zero (Polynomial.C_injective (hr_eq.trans (map_zero _).symm))
      refine ⟨g.coeff 0, (by
        intro h0; apply hg_ne; rw [Polynomial.eq_C_of_natDegree_eq_zero hg_deg, h0, map_zero] : g.coeff 0 ≠ 0).isUnit,
        (Polynomial.eq_C_of_natDegree_eq_zero hg_deg).symm⟩

lemma prime_C_of_prime {p : Polynomial SeedField} (hp : Prime p) :
    Prime (MvPolynomial.C p : RawSource3) := by
  have hdvd_iff : ∀ X0 : RawSource3, MvPolynomial.C p ∣ X0 ↔ ∀ e, p ∣ X0.coeff e := by
    intro X0; constructor
    · rintro ⟨U, rfl⟩ e; rw [MvPolynomial.coeff_C_mul]; exact dvd_mul_right _ _
    · intro hcoeff
      refine ⟨∑ e ∈ X0.support, MvPolynomial.monomial e (hcoeff e).choose, ?_⟩
      apply MvPolynomial.ext; intro e
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
      split_ifs with he
      · exact (hcoeff e).choose_spec
      · push Not at he; rw [he, mul_zero]
  refine ⟨MvPolynomial.C_ne_zero.mpr hp.ne_zero, ?_, ?_⟩
  · intro hu
    obtain ⟨B, hB⟩ := hu.exists_right_inv
    have hc := congrArg (fun X0 : RawSource3 => X0.coeff 0) hB
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_one, ite_eq_left_iff.mpr (fun h => (h rfl).elim)] at hc
    exact hp.not_isUnit (IsUnit.of_mul_eq_one (B.coeff 0) hc)
  · intro A B hdvd
    by_contra hnot
    push Not at hnot
    obtain ⟨hA, hB⟩ := hnot
    rw [hdvd_iff] at hdvd hA hB
    push Not at hA hB
    let SA := A.support.filter fun e => ¬ p ∣ A.coeff e
    let SB := B.support.filter fun e => ¬ p ∣ B.coeff e
    have hSA_ne : SA.Nonempty := by
      obtain ⟨e, he⟩ := hA
      exact ⟨e, Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr (fun h0 => he (h0 ▸ dvd_zero p)), he⟩⟩
    have hSB_ne : SB.Nonempty := by
      obtain ⟨e, he⟩ := hB
      exact ⟨e, Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr (fun h0 => he (h0 ▸ dvd_zero p)), he⟩⟩
    let M : ℕ := (A.support ∪ B.support).sup (fun e => e 0 + e 1 + e 2 + e 3) + 1
    let key (e : Fin 4 →₀ ℕ) : ℕ := e 0 + M * (e 1 + M * (e 2 + M * e 3))
    have hkey_add (e₁ e₂ : Fin 4 →₀ ℕ) : key (e₁ + e₂) = key e₁ + key e₂ := by
      simp only [key, Finsupp.coe_add, Pi.add_apply]; ring
    have hkey_inj : ∀ e₁ ∈ A.support ∪ B.support, ∀ e₂ ∈ A.support ∪ B.support,
        key e₁ = key e₂ → e₁ = e₂ := by
      intro e₁ h₁ e₂ h₂ hEq
      have hb1 : e₁ 0 + e₁ 1 + e₁ 2 + e₁ 3 < M :=
        Nat.lt_succ_of_le (Finset.le_sup (f := fun e : Fin 4 →₀ ℕ => e 0 + e 1 + e 2 + e 3) h₁)
      have hb2 : e₂ 0 + e₂ 1 + e₂ 2 + e₂ 3 < M :=
        Nat.lt_succ_of_le (Finset.le_sup (f := fun e : Fin 4 →₀ ℕ => e 0 + e 1 + e 2 + e 3) h₂)
      have hMpos : 0 < M := by omega
      have hstep : ∀ a₁ a₂ r₁ r₂ : ℕ, a₁ < M → a₂ < M → a₁ + M * r₁ = a₂ + M * r₂ → a₁ = a₂ ∧ r₁ = r₂ := by
        intro a₁ a₂ r₁ r₂ ha1 ha2 heq
        have hmod := congrArg (· % M) heq
        rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha1,
          Nat.mod_eq_of_lt ha2] at hmod
        refine ⟨hmod, ?_⟩
        rw [hmod] at heq
        exact Nat.eq_of_mul_eq_mul_left hMpos (Nat.add_left_cancel heq)
      obtain ⟨h0, hr0⟩ := hstep _ _ _ _ (by omega) (by omega) hEq
      obtain ⟨h1, hr1⟩ := hstep _ _ _ _ (by omega) (by omega) hr0
      obtain ⟨h2, hr2⟩ := hstep _ _ _ _ (by omega) (by omega) hr1
      ext j; fin_cases j <;> assumption
    obtain ⟨eA, heA_mem, heA_min⟩ := Finset.exists_min_image SA key hSA_ne
    obtain ⟨eB, heB_mem, heB_min⟩ := Finset.exists_min_image SB key hSB_ne
    have hsum_dvd : p ∣ ∑ x ∈ Finset.antidiagonal (eA + eB), A.coeff x.1 * B.coeff x.2 := by
      rw [← MvPolynomial.coeff_mul]; exact hdvd (eA + eB)
    have hrest_dvd : p ∣ ∑ x ∈ (Finset.antidiagonal (eA + eB)).erase (eA, eB), A.coeff x.1 * B.coeff x.2 := by
      refine Finset.dvd_sum fun ⟨e₁, e₂⟩ hx => ?_
      have hne := Finset.ne_of_mem_erase hx
      have hadd := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase hx)
      by_cases h1 : e₁ ∈ SA
      · by_cases h2 : e₂ ∈ SB
        · exfalso
          have hk1 := heA_min e₁ h1
          have hk2 := heB_min e₂ h2
          have hksum : key e₁ + key e₂ = key eA + key eB := by
            rw [← hkey_add, ← hkey_add, hadd]
          have hke1 : key e₁ = key eA := by omega
          have hke2 : key e₂ = key eB := by omega
          have he1_eq : e₁ = eA := hkey_inj e₁ (Finset.mem_union_left _ (Finset.mem_filter.mp h1).1)
            eA (Finset.mem_union_left _ (Finset.mem_filter.mp heA_mem).1) hke1
          have he2_eq : e₂ = eB := hkey_inj e₂ (Finset.mem_union_right _ (Finset.mem_filter.mp h2).1)
            eB (Finset.mem_union_right _ (Finset.mem_filter.mp heB_mem).1) hke2
          exact hne (Prod.ext he1_eq he2_eq)
        · have hd2 : p ∣ B.coeff e₂ := by
            by_cases hs : e₂ ∈ B.support
            · by_contra hnd; exact h2 (Finset.mem_filter.mpr ⟨hs, hnd⟩)
            · rw [MvPolynomial.notMem_support_iff.mp hs]; exact dvd_zero p
          exact dvd_mul_of_dvd_right hd2 _
      · have hd1 : p ∣ A.coeff e₁ := by
          by_cases hs : e₁ ∈ A.support
          · by_contra hnd; exact h1 (Finset.mem_filter.mpr ⟨hs, hnd⟩)
          · rw [MvPolynomial.notMem_support_iff.mp hs]; exact dvd_zero p
        exact dvd_mul_of_dvd_left hd1 _
    rw [← Finset.add_sum_erase (Finset.antidiagonal (eA + eB))
      (fun x => A.coeff x.1 * B.coeff x.2)
      (Finset.mem_antidiagonal.mpr rfl : (eA, eB) ∈ Finset.antidiagonal (eA + eB))] at hsum_dvd
    have hprod_dvd : p ∣ A.coeff eA * B.coeff eB := (dvd_add_left hrest_dvd).mp hsum_dvd
    rcases hp.dvd_or_dvd hprod_dvd with h | h
    · exact (Finset.mem_filter.mp heA_mem).2 h
    · exact (Finset.mem_filter.mp heB_mem).2 h

/-- Exact maximal monic pole-divisor factorization `M * Q = (Dpole.block i) ^ Lpole` for a static
Order-3 factor `R` along pole block `i`. Handles arbitrary non-squarefree `Dpole.block i`. -/
structure PoleFactor3 {h : ℕ} (Dpole : PoleData h) (Crt : CRTLift Dpole)
    (i : Fin 2) (Lpole : ℕ) (R : JetPolys3 L) where
  M : Polynomial L
  Q : Polynomial L
  M_monic : M.Monic
  Q_monic : Q.Monic
  mul_eq : M * Q = (Dpole.block i) ^ Lpole
  dvd_R : MvPolynomial.C (M.map (algebraMap L SeedField)) ∣
    forward3Gen (Dpole.block i) (singleLift i Crt) (liftJet3 R)
  dvd_quot : ∀ P : Source3,
    validAt3 (Dpole.block i) (singleLift i Crt) Lpole (liftJet3 R * P) →
    MvPolynomial.C (Q.map (algebraMap L SeedField)) ∣
      forward3Gen (Dpole.block i) (singleLift i Crt) P

lemma PoleFactor3.natDegree_add {h Lpole : ℕ} {Dpole : PoleData h} {Crt : CRTLift Dpole}
    {i : Fin 2} {R : JetPolys3 L} (pf : PoleFactor3 Dpole Crt i Lpole R) :
    pf.M.natDegree + pf.Q.natDegree = Lpole * h := by
  have h1 := congrArg Polynomial.natDegree pf.mul_eq
  rw [Polynomial.natDegree_mul pf.M_monic.ne_zero pf.Q_monic.ne_zero,
    Polynomial.natDegree_pow, Dpole.degree i] at h1
  exact h1

/-- Existence of a maximal monic pole factorization `PoleFactor3` for any `R : JetPolys3 L`. -/
theorem exists_poleFactor3 {h : ℕ} (Dpole : PoleData h) (Crt : CRTLift Dpole)
    (i : Fin 2) (Lpole : ℕ) (R : JetPolys3 L) :
    Nonempty (PoleFactor3 Dpole Crt i Lpole R) := by
  set H := Dpole.block i
  let inc : L →+* SeedField := algebraMap L SeedField
  set R_fwd : RawSource3 := forward3Gen H (singleLift i Crt) (liftJet3 R)
  let P_deg (d : ℕ) : Prop :=
    ∃ M : Polynomial L, M.Monic ∧ M ∣ H ^ Lpole ∧ M.natDegree = d ∧
      MvPolynomial.C (M.map inc) ∣ R_fwd
  have hP0 : P_deg 0 := ⟨1, Polynomial.monic_one, one_dvd _, Polynomial.natDegree_one, by simp⟩
  let d_max := Nat.findGreatest P_deg (Lpole * h)
  have hd_max : P_deg d_max := Nat.findGreatest_spec (Nat.zero_le _) hP0
  obtain ⟨M, hM_monic, hM_dvd, hM_deg, hM_dvdR⟩ := hd_max
  obtain ⟨Q, hMQ⟩ := hM_dvd
  have hHpow_monic : (H ^ Lpole).Monic := (Dpole.monic i).pow Lpole
  have hQ_monic : Q.Monic := by
    have hlc := congrArg Polynomial.leadingCoeff hMQ
    rw [Polynomial.leadingCoeff_mul, hM_monic.leadingCoeff, one_mul, hHpow_monic.leadingCoeff] at hlc
    exact hlc.symm
  obtain ⟨R', hR'⟩ := hM_dvdR
  have hno_irred : ∀ q : Polynomial L, Irreducible q → q ∣ Q →
      ¬ (MvPolynomial.C (q.map inc) ∣ R') := by
    intro q hq hqQ hqR'
    let qm : Polynomial L := Polynomial.C q.leadingCoeff⁻¹ * q
    have hlc_ne : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq.ne_zero
    have hinv_C : Polynomial.C q.leadingCoeff⁻¹ * Polynomial.C q.leadingCoeff = (1 : Polynomial L) := by
      rw [← map_mul, inv_mul_cancel₀ hlc_ne, map_one]
    have hqm_monic : qm.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
      exact inv_mul_cancel₀ hlc_ne
    have hqm_pos : 0 < qm.natDegree := by
      by_contra h0
      have h1 : qm = 1 := Polynomial.eq_one_of_monic_natDegree_zero hqm_monic (by omega)
      have hunit : IsUnit q := by
        have hq_eq : q = Polynomial.C q.leadingCoeff * qm := by
          dsimp only [qm]; linear_combination -q * hinv_C
        rw [hq_eq, h1, mul_one]; exact Polynomial.isUnit_C.mpr hlc_ne.isUnit
      exact hq.not_isUnit hunit
    have hqm_dvd : qm ∣ Q := by
      obtain ⟨t, ht⟩ := hqQ
      exact ⟨Polynomial.C q.leadingCoeff * t, by dsimp only [qm]; linear_combination ht - q * t * hinv_C⟩
    have hMq_dvd : M * qm ∣ H ^ Lpole := by rw [hMQ]; exact mul_dvd_mul_left M hqm_dvd
    have hMq_monic : (M * qm).Monic := hM_monic.mul hqm_monic
    have hMq_deg : (M * qm).natDegree = d_max + qm.natDegree := by
      rw [Polynomial.natDegree_mul hM_monic.ne_zero hqm_monic.ne_zero, hM_deg]
    have hMq_le : (M * qm).natDegree ≤ Lpole * h := by
      have h1 := Polynomial.natDegree_le_of_dvd hMq_dvd hHpow_monic.ne_zero
      rwa [Polynomial.natDegree_pow, Dpole.degree i] at h1
    have hMq_dvdR : MvPolynomial.C ((M * qm).map inc) ∣ R_fwd := by
      rw [Polynomial.map_mul, map_mul, hR']
      apply mul_dvd_mul_left
      obtain ⟨U, hU⟩ := hqR'
      refine ⟨MvPolynomial.C (Polynomial.C (inc q.leadingCoeff)) * U, ?_⟩
      dsimp only [qm]
      rw [Polynomial.map_mul, Polynomial.map_C, map_mul, hU]
      have hinv : MvPolynomial.C (Polynomial.C (inc q.leadingCoeff⁻¹)) *
          MvPolynomial.C (Polynomial.C (inc q.leadingCoeff)) = (1 : RawSource3) := by
        rw [← map_mul, ← map_mul, ← map_mul, inv_mul_cancel₀ hlc_ne, map_one, map_one, map_one]
      linear_combination -(MvPolynomial.C (q.map inc) * U) * hinv
    have hle_max := Nat.le_findGreatest (P := P_deg) (by omega : d_max + qm.natDegree ≤ Lpole * h)
      ⟨M * qm, hMq_monic, hMq_dvd, hMq_deg, hMq_dvdR⟩
    omega
  have hcancel : ∀ n (Q0 : Polynomial L), Q0.Monic → Q0.natDegree = n → Q0 ∣ Q →
      ∀ P_fwd : RawSource3, MvPolynomial.C (Q0.map inc) ∣ R' * P_fwd →
      MvPolynomial.C (Q0.map inc) ∣ P_fwd := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro Q0 hQ0_m hQ0_deg hQ0_dvd P_fwd hdvd
      by_cases h0 : n = 0
      · have h1 : Q0 = 1 := Polynomial.eq_one_of_monic_natDegree_zero hQ0_m (hQ0_deg.trans h0)
        rw [h1, Polynomial.map_one, map_one]; exact one_dvd _
      · have hnu : ¬ IsUnit Q0 := by
          intro hu; obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp hu
          have := congrArg Polynomial.natDegree hc; rw [Polynomial.natDegree_C] at this; omega
        obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hQ0_m.ne_zero
        let qm : Polynomial L := Polynomial.C q.leadingCoeff⁻¹ * q
        have hlc_ne : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_irr.ne_zero
        have hinv_C : Polynomial.C q.leadingCoeff⁻¹ * Polynomial.C q.leadingCoeff = (1 : Polynomial L) := by
          rw [← map_mul, inv_mul_cancel₀ hlc_ne, map_one]
        have hqm_monic : qm.Monic := by
          rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
          exact inv_mul_cancel₀ hlc_ne
        have hqm_irr : Irreducible qm :=
          (associated_unit_mul_left q (Polynomial.C q.leadingCoeff⁻¹)
            (Polynomial.isUnit_C.mpr (inv_ne_zero hlc_ne).isUnit)).symm.irreducible hq_irr
        have hqm_dvd : qm ∣ Q0 := by
          obtain ⟨t, ht⟩ := hq_dvd
          exact ⟨Polynomial.C q.leadingCoeff * t, by dsimp only [qm]; linear_combination ht - q * t * hinv_C⟩
        obtain ⟨Q1, hQ1_eq⟩ := hqm_dvd
        have hQ1_monic : Q1.Monic := by
          have hlc := congrArg Polynomial.leadingCoeff hQ1_eq
          rw [Polynomial.leadingCoeff_mul, hqm_monic.leadingCoeff, one_mul, hQ0_m.leadingCoeff] at hlc
          exact hlc.symm
        have hqm_pos : 0 < qm.natDegree := by
          by_contra hlt
          exact hqm_irr.not_isUnit ((Polynomial.eq_one_of_monic_natDegree_zero hqm_monic (by omega)) ▸ isUnit_one)
        have hQ1_deg_lt : Q1.natDegree < n := by
          have hdeg := congrArg Polynomial.natDegree hQ1_eq
          rw [Polynomial.natDegree_mul hqm_monic.ne_zero hQ1_monic.ne_zero, hQ0_deg] at hdeg; omega
        have hqm_prime : Prime (MvPolynomial.C (qm.map inc) : RawSource3) :=
          prime_C_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp
            (irreducible_map_seedField hqm_irr))
        have hqm_dvd_prod : MvPolynomial.C (qm.map inc) ∣ R' * P_fwd :=
          dvd_trans ⟨MvPolynomial.C (Q1.map inc), by rw [hQ1_eq, Polynomial.map_mul, map_mul]⟩ hdvd
        have hqm_not_R' : ¬ (MvPolynomial.C (qm.map inc) ∣ R') :=
          hno_irred qm hqm_irr (dvd_trans ⟨Q1, hQ1_eq⟩ hQ0_dvd)
        have hqm_dvd_P : MvPolynomial.C (qm.map inc) ∣ P_fwd :=
          (hqm_prime.dvd_or_dvd hqm_dvd_prod).resolve_left hqm_not_R'
        obtain ⟨P1, hP1⟩ := hqm_dvd_P
        have hQ1_dvd_prod : MvPolynomial.C (Q1.map inc) ∣ R' * P1 := by
          obtain ⟨W0, hW0⟩ := hdvd
          rw [hQ1_eq, Polynomial.map_mul, map_mul, hP1] at hW0
          have hqm_ne : (MvPolynomial.C (qm.map inc) : RawSource3) ≠ 0 :=
            MvPolynomial.C_ne_zero.mpr (hqm_monic.map inc).ne_zero
          refine ⟨W0, ?_⟩
          apply mul_left_cancel₀ hqm_ne
          calc MvPolynomial.C (qm.map inc) * (R' * P1)
              = R' * (MvPolynomial.C (qm.map inc) * P1) := mul_left_comm _ _ _
            _ = MvPolynomial.C (qm.map inc) * MvPolynomial.C (Q1.map inc) * W0 := hW0
            _ = MvPolynomial.C (qm.map inc) * (MvPolynomial.C (Q1.map inc) * W0) := mul_assoc _ _ _
        have hQ1_dvd_P1 : MvPolynomial.C (Q1.map inc) ∣ P1 :=
          ih Q1.natDegree hQ1_deg_lt Q1 hQ1_monic rfl (dvd_trans ⟨qm, by rw [mul_comm, ← hQ1_eq]⟩ hQ0_dvd)
            P1 hQ1_dvd_prod
        rw [hQ1_eq, Polynomial.map_mul, map_mul, hP1]
        exact mul_dvd_mul_left _ hQ1_dvd_P1
  refine ⟨⟨M, Q, hM_monic, hQ_monic, hMQ.symm, ⟨R', hR'⟩, ?_⟩⟩
  intro P hval
  unfold validAt3 at hval
  rw [map_mul] at hval
  change MvPolynomial.C ((H.map inc) ^ Lpole) ∣ R_fwd * forward3Gen H (singleLift i Crt) P at hval
  rw [hR', ← Polynomial.map_pow, hMQ, Polynomial.map_mul, map_mul] at hval
  have hM_ne : (MvPolynomial.C (M.map inc) : RawSource3) ≠ 0 :=
    MvPolynomial.C_ne_zero.mpr (hM_monic.map inc).ne_zero
  have hQ_dvd_prod : MvPolynomial.C (Q.map inc) ∣ R' * forward3Gen H (singleLift i Crt) P := by
    obtain ⟨W0, hW0⟩ := hval
    refine ⟨W0, ?_⟩
    apply mul_left_cancel₀ hM_ne
    calc MvPolynomial.C (M.map inc) * (R' * forward3Gen H (singleLift i Crt) P)
        = (MvPolynomial.C (M.map inc) * R') * forward3Gen H (singleLift i Crt) P := (mul_assoc _ _ _).symm
      _ = MvPolynomial.C (M.map inc) * MvPolynomial.C (Q.map inc) * W0 := hW0
      _ = MvPolynomial.C (M.map inc) * (MvPolynomial.C (Q.map inc) * W0) := mul_assoc _ _ _
  exact hcancel Q.natDegree Q hQ_monic rfl dvd_rfl _ hQ_dvd_prod

/-! #### Unified Monic Pole Specialization, `shifted_pole3_of_monic`, and `dR/dW` Credit -/

lemma map_forward3Raw {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (H l : Polynomial R) (P : MvPolynomial (Fin 4) (Polynomial R)) :
    MvPolynomial.map (Polynomial.mapRingHom φ) (forward3Raw H l P) =
      forward3Raw (H.map φ) (l.map φ) (MvPolynomial.map (Polynomial.mapRingHom φ) P) := by
  have hhom : (MvPolynomial.map (Polynomial.mapRingHom φ)).comp (forward3Raw H l).toRingHom =
      (forward3Raw (H.map φ) (l.map φ)).toRingHom.comp (MvPolynomial.map (Polynomial.mapRingHom φ)) := by
    apply MvPolynomial.ringHom_ext
    · intro p
      rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.map_C]
      have h1 : (forward3Raw H l).toRingHom (MvPolynomial.C p) = MvPolynomial.C p := by
        change forward3Raw H l (MvPolynomial.C p) = _; unfold forward3Raw; rw [MvPolynomial.aeval_C]; rfl
      have h2 : (forward3Raw (H.map φ) (l.map φ)).toRingHom (MvPolynomial.C ((Polynomial.mapRingHom φ) p)) =
          MvPolynomial.C ((Polynomial.mapRingHom φ) p) := by
        change forward3Raw _ _ (MvPolynomial.C _) = _; unfold forward3Raw; rw [MvPolynomial.aeval_C]; rfl
      rw [h1, h2, MvPolynomial.map_C]
    · intro j
      rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.map_X]
      change MvPolynomial.map (Polynomial.mapRingHom φ) (forward3Raw H l (MvPolynomial.X j)) =
        forward3Raw (H.map φ) (l.map φ) (MvPolynomial.X j)
      fin_cases j
      · change MvPolynomial.map (Polynomial.mapRingHom φ) (forward3Raw H l (MvPolynomial.X 0)) =
          forward3Raw (H.map φ) (l.map φ) (MvPolynomial.X 0)
        have h1 : forward3Raw H l (MvPolynomial.X 0) = MvPolynomial.C H * MvPolynomial.X 0 + MvPolynomial.C l := by
          unfold forward3Raw; rw [MvPolynomial.aeval_X]; rfl
        have h2 : forward3Raw (H.map φ) (l.map φ) (MvPolynomial.X 0) =
            MvPolynomial.C (H.map φ) * MvPolynomial.X 0 + MvPolynomial.C (l.map φ) := by
          unfold forward3Raw; rw [MvPolynomial.aeval_X]; rfl
        rw [h1, h2, map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_C, MvPolynomial.map_X,
          Polynomial.coe_mapRingHom]
      · change MvPolynomial.map (Polynomial.mapRingHom φ) (forward3Raw H l (MvPolynomial.X 1)) =
          forward3Raw (H.map φ) (l.map φ) (MvPolynomial.X 1)
        have h1 : forward3Raw H l (MvPolynomial.X 1) =
            MvPolynomial.C H * MvPolynomial.X 1 + MvPolynomial.C H.derivative * MvPolynomial.X 0 +
              MvPolynomial.C l.derivative := by
          unfold forward3Raw; rw [MvPolynomial.aeval_X]; rfl
        have h2 : forward3Raw (H.map φ) (l.map φ) (MvPolynomial.X 1) =
            MvPolynomial.C (H.map φ) * MvPolynomial.X 1 + MvPolynomial.C (H.map φ).derivative * MvPolynomial.X 0 +
              MvPolynomial.C (l.map φ).derivative := by
          unfold forward3Raw; rw [MvPolynomial.aeval_X]; rfl
        rw [h1, h2, map_add, map_add, map_mul, map_mul, MvPolynomial.map_C, MvPolynomial.map_C,
          MvPolynomial.map_C, MvPolynomial.map_X, MvPolynomial.map_X, Polynomial.coe_mapRingHom,
          Polynomial.derivative_map, Polynomial.derivative_map]
      · change MvPolynomial.map (Polynomial.mapRingHom φ) (forward3Raw H l (MvPolynomial.X 2)) =
          forward3Raw (H.map φ) (l.map φ) (MvPolynomial.X 2)
        have h1 : forward3Raw H l (MvPolynomial.X 2) =
            MvPolynomial.C H * MvPolynomial.X 2 + MvPolynomial.C H.derivative * MvPolynomial.X 1 +
              MvPolynomial.C (hasse2 H) * MvPolynomial.X 0 + MvPolynomial.C (hasse2 l) := by
          unfold forward3Raw; rw [MvPolynomial.aeval_X]; rfl
        have h2 : forward3Raw (H.map φ) (l.map φ) (MvPolynomial.X 2) =
            MvPolynomial.C (H.map φ) * MvPolynomial.X 2 + MvPolynomial.C (H.map φ).derivative * MvPolynomial.X 1 +
              MvPolynomial.C (hasse2 (H.map φ)) * MvPolynomial.X 0 + MvPolynomial.C (hasse2 (l.map φ)) := by
          unfold forward3Raw; rw [MvPolynomial.aeval_X]; rfl
        rw [h1, h2, map_add, map_add, map_add, map_mul, map_mul, map_mul, MvPolynomial.map_C,
          MvPolynomial.map_C, MvPolynomial.map_C, MvPolynomial.map_C, MvPolynomial.map_X,
          MvPolynomial.map_X, MvPolynomial.map_X, Polynomial.coe_mapRingHom,
          Polynomial.derivative_map, hasse2_map, hasse2_map]
      · change MvPolynomial.map (Polynomial.mapRingHom φ) (forward3Raw H l (MvPolynomial.X 3)) =
          forward3Raw (H.map φ) (l.map φ) (MvPolynomial.X 3)
        have h1 : forward3Raw H l (MvPolynomial.X 3) =
            MvPolynomial.C H * MvPolynomial.X 3 + MvPolynomial.C H.derivative * MvPolynomial.X 2 +
              MvPolynomial.C (hasse2 H) * MvPolynomial.X 1 + MvPolynomial.C (hasse3 H) * MvPolynomial.X 0 +
              MvPolynomial.C (hasse3 l) := by
          unfold forward3Raw; rw [MvPolynomial.aeval_X]; rfl
        have h2 : forward3Raw (H.map φ) (l.map φ) (MvPolynomial.X 3) =
            MvPolynomial.C (H.map φ) * MvPolynomial.X 3 + MvPolynomial.C (H.map φ).derivative * MvPolynomial.X 2 +
              MvPolynomial.C (hasse2 (H.map φ)) * MvPolynomial.X 1 + MvPolynomial.C (hasse3 (H.map φ)) * MvPolynomial.X 0 +
              MvPolynomial.C (hasse3 (l.map φ)) := by
          unfold forward3Raw; rw [MvPolynomial.aeval_X]; rfl
        rw [h1, h2, map_add, map_add, map_add, map_add, map_mul, map_mul, map_mul, map_mul,
          MvPolynomial.map_C, MvPolynomial.map_C, MvPolynomial.map_C, MvPolynomial.map_C,
          MvPolynomial.map_C, MvPolynomial.map_X, MvPolynomial.map_X, MvPolynomial.map_X,
          MvPolynomial.map_X, Polynomial.coe_mapRingHom, Polynomial.derivative_map,
          hasse2_map, hasse3_map, hasse3_map]
  exact RingHom.congr_fun hhom P

lemma forward3Gen_eq_forward3Raw (H : Polynomial L) (lift : Polynomial SeedField) (P : Source3) :
    forward3Gen H lift P =
      forward3Raw (H.map (algebraMap L SeedField)) lift
        (MvPolynomial.map (Polynomial.mapRingHom (algebraMap SeedPoly SeedField)) P) := by
  have hhom : (forward3Gen H lift).toRingHom =
      (forward3Raw (H.map (algebraMap L SeedField)) lift).toRingHom.comp
        (MvPolynomial.map (Polynomial.mapRingHom (algebraMap SeedPoly SeedField))) := by
    apply MvPolynomial.ringHom_ext
    · intro p
      rw [RingHom.comp_apply, MvPolynomial.map_C]
      have h1 : (forward3Gen H lift).toRingHom (MvPolynomial.C p) =
          MvPolynomial.C (p.map (algebraMap SeedPoly SeedField)) := by
        change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C p) = _; rw [MvPolynomial.eval₂Hom_C]; rfl
      have h2 : (forward3Raw (H.map (algebraMap L SeedField)) lift).toRingHom
          (MvPolynomial.C ((Polynomial.mapRingHom (algebraMap SeedPoly SeedField)) p)) =
          MvPolynomial.C (p.map (algebraMap SeedPoly SeedField)) := by
        change forward3Raw _ _ (MvPolynomial.C _) = _; unfold forward3Raw; rw [MvPolynomial.aeval_C]; rfl
      rw [h1, h2]
    · intro j
      rw [RingHom.comp_apply, MvPolynomial.map_X]
      change forward3Gen H lift (MvPolynomial.X j) =
        forward3Raw (H.map (algebraMap L SeedField)) lift (MvPolynomial.X j)
      fin_cases j
      · change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0) = _; rw [MvPolynomial.eval₂Hom_X']
        unfold forward3Raw; rw [MvPolynomial.aeval_X]; rfl
      · change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1) = _; rw [MvPolynomial.eval₂Hom_X']
        unfold forward3Raw; rw [MvPolynomial.aeval_X]; rfl
      · change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 2) = _; rw [MvPolynomial.eval₂Hom_X']
        unfold forward3Raw; rw [MvPolynomial.aeval_X]; rfl
      · change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 3) = _; rw [MvPolynomial.eval₂Hom_X']
        unfold forward3Raw; rw [MvPolynomial.aeval_X]; rfl
  exact RingHom.congr_fun hhom P

/-- Unified specialization of `C (G.map inc) ∣ forward3Gen (D.block i) (singleLift i Crt) P` to
ANY field `F'` along `ι : L →+* F'` and `evF : SeedPoly →+* F'` avoiding `Crt.denominator i`. -/
lemma specialize_pole_field {F' : Type*} [Field F'] {h : ℕ} {D : PoleData h} (Crt : CRTLift D)
    (i : Fin 2) {G : Polynomial L} (hG_monic : G.Monic)
    (ι : L →+* F') (evF : SeedPoly →+* F') (hcomp : evF.comp MvPolynomial.C = ι)
    (hden : (Crt.denominator i).eval₂ ι (evF (MvPolynomial.X i)) ≠ 0)
    {P : Source3}
    (hP : MvPolynomial.C (G.map (algebraMap L SeedField)) ∣
      forward3Gen (D.block i) (singleLift i Crt) P) :
    let liftF : Polynomial F' :=
      ((Crt.denominator i).eval₂ ι (evF (MvPolynomial.X i)))⁻¹ •
        (Crt.numerator i).map (Polynomial.eval₂RingHom ι (evF (MvPolynomial.X i)))
    MvPolynomial.C (G.map ι) ∣
      forward3Raw ((D.block i).map ι) liftF (MvPolynomial.map (Polynomial.mapRingHom evF) P) := by
  intro liftF
  let Rz : Subring SeedField :=
    { carrier := {x | ∃ a b : SeedPoly, evF b ≠ 0 ∧
        x = algebraMap SeedPoly SeedField a / algebraMap SeedPoly SeedField b}
      one_mem' := ⟨1, 1, by simp, by simp⟩
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
        refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, by rw [map_mul]; exact mul_ne_zero hb₁ hb₂, ?_⟩
        have hb₁' : algebraMap SeedPoly SeedField b₁ ≠ 0 := fun h =>
          hb₁ (by have := IsFractionRing.injective SeedPoly SeedField (h.trans (map_zero _).symm); simp [this])
        have hb₂' : algebraMap SeedPoly SeedField b₂ ≠ 0 := fun h =>
          hb₂ (by have := IsFractionRing.injective SeedPoly SeedField (h.trans (map_zero _).symm); simp [this])
        rw [map_add, map_mul, map_mul, map_mul]; field_simp [hb₁', hb₂']
      mul_mem' := by
        rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
        refine ⟨a₁ * a₂, b₁ * b₂, by rw [map_mul]; exact mul_ne_zero hb₁ hb₂, ?_⟩
        rw [map_mul, map_mul]; ring
      neg_mem' := by
        rintro _ ⟨a, b, hb, rfl⟩
        exact ⟨-a, b, hb, by rw [map_neg, neg_div]⟩ }
  have hspec_wd : ∀ a₁ b₁ a₂ b₂ : SeedPoly, evF b₁ ≠ 0 → evF b₂ ≠ 0 →
      algebraMap SeedPoly SeedField a₁ / algebraMap SeedPoly SeedField b₁ =
        algebraMap SeedPoly SeedField a₂ / algebraMap SeedPoly SeedField b₂ →
      evF a₁ / evF b₁ = evF a₂ / evF b₂ := by
    intro a₁ b₁ a₂ b₂ hb₁ hb₂ heq
    have hb₁' : algebraMap SeedPoly SeedField b₁ ≠ 0 := fun h =>
      hb₁ (by have := IsFractionRing.injective SeedPoly SeedField (h.trans (map_zero _).symm); simp [this])
    have hb₂' : algebraMap SeedPoly SeedField b₂ ≠ 0 := fun h =>
      hb₂ (by have := IsFractionRing.injective SeedPoly SeedField (h.trans (map_zero _).symm); simp [this])
    have hmul : algebraMap SeedPoly SeedField (a₁ * b₂) = algebraMap SeedPoly SeedField (a₂ * b₁) := by
      rw [map_mul, map_mul]; exact (div_eq_div_iff hb₁' hb₂').mp heq
    have hpoly : a₁ * b₂ = a₂ * b₁ := IsFractionRing.injective SeedPoly SeedField hmul
    have hev : evF a₁ * evF b₂ = evF a₂ * evF b₁ := by
      simpa [map_mul] using congrArg evF hpoly
    exact (div_eq_div_iff hb₁ hb₂).mpr hev
  let specF : Rz →+* F' :=
    { toFun := fun x => evF x.2.choose / evF x.2.choose_spec.choose
      map_one' := by
        have h := hspec_wd _ _ 1 1 (one_mem Rz).choose_spec.choose_spec.1 (by simp)
          ((one_mem Rz).choose_spec.choose_spec.2.symm.trans (by simp))
        simpa using h
      map_mul' := fun x y => by
        have h := hspec_wd _ _ (x.2.choose * y.2.choose)
          (x.2.choose_spec.choose * y.2.choose_spec.choose)
          (mul_mem x.2 y.2).choose_spec.choose_spec.1
          (by rw [map_mul]; exact mul_ne_zero x.2.choose_spec.choose_spec.1 y.2.choose_spec.choose_spec.1)
          ((mul_mem x.2 y.2).choose_spec.choose_spec.2.symm.trans (by
            have hx := x.2.choose_spec.choose_spec.2
            have hy := y.2.choose_spec.choose_spec.2
            calc (x : SeedField) * (y : SeedField)
                = (algebraMap SeedPoly SeedField x.2.choose / algebraMap SeedPoly SeedField x.2.choose_spec.choose) *
                  (algebraMap SeedPoly SeedField y.2.choose / algebraMap SeedPoly SeedField y.2.choose_spec.choose) :=
                    congrArg₂ (· * ·) hx hy
              _ = _ := by rw [map_mul, map_mul]; ring))
        simpa [map_mul, div_mul_div_comm] using h
      map_zero' := by
        have h := hspec_wd _ _ 0 1 (zero_mem Rz).choose_spec.choose_spec.1 (by simp)
          ((zero_mem Rz).choose_spec.choose_spec.2.symm.trans (by simp))
        simpa using h
      map_add' := fun x y => by
        have hb₁ := x.2.choose_spec.choose_spec.1
        have hb₂ := y.2.choose_spec.choose_spec.1
        have hb₁' : algebraMap SeedPoly SeedField x.2.choose_spec.choose ≠ 0 := fun h =>
          hb₁ (by have := IsFractionRing.injective SeedPoly SeedField (h.trans (map_zero _).symm); simp [this])
        have hb₂' : algebraMap SeedPoly SeedField y.2.choose_spec.choose ≠ 0 := fun h =>
          hb₂ (by have := IsFractionRing.injective SeedPoly SeedField (h.trans (map_zero _).symm); simp [this])
        have h := hspec_wd _ _
          (x.2.choose * y.2.choose_spec.choose + y.2.choose * x.2.choose_spec.choose)
          (x.2.choose_spec.choose * y.2.choose_spec.choose)
          (add_mem x.2 y.2).choose_spec.choose_spec.1
          (by rw [map_mul]; exact mul_ne_zero hb₁ hb₂)
          ((add_mem x.2 y.2).choose_spec.choose_spec.2.symm.trans (by
            have hx := x.2.choose_spec.choose_spec.2
            have hy := y.2.choose_spec.choose_spec.2
            calc (x : SeedField) + (y : SeedField)
                = (algebraMap SeedPoly SeedField x.2.choose / algebraMap SeedPoly SeedField x.2.choose_spec.choose) +
                  (algebraMap SeedPoly SeedField y.2.choose / algebraMap SeedPoly SeedField y.2.choose_spec.choose) :=
                    congrArg₂ (· + ·) hx hy
              _ = _ := by rw [map_add, map_mul, map_mul, map_mul]; field_simp [hb₁', hb₂']))
        rw [h, map_add, map_mul, map_mul, map_mul]; field_simp [hb₁, hb₂] }
  let toRzSeed : SeedPoly →+* Rz :=
    { toFun := fun a => ⟨algebraMap SeedPoly SeedField a, ⟨a, 1, by simp, by simp⟩⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := fun _ _ => by apply Subtype.ext; simp
      map_zero' := by apply Subtype.ext; simp
      map_add' := fun _ _ => by apply Subtype.ext; simp }
  let toRzL : L →+* Rz := toRzSeed.comp MvPolynomial.C
  have hspec_alg (a : SeedPoly) : specF (toRzSeed a) = evF a := by
    have h := hspec_wd _ _ a 1 (toRzSeed a).2.choose_spec.choose_spec.1 (by simp)
      ((toRzSeed a).2.choose_spec.choose_spec.2.symm.trans (by simp [toRzSeed]))
    change evF _ / evF _ = evF a; simpa using h
  have hspec_L (c : L) : specF (toRzL c) = ι c := by
    change specF (toRzSeed (MvPolynomial.C c)) = ι c
    rw [hspec_alg, ← RingHom.comp_apply evF MvPolynomial.C c, hcomp]
  have hden_mem : (seedInField i (Crt.denominator i))⁻¹ ∈ Rz := by
    refine ⟨1, (Crt.denominator i).eval₂ MvPolynomial.C (MvPolynomial.X i), ?_, ?_⟩
    · rw [Polynomial.hom_eval₂, hcomp]; exact hden
    · rw [map_one, one_div]; congr 1
      rw [seedInField, Polynomial.aeval_def, Polynomial.hom_eval₂]
      have hc : (algebraMap SeedPoly SeedField).comp MvPolynomial.C = algebraMap L SeedField := by
        ext c; exact (IsScalarTower.algebraMap_apply L SeedPoly SeedField c).symm
      rw [hc]
  let HRz : Polynomial Rz := (D.block i).map toRzL
  let GRz : Polynomial Rz := G.map toRzL
  let liftRz : Polynomial Rz :=
    (⟨(seedInField i (Crt.denominator i))⁻¹, hden_mem⟩ : Rz) •
      (Crt.numerator i).map (Polynomial.eval₂RingHom toRzL (toRzSeed (MvPolynomial.X i)))
  have hHRz_map : HRz.map Rz.subtype = (D.block i).map (algebraMap L SeedField) := by
    rw [Polynomial.map_map]; apply congrArg (fun φ : L →+* SeedField => (D.block i).map φ)
    ext c; exact (IsScalarTower.algebraMap_apply L SeedPoly SeedField c).symm
  have hGRz_map : GRz.map Rz.subtype = G.map (algebraMap L SeedField) := by
    rw [Polynomial.map_map]; apply congrArg (fun φ : L →+* SeedField => G.map φ)
    ext c; exact (IsScalarTower.algebraMap_apply L SeedPoly SeedField c).symm
  have hHRz_spec : HRz.map specF = (D.block i).map ι := by
    rw [Polynomial.map_map]; exact congrArg (fun φ : L →+* F' => (D.block i).map φ) (RingHom.ext hspec_L)
  have hGRz_spec : GRz.map specF = G.map ι := by
    rw [Polynomial.map_map]; exact congrArg (fun φ : L →+* F' => G.map φ) (RingHom.ext hspec_L)
  have hliftRz_map : liftRz.map Rz.subtype = singleLift i Crt := by
    simp only [liftRz, singleLift, Polynomial.map_smul, Polynomial.map_map]; congr 1
    exact congrArg (fun φ : Polynomial L →+* SeedField => (Crt.numerator i).map φ) (RingHom.ext fun f => by
      change Rz.subtype (f.eval₂ toRzL (toRzSeed (MvPolynomial.X i))) = seedInField i f
      rw [Polynomial.hom_eval₂, seedInField, Polynomial.aeval_def]; rfl)
  have hliftRz_spec : liftRz.map specF = liftF := by
    simp only [liftRz, liftF, Polynomial.map_smul, Polynomial.map_map]; congr 1
    · have hsf : seedInField i (Crt.denominator i) =
          algebraMap SeedPoly SeedField ((Crt.denominator i).eval₂ MvPolynomial.C (MvPolynomial.X i)) := by
        rw [seedInField, Polynomial.aeval_def, Polynomial.hom_eval₂]
        have hc : (algebraMap SeedPoly SeedField).comp MvPolynomial.C = algebraMap L SeedField := by
          ext c; exact (IsScalarTower.algebraMap_apply L SeedPoly SeedField c).symm
        rw [hc]
      have hev : evF ((Crt.denominator i).eval₂ MvPolynomial.C (MvPolynomial.X i)) =
          (Crt.denominator i).eval₂ ι (evF (MvPolynomial.X i)) := by
        rw [Polynomial.hom_eval₂, hcomp]
      have h1 := hspec_wd _ _ 1 ((Crt.denominator i).eval₂ MvPolynomial.C (MvPolynomial.X i))
        hden_mem.choose_spec.choose_spec.1 (by rw [hev]; exact hden)
        (hden_mem.choose_spec.choose_spec.2.symm.trans (by rw [hsf, map_one, one_div]))
      change evF _ / evF _ = _; simpa [hev] using h1
    · exact congrArg (fun φ : Polynomial L →+* F' => (Crt.numerator i).map φ) (RingHom.ext fun f => by
        change specF (f.eval₂ toRzL (toRzSeed (MvPolynomial.X i))) = f.eval₂ ι (evF (MvPolynomial.X i))
        rw [Polynomial.hom_eval₂, show specF.comp toRzL = ι from RingHom.ext hspec_L, hspec_alg])
  let PRz : MvPolynomial (Fin 4) (Polynomial Rz) :=
    forward3Raw HRz liftRz (MvPolynomial.map (Polynomial.mapRingHom toRzSeed) P)
  have hPRz_map : MvPolynomial.map (Polynomial.mapRingHom Rz.subtype) PRz =
      forward3Gen (D.block i) (singleLift i Crt) P := by
    dsimp only [PRz]
    rw [map_forward3Raw, hHRz_map, hliftRz_map, MvPolynomial.map_map, forward3Gen_eq_forward3Raw]
    congr 1; apply congrArg (fun φ => MvPolynomial.map φ P); apply RingHom.ext; intro q
    simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_map]
    exact congrArg (fun φ : SeedPoly →+* SeedField => q.map φ) (RingHom.ext fun _ => rfl)
  have hGRz_monic : GRz.Monic := hG_monic.map toRzL
  have hdvd_Rz : MvPolynomial.C GRz ∣ PRz := by
    have hcoeff : ∀ e, GRz ∣ PRz.coeff e := by
      intro e
      obtain ⟨W0, hW0⟩ := hP
      have hsf : G.map (algebraMap L SeedField) ∣
          (forward3Gen (D.block i) (singleLift i Crt) P).coeff e := by
        rw [hW0, MvPolynomial.coeff_C_mul]; exact dvd_mul_right _ _
      rw [← hPRz_map, MvPolynomial.coeff_map] at hsf
      have hrem : (PRz.coeff e) %ₘ GRz = 0 := by
        apply Polynomial.map_injective Rz.subtype Subtype.val_injective
        rw [Polynomial.map_zero, Polynomial.map_modByMonic _ hGRz_monic, hGRz_map]
        exact (Polynomial.modByMonic_eq_zero_iff_dvd (hG_monic.map (algebraMap L SeedField))).mpr hsf
      exact (Polynomial.modByMonic_eq_zero_iff_dvd hGRz_monic).mp hrem
    refine ⟨∑ e ∈ PRz.support, MvPolynomial.monomial e ((PRz.coeff e) /ₘ GRz), ?_⟩
    apply MvPolynomial.ext; intro e
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
    split_ifs with he
    · have hd := (Polynomial.modByMonic_eq_zero_iff_dvd hGRz_monic).mpr (hcoeff e)
      have hdiv := Polynomial.modByMonic_add_div (PRz.coeff e) GRz
      rw [hd, zero_add] at hdiv; exact hdiv.symm
    · simp [show PRz.coeff e = 0 by simpa using he]
  let mapSpec : MvPolynomial (Fin 4) (Polynomial Rz) →+* JetPolys3 F' :=
    MvPolynomial.map (Polynomial.mapRingHom specF)
  have hmapSpec_PRz : mapSpec PRz =
      forward3Raw ((D.block i).map ι) liftF (MvPolynomial.map (Polynomial.mapRingHom evF) P) := by
    dsimp only [mapSpec, PRz]
    rw [map_forward3Raw, hHRz_spec, hliftRz_spec, MvPolynomial.map_map]
    congr 1; apply congrArg (fun φ => MvPolynomial.map φ P); apply RingHom.ext; intro q
    simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_map]
    exact congrArg (fun φ : SeedPoly →+* F' => q.map φ) (RingHom.ext hspec_alg)
  have hd := map_dvd mapSpec hdvd_Rz
  rw [hmapSpec_PRz] at hd
  simpa [mapSpec, hGRz_spec] using hd

/-- Generalized shifted pole specialization for ANY monic `G : Polynomial L`. -/
theorem shifted_pole3_of_monic {h : ℕ} {D : PoleData h} (Crt : CRTLift D)
    (i : Fin 2) {G : Polynomial L} (hG_monic : G.Monic) {P0 : Source3}
    (hP0 : MvPolynomial.C (G.map (algebraMap L SeedField)) ∣
      forward3Gen (D.block i) (singleLift i Crt) P0)
    {z : K} {S : Polynomial K} (hres : MarkResidues D z S)
    (F : Polynomial L) (hF : D.block i ∣ F - liftPoly S) :
    G ∣ atL3 P0 z F := by
  have hcop : IsCoprime (residueAt D i (seedPair z i)) (D.block i) := (hres i).1
  have hdvd : (Crt.denominator i).eval (seedPair z i) ≠ 0 := Crt.regular i (seedPair z i) hcop
  let evSingle : Polynomial L :=
    ((Crt.denominator i).eval (seedPair z i))⁻¹ •
      (Crt.numerator i).map (Polynomial.evalRingHom (seedPair z i))
  have hcong : D.block i ∣ liftPoly S - evSingle := by
    have h1 := (hres i).2
    have h2 : D.block i ∣ residueAt D i (seedPair z i) *
        ((Crt.numerator i).map (Polynomial.evalRingHom (seedPair z i))) +
        Polynomial.C ((Crt.denominator i).eval (seedPair z i) * seedPair z i) * D.offset i := by
      have hmap := map_dvd (Polynomial.mapRingHom (Polynomial.evalRingHom (seedPair z i))) (Crt.congruence i)
      have hblk (f : Polynomial L) :
          (f.map (Polynomial.C (R := L))).map (Polynomial.evalRingHom (seedPair z i)) = f := by
        rw [Polynomial.map_map]; convert Polynomial.map_id; ext c; simp
      have hC_eval (p : Polynomial L) :
          (Polynomial.C p).map (Polynomial.evalRingHom (seedPair z i)) = Polynomial.C (p.eval (seedPair z i)) := by
        simp [Polynomial.map_C]
      have hX_eval : (Polynomial.C (Polynomial.X (R := L))).map (Polynomial.evalRingHom (seedPair z i)) =
          Polynomial.C (seedPair z i) := by simp [Polynomial.map_C]
      simpa only [Polynomial.coe_mapRingHom, Polynomial.map_add, Polynomial.map_mul, hblk, hC_eval, hX_eval,
        Polynomial.eval_mul, Polynomial.eval_X, residueAt] using hmap
    have h3 : D.block i ∣ residueAt D i (seedPair z i) * evSingle + Polynomial.C (seedPair z i) * D.offset i := by
      have h2' := dvd_mul_of_dvd_right h2 (Polynomial.C ((Crt.denominator i).eval (seedPair z i))⁻¹)
      have heq : Polynomial.C ((Crt.denominator i).eval (seedPair z i))⁻¹ *
          (residueAt D i (seedPair z i) * ((Crt.numerator i).map (Polynomial.evalRingHom (seedPair z i))) +
            Polynomial.C ((Crt.denominator i).eval (seedPair z i) * seedPair z i) * D.offset i) =
          residueAt D i (seedPair z i) * evSingle + Polynomial.C (seedPair z i) * D.offset i := by
        rw [mul_add, ← mul_assoc, mul_comm (Polynomial.C ((Crt.denominator i).eval (seedPair z i))⁻¹)
          (residueAt D i (seedPair z i)), mul_assoc, ← Polynomial.smul_eq_C_mul]
        congr 1; rw [← mul_assoc, ← map_mul, ← mul_assoc, inv_mul_cancel₀ hdvd, one_mul]
      rwa [heq] at h2'
    have h4 : D.block i ∣ residueAt D i (seedPair z i) * (liftPoly S - evSingle) := by
      have hsub := dvd_sub h1 h3
      have heq : (residueAt D i (seedPair z i) * liftPoly S + Polynomial.C (seedPair z i) * D.offset i) -
          (residueAt D i (seedPair z i) * evSingle + Polynomial.C (seedPair z i) * D.offset i) =
          residueAt D i (seedPair z i) * (liftPoly S - evSingle) := by ring
      rwa [heq] at hsub
    exact hcop.symm.dvd_of_dvd_mul_left h4
  have hF_ev : D.block i ∣ F - evSingle := by
    have := dvd_add hF hcong
    rwa [show (F - liftPoly S) + (liftPoly S - evSingle) = F - evSingle by ring] at this
  obtain ⟨Q, hQ⟩ := hF_ev
  have hsL : F = D.block i * Q + evSingle := by rw [← hQ]; ring
  have hcomp : (evalSeedAt z).comp MvPolynomial.C = RingHom.id L := by ext c; simp [evalSeedAt]
  have hevX : evalSeedAt z (MvPolynomial.X i) = seedPair z i := by simp [evalSeedAt]
  have hspec := specialize_pole_field Crt i hG_monic (RingHom.id L) (evalSeedAt z) hcomp
    (by rw [hevX, Polynomial.eval₂_id]; exact hdvd) hP0
  rw [Polynomial.map_id, Polynomial.map_id] at hspec
  have hlift_eq : ((Crt.denominator i).eval₂ (RingHom.id L) (evalSeedAt z (MvPolynomial.X i)))⁻¹ •
      (Crt.numerator i).map (Polynomial.eval₂RingHom (RingHom.id L) (evalSeedAt z (MvPolynomial.X i))) = evSingle := by
    rw [hevX]; rfl
  rw [hlift_eq] at hspec
  let evQ : JetPolys3 L →+* Polynomial L :=
    MvPolynomial.eval₂Hom (RingHom.id (Polynomial L)) ![Q, Q.derivative, hasse2 Q, hasse3 Q]
  have hev_eq : evQ (forward3Raw (D.block i) evSingle (MvPolynomial.map (Polynomial.mapRingHom (evalSeedAt z)) P0)) =
      atL3 P0 z F := by
    have hhom : evQ.comp ((forward3Raw (D.block i) evSingle).toRingHom.comp
          (MvPolynomial.map (Polynomial.mapRingHom (evalSeedAt z)))) =
        MvPolynomial.eval₂Hom (Polynomial.mapRingHom (evalSeedAt z))
          ![F, F.derivative, hasse2 F, hasse3 F] := by
      apply MvPolynomial.ringHom_ext
      · intro p
        rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.map_C]
        have h1 : forward3Raw (D.block i) evSingle (MvPolynomial.C ((Polynomial.mapRingHom (evalSeedAt z)) p)) =
            MvPolynomial.C ((Polynomial.mapRingHom (evalSeedAt z)) p) := by
          unfold forward3Raw; rw [MvPolynomial.aeval_C]; rfl
        change evQ (forward3Raw _ _ _) = _; rw [h1]; simp [evQ]
      · intro j
        rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.map_X]
        change evQ (forward3Raw (D.block i) evSingle (MvPolynomial.X j)) = _
        fin_cases j
        · simp [forward3Raw, evQ, hsL]
        · simp [forward3Raw, evQ, hsL, Polynomial.derivative_add, Polynomial.derivative_mul]; ring
        · simp [forward3Raw, evQ, hsL, hasse2_add, hasse2_mul]
        · simp [forward3Raw, evQ, hsL, hasse3_add', hasse3_mul]
    exact RingHom.congr_fun hhom P0
  rw [← hev_eq]
  have hd := map_dvd evQ hspec
  simpa [evQ] using hd

private lemma pderiv3_forward3Raw {R : Type*} [CommRing R] (H l : Polynomial R)
    (P : MvPolynomial (Fin 4) (Polynomial R)) :
    MvPolynomial.pderiv 3 (forward3Raw H l P) =
      MvPolynomial.C H * forward3Raw H l (MvPolynomial.pderiv 3 P) := by
  have hX : ∀ j : Fin 4, MvPolynomial.pderiv (3 : Fin 4) (forward3Raw H l (MvPolynomial.X j)) =
      if j = 3 then MvPolynomial.C H else 0 := by
    intro j; fin_cases j <;> dsimp only
    · have hx : forward3Raw H l (MvPolynomial.X 0) = MvPolynomial.C H * MvPolynomial.X 0 + MvPolynomial.C l := by
        unfold forward3Raw; rw [MvPolynomial.aeval_X]; rfl
      change MvPolynomial.pderiv 3 (forward3Raw H l (MvPolynomial.X 0)) = 0
      rw [hx]; simp [MvPolynomial.pderiv_X]
    · have hx : forward3Raw H l (MvPolynomial.X 1) =
          MvPolynomial.C H * MvPolynomial.X 1 + MvPolynomial.C H.derivative * MvPolynomial.X 0 +
            MvPolynomial.C l.derivative := by
        unfold forward3Raw; rw [MvPolynomial.aeval_X]; rfl
      change MvPolynomial.pderiv 3 (forward3Raw H l (MvPolynomial.X 1)) = 0
      rw [hx]; simp [MvPolynomial.pderiv_X]
    · have hx : forward3Raw H l (MvPolynomial.X 2) =
          MvPolynomial.C H * MvPolynomial.X 2 + MvPolynomial.C H.derivative * MvPolynomial.X 1 +
            MvPolynomial.C (hasse2 H) * MvPolynomial.X 0 + MvPolynomial.C (hasse2 l) := by
        unfold forward3Raw; rw [MvPolynomial.aeval_X]; rfl
      change MvPolynomial.pderiv 3 (forward3Raw H l (MvPolynomial.X 2)) = 0
      rw [hx]; simp [MvPolynomial.pderiv_X]
    · have hx : forward3Raw H l (MvPolynomial.X 3) =
          MvPolynomial.C H * MvPolynomial.X 3 + MvPolynomial.C H.derivative * MvPolynomial.X 2 +
            MvPolynomial.C (hasse2 H) * MvPolynomial.X 1 + MvPolynomial.C (hasse3 H) * MvPolynomial.X 0 +
            MvPolynomial.C (hasse3 l) := by
        unfold forward3Raw; rw [MvPolynomial.aeval_X]; rfl
      change MvPolynomial.pderiv 3 (forward3Raw H l (MvPolynomial.X 3)) = MvPolynomial.C H
      rw [hx]; simp [MvPolynomial.pderiv_X]
  induction P using MvPolynomial.induction_on with
  | C p =>
    have h1 : forward3Raw H l (MvPolynomial.C p) = MvPolynomial.C p := by
      unfold forward3Raw; rw [MvPolynomial.aeval_C]; rfl
    rw [h1, MvPolynomial.pderiv_C, map_zero, mul_zero]
  | add P₁ P₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, mul_add, h₁, h₂]
  | mul_X P₁ j ih =>
    rw [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, ih, hX j, MvPolynomial.pderiv_X]
    by_cases hj : j = 3
    · subst hj
      simp only [↓reduceIte, Pi.single_eq_same, mul_one, map_add, map_mul]
      ring
    · simp only [hj, ↓reduceIte, Pi.single_eq_of_ne hj, mul_zero, add_zero, map_mul]
      ring

lemma pderiv3_forward3Gen (H : Polynomial L) (lift : Polynomial SeedField) (P : Source3) :
    MvPolynomial.pderiv 3 (forward3Gen H lift P) =
      MvPolynomial.C (H.map (algebraMap L SeedField)) *
        forward3Gen H lift (MvPolynomial.pderiv 3 P) := by
  rw [forward3Gen_eq_forward3Raw, pderiv3_forward3Raw, forward3Gen_eq_forward3Raw]
  congr 2; apply MvPolynomial.ext; intro e
  rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_map, MvPolynomial.coeff_map,
    MvPolynomial.coeff_pderiv]
  simp only [map_mul, map_add, map_natCast, map_one]

lemma pderiv3_liftJet3 (R : JetPolys3 L) :
    MvPolynomial.pderiv 3 (liftJet3 R) = liftJet3 (MvPolynomial.pderiv 3 R) := by
  apply MvPolynomial.ext; intro e
  rw [liftJet3, MvPolynomial.coeff_pderiv, MvPolynomial.mapAlgHom_apply, MvPolynomial.mapAlgHom_apply,
    MvPolynomial.coeff_map, MvPolynomial.coeff_map, MvPolynomial.coeff_pderiv]
  simp only [map_mul, map_add, map_natCast, map_one]

/-- Exact `dR/dW` pole credit: any `PoleFactor3` gives a monic `G' ∣ pf.M` with
`pf.M.natDegree - h ≤ G'.natDegree` dividing `evalAt3 (pderiv 3 R) (liftPoly S)`. -/
theorem PoleFactor3.exists_pderivW_credit {h Lpole : ℕ} {Dpole : PoleData h} {Crt : CRTLift Dpole}
    {i : Fin 2} {R : JetPolys3 L} (pf : PoleFactor3 Dpole Crt i Lpole R) :
    ∃ G' : Polynomial L, G'.Monic ∧ G' ∣ pf.M ∧ pf.M.natDegree - h ≤ G'.natDegree ∧
      MvPolynomial.C (G'.map (algebraMap L SeedField)) ∣
        forward3Gen (Dpole.block i) (singleLift i Crt) (liftJet3 (MvPolynomial.pderiv 3 R)) ∧
      ∀ (z : K) (S : Polynomial K), MarkResidues Dpole z S →
        G' ∣ QuadNodeRank.evalAt3 (MvPolynomial.pderiv 3 R) (liftPoly S) := by
  set H := Dpole.block i
  let inc : L →+* SeedField := algebraMap L SeedField
  set g0 := EuclideanDomain.gcd pf.M H
  have hg0_ne : g0 ≠ 0 := fun h0 => (Dpole.monic i).ne_zero (by
    have hd : g0 ∣ H := EuclideanDomain.gcd_dvd_right pf.M H
    rw [h0, zero_dvd_iff] at hd; exact hd)
  have hlc_ne : g0.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg0_ne
  have hinv_C : Polynomial.C g0.leadingCoeff⁻¹ * Polynomial.C g0.leadingCoeff = (1 : Polynomial L) := by
    rw [← map_mul, inv_mul_cancel₀ hlc_ne, map_one]
  let gm := Polynomial.C g0.leadingCoeff⁻¹ * g0
  have hgm_monic : gm.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact inv_mul_cancel₀ hlc_ne
  have hgm_dvd_M : gm ∣ pf.M := by
    obtain ⟨t, ht⟩ := EuclideanDomain.gcd_dvd_left pf.M H
    exact ⟨Polynomial.C g0.leadingCoeff * t, by dsimp only [gm]; linear_combination ht - g0 * t * hinv_C⟩
  have hgm_dvd_H : gm ∣ H := by
    obtain ⟨t, ht⟩ := EuclideanDomain.gcd_dvd_right pf.M H
    exact ⟨Polynomial.C g0.leadingCoeff * t, by dsimp only [gm]; linear_combination ht - g0 * t * hinv_C⟩
  obtain ⟨G', hG'eq⟩ := hgm_dvd_M
  obtain ⟨H', hH'eq⟩ := hgm_dvd_H
  have hG'_monic : G'.Monic := by
    have hlc := congrArg Polynomial.leadingCoeff hG'eq
    rw [Polynomial.leadingCoeff_mul, hgm_monic.leadingCoeff, one_mul, pf.M_monic.leadingCoeff] at hlc
    exact hlc.symm
  have hcop : IsCoprime G' H' := by
    have hbez : pf.M * EuclideanDomain.gcdA pf.M H + H * EuclideanDomain.gcdB pf.M H = g0 :=
      (EuclideanDomain.gcd_eq_gcd_ab pf.M H).symm
    refine ⟨Polynomial.C g0.leadingCoeff⁻¹ * EuclideanDomain.gcdA pf.M H,
      Polynomial.C g0.leadingCoeff⁻¹ * EuclideanDomain.gcdB pf.M H, ?_⟩
    apply mul_left_cancel₀ hgm_monic.ne_zero
    calc gm * (Polynomial.C g0.leadingCoeff⁻¹ * EuclideanDomain.gcdA pf.M H * G' +
          Polynomial.C g0.leadingCoeff⁻¹ * EuclideanDomain.gcdB pf.M H * H')
        = Polynomial.C g0.leadingCoeff⁻¹ *
          ((gm * G') * EuclideanDomain.gcdA pf.M H + (gm * H') * EuclideanDomain.gcdB pf.M H) := by ring
      _ = Polynomial.C g0.leadingCoeff⁻¹ * g0 := by rw [← hG'eq, ← hH'eq, hbez]
      _ = gm * 1 := by rw [mul_one]
  have hG'_deg : pf.M.natDegree - h ≤ G'.natDegree := by
    have h1 := congrArg Polynomial.natDegree hG'eq
    rw [Polynomial.natDegree_mul hgm_monic.ne_zero hG'_monic.ne_zero] at h1
    have h2 := Polynomial.natDegree_le_of_dvd ⟨H', hH'eq⟩ (Dpole.monic i).ne_zero
    rw [Dpole.degree i] at h2; omega
  have hdvd_pderiv : MvPolynomial.C (G'.map inc) ∣
      forward3Gen H (singleLift i Crt) (liftJet3 (MvPolynomial.pderiv 3 R)) := by
    obtain ⟨U, hU⟩ := pf.dvd_R
    have hdiff := congrArg (MvPolynomial.pderiv (3 : Fin 4)) hU
    rw [pderiv3_forward3Gen, pderiv3_liftJet3, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C,
      zero_mul, zero_add] at hdiff
    change MvPolynomial.C (H.map inc) * forward3Gen H (singleLift i Crt) (liftJet3 (MvPolynomial.pderiv 3 R)) =
      MvPolynomial.C (pf.M.map inc) * MvPolynomial.pderiv 3 U at hdiff
    have hH_map : (MvPolynomial.C (H.map inc) : RawSource3) =
        MvPolynomial.C (gm.map inc) * MvPolynomial.C (H'.map inc) := by
      rw [hH'eq, Polynomial.map_mul, map_mul]
    have hM_map : (MvPolynomial.C (pf.M.map inc) : RawSource3) =
        MvPolynomial.C (gm.map inc) * MvPolynomial.C (G'.map inc) := by
      rw [hG'eq, Polynomial.map_mul, map_mul]
    rw [hH_map, hM_map] at hdiff
    have hgm_ne : (MvPolynomial.C (gm.map inc) : RawSource3) ≠ 0 :=
      MvPolynomial.C_ne_zero.mpr (hgm_monic.map inc).ne_zero
    have hcancel : MvPolynomial.C (H'.map inc) *
        forward3Gen H (singleLift i Crt) (liftJet3 (MvPolynomial.pderiv 3 R)) =
        MvPolynomial.C (G'.map inc) * MvPolynomial.pderiv 3 U := by
      apply mul_left_cancel₀ hgm_ne
      calc MvPolynomial.C (gm.map inc) * (MvPolynomial.C (H'.map inc) *
            forward3Gen H (singleLift i Crt) (liftJet3 (MvPolynomial.pderiv 3 R)))
          = MvPolynomial.C (gm.map inc) * MvPolynomial.C (H'.map inc) *
            forward3Gen H (singleLift i Crt) (liftJet3 (MvPolynomial.pderiv 3 R)) := (mul_assoc _ _ _).symm
        _ = MvPolynomial.C (gm.map inc) * MvPolynomial.C (G'.map inc) * MvPolynomial.pderiv 3 U := hdiff
        _ = MvPolynomial.C (gm.map inc) * (MvPolynomial.C (G'.map inc) * MvPolynomial.pderiv 3 U) := mul_assoc _ _ _
    have hcop_raw : IsCoprime (MvPolynomial.C (G'.map inc) : RawSource3) (MvPolynomial.C (H'.map inc)) :=
      (hcop.map (Polynomial.mapRingHom inc)).map MvPolynomial.C
    exact hcop_raw.dvd_of_dvd_mul_left ⟨MvPolynomial.pderiv 3 U, hcancel⟩
  refine ⟨G', hG'_monic, ⟨gm, by rw [mul_comm, ← hG'eq]⟩, hG'_deg, hdvd_pderiv, fun z S hres => ?_⟩
  rw [← atL3_liftJet3 _ z (liftPoly S)]
  exact shifted_pole3_of_monic Crt i hG'_monic hdvd_pderiv hres (liftPoly S) (by simp)


end GapAPoleShift

end

end Koala7065.QuadModR

import ProximityPrize.SubmissionLower.QuadModRPoleBase7065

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


/-! #### Exact 4x4 Inverse `forward3Raw_back_scaled`, `forward3Raw` Composition/Injectivity, and `M_natDegree_le` -/

private def invPoly3 {R : Type*} [CommRing R] (H l : Polynomial R) : Fin 4 → MvPolynomial (Fin 4) (Polynomial R)
  | ⟨0, _⟩ => MvPolynomial.X 0 - MvPolynomial.C l
  | ⟨1, _⟩ => MvPolynomial.C H * (MvPolynomial.X 1 - MvPolynomial.C l.derivative) -
      MvPolynomial.C H.derivative * (MvPolynomial.X 0 - MvPolynomial.C l)
  | ⟨2, _⟩ => MvPolynomial.C (H ^ 2) * (MvPolynomial.X 2 - MvPolynomial.C (hasse2 l)) -
      MvPolynomial.C (H * H.derivative) * (MvPolynomial.X 1 - MvPolynomial.C l.derivative) +
      MvPolynomial.C (H.derivative ^ 2 - H * hasse2 H) * (MvPolynomial.X 0 - MvPolynomial.C l)
  | ⟨3, _⟩ => MvPolynomial.C (H ^ 3) * (MvPolynomial.X 3 - MvPolynomial.C (hasse3 l)) -
      MvPolynomial.C (H ^ 2 * H.derivative) * (MvPolynomial.X 2 - MvPolynomial.C (hasse2 l)) +
      MvPolynomial.C (H * (H.derivative ^ 2 - H * hasse2 H)) * (MvPolynomial.X 1 - MvPolynomial.C l.derivative) -
      MvPolynomial.C (H.derivative ^ 3 - 2 * H * H.derivative * hasse2 H + H ^ 2 * hasse3 H) *
        (MvPolynomial.X 0 - MvPolynomial.C l)

private lemma forward3Raw_back_scaled {F : Type*} [Field F] {H l : Polynomial F} (hH : H ≠ 0)
    (P U : JetPolys3 F) (M_div : Polynomial F) (N : ℕ)
    (hPU : forward3Raw H l P = MvPolynomial.C M_div * U)
    (hU_deg : ∀ e ∈ U.support, quadGrade e + quadJetOrder e ≤ N) :
    MvPolynomial.C M_div ∣ MvPolynomial.C (H ^ N) * P := by
  let KX := FractionRing (Polynomial F)
  let κ : Polynomial F →+* KX := algebraMap (Polynomial F) KX
  have hκH : κ H ≠ 0 := fun h0 => hH (IsFractionRing.injective (Polynomial F) KX (h0.trans (map_zero κ).symm))
  let mapK : JetPolys3 F →+* MvPolynomial (Fin 4) KX := MvPolynomial.map κ
  let backK : MvPolynomial (Fin 4) KX →ₐ[KX] MvPolynomial (Fin 4) KX :=
    MvPolynomial.aeval fun j : Fin 4 =>
      MvPolynomial.C ((κ H) ^ (j.val + 1))⁻¹ * mapK (invPoly3 H l j)
  have hback_fwd : ∀ Q : JetPolys3 F, backK (mapK (forward3Raw H l Q)) = mapK Q := by
    have hhom : backK.toRingHom.comp (mapK.comp (forward3Raw H l).toRingHom) = mapK := by
      apply MvPolynomial.ringHom_ext
      · intro p
        change backK (mapK (forward3Raw H l (MvPolynomial.C p))) = mapK (MvPolynomial.C p)
        have h1 : forward3Raw H l (MvPolynomial.C p) = MvPolynomial.C p := by
          unfold forward3Raw; rw [MvPolynomial.aeval_C]; rfl
        rw [h1]; simp [mapK, backK]
      · intro j
        change backK (mapK (forward3Raw H l (MvPolynomial.X j))) = mapK (MvPolynomial.X j)
        let h : KX := κ H
        have hh0 : h ≠ 0 := hκH
        let h1 : KX := κ H.derivative
        let h2 : KX := κ (hasse2 H)
        let h3 : KX := κ (hasse3 H)
        let l0 : KX := κ l
        let l1 : KX := κ l.derivative
        let l2 : KX := κ (hasse2 l)
        let l3 : KX := κ (hasse3 l)
        fin_cases j
        · simp only [Fin.isValue, Fin.zero_eta, forward3Raw, MvPolynomial.aeval_X,
            Matrix.cons_val_zero, map_add, map_mul, mapK, MvPolynomial.map_C, MvPolynomial.map_X,
            backK, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul,
            mul_one, Fin.val_zero, zero_add, pow_one, invPoly3, map_sub]
          have hcol : (MvPolynomial.C h * (MvPolynomial.C h⁻¹ * (MvPolynomial.X 0 - MvPolynomial.C l0)) + MvPolynomial.C l0 : MvPolynomial (Fin 4) KX) =
              MvPolynomial.C (h * h⁻¹) * MvPolynomial.X 0 + MvPolynomial.C (l0 - h * h⁻¹ * l0) := by
            simp only [map_sub, map_mul]; ring
          change MvPolynomial.C h * (MvPolynomial.C h⁻¹ * (MvPolynomial.X 0 - MvPolynomial.C l0)) + MvPolynomial.C l0 = MvPolynomial.X 0
          refine hcol.trans ?_
          rw [show h * h⁻¹ = 1 by field_simp [hh0], show l0 - 1 * l0 = 0 by ring, map_one, map_zero,
            one_mul, add_zero]
        · simp only [Fin.isValue, Fin.mk_one, forward3Raw, MvPolynomial.aeval_X,
            Matrix.cons_val_one, Matrix.cons_val, map_add, map_mul, mapK, MvPolynomial.map_C,
            MvPolynomial.map_X, backK, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
            MvPolynomial.smul_eq_C_mul, mul_one, Fin.val_one, Fin.val_zero, zero_add, Nat.reduceAdd,
            pow_one, invPoly3, map_sub]
          have hcol : (MvPolynomial.C h * (MvPolynomial.C (h ^ 2)⁻¹ *
                (MvPolynomial.C h * (MvPolynomial.X 1 - MvPolynomial.C l1) -
                  MvPolynomial.C h1 * (MvPolynomial.X 0 - MvPolynomial.C l0))) +
              MvPolynomial.C h1 * (MvPolynomial.C h⁻¹ * (MvPolynomial.X 0 - MvPolynomial.C l0)) +
              MvPolynomial.C l1 : MvPolynomial (Fin 4) KX) =
              MvPolynomial.C (h * (h ^ 2)⁻¹ * h) * MvPolynomial.X 1 +
              MvPolynomial.C (h1 * h⁻¹ - h * (h ^ 2)⁻¹ * h1) * MvPolynomial.X 0 +
              MvPolynomial.C (l1 - h * (h ^ 2)⁻¹ * h * l1 + h * (h ^ 2)⁻¹ * h1 * l0 - h1 * h⁻¹ * l0) := by
            simp only [map_add, map_sub, map_mul]; ring
          change MvPolynomial.C h * (MvPolynomial.C (h ^ 2)⁻¹ *
                (MvPolynomial.C h * (MvPolynomial.X 1 - MvPolynomial.C l1) -
                  MvPolynomial.C h1 * (MvPolynomial.X 0 - MvPolynomial.C l0))) +
              MvPolynomial.C h1 * (MvPolynomial.C h⁻¹ * (MvPolynomial.X 0 - MvPolynomial.C l0)) +
              MvPolynomial.C l1 = MvPolynomial.X 1
          refine hcol.trans ?_
          rw [show l1 - h * (h ^ 2)⁻¹ * h * l1 + h * (h ^ 2)⁻¹ * h1 * l0 - h1 * h⁻¹ * l0 = 0 by field_simp [hh0]; ring,
            show h1 * h⁻¹ - h * (h ^ 2)⁻¹ * h1 = 0 by field_simp [hh0]; ring,
            show h * (h ^ 2)⁻¹ * h = 1 by field_simp [hh0]]
          simp
        · simp only [Fin.isValue, Fin.reduceFinMk, forward3Raw, MvPolynomial.aeval_X,
            Matrix.cons_val, map_add, map_mul, map_sub, map_pow, mapK, MvPolynomial.map_C,
            MvPolynomial.map_X, backK, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
            MvPolynomial.smul_eq_C_mul, mul_one, Fin.val_zero, Fin.val_one, Fin.val_two,
            invPoly3]
          simp only [zero_add, Nat.reduceAdd, pow_one]
          have hcol : (MvPolynomial.C h * (MvPolynomial.C (h ^ 3)⁻¹ *
                (MvPolynomial.C h ^ 2 * (MvPolynomial.X 2 - MvPolynomial.C l2) -
                  MvPolynomial.C h * MvPolynomial.C h1 * (MvPolynomial.X 1 - MvPolynomial.C l1) +
                  (MvPolynomial.C h1 ^ 2 - MvPolynomial.C h * MvPolynomial.C h2) *
                    (MvPolynomial.X 0 - MvPolynomial.C l0))) +
              MvPolynomial.C h1 * (MvPolynomial.C (h ^ 2)⁻¹ *
                (MvPolynomial.C h * (MvPolynomial.X 1 - MvPolynomial.C l1) -
                  MvPolynomial.C h1 * (MvPolynomial.X 0 - MvPolynomial.C l0))) +
              MvPolynomial.C h2 * (MvPolynomial.C h⁻¹ * (MvPolynomial.X 0 - MvPolynomial.C l0)) +
              MvPolynomial.C l2 : MvPolynomial (Fin 4) KX) =
              MvPolynomial.C (h * (h ^ 3)⁻¹ * h ^ 2) * MvPolynomial.X 2 +
              MvPolynomial.C (h1 * (h ^ 2)⁻¹ * h - h * (h ^ 3)⁻¹ * h * h1) * MvPolynomial.X 1 +
              MvPolynomial.C (h * (h ^ 3)⁻¹ * (h1 ^ 2 - h * h2) - h1 * (h ^ 2)⁻¹ * h1 + h2 * h⁻¹) * MvPolynomial.X 0 +
              MvPolynomial.C (l2 - h * (h ^ 3)⁻¹ * h ^ 2 * l2 + (h * (h ^ 3)⁻¹ * h * h1 - h1 * (h ^ 2)⁻¹ * h) * l1 +
                (h1 * (h ^ 2)⁻¹ * h1 - h * (h ^ 3)⁻¹ * (h1 ^ 2 - h * h2) - h2 * h⁻¹) * l0) := by
            simp only [map_add, map_sub, map_mul, map_pow]; ring
          change MvPolynomial.C h * (MvPolynomial.C (h ^ 3)⁻¹ *
                (MvPolynomial.C h ^ 2 * (MvPolynomial.X 2 - MvPolynomial.C l2) -
                  MvPolynomial.C h * MvPolynomial.C h1 * (MvPolynomial.X 1 - MvPolynomial.C l1) +
                  (MvPolynomial.C h1 ^ 2 - MvPolynomial.C h * MvPolynomial.C h2) *
                    (MvPolynomial.X 0 - MvPolynomial.C l0))) +
              MvPolynomial.C h1 * (MvPolynomial.C (h ^ 2)⁻¹ *
                (MvPolynomial.C h * (MvPolynomial.X 1 - MvPolynomial.C l1) -
                  MvPolynomial.C h1 * (MvPolynomial.X 0 - MvPolynomial.C l0))) +
              MvPolynomial.C h2 * (MvPolynomial.C h⁻¹ * (MvPolynomial.X 0 - MvPolynomial.C l0)) +
              MvPolynomial.C l2 = MvPolynomial.X 2
          refine hcol.trans ?_
          rw [show l2 - h * (h ^ 3)⁻¹ * h ^ 2 * l2 + (h * (h ^ 3)⁻¹ * h * h1 - h1 * (h ^ 2)⁻¹ * h) * l1 +
              (h1 * (h ^ 2)⁻¹ * h1 - h * (h ^ 3)⁻¹ * (h1 ^ 2 - h * h2) - h2 * h⁻¹) * l0 = 0 by field_simp [hh0]; ring,
            show h * (h ^ 3)⁻¹ * (h1 ^ 2 - h * h2) - h1 * (h ^ 2)⁻¹ * h1 + h2 * h⁻¹ = 0 by field_simp [hh0]; ring,
            show h1 * (h ^ 2)⁻¹ * h - h * (h ^ 3)⁻¹ * h * h1 = 0 by field_simp [hh0]; ring,
            show h * (h ^ 3)⁻¹ * h ^ 2 = 1 by field_simp [hh0]]
          simp
        · simp only [Fin.isValue, Fin.reduceFinMk, forward3Raw, MvPolynomial.aeval_X,
            Matrix.cons_val, map_add, map_mul, map_sub, map_pow, map_ofNat, mapK, MvPolynomial.map_C,
            MvPolynomial.map_X, backK, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
            MvPolynomial.smul_eq_C_mul, mul_one, Fin.val_zero, Fin.val_one, Fin.val_two,
            show (3 : Fin 4).val = 3 from rfl, zero_add, Nat.reduceAdd, pow_one, invPoly3]
          have hcol : (MvPolynomial.C h * (MvPolynomial.C (h ^ 4)⁻¹ *
                (MvPolynomial.C h ^ 3 * (MvPolynomial.X 3 - MvPolynomial.C l3) -
                  MvPolynomial.C h ^ 2 * MvPolynomial.C h1 * (MvPolynomial.X 2 - MvPolynomial.C l2) +
                  MvPolynomial.C h * (MvPolynomial.C h1 ^ 2 - MvPolynomial.C h * MvPolynomial.C h2) *
                    (MvPolynomial.X 1 - MvPolynomial.C l1) -
                  (MvPolynomial.C h1 ^ 3 - 2 * MvPolynomial.C h * MvPolynomial.C h1 * MvPolynomial.C h2 +
                    MvPolynomial.C h ^ 2 * MvPolynomial.C h3) * (MvPolynomial.X 0 - MvPolynomial.C l0))) +
              MvPolynomial.C h1 * (MvPolynomial.C (h ^ 3)⁻¹ *
                (MvPolynomial.C h ^ 2 * (MvPolynomial.X 2 - MvPolynomial.C l2) -
                  MvPolynomial.C h * MvPolynomial.C h1 * (MvPolynomial.X 1 - MvPolynomial.C l1) +
                  (MvPolynomial.C h1 ^ 2 - MvPolynomial.C h * MvPolynomial.C h2) *
                    (MvPolynomial.X 0 - MvPolynomial.C l0))) +
              MvPolynomial.C h2 * (MvPolynomial.C (h ^ 2)⁻¹ *
                (MvPolynomial.C h * (MvPolynomial.X 1 - MvPolynomial.C l1) -
                  MvPolynomial.C h1 * (MvPolynomial.X 0 - MvPolynomial.C l0))) +
              MvPolynomial.C h3 * (MvPolynomial.C h⁻¹ * (MvPolynomial.X 0 - MvPolynomial.C l0)) +
              MvPolynomial.C l3 : MvPolynomial (Fin 4) KX) =
              MvPolynomial.C (h * (h ^ 4)⁻¹ * h ^ 3) * MvPolynomial.X 3 +
              MvPolynomial.C (h1 * (h ^ 3)⁻¹ * h ^ 2 - h * (h ^ 4)⁻¹ * h ^ 2 * h1) * MvPolynomial.X 2 +
              MvPolynomial.C (h * (h ^ 4)⁻¹ * h * (h1 ^ 2 - h * h2) - h1 * (h ^ 3)⁻¹ * h * h1 +
                h2 * (h ^ 2)⁻¹ * h) * MvPolynomial.X 1 +
              MvPolynomial.C (-h * (h ^ 4)⁻¹ * (h1 ^ 3 - 2 * h * h1 * h2 + h ^ 2 * h3) +
                h1 * (h ^ 3)⁻¹ * (h1 ^ 2 - h * h2) - h2 * (h ^ 2)⁻¹ * h1 + h3 * h⁻¹) * MvPolynomial.X 0 +
              MvPolynomial.C (l3 - h * (h ^ 4)⁻¹ * h ^ 3 * l3 +
                (h * (h ^ 4)⁻¹ * h ^ 2 * h1 - h1 * (h ^ 3)⁻¹ * h ^ 2) * l2 +
                (h1 * (h ^ 3)⁻¹ * h * h1 - h * (h ^ 4)⁻¹ * h * (h1 ^ 2 - h * h2) - h2 * (h ^ 2)⁻¹ * h) * l1 +
                (h * (h ^ 4)⁻¹ * (h1 ^ 3 - 2 * h * h1 * h2 + h ^ 2 * h3) -
                  h1 * (h ^ 3)⁻¹ * (h1 ^ 2 - h * h2) + h2 * (h ^ 2)⁻¹ * h1 - h3 * h⁻¹) * l0) := by
            simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]; ring
          change MvPolynomial.C h * (MvPolynomial.C (h ^ 4)⁻¹ *
                (MvPolynomial.C h ^ 3 * (MvPolynomial.X 3 - MvPolynomial.C l3) -
                  MvPolynomial.C h ^ 2 * MvPolynomial.C h1 * (MvPolynomial.X 2 - MvPolynomial.C l2) +
                  MvPolynomial.C h * (MvPolynomial.C h1 ^ 2 - MvPolynomial.C h * MvPolynomial.C h2) *
                    (MvPolynomial.X 1 - MvPolynomial.C l1) -
                  (MvPolynomial.C h1 ^ 3 - 2 * MvPolynomial.C h * MvPolynomial.C h1 * MvPolynomial.C h2 +
                    MvPolynomial.C h ^ 2 * MvPolynomial.C h3) * (MvPolynomial.X 0 - MvPolynomial.C l0))) +
              MvPolynomial.C h1 * (MvPolynomial.C (h ^ 3)⁻¹ *
                (MvPolynomial.C h ^ 2 * (MvPolynomial.X 2 - MvPolynomial.C l2) -
                  MvPolynomial.C h * MvPolynomial.C h1 * (MvPolynomial.X 1 - MvPolynomial.C l1) +
                  (MvPolynomial.C h1 ^ 2 - MvPolynomial.C h * MvPolynomial.C h2) *
                    (MvPolynomial.X 0 - MvPolynomial.C l0))) +
              MvPolynomial.C h2 * (MvPolynomial.C (h ^ 2)⁻¹ *
                (MvPolynomial.C h * (MvPolynomial.X 1 - MvPolynomial.C l1) -
                  MvPolynomial.C h1 * (MvPolynomial.X 0 - MvPolynomial.C l0))) +
              MvPolynomial.C h3 * (MvPolynomial.C h⁻¹ * (MvPolynomial.X 0 - MvPolynomial.C l0)) +
              MvPolynomial.C l3 = MvPolynomial.X 3
          refine hcol.trans ?_
          rw [show l3 - h * (h ^ 4)⁻¹ * h ^ 3 * l3 +
              (h * (h ^ 4)⁻¹ * h ^ 2 * h1 - h1 * (h ^ 3)⁻¹ * h ^ 2) * l2 +
              (h1 * (h ^ 3)⁻¹ * h * h1 - h * (h ^ 4)⁻¹ * h * (h1 ^ 2 - h * h2) - h2 * (h ^ 2)⁻¹ * h) * l1 +
              (h * (h ^ 4)⁻¹ * (h1 ^ 3 - 2 * h * h1 * h2 + h ^ 2 * h3) -
                h1 * (h ^ 3)⁻¹ * (h1 ^ 2 - h * h2) + h2 * (h ^ 2)⁻¹ * h1 - h3 * h⁻¹) * l0 = 0 by field_simp [hh0]; ring,
            show -h * (h ^ 4)⁻¹ * (h1 ^ 3 - 2 * h * h1 * h2 + h ^ 2 * h3) +
              h1 * (h ^ 3)⁻¹ * (h1 ^ 2 - h * h2) - h2 * (h ^ 2)⁻¹ * h1 + h3 * h⁻¹ = 0 by field_simp [hh0]; ring,
            show h * (h ^ 4)⁻¹ * h * (h1 ^ 2 - h * h2) - h1 * (h ^ 3)⁻¹ * h * h1 +
              h2 * (h ^ 2)⁻¹ * h = 0 by field_simp [hh0]; ring,
            show h1 * (h ^ 3)⁻¹ * h ^ 2 - h * (h ^ 4)⁻¹ * h ^ 2 * h1 = 0 by field_simp [hh0]; ring,
            show h * (h ^ 4)⁻¹ * h ^ 3 = 1 by field_simp [hh0]]
          simp
    intro Q; exact RingHom.congr_fun hhom Q
  let V : JetPolys3 F :=
    ∑ e ∈ U.support,
      MvPolynomial.C (U.coeff e * H ^ (N - (quadGrade e + quadJetOrder e))) *
        ((invPoly3 H l 0) ^ (e 0) * (invPoly3 H l 1) ^ (e 1) *
         (invPoly3 H l 2) ^ (e 2) * (invPoly3 H l 3) ^ (e 3))
  have hV : mapK V = MvPolynomial.C (κ (H ^ N)) * backK (mapK U) := by
    conv_rhs => rw [U.as_sum, map_sum, map_sum, Finset.mul_sum]
    dsimp only [V]; rw [map_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have hle : quadGrade e + quadJetOrder e ≤ N := hU_deg e he
    have hw_eq : e 0 * 1 + e 1 * 2 + e 2 * 3 + e 3 * 4 = quadGrade e + quadJetOrder e := by
      unfold quadGrade quadJetOrder; ring
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_four]
    simp only [map_mul, map_pow, mapK, MvPolynomial.map_C, MvPolynomial.map_X, backK,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
      MvPolynomial.smul_eq_C_mul, mul_one, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).val = 3 from rfl, zero_add, Nat.reduceAdd, pow_one, mul_pow]
    have hpow_c : κ H ^ N * ((κ H)⁻¹ ^ e 0 * ((κ H ^ 2)⁻¹ ^ e 1 * ((κ H ^ 3)⁻¹ ^ e 2 * (κ H ^ 4)⁻¹ ^ e 3))) =
        κ H ^ (N - (quadGrade e + quadJetOrder e)) := by
      have hN : κ H ^ N = κ H ^ (N - (quadGrade e + quadJetOrder e)) *
          (κ H ^ (e 0 * 1) * κ H ^ (e 1 * 2) * κ H ^ (e 2 * 3) * κ H ^ (e 3 * 4)) := by
        rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
        congr 1; omega
      rw [hN]
      have p0 : (κ H) ^ (e 0 * 1) * (κ H)⁻¹ ^ e 0 = 1 := by
        rw [mul_one, ← mul_pow, mul_inv_cancel₀ hκH, one_pow]
      have p1 : (κ H) ^ (e 1 * 2) * ((κ H) ^ 2)⁻¹ ^ e 1 = 1 := by
        rw [mul_comm (e 1) 2, pow_mul, ← mul_pow, mul_inv_cancel₀ (pow_ne_zero 2 hκH), one_pow]
      have p2 : (κ H) ^ (e 2 * 3) * ((κ H) ^ 3)⁻¹ ^ e 2 = 1 := by
        rw [mul_comm (e 2) 3, pow_mul, ← mul_pow, mul_inv_cancel₀ (pow_ne_zero 3 hκH), one_pow]
      have p3 : (κ H) ^ (e 3 * 4) * ((κ H) ^ 4)⁻¹ ^ e 3 = 1 := by
        rw [mul_comm (e 3) 4, pow_mul, ← mul_pow, mul_inv_cancel₀ (pow_ne_zero 4 hκH), one_pow]
      calc κ H ^ (N - (quadGrade e + quadJetOrder e)) *
            (κ H ^ (e 0 * 1) * κ H ^ (e 1 * 2) * κ H ^ (e 2 * 3) * κ H ^ (e 3 * 4)) *
            ((κ H)⁻¹ ^ e 0 * ((κ H ^ 2)⁻¹ ^ e 1 * ((κ H ^ 3)⁻¹ ^ e 2 * (κ H ^ 4)⁻¹ ^ e 3)))
          = κ H ^ (N - (quadGrade e + quadJetOrder e)) *
            ((κ H ^ (e 0 * 1) * (κ H)⁻¹ ^ e 0) * (κ H ^ (e 1 * 2) * (κ H ^ 2)⁻¹ ^ e 1) *
             (κ H ^ (e 2 * 3) * (κ H ^ 3)⁻¹ ^ e 2) * (κ H ^ (e 3 * 4) * (κ H ^ 4)⁻¹ ^ e 3)) := by ring
        _ = κ H ^ (N - (quadGrade e + quadJetOrder e)) := by rw [p0, p1, p2, p3]; ring
    have hC_eq : (MvPolynomial.C (κ (U.coeff e)) * MvPolynomial.C (κ H ^ (N - (quadGrade e + quadJetOrder e))) :
        MvPolynomial (Fin 4) KX) =
        MvPolynomial.C (κ H ^ N) * MvPolynomial.C (κ (U.coeff e)) *
          (MvPolynomial.C (κ H)⁻¹ ^ e 0 * MvPolynomial.C (κ H ^ 2)⁻¹ ^ e 1 *
           MvPolynomial.C (κ H ^ 3)⁻¹ ^ e 2 * MvPolynomial.C (κ H ^ 4)⁻¹ ^ e 3) := by
      simp only [← MvPolynomial.C_pow, ← MvPolynomial.C_mul]; congr 1
      rw [← hpow_c]; ring
    calc MvPolynomial.C (κ (U.coeff e)) * MvPolynomial.C (κ H) ^ (N - (quadGrade e + quadJetOrder e)) *
          (MvPolynomial.map κ (invPoly3 H l 0) ^ e 0 * MvPolynomial.map κ (invPoly3 H l 1) ^ e 1 *
           MvPolynomial.map κ (invPoly3 H l 2) ^ e 2 * MvPolynomial.map κ (invPoly3 H l 3) ^ e 3)
        = (MvPolynomial.C (κ (U.coeff e)) * MvPolynomial.C (κ H ^ (N - (quadGrade e + quadJetOrder e)))) *
          (MvPolynomial.map κ (invPoly3 H l 0) ^ e 0 * MvPolynomial.map κ (invPoly3 H l 1) ^ e 1 *
           MvPolynomial.map κ (invPoly3 H l 2) ^ e 2 * MvPolynomial.map κ (invPoly3 H l 3) ^ e 3) := by
            rw [map_pow]
      _ = (MvPolynomial.C (κ H ^ N) * MvPolynomial.C (κ (U.coeff e)) *
            (MvPolynomial.C (κ H)⁻¹ ^ e 0 * MvPolynomial.C (κ H ^ 2)⁻¹ ^ e 1 *
             MvPolynomial.C (κ H ^ 3)⁻¹ ^ e 2 * MvPolynomial.C (κ H ^ 4)⁻¹ ^ e 3)) *
          (MvPolynomial.map κ (invPoly3 H l 0) ^ e 0 * MvPolynomial.map κ (invPoly3 H l 1) ^ e 1 *
           MvPolynomial.map κ (invPoly3 H l 2) ^ e 2 * MvPolynomial.map κ (invPoly3 H l 3) ^ e 3) := by
            rw [hC_eq]
      _ = _ := by rw [map_pow]; ring
  refine ⟨V, ?_⟩
  apply MvPolynomial.map_injective κ (IsFractionRing.injective (Polynomial F) KX)
  change mapK (MvPolynomial.C (H ^ N) * P) = mapK (MvPolynomial.C M_div * V)
  rw [map_mul, map_mul, hV, ← hback_fwd P, hPU, map_mul, map_mul]
  have hC_back : backK (mapK (MvPolynomial.C M_div)) = mapK (MvPolynomial.C M_div) := by simp [mapK, backK]
  rw [hC_back, show mapK (MvPolynomial.C (H ^ N)) = MvPolynomial.C (κ (H ^ N)) from MvPolynomial.map_C _ _]; ring

lemma forward3Raw_injective {F : Type*} [Field F] {H l : Polynomial F} (hH : H ≠ 0) :
    Function.Injective (forward3Raw H l) := by
  intro P₁ P₂ hEq
  have h0 : forward3Raw H l (P₁ - P₂) = MvPolynomial.C (0 : Polynomial F) * 0 := by
    rw [map_sub, hEq, sub_self, mul_zero]
  have hdvd0 := forward3Raw_back_scaled hH (P₁ - P₂) 0 0 0 h0 (by simp)
  rw [map_zero, zero_dvd_iff, pow_zero, map_one, one_mul, sub_eq_zero] at hdvd0
  exact hdvd0

lemma forward3Raw_comp_mul {R : Type*} [CommRing R] (H₀ H₁ l₀ q : Polynomial R) (P : JetPolys3 R) :
    forward3Raw H₁ q (forward3Raw H₀ l₀ P) = forward3Raw (H₀ * H₁) (l₀ + H₀ * q) P := by
  have hhom : (forward3Raw H₁ q).comp (forward3Raw H₀ l₀) = forward3Raw (H₀ * H₁) (l₀ + H₀ * q) := by
    apply MvPolynomial.algHom_ext
    intro j; fin_cases j
    · simp only [Fin.isValue, Fin.zero_eta, AlgHom.comp_apply, forward3Raw, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, map_add, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
        MvPolynomial.smul_eq_C_mul, mul_one]; ring
    · simp only [Fin.isValue, Fin.mk_one, AlgHom.comp_apply, forward3Raw, MvPolynomial.aeval_X,
        Matrix.cons_val_one, Matrix.cons_val, map_add, map_mul, MvPolynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul, mul_one,
        Polynomial.derivative_mul]; ring
    · simp only [Fin.isValue, Fin.reduceFinMk, AlgHom.comp_apply, forward3Raw, MvPolynomial.aeval_X,
        Matrix.cons_val, map_add, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
        MvPolynomial.smul_eq_C_mul, mul_one, Polynomial.derivative_mul, hasse2_add, hasse2_mul]; ring
    · simp only [Fin.isValue, Fin.reduceFinMk, AlgHom.comp_apply, forward3Raw, MvPolynomial.aeval_X,
        Matrix.cons_val, map_add, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
        MvPolynomial.smul_eq_C_mul, mul_one, Polynomial.derivative_mul, hasse2_mul,
        hasse3_add', hasse3_mul]; ring
  exact AlgHom.congr_fun hhom P

/-- Degree bound for `PoleFactor3.M`: if `R` has no common irreducible `X`-factor with `Dpole.block i`,
then `pf.M ∣ (Dpole.block i) ^ (degQ R hR + degV R hR)` and `pf.M.natDegree ≤ (rb + rj) * h`. -/
theorem PoleFactor3.M_natDegree_le {h Lpole : ℕ} {Dpole : PoleData h} {Crt : CRTLift Dpole}
    {i : Fin 2} {R : JetPolys3 L} (hR : R ≠ 0) (pf : PoleFactor3 Dpole Crt i Lpole R)
    (hprim : ∀ q : Polynomial L, Irreducible q → q ∣ Dpole.block i → ¬ (MvPolynomial.C q ∣ R)) :
    pf.M ∣ (Dpole.block i) ^ (degQ R hR + degV R hR) ∧
    pf.M.natDegree ≤ (degQ R hR + degV R hR) * h := by
  set H := Dpole.block i
  let inc : L →+* SeedField := algebraMap L SeedField
  let hF : Polynomial SeedField := H.map inc
  let lF : Polynomial SeedField := singleLift i Crt
  let Rraw : RawSource3 := MvPolynomial.map (Polynomial.mapRingHom inc) R
  have hfwd_eq : forward3Gen H lF (liftJet3 R) = forward3Raw hF lF Rraw := by
    rw [forward3Gen_eq_forward3Raw]
    congr 1; unfold liftJet3 liftPoly3 Rraw
    rw [MvPolynomial.mapAlgHom_apply, MvPolynomial.map_map]
    apply congrArg (fun φ => MvPolynomial.map φ R); apply RingHom.ext; intro q
    simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, RingHom.coe_coe,
      poly_mapAlgHom_apply, Polynomial.map_map]
    exact congrArg (fun φ : L →+* SeedField => q.map φ)
      (RingHom.ext fun c => (IsScalarTower.algebraMap_apply L SeedPoly SeedField c).symm)
  let N := degQ R hR + degV R hR
  have hsupp_fwd : ∀ Q : RawSource3, (∀ e ∈ Q.support, quadGrade e + quadJetOrder e ≤ N) →
      ∀ e ∈ (forward3Raw hF lF Q).support, quadGrade e + quadJetOrder e ≤ N := by
    have hmul_wt : ∀ (A B : RawSource3) (n₁ n₂ : ℕ),
        (∀ e ∈ A.support, quadGrade e + quadJetOrder e ≤ n₁) →
        (∀ e ∈ B.support, quadGrade e + quadJetOrder e ≤ n₂) →
        ∀ e ∈ (A * B).support, quadGrade e + quadJetOrder e ≤ n₁ + n₂ := by
      intro A B n₁ n₂ hA hB e he
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at he
      obtain ⟨⟨e₁, e₂⟩, hadd, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
      rw [Finset.mem_antidiagonal] at hadd
      have h1 := hA e₁ (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hnz))
      have h2 := hB e₂ (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hnz))
      rw [← hadd]; unfold quadGrade quadJetOrder at *; simp; omega
    have hpow_wt : ∀ (A : RawSource3) (k n : ℕ),
        (∀ e ∈ A.support, quadGrade e + quadJetOrder e ≤ n) →
        ∀ e ∈ (A ^ k).support, quadGrade e + quadJetOrder e ≤ k * n := by
      intro A k n hA
      induction k with
      | zero =>
        intro e he; rw [pow_zero] at he
        have he0 : e = 0 := by
          by_contra hne
          exact MvPolynomial.mem_support_iff.mp he
            (by rw [MvPolynomial.coeff_one, ite_eq_right_iff.mpr (fun h => (hne h.symm).elim)])
        subst he0; simp [quadGrade, quadJetOrder]
      | succ k ih => rw [pow_succ, Nat.succ_mul]; exact hmul_wt _ _ _ _ ih hA
    have hX_wt : ∀ j : Fin 4, ∀ e ∈ (forward3Raw hF lF (MvPolynomial.X j)).support,
        quadGrade e + quadJetOrder e ≤ j.val + 1 := by
      have hC_wt : ∀ p : Polynomial SeedField, ∀ e ∈ (MvPolynomial.C p : RawSource3).support,
          quadGrade e + quadJetOrder e ≤ 0 := by
        intro p e he; by_contra hgt
        have hne : e ≠ 0 := by intro h0; subst h0; simp [quadGrade, quadJetOrder] at hgt
        exact MvPolynomial.mem_support_iff.mp he
          (by rw [MvPolynomial.coeff_C, ite_eq_right_iff.mpr (fun h => (hne h.symm).elim)])
      have hCX_wt : ∀ (p : Polynomial SeedField) (r : Fin 4),
          ∀ e ∈ (MvPolynomial.C p * MvPolynomial.X r : RawSource3).support,
          quadGrade e + quadJetOrder e ≤ r.val + 1 := by
        intro p r e he
        have h1 : ∀ d ∈ (MvPolynomial.X r : RawSource3).support, quadGrade d + quadJetOrder d ≤ r.val + 1 := by
          intro d hd
          rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hd
          have hd_eq : d = Finsupp.single r 1 := by
            by_contra hne; exact hd (ite_eq_right_iff.mpr (fun h => (hne h.symm).elim))
          subst hd_eq; fin_cases r <;> simp [quadGrade, quadJetOrder]
        simpa using hmul_wt _ _ 0 (r.val + 1) (hC_wt p) h1 e he
      have hadd_wt : ∀ (A B : RawSource3) (n : ℕ),
          (∀ e ∈ A.support, quadGrade e + quadJetOrder e ≤ n) →
          (∀ e ∈ B.support, quadGrade e + quadJetOrder e ≤ n) →
          ∀ e ∈ (A + B).support, quadGrade e + quadJetOrder e ≤ n := by
        intro A B n hA hB e he
        rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h | h
        · exact hA e h
        · exact hB e h
      intro j; fin_cases j
      · change ∀ e ∈ (forward3Raw hF lF (MvPolynomial.X 0)).support, quadGrade e + quadJetOrder e ≤ 1
        have hx : forward3Raw hF lF (MvPolynomial.X 0) = MvPolynomial.C hF * MvPolynomial.X 0 + MvPolynomial.C lF := by
          unfold forward3Raw; rw [MvPolynomial.aeval_X]; rfl
        rw [hx]; exact hadd_wt _ _ 1 (hCX_wt _ 0) (fun e he => (hC_wt _ e he).trans (by omega))
      · change ∀ e ∈ (forward3Raw hF lF (MvPolynomial.X 1)).support, quadGrade e + quadJetOrder e ≤ 2
        have hx : forward3Raw hF lF (MvPolynomial.X 1) =
            MvPolynomial.C hF * MvPolynomial.X 1 + MvPolynomial.C hF.derivative * MvPolynomial.X 0 + MvPolynomial.C lF.derivative := by
          unfold forward3Raw; rw [MvPolynomial.aeval_X]; rfl
        rw [hx]
        exact hadd_wt _ _ 2
          (hadd_wt _ _ 2 (hCX_wt _ 1) (fun e he => (hCX_wt _ 0 e he).trans (by omega)))
          (fun e he => (hC_wt _ e he).trans (by omega))
      · change ∀ e ∈ (forward3Raw hF lF (MvPolynomial.X 2)).support, quadGrade e + quadJetOrder e ≤ 3
        have hx : forward3Raw hF lF (MvPolynomial.X 2) =
            MvPolynomial.C hF * MvPolynomial.X 2 + MvPolynomial.C hF.derivative * MvPolynomial.X 1 +
              MvPolynomial.C (hasse2 hF) * MvPolynomial.X 0 + MvPolynomial.C (hasse2 lF) := by
          unfold forward3Raw; rw [MvPolynomial.aeval_X]; rfl
        rw [hx]
        exact hadd_wt _ _ 3
          (hadd_wt _ _ 3
            (hadd_wt _ _ 3 (hCX_wt _ 2) (fun e he => (hCX_wt _ 1 e he).trans (by omega)))
            (fun e he => (hCX_wt _ 0 e he).trans (by omega)))
          (fun e he => (hC_wt _ e he).trans (by omega))
      · change ∀ e ∈ (forward3Raw hF lF (MvPolynomial.X 3)).support, quadGrade e + quadJetOrder e ≤ 4
        have hx : forward3Raw hF lF (MvPolynomial.X 3) =
            MvPolynomial.C hF * MvPolynomial.X 3 + MvPolynomial.C hF.derivative * MvPolynomial.X 2 +
              MvPolynomial.C (hasse2 hF) * MvPolynomial.X 1 + MvPolynomial.C (hasse3 hF) * MvPolynomial.X 0 +
              MvPolynomial.C (hasse3 lF) := by
          unfold forward3Raw; rw [MvPolynomial.aeval_X]; rfl
        rw [hx]
        exact hadd_wt _ _ 4
          (hadd_wt _ _ 4
            (hadd_wt _ _ 4
              (hadd_wt _ _ 4 (hCX_wt _ 3) (fun e he => (hCX_wt _ 2 e he).trans (by omega)))
              (fun e he => (hCX_wt _ 1 e he).trans (by omega)))
            (fun e he => (hCX_wt _ 0 e he).trans (by omega)))
          (fun e he => (hC_wt _ e he).trans (by omega))
    intro Q hQ e he
    rw [Q.as_sum, map_sum] at he
    obtain ⟨d, hd, hed⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum he)
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_four,
      map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow] at hed
    have hC0 : ∀ x ∈ (forward3Raw hF lF (MvPolynomial.C (Q.coeff d))).support,
        quadGrade x + quadJetOrder x ≤ 0 := by
      intro x hx
      have h1 : forward3Raw hF lF (MvPolynomial.C (Q.coeff d)) = MvPolynomial.C (Q.coeff d) := by
        unfold forward3Raw; rw [MvPolynomial.aeval_C]; rfl
      rw [h1] at hx; by_contra hgt
      have hne : x ≠ 0 := by intro h0; subst h0; simp [quadGrade, quadJetOrder] at hgt
      exact MvPolynomial.mem_support_iff.mp hx
        (by rw [MvPolynomial.coeff_C, ite_eq_right_iff.mpr (fun h => (hne h.symm).elim)])
    have hterm := hmul_wt _ _ 0 (d 0 * 1 + d 1 * 2 + d 2 * 3 + d 3 * 4) hC0
      (hmul_wt _ _ (d 0 * 1 + d 1 * 2 + d 2 * 3) (d 3 * 4)
        (hmul_wt _ _ (d 0 * 1 + d 1 * 2) (d 2 * 3)
          (hmul_wt _ _ (d 0 * 1) (d 1 * 2) (hpow_wt _ _ 1 (hX_wt 0)) (hpow_wt _ _ 2 (hX_wt 1)))
          (hpow_wt _ _ 3 (hX_wt 2)))
        (hpow_wt _ _ 4 (hX_wt 3))) e hed
    have hd_le := hQ d hd
    have hw_eq : d 0 * 1 + d 1 * 2 + d 2 * 3 + d 3 * 4 = quadGrade d + quadJetOrder d := by
      unfold quadGrade quadJetOrder; ring
    omega
  have hRraw_wt : ∀ e ∈ Rraw.support, quadGrade e + quadJetOrder e ≤ N := by
    intro e he
    rw [MvPolynomial.mem_support_iff] at he
    have heR : R.coeff e ≠ 0 := fun h0 => he (by dsimp only [Rraw]; rw [MvPolynomial.coeff_map, h0, map_zero])
    obtain ⟨a, ha⟩ := Polynomial.support_nonempty.mpr heR
    have hnz : coeff3 R e a ≠ 0 := Polynomial.mem_support_iff.mp ha
    have hq := QuadNodeRank.le_maxWeight (w := fun e _ => (quadGrade e : ℤ)) hR hnz
    have hv := QuadNodeRank.le_maxWeight (w := fun e _ => (quadJetOrder e : ℤ)) hR hnz
    unfold N degQ degV; omega
  obtain ⟨U, hU⟩ := pf.dvd_R
  rw [hfwd_eq] at hU
  have hU_wt : ∀ e ∈ U.support, quadGrade e + quadJetOrder e ≤ N := by
    intro e he
    have he_fwd : e ∈ (forward3Raw hF lF Rraw).support := by
      rw [hU, MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul]
      exact mul_ne_zero (pf.M_monic.map inc).ne_zero (MvPolynomial.mem_support_iff.mp he)
    exact hsupp_fwd Rraw hRraw_wt e he_fwd
  have hdvd_scaled : MvPolynomial.C (pf.M.map inc) ∣ MvPolynomial.C (hF ^ N) * Rraw :=
    forward3Raw_back_scaled (Dpole.monic i |>.map inc).ne_zero Rraw U (pf.M.map inc) N hU hU_wt
  have hM_dvd_pow : ∀ n (M0 : Polynomial L), M0.Monic → M0.natDegree = n → M0 ∣ H ^ Lpole →
      ∀ (P0 : Polynomial L), MvPolynomial.C (M0.map inc) ∣ MvPolynomial.C (P0.map inc) * Rraw →
      M0 ∣ P0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro M0 hM0_m hM0_deg hM0_dvd P0 hdvd
      by_cases h0 : n = 0
      · rw [Polynomial.eq_one_of_monic_natDegree_zero hM0_m (hM0_deg.trans h0)]; exact one_dvd _
      · have hnu : ¬ IsUnit M0 := by
          intro hu; obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp hu
          have := congrArg Polynomial.natDegree hc; rw [Polynomial.natDegree_C] at this; omega
        obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hM0_m.ne_zero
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
        have hqm_dvd_M0 : qm ∣ M0 := by
          obtain ⟨t, ht⟩ := hq_dvd
          exact ⟨Polynomial.C q.leadingCoeff * t, by dsimp only [qm]; linear_combination ht - q * t * hinv_C⟩
        obtain ⟨M1, hM1_eq⟩ := hqm_dvd_M0
        have hM1_monic : M1.Monic := by
          have hlc := congrArg Polynomial.leadingCoeff hM1_eq
          rw [Polynomial.leadingCoeff_mul, hqm_monic.leadingCoeff, one_mul, hM0_m.leadingCoeff] at hlc
          exact hlc.symm
        have hqm_pos : 0 < qm.natDegree := by
          by_contra hlt
          exact hqm_irr.not_isUnit
            ((Polynomial.eq_one_of_monic_natDegree_zero hqm_monic (by omega)) ▸ isUnit_one)
        have hM1_deg_lt : M1.natDegree < n := by
          have hdeg := congrArg Polynomial.natDegree hM1_eq
          rw [Polynomial.natDegree_mul hqm_monic.ne_zero hM1_monic.ne_zero, hM0_deg] at hdeg; omega
        have hqm_dvd_H : qm ∣ H :=
          (UniqueFactorizationMonoid.irreducible_iff_prime.mp hqm_irr).dvd_of_dvd_pow
            (dvd_trans ⟨M1, hM1_eq⟩ hM0_dvd)
        have hqm_not_Rraw : ¬ (MvPolynomial.C (qm.map inc) ∣ Rraw) := by
          intro hdvdR
          apply hprim qm hqm_irr hqm_dvd_H
          have hcoeff : ∀ e, qm ∣ R.coeff e := fun e => by
            obtain ⟨W0, hW0⟩ := hdvdR
            have hsf : qm.map inc ∣ (R.coeff e).map inc := by
              have hc := congrArg (fun X0 : RawSource3 => X0.coeff e) hW0
              rw [MvPolynomial.coeff_C_mul] at hc
              exact ⟨W0.coeff e, by rw [← hc]; dsimp only [Rraw]; rw [MvPolynomial.coeff_map, Polynomial.coe_mapRingHom]⟩
            have hrem : ((R.coeff e) %ₘ qm).map inc = 0 := by
              rw [Polynomial.map_modByMonic _ hqm_monic]
              exact (Polynomial.modByMonic_eq_zero_iff_dvd (hqm_monic.map inc)).mpr hsf
            exact (Polynomial.modByMonic_eq_zero_iff_dvd hqm_monic).mp
              (Polynomial.map_injective inc (algebraMap L SeedField).injective (hrem.trans (Polynomial.map_zero inc).symm))
          refine ⟨∑ e ∈ R.support, MvPolynomial.monomial e ((R.coeff e) /ₘ qm), ?_⟩
          apply MvPolynomial.ext; intro e
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
          simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
          split_ifs with he
          · have hdiv := Polynomial.modByMonic_add_div (R.coeff e) qm
            rw [(Polynomial.modByMonic_eq_zero_iff_dvd hqm_monic).mpr (hcoeff e), zero_add] at hdiv
            exact hdiv.symm
          · push Not at he; rw [he, mul_zero]
        have hqm_prime : Prime (MvPolynomial.C (qm.map inc) : RawSource3) :=
          prime_C_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp
            (irreducible_map_seedField hqm_irr))
        have hqm_dvd_prod : MvPolynomial.C (qm.map inc) ∣ MvPolynomial.C (P0.map inc) * Rraw :=
          dvd_trans ⟨MvPolynomial.C (M1.map inc), by rw [hM1_eq, Polynomial.map_mul, map_mul]⟩ hdvd
        have hqm_dvd_P0F : MvPolynomial.C (qm.map inc) ∣ MvPolynomial.C (P0.map inc) :=
          (hqm_prime.dvd_or_dvd hqm_dvd_prod).resolve_right hqm_not_Rraw
        have hqm_dvd_P0 : qm ∣ P0 := by
          obtain ⟨W0, hW0⟩ := hqm_dvd_P0F
          have hsf : qm.map inc ∣ P0.map inc := by
            have hc := congrArg (fun X0 : RawSource3 => X0.coeff 0) hW0
            rw [MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul, ite_eq_left_iff.mpr (fun h => (h rfl).elim)] at hc
            exact ⟨W0.coeff 0, hc⟩
          have hrem : (P0 %ₘ qm).map inc = 0 := by
            rw [Polynomial.map_modByMonic _ hqm_monic]
            exact (Polynomial.modByMonic_eq_zero_iff_dvd (hqm_monic.map inc)).mpr hsf
          exact (Polynomial.modByMonic_eq_zero_iff_dvd hqm_monic).mp
            (Polynomial.map_injective inc (algebraMap L SeedField).injective (hrem.trans (Polynomial.map_zero inc).symm))
        obtain ⟨P1, hP1⟩ := hqm_dvd_P0
        have hM1_dvd_prod : MvPolynomial.C (M1.map inc) ∣ MvPolynomial.C (P1.map inc) * Rraw := by
          obtain ⟨W0, hW0⟩ := hdvd
          have hM0_map : (MvPolynomial.C (M0.map inc) : RawSource3) =
              MvPolynomial.C (qm.map inc) * MvPolynomial.C (M1.map inc) := by
            rw [hM1_eq, Polynomial.map_mul, map_mul]
          have hP0_map : (MvPolynomial.C (P0.map inc) : RawSource3) =
              MvPolynomial.C (qm.map inc) * MvPolynomial.C (P1.map inc) := by
            rw [hP1, Polynomial.map_mul, map_mul]
          rw [hM0_map, hP0_map] at hW0
          have hqm_ne : (MvPolynomial.C (qm.map inc) : RawSource3) ≠ 0 :=
            MvPolynomial.C_ne_zero.mpr (hqm_monic.map inc).ne_zero
          refine ⟨W0, ?_⟩
          apply mul_left_cancel₀ hqm_ne
          calc MvPolynomial.C (qm.map inc) * (MvPolynomial.C (P1.map inc) * Rraw)
              = MvPolynomial.C (qm.map inc) * MvPolynomial.C (P1.map inc) * Rraw := (mul_assoc _ _ _).symm
            _ = MvPolynomial.C (qm.map inc) * MvPolynomial.C (M1.map inc) * W0 := hW0
            _ = MvPolynomial.C (qm.map inc) * (MvPolynomial.C (M1.map inc) * W0) := mul_assoc _ _ _
        have hM1_dvd_P1 : M1 ∣ P1 :=
          ih M1.natDegree hM1_deg_lt M1 hM1_monic rfl
            (dvd_trans ⟨qm, by rw [mul_comm, ← hM1_eq]⟩ hM0_dvd) P1 hM1_dvd_prod
        rw [hM1_eq, hP1]; exact mul_dvd_mul_left qm hM1_dvd_P1
  have hM_dvd : pf.M ∣ H ^ N :=
    hM_dvd_pow pf.M.natDegree pf.M pf.M_monic rfl ⟨pf.Q, pf.mul_eq.symm⟩ (H ^ N)
      (by rwa [Polynomial.map_pow])
  refine ⟨hM_dvd, ?_⟩
  have h1 := Polynomial.natDegree_le_of_dvd hM_dvd ((Dpole.monic i).pow N).ne_zero
  rwa [Polynomial.natDegree_pow, Dpole.degree i] at h1

/-! #### Coalescing-Safe `g = 0` 2-Pole & 1-Pole `V_sub` Dimension Upper Bounds -/

/-- Shifted weighted Order-3 jet space over any field `F` with NO underflow. -/
def quadSpaceShifted (F : Type*) [Field F] (k' W0 dQ B J C D : ℕ) : Submodule F (JetPolys3 F) where
  carrier := {P | (∀ e a, coeff3 P e a ≠ 0 → QuadBox B J C D e) ∧
    ∀ e a, coeff3 P e a ≠ 0 → a + dQ + k' * quadGrade e ≤ W0 + quadJetOrder e}
  zero_mem' := ⟨fun _ _ h => (h (coeff3_zero _ _)).elim, fun _ _ h => (h (coeff3_zero _ _)).elim⟩
  add_mem' := by
    rintro P Q ⟨hPb, hPw⟩ ⟨hQb, hQw⟩
    refine ⟨fun e a h => ?_, fun e a h => ?_⟩
    · rw [coeff3_add] at h
      by_cases h1 : coeff3 P e a = 0
      · rw [h1, zero_add] at h; exact hQb e a h
      · exact hPb e a h1
    · rw [coeff3_add] at h
      by_cases h1 : coeff3 P e a = 0
      · rw [h1, zero_add] at h; exact hQw e a h
      · exact hPw e a h1
  smul_mem' := by
    rintro c P ⟨hPb, hPw⟩
    refine ⟨fun e a h => hPb e a (right_ne_zero_of_mul (by simpa [coeff3_smul] using h)),
      fun e a h => hPw e a (right_ne_zero_of_mul (by simpa [coeff3_smul] using h))⟩

theorem finrank_quadSpaceShifted (F : Type*) [Field F] (k' W0 dQ B J C D : ℕ) :
    Module.Finite F (quadSpaceShifted F k' W0 dQ B J C D) ∧
    Module.finrank F (quadSpaceShifted F k' W0 dQ B J C D) =
      ∑ e ∈ quadBoxFinset B J C D, (W0 + quadJetOrder e + 1 - (dQ + k' * quadGrade e)) := by
  let S : Finset ((Fin 4 →₀ ℕ) × ℕ) :=
    (quadBoxFinset B J C D).biUnion fun e =>
      (Finset.range (W0 + quadJetOrder e + 1 - (dQ + k' * quadGrade e))).image fun a => (e, a)
  have hS_mem (ea : (Fin 4 →₀ ℕ) × ℕ) :
      ea ∈ S ↔ QuadBox B J C D ea.1 ∧ ea.2 + dQ + k' * quadGrade ea.1 ≤ W0 + quadJetOrder ea.1 := by
    rcases ea with ⟨e, a⟩
    simp only [S, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range, mem_quadBoxFinset_iff,
      Prod.mk.injEq]
    constructor
    · rintro ⟨e', he', a', ha', rfl, rfl⟩; exact ⟨he', by omega⟩
    · rintro ⟨he, hle⟩; exact ⟨e, he, a, by omega, rfl, rfl⟩
  let v : S → JetPolys3 F := fun p => mono3 p.1.1 p.1.2 (1 : F)
  have hv_mem : ∀ p : S, v p ∈ quadSpaceShifted F k' W0 dQ B J C D := by
    intro ⟨⟨e, a⟩, hp⟩
    rw [hS_mem] at hp
    refine ⟨fun e' a' hnz => ?_, fun e' a' hnz => ?_⟩
    · rw [coeff3_mono3] at hnz; split_ifs at hnz with h
      · rw [← h.1]; exact hp.1
      · exact (hnz rfl).elim
    · rw [coeff3_mono3] at hnz; split_ifs at hnz with h
      · rw [← h.1, ← h.2]; exact hp.2
      · exact (hnz rfl).elim
  have hv_li : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hcoeff := congrArg (fun P0 => coeff3 P0 i.1.1 i.1.2) hc
    rw [coeff3_zero, coeff3_sum, Finset.sum_eq_single i] at hcoeff
    · simpa [v, coeff3_smul, coeff3_mono3] using hcoeff
    · intro j _ hne
      rw [coeff3_smul, coeff3_mono3]
      split_ifs with h
      · exfalso; exact hne (Subtype.ext (Prod.ext h.1 h.2))
      · simp
    · intro hnot; exact (hnot (Finset.mem_univ i)).elim
  have hspan : Submodule.span F (Set.range v) = quadSpaceShifted F k' W0 dQ B J C D := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨p, rfl⟩; exact hv_mem p
    · intro P hP
      rw [jetPolys3_as_sum P]; apply Submodule.sum_mem; intro ea hea
      have hnz : coeff3 P ea.1 ea.2 ≠ 0 := mem_supp3_iff.mp hea
      have hpair : ea ∈ S := (hS_mem ea).mpr ⟨hP.1 ea.1 ea.2 hnz, hP.2 ea.1 ea.2 hnz⟩
      have hsmul : mono3 ea.1 ea.2 (coeff3 P ea.1 ea.2) = coeff3 P ea.1 ea.2 • v ⟨ea, hpair⟩ := by
        apply jetPolys3_ext; intro e' a'
        rw [coeff3_smul, coeff3_mono3, coeff3_mono3]; split_ifs <;> simp
      rw [hsmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨ea, hpair⟩, rfl⟩)
  have hfin : Module.Finite F (quadSpaceShifted F k' W0 dQ B J C D) := by
    rw [← hspan]; exact Module.Finite.span_of_finite F (Set.finite_range v)
  have hcard : S.card = ∑ e ∈ quadBoxFinset B J C D,
      (W0 + quadJetOrder e + 1 - (dQ + k' * quadGrade e)) := by
    unfold S
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.card_image_of_injective _ (fun a₁ a₂ h => congrArg Prod.snd h), Finset.card_range]
    · intro e₁ _ e₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx₁ hx₂
      rw [Finset.mem_image] at hx₁ hx₂
      obtain ⟨_, _, rfl⟩ := hx₁; obtain ⟨_, _, hEq⟩ := hx₂
      exact hne (congrArg Prod.fst hEq).symm
  refine ⟨hfin, ?_⟩
  rw [← hspan, finrank_span_eq_card hv_li, Fintype.card_coe, hcard]

lemma forward3Raw_mem_quadSpaceShifted {F : Type*} [Field F] {H l : Polynomial F}
    {dH k W0 B J C D : ℕ} (hdH : H.natDegree = dH) (hl : l = 0 ∨ l.natDegree < dH)
    (hk : dH + 3 ≤ k) {P : JetPolys3 F} (hP : P ∈ quadSpace (F := F) k W0 B J C D) :
    forward3Raw H l P ∈ quadSpaceShifted F (k - dH) W0 0 B J (min (C + D) (J / 2)) D := by
  let k' := k - dH
  have hk'3 : 3 ≤ k' := by omega
  have hmul : ∀ {B₁ J₁ C₁ D₁ W₁ B₂ J₂ C₂ D₂ W₂ : ℕ} {A₁ A₂ : JetPolys3 F},
      A₁ ∈ quadSpaceShifted F k' W₁ 0 B₁ J₁ C₁ D₁ →
      A₂ ∈ quadSpaceShifted F k' W₂ 0 B₂ J₂ C₂ D₂ →
      A₁ * A₂ ∈ quadSpaceShifted F k' (W₁ + W₂) 0 (B₁ + B₂) (J₁ + J₂) (C₁ + C₂) (D₁ + D₂) := by
    intro B₁ J₁ C₁ D₁ W₁ B₂ J₂ C₂ D₂ W₂ A₁ A₂ h₁ h₂
    have hsplit : ∀ e a, coeff3 (A₁ * A₂) e a ≠ 0 →
        ∃ e₁ e₂ a₁ a₂, e₁ + e₂ = e ∧ a₁ + a₂ = a ∧ coeff3 A₁ e₁ a₁ ≠ 0 ∧ coeff3 A₂ e₂ a₂ ≠ 0 := by
      intro e a hnz
      unfold coeff3 at hnz; rw [MvPolynomial.coeff_mul, Polynomial.finsetSum_coeff] at hnz
      obtain ⟨⟨e₁, e₂⟩, he, hnz1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
      rw [Finset.mem_antidiagonal] at he; rw [Polynomial.coeff_mul] at hnz1
      obtain ⟨⟨a₁, a₂⟩, ha, hnz2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz1
      rw [Finset.mem_antidiagonal] at ha
      exact ⟨e₁, e₂, a₁, a₂, he, ha, left_ne_zero_of_mul hnz2, right_ne_zero_of_mul hnz2⟩
    refine ⟨fun e a hnz => ?_, fun e a hnz => ?_⟩
    · obtain ⟨e₁, e₂, a₁, a₂, rfl, rfl, hnz1, hnz2⟩ := hsplit e a hnz
      obtain ⟨hb1B, hb1J, hb1C, hb1D⟩ := h₁.1 e₁ a₁ hnz1
      obtain ⟨hb2B, hb2J, hb2C, hb2D⟩ := h₂.1 e₂ a₂ hnz2
      exact ⟨by unfold quadGrade at *; simp; omega, by unfold quadJetOrder at *; simp; omega,
        by simp; omega, by simp; omega⟩
    · obtain ⟨e₁, e₂, a₁, a₂, rfl, rfl, hnz1, hnz2⟩ := hsplit e a hnz
      have w1 := h₁.2 e₁ a₁ hnz1; have w2 := h₂.2 e₂ a₂ hnz2
      have hq : quadGrade (e₁ + e₂) = quadGrade e₁ + quadGrade e₂ := by unfold quadGrade; simp; omega
      have hv : quadJetOrder (e₁ + e₂) = quadJetOrder e₁ + quadJetOrder e₂ := by unfold quadJetOrder; simp; omega
      rw [hq, hv, Nat.mul_add]; omega
  have hpow : ∀ {B₁ J₁ C₁ D₁ W₁ : ℕ} {A₁ : JetPolys3 F} (n : ℕ),
      A₁ ∈ quadSpaceShifted F k' W₁ 0 B₁ J₁ C₁ D₁ →
      A₁ ^ n ∈ quadSpaceShifted F k' (n * W₁) 0 (n * B₁) (n * J₁) (n * C₁) (n * D₁) := by
    intro B₁ J₁ C₁ D₁ W₁ A₁ n h₁
    induction n with
    | zero =>
      simp only [pow_zero, zero_mul]
      refine ⟨fun e a hnz => ?_, fun e a hnz => ?_⟩
      · have h1 : (1 : JetPolys3 F) = mono3 0 0 1 := by simp [mono3]
        rw [h1, coeff3_mono3] at hnz; split_ifs at hnz with h
        · rw [← h.1]; simp [QuadBox, quadGrade, quadJetOrder]
        · exact (hnz rfl).elim
      · have h1 : (1 : JetPolys3 F) = mono3 0 0 1 := by simp [mono3]
        rw [h1, coeff3_mono3] at hnz; split_ifs at hnz with h
        · rw [← h.1, ← h.2]; simp [quadGrade, quadJetOrder]
        · exact (hnz rfl).elim
    | succ n ih =>
      rw [pow_succ, Nat.succ_mul, Nat.succ_mul, Nat.succ_mul, Nat.succ_mul, Nat.succ_mul]
      exact hmul ih h₁
  have hmono_C : ∀ (p : Polynomial F) (W₁ B₁ J₁ C₁ D₁ : ℕ),
      (p ≠ 0 → p.natDegree ≤ W₁) →
      MvPolynomial.C p ∈ quadSpaceShifted F k' W₁ 0 B₁ J₁ C₁ D₁ := by
    intro p W₁ B₁ J₁ C₁ D₁ hp
    refine ⟨fun e a hnz => ?_, fun e a hnz => ?_⟩
    · have he0 : e = 0 := by
        by_contra hne; apply hnz; unfold coeff3
        rw [MvPolynomial.coeff_C, ite_eq_right_iff.mpr (fun h => (hne h.symm).elim)]; simp
      subst he0; simp [QuadBox, quadGrade, quadJetOrder]
    · have he0 : e = 0 := by
        by_contra hne; apply hnz; unfold coeff3
        rw [MvPolynomial.coeff_C, ite_eq_right_iff.mpr (fun h => (hne h.symm).elim)]; simp
      subst he0
      have hne : p ≠ 0 := fun h0 => hnz (by simp [h0])
      have ha : a ≤ p.natDegree := Polynomial.le_natDegree_of_ne_zero (by simpa [coeff3] using hnz)
      have := hp hne; simp [quadGrade, quadJetOrder]; omega
  have hmono_CX : ∀ (p : Polynomial F) (r : Fin 4) (W₁ B₁ J₁ C₁ D₁ : ℕ),
      (1 ≤ B₁) → (r.val ≤ J₁) → (r = 2 → 1 ≤ C₁) → (r = 3 → 1 ≤ D₁) →
      (p ≠ 0 → p.natDegree + k' ≤ W₁ + r.val) →
      MvPolynomial.C p * MvPolynomial.X r ∈ quadSpaceShifted F k' W₁ 0 B₁ J₁ C₁ D₁ := by
    intro p r W₁ B₁ J₁ C₁ D₁ hB1 hJ1 hC1 hD1 hp
    refine ⟨fun e a hnz => ?_, fun e a hnz => ?_⟩
    · have he : e = Finsupp.single r 1 := by
        by_contra hne; apply hnz; unfold coeff3
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, ite_eq_right_iff.mpr (fun h => (hne h.symm).elim),
          mul_zero, Polynomial.coeff_zero]
      subst he; fin_cases r <;> simp [QuadBox, quadGrade, quadJetOrder] at * <;> omega
    · have he : e = Finsupp.single r 1 := by
        by_contra hne; apply hnz; unfold coeff3
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, ite_eq_right_iff.mpr (fun h => (hne h.symm).elim),
          mul_zero, Polynomial.coeff_zero]
      subst he
      have hpa : p.coeff a ≠ 0 := by
        simpa [coeff3, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X] using hnz
      have hne : p ≠ 0 := fun h0 => hpa (by simp [h0])
      have ha : a ≤ p.natDegree := Polynomial.le_natDegree_of_ne_zero hpa
      have hle := hp hne
      fin_cases r <;> simp [quadGrade, quadJetOrder] at * <;> omega
  have hdeg1 : H.derivative ≠ 0 → 1 ≤ dH := fun hne => by
    by_contra hlt
    have h0 : H.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C] at hne
    exact hne rfl
  have hdeg2 : hasse2 H ≠ 0 → 2 ≤ dH := fun hne => by
    by_contra hlt
    have hH1 : H = Polynomial.C (H.coeff 0) + Polynomial.C (H.coeff 1) * Polynomial.X := by
      ext n; rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | hn
      · simp
      · simp
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp [Polynomial.coeff_C, Polynomial.coeff_X, show n ≠ 0 by omega, show 1 ≠ n by omega]
    rw [hH1, hasse2_add, hasse2_C, zero_add, hasse2_mul, hasse2_C, hasse2_X, Polynomial.derivative_C] at hne
    simp only [mul_zero, zero_mul, add_zero] at hne; exact hne rfl
  have hdeg3 : hasse3 H ≠ 0 → 3 ≤ dH := fun hne => by
    by_contra hlt
    have hH2 : H = Polynomial.C (H.coeff 0) + Polynomial.C (H.coeff 1) * Polynomial.X +
        Polynomial.C (H.coeff 2) * Polynomial.X ^ 2 := by
      ext n; rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | rfl | hn
      · simp
      · simp
      · simp [Polynomial.coeff_X_pow]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp [Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_X_pow,
          show n ≠ 0 by omega, show 1 ≠ n by omega, show n ≠ 2 by omega]
    rw [hH2, hasse3_add', hasse3_add', hasse3_C', zero_add, hasse3_mul, hasse3_mul, sq, hasse3_mul,
      hasse3_C', hasse3_X', hasse2_C, hasse2_X, Polynomial.derivative_C, Polynomial.derivative_X] at hne
    simp only [mul_zero, zero_mul, add_zero, Polynomial.derivative_C, hasse2_C, hasse3_C'] at hne
    exact hne rfl
  have hX0 : forward3Raw H l (MvPolynomial.X 0) ∈ quadSpaceShifted F k' k 0 1 0 0 0 := by
    have heq : forward3Raw H l (MvPolynomial.X 0) = MvPolynomial.C H * MvPolynomial.X 0 + MvPolynomial.C l := by
      unfold forward3Raw; rw [MvPolynomial.aeval_X]; rfl
    rw [heq]
    refine Submodule.add_mem _ (hmono_CX H 0 k 1 0 0 0 le_rfl le_rfl (by decide) (by decide)
      (fun _ => by omega)) (hmono_C l k 1 0 0 0 fun hne => ?_)
    rcases hl with rfl | hlt
    · exact (hne rfl).elim
    · omega
  have hX1 : forward3Raw H l (MvPolynomial.X 1) ∈ quadSpaceShifted F k' (k - 1) 0 1 1 0 0 := by
    have heq : forward3Raw H l (MvPolynomial.X 1) =
        MvPolynomial.C H * MvPolynomial.X 1 + MvPolynomial.C H.derivative * MvPolynomial.X 0 + MvPolynomial.C l.derivative := by
      unfold forward3Raw; rw [MvPolynomial.aeval_X]; rfl
    rw [heq]
    refine Submodule.add_mem _ (Submodule.add_mem _
      (hmono_CX H 1 (k - 1) 1 1 0 0 le_rfl le_rfl (by decide) (by decide) (fun _ => by omega))
      (hmono_CX H.derivative 0 (k - 1) 1 1 0 0 le_rfl (by omega) (by decide) (by decide) fun hne => by
        have := Polynomial.natDegree_derivative_le (p := H); have := hdeg1 hne; dsimp only [k']; omega))
      (hmono_C l.derivative (k - 1) 1 1 0 0 fun hne => by
        have h1 := Polynomial.natDegree_derivative_le (p := l)
        rcases hl with rfl | hlt
        · simp at hne
        · omega)
  have hX2 : forward3Raw H l (MvPolynomial.X 2) ∈ quadSpaceShifted F k' (k - 2) 0 1 2 1 0 := by
    have heq : forward3Raw H l (MvPolynomial.X 2) =
        MvPolynomial.C H * MvPolynomial.X 2 + MvPolynomial.C H.derivative * MvPolynomial.X 1 +
          MvPolynomial.C (hasse2 H) * MvPolynomial.X 0 + MvPolynomial.C (hasse2 l) := by
      unfold forward3Raw; rw [MvPolynomial.aeval_X]; rfl
    rw [heq]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (hmono_CX H 2 (k - 2) 1 2 1 0 le_rfl le_rfl (fun _ => le_rfl) (by decide) (fun _ => by omega))
      (hmono_CX H.derivative 1 (k - 2) 1 2 1 0 le_rfl (by omega) (by decide) (by decide) fun hne => by
        have := Polynomial.natDegree_derivative_le (p := H); have := hdeg1 hne; dsimp only [k']; omega))
      (hmono_CX (hasse2 H) 0 (k - 2) 1 2 1 0 le_rfl (by omega) (by decide) (by decide) fun hne => by
        have := hasse2_natDegree_le H; have := hdeg2 hne; dsimp only [k']; omega))
      (hmono_C (hasse2 l) (k - 2) 1 2 1 0 fun hne => by
        have h1 := hasse2_natDegree_le l
        rcases hl with rfl | hlt
        · simp [hasse2] at hne
        · omega)
  have hX3 : forward3Raw H l (MvPolynomial.X 3) ∈ quadSpaceShifted F k' (k - 3) 0 1 3 1 1 := by
    have heq : forward3Raw H l (MvPolynomial.X 3) =
        MvPolynomial.C H * MvPolynomial.X 3 + MvPolynomial.C H.derivative * MvPolynomial.X 2 +
          MvPolynomial.C (hasse2 H) * MvPolynomial.X 1 + MvPolynomial.C (hasse3 H) * MvPolynomial.X 0 +
          MvPolynomial.C (hasse3 l) := by
      unfold forward3Raw; rw [MvPolynomial.aeval_X]; rfl
    rw [heq]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (hmono_CX H 3 (k - 3) 1 3 1 1 le_rfl le_rfl (by decide) (fun _ => le_rfl) (fun _ => by omega))
      (hmono_CX H.derivative 2 (k - 3) 1 3 1 1 le_rfl (by omega) (fun _ => le_rfl) (by decide) fun hne => by
        have := Polynomial.natDegree_derivative_le (p := H); have := hdeg1 hne; dsimp only [k']; omega))
      (hmono_CX (hasse2 H) 1 (k - 3) 1 3 1 1 le_rfl (by omega) (by decide) (by decide) fun hne => by
        have := hasse2_natDegree_le H; have := hdeg2 hne; dsimp only [k']; omega))
      (hmono_CX (hasse3 H) 0 (k - 3) 1 3 1 1 le_rfl (by omega) (by decide) (by decide) fun hne => by
        have := hasse3_natDegree_le H; have := hdeg3 hne; dsimp only [k']; omega))
      (hmono_C (hasse3 l) (k - 3) 1 3 1 1 fun hne => by
        have h1 := hasse3_natDegree_le l
        rcases hl with rfl | hlt
        · simp [hasse3] at hne
        · omega)
  have hmono_in : ∀ {B₁ J₁ C₁ D₁ W₁ : ℕ} {Q : JetPolys3 F},
      Q ∈ quadSpaceShifted F k' W₁ 0 B₁ J₁ C₁ D₁ →
      B₁ ≤ B → J₁ ≤ J → C₁ ≤ C + D → D₁ ≤ D → W₁ ≤ W0 →
      Q ∈ quadSpaceShifted F k' W0 0 B J (min (C + D) (J / 2)) D := by
    intro B₁ J₁ C₁ D₁ W₁ Q hQ hB1 hJ1 hC1 hD1 hW1
    refine ⟨fun e a hnz => ?_, fun e a hnz => (hQ.2 e a hnz).trans (by omega)⟩
    have hb := hQ.1 e a hnz
    have he2J : e 2 ≤ J / 2 := by have := hb.2.1; unfold quadJetOrder at this; omega
    exact ⟨hb.1.trans hB1, hb.2.1.trans hJ1, le_min (hb.2.2.1.trans hC1) he2J, hb.2.2.2.trans hD1⟩
  rw [jetPolys3_as_sum P, map_sum]
  apply Submodule.sum_mem; intro ea hea
  have hnz : coeff3 P ea.1 ea.2 ≠ 0 := mem_supp3_iff.mp hea
  have hbox := hP.1 ea.1 ea.2 hnz
  have hwt := hP.2 ea.1 ea.2 hnz
  rw [mono3_decomp, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]
  have hC_ea : forward3Raw H l (MvPolynomial.C (Polynomial.monomial ea.2 (coeff3 P ea.1 ea.2))) ∈
      quadSpaceShifted F k' ea.2 0 0 0 0 0 := by
    have h1 : forward3Raw H l (MvPolynomial.C (Polynomial.monomial ea.2 (coeff3 P ea.1 ea.2))) =
        MvPolynomial.C (Polynomial.monomial ea.2 (coeff3 P ea.1 ea.2)) := by
      unfold forward3Raw; rw [MvPolynomial.aeval_C]; rfl
    rw [h1]
    exact hmono_C _ ea.2 0 0 0 0 (fun _ => Polynomial.natDegree_monomial_le _)
  have hprod := hmul hC_ea (hmul (hmul (hmul (hpow (ea.1 0) hX0) (hpow (ea.1 1) hX1))
    (hpow (ea.1 2) hX2)) (hpow (ea.1 3) hX3))
  have hW_sum : ea.2 + (ea.1 0 * k + ea.1 1 * (k - 1) + ea.1 2 * (k - 2) + ea.1 3 * (k - 3)) ≤ W0 := by
    have h1 : ea.1 1 * (k - 1) + ea.1 1 = ea.1 1 * k := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
    have h2 : ea.1 2 * (k - 2) + 2 * ea.1 2 = ea.1 2 * k := by
      calc ea.1 2 * (k - 2) + 2 * ea.1 2 = ea.1 2 * (k - 2) + ea.1 2 * 2 := by ring
        _ = ea.1 2 * ((k - 2) + 2) := (Nat.mul_add _ _ _).symm
        _ = ea.1 2 * k := by rw [Nat.sub_add_cancel (by omega)]
    have h3 : ea.1 3 * (k - 3) + 3 * ea.1 3 = ea.1 3 * k := by
      calc ea.1 3 * (k - 3) + 3 * ea.1 3 = ea.1 3 * (k - 3) + ea.1 3 * 3 := by ring
        _ = ea.1 3 * ((k - 3) + 3) := (Nat.mul_add _ _ _).symm
        _ = ea.1 3 * k := by rw [Nat.sub_add_cancel (by omega)]
    unfold quadGrade quadJetOrder at hwt
    have hkmul : k * (ea.1 0 + ea.1 1 + ea.1 2 + ea.1 3) =
        ea.1 0 * k + ea.1 1 * k + ea.1 2 * k + ea.1 3 * k := by ring
    omega
  refine hmono_in hprod ?_ ?_ ?_ ?_ hW_sum
  · have := hbox.1; unfold quadGrade at this; omega
  · have := hbox.2.1; unfold quadJetOrder at this; omega
  · have := hbox.2.2.1; have := hbox.2.2.2; omega
  · have := hbox.2.2.2; omega

private lemma div_monic_mem_quadSpaceShifted {F : Type*} [Field F] {k' W0 B J C D : ℕ}
    {Q : Polynomial F} (hQ : Q.Monic) {G : JetPolys3 F}
    (hQG : MvPolynomial.C Q * G ∈ quadSpaceShifted F k' W0 0 B J C D) :
    G ∈ quadSpaceShifted F k' W0 Q.natDegree B J C D := by
  refine ⟨fun e a hnz => ?_, fun e a hnz => ?_⟩
  · have hGe_ne : G.coeff e ≠ 0 := fun h0 => hnz (by simp [coeff3, h0])
    have hQGe_ne : (Q * G.coeff e) ≠ 0 := mul_ne_zero hQ.ne_zero hGe_ne
    have hld_nz : coeff3 (MvPolynomial.C Q * G) e (Q * G.coeff e).natDegree ≠ 0 := by
      unfold coeff3; rw [MvPolynomial.coeff_C_mul]; exact Polynomial.leadingCoeff_ne_zero.mpr hQGe_ne
    exact hQG.1 e _ hld_nz
  · have hGe_ne : G.coeff e ≠ 0 := fun h0 => hnz (by simp [coeff3, h0])
    have ha_le : a ≤ (G.coeff e).natDegree := Polynomial.le_natDegree_of_ne_zero hnz
    have hQGe_ne : (Q * G.coeff e) ≠ 0 := mul_ne_zero hQ.ne_zero hGe_ne
    have hdeg_mul : (Q * G.coeff e).natDegree = Q.natDegree + (G.coeff e).natDegree :=
      Polynomial.natDegree_mul hQ.ne_zero hGe_ne
    have hld_nz : coeff3 (MvPolynomial.C Q * G) e (Q * G.coeff e).natDegree ≠ 0 := by
      unfold coeff3; rw [MvPolynomial.coeff_C_mul]; exact Polynomial.leadingCoeff_ne_zero.mpr hQGe_ne
    have hwt := hQG.2 e (Q * G.coeff e).natDegree hld_nz
    omega

private lemma infinite_baseField : Infinite BaseField :=
  Infinite.of_injective (fun n : ℕ => algebraMap (Polynomial L) BaseField (Polynomial.X ^ n))
    (fun m n h => by
      have h1 := IsFractionRing.injective (Polynomial L) BaseField h
      have h2 := congrArg Polynomial.natDegree h1
      simpa using h2)

private lemma exists_distinct_nonroots (f : Polynomial L) (hf : f ≠ 0) (n : ℕ) :
    ∃ α : Fin n → BaseField, Function.Injective α ∧
      ∀ k : Fin n, f.eval₂ ((algebraMap (Polynomial L) BaseField).comp Polynomial.C) (α k) ≠ 0 := by
  let ιL : L →+* BaseField := (algebraMap (Polynomial L) BaseField).comp Polynomial.C
  have : Infinite BaseField := infinite_baseField
  let fB : Polynomial BaseField := f.map ιL
  have hfB : fB ≠ 0 := by
    intro h0; exact hf (Polynomial.map_injective ιL
      ((IsFractionRing.injective (Polynomial L) BaseField).comp Polynomial.C_injective)
      (h0.trans (Polynomial.map_zero ιL).symm))
  let bad : Set BaseField := {x | fB.eval x = 0}
  have hbad_fin : bad.Finite := (fB.roots.toFinset.finite_toSet).subset fun x hx => by
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hfB]; exact hx
  have hinf : (badᶜ : Set BaseField).Infinite := by
    simpa [Set.sdiff_eq, Set.univ_inter] using Set.Infinite.sdiff Set.infinite_univ hbad_fin
  have : Infinite {x : BaseField // x ∉ bad} := hinf.to_subtype
  let e := Infinite.natEmbedding {x : BaseField // x ∉ bad}
  refine ⟨fun k => (e k.val).1, fun k₁ k₂ h => Fin.ext (e.injective (Subtype.ext h)), fun k => ?_⟩
  have hne : fB.eval (e k.val).1 ≠ 0 := (e k.val).2
  simpa [fB, Polynomial.eval_map] using hne

private lemma grid_eval_seed_injective {F : Type} [Field F] {A₀ A₁ : ℕ}
    (α : Fin (A₀ + 1) → F) (β : Fin (A₁ + 1) → F)
    (hα : Function.Injective α) (hβ : Function.Injective β)
    {s : Seed F} (hs : ∀ u, ¬ RectParam A₀ A₁ u → s.coeff u = 0)
    (hev : ∀ a b, MvPolynomial.eval ![α a, β b] s = 0) : s = 0 := by
  let slice (j : ℕ) : Polynomial F :=
    ∑ i ∈ Finset.range (A₀ + 1),
      Polynomial.monomial i (s.coeff (Finsupp.single 0 i + Finsupp.single 1 j))
  have hslice_deg (j : ℕ) : (slice j).natDegree ≤ A₀ := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    exact (Polynomial.natDegree_monomial_le _).trans (by rw [Finset.mem_range] at hi; omega)
  have hpoly_ev (a : Fin (A₀ + 1)) (b : Fin (A₁ + 1)) :
      (∑ j ∈ Finset.range (A₁ + 1), Polynomial.monomial j ((slice j).eval (α a))).eval (β b) =
        MvPolynomial.eval ![α a, β b] s := by
    change (Polynomial.evalRingHom (β b)) (∑ j ∈ Finset.range (A₁ + 1),
      Polynomial.monomial j ((slice j).eval (α a))) = _
    rw [map_sum]
    have hLHS : ∑ j ∈ Finset.range (A₁ + 1),
        (Polynomial.evalRingHom (β b)) (Polynomial.monomial j ((slice j).eval (α a))) =
        ∑ j ∈ Finset.range (A₁ + 1), ∑ i ∈ Finset.range (A₀ + 1),
          s.coeff (Finsupp.single 0 i + Finsupp.single 1 j) * (α a) ^ i * (β b) ^ j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      change (Polynomial.monomial j ((slice j).eval (α a))).eval (β b) = _
      rw [Polynomial.eval_monomial]
      change ((Polynomial.evalRingHom (α a)) (slice j)) * (β b) ^ j = _
      dsimp only [slice]; rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (Polynomial.monomial i _).eval (α a) * (β b) ^ j = _
      rw [Polynomial.eval_monomial]
    rw [hLHS]
    conv_rhs => rw [s.as_sum, map_sum]
    let Rset : Finset Exponent :=
      ((Finset.range (A₀ + 1)) ×ˢ (Finset.range (A₁ + 1))).image fun p =>
        Finsupp.single 0 p.1 + Finsupp.single 1 p.2
    have hsub : s.support ⊆ Rset := by
      intro u hu
      have hr : RectParam A₀ A₁ u := by
        by_contra hnot; exact MvPolynomial.mem_support_iff.mp hu (hs u hnot)
      obtain ⟨hu0, hu1⟩ := hr
      rw [Finset.mem_image]
      refine ⟨(u 0, u 1), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_range.mpr (by omega)⟩, ?_⟩
      ext k; fin_cases k <;> simp
    rw [Finset.sum_subset hsub (fun u _ hu => by simp [MvPolynomial.notMem_support_iff.mp hu])]
    rw [Finset.sum_image (by
      intro p₁ _ p₂ _ hEq
      have h0 := congrArg (fun f : Exponent => f 0) hEq
      have h1 := congrArg (fun f : Exponent => f 1) hEq
      exact Prod.ext (by simpa using h0) (by simpa using h1)), Finset.sum_product_right]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by intro k; simp), Fin.prod_univ_two]
    simp [mul_assoc]
  have hslice_zero_at : ∀ a : Fin (A₀ + 1), ∀ j ∈ Finset.range (A₁ + 1), (slice j).eval (α a) = 0 := by
    intro a
    let g : Polynomial F := ∑ j ∈ Finset.range (A₁ + 1), Polynomial.monomial j ((slice j).eval (α a))
    have hg_deg : g.natDegree ≤ A₁ :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj =>
        (Polynomial.natDegree_monomial_le _).trans (by rw [Finset.mem_range] at hj; omega)
    have hg0 : g = 0 := by
      by_contra hne
      have hsub : (Finset.univ.image β) ⊆ g.roots.toFinset := by
        intro x hx; rw [Finset.mem_image] at hx; obtain ⟨b, _, rfl⟩ := hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def, hpoly_ev, hev]
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hβ, Finset.card_univ, Fintype.card_fin] at hcard
      have hle := (Multiset.toFinset_card_le g.roots).trans (Polynomial.card_roots' g)
      omega
    intro j hj
    have hc := congrArg (fun q : Polynomial F => q.coeff j) hg0
    rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hc
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq', hj, ↓reduceIte] at hc
    exact hc
  have hslice_eq0 : ∀ j ∈ Finset.range (A₁ + 1), slice j = 0 := by
    intro j hj
    by_contra hne
    have hsub : (Finset.univ.image α) ⊆ (slice j).roots.toFinset := by
      intro x hx; rw [Finset.mem_image] at hx; obtain ⟨a, _, rfl⟩ := hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      exact hslice_zero_at a j hj
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hα, Finset.card_univ, Fintype.card_fin] at hcard
    have hle := (Multiset.toFinset_card_le (slice j).roots).trans (Polynomial.card_roots' (slice j))
    have := hslice_deg j; omega
  apply MvPolynomial.ext; intro u; rw [AddMonoidAlgebra.coeff_zero]
  by_cases hr : RectParam A₀ A₁ u
  · obtain ⟨hu0, hu1⟩ := hr
    have hu : Finsupp.single 0 (u 0) + Finsupp.single 1 (u 1) = u := by ext k; fin_cases k <;> simp
    have hc := congrArg (fun q : Polynomial F => q.coeff (u 0))
      (hslice_eq0 (u 1) (Finset.mem_range.mpr (by omega)))
    rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hc
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_range,
      show u 0 < A₀ + 1 by omega, ↓reduceIte, hu] at hc
    exact hc
  · exact hs u hr

/-- Pure Gaussian-elimination base-change linear-independence lemma (no `Algebra` or `Basis` needed). -/
private lemma baseChange_matrix_eq_zero {K_ext α : Type} [Field K_ext] (ι : L →+* K_ext) :
    ∀ {n : ℕ} (f : Fin n → α → L),
      (∀ a : Fin n → L, (∀ x : α, ∑ r : Fin n, a r * f r x = 0) → ∀ r, a r = 0) →
      ∀ c : Fin n → K_ext, (∀ x : α, ∑ r : Fin n, c r * ι (f r x) = 0) → ∀ r, c r = 0
  | 0, _, _, _, _, r => Fin.elim0 r
  | n + 1, f, hf_li, c, hc, r => by
    by_cases hc0 : c 0 = 0
    · have hc' : ∀ x : α, ∑ j : Fin n, c j.succ * ι (f j.succ x) = 0 := fun x => by
        have hx := hc x; rw [Fin.sum_univ_succ, hc0, zero_mul, zero_add] at hx; exact hx
      have hf' : ∀ a : Fin n → L, (∀ x : α, ∑ j : Fin n, a j * f j.succ x = 0) → ∀ j, a j = 0 := fun a ha j => by
        let a' : Fin (n + 1) → L := Fin.cons 0 a
        have ha' : ∀ x : α, ∑ r : Fin (n + 1), a' r * f r x = 0 := fun x => by
          rw [Fin.sum_univ_succ]; simp [a', ha x]
        simpa [a'] using hf_li a' ha' j.succ
      have hall := baseChange_matrix_eq_zero ι (fun j => f j.succ) hf' (fun j => c j.succ) hc'
      refine Fin.cases hc0 hall r
    · have hex : ∃ x₀ : α, f 0 x₀ ≠ 0 := by
        by_contra hall; push Not at hall
        have h0 := hf_li (Pi.single 0 1) (fun x => by
          rw [Fin.sum_univ_succ, Pi.single_eq_same, hall x, mul_zero, zero_add]
          exact Finset.sum_eq_zero fun j _ => by rw [Pi.single_eq_of_ne (Fin.succ_ne_zero j), zero_mul]) 0
        simp at h0
      obtain ⟨x₀, hx₀⟩ := hex
      let g : Fin n → α → L := fun j x => f j.succ x - (f j.succ x₀ * (f 0 x₀)⁻¹) * f 0 x
      have hg_li : ∀ a : Fin n → L, (∀ x : α, ∑ j : Fin n, a j * g j x = 0) → ∀ j, a j = 0 := fun a ha j => by
        let a0 : L := -(∑ i : Fin n, a i * (f i.succ x₀ * (f 0 x₀)⁻¹))
        let a' : Fin (n + 1) → L := Fin.cons a0 a
        have ha' : ∀ x : α, ∑ r : Fin (n + 1), a' r * f r x = 0 := fun x => by
          rw [Fin.sum_univ_succ]
          have h1 := ha x
          simp only [g, mul_sub, Finset.sum_sub_distrib] at h1
          have h2 : ∑ i : Fin n, a i * (f i.succ x₀ * (f 0 x₀)⁻¹ * f 0 x) =
              (∑ i : Fin n, a i * (f i.succ x₀ * (f 0 x₀)⁻¹)) * f 0 x := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
          simp only [a', Fin.cons_zero, Fin.cons_succ, a0]
          rw [neg_mul]; linear_combination h1 + h2
        simpa [a'] using hf_li a' ha' j.succ
      have hc0_eq : c 0 = -(∑ j : Fin n, c j.succ * ι (f j.succ x₀ * (f 0 x₀)⁻¹)) := by
        have hx := hc x₀; rw [Fin.sum_univ_succ] at hx
        have hι0 : ι (f 0 x₀) ≠ 0 := (map_ne_zero ι).mpr hx₀
        have hinv : ι (f 0 x₀) * ι (f 0 x₀)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx₀, map_one]
        have hmul : (c 0 * ι (f 0 x₀) + ∑ j : Fin n, c j.succ * ι (f j.succ x₀)) * ι (f 0 x₀)⁻¹ = 0 := by
          rw [hx, zero_mul]
        rw [add_mul, mul_assoc, hinv, mul_one, Finset.sum_mul] at hmul
        have hsum : ∑ j : Fin n, c j.succ * ι (f j.succ x₀) * ι (f 0 x₀)⁻¹ =
            ∑ j : Fin n, c j.succ * ι (f j.succ x₀ * (f 0 x₀)⁻¹) := by
          refine Finset.sum_congr rfl fun j _ => by rw [map_mul, mul_assoc]
        rw [hsum] at hmul; linear_combination hmul
      have hcg : ∀ x : α, ∑ j : Fin n, c j.succ * ι (g j x) = 0 := fun x => by
        have hx := hc x; rw [Fin.sum_univ_succ, hc0_eq] at hx
        have hsum : ∑ j : Fin n, c j.succ * ι (g j x) =
            (∑ j : Fin n, c j.succ * ι (f j.succ x)) -
            (∑ j : Fin n, c j.succ * ι (f j.succ x₀ * (f 0 x₀)⁻¹)) * ι (f 0 x) := by
          simp only [g, map_sub, map_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
          congr 1; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hsum]; linear_combination hx
      have hsucc := baseChange_matrix_eq_zero ι g hg_li (fun j => c j.succ) hcg
      have hc0_zero : c 0 = 0 := by rw [hc0_eq]; simp [hsucc]
      exact (hc0 hc0_zero).elim

set_option maxSynthPendingDepth 16 in
/-- Shared `L`-to-extension-field linear-independence helper: if `v : Fin n → Source3` is `L`-linearly
independent, then any `K_ext`-linear combination of `baseChange3 (v r)` that vanishes has all
coefficients zero. -/
private lemma baseChange3_sum_eq_zero_imp {K_ext : Type} [Field K_ext] (ι : L →+* K_ext)
    {n : ℕ} (v : Fin n → Source3) (hv : LinearIndependent L v) (c : Fin n → K_ext)
    (hc : ∑ r : Fin n, c r •
      (MvPolynomial.map (Polynomial.mapRingHom (MvPolynomial.map ι)) (v r) : TrueSource3 K_ext) = 0) :
    ∀ r : Fin n, c r = 0 := by
  let baseChange3 : Source3 →+* TrueSource3 K_ext :=
    MvPolynomial.map (Polynomial.mapRingHom (MvPolynomial.map ι))
  let f : Fin n → ((Fin 4 →₀ ℕ) × ℕ × Exponent) → L := fun r idx => coeffAt3 (v r) idx.1 idx.2.1 idx.2.2
  have hf_li : ∀ a : Fin n → L, (∀ idx, ∑ r : Fin n, a r * f r idx = 0) → ∀ r, a r = 0 := by
    intro a ha
    apply Fintype.linearIndependent_iff.mp hv a
    apply source3_ext; intro e d u; rw [coeffAt3_zero]
    have hcoeff_sum : ∀ (t : Finset (Fin n)),
        coeffAt3 (∑ r ∈ t, a r • v r) e d u = ∑ r ∈ t, a r * coeffAt3 (v r) e d u := by
      intro t; induction t using Finset.induction_on with
      | empty => simp
      | insert r t hr ih =>
        rw [Finset.sum_insert hr, Finset.sum_insert hr, coeffAt3_add, coeffAt3_smul, ih]
    rw [hcoeff_sum]; exact ha (e, d, u)
  have hcf : ∀ idx : (Fin 4 →₀ ℕ) × ℕ × Exponent, ∑ r : Fin n, c r * ι (f r idx) = 0 := by
    rintro ⟨e, d, u⟩
    have hsc_sum : ∀ (t : Finset (Fin n)),
        sourceCoeff3 (∑ r ∈ t, c r • baseChange3 (v r)) e d u =
          ∑ r ∈ t, c r * ι (coeffAt3 (v r) e d u) := by
      intro t; induction t using Finset.induction_on with
      | empty => simp [sourceCoeff3]
      | insert r t hr ih =>
        rw [Finset.sum_insert hr, Finset.sum_insert hr]
        have h1 : sourceCoeff3 (c r • baseChange3 (v r)) e d u = c r * ι (coeffAt3 (v r) e d u) := by
          simp only [sourceCoeff3, baseChange3, coeffAt3, MvPolynomial.coeff_smul,
            AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, MvPolynomial.coeff_map,
            Polynomial.coe_mapRingHom, Polynomial.coeff_map]
        have hadd : ∀ P₁ P₂ : TrueSource3 K_ext,
            sourceCoeff3 (P₁ + P₂) e d u = sourceCoeff3 P₁ e d u + sourceCoeff3 P₂ e d u := by
          intro P₁ P₂; simp [sourceCoeff3]
        rw [hadd, h1, ih]
    rw [← hsc_sum Finset.univ, hc]; simp [sourceCoeff3]
  exact baseChange_matrix_eq_zero ι f hf_li c hcf

set_option maxSynthPendingDepth 16 in
/-- Coalescing-safe 2-pole `V_sub` dimension upper bound over `BaseField`. -/
theorem finrank_sub_pole_le_two_pole {h B_s J_s C_s D_s A₀ A₁ k W_s : ℕ}
    {Dpole : PoleData h} (Crt : CRTLift Dpole)
    (hlo : 0 < h) (hk : 2 * h + 3 ≤ k) (hW : 0 < W_s)
    {Q₀ Q₁ : Polynomial L} (hQ₀ : Q₀.Monic) (hQ₁ : Q₁.Monic) (hcopQ : IsCoprime Q₀ Q₁)
    {U_sub : Submodule L Source3}
    (hAmb : U_sub ≤ QuadWeightedAmbient B_s J_s C_s D_s A₀ A₁ k W_s)
    (hP0 : ∀ H ∈ U_sub, MvPolynomial.C (Q₀.map (algebraMap L SeedField)) ∣
      forward3Gen (Dpole.block 0) (singleLift 0 Crt) H)
    (hP1 : ∀ H ∈ U_sub, MvPolynomial.C (Q₁.map (algebraMap L SeedField)) ∣
      forward3Gen (Dpole.block 1) (singleLift 1 Crt) H) :
    Module.finrank L U_sub ≤
      (A₀ + 1) * (A₁ + 1) *
        ∑ e ∈ quadBoxFinset B_s J_s (min (C_s + D_s) (J_s / 2)) D_s,
          (W_s + quadJetOrder e - (Q₀.natDegree + Q₁.natDegree + (k - 2 * h) * quadGrade e)) := by
  let ιL : L →+* BaseField := (algebraMap (Polynomial L) BaseField).comp Polynomial.C
  have hιL_inj : Function.Injective ιL :=
    (IsFractionRing.injective (Polynomial L) BaseField).comp Polynomial.C_injective
  have ⟨hfin_Amb, _⟩ := quadWeightedAmbient_finite_and_finrank B_s J_s C_s D_s A₀ A₁ k W_s
  have : Module.Finite L (QuadWeightedAmbient B_s J_s C_s D_s A₀ A₁ k W_s) := hfin_Amb
  have : Module.Finite L U_sub :=
    Module.Finite.of_injective (Submodule.inclusion hAmb) (Submodule.inclusion_injective hAmb)
  obtain ⟨α, hα_inj, hα_ne⟩ := exists_distinct_nonroots (Crt.denominator 0) (Crt.denominator_ne_zero 0) (A₀ + 1)
  obtain ⟨β, hβ_inj, hβ_ne⟩ := exists_distinct_nonroots (Crt.denominator 1) (Crt.denominator_ne_zero 1) (A₁ + 1)
  let H₀ : Polynomial BaseField := (Dpole.block 0).map ιL
  let H₁ : Polynomial BaseField := (Dpole.block 1).map ιL
  let H₀₁ : Polynomial BaseField := H₀ * H₁
  have hH₀_m : H₀.Monic := (Dpole.monic 0).map ιL
  have hH₁_m : H₁.Monic := (Dpole.monic 1).map ιL
  have hH₀₁_m : H₀₁.Monic := hH₀_m.mul hH₁_m
  have hH₀₁_deg : H₀₁.natDegree = 2 * h := by
    rw [Polynomial.natDegree_mul hH₀_m.ne_zero hH₁_m.ne_zero,
      Polynomial.natDegree_map_eq_of_injective hιL_inj,
      Polynomial.natDegree_map_eq_of_injective hιL_inj, Dpole.degree 0, Dpole.degree 1]; omega
  obtain ⟨u₀, u₁, hu_bez⟩ := Dpole.coprime.map (Polynomial.mapRingHom ιL)
  rw [Polynomial.coe_mapRingHom] at hu_bez
  let liftF0 (a : Fin (A₀ + 1)) : Polynomial BaseField :=
    ((Crt.denominator 0).eval₂ ιL (α a))⁻¹ •
      (Crt.numerator 0).map (Polynomial.eval₂RingHom ιL (α a))
  let liftF1 (b : Fin (A₁ + 1)) : Polynomial BaseField :=
    ((Crt.denominator 1).eval₂ ιL (β b))⁻¹ •
      (Crt.numerator 1).map (Polynomial.eval₂RingHom ιL (β b))
  let liftCRT (p : Fin (A₀ + 1) × Fin (A₁ + 1)) : Polynomial BaseField :=
    (u₁ * H₁ * liftF0 p.1 + u₀ * H₀ * liftF1 p.2) %ₘ H₀₁
  have hliftCRT_deg (p : Fin (A₀ + 1) × Fin (A₁ + 1)) :
      liftCRT p = 0 ∨ (liftCRT p).natDegree < 2 * h := by
    by_cases h0 : liftCRT p = 0
    · exact Or.inl h0
    · right
      have hlt := Polynomial.degree_modByMonic_lt (u₁ * H₁ * liftF0 p.1 + u₀ * H₀ * liftF1 p.2) hH₀₁_m
      rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hH₀₁_m.ne_zero, hH₀₁_deg] at hlt
      exact WithBot.coe_lt_coe.mp hlt
  let Q₀₁ : Polynomial BaseField := (Q₀ * Q₁).map ιL
  have hQ₀₁_m : Q₀₁.Monic := (hQ₀.mul hQ₁).map ιL
  have hQ₀₁_deg : Q₀₁.natDegree = Q₀.natDegree + Q₁.natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective hιL_inj,
      Polynomial.natDegree_mul hQ₀.ne_zero hQ₁.ne_zero]
  let W_F := quadSpaceShifted BaseField (k - 2 * h) (W_s - 1) Q₀₁.natDegree B_s J_s
    (min (C_s + D_s) (J_s / 2)) D_s
  let baseChange3 : Source3 →+* TrueSource3 BaseField :=
    MvPolynomial.map (Polynomial.mapRingHom (MvPolynomial.map ιL))
  let evGrid (p : Fin (A₀ + 1) × Fin (A₁ + 1)) : TrueSource3 BaseField →ₐ[BaseField] JetPolys3 BaseField :=
    MvPolynomial.mapAlgHom (R := BaseField) (Polynomial.mapAlgHom (MvPolynomial.aeval ![α p.1, β p.2]))
  let Φ (p : Fin (A₀ + 1) × Fin (A₁ + 1)) : TrueSource3 BaseField →ₗ[BaseField] JetPolys3 BaseField :=
    ((forward3Raw H₀₁ (liftCRT p)).restrictScalars BaseField).toLinearMap.comp (evGrid p).toLinearMap
  have hmem_WF : ∀ H ∈ U_sub, ∀ p : Fin (A₀ + 1) × Fin (A₁ + 1),
      ∃ G ∈ W_F, Φ p (baseChange3 H) = MvPolynomial.C Q₀₁ * G := by
    intro H hH p
    let evF : SeedPoly →+* BaseField := MvPolynomial.eval₂Hom ιL ![α p.1, β p.2]
    have hev_eq : evGrid p (baseChange3 H) = MvPolynomial.map (Polynomial.mapRingHom evF) H := by
      have hhom : (evGrid p).toRingHom.comp baseChange3 = MvPolynomial.map (Polynomial.mapRingHom evF) := by
        apply MvPolynomial.ringHom_ext
        · intro q
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, evGrid,
            baseChange3, MvPolynomial.map_C, MvPolynomial.mapAlgHom_apply,
            Polynomial.coe_mapRingHom, poly_mapAlgHom_apply, Polynomial.map_map]
          congr 1; apply congrArg (fun φ : SeedPoly →+* BaseField => q.map φ)
          apply MvPolynomial.ringHom_ext
          · intro c; simp [evF]
          · intro j; simp [evF]
        · intro j; simp [evGrid, baseChange3]
      exact RingHom.congr_fun hhom H
    have hcomp_ev : evF.comp MvPolynomial.C = ιL := by ext c; simp [evF]
    have h0_dvd : MvPolynomial.C (Q₀.map ιL) ∣ forward3Raw H₀ (liftF0 p.1) (evGrid p (baseChange3 H)) := by
      rw [hev_eq]
      have h := specialize_pole_field Crt 0 hQ₀ ιL evF hcomp_ev (by simpa [evF] using hα_ne p.1) (hP0 H hH)
      simpa [evF, H₀, liftF0] using h
    have h1_dvd : MvPolynomial.C (Q₁.map ιL) ∣ forward3Raw H₁ (liftF1 p.2) (evGrid p (baseChange3 H)) := by
      rw [hev_eq]
      have h := specialize_pole_field Crt 1 hQ₁ ιL evF hcomp_ev (by simpa [evF] using hβ_ne p.2) (hP1 H hH)
      simpa [evF, H₁, liftF1] using h
    have hCRT_0 : H₀ ∣ liftCRT p - liftF0 p.1 := by
      have hmod := Polynomial.modByMonic_add_div (u₁ * H₁ * liftF0 p.1 + u₀ * H₀ * liftF1 p.2) H₀₁
      have hbez' : u₁ * H₁ = 1 - u₀ * H₀ := by linear_combination hu_bez
      exact ⟨u₀ * (liftF1 p.2 - liftF0 p.1) - H₁ * ((u₁ * H₁ * liftF0 p.1 + u₀ * H₀ * liftF1 p.2) /ₘ H₀₁),
        by linear_combination hmod + liftF0 p.1 * hbez'⟩
    have hCRT_1 : H₁ ∣ liftCRT p - liftF1 p.2 := by
      have hmod := Polynomial.modByMonic_add_div (u₁ * H₁ * liftF0 p.1 + u₀ * H₀ * liftF1 p.2) H₀₁
      have hbez' : u₀ * H₀ = 1 - u₁ * H₁ := by linear_combination hu_bez
      exact ⟨u₁ * (liftF0 p.1 - liftF1 p.2) - H₀ * ((u₁ * H₁ * liftF0 p.1 + u₀ * H₀ * liftF1 p.2) /ₘ H₀₁),
        by linear_combination hmod + liftF1 p.2 * hbez'⟩
    obtain ⟨q₀, hq₀⟩ := hCRT_0
    obtain ⟨q₁, hq₁⟩ := hCRT_1
    have hQ0_crt : MvPolynomial.C (Q₀.map ιL) ∣ Φ p (baseChange3 H) := by
      have hcomp := forward3Raw_comp_mul H₀ H₁ (liftF0 p.1) q₀ (evGrid p (baseChange3 H))
      rw [show liftF0 p.1 + H₀ * q₀ = liftCRT p by linear_combination -hq₀] at hcomp
      change MvPolynomial.C (Q₀.map ιL) ∣ forward3Raw H₀₁ (liftCRT p) (evGrid p (baseChange3 H))
      rw [← hcomp]
      have hd := map_dvd (forward3Raw H₁ q₀) h0_dvd
      have hC_fix : forward3Raw H₁ q₀ (MvPolynomial.C (Q₀.map ιL)) = MvPolynomial.C (Q₀.map ιL) := by
        unfold forward3Raw; rw [MvPolynomial.aeval_C]; rfl
      rwa [hC_fix] at hd
    have hQ1_crt : MvPolynomial.C (Q₁.map ιL) ∣ Φ p (baseChange3 H) := by
      have hcomp := forward3Raw_comp_mul H₁ H₀ (liftF1 p.2) q₁ (evGrid p (baseChange3 H))
      rw [show liftF1 p.2 + H₁ * q₁ = liftCRT p by linear_combination -hq₁, mul_comm H₁ H₀] at hcomp
      change MvPolynomial.C (Q₁.map ιL) ∣ forward3Raw H₀₁ (liftCRT p) (evGrid p (baseChange3 H))
      rw [← hcomp]
      have hd := map_dvd (forward3Raw H₀ q₁) h1_dvd
      have hC_fix : forward3Raw H₀ q₁ (MvPolynomial.C (Q₁.map ιL)) = MvPolynomial.C (Q₁.map ιL) := by
        unfold forward3Raw; rw [MvPolynomial.aeval_C]; rfl
      rwa [hC_fix] at hd
    have hcop_raw : IsCoprime (MvPolynomial.C (Q₀.map ιL) : JetPolys3 BaseField)
        (MvPolynomial.C (Q₁.map ιL)) := (hcopQ.map (Polynomial.mapRingHom ιL)).map MvPolynomial.C
    have hQ01_dvd : MvPolynomial.C Q₀₁ ∣ Φ p (baseChange3 H) := by
      rw [show Q₀₁ = Q₀.map ιL * Q₁.map ιL from Polynomial.map_mul ιL, map_mul]
      exact hcop_raw.mul_dvd hQ0_crt hQ1_crt
    obtain ⟨G, hG⟩ := hQ01_dvd
    have hev_mem : evGrid p (baseChange3 H) ∈ quadSpace (F := BaseField) k (W_s - 1) B_s J_s C_s D_s := by
      rw [hev_eq]
      refine ⟨fun e a hnz => ?_, fun e a hnz => ?_⟩
      · have hne : (H.coeff e).coeff a ≠ 0 := fun h0 => hnz (by
          unfold coeff3; rw [MvPolynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map, h0, map_zero])
        obtain ⟨u, hu⟩ := MvPolynomial.support_nonempty.mpr hne
        have hel : QuadBox B_s J_s C_s D_s e ∧ RectParam A₀ A₁ u ∧
            a + k * quadGrade e < W_s + quadJetOrder e := by
          by_contra hnot; exact MvPolynomial.mem_support_iff.mp hu (hAmb hH e a u hnot)
        exact hel.1
      · have hne : (H.coeff e).coeff a ≠ 0 := fun h0 => hnz (by
          unfold coeff3; rw [MvPolynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map, h0, map_zero])
        obtain ⟨u, hu⟩ := MvPolynomial.support_nonempty.mpr hne
        have hel : QuadBox B_s J_s C_s D_s e ∧ RectParam A₀ A₁ u ∧
            a + k * quadGrade e < W_s + quadJetOrder e := by
          by_contra hnot; exact MvPolynomial.mem_support_iff.mp hu (hAmb hH e a u hnot)
        omega
    have hfwd_mem : MvPolynomial.C Q₀₁ * G ∈ quadSpaceShifted BaseField (k - 2 * h) (W_s - 1) 0
        B_s J_s (min (C_s + D_s) (J_s / 2)) D_s := by
      rw [← hG]
      exact forward3Raw_mem_quadSpaceShifted hH₀₁_deg (hliftCRT_deg p) hk hev_mem
    exact ⟨G, div_monic_mem_quadSpaceShifted hQ₀₁_m hfwd_mem, hG⟩
  let b := Module.finBasis L U_sub
  let n := Module.finrank L U_sub
  let Gvec (r : Fin n) (p : Fin (A₀ + 1) × Fin (A₁ + 1)) : W_F :=
    ⟨(hmem_WF (b r).1 (b r).2 p).choose, (hmem_WF (b r).1 (b r).2 p).choose_spec.1⟩
  have hGvec_spec (r : Fin n) (p : Fin (A₀ + 1) × Fin (A₁ + 1)) :
      Φ p (baseChange3 (b r).1) = MvPolynomial.C Q₀₁ * (Gvec r p).1 :=
    (hmem_WF (b r).1 (b r).2 p).choose_spec.2
  have hli_v : LinearIndependent L (fun r : Fin n => (b r).1) :=
    b.linearIndependent.map' (Submodule.subtype U_sub) (Submodule.ker_subtype U_sub)
  have hli_F : LinearIndependent BaseField Gvec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let P_F : TrueSource3 BaseField := ∑ r : Fin n, c r • baseChange3 (b r).1
    have hP_rect : ∀ e a u, ¬ RectParam A₀ A₁ u → sourceCoeff3 P_F e a u = 0 := by
      intro e a u hu
      have hsc_sum : ∀ (s : Finset (Fin n)),
          sourceCoeff3 (∑ r ∈ s, c r • baseChange3 (b r).1) e a u =
            ∑ r ∈ s, c r * ιL (coeffAt3 (b r).1 e a u) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp [sourceCoeff3]
        | insert r s hr ih =>
          rw [Finset.sum_insert hr, Finset.sum_insert hr]
          have h1 : sourceCoeff3 (c r • baseChange3 (b r).1) e a u = c r * ιL (coeffAt3 (b r).1 e a u) := by
            simp only [sourceCoeff3, baseChange3, coeffAt3, MvPolynomial.coeff_smul,
              AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, MvPolynomial.coeff_map,
              Polynomial.coe_mapRingHom, Polynomial.coeff_map]
          have hadd : ∀ P₁ P₂ : TrueSource3 BaseField,
              sourceCoeff3 (P₁ + P₂) e a u = sourceCoeff3 P₁ e a u + sourceCoeff3 P₂ e a u := by
            intro P₁ P₂; simp [sourceCoeff3]
          rw [hadd, h1, ih]
      rw [hsc_sum]
      exact Finset.sum_eq_zero fun r _ => by
        rw [hAmb (b r).2 e a u (fun h => hu h.2.1), map_zero, mul_zero]
    have hΦ_zero : ∀ p : Fin (A₀ + 1) × Fin (A₁ + 1), Φ p P_F = 0 := by
      intro p; dsimp only [P_F]; rw [map_sum]
      have hsum_eq : ∑ r : Fin n, Φ p (c r • baseChange3 (b r).1) =
          MvPolynomial.C Q₀₁ * ∑ r : Fin n, c r • (Gvec r p).1 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
        rw [map_smul, hGvec_spec r p, mul_smul_comm]
      rw [hsum_eq]
      have hval : (∑ r : Fin n, c r • (Gvec r p).1) = 0 := by
        have := congrArg Subtype.val (congrFun hc p)
        simpa [Finset.sum_apply, Submodule.coe_sum] using this
      rw [hval, mul_zero]
    have hPF0 : P_F = 0 := by
      apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a
      apply grid_eval_seed_injective α β hα_inj hβ_inj (fun u hu => hP_rect e a u hu)
      intro a0 b0
      have h0 := forward3Raw_injective hH₀₁_m.ne_zero
        ((hΦ_zero (a0, b0)).trans (map_zero (forward3Raw H₀₁ (liftCRT (a0, b0)))).symm)
      have hc0 := congrArg (fun X0 : JetPolys3 BaseField => coeff3 X0 e a) h0
      change (Polynomial.map (MvPolynomial.aeval ![α a0, β b0]).toRingHom (P_F.coeff e)).coeff a = 0 at hc0
      rw [Polynomial.coeff_map] at hc0
      exact hc0
    exact baseChange3_sum_eq_zero_imp ιL (fun r : Fin n => (b r).1) hli_v c hPF0
  obtain ⟨hfin_WF, hdim_WF⟩ := finrank_quadSpaceShifted BaseField (k - 2 * h) (W_s - 1) Q₀₁.natDegree
    B_s J_s (min (C_s + D_s) (J_s / 2)) D_s
  have : Module.Finite BaseField W_F := hfin_WF
  have hle := hli_F.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, smul_eq_mul, hdim_WF, hQ₀₁_deg] at hle
  refine hle.trans_eq ?_
  congr 1; refine Finset.sum_congr rfl fun e _ => ?_; omega

set_option maxSynthPendingDepth 16 in
/-- Coalescing-safe 1-pole `V_sub` dimension upper bound over `BaseField`. -/
theorem finrank_sub_pole_le_one_pole {h B_s J_s C_s D_s A₀ k W_s : ℕ}
    {Dpole : PoleData h} (Crt : CRTLift Dpole)
    (hlo : 0 < h) (hk : h + 3 ≤ k) (hW : 0 < W_s)
    {Q₀ : Polynomial L} (hQ₀ : Q₀.Monic)
    {U_sub : Submodule L Source3}
    (hAmb : U_sub ≤ QuadWeightedAmbient B_s J_s C_s D_s A₀ 0 k W_s)
    (hP0 : ∀ H ∈ U_sub, MvPolynomial.C (Q₀.map (algebraMap L SeedField)) ∣
      forward3Gen (Dpole.block 0) (singleLift 0 Crt) H) :
    Module.finrank L U_sub ≤
      (A₀ + 1) *
        ∑ e ∈ quadBoxFinset B_s J_s (min (C_s + D_s) (J_s / 2)) D_s,
          (W_s + quadJetOrder e - (Q₀.natDegree + (k - h) * quadGrade e)) := by
  let ιL : L →+* BaseField := (algebraMap (Polynomial L) BaseField).comp Polynomial.C
  have hιL_inj : Function.Injective ιL :=
    (IsFractionRing.injective (Polynomial L) BaseField).comp Polynomial.C_injective
  have ⟨hfin_Amb, _⟩ := quadWeightedAmbient_finite_and_finrank B_s J_s C_s D_s A₀ 0 k W_s
  have : Module.Finite L (QuadWeightedAmbient B_s J_s C_s D_s A₀ 0 k W_s) := hfin_Amb
  have : Module.Finite L U_sub :=
    Module.Finite.of_injective (Submodule.inclusion hAmb) (Submodule.inclusion_injective hAmb)
  obtain ⟨α, hα_inj, hα_ne⟩ := exists_distinct_nonroots (Crt.denominator 0) (Crt.denominator_ne_zero 0) (A₀ + 1)
  let β : Fin 1 → BaseField := fun _ => 0
  have hβ_inj : Function.Injective β := fun x y _ => Subsingleton.elim x y
  let H₀ : Polynomial BaseField := (Dpole.block 0).map ιL
  have hH₀_m : H₀.Monic := (Dpole.monic 0).map ιL
  have hH₀_deg : H₀.natDegree = h := by
    rw [Polynomial.natDegree_map_eq_of_injective hιL_inj, Dpole.degree 0]
  let liftF0 (a : Fin (A₀ + 1)) : Polynomial BaseField :=
    ((Crt.denominator 0).eval₂ ιL (α a))⁻¹ •
      (Crt.numerator 0).map (Polynomial.eval₂RingHom ιL (α a))
  let liftRed (a : Fin (A₀ + 1)) : Polynomial BaseField := liftF0 a %ₘ H₀
  have hliftRed_deg (a : Fin (A₀ + 1)) : liftRed a = 0 ∨ (liftRed a).natDegree < h := by
    by_cases h0 : liftRed a = 0
    · exact Or.inl h0
    · right
      have hlt := Polynomial.degree_modByMonic_lt (liftF0 a) hH₀_m
      rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hH₀_m.ne_zero, hH₀_deg] at hlt
      exact WithBot.coe_lt_coe.mp hlt
  let Q₀B : Polynomial BaseField := Q₀.map ιL
  have hQ₀B_m : Q₀B.Monic := hQ₀.map ιL
  have hQ₀B_deg : Q₀B.natDegree = Q₀.natDegree := Polynomial.natDegree_map_eq_of_injective hιL_inj Q₀
  let W_F := quadSpaceShifted BaseField (k - h) (W_s - 1) Q₀B.natDegree B_s J_s
    (min (C_s + D_s) (J_s / 2)) D_s
  let baseChange3 : Source3 →+* TrueSource3 BaseField :=
    MvPolynomial.map (Polynomial.mapRingHom (MvPolynomial.map ιL))
  let evGrid (a : Fin (A₀ + 1)) : TrueSource3 BaseField →ₐ[BaseField] JetPolys3 BaseField :=
    MvPolynomial.mapAlgHom (R := BaseField) (Polynomial.mapAlgHom (MvPolynomial.aeval ![α a, (0 : BaseField)]))
  let Φ (a : Fin (A₀ + 1)) : TrueSource3 BaseField →ₗ[BaseField] JetPolys3 BaseField :=
    ((forward3Raw H₀ (liftRed a)).restrictScalars BaseField).toLinearMap.comp (evGrid a).toLinearMap
  have hmem_WF : ∀ H ∈ U_sub, ∀ a : Fin (A₀ + 1),
      ∃ G ∈ W_F, Φ a (baseChange3 H) = MvPolynomial.C Q₀B * G := by
    intro H hH a
    let evF : SeedPoly →+* BaseField := MvPolynomial.eval₂Hom ιL ![α a, (0 : BaseField)]
    have hev_eq : evGrid a (baseChange3 H) = MvPolynomial.map (Polynomial.mapRingHom evF) H := by
      have hhom : (evGrid a).toRingHom.comp baseChange3 = MvPolynomial.map (Polynomial.mapRingHom evF) := by
        apply MvPolynomial.ringHom_ext
        · intro q
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, evGrid,
            baseChange3, MvPolynomial.map_C, MvPolynomial.mapAlgHom_apply,
            Polynomial.coe_mapRingHom, poly_mapAlgHom_apply, Polynomial.map_map]
          congr 1; apply congrArg (fun φ : SeedPoly →+* BaseField => q.map φ)
          apply MvPolynomial.ringHom_ext
          · intro c; simp [evF]
          · intro j; simp [evF]
        · intro j; simp [evGrid, baseChange3]
      exact RingHom.congr_fun hhom H
    have hcomp_ev : evF.comp MvPolynomial.C = ιL := by ext c; simp [evF]
    have h0_dvd : MvPolynomial.C Q₀B ∣ forward3Raw H₀ (liftF0 a) (evGrid a (baseChange3 H)) := by
      rw [hev_eq]
      have h := specialize_pole_field Crt 0 hQ₀ ιL evF hcomp_ev (by simpa [evF] using hα_ne a) (hP0 H hH)
      simpa [evF, H₀, liftF0, Q₀B] using h
    have hred_dvd : MvPolynomial.C Q₀B ∣ Φ a (baseChange3 H) := by
      let q := -(liftF0 a /ₘ H₀)
      have hcomp := forward3Raw_comp_mul H₀ 1 (liftF0 a) q (evGrid a (baseChange3 H))
      have hmod := Polynomial.modByMonic_add_div (liftF0 a) H₀
      rw [mul_one, show liftF0 a + H₀ * q = liftRed a by dsimp only [q, liftRed]; linear_combination -hmod] at hcomp
      change MvPolynomial.C Q₀B ∣ forward3Raw H₀ (liftRed a) (evGrid a (baseChange3 H))
      rw [← hcomp]
      have hd := map_dvd (forward3Raw 1 q) h0_dvd
      have hC_fix : forward3Raw 1 q (MvPolynomial.C Q₀B) = MvPolynomial.C Q₀B := by
        unfold forward3Raw; rw [MvPolynomial.aeval_C]; rfl
      rwa [hC_fix] at hd
    obtain ⟨G, hG⟩ := hred_dvd
    have hev_mem : evGrid a (baseChange3 H) ∈ quadSpace (F := BaseField) k (W_s - 1) B_s J_s C_s D_s := by
      rw [hev_eq]
      refine ⟨fun e c hnz => ?_, fun e c hnz => ?_⟩
      · have hne : (H.coeff e).coeff c ≠ 0 := fun h0 => hnz (by
          unfold coeff3; rw [MvPolynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map, h0, map_zero])
        obtain ⟨u, hu⟩ := MvPolynomial.support_nonempty.mpr hne
        have hel : QuadBox B_s J_s C_s D_s e ∧ RectParam A₀ 0 u ∧
            c + k * quadGrade e < W_s + quadJetOrder e := by
          by_contra hnot; exact MvPolynomial.mem_support_iff.mp hu (hAmb hH e c u hnot)
        exact hel.1
      · have hne : (H.coeff e).coeff c ≠ 0 := fun h0 => hnz (by
          unfold coeff3; rw [MvPolynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map, h0, map_zero])
        obtain ⟨u, hu⟩ := MvPolynomial.support_nonempty.mpr hne
        have hel : QuadBox B_s J_s C_s D_s e ∧ RectParam A₀ 0 u ∧
            c + k * quadGrade e < W_s + quadJetOrder e := by
          by_contra hnot; exact MvPolynomial.mem_support_iff.mp hu (hAmb hH e c u hnot)
        omega
    have hfwd_mem : MvPolynomial.C Q₀B * G ∈ quadSpaceShifted BaseField (k - h) (W_s - 1) 0
        B_s J_s (min (C_s + D_s) (J_s / 2)) D_s := by
      rw [← hG]
      exact forward3Raw_mem_quadSpaceShifted hH₀_deg (hliftRed_deg a) hk hev_mem
    exact ⟨G, div_monic_mem_quadSpaceShifted hQ₀B_m hfwd_mem, hG⟩
  let b := Module.finBasis L U_sub
  let n := Module.finrank L U_sub
  let Gvec (r : Fin n) (a : Fin (A₀ + 1)) : W_F :=
    ⟨(hmem_WF (b r).1 (b r).2 a).choose, (hmem_WF (b r).1 (b r).2 a).choose_spec.1⟩
  have hGvec_spec (r : Fin n) (a : Fin (A₀ + 1)) :
      Φ a (baseChange3 (b r).1) = MvPolynomial.C Q₀B * (Gvec r a).1 :=
    (hmem_WF (b r).1 (b r).2 a).choose_spec.2
  have hli_v : LinearIndependent L (fun r : Fin n => (b r).1) :=
    b.linearIndependent.map' (Submodule.subtype U_sub) (Submodule.ker_subtype U_sub)
  have hli_F : LinearIndependent BaseField Gvec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let P_F : TrueSource3 BaseField := ∑ r : Fin n, c r • baseChange3 (b r).1
    have hP_rect : ∀ e d u, ¬ RectParam A₀ 0 u → sourceCoeff3 P_F e d u = 0 := by
      intro e d u hu
      have hsc_sum : ∀ (s : Finset (Fin n)),
          sourceCoeff3 (∑ r ∈ s, c r • baseChange3 (b r).1) e d u =
            ∑ r ∈ s, c r * ιL (coeffAt3 (b r).1 e d u) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp [sourceCoeff3]
        | insert r s hr ih =>
          rw [Finset.sum_insert hr, Finset.sum_insert hr]
          have h1 : sourceCoeff3 (c r • baseChange3 (b r).1) e d u = c r * ιL (coeffAt3 (b r).1 e d u) := by
            simp only [sourceCoeff3, baseChange3, coeffAt3, MvPolynomial.coeff_smul,
              AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, MvPolynomial.coeff_map,
              Polynomial.coe_mapRingHom, Polynomial.coeff_map]
          have hadd : ∀ P₁ P₂ : TrueSource3 BaseField,
              sourceCoeff3 (P₁ + P₂) e d u = sourceCoeff3 P₁ e d u + sourceCoeff3 P₂ e d u := by
            intro P₁ P₂; simp [sourceCoeff3]
          rw [hadd, h1, ih]
      rw [hsc_sum]
      exact Finset.sum_eq_zero fun r _ => by
        rw [hAmb (b r).2 e d u (fun h => hu h.2.1), map_zero, mul_zero]
    have hΦ_zero : ∀ a : Fin (A₀ + 1), Φ a P_F = 0 := by
      intro a; dsimp only [P_F]; rw [map_sum]
      have hsum_eq : ∑ r : Fin n, Φ a (c r • baseChange3 (b r).1) =
          MvPolynomial.C Q₀B * ∑ r : Fin n, c r • (Gvec r a).1 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
        rw [map_smul, hGvec_spec r a, mul_smul_comm]
      rw [hsum_eq]
      have hval : (∑ r : Fin n, c r • (Gvec r a).1) = 0 := by
        have := congrArg Subtype.val (congrFun hc a)
        simpa [Finset.sum_apply, Submodule.coe_sum] using this
      rw [hval, mul_zero]
    have hPF0 : P_F = 0 := by
      apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro d
      apply grid_eval_seed_injective α β hα_inj hβ_inj (fun u hu => hP_rect e d u hu)
      intro a0 _
      have h0 := forward3Raw_injective hH₀_m.ne_zero
        ((hΦ_zero a0).trans (map_zero (forward3Raw H₀ (liftRed a0))).symm)
      have hc0 := congrArg (fun X0 : JetPolys3 BaseField => coeff3 X0 e d) h0
      change (Polynomial.map (MvPolynomial.aeval ![α a0, (0 : BaseField)]).toRingHom (P_F.coeff e)).coeff d = 0 at hc0
      rw [Polynomial.coeff_map] at hc0
      exact hc0
    exact baseChange3_sum_eq_zero_imp ιL (fun r : Fin n => (b r).1) hli_v c hPF0
  obtain ⟨hfin_WF, hdim_WF⟩ := finrank_quadSpaceShifted BaseField (k - h) (W_s - 1) Q₀B.natDegree
    B_s J_s (min (C_s + D_s) (J_s / 2)) D_s
  have : Module.Finite BaseField W_F := hfin_WF
  have hle := hli_F.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, hdim_WF, hQ₀B_deg] at hle
  refine hle.trans_eq ?_
  congr 1; refine Finset.sum_congr rfl fun e _ => ?_; omega

end GapAPoleShift

end

end Koala7065.QuadModR

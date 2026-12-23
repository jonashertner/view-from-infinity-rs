import ProximityPrize.SubmissionLower.QuadModR7065
import ProximityPrize.SubmissionLower.QuadModRDiag7065
import ProximityPrize.SubmissionLower.QuadModRUB7065

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 24000

/-!
# Order-3 `rank3UBD3` Donor Wrappers and Unified Spatial `Z / E / W` Chain Rules (`QuadModRWrappers7065.lean`)

Provides two universally reusable Order-3 engines without invalidating any upstream `.olean`:

1. **`rank3UBD3` Ordinary and `mod-R` Donor Wrappers (`Section 1`):**
   - `finrank_totalBlockImage_le_rank3UBD3` and `quadPhysical_codim_le_D3`.
   - `BudgetTwo3D3`, `BudgetOne3D3`, `exists_two_pole_ord_donor3_D3`, `exists_one_pole_ord_donor3_D3`,
     and `has_window6_D3` (ordinary `Pool_3` donors upgraded from weak `rank3` to `rank3UBD3`).
   - `modRPhysical3_codim_le_D3`, `exists_two_pole_modR_avoid_D3`, `exists_two_pole_modR_donor3_D3`,
     `exists_two_pole_modR_avoid_diagD_D3`, `exists_one_pole_modR_avoid_D3`, and
     `exists_one_pole_modR_donor3_D3` (supporting avoiding any large static factor `P` inside `Ksp_R`
     with zero order loss, plus instant `diagD` wiring via `QuadModRDiag.twoVarBlockLB_diagD_L`).
2. **Unified Spatial `Z / E / W` Chain Rules (`Section 2`):**
   - `pderiv1_quadShift`, `pderiv2_quadShift`, unified `pderiv_spatial_iter_mem_contactIdeal`
     (`o - min ((4 - j) * s) (((4 - j) * o) / 4)` for `j in {1, 2, 3}`),
     `pderiv2_iter_mem_contactIdeal`, `pderiv1_iter_mem_contactIdeal`,
     `natDegree_evalAt3_pderiv_le`, and `sum_c_chain_le_of_dRdX`.
-/

namespace Koala7065.QuadModRWrappers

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
open Koala7000.IsolatedJet22J (p7000 BaseField)
open Koala7000.StaticDiff (b7000)
open Koala7065.QuadJetBase (Poly5s Poly6 Jets6 Cap5 Class5 Support5Cap HasCap5 pack6 hasse3)
open Koala7065.Bezout5Cap (Size6)
open Koala7065.QuadNodeRank (JetPolys3 quadGrade quadJetOrder QuadBox contactWeight quadCard
  quadSumQ quadSumV quadBoxFinset quadBoxSubmodule coeff3 mono3 coeff3_zero coeff3_add coeff3_smul
  recenter3 recenter3_C recenter3_X0 recenter3_X1 recenter3_X2 recenter3_X3
  recenter3_mem_quadBoxSubmodule pureQuadShift pureQuadShift_C pureQuadShift_X0
  pureQuadShift_X1 pureQuadShift_X2 pureQuadShift_X3 quadShift quadShift_apply
  quadShift_injective contactIdeal evalAt3_contact contactVal mem_contactIdeal_iff_contactVal
  quadSpace quadSpace_le_quadBoxSubmodule degQ degV degC degD trueWt box_inter_ideal_eq
  quadTrunc coeff3_quadTrunc modRMap quotient_rank_le blockImage totalBlockImage
  finite_totalBlockImage quadTrunc_pureQuadShift_mem_totalBlockImage)
open Koala7065.QuadSource (Source3 RawSource3 TrueSource3 coeffAt3 sourceCoeff3
  seedSlice3 coeff3_seedSlice3 sourceHasse3 atPhysical3 seedSlice3_atPhysical3 physical3
  QuadRectAmbient QuadWeightedAmbient quadWeightedAmbient_le_rect
  quadWeightedAmbient_finite_and_finrank hasse3_natDegree_le forward3Gen
  sourceToPoly6 sourceToPoly6_ne_zero sourceToPoly6_caps)
open Koala7065.QuadPlucker (pluckerU3 pluckerG3 atL3 validAt3 singleBlockPoleSpace3
  singleBlockPoleSliceSpace3 singleBlockPole_codim_le3 simple_pole_kernel_finrank_ge3
  singleSeedSlice3_finite_and_finrank)
open Koala7065.QuadColumns (src3 mixed3 seed3_comm mixed3_amb mixed3_phys first_pole3
  second_pole3 validAt3_of_slice one_order3 two_order3 dense6 entry6_steps dense6_of_order Window6)
open Koala7065.QuadModRBlock (rank3LB)
open Koala7065.QuadModRVand (TwoVarBlockLB quadLocalRank_ge_rank3LB)
open Koala7065.QuadModRDiag (twoVarDiagDLB twoVarBlockLB_diagD_L)
open Koala7065.QuadModRUB (rank3UBD3 quad_block_ub_d3 quadLocalRank_le_rank3UBD3)
open Koala7065.QuadModR (liftJet3 liftJet3_ne_zero PoleFactor3 trueWt_nonneg_of_three_le
  quadSpaceShifted finrank_quadSpaceShifted mem_quadWeightedAmbient_iff_seedSlice3
  exists_div_of_mul_mem_QuadWeightedAmbient finrank_sub_pole_le_two_pole
  finrank_sub_pole_le_one_pole modRPhysical3 prod_X_sub_C_pow_dvd_gen
  natDegree_prod_X_sub_C_pow_gen pderiv0_quadShift)
open scoped Polynomial BigOperators Classical

/-! ### Section 1: `rank3UBD3` Ordinary and `mod-R` Donor Wrappers -/

section Rank3UBD3Donors

/-- Upper bound `finrank F (totalBlockImage m B J C D) ≤ rank3UBD3 m B J C D` over any field `F`. -/
theorem finrank_totalBlockImage_le_rank3UBD3 {F : Type*} [Field F] (m B J C D : ℕ) :
    Module.finrank F (totalBlockImage (F := F) m B J C D) ≤ rank3UBD3 m B J C D := by
  have : Module.Finite F (totalBlockImage (F := F) m B J C D) := finite_totalBlockImage m B J C D
  unfold totalBlockImage rank3UBD3
  have hfin_sup : ∀ s : Finset (ℕ × ℕ),
      Module.Finite F (⨆ p ∈ s, blockImage (F := F) m B J C D p.1 ((p.2 : ℤ) - (J : ℤ)) :
        Submodule F (JetPolys3 F)) ∧
      Module.finrank F (⨆ p ∈ s, blockImage (F := F) m B J C D p.1 ((p.2 : ℤ) - (J : ℤ)) :
        Submodule F (JetPolys3 F)) ≤
      ∑ p ∈ s, Module.finrank F (blockImage (F := F) m B J C D p.1 ((p.2 : ℤ) - (J : ℤ))) := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      have hbot : (⨆ p ∈ (∅ : Finset (ℕ × ℕ)),
          blockImage (F := F) m B J C D p.1 ((p.2 : ℤ) - (J : ℤ))) = ⊥ := by simp
      rw [hbot, Finset.sum_empty, finrank_bot]; exact ⟨inferInstance, le_rfl⟩
    | cons a s ha ih =>
      have hsup : (⨆ p ∈ Finset.cons a s ha,
            blockImage (F := F) m B J C D p.1 ((p.2 : ℤ) - (J : ℤ))) =
          blockImage (F := F) m B J C D a.1 ((a.2 : ℤ) - (J : ℤ)) ⊔
          ⨆ p ∈ s, blockImage (F := F) m B J C D p.1 ((p.2 : ℤ) - (J : ℤ)) := by
        rw [Finset.cons_eq_insert, Finset.iSup_insert]
      rw [hsup, Finset.sum_cons]
      have : Module.Finite F (blockImage (F := F) m B J C D a.1 ((a.2 : ℤ) - (J : ℤ))) :=
        Module.Finite.span_of_finite F (Finset.finite_toSet _)
      have := ih.1
      refine ⟨inferInstance, ?_⟩
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq
        (blockImage (F := F) m B J C D a.1 ((a.2 : ℤ) - (J : ℤ)))
        (⨆ p ∈ s, blockImage (F := F) m B J C D p.1 ((p.2 : ℤ) - (J : ℤ)))
      omega
  refine (hfin_sup _).2.trans ?_
  rw [Finset.sum_product]
  exact Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun u _ =>
    quad_block_ub_d3 m B J C D q ((u : ℤ) - (J : ℤ))

set_option maxSynthPendingDepth 16 in
/-- Tightened global Order-3 physical node codimension bound using `rank3UBD3`. -/
theorem quadPhysical_codim_le_D3 {B J C D A₀ A₁ m : ℕ} {U : Submodule L Source3}
    [Module.Finite L U] (hU : U ≤ QuadRectAmbient B J C D A₀ A₁) (word : I → L) :
    Module.finrank L U ≤
      Fintype.card I * ((A₀ + 1) * (A₁ + 1) * rank3UBD3 m B J C D) +
        Module.finrank L (U ⊓ physical3 word m : Submodule L Source3) := by
  let RectSet : Finset Exponent :=
    ((Finset.range (A₀ + 1)) ×ˢ (Finset.range (A₁ + 1))).map
      ⟨fun p => Finsupp.equivFunOnFinite.symm ![p.1, p.2], by
        intro p₁ p₂ h
        have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
        have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
        ext <;> simpa using (by first | exact h0 | exact h1)⟩
  have hRect_card : RectSet.card = (A₀ + 1) * (A₁ + 1) := by simp [RectSet]
  have hRect_mem (u : Exponent) : u ∈ RectSet ↔ RectParam A₀ A₁ u := by
    simp only [RectSet, Finset.mem_map, Finset.mem_product, Finset.mem_range, RectParam]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      exact ⟨by change a ≤ A₀; omega, by change b ≤ A₁; omega⟩
    · rintro ⟨h0, h1⟩; refine ⟨(u 0, u 1), ⟨by omega, by omega⟩, ?_⟩
      ext j; fin_cases j <;> rfl
  let ImType := totalBlockImage (F := L) m B J C D
  have : Module.Finite L ImType := finite_totalBlockImage m B J C D
  let φ_single (i : I) (u : RectSet) : U →ₗ[L] ImType :=
    { toFun := fun P =>
        have hmem : seedSlice3 u.1 P.1 ∈ quadBoxSubmodule B J C D := by
          intro e a hnz
          by_contra hnot
          apply hnz
          rw [coeff3_seedSlice3]
          exact hU P.2 e a u.1 (fun hc => hnot hc.1)
        ⟨quadTrunc m (quadShift (nodeL i) (word i) (seedSlice3 u.1 P.1)), by
          rw [quadShift_apply]
          exact quadTrunc_pureQuadShift_mem_totalBlockImage (recenter3_mem_quadBoxSubmodule _ _ hmem)⟩
      map_add' := fun P Q => by
        apply Subtype.ext
        change quadTrunc m (quadShift (nodeL i) (word i) (seedSlice3 u.1 (P.1 + Q.1))) = _
        simp only [map_add]; rfl
      map_smul' := fun c P => by
        apply Subtype.ext
        change quadTrunc m (quadShift (nodeL i) (word i) (seedSlice3 u.1 (c • P.1))) = _
        simp only [map_smul]; rfl }
  let Φ : U →ₗ[L] ((I × RectSet) → ImType) := LinearMap.pi fun p => φ_single p.1 p.2
  have hker_le : Module.finrank L (LinearMap.ker Φ) ≤
      Module.finrank L (U ⊓ physical3 word m : Submodule L Source3) := by
    let incl : LinearMap.ker Φ →ₗ[L] (U ⊓ physical3 word m : Submodule L Source3) :=
      { toFun := fun x => ⟨x.1.1, x.1.2, by
          intro i e a u hlt
          by_cases hu : RectParam A₀ A₁ u
          · have hzero := congrFun (LinearMap.mem_ker.mp x.2) (i, ⟨u, (hRect_mem u).mpr hu⟩)
            have hval : quadTrunc m (quadShift (nodeL i) (word i) (seedSlice3 u x.1.1)) = 0 :=
              congrArg Subtype.val hzero
            have hc := congrArg (fun H : JetPolys3 L => coeff3 H e a) hval
            rw [coeff3_quadTrunc, ite_eq_left hlt, ← seedSlice3_atPhysical3, coeff3_seedSlice3] at hc
            simpa using hc
          · have hslice0 : seedSlice3 u x.1.1 = 0 := by
              apply Koala7065.QuadNodeRank.jetPolys3_ext; intro d b
              rw [coeff3_seedSlice3]
              simpa using hU x.1.2 d b u (fun hc => hu hc.2)
            rw [← coeff3_seedSlice3, seedSlice3_atPhysical3, hslice0, map_zero]
            simp⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective incl := fun x y h => by
      apply Subtype.ext; apply Subtype.ext
      exact congrArg (fun z : (U ⊓ physical3 word m : Submodule L Source3) => (z : Source3)) h
    have : Module.Finite L (U ⊓ physical3 word m : Submodule L Source3) :=
      Module.Finite.of_injective (Submodule.inclusion (inf_le_left : U ⊓ physical3 word m ≤ U))
        (Submodule.inclusion_injective _)
    exact LinearMap.finrank_le_finrank_of_injective hinj
  have htarget : Module.finrank L ((I × RectSet) → ImType) ≤
      Fintype.card I * ((A₀ + 1) * (A₁ + 1) * rank3UBD3 m B J C D) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_coe, hRect_card, smul_eq_mul, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (finrank_totalBlockImage_le_rank3UBD3 m B J C D))
  have hnull := Φ.finrank_range_add_finrank_ker
  have hrange_le : Module.finrank L (LinearMap.range Φ) ≤
      Fintype.card I * ((A₀ + 1) * (A₁ + 1) * rank3UBD3 m B J C D) :=
    (LinearMap.range Φ).finrank_le.trans htarget
  omega

/-- Exact 2-pole ordinary Order-3 donor budget predicate using `rank3UBD3`. -/
def BudgetTwo3D3 (h S k B J C D Lpole g₀ g₁ A₀ A₁ W : ℕ) : Prop :=
  0 < (A₀ + 1 : ℤ) * (A₁ + 1 : ℤ) *
        ((W : ℤ) * quadCard B J C D - (k : ℤ) * quadSumQ B J C D + quadSumV B J C D -
          (Fintype.card I : ℤ) * rank3UBD3 S B J C D) -
      (A₁ + 1 : ℤ) * (h : ℤ) * ((A₀ + 1 : ℤ) * Lpole * quadCard B J C D -
        ((A₀ + 1 : ℤ) * pluckerU3 B J C D Lpole g₀ - pluckerG3 B J C D Lpole g₀)) -
      (A₀ + 1 : ℤ) * (h : ℤ) * ((A₁ + 1 : ℤ) * Lpole * quadCard B J C D -
        ((A₁ + 1 : ℤ) * pluckerU3 B J C D Lpole g₁ - pluckerG3 B J C D Lpole g₁))

/-- Exact 1-pole ordinary Order-3 donor budget predicate using `rank3UBD3`. -/
def BudgetOne3D3 (h S k B J C D Lpole g₀ A₀ W : ℕ) : Prop :=
  0 < (A₀ + 1 : ℤ) *
        ((W : ℤ) * quadCard B J C D - (k : ℤ) * quadSumQ B J C D + quadSumV B J C D -
          (Fintype.card I : ℤ) * rank3UBD3 S B J C D) -
      (h : ℤ) * ((A₀ + 1 : ℤ) * Lpole * quadCard B J C D -
        ((A₀ + 1 : ℤ) * pluckerU3 B J C D Lpole g₀ - pluckerG3 B J C D Lpole g₀))

private lemma sub_pole_cast_le (B J C D Lpole Ai gi : ℕ) :
    (((Ai + 1) * Lpole * quadCard B J C D -
      ((Ai + 1) * pluckerU3 B J C D Lpole gi - pluckerG3 B J C D Lpole gi) : ℕ) : ℤ) ≤
    ((Ai + 1 : ℤ) * Lpole * quadCard B J C D -
      ((Ai + 1 : ℤ) * pluckerU3 B J C D Lpole gi - pluckerG3 B J C D Lpole gi)) := by
  have hbd : (Ai + 1) * pluckerU3 B J C D Lpole gi - pluckerG3 B J C D Lpole gi ≤
      (Ai + 1) * Lpole * quadCard B J C D := by
    have h1 := simple_pole_kernel_finrank_ge3 L 0 Ai Lpole B J C D gi 0 1 0 one_ne_zero
    have ⟨hfin_s, hdim_s⟩ := singleSeedSlice3_finite_and_finrank L 0 Ai Lpole B J C D
    have := hfin_s
    exact h1.trans ((Submodule.finrank_le _).trans_eq hdim_s)
  set P0 := (Ai + 1) * pluckerU3 B J C D Lpole gi
  set G0 := pluckerG3 B J C D Lpole gi
  set M0 := (Ai + 1) * Lpole * quadCard B J C D
  have hP0 : (P0 : ℤ) = (Ai + 1 : ℤ) * pluckerU3 B J C D Lpole gi := by simp [P0]
  have hM0 : (M0 : ℤ) = (Ai + 1 : ℤ) * Lpole * quadCard B J C D := by simp [M0]
  rw [← hP0, ← hM0]; omega

set_option maxSynthPendingDepth 16 in
/-- **2-Pole Ordinary Order-3 Donor Existence (`exists_two_pole_ord_donor3_D3`)** using `rank3UBD3`. -/
theorem exists_two_pole_ord_donor3_D3
    {h : ℕ} (hlo : 0 < h) (hhi : h < K1.p) (Dpole : PoleData h) (Crt : CRTLift Dpole)
    (word : I → L) (S k B J C D Lpole g₀ g₁ A₀ A₁ W : ℕ)
    (hpos : BudgetTwo3D3 h S k B J C D Lpole g₀ g₁ A₀ A₁ W) :
    ∃ P : Source3, P ≠ 0 ∧
      P ∈ QuadWeightedAmbient B J C D A₀ A₁ k W ∧
      P ∈ physical3 word S ∧
      P ∈ singleBlockPoleSliceSpace3 Crt 0 Lpole g₀ ∧
      P ∈ singleBlockPoleSliceSpace3 Crt 1 Lpole g₁ := by
  let Amb := QuadWeightedAmbient B J C D A₀ A₁ k W
  have ⟨hfin_Amb, hdim_Amb⟩ := quadWeightedAmbient_finite_and_finrank B J C D A₀ A₁ k W
  have : Module.Finite L Amb := hfin_Amb
  let U1 : Submodule L Source3 := Amb ⊓ physical3 word S
  have hcodim1 := quadPhysical_codim_le_D3 (m := S) (quadWeightedAmbient_le_rect B J C D A₀ A₁ k W) word
  have : Module.Finite L U1 := Module.Finite.of_injective (Submodule.inclusion inf_le_left)
    (Submodule.inclusion_injective inf_le_left)
  have hU1_le : U1 ≤ QuadRectAmbient B J C D A₀ A₁ :=
    inf_le_left.trans (quadWeightedAmbient_le_rect B J C D A₀ A₁ k W)
  have hcodim2 := singleBlockPole_codim_le3 hlo hhi Dpole Crt 0 Lpole B J C D g₀ A₀ A₁ hU1_le
  simp only [↓reduceIte] at hcodim2
  let U2 : Submodule L Source3 := U1 ⊓ singleBlockPoleSliceSpace3 Crt 0 Lpole g₀
  have : Module.Finite L U2 := Module.Finite.of_injective (Submodule.inclusion inf_le_left)
    (Submodule.inclusion_injective inf_le_left)
  have hU2_le : U2 ≤ QuadRectAmbient B J C D A₀ A₁ := inf_le_left.trans hU1_le
  have hcodim3 := singleBlockPole_codim_le3 hlo hhi Dpole Crt 1 Lpole B J C D g₁ A₀ A₁ hU2_le
  simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte] at hcodim3
  let U3 : Submodule L Source3 := U2 ⊓ singleBlockPoleSliceSpace3 Crt 1 Lpole g₁
  have hU3_pos : 0 < Module.finrank L U3 := by
    have hc1 : (Module.finrank L Amb : ℤ) ≤
        (Fintype.card I : ℤ) * (((A₀ + 1 : ℤ) * (A₁ + 1 : ℤ)) * rank3UBD3 S B J C D) +
          (Module.finrank L U1 : ℤ) := by exact_mod_cast hcodim1
    have hc2 : (Module.finrank L U1 : ℤ) ≤
        ((A₁ + 1 : ℤ) * (h : ℤ)) * (((A₀ + 1) * Lpole * quadCard B J C D -
          ((A₀ + 1) * pluckerU3 B J C D Lpole g₀ - pluckerG3 B J C D Lpole g₀) : ℕ) : ℤ) +
        (Module.finrank L U2 : ℤ) := by exact_mod_cast hcodim2
    have hc3 : (Module.finrank L U2 : ℤ) ≤
        ((A₀ + 1 : ℤ) * (h : ℤ)) * (((A₁ + 1) * Lpole * quadCard B J C D -
          ((A₁ + 1) * pluckerU3 B J C D Lpole g₁ - pluckerG3 B J C D Lpole g₁) : ℕ) : ℤ) +
        (Module.finrank L U3 : ℤ) := by exact_mod_cast hcodim3
    have h2 := mul_le_mul_of_nonneg_left (sub_pole_cast_le B J C D Lpole A₀ g₀)
      (show (0 : ℤ) ≤ (A₁ + 1 : ℤ) * (h : ℤ) by positivity)
    have h3 := mul_le_mul_of_nonneg_left (sub_pole_cast_le B J C D Lpole A₁ g₁)
      (show (0 : ℤ) ≤ (A₀ + 1 : ℤ) * (h : ℤ) by positivity)
    unfold BudgetTwo3D3 at hpos
    have hpos_U3 : (0 : ℤ) < (Module.finrank L U3 : ℤ) := by linarith
    exact_mod_cast hpos_U3
  have hnt : Nontrivial U3 := Module.nontrivial_of_finrank_pos hU3_pos
  obtain ⟨⟨P, hP⟩, hne⟩ := exists_ne (0 : U3)
  exact ⟨P, fun h0 => hne (Subtype.ext h0), hP.1.1.1, hP.1.1.2, hP.1.2, hP.2⟩

set_option maxSynthPendingDepth 16 in
/-- **1-Pole Ordinary Order-3 Donor Existence (`exists_one_pole_ord_donor3_D3`)** using `rank3UBD3`. -/
theorem exists_one_pole_ord_donor3_D3
    {h : ℕ} (hlo : 0 < h) (hhi : h < K1.p) (Dpole : PoleData h) (Crt : CRTLift Dpole)
    (word : I → L) (S k B J C D Lpole g A W : ℕ)
    (hpos : BudgetOne3D3 h S k B J C D Lpole g A W) :
    ∃ P : Source3, P ≠ 0 ∧
      P ∈ QuadWeightedAmbient B J C D A 0 k W ∧
      P ∈ physical3 word S ∧
      P ∈ singleBlockPoleSliceSpace3 Crt 0 Lpole g := by
  let Amb := QuadWeightedAmbient B J C D A 0 k W
  have ⟨hfin_Amb, hdim_Amb⟩ := quadWeightedAmbient_finite_and_finrank B J C D A 0 k W
  have : Module.Finite L Amb := hfin_Amb
  let U1 : Submodule L Source3 := Amb ⊓ physical3 word S
  have hcodim1 := quadPhysical_codim_le_D3 (m := S) (quadWeightedAmbient_le_rect B J C D A 0 k W) word
  have : Module.Finite L U1 := Module.Finite.of_injective (Submodule.inclusion inf_le_left)
    (Submodule.inclusion_injective inf_le_left)
  have hU1_le : U1 ≤ QuadRectAmbient B J C D A 0 :=
    inf_le_left.trans (quadWeightedAmbient_le_rect B J C D A 0 k W)
  have hcodim2 := singleBlockPole_codim_le3 hlo hhi Dpole Crt 0 Lpole B J C D g A 0 hU1_le
  simp only [↓reduceIte, zero_add, one_mul] at hcodim2
  let U2 : Submodule L Source3 := U1 ⊓ singleBlockPoleSliceSpace3 Crt 0 Lpole g
  have hU2_pos : 0 < Module.finrank L U2 := by
    have hc1 : (Module.finrank L Amb : ℤ) ≤
        (Fintype.card I : ℤ) * ((A + 1 : ℤ) * 1 * rank3UBD3 S B J C D) +
          (Module.finrank L U1 : ℤ) := by exact_mod_cast hcodim1
    have hc2 : (Module.finrank L U1 : ℤ) ≤
        (h : ℤ) * (((A + 1) * Lpole * quadCard B J C D -
          ((A + 1) * pluckerU3 B J C D Lpole g - pluckerG3 B J C D Lpole g) : ℕ) : ℤ) +
        (Module.finrank L U2 : ℤ) := by exact_mod_cast hcodim2
    have h2 := mul_le_mul_of_nonneg_left (sub_pole_cast_le B J C D Lpole A g) (Nat.cast_nonneg h)
    have hdim_Amb' : ((A + 1 : ℤ) * ((W : ℤ) * quadCard B J C D - (k : ℤ) * quadSumQ B J C D +
        quadSumV B J C D)) ≤ (Module.finrank L Amb : ℤ) := by
      simpa only [Nat.cast_zero, zero_add, mul_one] using hdim_Amb
    unfold BudgetOne3D3 at hpos
    have hpos_U2 : (0 : ℤ) < (Module.finrank L U2 : ℤ) := by linarith
    exact_mod_cast hpos_U2
  have hnt : Nontrivial U2 := Module.nontrivial_of_finrank_pos hU2_pos
  obtain ⟨⟨P, hP⟩, hne⟩ := exists_ne (0 : U2)
  exact ⟨P, fun h0 => hne (Subtype.ext h0), hP.1.1, hP.1.2, hP.2⟩

/-- 2-Pole `Window6 (dense6 ...)` constructor driven by `BudgetTwo3D3` (`rank3UBD3`). -/
theorem has_window6_D3 {H_fam A_fam : ℕ} {u del} (M : P1.ModelAt H_fam u del) {Γ : Finset K}
    (F : P1.FamilyAt A_fam M Γ)
    (hlo : 0 < M.overhead.toNat) (hhi : M.overhead.toNat < K1.p)
    {S B J C D Lpole g₀ g₁ A₀ A₁ e m W τ v : ℕ}
    (hW : 0 < W)
    (hsize : A_fam + 2 * M.overhead.toNat + 3 ≤ b7000 + M.overhead.toNat + τ)
    (hbase : W + v ≤ S * A_fam + 2 * M.overhead.toNat * Lpole)
    (hcost : ∀ i j d : ℕ, e * d + i + j ≤ m →
      τ * d + 4 * M.overhead.toNat * (i + j) ≤ v)
    (hp : BudgetTwo3D3 M.overhead.toNat S (b7000 + M.overhead.toNat) B J C D Lpole g₀ g₁ A₀ A₁ W) :
    Window6 (dense6 M F Γ ((B, J, C, D), A₀) A₁ e m) g₀ g₁ := by
  set h := M.overhead.toNat
  obtain ⟨Dpole, ⟨Crt⟩, hnode, hres⟩ := Lower6960.Far7000PoleChart.of_family M F
  let wordL : I → L := fun i => algebraMap K L (M.word i)
  have hdeg_mark : ∀ γ ∈ Γ, (liftPoly (F.scalar γ)).natDegree ≤ b7000 + h := by
    intro γ hγ
    have hm := (F.mark γ hγ).scalar_degree
    rw [liftPoly, Polynomial.natDegree_map]
    rcases hm with h0 | hle
    · simp [h0]
    · have hk_val : (P1.k : ℤ) - 1 = (b7000 : ℤ) := by decide
      omega
  have hhits_mark : ∀ γ (hγ : γ ∈ Γ), ∀ j ∈ (F.mark γ hγ).bad.support,
      (liftPoly (F.scalar γ)).eval (nodeL j) = wordL j := by
    intro γ hγ j hj
    dsimp only [liftPoly, nodeL, wordL]
    rw [Polynomial.eval_map_apply, (F.mark γ hγ).scalar_hits j hj]
  obtain ⟨P, hpne, hamb, hphys, h0, h1⟩ := exists_two_pole_ord_donor3_D3 hlo hhi Dpole Crt wordL
    S (b7000 + h) B J C D Lpole g₀ g₁ A₀ A₁ W hp
  have hall (a : ℕ) (ha : a ≤ g₀) (b : ℕ) (hb : b ≤ g₁) :
      sourceToPoly6 (mixed3 a b P) ∈ dense6 M F Γ ((B, J, C, D), A₀) A₁ e m := by
    have hcaps : Size6 (sourceToPoly6 (mixed3 a b P)) ((B, J, C, D), A₀) A₁ :=
      sourceToPoly6_caps (quadWeightedAmbient_le_rect _ _ _ _ _ _ _ _ (mixed3_amb hamb a b))
    apply dense6_of_order hcaps
    intro γ hγ i j d hle
    have hmix_eq : mixed3 i j (mixed3 a b P) = mixed3 (a + i) (b + j) P := by
      unfold mixed3
      rw [(seed3_comm 0 1).iterate_iterate i b ((src3 0)^[a] P),
        ← Function.iterate_add_apply (src3 0), ← Function.iterate_add_apply (src3 1),
        Nat.add_comm i a, Nat.add_comm j b]
    rw [hmix_eq]
    have hk3 : 3 ≤ b7000 + h := by have : b7000 = 131071 := rfl; omega
    have hstep : τ * d + 4 * h * ((a + i - g₀) + (b + j - g₁)) ≤ v := by
      have hc := hcost i j d hle
      have h2 : (a + i - g₀) + (b + j - g₁) ≤ i + j := by omega
      nlinarith
    exact two_order3 (τ := τ) (v := v) hamb hk3 hW hphys (hdeg_mark γ hγ)
      (F.mark γ hγ).bad.support (F.mark γ hγ).bad.agreement (hhits_mark γ hγ)
      (hres γ hγ) hnode h0 h1 hsize hbase hstep
  refine ⟨sourceToPoly6 P, sourceToPoly6_ne_zero hpne,
    by simpa [mixed3] using hall 0 (Nat.zero_le _) 0 (Nat.zero_le _), ?_⟩
  intro a ha b hb
  exact ⟨sourceToPoly6 (mixed3 a b P), hall a ha b hb, entry6_steps P a b⟩

set_option maxSynthPendingDepth 16 in
/-- **Tightened Adaptive `mod-R` Codimension Bound (`modRPhysical3_codim_le_D3`):**
Upgrades `QuadModR.modRPhysical3_codim_le` from `rank3UB` to `rank3UBD3`. -/
theorem modRPhysical3_codim_le_D3
    {pCap : ℕ} {lb2 : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ} (hlb2 : TwoVarBlockLB L pCap lb2)
    {B J C D A₀ A₁ k W : ℕ} (hk : 3 ≤ k) (hW : 0 < W)
    (word : I → L) {R : JetPolys3 L} (hR : R ≠ 0) (m : I → ℕ)
    (hB : degQ R hR ≤ B) (hJ : degV R hR ≤ J) (hC : degC R hR ≤ C) (hD : degD R hR ≤ D)
    (hWR : trueWt k R hR ≤ (W - 1 : ℤ))
    (hBp : B - degQ R hR + 1 ≤ pCap) (hJp : J - degV R hR + 1 ≤ pCap)
    (hWsub : ∀ i : I,
      k * (B - degQ R hR) + (m i - contactVal (quadShift (nodeL i) (word i) R)) ≤
        W - 1 - (trueWt k R hR).toNat) :
    Module.finrank L (QuadWeightedAmbient B J C D A₀ A₁ k W) ≤
      ((A₀ + 1) * (A₁ + 1)) *
        (∑ i : I, (rank3UBD3 (m i) B J C D -
          rank3LB lb2 (m i - contactVal (quadShift (nodeL i) (word i) R))
            (B - degQ R hR) (J - degV R hR) (C - degC R hR) (D - degD R hR))) +
      Module.finrank L (QuadWeightedAmbient B J C D A₀ A₁ k W ⊓ modRPhysical3 word R m : Submodule L Source3) := by
  let Amb := QuadWeightedAmbient B J C D A₀ A₁ k W
  have ⟨hfin_Amb, _⟩ := quadWeightedAmbient_finite_and_finrank B J C D A₀ A₁ k W
  have : Module.Finite L Amb := hfin_Amb
  let RectSet : Finset Exponent :=
    ((Finset.range (A₀ + 1)) ×ˢ (Finset.range (A₁ + 1))).map
      ⟨fun p => Finsupp.equivFunOnFinite.symm ![p.1, p.2], by
        intro p₁ p₂ h
        have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
        have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
        ext <;> simpa using (by first | exact h0 | exact h1)⟩
  have hRect_card : RectSet.card = (A₀ + 1) * (A₁ + 1) := by simp [RectSet]
  have hRect_mem (u : Exponent) : u ∈ RectSet ↔ RectParam A₀ A₁ u := by
    simp only [RectSet, Finset.mem_map, Finset.mem_product, Finset.mem_range, RectParam]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩; exact ⟨by change a ≤ A₀; omega, by change b ≤ A₁; omega⟩
    · rintro ⟨h0, h1⟩; refine ⟨(u 0, u 1), ⟨by omega, by omega⟩, ?_⟩
      ext j; fin_cases j <;> rfl
  let V_sl : Submodule L (JetPolys3 L) := quadSpace k (W - 1) B J C D
  let V_sub : Submodule L (JetPolys3 L) :=
    quadSpace k (W - 1 - (trueWt k R hR).toNat) (B - degQ R hR) (J - degV R hR) (C - degC R hR) (D - degD R hR)
  have hVsl_fin : Module.Finite L V_sl := by
    have hle : V_sl ≤ quadSpaceShifted L k (W - 1) 0 B J C D := fun P hP =>
      ⟨hP.1, fun e a hnz => by simpa using hP.2 e a hnz⟩
    have := (finrank_quadSpaceShifted L k (W - 1) 0 B J C D).1
    exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  have : Module.Finite L V_sl := hVsl_fin
  have hR_sub : ∀ H ∈ V_sub, R * H ∈ V_sl := by
    intro H hH
    have hWR0 := trueWt_nonneg_of_three_le hk hR
    have hWR' : trueWt k R hR ≤ ((W - 1 : ℕ) : ℤ) := by omega
    exact ((box_inter_ideal_eq hR hB hJ hC hD hWR0 hWR' (R * H)).mpr ⟨H, hH, rfl⟩).1
  let Rng (i : I) := LinearMap.range ((modRMap (nodeL i) (word i) R (m i)).domRestrict V_sl)
  have (i : I) : Module.Finite L (Rng i) := Module.Finite.range _
  have hRng_le (i : I) : Module.finrank L (Rng i) ≤
      rank3UBD3 (m i) B J C D -
        rank3LB lb2 (m i - contactVal (quadShift (nodeL i) (word i) R))
          (B - degQ R hR) (J - degV R hR) (C - degC R hR) (D - degD R hR) := by
    have hq := quotient_rank_le (nodeL i) (word i) hR (m i) V_sl V_sub hR_sub
    have hub := quadLocalRank_le_rank3UBD3 (m := m i) (nodeL i) (word i) V_sl
      (quadSpace_le_quadBoxSubmodule k (W - 1) B J C D)
    have hlb := quadLocalRank_ge_rank3LB (C := C - degC R hR) (D := D - degD R hR)
      hlb2 (nodeL i) (word i) (hWsub i) hBp hJp
    change Module.finrank L (Rng i) + _ ≤ _ at hq
    change _ ≤ Module.finrank L
      ((quadTrunc (m i - contactVal (quadShift (nodeL i) (word i) R)) ∘ₗ
        (quadShift (nodeL i) (word i)).toLinearMap).domRestrict V_sub).range at hlb
    omega
  let φ_single (i : I) (u : RectSet) : Amb →ₗ[L] Rng i :=
    { toFun := fun P =>
        have hmem : seedSlice3 u.1 P.1 ∈ V_sl :=
          ((mem_quadWeightedAmbient_iff_seedSlice3 hk hW P.1).mp P.2).2 u.1 ((hRect_mem u.1).mp u.2)
        ⟨modRMap (nodeL i) (word i) R (m i) (seedSlice3 u.1 P.1), ⟨⟨seedSlice3 u.1 P.1, hmem⟩, rfl⟩⟩
      map_add' := fun P Q => by apply Subtype.ext; simp [map_add]
      map_smul' := fun c P => by apply Subtype.ext; simp [map_smul] }
  let Φ : Amb →ₗ[L] (∀ p : I × RectSet, Rng p.1) := LinearMap.pi fun p => φ_single p.1 p.2
  have hker_le : Module.finrank L (LinearMap.ker Φ) ≤
      Module.finrank L (Amb ⊓ modRPhysical3 word R m : Submodule L Source3) := by
    let incl : LinearMap.ker Φ →ₗ[L] (Amb ⊓ modRPhysical3 word R m : Submodule L Source3) :=
      { toFun := fun x => ⟨x.1.1, x.1.2, by
          intro i u
          by_cases hu : RectParam A₀ A₁ u
          · have hzero := congrFun (LinearMap.mem_ker.mp x.2) (i, ⟨u, (hRect_mem u).mpr hu⟩)
            have hmk : modRMap (nodeL i) (word i) R (m i) (seedSlice3 u x.1.1) = 0 :=
              congrArg Subtype.val hzero
            exact (Submodule.Quotient.mk_eq_zero _).mp hmk
          · have h0 : seedSlice3 u x.1.1 = 0 :=
              ((mem_quadWeightedAmbient_iff_seedSlice3 hk hW x.1.1).mp x.1.2).1 u hu
            rw [h0, map_zero]; exact Submodule.zero_mem _⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective incl := fun x y h => by
      apply Subtype.ext; apply Subtype.ext
      exact congrArg (fun z : (Amb ⊓ modRPhysical3 word R m : Submodule L Source3) => (z : Source3)) h
    have : Module.Finite L (Amb ⊓ modRPhysical3 word R m : Submodule L Source3) :=
      Module.Finite.of_injective (Submodule.inclusion (inf_le_left : Amb ⊓ modRPhysical3 word R m ≤ Amb))
        (Submodule.inclusion_injective _)
    exact LinearMap.finrank_le_finrank_of_injective hinj
  have htarget : Module.finrank L (∀ p : I × RectSet, Rng p.1) ≤
      ((A₀ + 1) * (A₁ + 1)) *
        ∑ i : I, (rank3UBD3 (m i) B J C D -
          rank3LB lb2 (m i - contactVal (quadShift (nodeL i) (word i) R))
            (B - degQ R hR) (J - degV R hR) (C - degC R hR) (D - degD R hR)) := by
    rw [Module.finrank_pi_fintype, Fintype.sum_prod_type]
    have hinner : ∀ i : I, ∑ _u : RectSet, Module.finrank L (Rng i) =
        ((A₀ + 1) * (A₁ + 1)) * Module.finrank L (Rng i) := fun i => by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hRect_card, smul_eq_mul]
    simp_rw [hinner, ← Finset.mul_sum]
    exact Nat.mul_le_mul_left _ (Finset.sum_le_sum fun i _ => hRng_le i)
  have hnull := Φ.finrank_range_add_finrank_ker
  have hrange_le := (LinearMap.range Φ).finrank_le.trans htarget
  change Module.finrank L Amb ≤ _ + Module.finrank L (Amb ⊓ modRPhysical3 word R m : Submodule L Source3)
  omega

set_option maxSynthPendingDepth 16 in
/-- **2-Pole `mod-R` Donor Avoiding Arbitrary Static `P` (`exists_two_pole_modR_avoid_D3`):**
Inside `Ksp_R := Amb ∩ modRPhysical3 word R m ∩ Pole0 ∩ Pole1`, produces `Q ∈ Ksp_R` with
`¬ (liftJet3 P ∣ Q)` whenever `dim(Amb_sub(P) ∩ Pole_sub(P)) < dim_low(Ksp_R)`. -/
theorem exists_two_pole_modR_avoid_D3
    {h pCap : ℕ} {lb2 : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ}
    (hlb2 : TwoVarBlockLB L pCap lb2)
    (hlo : 0 < h) (hhi : h < K1.p) (Dpole : PoleData h) (Crt : CRTLift Dpole)
    (word : I → L) {R P : JetPolys3 L} (hR : R ≠ 0) (hP : P ≠ 0) (m : I → ℕ)
    (k B J C D Lpole g₀ g₁ A₀ A₁ W : ℕ)
    (hk2h : 2 * h + 3 ≤ k) (hW : 0 < W)
    (hB : degQ R hR ≤ B) (hJ : degV R hR ≤ J) (hC : degC R hR ≤ C) (hD : degD R hR ≤ D)
    (hWR : trueWt k R hR ≤ (W - 1 : ℤ))
    (hBP : degQ P hP ≤ B) (hJP : degV P hP ≤ J) (hCP : degC P hP ≤ C) (hDP : degD P hP ≤ D)
    (hWP : trueWt k P hP ≤ (W - 1 : ℤ))
    (hBp : B - degQ R hR + 1 ≤ pCap) (hJp : J - degV R hR + 1 ≤ pCap)
    (hWsub : ∀ i : I,
      k * (B - degQ R hR) + (m i - contactVal (quadShift (nodeL i) (word i) R)) ≤
        W - 1 - (trueWt k R hR).toNat)
    (pf₀ : PoleFactor3 Dpole Crt 0 Lpole P) (pf₁ : PoleFactor3 Dpole Crt 1 Lpole P)
    (hgt :
      ((A₀ + 1 : ℤ) * (A₁ + 1 : ℤ)) *
        ((∑ e ∈ quadBoxFinset (B - degQ P hP) (J - degV P hP)
            (min (C - degC P hP + (D - degD P hP)) ((J - degV P hP) / 2)) (D - degD P hP),
          (W - (trueWt k P hP).toNat + quadJetOrder e -
            (pf₀.Q.natDegree + pf₁.Q.natDegree + (k - 2 * h) * quadGrade e)) : ℕ) : ℤ) <
      ((A₀ + 1 : ℤ) * (A₁ + 1 : ℤ)) *
        ((W : ℤ) * quadCard B J C D - (k : ℤ) * quadSumQ B J C D + quadSumV B J C D -
          ((∑ i : I, (rank3UBD3 (m i) B J C D -
            rank3LB lb2 (m i - contactVal (quadShift (nodeL i) (word i) R))
              (B - degQ R hR) (J - degV R hR) (C - degC R hR) (D - degD R hR)) : ℕ) : ℤ)) -
      (A₁ + 1 : ℤ) * (h : ℤ) * ((A₀ + 1 : ℤ) * Lpole * quadCard B J C D -
        ((A₀ + 1 : ℤ) * pluckerU3 B J C D Lpole g₀ - pluckerG3 B J C D Lpole g₀)) -
      (A₀ + 1 : ℤ) * (h : ℤ) * ((A₁ + 1 : ℤ) * Lpole * quadCard B J C D -
        ((A₁ + 1 : ℤ) * pluckerU3 B J C D Lpole g₁ - pluckerG3 B J C D Lpole g₁))) :
    ∃ Q : Source3, ¬ (liftJet3 P ∣ Q) ∧
      Q ∈ QuadWeightedAmbient B J C D A₀ A₁ k W ∧
      Q ∈ modRPhysical3 word R m ∧
      Q ∈ singleBlockPoleSliceSpace3 Crt 0 Lpole g₀ ∧
      Q ∈ singleBlockPoleSliceSpace3 Crt 1 Lpole g₁ := by
  have hk : 3 ≤ k := by omega
  let Amb := QuadWeightedAmbient B J C D A₀ A₁ k W
  have ⟨hfin_Amb, hdim_Amb⟩ := quadWeightedAmbient_finite_and_finrank B J C D A₀ A₁ k W
  have : Module.Finite L Amb := hfin_Amb
  let U1 : Submodule L Source3 := Amb ⊓ modRPhysical3 word R m
  have hcodim1 := modRPhysical3_codim_le_D3 (A₀ := A₀) (A₁ := A₁) hlb2 hk hW word hR m
    hB hJ hC hD hWR hBp hJp hWsub
  have : Module.Finite L U1 := Module.Finite.of_injective (Submodule.inclusion inf_le_left)
    (Submodule.inclusion_injective inf_le_left)
  have hU1_le : U1 ≤ QuadRectAmbient B J C D A₀ A₁ :=
    inf_le_left.trans (quadWeightedAmbient_le_rect B J C D A₀ A₁ k W)
  have hcodim2 := singleBlockPole_codim_le3 hlo hhi Dpole Crt 0 Lpole B J C D g₀ A₀ A₁ hU1_le
  simp only [↓reduceIte] at hcodim2
  let U2 : Submodule L Source3 := U1 ⊓ singleBlockPoleSliceSpace3 Crt 0 Lpole g₀
  have : Module.Finite L U2 := Module.Finite.of_injective (Submodule.inclusion inf_le_left)
    (Submodule.inclusion_injective inf_le_left)
  have hU2_le : U2 ≤ QuadRectAmbient B J C D A₀ A₁ := inf_le_left.trans hU1_le
  have hcodim3 := singleBlockPole_codim_le3 hlo hhi Dpole Crt 1 Lpole B J C D g₁ A₀ A₁ hU2_le
  simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte] at hcodim3
  let Ksp : Submodule L Source3 := U2 ⊓ singleBlockPoleSliceSpace3 Crt 1 Lpole g₁
  have : Module.Finite L Ksp := Module.Finite.of_injective (Submodule.inclusion inf_le_left)
    (Submodule.inclusion_injective inf_le_left)
  let U_sub : Submodule L Source3 :=
    { carrier := {H | liftJet3 P * H ∈ Ksp}
      zero_mem' := by simp
      add_mem' := fun {H₁ H₂} h₁ h₂ => by
        change liftJet3 P * (H₁ + H₂) ∈ Ksp; rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
      smul_mem' := fun c {H} hH => by
        change liftJet3 P * (c • H) ∈ Ksp; rw [mul_smul_comm]; exact Submodule.smul_mem _ c hH }
  have hUsub_amb : U_sub ≤ QuadWeightedAmbient (B - degQ P hP) (J - degV P hP) (C - degC P hP)
      (D - degD P hP) A₀ A₁ k (W - (trueWt k P hP).toNat) := fun H hH =>
    exists_div_of_mul_mem_QuadWeightedAmbient hk hW hP hBP hJP hCP hDP hWP hH.1.1.1
  have hUsub_P0 : ∀ H ∈ U_sub, MvPolynomial.C (pf₀.Q.map (algebraMap L SeedField)) ∣
      forward3Gen (Dpole.block 0) (singleLift 0 Crt) H := fun H hH =>
    pf₀.dvd_quot H (validAt3_of_slice hH.1.2)
  have hUsub_P1 : ∀ H ∈ U_sub, MvPolynomial.C (pf₁.Q.map (algebraMap L SeedField)) ∣
      forward3Gen (Dpole.block 1) (singleLift 1 Crt) H := fun H hH =>
    pf₁.dvd_quot H (validAt3_of_slice hH.2)
  have hcopQ : IsCoprime pf₀.Q pf₁.Q := by
    obtain ⟨u, v, huv⟩ := Dpole.coprime.pow (m := Lpole) (n := Lpole)
    exact ⟨u * pf₀.M, v * pf₁.M, by linear_combination huv + u * pf₀.mul_eq + v * pf₁.mul_eq⟩
  have hWsub_pos : 0 < W - (trueWt k P hP).toNat := by
    have := trueWt_nonneg_of_three_le hk hP; omega
  have hsub_le := finrank_sub_pole_le_two_pole Crt hlo hk2h hWsub_pos pf₀.Q_monic pf₁.Q_monic hcopQ
    hUsub_amb hUsub_P0 hUsub_P1
  have hK_gt : Module.finrank L U_sub < Module.finrank L Ksp := by
    have hc1 : (Module.finrank L Amb : ℤ) ≤
        ((A₀ + 1 : ℤ) * (A₁ + 1 : ℤ)) *
          ((∑ i : I, (rank3UBD3 (m i) B J C D -
            rank3LB lb2 (m i - contactVal (quadShift (nodeL i) (word i) R))
              (B - degQ R hR) (J - degV R hR) (C - degC R hR) (D - degD R hR)) : ℕ) : ℤ) +
          (Module.finrank L U1 : ℤ) := by exact_mod_cast hcodim1
    have hc2 : (Module.finrank L U1 : ℤ) ≤
        ((A₁ + 1 : ℤ) * (h : ℤ)) * (((A₀ + 1) * Lpole * quadCard B J C D -
          ((A₀ + 1) * pluckerU3 B J C D Lpole g₀ - pluckerG3 B J C D Lpole g₀) : ℕ) : ℤ) +
        (Module.finrank L U2 : ℤ) := by exact_mod_cast hcodim2
    have hc3 : (Module.finrank L U2 : ℤ) ≤
        ((A₀ + 1 : ℤ) * (h : ℤ)) * (((A₁ + 1) * Lpole * quadCard B J C D -
          ((A₁ + 1) * pluckerU3 B J C D Lpole g₁ - pluckerG3 B J C D Lpole g₁) : ℕ) : ℤ) +
        (Module.finrank L Ksp : ℤ) := by exact_mod_cast hcodim3
    have h2 := mul_le_mul_of_nonneg_left (sub_pole_cast_le B J C D Lpole A₀ g₀)
      (show (0 : ℤ) ≤ (A₁ + 1 : ℤ) * (h : ℤ) by positivity)
    have h3 := mul_le_mul_of_nonneg_left (sub_pole_cast_le B J C D Lpole A₁ g₁)
      (show (0 : ℤ) ≤ (A₀ + 1 : ℤ) * (h : ℤ) by positivity)
    have hsub_z : (Module.finrank L U_sub : ℤ) ≤
        ((A₀ + 1 : ℤ) * (A₁ + 1 : ℤ)) *
          ((∑ e ∈ quadBoxFinset (B - degQ P hP) (J - degV P hP)
              (min (C - degC P hP + (D - degD P hP)) ((J - degV P hP) / 2)) (D - degD P hP),
            (W - (trueWt k P hP).toNat + quadJetOrder e -
              (pf₀.Q.natDegree + pf₁.Q.natDegree + (k - 2 * h) * quadGrade e)) : ℕ) : ℤ) := by
      exact_mod_cast hsub_le
    have hlt_z : (Module.finrank L U_sub : ℤ) < (Module.finrank L Ksp : ℤ) := by linarith
    exact_mod_cast hlt_z
  let μ : U_sub →ₗ[L] Source3 :=
    { toFun := fun H => liftJet3 P * H.1
      map_add' := fun H₁ H₂ => mul_add _ H₁.1 H₂.1
      map_smul' := fun c H => by simp }
  have hμ_inj : Function.Injective μ := fun H₁ H₂ h =>
    Subtype.ext (mul_left_cancel₀ (liftJet3_ne_zero hP) h)
  have hP_le : LinearMap.range μ ≤ Ksp := by rintro _ ⟨H, rfl⟩; exact H.2
  have : Module.Finite L (LinearMap.range μ) :=
    Module.Finite.of_injective (Submodule.inclusion hP_le) (Submodule.inclusion_injective hP_le)
  have hrank_P : Module.finrank L (LinearMap.range μ) = Module.finrank L U_sub :=
    LinearMap.finrank_range_of_inj hμ_inj
  have hnot_le : ¬ (Ksp ≤ LinearMap.range μ) := fun hle => by
    have := Submodule.finrank_mono hle; omega
  rw [IsConcreteLE.not_le_iff_exists] at hnot_le
  obtain ⟨Q, hQK, hQnotP⟩ := hnot_le
  refine ⟨Q, fun ⟨H, hQH⟩ => hQnotP ⟨⟨H, show liftJet3 P * H ∈ Ksp by rwa [← hQH]⟩, hQH.symm⟩,
    hQK.1.1.1, hQK.1.1.2, hQK.1.2, hQK.2⟩

/-- **2-Pole Adaptive `mod-R` Donor Existence (`exists_two_pole_modR_donor3_D3`)** using `rank3UBD3`. -/
theorem exists_two_pole_modR_donor3_D3
    {h pCap : ℕ} {lb2 : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ}
    (hlb2 : TwoVarBlockLB L pCap lb2)
    (hlo : 0 < h) (hhi : h < K1.p) (Dpole : PoleData h) (Crt : CRTLift Dpole)
    (word : I → L) {R : JetPolys3 L} (hR : R ≠ 0) (m : I → ℕ)
    (k B J C D Lpole g₀ g₁ A₀ A₁ W : ℕ)
    (hk2h : 2 * h + 3 ≤ k) (hW : 0 < W)
    (hB : degQ R hR ≤ B) (hJ : degV R hR ≤ J) (hC : degC R hR ≤ C) (hD : degD R hR ≤ D)
    (hWR : trueWt k R hR ≤ (W - 1 : ℤ))
    (hBp : B - degQ R hR + 1 ≤ pCap) (hJp : J - degV R hR + 1 ≤ pCap)
    (hWsub : ∀ i : I,
      k * (B - degQ R hR) + (m i - contactVal (quadShift (nodeL i) (word i) R)) ≤
        W - 1 - (trueWt k R hR).toNat)
    (pf₀ : PoleFactor3 Dpole Crt 0 Lpole R) (pf₁ : PoleFactor3 Dpole Crt 1 Lpole R)
    (hgt :
      ((A₀ + 1 : ℤ) * (A₁ + 1 : ℤ)) *
        ((∑ e ∈ quadBoxFinset (B - degQ R hR) (J - degV R hR)
            (min (C - degC R hR + (D - degD R hR)) ((J - degV R hR) / 2)) (D - degD R hR),
          (W - (trueWt k R hR).toNat + quadJetOrder e -
            (pf₀.Q.natDegree + pf₁.Q.natDegree + (k - 2 * h) * quadGrade e)) : ℕ) : ℤ) <
      ((A₀ + 1 : ℤ) * (A₁ + 1 : ℤ)) *
        ((W : ℤ) * quadCard B J C D - (k : ℤ) * quadSumQ B J C D + quadSumV B J C D -
          ((∑ i : I, (rank3UBD3 (m i) B J C D -
            rank3LB lb2 (m i - contactVal (quadShift (nodeL i) (word i) R))
              (B - degQ R hR) (J - degV R hR) (C - degC R hR) (D - degD R hR)) : ℕ) : ℤ)) -
      (A₁ + 1 : ℤ) * (h : ℤ) * ((A₀ + 1 : ℤ) * Lpole * quadCard B J C D -
        ((A₀ + 1 : ℤ) * pluckerU3 B J C D Lpole g₀ - pluckerG3 B J C D Lpole g₀)) -
      (A₀ + 1 : ℤ) * (h : ℤ) * ((A₁ + 1 : ℤ) * Lpole * quadCard B J C D -
        ((A₁ + 1 : ℤ) * pluckerU3 B J C D Lpole g₁ - pluckerG3 B J C D Lpole g₁))) :
    ∃ Q : Source3, ¬ (liftJet3 R ∣ Q) ∧
      Q ∈ QuadWeightedAmbient B J C D A₀ A₁ k W ∧
      Q ∈ modRPhysical3 word R m ∧
      Q ∈ singleBlockPoleSliceSpace3 Crt 0 Lpole g₀ ∧
      Q ∈ singleBlockPoleSliceSpace3 Crt 1 Lpole g₁ :=
  exists_two_pole_modR_avoid_D3 hlb2 hlo hhi Dpole Crt word hR hR m k B J C D Lpole g₀ g₁ A₀ A₁ W
    hk2h hW hB hJ hC hD hWR hB hJ hC hD hWR hBp hJp hWsub pf₀ pf₁ hgt

/-- Instant `diagD` + `rank3UBD3` 2-pole `mod-R` donor avoiding arbitrary static `P`. -/
theorem exists_two_pole_modR_avoid_diagD_D3
    {h : ℕ} (hlo : 0 < h) (hhi : h < K1.p) (Dpole : PoleData h) (Crt : CRTLift Dpole)
    (word : I → L) {R P : JetPolys3 L} (hR : R ≠ 0) (hP : P ≠ 0) (m : I → ℕ)
    (k B J C D Lpole g₀ g₁ A₀ A₁ W : ℕ)
    (hk2h : 2 * h + 3 ≤ k) (hW : 0 < W)
    (hB : degQ R hR ≤ B) (hJ : degV R hR ≤ J) (hC : degC R hR ≤ C) (hD : degD R hR ≤ D)
    (hWR : trueWt k R hR ≤ (W - 1 : ℤ))
    (hBP : degQ P hP ≤ B) (hJP : degV P hP ≤ J) (hCP : degC P hP ≤ C) (hDP : degD P hP ≤ D)
    (hWP : trueWt k P hP ≤ (W - 1 : ℤ))
    (hBp : B - degQ R hR + 1 ≤ K1.p) (hJp : J - degV R hR + 1 ≤ K1.p)
    (hWsub : ∀ i : I,
      k * (B - degQ R hR) + (m i - contactVal (quadShift (nodeL i) (word i) R)) ≤
        W - 1 - (trueWt k R hR).toNat)
    (pf₀ : PoleFactor3 Dpole Crt 0 Lpole P) (pf₁ : PoleFactor3 Dpole Crt 1 Lpole P)
    (hgt :
      ((A₀ + 1 : ℤ) * (A₁ + 1 : ℤ)) *
        ((∑ e ∈ quadBoxFinset (B - degQ P hP) (J - degV P hP)
            (min (C - degC P hP + (D - degD P hP)) ((J - degV P hP) / 2)) (D - degD P hP),
          (W - (trueWt k P hP).toNat + quadJetOrder e -
            (pf₀.Q.natDegree + pf₁.Q.natDegree + (k - 2 * h) * quadGrade e)) : ℕ) : ℤ) <
      ((A₀ + 1 : ℤ) * (A₁ + 1 : ℤ)) *
        ((W : ℤ) * quadCard B J C D - (k : ℤ) * quadSumQ B J C D + quadSumV B J C D -
          ((∑ i : I, (rank3UBD3 (m i) B J C D -
            rank3LB twoVarDiagDLB (m i - contactVal (quadShift (nodeL i) (word i) R))
              (B - degQ R hR) (J - degV R hR) (C - degC R hR) (D - degD R hR)) : ℕ) : ℤ)) -
      (A₁ + 1 : ℤ) * (h : ℤ) * ((A₀ + 1 : ℤ) * Lpole * quadCard B J C D -
        ((A₀ + 1 : ℤ) * pluckerU3 B J C D Lpole g₀ - pluckerG3 B J C D Lpole g₀)) -
      (A₀ + 1 : ℤ) * (h : ℤ) * ((A₁ + 1 : ℤ) * Lpole * quadCard B J C D -
        ((A₁ + 1 : ℤ) * pluckerU3 B J C D Lpole g₁ - pluckerG3 B J C D Lpole g₁))) :
    ∃ Q : Source3, ¬ (liftJet3 P ∣ Q) ∧
      Q ∈ QuadWeightedAmbient B J C D A₀ A₁ k W ∧
      Q ∈ modRPhysical3 word R m ∧
      Q ∈ singleBlockPoleSliceSpace3 Crt 0 Lpole g₀ ∧
      Q ∈ singleBlockPoleSliceSpace3 Crt 1 Lpole g₁ :=
  exists_two_pole_modR_avoid_D3 twoVarBlockLB_diagD_L hlo hhi Dpole Crt word hR hP m k B J C D
    Lpole g₀ g₁ A₀ A₁ W hk2h hW hB hJ hC hD hWR hBP hJP hCP hDP hWP hBp hJp hWsub pf₀ pf₁ hgt

set_option maxSynthPendingDepth 16 in
/-- **1-Pole `mod-R` Donor Avoiding Arbitrary Static `P` (`exists_one_pole_modR_avoid_D3`):**
Uses `rank3UBD3` and arbitrary `TwoVarBlockLB L pCap lb2`. -/
theorem exists_one_pole_modR_avoid_D3
    {h pCap : ℕ} {lb2 : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ}
    (hlb2 : TwoVarBlockLB L pCap lb2)
    (hlo : 0 < h) (hhi : h < K1.p) (Dpole : PoleData h) (Crt : CRTLift Dpole)
    (word : I → L) {R P : JetPolys3 L} (hR : R ≠ 0) (hP : P ≠ 0) (m : I → ℕ)
    (k B J C D Lpole g A W : ℕ)
    (hkh : h + 3 ≤ k) (hW : 0 < W)
    (hB : degQ R hR ≤ B) (hJ : degV R hR ≤ J) (hC : degC R hR ≤ C) (hD : degD R hR ≤ D)
    (hWR : trueWt k R hR ≤ (W - 1 : ℤ))
    (hBP : degQ P hP ≤ B) (hJP : degV P hP ≤ J) (hCP : degC P hP ≤ C) (hDP : degD P hP ≤ D)
    (hWP : trueWt k P hP ≤ (W - 1 : ℤ))
    (hBp : B - degQ R hR + 1 ≤ pCap) (hJp : J - degV R hR + 1 ≤ pCap)
    (hWsub : ∀ i : I,
      k * (B - degQ R hR) + (m i - contactVal (quadShift (nodeL i) (word i) R)) ≤
        W - 1 - (trueWt k R hR).toNat)
    (pf₀ : PoleFactor3 Dpole Crt 0 Lpole P)
    (hgt :
      (A + 1 : ℤ) *
        ((∑ e ∈ quadBoxFinset (B - degQ P hP) (J - degV P hP)
            (min (C - degC P hP + (D - degD P hP)) ((J - degV P hP) / 2)) (D - degD P hP),
          (W - (trueWt k P hP).toNat + quadJetOrder e -
            (pf₀.Q.natDegree + (k - h) * quadGrade e)) : ℕ) : ℤ) <
      (A + 1 : ℤ) *
        ((W : ℤ) * quadCard B J C D - (k : ℤ) * quadSumQ B J C D + quadSumV B J C D -
          ((∑ i : I, (rank3UBD3 (m i) B J C D -
            rank3LB lb2 (m i - contactVal (quadShift (nodeL i) (word i) R))
              (B - degQ R hR) (J - degV R hR) (C - degC R hR) (D - degD R hR)) : ℕ) : ℤ)) -
      (h : ℤ) * ((A + 1 : ℤ) * Lpole * quadCard B J C D -
        ((A + 1 : ℤ) * pluckerU3 B J C D Lpole g - pluckerG3 B J C D Lpole g))) :
    ∃ Q : Source3, ¬ (liftJet3 P ∣ Q) ∧
      Q ∈ QuadWeightedAmbient B J C D A 0 k W ∧
      Q ∈ modRPhysical3 word R m ∧
      Q ∈ singleBlockPoleSliceSpace3 Crt 0 Lpole g := by
  have hk : 3 ≤ k := by omega
  let Amb := QuadWeightedAmbient B J C D A 0 k W
  have ⟨hfin_Amb, hdim_Amb⟩ := quadWeightedAmbient_finite_and_finrank B J C D A 0 k W
  have : Module.Finite L Amb := hfin_Amb
  let U1 : Submodule L Source3 := Amb ⊓ modRPhysical3 word R m
  have hcodim1 := modRPhysical3_codim_le_D3 (A₀ := A) (A₁ := 0) hlb2 hk hW word hR m
    hB hJ hC hD hWR hBp hJp hWsub
  have : Module.Finite L U1 := Module.Finite.of_injective (Submodule.inclusion inf_le_left)
    (Submodule.inclusion_injective inf_le_left)
  have hU1_le : U1 ≤ QuadRectAmbient B J C D A 0 :=
    inf_le_left.trans (quadWeightedAmbient_le_rect B J C D A 0 k W)
  have hcodim2 := singleBlockPole_codim_le3 hlo hhi Dpole Crt 0 Lpole B J C D g A 0 hU1_le
  simp only [↓reduceIte, zero_add, one_mul] at hcodim2
  let Ksp : Submodule L Source3 := U1 ⊓ singleBlockPoleSliceSpace3 Crt 0 Lpole g
  have : Module.Finite L Ksp := Module.Finite.of_injective (Submodule.inclusion inf_le_left)
    (Submodule.inclusion_injective inf_le_left)
  let U_sub : Submodule L Source3 :=
    { carrier := {H | liftJet3 P * H ∈ Ksp}
      zero_mem' := by simp
      add_mem' := fun {H₁ H₂} h₁ h₂ => by
        change liftJet3 P * (H₁ + H₂) ∈ Ksp; rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
      smul_mem' := fun c {H} hH => by
        change liftJet3 P * (c • H) ∈ Ksp; rw [mul_smul_comm]; exact Submodule.smul_mem _ c hH }
  have hUsub_amb : U_sub ≤ QuadWeightedAmbient (B - degQ P hP) (J - degV P hP) (C - degC P hP)
      (D - degD P hP) A 0 k (W - (trueWt k P hP).toNat) := fun H hH =>
    exists_div_of_mul_mem_QuadWeightedAmbient hk hW hP hBP hJP hCP hDP hWP hH.1.1
  have hUsub_P0 : ∀ H ∈ U_sub, MvPolynomial.C (pf₀.Q.map (algebraMap L SeedField)) ∣
      forward3Gen (Dpole.block 0) (singleLift 0 Crt) H := fun H hH =>
    pf₀.dvd_quot H (validAt3_of_slice hH.2)
  have hWsub_pos : 0 < W - (trueWt k P hP).toNat := by
    have := trueWt_nonneg_of_three_le hk hP; omega
  have hsub_le := finrank_sub_pole_le_one_pole Crt hlo hkh hWsub_pos pf₀.Q_monic hUsub_amb hUsub_P0
  have hK_gt : Module.finrank L U_sub < Module.finrank L Ksp := by
    have hc1 : (Module.finrank L Amb : ℤ) ≤
        ((A + 1 : ℤ) * 1) *
          ((∑ i : I, (rank3UBD3 (m i) B J C D -
            rank3LB lb2 (m i - contactVal (quadShift (nodeL i) (word i) R))
              (B - degQ R hR) (J - degV R hR) (C - degC R hR) (D - degD R hR)) : ℕ) : ℤ) +
          (Module.finrank L U1 : ℤ) := by exact_mod_cast hcodim1
    have hc2 : (Module.finrank L U1 : ℤ) ≤
        (h : ℤ) * (((A + 1) * Lpole * quadCard B J C D -
          ((A + 1) * pluckerU3 B J C D Lpole g - pluckerG3 B J C D Lpole g) : ℕ) : ℤ) +
        (Module.finrank L Ksp : ℤ) := by exact_mod_cast hcodim2
    have h2 := mul_le_mul_of_nonneg_left (sub_pole_cast_le B J C D Lpole A g) (Nat.cast_nonneg h)
    have hdim_Amb' : ((A + 1 : ℤ) * ((W : ℤ) * quadCard B J C D - (k : ℤ) * quadSumQ B J C D +
        quadSumV B J C D)) ≤ (Module.finrank L Amb : ℤ) := by
      simpa only [Nat.cast_zero, zero_add, mul_one] using hdim_Amb
    have hsub_z : (Module.finrank L U_sub : ℤ) ≤
        (A + 1 : ℤ) *
          ((∑ e ∈ quadBoxFinset (B - degQ P hP) (J - degV P hP)
              (min (C - degC P hP + (D - degD P hP)) ((J - degV P hP) / 2)) (D - degD P hP),
            (W - (trueWt k P hP).toNat + quadJetOrder e -
              (pf₀.Q.natDegree + (k - h) * quadGrade e)) : ℕ) : ℤ) := by
      exact_mod_cast hsub_le
    have hlt_z : (Module.finrank L U_sub : ℤ) < (Module.finrank L Ksp : ℤ) := by linarith
    exact_mod_cast hlt_z
  let μ : U_sub →ₗ[L] Source3 :=
    { toFun := fun H => liftJet3 P * H.1
      map_add' := fun H₁ H₂ => mul_add _ H₁.1 H₂.1
      map_smul' := fun c H => by simp }
  have hμ_inj : Function.Injective μ := fun H₁ H₂ h =>
    Subtype.ext (mul_left_cancel₀ (liftJet3_ne_zero hP) h)
  have hP_le : LinearMap.range μ ≤ Ksp := by rintro _ ⟨H, rfl⟩; exact H.2
  have : Module.Finite L (LinearMap.range μ) :=
    Module.Finite.of_injective (Submodule.inclusion hP_le) (Submodule.inclusion_injective hP_le)
  have hrank_P : Module.finrank L (LinearMap.range μ) = Module.finrank L U_sub :=
    LinearMap.finrank_range_of_inj hμ_inj
  have hnot_le : ¬ (Ksp ≤ LinearMap.range μ) := fun hle => by
    have := Submodule.finrank_mono hle; omega
  rw [IsConcreteLE.not_le_iff_exists] at hnot_le
  obtain ⟨Q, hQK, hQnotP⟩ := hnot_le
  refine ⟨Q, fun ⟨H, hQH⟩ => hQnotP ⟨⟨H, show liftJet3 P * H ∈ Ksp by rwa [← hQH]⟩, hQH.symm⟩,
    hQK.1.1, hQK.1.2, hQK.2⟩

/-- **1-Pole Adaptive `mod-R` Donor Existence (`exists_one_pole_modR_donor3_D3`)** using `rank3UBD3`. -/
theorem exists_one_pole_modR_donor3_D3
    {h pCap : ℕ} {lb2 : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ}
    (hlb2 : TwoVarBlockLB L pCap lb2)
    (hlo : 0 < h) (hhi : h < K1.p) (Dpole : PoleData h) (Crt : CRTLift Dpole)
    (word : I → L) {R : JetPolys3 L} (hR : R ≠ 0) (m : I → ℕ)
    (k B J C D Lpole g A W : ℕ)
    (hkh : h + 3 ≤ k) (hW : 0 < W)
    (hB : degQ R hR ≤ B) (hJ : degV R hR ≤ J) (hC : degC R hR ≤ C) (hD : degD R hR ≤ D)
    (hWR : trueWt k R hR ≤ (W - 1 : ℤ))
    (hBp : B - degQ R hR + 1 ≤ pCap) (hJp : J - degV R hR + 1 ≤ pCap)
    (hWsub : ∀ i : I,
      k * (B - degQ R hR) + (m i - contactVal (quadShift (nodeL i) (word i) R)) ≤
        W - 1 - (trueWt k R hR).toNat)
    (pf₀ : PoleFactor3 Dpole Crt 0 Lpole R)
    (hgt :
      (A + 1 : ℤ) *
        ((∑ e ∈ quadBoxFinset (B - degQ R hR) (J - degV R hR)
            (min (C - degC R hR + (D - degD R hR)) ((J - degV R hR) / 2)) (D - degD R hR),
          (W - (trueWt k R hR).toNat + quadJetOrder e -
            (pf₀.Q.natDegree + (k - h) * quadGrade e)) : ℕ) : ℤ) <
      (A + 1 : ℤ) *
        ((W : ℤ) * quadCard B J C D - (k : ℤ) * quadSumQ B J C D + quadSumV B J C D -
          ((∑ i : I, (rank3UBD3 (m i) B J C D -
            rank3LB lb2 (m i - contactVal (quadShift (nodeL i) (word i) R))
              (B - degQ R hR) (J - degV R hR) (C - degC R hR) (D - degD R hR)) : ℕ) : ℤ)) -
      (h : ℤ) * ((A + 1 : ℤ) * Lpole * quadCard B J C D -
        ((A + 1 : ℤ) * pluckerU3 B J C D Lpole g - pluckerG3 B J C D Lpole g))) :
    ∃ Q : Source3, ¬ (liftJet3 R ∣ Q) ∧
      Q ∈ QuadWeightedAmbient B J C D A 0 k W ∧
      Q ∈ modRPhysical3 word R m ∧
      Q ∈ singleBlockPoleSliceSpace3 Crt 0 Lpole g :=
  exists_one_pole_modR_avoid_D3 hlb2 hlo hhi Dpole Crt word hR hR m k B J C D Lpole g A W
    hkh hW hB hJ hC hD hWR hB hJ hC hD hWR hBp hJp hWsub pf₀ hgt

end Rank3UBD3Donors

/-! ### Section 2: Unified Spatial `Z / E / W` Chain Rules (`j ∈ {1, 2, 3}`) -/

section SpatialChainRules

lemma pderiv1_quadShift {F : Type*} [Field F] (x r : F) (P : JetPolys3 F) :
    MvPolynomial.pderiv 1 (quadShift x r P) =
      quadShift x r (MvPolynomial.pderiv 1 P) +
        MvPolynomial.C Polynomial.X * quadShift x r (MvPolynomial.pderiv 0 P) := by
  induction P using MvPolynomial.induction_on with
  | C p =>
    rw [quadShift_apply, recenter3_C, pureQuadShift_C, MvPolynomial.pderiv_C,
      MvPolynomial.pderiv_C, MvPolynomial.pderiv_C, map_zero, mul_zero, add_zero]
  | add P₁ P₂ h₁ h₂ => simp only [map_add, h₁, h₂, mul_add]; ring
  | mul_X P₁ j ih =>
    have hX : ∀ i : Fin 4, MvPolynomial.pderiv (1 : Fin 4) (quadShift x r (MvPolynomial.X i)) =
        quadShift x r (Pi.single (M := fun _ : Fin 4 => JetPolys3 F) 1 1 i) +
          MvPolynomial.C Polynomial.X * quadShift x r (Pi.single (M := fun _ : Fin 4 => JetPolys3 F) 0 1 i) := by
      rintro ⟨i, hi⟩
      match i, hi with
      | 0, _ =>
        change MvPolynomial.pderiv (1 : Fin 4) (quadShift x r (MvPolynomial.X 0)) =
            quadShift x r (Pi.single (M := fun _ : Fin 4 => JetPolys3 F) 1 1 0) +
              MvPolynomial.C Polynomial.X * quadShift x r (Pi.single (M := fun _ : Fin 4 => JetPolys3 F) 0 1 0)
        rw [quadShift_apply, recenter3_X0, map_add, pureQuadShift_C, pureQuadShift_X0,
          Pi.single_eq_of_ne (by decide), Pi.single_eq_same, map_zero, map_one]
        simp [MvPolynomial.pderiv_X]
      | 1, _ =>
        change MvPolynomial.pderiv (1 : Fin 4) (quadShift x r (MvPolynomial.X 1)) =
            quadShift x r (Pi.single (M := fun _ : Fin 4 => JetPolys3 F) 1 1 1) +
              MvPolynomial.C Polynomial.X * quadShift x r (Pi.single (M := fun _ : Fin 4 => JetPolys3 F) 0 1 1)
        rw [quadShift_apply, recenter3_X1, pureQuadShift_X1,
          Pi.single_eq_same, Pi.single_eq_of_ne (by decide), map_zero, map_one]
        simp [MvPolynomial.pderiv_X]
      | 2, _ =>
        change MvPolynomial.pderiv (1 : Fin 4) (quadShift x r (MvPolynomial.X 2)) =
            quadShift x r (Pi.single (M := fun _ : Fin 4 => JetPolys3 F) 1 1 2) +
              MvPolynomial.C Polynomial.X * quadShift x r (Pi.single (M := fun _ : Fin 4 => JetPolys3 F) 0 1 2)
        rw [quadShift_apply, recenter3_X2, pureQuadShift_X2,
          Pi.single_eq_of_ne (by decide), Pi.single_eq_of_ne (by decide), map_zero]
        simp [MvPolynomial.pderiv_X]
      | 3, _ =>
        change MvPolynomial.pderiv (1 : Fin 4) (quadShift x r (MvPolynomial.X 3)) =
            quadShift x r (Pi.single (M := fun _ : Fin 4 => JetPolys3 F) 1 1 3) +
              MvPolynomial.C Polynomial.X * quadShift x r (Pi.single (M := fun _ : Fin 4 => JetPolys3 F) 0 1 3)
        rw [quadShift_apply, recenter3_X3, pureQuadShift_X3,
          Pi.single_eq_of_ne (by decide), Pi.single_eq_of_ne (by decide), map_zero]
        simp [MvPolynomial.pderiv_X]
    rw [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul,
      ih, map_add, map_add, map_mul, map_mul, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X,
      hX j, map_mul, map_mul]; ring

lemma pderiv2_quadShift {F : Type*} [Field F] (x r : F) (P : JetPolys3 F) :
    MvPolynomial.pderiv 2 (quadShift x r P) =
      quadShift x r (MvPolynomial.pderiv 2 P) -
        MvPolynomial.C (Polynomial.X ^ 2) * quadShift x r (MvPolynomial.pderiv 0 P) := by
  induction P using MvPolynomial.induction_on with
  | C p =>
    rw [quadShift_apply, recenter3_C, pureQuadShift_C, MvPolynomial.pderiv_C,
      MvPolynomial.pderiv_C, MvPolynomial.pderiv_C, map_zero, mul_zero, sub_zero]
  | add P₁ P₂ h₁ h₂ => simp only [map_add, h₁, h₂, mul_add]; ring
  | mul_X P₁ j ih =>
    have hX : ∀ i : Fin 4, MvPolynomial.pderiv (2 : Fin 4) (quadShift x r (MvPolynomial.X i)) =
        quadShift x r (Pi.single (M := fun _ : Fin 4 => JetPolys3 F) 2 1 i) -
          MvPolynomial.C (Polynomial.X ^ 2) * quadShift x r (Pi.single (M := fun _ : Fin 4 => JetPolys3 F) 0 1 i) := by
      rintro ⟨i, hi⟩
      match i, hi with
      | 0, _ =>
        change MvPolynomial.pderiv (2 : Fin 4) (quadShift x r (MvPolynomial.X 0)) =
            quadShift x r (Pi.single (M := fun _ : Fin 4 => JetPolys3 F) 2 1 0) -
              MvPolynomial.C (Polynomial.X ^ 2) * quadShift x r (Pi.single (M := fun _ : Fin 4 => JetPolys3 F) 0 1 0)
        rw [quadShift_apply, recenter3_X0, map_add, pureQuadShift_C, pureQuadShift_X0,
          Pi.single_eq_of_ne (by decide), Pi.single_eq_same, map_zero, map_one]
        simp [MvPolynomial.pderiv_X]
      | 1, _ =>
        change MvPolynomial.pderiv (2 : Fin 4) (quadShift x r (MvPolynomial.X 1)) =
            quadShift x r (Pi.single (M := fun _ : Fin 4 => JetPolys3 F) 2 1 1) -
              MvPolynomial.C (Polynomial.X ^ 2) * quadShift x r (Pi.single (M := fun _ : Fin 4 => JetPolys3 F) 0 1 1)
        rw [quadShift_apply, recenter3_X1, pureQuadShift_X1,
          Pi.single_eq_of_ne (by decide), Pi.single_eq_of_ne (by decide), map_zero]
        simp [MvPolynomial.pderiv_X]
      | 2, _ =>
        change MvPolynomial.pderiv (2 : Fin 4) (quadShift x r (MvPolynomial.X 2)) =
            quadShift x r (Pi.single (M := fun _ : Fin 4 => JetPolys3 F) 2 1 2) -
              MvPolynomial.C (Polynomial.X ^ 2) * quadShift x r (Pi.single (M := fun _ : Fin 4 => JetPolys3 F) 0 1 2)
        rw [quadShift_apply, recenter3_X2, pureQuadShift_X2,
          Pi.single_eq_same, Pi.single_eq_of_ne (by decide), map_zero, map_one]
        simp [MvPolynomial.pderiv_X]
      | 3, _ =>
        change MvPolynomial.pderiv (2 : Fin 4) (quadShift x r (MvPolynomial.X 3)) =
            quadShift x r (Pi.single (M := fun _ : Fin 4 => JetPolys3 F) 2 1 3) -
              MvPolynomial.C (Polynomial.X ^ 2) * quadShift x r (Pi.single (M := fun _ : Fin 4 => JetPolys3 F) 0 1 3)
        rw [quadShift_apply, recenter3_X3, pureQuadShift_X3,
          Pi.single_eq_of_ne (by decide), Pi.single_eq_of_ne (by decide), map_zero]
        simp [MvPolynomial.pderiv_X]
    rw [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul,
      ih, map_add, map_add, map_mul, map_mul, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X,
      hX j, map_mul, map_mul]; ring

/-- **Unified Spatial `Z / E / W` Chain Rule (`pderiv_spatial_iter_mem_contactIdeal`):**
For EVERY field `F`, EVERY `j : Fin 4` with `1 ≤ j.val` (`Z = 1, E = 2, W = 3`), and EVERY `o, s : ℕ`:
`quadShift x r P ∈ contactIdeal o →`
`quadShift x r ((MvPolynomial.pderiv j)^[s] P) ∈ contactIdeal (o - min ((4 - j.val) * s) (((4 - j.val) * o) / 4))`. -/
theorem pderiv_spatial_iter_mem_contactIdeal {F : Type*} [Field F] {x r : F} {P : JetPolys3 F}
    {j : Fin 4} (hj : 1 ≤ j.val) {o s : ℕ}
    (hP : quadShift x r P ∈ contactIdeal o) :
    quadShift x r ((MvPolynomial.pderiv j)^[s] P) ∈
      contactIdeal (o - min ((4 - j.val) * s) (((4 - j.val) * o) / 4)) := by
  let sgn : F := if j = 2 then -1 else 1
  let A : JetPolys3 F →ₗ[F] JetPolys3 F :=
    (MvPolynomial.pderiv j).toLinearMap.restrictScalars F
  let B : JetPolys3 F →ₗ[F] JetPolys3 F :=
    ((LinearMap.mulLeft (Polynomial F) (MvPolynomial.C (Polynomial.C sgn * Polynomial.X ^ j.val))).comp
      (MvPolynomial.pderiv (0 : Fin 4)).toLinearMap).restrictScalars F
  have hA_eq : ∀ Q : JetPolys3 F, A Q = MvPolynomial.pderiv j Q := fun _ => rfl
  have hB_eq : ∀ Q : JetPolys3 F,
      B Q = MvPolynomial.C (Polynomial.C sgn * Polynomial.X ^ j.val) * MvPolynomial.pderiv 0 Q :=
    fun _ => rfl
  have hAB : ∀ Q : JetPolys3 F, A (B Q) = B (A Q) := fun Q => by
    rw [hA_eq, hB_eq, hA_eq, hB_eq, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add]
    refine congrArg (MvPolynomial.C (Polynomial.C sgn * Polynomial.X ^ j.val) * ·) ?_
    apply MvPolynomial.ext; intro e
    rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv,
      MvPolynomial.coeff_pderiv]
    have hadd : e + Finsupp.single j 1 + Finsupp.single (0 : Fin 4) 1 =
        e + Finsupp.single (0 : Fin 4) 1 + Finsupp.single j 1 := by abel
    have hne0 : j ≠ 0 := fun h0 => by subst h0; simp at hj
    have h0 : (e + Finsupp.single j 1 : Fin 4 →₀ ℕ) 0 = e 0 := by simp [hne0.symm]
    have hj' : (e + Finsupp.single (0 : Fin 4) 1 : Fin 4 →₀ ℕ) j = e j := by simp [hne0]
    rw [hadd, h0, hj']; ring
  have hcases : j = 1 ∨ j = 2 ∨ j = 3 := by
    rcases j with ⟨jv, hjv⟩
    match jv, hjv with
    | 0, _ => simp at hj
    | 1, _ => left; rfl
    | 2, _ => right; left; rfl
    | 3, _ => right; right; rfl
  have hstep : ∀ Q : JetPolys3 F,
      quadShift x r (MvPolynomial.pderiv j Q) = A (quadShift x r Q) - B (quadShift x r Q) := by
    intro Q
    have h0 := pderiv0_quadShift x r Q
    rcases hcases with rfl | rfl | rfl
    · have h1 := pderiv1_quadShift x r Q
      rw [hA_eq, hB_eq, h0]; dsimp only [sgn]
      rw [ite_eq_right (by decide : (1 : Fin 4) ≠ 2)]
      simp only [Fin.val_one, pow_one, map_one, one_mul]
      linear_combination -h1
    · have h2 := pderiv2_quadShift x r Q
      rw [hA_eq, hB_eq, h0]; dsimp only [sgn]
      rw [ite_eq_left rfl]
      simp only [Fin.val_two, map_neg, map_one, neg_mul, one_mul]
      linear_combination -h2
    · have h3 := Koala7065.QuadModR.pderiv3_quadShift x r Q
      rw [hA_eq, hB_eq, h0]; dsimp only [sgn]
      rw [ite_eq_right (by decide : (3 : Fin 4) ≠ 2)]
      simp only [show (3 : Fin 4).val = 3 by decide, map_one, one_mul]
      linear_combination -h3
  have hA_iter_B : ∀ m (Q : JetPolys3 F), A^[m] (B Q) = B (A^[m] Q) := by
    intro m; induction m with
    | zero => intro Q; rfl
    | succ m ih => intro Q; rw [Function.iterate_succ_apply' A, ih, hAB, Function.iterate_succ_apply' A]
  have hA_B_iter : ∀ n m (Q : JetPolys3 F), A^[n] (B^[m] Q) = B^[m] (A^[n] Q) := by
    intro n m; induction m with
    | zero => intro Q; rfl
    | succ m ih => intro Q; rw [Function.iterate_succ_apply' B, hA_iter_B, ih, Function.iterate_succ_apply' B]
  have hA_iter_sub : ∀ n (Q₁ Q₂ : JetPolys3 F), A^[n] (Q₁ - Q₂) = A^[n] Q₁ - A^[n] Q₂ := by
    intro n; induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro Q₁ Q₂
      rw [Function.iterate_succ_apply' A, ih, map_sub, ← Function.iterate_succ_apply' A,
        ← Function.iterate_succ_apply' A]
  have hB_iter_sub : ∀ n (Q₁ Q₂ : JetPolys3 F), B^[n] (Q₁ - Q₂) = B^[n] Q₁ - B^[n] Q₂ := by
    intro n; induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro Q₁ Q₂
      rw [Function.iterate_succ_apply' B, ih, map_sub, ← Function.iterate_succ_apply' B,
        ← Function.iterate_succ_apply' B]
  have hB_pow : ∀ k (Q : JetPolys3 F) (e : Fin 4 →₀ ℕ) (a : ℕ),
      coeff3 (B^[k] Q) e a ≠ 0 →
      j.val * k ≤ a ∧ coeff3 Q (e + Finsupp.single 0 k) (a - j.val * k) ≠ 0 := by
    intro k; induction k with
    | zero => intro Q e a hnz; simpa using hnz
    | succ k ihk =>
      intro Q e a hnz
      rw [Function.iterate_succ_apply', hB_eq] at hnz
      unfold coeff3 at hnz
      rw [MvPolynomial.coeff_C_mul, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul'] at hnz
      split_ifs at hnz with haj
      · rw [MvPolynomial.coeff_pderiv, ← Nat.cast_succ, Polynomial.coeff_mul_natCast] at hnz
        obtain ⟨hjk, hQ⟩ := ihk Q (e + Finsupp.single 0 1) (a - j.val)
          (left_ne_zero_of_mul (right_ne_zero_of_mul hnz))
        refine ⟨by rw [Nat.mul_succ]; omega, ?_⟩
        have heq1 : e + Finsupp.single (0 : Fin 4) 1 + Finsupp.single (0 : Fin 4) k =
            e + Finsupp.single (0 : Fin 4) (k + 1) := by
          rw [add_assoc, ← Finsupp.single_add]; congr 2; omega
        have heq2 : a - j.val - j.val * k = a - j.val * (k + 1) := by rw [Nat.mul_succ]; omega
        rwa [heq1, heq2] at hQ
      · exact (hnz (mul_zero sgn)).elim
  have hA_pow : ∀ k (Q : JetPolys3 F) (e : Fin 4 →₀ ℕ) (a : ℕ),
      coeff3 (A^[k] Q) e a ≠ 0 → coeff3 Q (e + Finsupp.single j k) a ≠ 0 := by
    intro k; induction k with
    | zero => intro Q e a hnz; simpa using hnz
    | succ k ihk =>
      intro Q e a hnz
      rw [Function.iterate_succ_apply', hA_eq] at hnz
      unfold coeff3 at hnz; rw [MvPolynomial.coeff_pderiv, ← Nat.cast_succ, Polynomial.coeff_mul_natCast] at hnz
      have hQ := ihk Q (e + Finsupp.single j 1) a (left_ne_zero_of_mul hnz)
      have heq : e + Finsupp.single j 1 + Finsupp.single j k = e + Finsupp.single j (k + 1) := by
        rw [add_assoc, ← Finsupp.single_add]; congr 2; omega
      rwa [heq] at hQ
  have hmem_AB : ∀ (n m : ℕ), n + m = s →
      A^[n] (B^[m] (quadShift x r P)) ∈
        contactIdeal (o - min ((4 - j.val) * s) (((4 - j.val) * o) / 4)) := by
    intro n m hnm e a hlt; by_contra hnz
    have h1 := hA_pow n (B^[m] (quadShift x r P)) e a hnz
    obtain ⟨hjm, h2⟩ := hB_pow m (quadShift x r P) (e + Finsupp.single j n) a h1
    have hge_o : o ≤ contactWeight (e + Finsupp.single j n + Finsupp.single 0 m) (a - j.val * m) := by
      by_contra hlt_o; exact h2 (hP _ _ (not_le.mp hlt_o))
    unfold contactWeight at hlt hge_o
    have hne0 : j ≠ 0 := fun h0 => by subst h0; simp at hj
    have he0 : (e + Finsupp.single j n + Finsupp.single (0 : Fin 4) m : Fin 4 →₀ ℕ) 0 = e 0 + m := by
      simp [hne0.symm]
    rw [he0] at hge_o
    rcases hcases with rfl | rfl | rfl
    · simp only [Fin.val_one] at hlt hge_o hjm; omega
    · simp only [Fin.val_two] at hlt hge_o hjm; omega
    · simp only [show (3 : Fin 4).val = 3 by decide] at hlt hge_o hjm; omega
  have hgen : ∀ (k n m : ℕ), k + n + m = s →
      A^[n] (B^[m] (quadShift x r ((MvPolynomial.pderiv j)^[k] P))) ∈
        contactIdeal (o - min ((4 - j.val) * s) (((4 - j.val) * o) / 4)) := by
    intro k; induction k with
    | zero => intro n m hnm; exact hmem_AB n m (by omega)
    | succ k ih =>
      intro n m hnm
      rw [Function.iterate_succ_apply', hstep, hB_iter_sub, hA_iter_sub]
      apply Submodule.sub_mem
      · have h1 : A^[n] (B^[m] (A (quadShift x r ((MvPolynomial.pderiv j)^[k] P)))) =
            A^[n + 1] (B^[m] (quadShift x r ((MvPolynomial.pderiv j)^[k] P))) := by
          rw [hA_B_iter n m, ← Function.iterate_succ_apply A, ← hA_B_iter (n + 1) m]
        rw [h1]; exact ih (n + 1) m (by omega)
      · have h2 : A^[n] (B^[m] (B (quadShift x r ((MvPolynomial.pderiv j)^[k] P)))) =
            A^[n] (B^[m + 1] (quadShift x r ((MvPolynomial.pderiv j)^[k] P))) := by
          rw [← Function.iterate_succ_apply B]
        rw [h2]; exact ih n (m + 1) (by omega)
  exact hgen s 0 0 (by omega)

/-- Higher-order `E`-chain rule (`j = 2`): `o - min (2 * s) (o / 2)`. -/
theorem pderiv2_iter_mem_contactIdeal {F : Type*} [Field F] {x r : F} {P : JetPolys3 F} {o s : ℕ}
    (hP : quadShift x r P ∈ contactIdeal o) :
    quadShift x r ((MvPolynomial.pderiv 2)^[s] P) ∈ contactIdeal (o - min (2 * s) (o / 2)) := by
  have h := pderiv_spatial_iter_mem_contactIdeal (j := 2) (by decide) (s := s) hP
  simpa only [show 4 - (2 : Fin 4).val = 2 by decide, show 2 * o / 4 = o / 2 by omega] using h

/-- Higher-order `Z`-chain rule (`j = 1`): `o - min (3 * s) ((3 * o) / 4)`. -/
theorem pderiv1_iter_mem_contactIdeal {F : Type*} [Field F] {x r : F} {P : JetPolys3 F} {o s : ℕ}
    (hP : quadShift x r P ∈ contactIdeal o) :
    quadShift x r ((MvPolynomial.pderiv 1)^[s] P) ∈ contactIdeal (o - min (3 * s) ((3 * o) / 4)) := by
  have h := pderiv_spatial_iter_mem_contactIdeal (j := 1) (by decide) (s := s) hP
  simpa only [show 4 - (1 : Fin 4).val = 3 by decide] using h

/-- Degree bound for `evalAt3 (pderiv j R) f` for ANY spatial coordinate `j : Fin 4`. -/
lemma natDegree_evalAt3_pderiv_le {F : Type*} [Field F] {k : ℕ} (hk : 3 ≤ k)
    (j : Fin 4) {R : JetPolys3 F} (hR : R ≠ 0) (f : Polynomial F) (hf : f.natDegree ≤ k)
    (hW : k - j.val ≤ (trueWt k R hR).toNat) :
    (QuadNodeRank.evalAt3 (MvPolynomial.pderiv j R) f).natDegree ≤
      (trueWt k R hR).toNat - (k - j.val) := by
  have hWR0 := trueWt_nonneg_of_three_le hk hR
  have h1 : f.derivative.natDegree ≤ k - 1 := (Polynomial.natDegree_derivative_le (p := f)).trans (by omega)
  have h2 : (hasse2 f).natDegree ≤ k - 2 := (hasse2_natDegree_le f).trans (by omega)
  have h3 : (hasse3 f).natDegree ≤ k - 3 := (hasse3_natDegree_le f).trans (by omega)
  rw [QuadNodeRank.evalAt3, (MvPolynomial.pderiv j R).as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun e he => ?_
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
    (fun _ _ => pow_zero _), Fin.prod_univ_four]
  simp only [MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', RingHom.id_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_mul, map_pow]
  have hce_ne : (MvPolynomial.pderiv j R).coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
  set d0 := ((MvPolynomial.pderiv j R).coeff e).natDegree
  have hld : ((MvPolynomial.pderiv j R).coeff e).coeff d0 ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hce_ne
  rw [MvPolynomial.coeff_pderiv, ← Nat.cast_succ, Polynomial.coeff_mul_natCast] at hld
  have hnzR : coeff3 R (e + Finsupp.single j 1) d0 ≠ 0 := left_ne_zero_of_mul hld
  have hwt := QuadNodeRank.le_maxWeight
    (w := fun e a => (a : ℤ) + (k : ℤ) * (quadGrade e : ℤ) - (quadJetOrder e : ℤ)) hR hnzR
  have hq_eq : quadGrade (e + Finsupp.single j 1) = quadGrade e + 1 := by
    unfold quadGrade; fin_cases j <;> (simp; omega)
  have hv_eq : quadJetOrder (e + Finsupp.single j 1) = quadJetOrder e + j.val := by
    unfold quadJetOrder
    fin_cases j
    · simp
    · simp; omega
    · simp; omega
    · simp; omega
  rw [hq_eq, hv_eq] at hwt
  have hjet_deg : (f ^ e 0 * f.derivative ^ e 1 * hasse2 f ^ e 2 * hasse3 f ^ e 3).natDegree +
      quadJetOrder e ≤ k * quadGrade e := by
    have d0' : (f ^ e 0).natDegree ≤ e 0 * k := (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left _ hf)
    have d1' : (f.derivative ^ e 1).natDegree ≤ e 1 * (k - 1) := (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left _ h1)
    have d2' : (hasse2 f ^ e 2).natDegree ≤ e 2 * (k - 2) := (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left _ h2)
    have d3' : (hasse3 f ^ e 3).natDegree ≤ e 3 * (k - 3) := (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left _ h3)
    have hmul := (Polynomial.natDegree_mul_le).trans (Nat.add_le_add
      ((Polynomial.natDegree_mul_le).trans (Nat.add_le_add
        ((Polynomial.natDegree_mul_le).trans (Nat.add_le_add d0' d1')) d2')) d3')
    unfold quadGrade quadJetOrder
    have hk1 : e 1 * (k - 1) + e 1 = e 1 * k := by rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
    have hk2 : e 2 * (k - 2) + 2 * e 2 = e 2 * k := by
      calc e 2 * (k - 2) + 2 * e 2 = e 2 * (k - 2) + e 2 * 2 := by ring
        _ = e 2 * ((k - 2) + 2) := (Nat.mul_add _ _ _).symm
        _ = e 2 * k := by rw [Nat.sub_add_cancel (by omega)]
    have hk3 : e 3 * (k - 3) + 3 * e 3 = e 3 * k := by
      calc e 3 * (k - 3) + 3 * e 3 = e 3 * (k - 3) + e 3 * 3 := by ring
        _ = e 3 * ((k - 3) + 3) := (Nat.mul_add _ _ _).symm
        _ = e 3 * k := by rw [Nat.sub_add_cancel hk]
    have hmul_sum : k * (e 0 + e 1 + e 2 + e 3) = e 0 * k + e 1 * k + e 2 * k + e 3 * k := by ring
    omega
  have hprod := Polynomial.natDegree_mul_le (p := (MvPolynomial.pderiv j R).coeff e)
    (q := f ^ e 0 * f.derivative ^ e 1 * hasse2 f ^ e 2 * hasse3 f ^ e 3)
  have hwt' : (d0 : ℤ) + (k : ℤ) * (quadGrade e : ℤ) + (k : ℤ) - ((quadJetOrder e : ℤ) + j.val) ≤
      trueWt k R hR := by
    have hmulk : (k : ℤ) * ((quadGrade e + 1 : ℕ) : ℤ) = (k : ℤ) * (quadGrade e : ℤ) + (k : ℤ) := by
      push_cast; ring
    have hvz : ((quadJetOrder e + j.val : ℕ) : ℤ) = (quadJetOrder e : ℤ) + j.val := by push_cast; ring
    change _ ≤ trueWt k R hR at hwt
    rw [hmulk, hvz] at hwt; linarith
  change ((MvPolynomial.pderiv j R).coeff e * (f ^ e 0 * f.derivative ^ e 1 * hasse2 f ^ e 2 * hasse3 f ^ e 3)).natDegree ≤ _
  have hj3 : j.val ≤ 3 := by omega
  omega

/-- **Unified `Z / E / W` Chain Rule + Pole Credit Bound (`sum_c_chain_le_of_dRdX`):**
For ANY `j : Fin 4` with `1 ≤ j.val` (`Z = 1, E = 2, W = 3`), bounds the sum of shifted contact
orders along `hits` plus pole degrees `G₀'.natDegree + G₁'.natDegree` by `(trueWt k R).toNat - (k - j.val)`. -/
theorem sum_c_chain_le_of_dRdX {h k : ℕ} {Dpole : PoleData h}
    (hk : 3 ≤ k) (word : I → L) {j : Fin 4} (hj : 1 ≤ j.val) {R : JetPolys3 L} (hR : R ≠ 0)
    (hW : k - j.val ≤ (trueWt k R hR).toNat)
    (hnode : ∀ i n, (Dpole.block i).eval (nodeL n) ≠ 0)
    {G₀' G₁' : Polynomial L} (hG₀m : G₀'.Monic) (hG₁m : G₁'.Monic)
    {Lpole : ℕ} (hG₀d : G₀' ∣ (Dpole.block 0) ^ Lpole) (hG₁d : G₁' ∣ (Dpole.block 1) ^ Lpole)
    (Spoly : Polynomial K) (hdeg : (liftPoly Spoly).natDegree ≤ k)
    (hdR_ne : QuadNodeRank.evalAt3 (MvPolynomial.pderiv j R) (liftPoly Spoly) ≠ 0)
    (hG₀_eval : G₀' ∣ QuadNodeRank.evalAt3 (MvPolynomial.pderiv j R) (liftPoly Spoly))
    (hG₁_eval : G₁' ∣ QuadNodeRank.evalAt3 (MvPolynomial.pderiv j R) (liftPoly Spoly))
    (hits : Finset I) (hhits : ∀ n ∈ hits, (liftPoly Spoly).eval (nodeL n) = word n) :
    (∑ n ∈ hits, (contactVal (quadShift (nodeL n) (word n) R) -
        min (4 - j.val) (((4 - j.val) * contactVal (quadShift (nodeL n) (word n) R)) / 4))) +
      G₀'.natDegree + G₁'.natDegree ≤ (trueWt k R hR).toNat - (k - j.val) := by
  let E := QuadNodeRank.evalAt3 (MvPolynomial.pderiv j R) (liftPoly Spoly)
  have hcop_of_dvd : ∀ {u v u' v' : Polynomial L}, IsCoprime u v → u' ∣ u → v' ∣ v → IsCoprime u' v' := by
    rintro u v u' v' ⟨a, b, hab⟩ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨a * x, b * y, by linear_combination hab⟩
  have hcopG : IsCoprime G₀' G₁' := hcop_of_dvd (Dpole.coprime.pow (m := Lpole) (n := Lpole)) hG₀d hG₁d
  have hG01_dvd : G₀' * G₁' ∣ E := hcopG.mul_dvd hG₀_eval hG₁_eval
  have hroot (n : I) : IsCoprime (Polynomial.X - Polynomial.C (nodeL n)) (G₀' * G₁') := by
    have h0 : IsCoprime (Polynomial.X - Polynomial.C (nodeL n)) (Dpole.block 0) :=
      (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr (by rw [Polynomial.dvd_iff_isRoot]; exact hnode 0 n)
    have h1 : IsCoprime (Polynomial.X - Polynomial.C (nodeL n)) (Dpole.block 1) :=
      (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr (by rw [Polynomial.dvd_iff_isRoot]; exact hnode 1 n)
    exact IsCoprime.mul_right (hcop_of_dvd (h0.pow_right (n := Lpole)) dvd_rfl hG₀d)
      (hcop_of_dvd (h1.pow_right (n := Lpole)) dvd_rfl hG₁d)
  let c (n : I) : ℕ := contactVal (quadShift (nodeL n) (word n) R) -
    min (4 - j.val) (((4 - j.val) * contactVal (quadShift (nodeL n) (word n) R)) / 4)
  have hnodeL_inj : Function.Injective nodeL := (algebraMap K L).injective.comp node.injective
  have hprod_dvd : (∏ n ∈ hits, (Polynomial.X - Polynomial.C (nodeL n)) ^ (c n)) ∣ E := by
    refine prod_X_sub_C_pow_dvd_gen hnodeL_inj fun n hn => ?_
    have hL_ne : quadShift (nodeL n) (word n) R ≠ 0 :=
      fun h0 => hR (quadShift_injective (nodeL n) (word n) (h0.trans (map_zero _).symm))
    have hmem : quadShift (nodeL n) (word n) R ∈ contactIdeal (contactVal (quadShift (nodeL n) (word n) R)) :=
      (mem_contactIdeal_iff_contactVal hL_ne).mpr le_rfl
    have hchain := pderiv_spatial_iter_mem_contactIdeal hj (s := 1) hmem
    rw [Function.iterate_one, mul_one] at hchain
    exact evalAt3_contact hchain (liftPoly Spoly) (hhits n hn)
  have hcop_all : IsCoprime (∏ n ∈ hits, (Polynomial.X - Polynomial.C (nodeL n)) ^ (c n)) (G₀' * G₁') :=
    IsCoprime.prod_left fun n _ => (hroot n).pow_left
  have htot_dvd : (∏ n ∈ hits, (Polynomial.X - Polynomial.C (nodeL n)) ^ (c n)) * (G₀' * G₁') ∣ E :=
    hcop_all.mul_dvd hprod_dvd hG01_dvd
  have hdeg_le := (Polynomial.natDegree_le_of_dvd htot_dvd hdR_ne).trans
    (natDegree_evalAt3_pderiv_le hk j hR (liftPoly Spoly) hdeg hW)
  have hm1 : (∏ n ∈ hits, (Polynomial.X - Polynomial.C (nodeL n)) ^ (c n)).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun n _ => (Polynomial.monic_X_sub_C _).pow _
  rw [Polynomial.natDegree_mul hm1.ne_zero (hG₀m.mul hG₁m).ne_zero,
    Polynomial.natDegree_mul hG₀m.ne_zero hG₁m.ne_zero, natDegree_prod_X_sub_C_pow_gen] at hdeg_le
  dsimp only [c] at hdeg_le
  omega

end SpatialChainRules

end

end Koala7065.QuadModRWrappers

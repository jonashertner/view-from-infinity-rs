import ProximityPrize.SubmissionLower.QuadModRPole7065

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 24000

/-!
# Order-3 Adaptive `mod-R` Donors, `W`-Chain Rule, Johnson Dual, and Theorem F2 (`QuadModR7065.lean`)

Builds on `QuadModRPole7065.lean` (Gap A coalescing-safe pole shift and `V_sub` dimension bounds):

1. **Section 1 (Adaptive `mod-R` Physical Subspace, Donors, `W`-Chain Rule, and Johnson Dual):**
   - `twoVarBlockLB_vand2_L`: instant instantiation of `QuadModRVand.twoVarBlock_finrank_ge_vand2`
     over `K1_14.L` (`char L = K1.p = 2,130,706,433`).
   - `modRPhysical3` (supporting node-adaptive truncation depths `m : I → ℕ`),
     `sourceHasse3_mem_modRPhysical3`, `mixed3_mem_modRPhysical3`, `atL3_contact_mod3`,
     `evalAt3_contact_mod3`, and `modRPhysical3_codim_le` parameterized by ANY
     `TwoVarBlockLB L pCap lb2`.
   - `evalAt3_zero_of_two_pole_modR`, `evalAt3_zero_of_one_pole_modR`,
     `evalAt3_mixed3_zero_of_two_pole_modR`, `exists_two_pole_modR_donor3`, and
     `exists_one_pole_modR_donor3`.
   - Higher-order `W`-chain rule `pderiv3_iter_mem_contactIdeal` (`o - min s (o / 4)`),
     `4/3` zero-loss bound `three_mul_le_four_mul_chain`, `sum_c_chain_le_of_dRdW`,
     Johnson 3-line double counting `sum_sq_agree_le`, and exact integer quadratic dual
     `johnson_linear_quad_bound`.
2. **Section 2 (Theorem F2: 6-Line `Hasse_Y^3(A_1) = 0` Identity & Exact `rb ∈ {3, 4, 5}` Bounds):**
   - `jetSliceY`, `hasseXYEval`, `coeff_quadShift_t1_Z4`, `coeff_quadShift_t3_Z3W`,
     `coeff_quadShift_tu_ZvW`, `mult_A1_ge_three_of_order_ge_three`, and
     `hasseY3_A1_eq_zero_of_order_ge_four`.
   - Unified `deg_Y ≤ 2` multiplicity-3 dichotomy `degY_le_two_mult3_dichotomy`, and exact bounds
     `theorem_F2_rb3`, `theorem_F2_rb4`, and `theorem_F2_rb5` unconditionally closing
     `R ∈ {(3,3,0,1), (4,3,1,1), (5,3,1,1)}`.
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
open Koala7065.QuadNodeRank (JetPolys3 quadGrade quadJetOrder QuadBox contactWeight quadCard
  quadSumQ quadSumV quadBoxFinset mem_quadBoxFinset_iff quadBoxFinset_moments quadBoxSubmodule
  coeff3 mono3 coeff3_zero coeff3_add coeff3_smul coeff3_sum coeff3_mono3 mono3_decomp
  jetPolys3_ext jetPolys3_as_sum mem_supp3_iff supp3 recenter3 recenter3_C recenter3_X0
  recenter3_X1 recenter3_X2 recenter3_X3 recenter3_mem_quadBoxSubmodule pureQuadShift
  pureQuadShift_C pureQuadShift_X0 pureQuadShift_X1 pureQuadShift_X2 pureQuadShift_X3
  quadShift quadShift_apply quadShift_injective contactIdeal mem_contactIdeal_iff
  evalAt3_contact evalAt3_contact_mod contactVal contactVal_le mem_contactIdeal_iff_contactVal
  TrueWeightLE quadSpace quadSpace_le_quadBoxSubmodule degQ degV degC degD trueWt
  mem_quadSpace_iff_caps box_inter_ideal_eq quadTrunc coeff3_quadTrunc ker_quadTrunc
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
open Koala7065.QuadModRBlock (rank3UB rank3LB twoVarVand2LB quadLocalRank_le_rank3UB)
open Koala7065.QuadModRVand (TwoVarBlockLB twoVarBlock_finrank_ge_vand2 quadLocalRank_ge_rank3LB)
open scoped Polynomial BigOperators Classical

/-! ### Section 1: Adaptive `mod-R` Physical Space, `W`-Chain Rule, Johnson Dual, and 2-Pole / 1-Pole Donors -/

section ModRDonorsAndChain

/-- Instant `TwoVarBlockLB L K1.p twoVarVand2LB` instance over `K1_14.L` (`char L = K1.p`). -/
theorem twoVarBlockLB_vand2_L : TwoVarBlockLB L K1.p twoVarVand2LB := by
  haveI : CharP L K1.p := charP_of_injective_ringHom (algebraMap K L).injective K1.p
  exact twoVarBlock_finrank_ge_vand2 (F := L) (pCap := K1.p) fun n hn0 hnp hcast => by
    have hdvd : K1.p ∣ n := (CharP.cast_eq_zero_iff L K1.p n).mp hcast
    exact (not_le_of_gt hnp) (Nat.le_of_dvd hn0 hdvd)

/-- Adaptive Order-3 `mod-R` physical contact subspace on `Source3` with node-dependent
truncation order `m : I → ℕ`. -/
def modRPhysical3 (word : I → L) (R : JetPolys3 L) (m : I → ℕ) : Submodule L Source3 where
  carrier := {P | ∀ i : I, ∀ u : Exponent,
    quadShift (nodeL i) (word i) (seedSlice3 u P) ∈
      contactIdeal (m i) ⊔ Ideal.span {quadShift (nodeL i) (word i) R}}
  zero_mem' := fun _ _ => by simp
  add_mem' := fun {P Q} hP hQ i u => by
    rw [map_add, map_add]; exact Submodule.add_mem _ (hP i u) (hQ i u)
  smul_mem' := fun c {P} hP i u => by
    rw [map_smul, map_smul, Algebra.smul_def]; exact Ideal.mul_mem_left _ _ (hP i u)

lemma sourceHasse3_mem_modRPhysical3 (word : I → L) (R : JetPolys3 L) (m : I → ℕ)
    (j : Fin 2) (r : ℕ) {P : Source3} (hP : P ∈ modRPhysical3 word R m) :
    sourceHasse3 j r P ∈ modRPhysical3 word R m := by
  intro i u
  have hslice : seedSlice3 u (sourceHasse3 j r P) =
      ((u j + r).choose r : L) • seedSlice3 (u + Finsupp.single j r) P := by
    apply jetPolys3_ext; intro e a
    rw [coeff3_smul, coeff3_seedSlice3, coeff3_seedSlice3, coeffAt3_sourceHasse3]
  rw [hslice, map_smul, Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ (hP i (u + Finsupp.single j r))

lemma mixed3_mem_modRPhysical3 (word : I → L) (R : JetPolys3 L) (m : I → ℕ)
    (a b : ℕ) {P : Source3} (hP : P ∈ modRPhysical3 word R m) :
    mixed3 a b P ∈ modRPhysical3 word R m := by
  have each (j : Fin 2) (n : ℕ) (Q : Source3) (hq : Q ∈ modRPhysical3 word R m) :
      (src3 j)^[n] Q ∈ modRPhysical3 word R m := by
    induction n with
    | zero => exact hq
    | succ n ih =>
      rw [Function.iterate_succ_apply', ← hasse3_seed]
      exact sourceHasse3_mem_modRPhysical3 word R m j 1 ih
  exact each 1 b _ (each 0 a _ hP)

/-- Exact contact divisibility for `modRPhysical3` along any polynomial `F : Polynomial L`
annihilating `R` (`QuadNodeRank.evalAt3 R F = 0`). -/
theorem atL3_contact_mod3 {word : I → L} {R : JetPolys3 L} {m : I → ℕ} {P : Source3}
    (hP : P ∈ modRPhysical3 word R m) (z : K) (F : Polynomial L) (k : I)
    (hhit : F.eval (nodeL k) = word k) (hR0 : QuadNodeRank.evalAt3 R F = 0) :
    (Polynomial.X - Polynomial.C (nodeL k)) ^ (m k) ∣ atL3 P z F := by
  let U : Finset Exponent :=
    P.support.biUnion fun e => (P.coeff e).support.biUnion fun a => ((P.coeff e).coeff a).support
  have hP_sum : P = ∑ u ∈ U,
      liftJet3 (seedSlice3 u P) * MvPolynomial.C (Polynomial.C (MvPolynomial.monomial u 1)) := by
    apply source3_ext; intro e a s
    change coeffAt3 P e a s =
      (((∑ u ∈ U, liftJet3 (seedSlice3 u P) *
        MvPolynomial.C (Polynomial.C (MvPolynomial.monomial u 1))).coeff e).coeff a).coeff s
    rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
    have hterm (u : Exponent) :
        (((liftJet3 (seedSlice3 u P) *
          MvPolynomial.C (Polynomial.C (MvPolynomial.monomial u 1))).coeff e).coeff a).coeff s =
        if u = s then coeffAt3 P e a s else 0 := by
      rw [mul_comm, MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul, MvPolynomial.coeff_monomial_mul']
      simp only [one_mul]
      change (if u ≤ s then coeffAt3 (liftJet3 (seedSlice3 u P)) e a (s - u) else 0) = _
      rw [coeffAt3_liftJet3, coeff3_seedSlice3]
      by_cases hus : u = s
      · subst hus; simp
      · split_ifs with hle h0
        · exfalso; apply hus; exact le_antisymm hle (tsub_eq_zero_iff_le.mp h0)
        · rfl
        · rfl
    rw [Finset.sum_congr rfl fun u _ => hterm u]
    by_cases hs : s ∈ U
    · rw [Finset.sum_eq_single s (fun u _ hu => ite_eq_right hu) (fun h => (h hs).elim), ite_eq_left rfl]
    · rw [Finset.sum_eq_zero (fun u hu => ite_eq_right (fun (h : u = s) => hs (h ▸ hu)))]
      by_contra hnz
      apply hs
      simp only [U, Finset.mem_biUnion, MvPolynomial.mem_support_iff, Polynomial.mem_support_iff]
      refine ⟨e, fun he => hnz (by simp [coeffAt3, he]), a, fun ha => hnz (by simp [coeffAt3, ha]), hnz⟩
  have hatL3_sum : atL3 P z F = ∑ u ∈ U,
      QuadNodeRank.evalAt3 (seedSlice3 u P) F * Polynomial.C (evalSeedAt z (MvPolynomial.monomial u 1)) := by
    conv_lhs => rw [hP_sum]
    change MvPolynomial.eval₂Hom _ _ _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_mul]
    congr 1
    · exact atL3_liftJet3 (seedSlice3 u P) z F
    · simp
  rw [hatL3_sum]
  refine Finset.dvd_sum fun u _ => dvd_mul_of_dvd_left ?_ _
  exact evalAt3_contact_mod (hP k u) F hhit hR0

lemma evalAt3_contact_mod3 {word : I → L} {R : JetPolys3 L} {m : I → ℕ} {P : Source3}
    (hP : P ∈ modRPhysical3 word R m) (z : K) (S : Polynomial K) (k : I)
    (hhit : (liftPoly S).eval (nodeL k) = word k) (hR0 : QuadNodeRank.evalAt3 R (liftPoly S) = 0) :
    (Polynomial.X - Polynomial.C (nodeL k)) ^ (m k) ∣ QuadSource.evalAt3 P z S :=
  atL3_contact_mod3 hP z (liftPoly S) k hhit hR0

set_option maxSynthPendingDepth 16 in
/-- **Modular Adaptive `mod-R` Codimension Bound (`modRPhysical3_codim_le`):**
Parameterized by ANY `TwoVarBlockLB L pCap lb2`! -/
theorem modRPhysical3_codim_le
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
        (∑ i : I, (rank3UB (m i) B J C D -
          rank3LB lb2 (m i - contactVal (quadShift (nodeL i) (word i) R))
            (B - degQ R hR) (J - degV R hR) (C - degC R hR) (D - degD R hR))) +
      Module.finrank L (QuadWeightedAmbient B J C D A₀ A₁ k W ⊓ modRPhysical3 word R m : Submodule L Source3) := by
  let Amb := QuadWeightedAmbient B J C D A₀ A₁ k W
  have ⟨hfin_Amb, _⟩ := quadWeightedAmbient_finite_and_finrank B J C D A₀ A₁ k W
  haveI : Module.Finite L Amb := hfin_Amb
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
    haveI := (finrank_quadSpaceShifted L k (W - 1) 0 B J C D).1
    exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  haveI : Module.Finite L V_sl := hVsl_fin
  have hR_sub : ∀ H ∈ V_sub, R * H ∈ V_sl := by
    intro H hH
    have hWR0 := trueWt_nonneg_of_three_le hk hR
    have hWR' : trueWt k R hR ≤ ((W - 1 : ℕ) : ℤ) := by omega
    exact ((box_inter_ideal_eq hR hB hJ hC hD hWR0 hWR' (R * H)).mpr ⟨H, hH, rfl⟩).1
  let Rng (i : I) := LinearMap.range ((modRMap (nodeL i) (word i) R (m i)).domRestrict V_sl)
  haveI (i : I) : Module.Finite L (Rng i) := Module.Finite.range _
  have hRng_le (i : I) : Module.finrank L (Rng i) ≤
      rank3UB (m i) B J C D -
        rank3LB lb2 (m i - contactVal (quadShift (nodeL i) (word i) R))
          (B - degQ R hR) (J - degV R hR) (C - degC R hR) (D - degD R hR) := by
    have hq := quotient_rank_le (nodeL i) (word i) hR (m i) V_sl V_sub hR_sub
    have hub := quadLocalRank_le_rank3UB (m := m i) (nodeL i) (word i) V_sl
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
    haveI : Module.Finite L (Amb ⊓ modRPhysical3 word R m : Submodule L Source3) :=
      Module.Finite.of_injective (Submodule.inclusion (inf_le_left : Amb ⊓ modRPhysical3 word R m ≤ Amb))
        (Submodule.inclusion_injective _)
    exact LinearMap.finrank_le_finrank_of_injective hinj
  have htarget : Module.finrank L (∀ p : I × RectSet, Rng p.1) ≤
      ((A₀ + 1) * (A₁ + 1)) *
        ∑ i : I, (rank3UB (m i) B J C D -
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

/-- Product of distinct `(X - C (nodeF j)) ^ (m j)` divides `R0` over ANY field `F`. -/
lemma prod_X_sub_C_pow_dvd_gen {F : Type*} [Field F] {ι : Type*} [DecidableEq ι]
    {nodeF : ι → F} (hinj : Function.Injective nodeF)
    {hits : Finset ι} {m : ι → ℕ} {R0 : Polynomial F}
    (hdvd : ∀ j ∈ hits, (Polynomial.X - Polynomial.C (nodeF j)) ^ (m j) ∣ R0) :
    (∏ j ∈ hits, (Polynomial.X - Polynomial.C (nodeF j)) ^ (m j)) ∣ R0 := by
  induction hits using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons]
    have ha_dvd := hdvd a (Finset.mem_cons_self a s)
    have hs_dvd := ih fun j hj => hdvd j (Finset.mem_cons_of_mem hj)
    have hcop : IsCoprime ((Polynomial.X - Polynomial.C (nodeF a)) ^ (m a))
        (∏ j ∈ s, (Polynomial.X - Polynomial.C (nodeF j)) ^ (m j)) := by
      refine IsCoprime.prod_right fun j hj => ?_
      have hne : nodeF a ≠ nodeF j := fun h => ha (hinj h ▸ hj)
      have hlin : IsCoprime (Polynomial.X - Polynomial.C (nodeF a))
          (Polynomial.X - Polynomial.C (nodeF j)) :=
        (Polynomial.irreducible_X_sub_C (nodeF a)).coprime_iff_not_dvd.mpr (by
          rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C]; exact sub_ne_zero.mpr hne)
      exact hlin.pow
    exact hcop.mul_dvd ha_dvd hs_dvd

lemma natDegree_prod_X_sub_C_pow_gen {F : Type*} [Field F] {ι : Type*} [DecidableEq ι]
    (nodeF : ι → F) (hits : Finset ι) (m : ι → ℕ) :
    (∏ j ∈ hits, (Polynomial.X - Polynomial.C (nodeF j)) ^ (m j)).natDegree =
      ∑ j ∈ hits, m j := by
  induction hits using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hm1 : ((Polynomial.X - Polynomial.C (nodeF a)) ^ (m a)).Monic :=
      (Polynomial.monic_X_sub_C _).pow _
    have hm2 : (∏ j ∈ s, (Polynomial.X - Polynomial.C (nodeF j)) ^ (m j)).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun j _ => (Polynomial.monic_X_sub_C _).pow _
    rw [Finset.prod_cons, Finset.sum_cons, Polynomial.natDegree_mul hm1.ne_zero hm2.ne_zero,
      Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one, ih]

private lemma nodeL_injective : Function.Injective nodeL :=
  (algebraMap K L).injective.comp node.injective

/-- **2-Pole Adaptive `mod-R` Evaluation Vanishing (`evalAt3_zero_of_two_pole_modR`).** -/
theorem evalAt3_zero_of_two_pole_modR
    {h k B J C D Lpole g₀ g₁ A₀ A₁ W : ℕ} {Dpole : PoleData h} (Crt : CRTLift Dpole)
    (word : I → L) {R : JetPolys3 L} {m : I → ℕ}
    (hk : 3 ≤ k) (hW : 0 < W)
    (hnode : ∀ i j, (Dpole.block i).eval (nodeL j) ≠ 0)
    {P : Source3}
    (hAmb : P ∈ QuadWeightedAmbient B J C D A₀ A₁ k W)
    (hModR : P ∈ modRPhysical3 word R m)
    (hPole0 : P ∈ singleBlockPoleSliceSpace3 Crt 0 Lpole g₀)
    (hPole1 : P ∈ singleBlockPoleSliceSpace3 Crt 1 Lpole g₁)
    (z : K) (Spoly : Polynomial K) (hres : MarkResidues Dpole z Spoly)
    (hdeg : (liftPoly Spoly).natDegree ≤ k)
    (hR0 : QuadNodeRank.evalAt3 R (liftPoly Spoly) = 0)
    (hits : Finset I)
    (hhits : ∀ j ∈ hits, (liftPoly Spoly).eval (nodeL j) = word j)
    (hWle : W ≤ (∑ j ∈ hits, m j) + 2 * h * Lpole)
    (r₀ r₁ : ℕ) (hr₀ : r₀ ≤ g₀) (hr₁ : r₁ ≤ g₁) :
    QuadSource.evalAt3 (sourceHasse3 1 r₁ (sourceHasse3 0 r₀ P)) z Spoly = 0 := by
  set Q := sourceHasse3 1 r₁ (sourceHasse3 0 r₀ P)
  have hQdeg := evalAt3_natDegree_lt_of_quadWeighted hk hW
    (sourceHasse3_mem_quadWeightedAmbient 1 r₁ (sourceHasse3_mem_quadWeightedAmbient 0 r₀ hAmb)) z Spoly hdeg
  have hQmodR : Q ∈ modRPhysical3 word R m :=
    sourceHasse3_mem_modRPhysical3 word R m 1 r₁ (sourceHasse3_mem_modRPhysical3 word R m 0 r₀ hModR)
  have hQpole0 : (Dpole.block 0) ^ Lpole ∣ QuadSource.evalAt3 Q z Spoly := by
    have hP0' := sourceHasse3_other_mem_singleBlockPoleSliceSpace3 Crt 0 Lpole g₀ r₁ hPole0
    rw [show Q = sourceHasse3 0 r₀ (sourceHasse3 1 r₁ P) from sourceHasse3_comm 1 0 r₁ r₀ P]
    exact Koala7065.QuadPlucker.evalAt3_single_pole Crt 0
      (mem_singleBlockPoleSpace3_of_sliceSpace3 Crt 0 Lpole g₀ hP0') hres r₀ hr₀
  have hQpole1 : (Dpole.block 1) ^ Lpole ∣ QuadSource.evalAt3 Q z Spoly := by
    have hP1' := sourceHasse3_other_mem_singleBlockPoleSliceSpace3 Crt 1 Lpole g₁ r₀ hPole1
    exact Koala7065.QuadPlucker.evalAt3_single_pole Crt 1
      (mem_singleBlockPoleSpace3_of_sliceSpace3 Crt 1 Lpole g₁ hP1') hres r₁ hr₁
  have hQpole : (poleProduct Dpole) ^ Lpole ∣ QuadSource.evalAt3 Q z Spoly := by
    rw [poleProduct, mul_pow]
    exact (Dpole.coprime.pow (m := Lpole) (n := Lpole)).mul_dvd hQpole0 hQpole1
  by_contra hne
  obtain ⟨R0, hR0eq⟩ := hQpole
  have hR0_ne : R0 ≠ 0 := fun h => hne (by rw [hR0eq, h, mul_zero])
  have hmonic : (poleProduct Dpole).Monic := (Dpole.monic 0).mul (Dpole.monic 1)
  have hDdeg : (poleProduct Dpole).natDegree = 2 * h := by
    rw [poleProduct, Polynomial.natDegree_mul (Dpole.monic 0).ne_zero (Dpole.monic 1).ne_zero,
      Dpole.degree 0, Dpole.degree 1]; omega
  have hR0_deg : R0.natDegree < ∑ j ∈ hits, m j := by
    rw [hR0eq, Polynomial.natDegree_mul (pow_ne_zero _ hmonic.ne_zero) hR0_ne,
      Polynomial.natDegree_pow, hDdeg] at hQdeg
    have hcomm : Lpole * (2 * h) = 2 * h * Lpole := by ring
    omega
  have hroot (j : I) : IsCoprime (Polynomial.X - Polynomial.C (nodeL j)) (poleProduct Dpole) :=
    (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr (by
      rw [Polynomial.dvd_iff_isRoot]
      simpa [Polynomial.IsRoot, poleProduct] using mul_ne_zero (hnode 0 j) (hnode 1 j))
  have hprod_dvd : (∏ j ∈ hits, (Polynomial.X - Polynomial.C (nodeL j)) ^ (m j)) ∣ R0 :=
    prod_X_sub_C_pow_dvd_gen nodeL_injective fun j hj =>
      (hroot j).pow.dvd_of_dvd_mul_left (hR0eq ▸ evalAt3_contact_mod3 hQmodR z Spoly j (hhits j hj) hR0)
  have hle := Polynomial.natDegree_le_of_dvd hprod_dvd hR0_ne
  rw [natDegree_prod_X_sub_C_pow_gen] at hle
  omega

/-- **1-Pole Adaptive `mod-R` Evaluation Vanishing (`evalAt3_zero_of_one_pole_modR`).** -/
theorem evalAt3_zero_of_one_pole_modR
    {h k B J C D Lpole g A W : ℕ} {Dpole : PoleData h} (Crt : CRTLift Dpole)
    (word : I → L) {R : JetPolys3 L} {m : I → ℕ}
    (hk : 3 ≤ k) (hW : 0 < W)
    (hnode : ∀ j, (Dpole.block 0).eval (nodeL j) ≠ 0)
    {P : Source3}
    (hAmb : P ∈ QuadWeightedAmbient B J C D A 0 k W)
    (hModR : P ∈ modRPhysical3 word R m)
    (hPole0 : P ∈ singleBlockPoleSliceSpace3 Crt 0 Lpole g)
    (z : K) (Spoly : Polynomial K) (hres : MarkResidues Dpole z Spoly)
    (hdeg : (liftPoly Spoly).natDegree ≤ k)
    (hR0 : QuadNodeRank.evalAt3 R (liftPoly Spoly) = 0)
    (hits : Finset I)
    (hhits : ∀ j ∈ hits, (liftPoly Spoly).eval (nodeL j) = word j)
    (hWle : W ≤ (∑ j ∈ hits, m j) + h * Lpole)
    (r : ℕ) (hr : r ≤ g) :
    QuadSource.evalAt3 (sourceHasse3 0 r P) z Spoly = 0 := by
  set Q := sourceHasse3 0 r P
  have hQdeg := evalAt3_natDegree_lt_of_quadWeighted hk hW
    (sourceHasse3_mem_quadWeightedAmbient 0 r hAmb) z Spoly hdeg
  have hQmodR : Q ∈ modRPhysical3 word R m := sourceHasse3_mem_modRPhysical3 word R m 0 r hModR
  have hQpole := Koala7065.QuadPlucker.evalAt3_single_pole Crt 0
    (mem_singleBlockPoleSpace3_of_sliceSpace3 Crt 0 Lpole g hPole0) hres r hr
  by_contra hne
  obtain ⟨R0, hR0eq⟩ := hQpole
  have hR0_ne : R0 ≠ 0 := fun h => hne (by rw [hR0eq, h, mul_zero])
  have hR0_deg : R0.natDegree < ∑ j ∈ hits, m j := by
    rw [hR0eq, Polynomial.natDegree_mul (pow_ne_zero _ (Dpole.monic 0).ne_zero) hR0_ne,
      Polynomial.natDegree_pow, Dpole.degree 0] at hQdeg
    have hcomm : Lpole * h = h * Lpole := mul_comm _ _
    omega
  have hroot (j : I) : IsCoprime (Polynomial.X - Polynomial.C (nodeL j)) (Dpole.block 0) :=
    (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr (by
      rw [Polynomial.dvd_iff_isRoot]; exact hnode j)
  have hprod_dvd : (∏ j ∈ hits, (Polynomial.X - Polynomial.C (nodeL j)) ^ (m j)) ∣ R0 :=
    prod_X_sub_C_pow_dvd_gen nodeL_injective fun j hj =>
      (hroot j).pow.dvd_of_dvd_mul_left (hR0eq ▸ evalAt3_contact_mod3 hQmodR z Spoly j (hhits j hj) hR0)
  have hle := Polynomial.natDegree_le_of_dvd hprod_dvd hR0_ne
  rw [natDegree_prod_X_sub_C_pow_gen] at hle
  omega

/-- Seed-derivative `mixed3 a b` companion of `evalAt3_zero_of_two_pole_modR`. -/
theorem evalAt3_mixed3_zero_of_two_pole_modR
    {h k B J C D Lpole g₀ g₁ A₀ A₁ W : ℕ} {Dpole : PoleData h} (Crt : CRTLift Dpole)
    (word : I → L) {R : JetPolys3 L} {m : I → ℕ}
    (hk : 3 ≤ k) (hW : 0 < W)
    (hnode : ∀ i j, (Dpole.block i).eval (nodeL j) ≠ 0)
    {P : Source3}
    (hAmb : P ∈ QuadWeightedAmbient B J C D A₀ A₁ k W)
    (hModR : P ∈ modRPhysical3 word R m)
    (hPole0 : P ∈ singleBlockPoleSliceSpace3 Crt 0 Lpole g₀)
    (hPole1 : P ∈ singleBlockPoleSliceSpace3 Crt 1 Lpole g₁)
    (z : K) (Spoly : Polynomial K) (hres : MarkResidues Dpole z Spoly)
    (hdeg : (liftPoly Spoly).natDegree ≤ k)
    (hR0 : QuadNodeRank.evalAt3 R (liftPoly Spoly) = 0)
    (hits : Finset I)
    (hhits : ∀ j ∈ hits, (liftPoly Spoly).eval (nodeL j) = word j)
    (a b : ℕ)
    (hWle : W ≤ (∑ j ∈ hits, m j) + h * (Lpole - 4 * (a - g₀)) + h * (Lpole - 4 * (b - g₁))) :
    QuadSource.evalAt3 (mixed3 a b P) z Spoly = 0 := by
  set Q := mixed3 a b P
  have hQdeg := evalAt3_natDegree_lt_of_quadWeighted hk hW (mixed3_amb hAmb a b) z Spoly hdeg
  have hQmodR : Q ∈ modRPhysical3 word R m := mixed3_mem_modRPhysical3 word R m a b hModR
  let n₀ := Lpole - 4 * (a - g₀)
  let n₁ := Lpole - 4 * (b - g₁)
  have hQpole0 : (Dpole.block 0) ^ n₀ ∣ QuadSource.evalAt3 Q z Spoly :=
    Koala7065.QuadColumns.validAt3_to_pole (first_pole3 hPole0 a b) hres
  have hQpole1 : (Dpole.block 1) ^ n₁ ∣ QuadSource.evalAt3 Q z Spoly :=
    Koala7065.QuadColumns.validAt3_to_pole (second_pole3 hPole1 a b) hres
  let Ppole := (Dpole.block 0) ^ n₀ * (Dpole.block 1) ^ n₁
  have hQpole : Ppole ∣ QuadSource.evalAt3 Q z Spoly :=
    (Dpole.coprime.pow (m := n₀) (n := n₁)).mul_dvd hQpole0 hQpole1
  by_contra hne
  obtain ⟨R0, hR0eq⟩ := hQpole
  have hR0_ne : R0 ≠ 0 := fun h => hne (by rw [hR0eq, h, mul_zero])
  have hPmonic : Ppole.Monic := ((Dpole.monic 0).pow n₀).mul ((Dpole.monic 1).pow n₁)
  have hPdeg : Ppole.natDegree = h * n₀ + h * n₁ := by
    rw [Polynomial.natDegree_mul ((Dpole.monic 0).pow n₀).ne_zero ((Dpole.monic 1).pow n₁).ne_zero,
      Polynomial.natDegree_pow, Polynomial.natDegree_pow, Dpole.degree 0, Dpole.degree 1]; ring
  have hR0_deg : R0.natDegree < ∑ j ∈ hits, m j := by
    dsimp only [n₀, n₁] at hPdeg
    rw [hR0eq, Polynomial.natDegree_mul hPmonic.ne_zero hR0_ne, hPdeg] at hQdeg; omega
  have hroot (j : I) : IsCoprime (Polynomial.X - Polynomial.C (nodeL j)) Ppole := by
    have h0 : IsCoprime (Polynomial.X - Polynomial.C (nodeL j)) (Dpole.block 0) :=
      (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr (by rw [Polynomial.dvd_iff_isRoot]; exact hnode 0 j)
    have h1 : IsCoprime (Polynomial.X - Polynomial.C (nodeL j)) (Dpole.block 1) :=
      (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr (by rw [Polynomial.dvd_iff_isRoot]; exact hnode 1 j)
    exact IsCoprime.mul_right (h0.pow_right) (h1.pow_right)
  have hprod_dvd : (∏ j ∈ hits, (Polynomial.X - Polynomial.C (nodeL j)) ^ (m j)) ∣ R0 :=
    prod_X_sub_C_pow_dvd_gen nodeL_injective fun j hj =>
      (hroot j).pow_left.dvd_of_dvd_mul_left (hR0eq ▸ evalAt3_contact_mod3 hQmodR z Spoly j (hhits j hj) hR0)
  have hle := Polynomial.natDegree_le_of_dvd hprod_dvd hR0_ne
  rw [natDegree_prod_X_sub_C_pow_gen] at hle
  omega

set_option maxSynthPendingDepth 16 in
/-- **2-Pole Adaptive `mod-R` Donor Existence (`exists_two_pole_modR_donor3`).** -/
theorem exists_two_pole_modR_donor3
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
          ((∑ i : I, (rank3UB (m i) B J C D -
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
      Q ∈ singleBlockPoleSliceSpace3 Crt 1 Lpole g₁ := by
  have hk : 3 ≤ k := by omega
  let Amb := QuadWeightedAmbient B J C D A₀ A₁ k W
  have ⟨hfin_Amb, hdim_Amb⟩ := quadWeightedAmbient_finite_and_finrank B J C D A₀ A₁ k W
  haveI : Module.Finite L Amb := hfin_Amb
  let U1 : Submodule L Source3 := Amb ⊓ modRPhysical3 word R m
  have hcodim1 := modRPhysical3_codim_le (A₀ := A₀) (A₁ := A₁) hlb2 hk hW word hR m hB hJ hC hD hWR hBp hJp hWsub
  have : Module.Finite L U1 := Module.Finite.of_injective (Submodule.inclusion inf_le_left)
    (Submodule.inclusion_injective inf_le_left)
  have hU1_le : U1 ≤ QuadRectAmbient B J C D A₀ A₁ :=
    inf_le_left.trans (quadWeightedAmbient_le_rect B J C D A₀ A₁ k W)
  have hcodim2 := singleBlockPole_codim_le3 hlo hhi Dpole Crt 0 Lpole B J C D g₀ A₀ A₁ hU1_le
  simp only [↓reduceIte] at hcodim2
  let U2 : Submodule L Source3 := U1 ⊓ singleBlockPoleSliceSpace3 Crt 0 Lpole g₀
  haveI : Module.Finite L U2 := Module.Finite.of_injective (Submodule.inclusion inf_le_left)
    (Submodule.inclusion_injective inf_le_left)
  have hU2_le : U2 ≤ QuadRectAmbient B J C D A₀ A₁ := inf_le_left.trans hU1_le
  have hcodim3 := singleBlockPole_codim_le3 hlo hhi Dpole Crt 1 Lpole B J C D g₁ A₀ A₁ hU2_le
  simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte] at hcodim3
  let Ksp : Submodule L Source3 := U2 ⊓ singleBlockPoleSliceSpace3 Crt 1 Lpole g₁
  haveI : Module.Finite L Ksp := Module.Finite.of_injective (Submodule.inclusion inf_le_left)
    (Submodule.inclusion_injective inf_le_left)
  let U_sub : Submodule L Source3 :=
    { carrier := {H | liftJet3 R * H ∈ Ksp}
      zero_mem' := by simp
      add_mem' := fun {H₁ H₂} h₁ h₂ => by change liftJet3 R * (H₁ + H₂) ∈ Ksp; rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
      smul_mem' := fun c {H} hH => by change liftJet3 R * (c • H) ∈ Ksp; rw [mul_smul_comm]; exact Submodule.smul_mem _ c hH }
  have hUsub_amb : U_sub ≤ QuadWeightedAmbient (B - degQ R hR) (J - degV R hR) (C - degC R hR)
      (D - degD R hR) A₀ A₁ k (W - (trueWt k R hR).toNat) := fun H hH =>
    exists_div_of_mul_mem_QuadWeightedAmbient hk hW hR hB hJ hC hD hWR hH.1.1.1
  have hUsub_P0 : ∀ H ∈ U_sub, MvPolynomial.C (pf₀.Q.map (algebraMap L SeedField)) ∣
      forward3Gen (Dpole.block 0) (singleLift 0 Crt) H := fun H hH =>
    pf₀.dvd_quot H (validAt3_of_slice hH.1.2)
  have hUsub_P1 : ∀ H ∈ U_sub, MvPolynomial.C (pf₁.Q.map (algebraMap L SeedField)) ∣
      forward3Gen (Dpole.block 1) (singleLift 1 Crt) H := fun H hH =>
    pf₁.dvd_quot H (validAt3_of_slice hH.2)
  have hcopQ : IsCoprime pf₀.Q pf₁.Q := by
    obtain ⟨u, v, huv⟩ := Dpole.coprime.pow (m := Lpole) (n := Lpole)
    exact ⟨u * pf₀.M, v * pf₁.M, by linear_combination huv + u * pf₀.mul_eq + v * pf₁.mul_eq⟩
  have hWsub_pos : 0 < W - (trueWt k R hR).toNat := by
    have := trueWt_nonneg_of_three_le hk hR; omega
  have hsub_le := finrank_sub_pole_le_two_pole Crt hlo hk2h hWsub_pos pf₀.Q_monic pf₁.Q_monic hcopQ
    hUsub_amb hUsub_P0 hUsub_P1
  have hK_gt : Module.finrank L U_sub < Module.finrank L Ksp := by
    have hsub_pole (Ai gi : ℕ) :
        (((Ai + 1) * Lpole * quadCard B J C D -
          ((Ai + 1) * pluckerU3 B J C D Lpole gi - pluckerG3 B J C D Lpole gi) : ℕ) : ℤ) ≤
        ((Ai + 1 : ℤ) * Lpole * quadCard B J C D -
          ((Ai + 1 : ℤ) * pluckerU3 B J C D Lpole gi - pluckerG3 B J C D Lpole gi)) := by
      have hbd : (Ai + 1) * pluckerU3 B J C D Lpole gi - pluckerG3 B J C D Lpole gi ≤
          (Ai + 1) * Lpole * quadCard B J C D := by
        have h1 := simple_pole_kernel_finrank_ge3 L 0 Ai Lpole B J C D gi 0 1 0 one_ne_zero
        have ⟨hfin_s, hdim_s⟩ := singleSeedSlice3_finite_and_finrank L 0 Ai Lpole B J C D
        haveI := hfin_s
        exact h1.trans ((Submodule.finrank_le _).trans_eq hdim_s)
      set P0 := (Ai + 1) * pluckerU3 B J C D Lpole gi
      set G0 := pluckerG3 B J C D Lpole gi
      set M0 := (Ai + 1) * Lpole * quadCard B J C D
      have hP0 : (P0 : ℤ) = (Ai + 1 : ℤ) * pluckerU3 B J C D Lpole gi := by simp [P0]
      have hM0 : (M0 : ℤ) = (Ai + 1 : ℤ) * Lpole * quadCard B J C D := by simp [M0]
      rw [← hP0, ← hM0]; omega
    have hc1 : (Module.finrank L Amb : ℤ) ≤
        ((A₀ + 1 : ℤ) * (A₁ + 1 : ℤ)) *
          ((∑ i : I, (rank3UB (m i) B J C D -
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
    have h2 : ((A₁ + 1 : ℤ) * (h : ℤ)) * (((A₀ + 1) * Lpole * quadCard B J C D -
          ((A₀ + 1) * pluckerU3 B J C D Lpole g₀ - pluckerG3 B J C D Lpole g₀) : ℕ) : ℤ) ≤
        ((A₁ + 1 : ℤ) * (h : ℤ)) * ((A₀ + 1 : ℤ) * Lpole * quadCard B J C D -
          ((A₀ + 1 : ℤ) * pluckerU3 B J C D Lpole g₀ - pluckerG3 B J C D Lpole g₀)) :=
      mul_le_mul_of_nonneg_left (hsub_pole A₀ g₀) (by positivity)
    have h3 : ((A₀ + 1 : ℤ) * (h : ℤ)) * (((A₁ + 1) * Lpole * quadCard B J C D -
          ((A₁ + 1) * pluckerU3 B J C D Lpole g₁ - pluckerG3 B J C D Lpole g₁) : ℕ) : ℤ) ≤
        ((A₀ + 1 : ℤ) * (h : ℤ)) * ((A₁ + 1 : ℤ) * Lpole * quadCard B J C D -
          ((A₁ + 1 : ℤ) * pluckerU3 B J C D Lpole g₁ - pluckerG3 B J C D Lpole g₁)) :=
      mul_le_mul_of_nonneg_left (hsub_pole A₁ g₁) (by positivity)
    have hsub_z : (Module.finrank L U_sub : ℤ) ≤
        ((A₀ + 1 : ℤ) * (A₁ + 1 : ℤ)) *
          ((∑ e ∈ quadBoxFinset (B - degQ R hR) (J - degV R hR)
              (min (C - degC R hR + (D - degD R hR)) ((J - degV R hR) / 2)) (D - degD R hR),
            (W - (trueWt k R hR).toNat + quadJetOrder e -
              (pf₀.Q.natDegree + pf₁.Q.natDegree + (k - 2 * h) * quadGrade e)) : ℕ) : ℤ) := by
      exact_mod_cast hsub_le
    have hlt_z : (Module.finrank L U_sub : ℤ) < (Module.finrank L Ksp : ℤ) := by linarith
    exact_mod_cast hlt_z
  let μ : U_sub →ₗ[L] Source3 :=
    { toFun := fun H => liftJet3 R * H.1
      map_add' := fun H₁ H₂ => mul_add _ H₁.1 H₂.1
      map_smul' := fun c H => by simp [mul_smul_comm] }
  have hμ_inj : Function.Injective μ := fun H₁ H₂ h =>
    Subtype.ext (mul_left_cancel₀ (liftJet3_ne_zero hR) h)
  have hR_le : LinearMap.range μ ≤ Ksp := by rintro _ ⟨H, rfl⟩; exact H.2
  haveI : Module.Finite L (LinearMap.range μ) :=
    Module.Finite.of_injective (Submodule.inclusion hR_le) (Submodule.inclusion_injective hR_le)
  have hrank_R : Module.finrank L (LinearMap.range μ) = Module.finrank L U_sub :=
    LinearMap.finrank_range_of_inj hμ_inj
  have hnot_le : ¬ (Ksp ≤ LinearMap.range μ) := fun hle => by
    have := Submodule.finrank_mono hle; omega
  rw [IsConcreteLE.not_le_iff_exists] at hnot_le
  obtain ⟨Q, hQK, hQnotR⟩ := hnot_le
  refine ⟨Q, fun ⟨H, hQH⟩ => hQnotR ⟨⟨H, show liftJet3 R * H ∈ Ksp by rwa [← hQH]⟩, hQH.symm⟩,
    hQK.1.1.1, hQK.1.1.2, hQK.1.2, hQK.2⟩

set_option maxSynthPendingDepth 16 in
/-- **1-Pole Adaptive `mod-R` Donor Existence (`exists_one_pole_modR_donor3`).** -/
theorem exists_one_pole_modR_donor3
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
          ((∑ i : I, (rank3UB (m i) B J C D -
            rank3LB lb2 (m i - contactVal (quadShift (nodeL i) (word i) R))
              (B - degQ R hR) (J - degV R hR) (C - degC R hR) (D - degD R hR)) : ℕ) : ℤ)) -
      (h : ℤ) * ((A + 1 : ℤ) * Lpole * quadCard B J C D -
        ((A + 1 : ℤ) * pluckerU3 B J C D Lpole g - pluckerG3 B J C D Lpole g))) :
    ∃ Q : Source3, ¬ (liftJet3 R ∣ Q) ∧
      Q ∈ QuadWeightedAmbient B J C D A 0 k W ∧
      Q ∈ modRPhysical3 word R m ∧
      Q ∈ singleBlockPoleSliceSpace3 Crt 0 Lpole g := by
  have hk : 3 ≤ k := by omega
  let Amb := QuadWeightedAmbient B J C D A 0 k W
  have ⟨hfin_Amb, hdim_Amb⟩ := quadWeightedAmbient_finite_and_finrank B J C D A 0 k W
  haveI : Module.Finite L Amb := hfin_Amb
  let U1 : Submodule L Source3 := Amb ⊓ modRPhysical3 word R m
  have hcodim1 := modRPhysical3_codim_le (A₀ := A) (A₁ := 0) hlb2 hk hW word hR m hB hJ hC hD hWR hBp hJp hWsub
  have : Module.Finite L U1 := Module.Finite.of_injective (Submodule.inclusion inf_le_left)
    (Submodule.inclusion_injective inf_le_left)
  have hU1_le : U1 ≤ QuadRectAmbient B J C D A 0 :=
    inf_le_left.trans (quadWeightedAmbient_le_rect B J C D A 0 k W)
  have hcodim2 := singleBlockPole_codim_le3 hlo hhi Dpole Crt 0 Lpole B J C D g A 0 hU1_le
  simp only [↓reduceIte, zero_add, one_mul] at hcodim2
  let Ksp : Submodule L Source3 := U1 ⊓ singleBlockPoleSliceSpace3 Crt 0 Lpole g
  haveI : Module.Finite L Ksp := Module.Finite.of_injective (Submodule.inclusion inf_le_left)
    (Submodule.inclusion_injective inf_le_left)
  let U_sub : Submodule L Source3 :=
    { carrier := {H | liftJet3 R * H ∈ Ksp}
      zero_mem' := by simp
      add_mem' := fun {H₁ H₂} h₁ h₂ => by change liftJet3 R * (H₁ + H₂) ∈ Ksp; rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
      smul_mem' := fun c {H} hH => by change liftJet3 R * (c • H) ∈ Ksp; rw [mul_smul_comm]; exact Submodule.smul_mem _ c hH }
  have hUsub_amb : U_sub ≤ QuadWeightedAmbient (B - degQ R hR) (J - degV R hR) (C - degC R hR)
      (D - degD R hR) A 0 k (W - (trueWt k R hR).toNat) := fun H hH =>
    exists_div_of_mul_mem_QuadWeightedAmbient hk hW hR hB hJ hC hD hWR hH.1.1
  have hUsub_P0 : ∀ H ∈ U_sub, MvPolynomial.C (pf₀.Q.map (algebraMap L SeedField)) ∣
      forward3Gen (Dpole.block 0) (singleLift 0 Crt) H := fun H hH =>
    pf₀.dvd_quot H (validAt3_of_slice hH.2)
  have hWsub_pos : 0 < W - (trueWt k R hR).toNat := by
    have := trueWt_nonneg_of_three_le hk hR; omega
  have hsub_le := finrank_sub_pole_le_one_pole Crt hlo hkh hWsub_pos pf₀.Q_monic hUsub_amb hUsub_P0
  have hK_gt : Module.finrank L U_sub < Module.finrank L Ksp := by
    set P0 := (A + 1) * pluckerU3 B J C D Lpole g
    set G0 := pluckerG3 B J C D Lpole g
    set M0 := (A + 1) * Lpole * quadCard B J C D
    have hbd : P0 - G0 ≤ M0 := by
      have h1 := simple_pole_kernel_finrank_ge3 L 0 A Lpole B J C D g 0 1 0 one_ne_zero
      have ⟨hfin_s, hdim_s⟩ := singleSeedSlice3_finite_and_finrank L 0 A Lpole B J C D
      haveI := hfin_s
      exact h1.trans ((Submodule.finrank_le _).trans_eq hdim_s)
    have hsub_pole : ((M0 - (P0 - G0) : ℕ) : ℤ) ≤
        ((A + 1 : ℤ) * Lpole * quadCard B J C D -
          ((A + 1 : ℤ) * pluckerU3 B J C D Lpole g - pluckerG3 B J C D Lpole g)) := by
      have hP0 : (P0 : ℤ) = (A + 1 : ℤ) * pluckerU3 B J C D Lpole g := by simp [P0]
      have hM0 : (M0 : ℤ) = (A + 1 : ℤ) * Lpole * quadCard B J C D := by simp [M0]
      rw [← hP0, ← hM0]; omega
    have hc1 : (Module.finrank L Amb : ℤ) ≤
        ((A + 1 : ℤ) * 1) *
          ((∑ i : I, (rank3UB (m i) B J C D -
            rank3LB lb2 (m i - contactVal (quadShift (nodeL i) (word i) R))
              (B - degQ R hR) (J - degV R hR) (C - degC R hR) (D - degD R hR)) : ℕ) : ℤ) +
          (Module.finrank L U1 : ℤ) := by exact_mod_cast hcodim1
    have hc2 : (Module.finrank L U1 : ℤ) ≤
        (h : ℤ) * ((M0 - (P0 - G0) : ℕ) : ℤ) + (Module.finrank L Ksp : ℤ) := by exact_mod_cast hcodim2
    have h2 : (h : ℤ) * ((M0 - (P0 - G0) : ℕ) : ℤ) ≤
        (h : ℤ) * ((A + 1 : ℤ) * Lpole * quadCard B J C D -
          ((A + 1 : ℤ) * pluckerU3 B J C D Lpole g - pluckerG3 B J C D Lpole g)) :=
      mul_le_mul_of_nonneg_left hsub_pole (Nat.cast_nonneg h)
    have hdim_Amb' : ((A + 1 : ℤ) * ((W : ℤ) * quadCard B J C D - (k : ℤ) * quadSumQ B J C D +
        quadSumV B J C D)) ≤ (Module.finrank L Amb : ℤ) := by
      simpa only [Nat.cast_zero, zero_add, mul_one] using hdim_Amb
    have hsub_z : (Module.finrank L U_sub : ℤ) ≤
        (A + 1 : ℤ) *
          ((∑ e ∈ quadBoxFinset (B - degQ R hR) (J - degV R hR)
              (min (C - degC R hR + (D - degD R hR)) ((J - degV R hR) / 2)) (D - degD R hR),
            (W - (trueWt k R hR).toNat + quadJetOrder e -
              (pf₀.Q.natDegree + (k - h) * quadGrade e)) : ℕ) : ℤ) := by
      exact_mod_cast hsub_le
    have hlt_z : (Module.finrank L U_sub : ℤ) < (Module.finrank L Ksp : ℤ) := by linarith
    exact_mod_cast hlt_z
  let μ : U_sub →ₗ[L] Source3 :=
    { toFun := fun H => liftJet3 R * H.1
      map_add' := fun H₁ H₂ => mul_add _ H₁.1 H₂.1
      map_smul' := fun c H => by simp [mul_smul_comm] }
  have hμ_inj : Function.Injective μ := fun H₁ H₂ h =>
    Subtype.ext (mul_left_cancel₀ (liftJet3_ne_zero hR) h)
  have hR_le : LinearMap.range μ ≤ Ksp := by rintro _ ⟨H, rfl⟩; exact H.2
  haveI : Module.Finite L (LinearMap.range μ) :=
    Module.Finite.of_injective (Submodule.inclusion hR_le) (Submodule.inclusion_injective hR_le)
  have hrank_R : Module.finrank L (LinearMap.range μ) = Module.finrank L U_sub :=
    LinearMap.finrank_range_of_inj hμ_inj
  have hnot_le : ¬ (Ksp ≤ LinearMap.range μ) := fun hle => by
    have := Submodule.finrank_mono hle; omega
  rw [IsConcreteLE.not_le_iff_exists] at hnot_le
  obtain ⟨Q, hQK, hQnotR⟩ := hnot_le
  refine ⟨Q, fun ⟨H, hQH⟩ => hQnotR ⟨⟨H, show liftJet3 R * H ∈ Ksp by rwa [← hQH]⟩, hQH.symm⟩,
    hQK.1.1, hQK.1.2, hQK.2⟩

/-! #### Higher-Order `W`-Chain Rule, `4/3` Zero-Loss Bound, and Johnson Double Counting -/

lemma pderiv0_quadShift {F : Type*} [Field F] (x r : F) (P : JetPolys3 F) :
    MvPolynomial.pderiv 0 (quadShift x r P) = quadShift x r (MvPolynomial.pderiv 0 P) := by
  induction P using MvPolynomial.induction_on with
  | C p =>
    rw [quadShift_apply, recenter3_C, pureQuadShift_C, MvPolynomial.pderiv_C,
      MvPolynomial.pderiv_C, map_zero]
  | add P₁ P₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | mul_X P₁ j ih =>
    have hX : ∀ i : Fin 4, MvPolynomial.pderiv (0 : Fin 4) (quadShift x r (MvPolynomial.X i)) =
        quadShift x r (Pi.single (M := fun _ : Fin 4 => JetPolys3 F) 0 1 i) := by
      rintro ⟨i, hi⟩
      match i, hi with
      | 0, _ =>
        change MvPolynomial.pderiv (0 : Fin 4) (quadShift x r (MvPolynomial.X 0)) =
          quadShift x r (Pi.single (M := fun _ : Fin 4 => JetPolys3 F) 0 1 0)
        rw [quadShift_apply, recenter3_X0, map_add, pureQuadShift_C, pureQuadShift_X0, Pi.single_eq_same, map_one]
        simp [MvPolynomial.pderiv_X]
      | 1, _ =>
        change MvPolynomial.pderiv (0 : Fin 4) (quadShift x r (MvPolynomial.X 1)) =
          quadShift x r (Pi.single (M := fun _ : Fin 4 => JetPolys3 F) 0 1 1)
        rw [quadShift_apply, recenter3_X1, pureQuadShift_X1, Pi.single_eq_of_ne (by decide), map_zero]
        simp [MvPolynomial.pderiv_X]
      | 2, _ =>
        change MvPolynomial.pderiv (0 : Fin 4) (quadShift x r (MvPolynomial.X 2)) =
          quadShift x r (Pi.single (M := fun _ : Fin 4 => JetPolys3 F) 0 1 2)
        rw [quadShift_apply, recenter3_X2, pureQuadShift_X2, Pi.single_eq_of_ne (by decide), map_zero]
        simp [MvPolynomial.pderiv_X]
      | 3, _ =>
        change MvPolynomial.pderiv (0 : Fin 4) (quadShift x r (MvPolynomial.X 3)) =
          quadShift x r (Pi.single (M := fun _ : Fin 4 => JetPolys3 F) 0 1 3)
        rw [quadShift_apply, recenter3_X3, pureQuadShift_X3, Pi.single_eq_of_ne (by decide), map_zero]
        simp [MvPolynomial.pderiv_X]
    rw [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, ih, map_add, map_mul,
      MvPolynomial.pderiv_X, hX j, map_mul]

lemma pderiv3_quadShift {F : Type*} [Field F] (x r : F) (P : JetPolys3 F) :
    MvPolynomial.pderiv 3 (quadShift x r P) =
      quadShift x r (MvPolynomial.pderiv 3 P) +
        MvPolynomial.C (Polynomial.X ^ 3) * quadShift x r (MvPolynomial.pderiv 0 P) := by
  induction P using MvPolynomial.induction_on with
  | C p =>
    rw [quadShift_apply, recenter3_C, pureQuadShift_C, MvPolynomial.pderiv_C,
      MvPolynomial.pderiv_C, MvPolynomial.pderiv_C, map_zero, mul_zero, add_zero]
  | add P₁ P₂ h₁ h₂ => simp only [map_add, h₁, h₂, mul_add]; ring
  | mul_X P₁ j ih =>
    have hX : ∀ i : Fin 4, MvPolynomial.pderiv (3 : Fin 4) (quadShift x r (MvPolynomial.X i)) =
        quadShift x r (Pi.single (M := fun _ : Fin 4 => JetPolys3 F) 3 1 i) +
          MvPolynomial.C (Polynomial.X ^ 3) * quadShift x r (Pi.single (M := fun _ : Fin 4 => JetPolys3 F) 0 1 i) := by
      rintro ⟨i, hi⟩
      match i, hi with
      | 0, _ =>
        change MvPolynomial.pderiv (3 : Fin 4) (quadShift x r (MvPolynomial.X 0)) =
            quadShift x r (Pi.single (M := fun _ : Fin 4 => JetPolys3 F) 3 1 0) +
              MvPolynomial.C (Polynomial.X ^ 3) * quadShift x r (Pi.single (M := fun _ : Fin 4 => JetPolys3 F) 0 1 0)
        rw [quadShift_apply, recenter3_X0, map_add, pureQuadShift_C, pureQuadShift_X0,
          Pi.single_eq_of_ne (by decide), Pi.single_eq_same, map_zero, map_one]
        simp [MvPolynomial.pderiv_X]
      | 1, _ =>
        change MvPolynomial.pderiv (3 : Fin 4) (quadShift x r (MvPolynomial.X 1)) =
            quadShift x r (Pi.single (M := fun _ : Fin 4 => JetPolys3 F) 3 1 1) +
              MvPolynomial.C (Polynomial.X ^ 3) * quadShift x r (Pi.single (M := fun _ : Fin 4 => JetPolys3 F) 0 1 1)
        rw [quadShift_apply, recenter3_X1, pureQuadShift_X1,
          Pi.single_eq_of_ne (by decide), Pi.single_eq_of_ne (by decide), map_zero]
        simp [MvPolynomial.pderiv_X]
      | 2, _ =>
        change MvPolynomial.pderiv (3 : Fin 4) (quadShift x r (MvPolynomial.X 2)) =
            quadShift x r (Pi.single (M := fun _ : Fin 4 => JetPolys3 F) 3 1 2) +
              MvPolynomial.C (Polynomial.X ^ 3) * quadShift x r (Pi.single (M := fun _ : Fin 4 => JetPolys3 F) 0 1 2)
        rw [quadShift_apply, recenter3_X2, pureQuadShift_X2,
          Pi.single_eq_of_ne (by decide), Pi.single_eq_of_ne (by decide), map_zero]
        simp [MvPolynomial.pderiv_X]
      | 3, _ =>
        change MvPolynomial.pderiv (3 : Fin 4) (quadShift x r (MvPolynomial.X 3)) =
            quadShift x r (Pi.single (M := fun _ : Fin 4 => JetPolys3 F) 3 1 3) +
              MvPolynomial.C (Polynomial.X ^ 3) * quadShift x r (Pi.single (M := fun _ : Fin 4 => JetPolys3 F) 0 1 3)
        rw [quadShift_apply, recenter3_X3, pureQuadShift_X3,
          Pi.single_eq_same, Pi.single_eq_of_ne (by decide), map_zero, map_one]
        simp [MvPolynomial.pderiv_X]
    rw [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul,
      ih, map_add, map_add, map_mul, map_mul, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X,
      hX j, map_mul, map_mul]; ring

/-- **Higher-Order `W`-Chain Rule (`pderiv3_iter_mem_contactIdeal`):**
Over ANY field `F` of ANY characteristic, for EVERY `o, s : ℕ`:
`quadShift x r P ∈ contactIdeal o → quadShift x r ((pderiv 3)^[s] P) ∈ contactIdeal (o - min s (o / 4))`. -/
theorem pderiv3_iter_mem_contactIdeal {F : Type*} [Field F] {x r : F} {P : JetPolys3 F} {o s : ℕ}
    (hP : quadShift x r P ∈ contactIdeal o) :
    quadShift x r ((MvPolynomial.pderiv 3)^[s] P) ∈ contactIdeal (o - min s (o / 4)) := by
  let A : JetPolys3 F →ₗ[F] JetPolys3 F :=
    (MvPolynomial.pderiv (3 : Fin 4)).toLinearMap.restrictScalars F
  let B : JetPolys3 F →ₗ[F] JetPolys3 F :=
    ((LinearMap.mulLeft (Polynomial F) (MvPolynomial.C (Polynomial.X ^ 3))).comp
      (MvPolynomial.pderiv (0 : Fin 4)).toLinearMap).restrictScalars F
  have hA_eq : ∀ Q : JetPolys3 F, A Q = MvPolynomial.pderiv 3 Q := fun _ => rfl
  have hB_eq : ∀ Q : JetPolys3 F, B Q = MvPolynomial.C (Polynomial.X ^ 3) * MvPolynomial.pderiv 0 Q := fun _ => rfl
  have hAB : ∀ Q : JetPolys3 F, A (B Q) = B (A Q) := fun Q => by
    rw [hA_eq, hB_eq, hA_eq, hB_eq, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add]
    refine congrArg (MvPolynomial.C (Polynomial.X ^ 3) * ·) ?_
    apply MvPolynomial.ext; intro e
    rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv,
      MvPolynomial.coeff_pderiv]
    have hadd : e + Finsupp.single (3 : Fin 4) 1 + Finsupp.single (0 : Fin 4) 1 =
        e + Finsupp.single (0 : Fin 4) 1 + Finsupp.single (3 : Fin 4) 1 := by abel
    have h0 : (e + Finsupp.single (3 : Fin 4) 1 : Fin 4 →₀ ℕ) 0 = e 0 := by simp
    have h3 : (e + Finsupp.single (0 : Fin 4) 1 : Fin 4 →₀ ℕ) 3 = e 3 := by simp
    rw [hadd, h0, h3]; ring
  have hstep : ∀ Q : JetPolys3 F, quadShift x r (MvPolynomial.pderiv 3 Q) = A (quadShift x r Q) - B (quadShift x r Q) := by
    intro Q
    have h1 := pderiv3_quadShift x r Q
    have h0 := pderiv0_quadShift x r Q
    rw [hA_eq, hB_eq, h0]; linear_combination -h1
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
      3 * k ≤ a ∧ coeff3 Q (e + Finsupp.single 0 k) (a - 3 * k) ≠ 0 := by
    intro k; induction k with
    | zero => intro Q e a hnz; simpa using hnz
    | succ k ihk =>
      intro Q e a hnz
      rw [Function.iterate_succ_apply', hB_eq] at hnz
      unfold coeff3 at hnz; rw [MvPolynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul'] at hnz
      split_ifs at hnz with ha3
      · rw [MvPolynomial.coeff_pderiv, ← Nat.cast_succ, Polynomial.coeff_mul_natCast] at hnz
        obtain ⟨h3k, hQ⟩ := ihk Q (e + Finsupp.single 0 1) (a - 3) (left_ne_zero_of_mul hnz)
        refine ⟨by omega, ?_⟩
        have heq1 : e + Finsupp.single (0 : Fin 4) 1 + Finsupp.single (0 : Fin 4) k =
            e + Finsupp.single (0 : Fin 4) (k + 1) := by
          rw [add_assoc, ← Finsupp.single_add]; congr 2; omega
        have heq2 : a - 3 - 3 * k = a - 3 * (k + 1) := by omega
        rwa [heq1, heq2] at hQ
      · exact (hnz rfl).elim
  have hA_pow : ∀ k (Q : JetPolys3 F) (e : Fin 4 →₀ ℕ) (a : ℕ),
      coeff3 (A^[k] Q) e a ≠ 0 → coeff3 Q (e + Finsupp.single 3 k) a ≠ 0 := by
    intro k; induction k with
    | zero => intro Q e a hnz; simpa using hnz
    | succ k ihk =>
      intro Q e a hnz
      rw [Function.iterate_succ_apply', hA_eq] at hnz
      unfold coeff3 at hnz; rw [MvPolynomial.coeff_pderiv, ← Nat.cast_succ, Polynomial.coeff_mul_natCast] at hnz
      have hQ := ihk Q (e + Finsupp.single 3 1) a (left_ne_zero_of_mul hnz)
      have heq : e + Finsupp.single (3 : Fin 4) 1 + Finsupp.single (3 : Fin 4) k =
          e + Finsupp.single (3 : Fin 4) (k + 1) := by
        rw [add_assoc, ← Finsupp.single_add]; congr 2; omega
      rwa [heq] at hQ
  have hmem_AB : ∀ (n m : ℕ), n + m = s → A^[n] (B^[m] (quadShift x r P)) ∈ contactIdeal (o - min s (o / 4)) := by
    intro n m hnm e a hlt; by_contra hnz
    have h1 := hA_pow n (B^[m] (quadShift x r P)) e a hnz
    obtain ⟨h3m, h2⟩ := hB_pow m (quadShift x r P) (e + Finsupp.single 3 n) a h1
    have hge_o : o ≤ contactWeight (e + Finsupp.single 3 n + Finsupp.single 0 m) (a - 3 * m) := by
      by_contra hlt_o; exact h2 (hP _ _ (not_le.mp hlt_o))
    unfold contactWeight at hlt hge_o
    have he0 : (e + Finsupp.single (3 : Fin 4) n + Finsupp.single (0 : Fin 4) m : Fin 4 →₀ ℕ) 0 = e 0 + m := by simp
    rw [he0] at hge_o; omega
  have hgen : ∀ (k : ℕ), ∀ (n m : ℕ), k + n + m = s →
      A^[n] (B^[m] (quadShift x r ((MvPolynomial.pderiv 3)^[k] P))) ∈ contactIdeal (o - min s (o / 4)) := by
    intro k; induction k with
    | zero => intro n m hnm; exact hmem_AB n m (by omega)
    | succ k ih =>
      intro n m hnm
      rw [Function.iterate_succ_apply', hstep, hB_iter_sub, hA_iter_sub]
      apply Submodule.sub_mem
      · have h1 : A^[n] (B^[m] (A (quadShift x r ((MvPolynomial.pderiv 3)^[k] P)))) =
            A^[n + 1] (B^[m] (quadShift x r ((MvPolynomial.pderiv 3)^[k] P))) := by
          rw [hA_B_iter n m, ← Function.iterate_succ_apply A, ← hA_B_iter (n + 1) m]
        rw [h1]; exact ih (n + 1) m (by omega)
      · have h2 : A^[n] (B^[m] (B (quadShift x r ((MvPolynomial.pderiv 3)^[k] P)))) =
            A^[n] (B^[m + 1] (quadShift x r ((MvPolynomial.pderiv 3)^[k] P))) := by
          rw [← Function.iterate_succ_apply B]
        rw [h2]; exact ih n (m + 1) (by omega)
  exact hgen s 0 0 (by omega)

/-- Exact `4/3` zero-loss inequality: `3 * o ≤ 4 * (o - min s (o / 4))` for all `o, s : ℕ`. -/
lemma three_mul_le_four_mul_chain (o s : ℕ) : 3 * o ≤ 4 * (o - min s (o / 4)) := by omega

lemma natDegree_evalAt3_pderiv3_le {F : Type*} [Field F] {k : ℕ} (hk : 3 ≤ k)
    {R : JetPolys3 F} (hR : R ≠ 0) (f : Polynomial F) (hf : f.natDegree ≤ k)
    (hW : k - 3 ≤ (trueWt k R hR).toNat) :
    (QuadNodeRank.evalAt3 (MvPolynomial.pderiv 3 R) f).natDegree ≤
      (trueWt k R hR).toNat - (k - 3) := by
  have hWR0 := trueWt_nonneg_of_three_le hk hR
  have h1 : f.derivative.natDegree ≤ k - 1 := (Polynomial.natDegree_derivative_le (p := f)).trans (by omega)
  have h2 : (hasse2 f).natDegree ≤ k - 2 := (hasse2_natDegree_le f).trans (by omega)
  have h3 : (hasse3 f).natDegree ≤ k - 3 := (hasse3_natDegree_le f).trans (by omega)
  rw [QuadNodeRank.evalAt3, (MvPolynomial.pderiv 3 R).as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun e he => ?_
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
    (fun _ _ => pow_zero _), Fin.prod_univ_four]
  simp only [MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', RingHom.id_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_mul, map_pow]
  have hce_ne : (MvPolynomial.pderiv 3 R).coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
  set d0 := ((MvPolynomial.pderiv 3 R).coeff e).natDegree
  have hld : ((MvPolynomial.pderiv 3 R).coeff e).coeff d0 ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hce_ne
  rw [MvPolynomial.coeff_pderiv, ← Nat.cast_succ, Polynomial.coeff_mul_natCast] at hld
  have hnzR : coeff3 R (e + Finsupp.single 3 1) d0 ≠ 0 := left_ne_zero_of_mul hld
  have hwt := QuadNodeRank.le_maxWeight
    (w := fun e a => (a : ℤ) + (k : ℤ) * (quadGrade e : ℤ) - (quadJetOrder e : ℤ)) hR hnzR
  have hq_eq : quadGrade (e + Finsupp.single 3 1) = quadGrade e + 1 := by unfold quadGrade; simp; omega
  have hv_eq : quadJetOrder (e + Finsupp.single 3 1) = quadJetOrder e + 3 := by unfold quadJetOrder; simp; omega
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
  have hprod := Polynomial.natDegree_mul_le (p := (MvPolynomial.pderiv 3 R).coeff e)
    (q := f ^ e 0 * f.derivative ^ e 1 * hasse2 f ^ e 2 * hasse3 f ^ e 3)
  have hwt' : (d0 : ℤ) + (k : ℤ) * (quadGrade e : ℤ) + (k : ℤ) - ((quadJetOrder e : ℤ) + 3) ≤
      trueWt k R hR := by
    have hmulk : (k : ℤ) * ((quadGrade e + 1 : ℕ) : ℤ) = (k : ℤ) * (quadGrade e : ℤ) + (k : ℤ) := by
      push_cast; ring
    have hvz : ((quadJetOrder e + 3 : ℕ) : ℤ) = (quadJetOrder e : ℤ) + 3 := by push_cast; ring
    change _ ≤ trueWt k R hR at hwt
    rw [hmulk, hvz] at hwt; linarith
  change ((MvPolynomial.pderiv 3 R).coeff e * (f ^ e 0 * f.derivative ^ e 1 * hasse2 f ^ e 2 * hasse3 f ^ e 3)).natDegree ≤ _
  omega

/-- **`W`-Chain Rule + Pole Credit Bound (`sum_c_chain_le_of_dRdW`).** -/
theorem sum_c_chain_le_of_dRdW {h k : ℕ} {Dpole : PoleData h}
    (hk : 3 ≤ k) (word : I → L) {R : JetPolys3 L} (hR : R ≠ 0)
    (hW : k - 3 ≤ (trueWt k R hR).toNat)
    (hnode : ∀ i j, (Dpole.block i).eval (nodeL j) ≠ 0)
    {G₀' G₁' : Polynomial L} (hG₀m : G₀'.Monic) (hG₁m : G₁'.Monic)
    {Lpole : ℕ} (hG₀d : G₀' ∣ (Dpole.block 0) ^ Lpole) (hG₁d : G₁' ∣ (Dpole.block 1) ^ Lpole)
    (Spoly : Polynomial K) (hdeg : (liftPoly Spoly).natDegree ≤ k)
    (hdRdW_ne : QuadNodeRank.evalAt3 (MvPolynomial.pderiv 3 R) (liftPoly Spoly) ≠ 0)
    (hG₀_eval : G₀' ∣ QuadNodeRank.evalAt3 (MvPolynomial.pderiv 3 R) (liftPoly Spoly))
    (hG₁_eval : G₁' ∣ QuadNodeRank.evalAt3 (MvPolynomial.pderiv 3 R) (liftPoly Spoly))
    (hits : Finset I) (hhits : ∀ j ∈ hits, (liftPoly Spoly).eval (nodeL j) = word j) :
    (∑ j ∈ hits, (contactVal (quadShift (nodeL j) (word j) R) -
        min 1 (contactVal (quadShift (nodeL j) (word j) R) / 4))) +
      G₀'.natDegree + G₁'.natDegree ≤ (trueWt k R hR).toNat - (k - 3) := by
  let E := QuadNodeRank.evalAt3 (MvPolynomial.pderiv 3 R) (liftPoly Spoly)
  have hcop_of_dvd : ∀ {u v u' v' : Polynomial L}, IsCoprime u v → u' ∣ u → v' ∣ v → IsCoprime u' v' := by
    rintro u v u' v' ⟨a, b, hab⟩ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨a * x, b * y, by linear_combination hab⟩
  have hcopG : IsCoprime G₀' G₁' := hcop_of_dvd (Dpole.coprime.pow (m := Lpole) (n := Lpole)) hG₀d hG₁d
  have hG01_dvd : G₀' * G₁' ∣ E := hcopG.mul_dvd hG₀_eval hG₁_eval
  have hroot (j : I) : IsCoprime (Polynomial.X - Polynomial.C (nodeL j)) (G₀' * G₁') := by
    have h0 : IsCoprime (Polynomial.X - Polynomial.C (nodeL j)) (Dpole.block 0) :=
      (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr (by rw [Polynomial.dvd_iff_isRoot]; exact hnode 0 j)
    have h1 : IsCoprime (Polynomial.X - Polynomial.C (nodeL j)) (Dpole.block 1) :=
      (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr (by rw [Polynomial.dvd_iff_isRoot]; exact hnode 1 j)
    exact IsCoprime.mul_right (hcop_of_dvd (h0.pow_right (n := Lpole)) dvd_rfl hG₀d)
      (hcop_of_dvd (h1.pow_right (n := Lpole)) dvd_rfl hG₁d)
  let c (j : I) : ℕ := contactVal (quadShift (nodeL j) (word j) R) -
    min 1 (contactVal (quadShift (nodeL j) (word j) R) / 4)
  have hprod_dvd : (∏ j ∈ hits, (Polynomial.X - Polynomial.C (nodeL j)) ^ (c j)) ∣ E := by
    refine prod_X_sub_C_pow_dvd_gen nodeL_injective fun j hj => ?_
    have hL_ne : quadShift (nodeL j) (word j) R ≠ 0 :=
      fun h0 => hR (quadShift_injective (nodeL j) (word j) (h0.trans (map_zero _).symm))
    have hmem : quadShift (nodeL j) (word j) R ∈ contactIdeal (contactVal (quadShift (nodeL j) (word j) R)) :=
      (mem_contactIdeal_iff_contactVal hL_ne).mpr le_rfl
    have hchain := pderiv3_iter_mem_contactIdeal (s := 1) hmem
    rw [Function.iterate_one] at hchain
    exact evalAt3_contact hchain (liftPoly Spoly) (hhits j hj)
  have hcop_all : IsCoprime (∏ j ∈ hits, (Polynomial.X - Polynomial.C (nodeL j)) ^ (c j)) (G₀' * G₁') :=
    IsCoprime.prod_left fun j _ => (hroot j).pow_left
  have htot_dvd : (∏ j ∈ hits, (Polynomial.X - Polynomial.C (nodeL j)) ^ (c j)) * (G₀' * G₁') ∣ E :=
    hcop_all.mul_dvd hprod_dvd hG01_dvd
  have hdeg_le := (Polynomial.natDegree_le_of_dvd htot_dvd hdRdW_ne).trans
    (natDegree_evalAt3_pderiv3_le hk hR (liftPoly Spoly) hdeg hW)
  have hm1 : (∏ j ∈ hits, (Polynomial.X - Polynomial.C (nodeL j)) ^ (c j)).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ => (Polynomial.monic_X_sub_C _).pow _
  rw [Polynomial.natDegree_mul hm1.ne_zero (hG₀m.mul hG₁m).ne_zero,
    Polynomial.natDegree_mul hG₀m.ne_zero hG₁m.ne_zero, natDegree_prod_X_sub_C_pow_gen] at hdeg_le
  dsimp only [c] at hdeg_le
  omega

/-- **Johnson 3-Line Double Counting (`sum_sq_agree_le`).** -/
theorem sum_sq_agree_le {α : Type*} [DecidableEq α] (Γ : Finset α) (hit : α → Finset I)
    (k_cw : ℕ) (hdist : ∀ γ₁ ∈ Γ, ∀ γ₂ ∈ Γ, γ₁ ≠ γ₂ → (hit γ₁ ∩ hit γ₂).card ≤ k_cw) :
    ∑ i : I, ((Γ.filter fun γ => i ∈ hit γ).card) ^ 2 ≤
      (∑ γ ∈ Γ, (hit γ).card) + Γ.card * (Γ.card - 1) * k_cw := by
  have hsq : ∑ i : I, ((Γ.filter fun γ => i ∈ hit γ).card) ^ 2 =
      ∑ γ₁ ∈ Γ, ∑ γ₂ ∈ Γ, (hit γ₁ ∩ hit γ₂).card := by
    have hlhs : ∀ i : I, ((Γ.filter fun γ => i ∈ hit γ).card) ^ 2 =
        ∑ γ₁ ∈ Γ, ∑ γ₂ ∈ Γ, if i ∈ hit γ₁ ∧ i ∈ hit γ₂ then 1 else 0 := fun i => by
      rw [sq, Finset.card_filter, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun γ₁ _ => Finset.sum_congr rfl fun γ₂ _ => ?_
      by_cases h1 : i ∈ hit γ₁ <;> by_cases h2 : i ∈ hit γ₂ <;> simp [h1, h2]
    simp_rw [hlhs]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ₂ _ => ?_
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext i; simp [Finset.mem_inter]
  rw [hsq]
  have hsplit : ∑ γ₁ ∈ Γ, ∑ γ₂ ∈ Γ, (hit γ₁ ∩ hit γ₂).card =
      (∑ γ ∈ Γ, (hit γ).card) + ∑ γ₁ ∈ Γ, ∑ γ₂ ∈ Γ.erase γ₁, (hit γ₁ ∩ hit γ₂).card := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun γ₁ hγ₁ => ?_
    rw [← Finset.add_sum_erase _ _ hγ₁, Finset.inter_self]
  rw [hsplit]; apply Nat.add_le_add_left
  calc ∑ γ₁ ∈ Γ, ∑ γ₂ ∈ Γ.erase γ₁, (hit γ₁ ∩ hit γ₂).card
      ≤ ∑ γ₁ ∈ Γ, ∑ _γ₂ ∈ Γ.erase γ₁, k_cw :=
        Finset.sum_le_sum fun γ₁ hγ₁ => Finset.sum_le_sum fun γ₂ hγ₂ =>
          hdist γ₁ hγ₁ γ₂ (Finset.mem_of_mem_erase hγ₂) (Finset.ne_of_mem_erase hγ₂).symm
    _ = ∑ γ₁ ∈ Γ, (Γ.card - 1) * k_cw :=
        Finset.sum_congr rfl fun γ₁ hγ₁ => by
          rw [Finset.sum_const, Finset.card_erase_of_mem hγ₁, smul_eq_mul]
    _ = Γ.card * (Γ.card - 1) * k_cw := by rw [Finset.sum_const, smul_eq_mul, mul_assoc]

/-- **Unified Exact Integer Johnson Quadratic Dual (`johnson_linear_quad_bound`).** -/
theorem johnson_linear_quad_bound {α : Type*} [DecidableEq α]
    (Γ : Finset α) (hit : α → Finset I) (k_cw : ℕ)
    (hdist : ∀ γ₁ ∈ Γ, ∀ γ₂ ∈ Γ, γ₁ ≠ γ₂ → (hit γ₁ ∩ hit γ₂).card ≤ k_cw)
    (m w : I → ℤ) (a b : ℤ) (hb : 0 ≤ b)
    (hpt : ∀ i : I, ∀ x : ℤ, 0 ≤ x → a * x - b * x ^ 2 ≤ x * m i + w i) :
    a * (∑ γ ∈ Γ, ((hit γ).card : ℤ)) -
      b * ((∑ γ ∈ Γ, ((hit γ).card : ℤ)) + (Γ.card : ℤ) * ((Γ.card : ℤ) - 1) * (k_cw : ℤ)) ≤
    (∑ γ ∈ Γ, ∑ i ∈ hit γ, m i) + ∑ i : I, w i := by
  let cnt (i : I) : ℕ := (Γ.filter fun γ => i ∈ hit γ).card
  have hsum_cnt : ∑ i : I, (cnt i : ℤ) = ∑ γ ∈ Γ, ((hit γ).card : ℤ) := by
    have hnat : ∑ i : I, cnt i = ∑ γ ∈ Γ, (hit γ).card := by
      simp only [cnt, Finset.card_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [← Finset.card_filter]; congr 1; ext i; simp
    exact_mod_cast hnat
  have hsum_m : ∑ i : I, (cnt i : ℤ) * m i = ∑ γ ∈ Γ, ∑ i ∈ hit γ, m i := by
    have h1 : ∀ i : I, (cnt i : ℤ) * m i = ∑ γ ∈ Γ, if i ∈ hit γ then m i else 0 := fun i => by
      dsimp only [cnt]; rw [Finset.card_filter]; push_cast; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun γ _ => by split_ifs <;> simp
    simp_rw [h1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hsq_z : ∑ i : I, ((cnt i : ℤ) ^ 2) ≤
      (∑ γ ∈ Γ, ((hit γ).card : ℤ)) + (Γ.card : ℤ) * ((Γ.card : ℤ) - 1) * (k_cw : ℤ) := by
    have hnat := sum_sq_agree_le Γ hit k_cw hdist
    by_cases h0 : Γ.card = 0
    · have hemp : Γ = ∅ := Finset.card_eq_zero.mp h0
      subst hemp; simp [cnt]
    · have h1 : ((Γ.card - 1 : ℕ) : ℤ) = (Γ.card : ℤ) - 1 := by omega
      have hcast : ((∑ i : I, (cnt i) ^ 2 : ℕ) : ℤ) ≤
          (((∑ γ ∈ Γ, (hit γ).card) + Γ.card * (Γ.card - 1) * k_cw : ℕ) : ℤ) :=
        Int.ofNat_le.mpr hnat
      push_cast at hcast; rwa [h1] at hcast
  have hsum_pt : ∑ i : I, (a * (cnt i : ℤ) - b * (cnt i : ℤ) ^ 2) ≤
      ∑ i : I, ((cnt i : ℤ) * m i + w i) :=
    Finset.sum_le_sum fun i _ => hpt i (cnt i : ℤ) (Nat.cast_nonneg _)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
    hsum_cnt, hsum_m] at hsum_pt
  have hb_mul := mul_le_mul_of_nonneg_left hsq_z hb
  linarith

end ModRDonorsAndChain

/-! ### Section 2: Theorem F2 (`Hasse_Y^3(A_1) = 0` Identity & Exact `rb ∈ {3, 4, 5}` Closure) -/

section TheoremF2

variable {F : Type*} [Field F]

/-- Extract the bivariate `(X, Y)` slice `∑_{e₀} R.coeff (e₀, b, c, d) * Y^{e₀} ∈ (F[X])[Y]`. -/
def jetSliceY (b c d : ℕ) (R : JetPolys3 F) : Polynomial (Polynomial F) :=
  ∑ e ∈ R.support.filter (fun e => e 1 = b ∧ e 2 = c ∧ e 3 = d),
    Polynomial.monomial (e 0) (R.coeff e)

lemma coeff_jetSliceY (b c d : ℕ) (R : JetPolys3 F) (j : ℕ) :
    (jetSliceY b c d R).coeff j = R.coeff (jetMon4 j b c d) := by
  unfold jetSliceY
  rw [Polynomial.finsetSum_coeff]; simp only [Polynomial.coeff_monomial]
  let e0 := jetMon4 j b c d
  by_cases hmem : e0 ∈ R.support.filter (fun e => e 1 = b ∧ e 2 = c ∧ e 3 = d)
  · rw [Finset.sum_eq_single e0]
    · simp [e0]
    · intro e he hne; rw [Finsupp.single_eq_of_ne]; intro hj; apply hne
      have hf := (Finset.mem_filter.mp he).2
      ext k; fin_cases k <;> simp [e0, hj, hf.1, hf.2.1, hf.2.2]
    · intro h'; exact (h' hmem).elim
  · rw [Finset.sum_eq_zero]
    · by_contra hne; apply hmem
      rw [Finset.mem_filter, MvPolynomial.mem_support_iff]
      exact ⟨Ne.symm hne, rfl, rfl, rfl⟩
    · intro e he; rw [Finsupp.single_eq_of_ne]; intro hj; apply hmem
      have hf := (Finset.mem_filter.mp he).2
      have heq : e = e0 := by ext k; fin_cases k <;> simp [e0, hj, hf.1, hf.2.1, hf.2.2]
      rwa [← heq]

/-- Bivariate `(u, v)` Hasse derivative evaluation of `P(X, Y) ∈ (F[X])[Y]` at `(x, r) : F × F`. -/
def hasseXYEval (u v : ℕ) (x r : F) (P : Polynomial (Polynomial F)) : F :=
  (Polynomial.taylor x (Polynomial.eval (Polynomial.C r) (Polynomial.hasseDeriv v P))).coeff u

lemma hasseXYEval_zero_u (v : ℕ) (x r : F) (P : Polynomial (Polynomial F)) :
    hasseXYEval 0 v x r P = (Polynomial.eval (Polynomial.C r) (Polynomial.hasseDeriv v P)).eval x := by
  unfold hasseXYEval; rw [Polynomial.taylor_coeff_zero]

lemma coeff3_recenter3_eq_hasseXYEval (x r : F) (R : JetPolys3 F) (j b c d a : ℕ) :
    coeff3 (recenter3 x r R) (jetMon4 j b c d) a = hasseXYEval a j x r (jetSliceY b c d R) := by
  have hre : (recenter3 x r R).coeff (jetMon4 j b c d) =
      Polynomial.taylor x (Polynomial.eval (Polynomial.C r) (Polynomial.hasseDeriv j (jetSliceY b c d R))) := by
    conv_lhs => rw [jetPolys3_as_sum R, map_sum, MvPolynomial.coeff_sum]
    have hLHS : ∑ ea ∈ supp3 R, (recenter3 x r (mono3 ea.1 ea.2 (coeff3 R ea.1 ea.2))).coeff (jetMon4 j b c d) =
        ∑ ea ∈ (supp3 R).filter (fun ea => ea.1 1 = b ∧ ea.1 2 = c ∧ ea.1 3 = d ∧ j ≤ ea.1 0),
          Polynomial.taylor x (Polynomial.monomial ea.2 (coeff3 R ea.1 ea.2)) *
            Polynomial.C (r ^ (ea.1 0 - j) * ((ea.1 0).choose j : F)) := by
      have hterm : ∀ ea ∈ supp3 R,
          (recenter3 x r (mono3 ea.1 ea.2 (coeff3 R ea.1 ea.2))).coeff (jetMon4 j b c d) =
          if ea.1 1 = b ∧ ea.1 2 = c ∧ ea.1 3 = d ∧ j ≤ ea.1 0 then
            Polynomial.taylor x (Polynomial.monomial ea.2 (coeff3 R ea.1 ea.2)) *
              Polynomial.C (r ^ (ea.1 0 - j) * ((ea.1 0).choose j : F))
          else 0 := by
        intro ⟨e, a0⟩ _
        rw [mono3_decomp, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
          recenter3_C, recenter3_X0, recenter3_X1, recenter3_X2, recenter3_X3, add_pow,
          Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, MvPolynomial.coeff_sum]
        have hsum_m : ∀ k ∈ Finset.range (e 0 + 1),
            (MvPolynomial.C (Polynomial.taylor x (Polynomial.monomial a0 (coeff3 R e a0))) *
              (MvPolynomial.C (Polynomial.C r) ^ k * MvPolynomial.X 0 ^ (e 0 - k) *
                ((e 0).choose k : JetPolys3 F) * MvPolynomial.X 1 ^ e 1 * MvPolynomial.X 2 ^ e 2 *
                MvPolynomial.X 3 ^ e 3)).coeff (jetMon4 j b c d) =
            if jetMon4 (e 0 - k) (e 1) (e 2) (e 3) = jetMon4 j b c d then
              Polynomial.taylor x (Polynomial.monomial a0 (coeff3 R e a0)) *
                Polynomial.C (r ^ k * ((e 0).choose k : F))
            else 0 := by
          intro k _
          have hmon : MvPolynomial.C (Polynomial.taylor x (Polynomial.monomial a0 (coeff3 R e a0))) *
              (MvPolynomial.C (Polynomial.C r) ^ k * MvPolynomial.X 0 ^ (e 0 - k) *
                ((e 0).choose k : JetPolys3 F) * MvPolynomial.X 1 ^ e 1 * MvPolynomial.X 2 ^ e 2 *
                MvPolynomial.X 3 ^ e 3) =
              MvPolynomial.monomial (jetMon4 (e 0 - k) (e 1) (e 2) (e 3))
                (Polynomial.taylor x (Polynomial.monomial a0 (coeff3 R e a0)) *
                  Polynomial.C (r ^ k * ((e 0).choose k : F))) := by
            rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro i; simp), Fin.prod_univ_four,
              jetMon4_zero, jetMon4_one, jetMon4_two, jetMon4_three]
            simp only [map_mul, map_pow, map_natCast]; ring
          rw [hmon, MvPolynomial.coeff_monomial]
        rw [Finset.sum_congr rfl hsum_m]
        by_cases hc : e 1 = b ∧ e 2 = c ∧ e 3 = d ∧ j ≤ e 0
        · rw [if_pos hc, Finset.sum_eq_single (e 0 - j)]
          · have hsub : e 0 - (e 0 - j) = j := by omega
            rw [if_pos (by ext i; fin_cases i <;> simp [hsub, hc.1, hc.2.1, hc.2.2.1]),
              Nat.choose_symm hc.2.2.2]
          · intro k hk hne; rw [if_neg]; intro hEq; apply hne
            have h0 := congrArg (fun f : Fin 4 →₀ ℕ => f 0) hEq
            simp only [jetMon4_zero] at h0; rw [Finset.mem_range] at hk; omega
          · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
        · rw [if_neg hc, Finset.sum_eq_zero]
          intro k _; rw [if_neg]; intro hEq; apply hc
          have h0 := congrArg (fun f : Fin 4 →₀ ℕ => f 0) hEq
          have h1 := congrArg (fun f : Fin 4 →₀ ℕ => f 1) hEq
          have h2 := congrArg (fun f : Fin 4 →₀ ℕ => f 2) hEq
          have h3 := congrArg (fun f : Fin 4 →₀ ℕ => f 3) hEq
          simp only [jetMon4_zero, jetMon4_one, jetMon4_two, jetMon4_three] at h0 h1 h2 h3
          exact ⟨h1, h2, h3, by omega⟩
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    rw [hLHS]
    let N := (jetSliceY b c d R).natDegree + 1
    have hdeg_le : (Polynomial.hasseDeriv j (jetSliceY b c d R)).natDegree < N := by
      have h1 : (Polynomial.hasseDeriv j (jetSliceY b c d R)).natDegree ≤ (jetSliceY b c d R).natDegree := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
        rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
      omega
    rw [Polynomial.eval_eq_sum_range' hdeg_le, map_sum]
    have hRHS_supp : ∀ m, (Polynomial.hasseDeriv j (jetSliceY b c d R)).coeff m =
        ((m + j).choose j : Polynomial F) * R.coeff (jetMon4 (m + j) b c d) := fun m => by
      rw [Polynomial.hasseDeriv_coeff, coeff_jetSliceY]
    simp_rw [hRHS_supp]
    have hgrp : ∑ ea ∈ (supp3 R).filter (fun ea => ea.1 1 = b ∧ ea.1 2 = c ∧ ea.1 3 = d ∧ j ≤ ea.1 0),
        Polynomial.taylor x (Polynomial.monomial ea.2 (coeff3 R ea.1 ea.2)) *
          Polynomial.C (r ^ (ea.1 0 - j) * ((ea.1 0).choose j : F)) =
        ∑ e ∈ R.support.filter (fun e => e 1 = b ∧ e 2 = c ∧ e 3 = d ∧ j ≤ e 0),
          Polynomial.taylor x (R.coeff e) * Polynomial.C (r ^ (e 0 - j) * ((e 0).choose j : F)) := by
      have hbi : (supp3 R).filter (fun ea => ea.1 1 = b ∧ ea.1 2 = c ∧ ea.1 3 = d ∧ j ≤ ea.1 0) =
          (R.support.filter (fun e => e 1 = b ∧ e 2 = c ∧ e 3 = d ∧ j ≤ e 0)).biUnion
            (fun e => (R.coeff e).support.image fun a0 => (e, a0)) := by
        ext ⟨e, a0⟩
        simp only [Finset.mem_filter, mem_supp3_iff, Finset.mem_biUnion, Finset.mem_image,
          MvPolynomial.mem_support_iff, Polynomial.mem_support_iff, coeff3, Prod.mk.injEq]
        constructor
        · rintro ⟨hnz, h1, h2, h3, h4⟩
          exact ⟨e, ⟨fun hc => hnz (by rw [hc, Polynomial.coeff_zero]), h1, h2, h3, h4⟩, a0, hnz, rfl, rfl⟩
        · rintro ⟨e', ⟨_, h1, h2, h3, h4⟩, a0', hnz, rfl, rfl⟩
          exact ⟨hnz, h1, h2, h3, h4⟩
      rw [hbi, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
        dsimp only; rw [← Finset.sum_mul, ← map_sum]
        congr 2; exact (R.coeff e).as_sum_support.symm
      · intro e₁ _ e₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro y hy₁ hy₂
        rw [Finset.mem_image] at hy₁ hy₂
        obtain ⟨_, _, rfl⟩ := hy₁; obtain ⟨_, _, hEq⟩ := hy₂
        exact hne (Prod.mk.inj hEq).1.symm
    rw [hgrp]
    have hRHS_term : ∀ m, Polynomial.taylor x (((m + j).choose j : Polynomial F) *
        R.coeff (jetMon4 (m + j) b c d) * Polynomial.C r ^ m) =
        Polynomial.taylor x (R.coeff (jetMon4 (m + j) b c d)) *
          Polynomial.C (r ^ m * ((m + j).choose j : F)) := fun m => by
      change Polynomial.taylorAlgHom x _ = _
      rw [map_mul, map_mul, map_pow, map_natCast]
      have hCr : Polynomial.taylorAlgHom x (Polynomial.C r) = Polynomial.C r := Polynomial.taylor_C x r
      rw [hCr, map_mul, map_pow, map_natCast]
      change ((m + j).choose j : Polynomial F) * Polynomial.taylor x (R.coeff (jetMon4 (m + j) b c d)) *
        Polynomial.C r ^ m = _
      ring
    simp_rw [hRHS_term]
    let S_e := R.support.filter (fun e => e 1 = b ∧ e 2 = c ∧ e 3 = d ∧ j ≤ e 0)
    have hsub : S_e.image (fun e => e 0 - j) ⊆ Finset.range N := by
      intro m hm; rw [Finset.mem_image] at hm; obtain ⟨e, he, rfl⟩ := hm
      rw [Finset.mem_range]
      have hf := Finset.mem_filter.mp he
      have hne : (jetSliceY b c d R).coeff (e 0) ≠ 0 := by
        rw [coeff_jetSliceY]
        have he_eq : jetMon4 (e 0) b c d = e := by ext k; fin_cases k <;> simp [hf.2.1, hf.2.2.1, hf.2.2.2.1]
        rw [he_eq]; exact MvPolynomial.mem_support_iff.mp hf.1
      have hle := Polynomial.le_natDegree_of_ne_zero hne
      dsimp only [N]; omega
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun e he => ?_
        have hf := Finset.mem_filter.mp he
        have hadd : e 0 - j + j = e 0 := by omega
        have he_eq : jetMon4 (e 0 - j + j) b c d = e := by
          rw [hadd]; ext k; fin_cases k <;> simp [hf.2.1, hf.2.2.1, hf.2.2.2.1]
        rw [he_eq, hadd]
      · intro e₁ he₁ e₂ he₂ hEq
        have hf1 := Finset.mem_filter.mp he₁; have hf2 := Finset.mem_filter.mp he₂
        dsimp only at hEq
        ext k; fin_cases k <;> simp [hf1.2.1, hf1.2.2.1, hf1.2.2.2.1, hf2.2.1, hf2.2.2.1, hf2.2.2.2.1]
        · omega
    · intro m _ hm
      have h0 : R.coeff (jetMon4 (m + j) b c d) = 0 := by
        by_contra hne; apply hm; rw [Finset.mem_image]
        refine ⟨jetMon4 (m + j) b c d, Finset.mem_filter.mpr
          ⟨MvPolynomial.mem_support_iff.mpr hne, rfl, rfl, rfl, by simp⟩, by simp⟩
      rw [h0, map_zero, zero_mul]
  unfold coeff3 hasseXYEval; rw [hre]

/-- Projection killing `X 0` (`η`) and `X 2` (`E`), preserving every `(0, v, 0, d')` coefficient. -/
private def kill02 : JetPolys3 F →ₐ[Polynomial F] JetPolys3 F :=
  MvPolynomial.aeval ![0, MvPolynomial.X 1, 0, MvPolynomial.X 3]

private lemma coeff3_kill02_eta0_E0 (Q : JetPolys3 F) (v d' a' : ℕ) :
    coeff3 (kill02 Q) (jetMon4 0 v 0 d') a' = coeff3 Q (jetMon4 0 v 0 d') a' := by
  have hQ : (kill02 Q).coeff (jetMon4 0 v 0 d') = Q.coeff (jetMon4 0 v 0 d') := by
    conv_lhs => rw [Q.as_sum, map_sum, MvPolynomial.coeff_sum]
    have hterm : ∀ e ∈ Q.support,
        (kill02 (MvPolynomial.monomial e (Q.coeff e))).coeff (jetMon4 0 v 0 d') =
        if e = jetMon4 0 v 0 d' then Q.coeff e else 0 := by
      intro e _
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_four,
        map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]
      simp only [kill02, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
        MvPolynomial.smul_eq_C_mul, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      by_cases h02 : e 0 = 0 ∧ e 2 = 0
      · rw [h02.1, h02.2, pow_zero, mul_one, one_mul]
        have hmon : MvPolynomial.C (Q.coeff e) * (MvPolynomial.X 1 ^ e 1 * MvPolynomial.X 3 ^ e 3) =
            MvPolynomial.monomial e (Q.coeff e) := by
          rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_four]
          simp only [h02.1, h02.2, pow_zero, one_mul, mul_one]
        rw [hmon, MvPolynomial.coeff_monomial]
      · have hzero : (0 : JetPolys3 F) ^ e 0 * MvPolynomial.X 1 ^ e 1 * (0 : JetPolys3 F) ^ e 2 *
            MvPolynomial.X 3 ^ e 3 = 0 := by
          rcases not_and_or.mp h02 with h0 | h2
          · rw [zero_pow h0, zero_mul, zero_mul, zero_mul]
          · rw [zero_pow h2, mul_zero, zero_mul]
        rw [hzero, mul_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        rw [ite_eq_right (fun hEq => h02 (by rw [hEq]; exact ⟨rfl, rfl⟩))]
    rw [Finset.sum_congr rfl hterm]
    by_cases hm : jetMon4 0 v 0 d' ∈ Q.support
    · rw [Finset.sum_eq_single (jetMon4 0 v 0 d') (fun e _ hne => ite_eq_right hne) (fun h => (h hm).elim), ite_eq_left rfl]
    · rw [Finset.sum_eq_zero (fun e he => ite_eq_right (fun (h : e = jetMon4 0 v 0 d') => hm (h ▸ he)))]
      exact (MvPolynomial.notMem_support_iff.mp hm).symm
  unfold coeff3; rw [hQ]

/-- Exact binomial expansion of `coeff3 (pureQuadShift S0) (jetMon4 0 v 0 d') a'`. -/
private lemma coeff3_pureQuadShift_eta0_E0 (S0 : JetPolys3 F) (v d' a' : ℕ) :
    coeff3 (pureQuadShift S0) (jetMon4 0 v 0 d') a' =
      ∑ ea ∈ (supp3 S0).filter (fun ea => ea.1 2 = 0),
        ∑ k ∈ Finset.range (ea.1 0 + 1),
          if ea.1 1 + (ea.1 0 - k) = v ∧ ea.1 3 + k = d' ∧ ea.2 + (ea.1 0 - k) + 3 * k = a' then
            coeff3 S0 ea.1 ea.2 * ((ea.1 0).choose k : F)
          else 0 := by
  rw [← coeff3_kill02_eta0_E0]
  conv_lhs => rw [jetPolys3_as_sum S0, map_sum, map_sum, coeff3_sum]
  have hmono_k : ∀ ea ∈ supp3 S0,
      coeff3 (kill02 (pureQuadShift (mono3 ea.1 ea.2 (coeff3 S0 ea.1 ea.2)))) (jetMon4 0 v 0 d') a' =
      if ea.1 2 = 0 then
        ∑ k ∈ Finset.range (ea.1 0 + 1),
          if ea.1 1 + (ea.1 0 - k) = v ∧ ea.1 3 + k = d' ∧ ea.2 + (ea.1 0 - k) + 3 * k = a' then
            coeff3 S0 ea.1 ea.2 * ((ea.1 0).choose k : F)
          else 0
      else 0 := by
    intro ⟨e, a⟩ _
    simp only [mono3_decomp, map_mul, map_pow,
      pureQuadShift_C, pureQuadShift_X0, pureQuadShift_X1, pureQuadShift_X2, pureQuadShift_X3]
    have hkC : kill02 (MvPolynomial.C (Polynomial.monomial a (coeff3 S0 e a))) =
        MvPolynomial.C (Polynomial.monomial a (coeff3 S0 e a)) := by unfold kill02; rw [MvPolynomial.aeval_C]; rfl
    have hkX0 : kill02 (MvPolynomial.X 0 + MvPolynomial.C (Polynomial.X (R := F)) * MvPolynomial.X 1 -
        MvPolynomial.C (Polynomial.X (R := F)) ^ 2 * MvPolynomial.X 2 + MvPolynomial.C (Polynomial.X (R := F)) ^ 3 * MvPolynomial.X 3) =
        MvPolynomial.C (Polynomial.X ^ 3) * MvPolynomial.X 3 + MvPolynomial.C Polynomial.X * MvPolynomial.X 1 := by
      simp only [kill02, map_add, map_sub, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul, mul_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_add, sub_zero]
      ring
    have hkX1 : kill02 (MvPolynomial.X 1 : JetPolys3 F) = MvPolynomial.X 1 := by simp [kill02]
    have hkX2 : kill02 (MvPolynomial.X 2 : JetPolys3 F) = 0 := by simp [kill02]
    have hkX3 : kill02 (MvPolynomial.X 3 : JetPolys3 F) = MvPolynomial.X 3 := by simp [kill02]
    rw [hkC, hkX0, hkX1, hkX2, hkX3]
    by_cases he2 : e 2 = 0
    · rw [if_pos he2, he2, pow_zero, mul_one, add_pow, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, coeff3_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hterm : MvPolynomial.C (Polynomial.monomial a (coeff3 S0 e a)) *
          ((MvPolynomial.C (Polynomial.X ^ 3) * MvPolynomial.X 3) ^ k *
            (MvPolynomial.C Polynomial.X * MvPolynomial.X 1) ^ (e 0 - k) *
            ((e 0).choose k : JetPolys3 F) * MvPolynomial.X 1 ^ e 1 * MvPolynomial.X 3 ^ e 3) =
          mono3 (jetMon4 0 (e 1 + (e 0 - k)) 0 (e 3 + k)) (a + (e 0 - k) + 3 * k)
            (coeff3 S0 e a * ((e 0).choose k : F)) := by
        rw [mono3_decomp]
        simp only [jetMon4_zero, jetMon4_one, jetMon4_two, jetMon4_three, pow_zero, one_mul, mul_one,
          mul_pow, ← map_pow, ← pow_mul, pow_add]
        have hpol : Polynomial.monomial a (coeff3 S0 e a) * Polynomial.X ^ (3 * k) *
            Polynomial.X ^ (e 0 - k) * ((e 0).choose k : Polynomial F) =
            Polynomial.monomial (a + (e 0 - k) + 3 * k) (coeff3 S0 e a * ((e 0).choose k : F)) := by
          rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
            show ((e 0).choose k : Polynomial F) = Polynomial.C ((e 0).choose k : F) by simp,
            map_mul, pow_add, pow_add]; ring
        have hCpol := congrArg (MvPolynomial.C (σ := Fin 4)) hpol
        simp only [map_mul, map_natCast] at hCpol
        linear_combination
          (MvPolynomial.X 1 ^ e 1 * MvPolynomial.X 1 ^ (e 0 - k) *
            MvPolynomial.X 3 ^ e 3 * MvPolynomial.X 3 ^ k) * hCpol
      rw [hterm, coeff3_mono3]
      have hiff : (jetMon4 0 (e 1 + (e 0 - k)) 0 (e 3 + k) = jetMon4 0 v 0 d' ∧
          a + (e 0 - k) + 3 * k = a') ↔
          (e 1 + (e 0 - k) = v ∧ e 3 + k = d' ∧ a + (e 0 - k) + 3 * k = a') := by
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨by simpa using congrArg (fun f : Fin 4 →₀ ℕ => f 1) h1,
            by simpa using congrArg (fun f : Fin 4 →₀ ℕ => f 3) h1, h2⟩
        · rintro ⟨h1, h2, h3⟩
          exact ⟨by ext j; fin_cases j <;> simp [h1, h2], h3⟩
      simp only [hiff]
    · rw [if_neg he2, zero_pow he2, mul_zero, zero_mul, mul_zero, coeff3_zero]
  rw [Finset.sum_congr rfl hmono_k, Finset.sum_ite, Finset.sum_const_zero, add_zero]

/-- **Theorem F2.1a (`coeff_quadShift_t1_Z4`):** For any `R ∈ quadBoxSubmodule rb 3 rc 1`,
`[t^1 Z^4] (quadShift x r R) = (Hasse_Y^1 C_3)(x, r)`. -/
theorem coeff_quadShift_t1_Z4 {rb rc : ℕ} {R : JetPolys3 F}
    (hR : R ∈ quadBoxSubmodule rb 3 rc 1) (x r : F) :
    coeff3 (quadShift x r R) (jetMon4 0 4 0 0) 1 = hasseXYEval 0 1 x r (jetSliceY 3 0 0 R) := by
  rw [quadShift_apply, coeff3_pureQuadShift_eta0_E0]
  have hS0 : recenter3 x r R ∈ quadBoxSubmodule rb 3 rc 1 := recenter3_mem_quadBoxSubmodule x r hR
  let ea0 : (Fin 4 →₀ ℕ) × ℕ := (jetMon4 1 3 0 0, 0)
  have hterm : ∀ ea ∈ (supp3 (recenter3 x r R)).filter (fun ea => ea.1 2 = 0),
      (∑ k ∈ Finset.range (ea.1 0 + 1),
        if ea.1 1 + (ea.1 0 - k) = 4 ∧ ea.1 3 + k = 0 ∧ ea.2 + (ea.1 0 - k) + 3 * k = 1 then
          coeff3 (recenter3 x r R) ea.1 ea.2 * ((ea.1 0).choose k : F)
        else 0) = if ea = ea0 then coeff3 (recenter3 x r R) ea0.1 ea0.2 else 0 := by
    intro ⟨e, a⟩ hea
    have hbox := hS0 e a (mem_supp3_iff.mp (Finset.mem_filter.mp hea).1)
    have he2 : e 2 = 0 := (Finset.mem_filter.mp hea).2
    have hv : e 1 + 2 * e 2 + 3 * e 3 ≤ 3 := hbox.2.1
    by_cases heq : (e, a) = ea0
    · rw [ite_eq_left heq]; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      simp only [ea0, jetMon4_zero, jetMon4_one, jetMon4_three, Finset.sum_range_succ,
        Finset.sum_range_zero, zero_add]; norm_num
    · rw [ite_eq_right heq, Finset.sum_eq_zero]
      intro k hk; rw [Finset.mem_range] at hk; rw [ite_eq_right]; rintro ⟨h1, h2, h3⟩; apply heq
      dsimp only at h1 h2 h3 hk
      have hk0 : k = 0 := by omega
      have he3 : e 3 = 0 := by omega
      have he0 : e 0 = 1 := by omega
      have he1 : e 1 = 3 := by omega
      have ha0 : a = 0 := by omega
      exact Prod.ext (by ext j; fin_cases j <;> simp [ea0, he0, he1, he2, he3]) ha0
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hmem
  · exact coeff3_recenter3_eq_hasseXYEval x r R 1 3 0 0 0
  · rw [← coeff3_recenter3_eq_hasseXYEval x r R 1 3 0 0 0]
    by_contra hnz
    exact hmem (Finset.mem_filter.mpr ⟨mem_supp3_iff.mpr (Ne.symm hnz), rfl⟩)

/-- **Theorem F2.1b (`coeff_quadShift_t3_Z3W`):** For any `R ∈ quadBoxSubmodule rb 3 rc 1`,
`[t^3 Z^3 W] (quadShift x r R) = (Hasse_Y^3 A_1)(x, r) + (Hasse_Y^1 C_3)(x, r)`. -/
theorem coeff_quadShift_t3_Z3W {rb rc : ℕ} {R : JetPolys3 F}
    (hR : R ∈ quadBoxSubmodule rb 3 rc 1) (x r : F) :
    coeff3 (quadShift x r R) (jetMon4 0 3 0 1) 3 =
      hasseXYEval 0 3 x r (jetSliceY 0 0 1 R) + hasseXYEval 0 1 x r (jetSliceY 3 0 0 R) := by
  rw [quadShift_apply, coeff3_pureQuadShift_eta0_E0]
  have hS0 : recenter3 x r R ∈ quadBoxSubmodule rb 3 rc 1 := recenter3_mem_quadBoxSubmodule x r hR
  let eaA : (Fin 4 →₀ ℕ) × ℕ := (jetMon4 3 0 0 1, 0)
  let eaC : (Fin 4 →₀ ℕ) × ℕ := (jetMon4 1 3 0 0, 0)
  have hneAC : eaA ≠ eaC := fun h => by
    have := congrArg (fun p : (Fin 4 →₀ ℕ) × ℕ => p.1 3) h; simp [eaA, eaC] at this
  have hterm : ∀ ea ∈ (supp3 (recenter3 x r R)).filter (fun ea => ea.1 2 = 0),
      (∑ k ∈ Finset.range (ea.1 0 + 1),
        if ea.1 1 + (ea.1 0 - k) = 3 ∧ ea.1 3 + k = 1 ∧ ea.2 + (ea.1 0 - k) + 3 * k = 3 then
          coeff3 (recenter3 x r R) ea.1 ea.2 * ((ea.1 0).choose k : F)
        else 0) =
      (if ea = eaA then coeff3 (recenter3 x r R) eaA.1 eaA.2 else 0) +
      (if ea = eaC then coeff3 (recenter3 x r R) eaC.1 eaC.2 else 0) := by
    intro ⟨e, a⟩ hea
    have hbox := hS0 e a (mem_supp3_iff.mp (Finset.mem_filter.mp hea).1)
    have he2 : e 2 = 0 := (Finset.mem_filter.mp hea).2
    have hv : e 1 + 2 * e 2 + 3 * e 3 ≤ 3 := hbox.2.1
    by_cases hA : (e, a) = eaA
    · rw [ite_eq_left hA, ite_eq_right (fun hC => hneAC (hA.symm.trans hC)), add_zero]
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hA
      simp only [eaA, jetMon4_zero, jetMon4_one, jetMon4_three, Finset.sum_range_succ,
        Finset.sum_range_zero, zero_add]; norm_num
    · by_cases hC : (e, a) = eaC
      · rw [ite_eq_right hA, ite_eq_left hC, zero_add]
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hC
        simp only [eaC, jetMon4_zero, jetMon4_one, jetMon4_three, Finset.sum_range_succ,
          Finset.sum_range_zero, zero_add]; norm_num
      · rw [ite_eq_right hA, ite_eq_right hC, add_zero, Finset.sum_eq_zero]
        intro k hk; rw [Finset.mem_range] at hk; rw [ite_eq_right]; rintro ⟨h1, h2, h3⟩
        dsimp only at h1 h2 h3 hk
        have hcases : (e 3 = 1 ∧ k = 0) ∨ (e 3 = 0 ∧ k = 1) := by omega
        rcases hcases with ⟨he3, hk0⟩ | ⟨he3, hk1⟩
        · apply hA
          have he1 : e 1 = 0 := by omega
          have he0 : e 0 = 3 := by omega
          have ha0 : a = 0 := by omega
          exact Prod.ext (by ext j; fin_cases j <;> simp [eaA, he0, he1, he2, he3]) ha0
        · apply hC
          have ha0 : a = 0 := by omega
          have he0 : e 0 = 1 := by omega
          have he1 : e 1 = 3 := by omega
          exact Prod.ext (by ext j; fin_cases j <;> simp [eaC, he0, he1, he2, he3]) ha0
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  congr 1
  · split_ifs with hmem
    · exact coeff3_recenter3_eq_hasseXYEval x r R 3 0 0 1 0
    · rw [← coeff3_recenter3_eq_hasseXYEval x r R 3 0 0 1 0]
      by_contra hnz; exact hmem (Finset.mem_filter.mpr ⟨mem_supp3_iff.mpr (Ne.symm hnz), rfl⟩)
  · split_ifs with hmem
    · exact coeff3_recenter3_eq_hasseXYEval x r R 1 3 0 0 0
    · rw [← coeff3_recenter3_eq_hasseXYEval x r R 1 3 0 0 0]
      by_contra hnz; exact hmem (Finset.mem_filter.mpr ⟨mem_supp3_iff.mpr (Ne.symm hnz), rfl⟩)

/-- **Theorem F2.1c (`coeff_quadShift_tu_ZvW`):** For any `R ∈ quadBoxSubmodule rb 3 rc 1` and
any `u + v < 3`, `[t^{u + v} Z^v W] (quadShift x r R) = hasseXYEval u v x r A_1`. -/
theorem coeff_quadShift_tu_ZvW {rb rc : ℕ} {R : JetPolys3 F}
    (hR : R ∈ quadBoxSubmodule rb 3 rc 1) (x r : F) {u v : ℕ} (huv : u + v < 3) :
    coeff3 (quadShift x r R) (jetMon4 0 v 0 1) (u + v) =
      hasseXYEval u v x r (jetSliceY 0 0 1 R) := by
  rw [quadShift_apply, coeff3_pureQuadShift_eta0_E0]
  have hS0 : recenter3 x r R ∈ quadBoxSubmodule rb 3 rc 1 := recenter3_mem_quadBoxSubmodule x r hR
  let ea0 : (Fin 4 →₀ ℕ) × ℕ := (jetMon4 v 0 0 1, u)
  have hterm : ∀ ea ∈ (supp3 (recenter3 x r R)).filter (fun ea => ea.1 2 = 0),
      (∑ k ∈ Finset.range (ea.1 0 + 1),
        if ea.1 1 + (ea.1 0 - k) = v ∧ ea.1 3 + k = 1 ∧ ea.2 + (ea.1 0 - k) + 3 * k = u + v then
          coeff3 (recenter3 x r R) ea.1 ea.2 * ((ea.1 0).choose k : F)
        else 0) = if ea = ea0 then coeff3 (recenter3 x r R) ea0.1 ea0.2 else 0 := by
    intro ⟨e, a⟩ hea
    have hbox := hS0 e a (mem_supp3_iff.mp (Finset.mem_filter.mp hea).1)
    have he2 : e 2 = 0 := (Finset.mem_filter.mp hea).2
    have hv : e 1 + 2 * e 2 + 3 * e 3 ≤ 3 := hbox.2.1
    by_cases heq : (e, a) = ea0
    · rw [ite_eq_left heq]; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      rw [Finset.sum_eq_single 0]
      · simp [ea0]
      · intro k _ hne; rw [ite_eq_right]; rintro ⟨_, h2, _⟩; simp [ea0] at h2; omega
      · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.succ_pos _))).elim
    · rw [ite_eq_right heq, Finset.sum_eq_zero]
      intro k hk; rw [Finset.mem_range] at hk; rw [ite_eq_right]; rintro ⟨h1, h2, h3⟩; apply heq
      dsimp only at h1 h2 h3 hk
      have hk0 : k = 0 := by omega
      have he3 : e 3 = 1 := by omega
      have he1 : e 1 = 0 := by omega
      have he0 : e 0 = v := by omega
      have ha0 : a = u := by omega
      exact Prod.ext (by ext j; fin_cases j <;> simp [ea0, he0, he1, he2, he3]) ha0
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hmem
  · exact coeff3_recenter3_eq_hasseXYEval x r R v 0 0 1 u
  · rw [← coeff3_recenter3_eq_hasseXYEval x r R v 0 0 1 u]
    by_contra hnz; exact hmem (Finset.mem_filter.mpr ⟨mem_supp3_iff.mpr (Ne.symm hnz), rfl⟩)

/-- If `o_i(R) ≥ 3` (`quadShift x r R ∈ contactIdeal 3`), then `mult_{(x, r)}(A_1) ≥ 3`. -/
theorem mult_A1_ge_three_of_order_ge_three {rb rc : ℕ} {R : JetPolys3 F}
    (hR : R ∈ quadBoxSubmodule rb 3 rc 1) {x r : F}
    (ho3 : quadShift x r R ∈ contactIdeal 3) :
    ∀ u v, u + v < 3 → hasseXYEval u v x r (jetSliceY 0 0 1 R) = 0 := by
  intro u v huv
  rw [← coeff_quadShift_tu_ZvW hR x r huv]
  exact ho3 (jetMon4 0 v 0 1) (u + v) (by unfold contactWeight; simp; omega)

/-- **6-Line Theorem F2.1 (`hasseY3_A1_eq_zero_of_order_ge_four`):**
If `o_i(R) ≥ 4` (`quadShift x r R ∈ contactIdeal 4`), then `(Hasse_Y^3 A_1)(x, r) = 0`. -/
theorem hasseY3_A1_eq_zero_of_order_ge_four {rb rc : ℕ} {R : JetPolys3 F}
    (hR : R ∈ quadBoxSubmodule rb 3 rc 1) {x r : F}
    (ho4 : quadShift x r R ∈ contactIdeal 4) :
    hasseXYEval 0 3 x r (jetSliceY 0 0 1 R) = 0 := by
  have h1 : coeff3 (quadShift x r R) (jetMon4 0 4 0 0) 1 = 0 :=
    ho4 (jetMon4 0 4 0 0) 1 (by unfold contactWeight; simp)
  have h2 : coeff3 (quadShift x r R) (jetMon4 0 3 0 1) 3 = 0 :=
    ho4 (jetMon4 0 3 0 1) 3 (by unfold contactWeight; simp)
  rw [coeff_quadShift_t1_Z4 hR x r] at h1
  rw [coeff_quadShift_t3_Z3W hR x r, h1, add_zero] at h2
  exact h2

/-! #### Exact Bivariate `A_1(X, Y)` Bounds for `rb ∈ {3, 4, 5}` -/

/-- Weighted `(1, k)`-degree predicate on bivariate `P(X, Y) ∈ (F[X])[Y]`. -/
def BivWeightLE (k W : ℕ) (P : Polynomial (Polynomial F)) : Prop :=
  ∀ j, P.coeff j ≠ 0 → (P.coeff j).natDegree + k * j ≤ W

lemma bivWeightLE_jetSliceY_A1 {k W_R rb rc : ℕ} {R : JetPolys3 F}
    (hR : R ∈ quadSpace (F := F) k W_R rb 3 rc 1) (hrb : 1 ≤ rb) (hW : k ≤ W_R + 3) :
    (jetSliceY 0 0 1 R).natDegree ≤ rb - 1 ∧
    BivWeightLE k (W_R + 3 - k) (jetSliceY 0 0 1 R) := by
  constructor
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    rw [coeff_jetSliceY]; by_contra hne
    obtain ⟨a, ha⟩ := Polynomial.support_nonempty.mpr hne
    have hbox := hR.1 (jetMon4 j 0 0 1) a (Polynomial.mem_support_iff.mp ha)
    have hq := hbox.1; unfold quadGrade at hq; simp at hq; omega
  · intro j hj
    rw [coeff_jetSliceY] at hj ⊢
    set d0 := (R.coeff (jetMon4 j 0 0 1)).natDegree
    have hld : coeff3 R (jetMon4 j 0 0 1) d0 ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hj
    have hwt := hR.2 (jetMon4 j 0 0 1) d0 hld
    unfold quadGrade quadJetOrder at hwt; simp at hwt
    have hmul : k * (j + 1) = k * j + k := by ring
    omega

private lemma X_sub_C_pow_dvd_of_hasseXYEval {x r : F} {P : Polynomial (Polynomial F)} {v m : ℕ}
    (h : ∀ u < m, hasseXYEval u v x r P = 0) :
    (Polynomial.X - Polynomial.C x) ^ m ∣ Polynomial.eval (Polynomial.C r) (Polynomial.hasseDeriv v P) := by
  let g := Polynomial.eval (Polynomial.C r) (Polynomial.hasseDeriv v P)
  have hXm : Polynomial.X ^ m ∣ Polynomial.taylor x g := by
    rw [Polynomial.X_pow_dvd_iff]; intro u hu; exact h u hu
  obtain ⟨q, hq⟩ := hXm
  refine ⟨Polynomial.taylor (-x) q, ?_⟩
  have hback := congrArg (Polynomial.taylorAlgHom (-x)) hq
  have hcancel : Polynomial.taylorAlgHom (-x) (Polynomial.taylor x g) = g := by
    change Polynomial.taylor (-x) (Polynomial.taylor x g) = g
    rw [Polynomial.taylor_taylor, neg_add_cancel, Polynomial.taylor_zero]
  rw [hcancel, map_mul, map_pow] at hback
  have hXneg : Polynomial.taylorAlgHom (-x) Polynomial.X = Polynomial.X - Polynomial.C x := by
    change Polynomial.taylor (-x) Polynomial.X = _
    rw [Polynomial.taylor_X, map_neg, sub_eq_add_neg]
  rw [hXneg] at hback; exact hback

private lemma eval_hasseDeriv_deg2 {P : Polynomial (Polynomial F)} (hdeg : P.natDegree ≤ 2) (r : F) :
    Polynomial.eval (Polynomial.C r) (Polynomial.hasseDeriv 0 P) =
      P.coeff 0 + Polynomial.C r * P.coeff 1 + Polynomial.C (r ^ 2) * P.coeff 2 ∧
    Polynomial.eval (Polynomial.C r) (Polynomial.hasseDeriv 1 P) =
      P.coeff 1 + Polynomial.C (2 * r) * P.coeff 2 ∧
    Polynomial.eval (Polynomial.C r) (Polynomial.hasseDeriv 2 P) = P.coeff 2 := by
  have hP : P = Polynomial.C (P.coeff 0) + Polynomial.C (P.coeff 1) * Polynomial.X +
      Polynomial.C (P.coeff 2) * Polynomial.X ^ 2 := by
    apply Polynomial.ext; intro n
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | rfl | hn
    · simp
    · simp
    · simp [Polynomial.coeff_X_pow]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp [Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_X_pow,
        show n ≠ 0 by omega, show (1 : ℕ) ≠ n by omega, show n ≠ 2 by omega]
  have h0 : Polynomial.hasseDeriv 0 P = P := by simp
  have h1 : Polynomial.hasseDeriv 1 P = Polynomial.C (P.coeff 1) + Polynomial.C (2 * P.coeff 2) * Polynomial.X := by
    apply Polynomial.ext; intro n; rw [Polynomial.hasseDeriv_coeff]
    rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | hn
    · simp
    · simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
      cases n with
      | zero => omega
      | succ m =>
        rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_mul_X,
          ite_eq_right (Nat.succ_ne_zero m), zero_add, Polynomial.coeff_C, ite_eq_right (by omega)]
  have h2 : Polynomial.hasseDeriv 2 P = Polynomial.C (P.coeff 2) := by
    apply Polynomial.ext; intro n; rw [Polynomial.hasseDeriv_coeff]
    rcases (by omega : n = 0 ∨ 1 ≤ n) with rfl | hn
    · simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero,
        Polynomial.coeff_C, ite_eq_right (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · rw [h0]; conv_lhs => rw [hP]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow, map_pow]; ring
  · rw [h1]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_ofNat, map_mul, map_ofNat]; ring
  · rw [h2, Polynomial.eval_C]

/-- Any nonzero linear-in-`Y` polynomial `p₀(X) + p₁(X) * Y` (`p₁ ≠ 0`) with weighted degree `≤ W_L`
agrees with at most `1` codeword identically, and every other degree-`≤ k_cw` codeword meets its
zero locus on at most `W_L` nodes. -/
theorem linear_Y_hit_bound {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    {nodeF : ι → F} (hinj : Function.Injective nodeF) (word : ι → F)
    {k_cw W_L : ℕ} {p₀ p₁ : Polynomial F} (hp1 : p₁ ≠ 0)
    (hp0_deg : p₀ ≠ 0 → p₀.natDegree ≤ W_L) (hp1_deg : p₁.natDegree + k_cw ≤ W_L)
    (S : Finset ι) (hS : ∀ i ∈ S, p₀.eval (nodeF i) + word i * p₁.eval (nodeF i) = 0)
    (Γ : Finset α) (cw : α → Polynomial F)
    (hcw_inj : ∀ γ₁ ∈ Γ, ∀ γ₂ ∈ Γ, cw γ₁ = cw γ₂ → γ₁ = γ₂)
    (hcw_deg : ∀ γ ∈ Γ, (cw γ).natDegree ≤ k_cw) :
    ∃ Γ_bad ⊆ Γ, Γ_bad.card ≤ 1 ∧
      ∀ γ ∈ Γ \ Γ_bad, (S.filter fun i => (cw γ).eval (nodeF i) = word i).card ≤ W_L := by
  let Γ_bad := Γ.filter fun γ => p₀ + cw γ * p₁ = 0
  refine ⟨Γ_bad, Finset.filter_subset _ _, ?_, ?_⟩
  · rw [Finset.card_le_one]
    intro γ₁ h₁ γ₂ h₂
    have hf1 := Finset.mem_filter.mp h₁; have hf2 := Finset.mem_filter.mp h₂
    have hdiff : (cw γ₁ - cw γ₂) * p₁ = 0 := by linear_combination hf1.2 - hf2.2
    have hcw_eq : cw γ₁ = cw γ₂ := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hp1)
    exact hcw_inj γ₁ hf1.1 γ₂ hf2.1 hcw_eq
  · intro γ hγ
    have hmem := Finset.mem_sdiff.mp hγ
    have hne : p₀ + cw γ * p₁ ≠ 0 := fun h0 => hmem.2 (Finset.mem_filter.mpr ⟨hmem.1, h0⟩)
    let g := p₀ + cw γ * p₁
    have hg_deg : g.natDegree ≤ W_L := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · by_cases h0 : p₀ = 0
        · rw [h0, Polynomial.natDegree_zero]; exact Nat.zero_le _
        · exact hp0_deg h0
      · exact Polynomial.natDegree_mul_le.trans (by have := hcw_deg γ hmem.1; omega)
    have hsub : ((S.filter fun i => (cw γ).eval (nodeF i) = word i).image nodeF) ⊆ g.roots.toFinset := by
      intro x hx; rw [Finset.mem_image] at hx; obtain ⟨i, hi, rfl⟩ := hx
      have hfi := Finset.mem_filter.mp hi
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, hfi.2]
      exact hS i hfi.1
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj] at hcard
    exact hcard.trans ((Multiset.toFinset_card_le g.roots).trans ((Polynomial.card_roots' g).trans hg_deg))

/-- **Unified `deg_Y ≤ 2`, `mult ≥ 3` Dichotomy (`degY_le_two_mult3_dichotomy`):**
Over ANY field `F` with `(2 : F) ≠ 0`, for ANY nonzero `A1(X, Y)` with `deg_Y(A1) ≤ 2` and
weighted `(1, k_cw)`-degree `≤ W1` having `mult ≥ 3` on `S3`:
EITHER `3 * S3.card ≤ W1`, OR `2 * S3.card + k_cw ≤ W1`,
OR `2 * k_cw + S3.card ≤ W1` AND `∃ Γ_bad ⊆ Γ, |Γ_bad| ≤ 1 ∧ ∀ γ ∈ Γ \ Γ_bad, 2 * |hit γ ∩ S3| + |S3| ≤ W1`! -/
theorem degY_le_two_mult3_dichotomy {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (h2 : (2 : F) ≠ 0) {nodeF : ι → F} (hinj : Function.Injective nodeF) (word : ι → F)
    {k_cw W1 : ℕ} {A1 : Polynomial (Polynomial F)} (hA1 : A1 ≠ 0)
    (hdeg : A1.natDegree ≤ 2) (hwt : BivWeightLE k_cw W1 A1)
    (S3 : Finset ι) (hS3 : ∀ i ∈ S3, ∀ u v, u + v < 3 → hasseXYEval u v (nodeF i) (word i) A1 = 0)
    (Γ : Finset α) (cw : α → Polynomial F)
    (hcw_inj : ∀ γ₁ ∈ Γ, ∀ γ₂ ∈ Γ, cw γ₁ = cw γ₂ → γ₁ = γ₂)
    (hcw_deg : ∀ γ ∈ Γ, (cw γ).natDegree ≤ k_cw) :
    3 * S3.card ≤ W1 ∨
    2 * S3.card + k_cw ≤ W1 ∨
    (2 * k_cw + S3.card ≤ W1 ∧
      ∃ Γ_bad ⊆ Γ, Γ_bad.card ≤ 1 ∧
        ∀ γ ∈ Γ \ Γ_bad, 2 * (S3.filter fun i => (cw γ).eval (nodeF i) = word i).card + S3.card ≤ W1) := by
  let a0 := A1.coeff 0
  let a1 := A1.coeff 1
  let a2 := A1.coeff 2
  have ha_ne : a0 ≠ 0 ∨ a1 ≠ 0 ∨ a2 ≠ 0 := by
    by_contra hall; push Not at hall; apply hA1; apply Polynomial.ext; intro j
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ 3 ≤ j) with rfl | rfl | rfl | hj
    · exact hall.1
    · exact hall.2.1
    · exact hall.2.2
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  let DX : Polynomial F := ∏ i ∈ S3, (Polynomial.X - Polynomial.C (nodeF i))
  have hDX_monic : DX.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
  have hDX_deg : DX.natDegree = S3.card := by
    have h1 := natDegree_prod_X_sub_C_pow_gen nodeF S3 (fun _ => 1)
    simpa only [pow_one, Finset.sum_const, smul_eq_mul, mul_one] using h1
  -- Step 1: At every `i ∈ S3`, `(X - x_i)` divides `a2`, `(X - x_i)^2 ∣ a1 + 2 r a2`, `(X - x_i)^3 ∣ a0 + r a1 + r^2 a2`.
  have hdiv_all : ∀ i ∈ S3,
      (Polynomial.X - Polynomial.C (nodeF i)) ∣ a2 ∧
      (Polynomial.X - Polynomial.C (nodeF i)) ^ 2 ∣ a1 + Polynomial.C (2 * word i) * a2 ∧
      (Polynomial.X - Polynomial.C (nodeF i)) ^ 3 ∣
        a0 + Polynomial.C (word i) * a1 + Polynomial.C (word i ^ 2) * a2 := by
    intro i hi
    obtain ⟨he0, he1, he2⟩ := eval_hasseDeriv_deg2 hdeg (word i)
    refine ⟨?_, ?_, ?_⟩
    · have h := X_sub_C_pow_dvd_of_hasseXYEval (v := 2) (m := 1) fun u hu => hS3 i hi u 2 (by omega)
      rw [he2, pow_one] at h; exact h
    · have h := X_sub_C_pow_dvd_of_hasseXYEval (v := 1) (m := 2) fun u hu => hS3 i hi u 1 (by omega)
      rw [he1] at h; exact h
    · have h := X_sub_C_pow_dvd_of_hasseXYEval (v := 0) (m := 3) fun u hu => hS3 i hi u 0 (by omega)
      rw [he0] at h; exact h
  have hDX_dvd_a2 : DX ∣ a2 := by
    have h := prod_X_sub_C_pow_dvd_gen hinj (hits := S3) (m := fun _ => 1) fun i hi => by
      simpa using (hdiv_all i hi).1
    simpa only [pow_one] using h
  have hDX_dvd_a1 : DX ∣ a1 := by
    have h := prod_X_sub_C_pow_dvd_gen hinj (hits := S3) (m := fun _ => 1) fun i hi => by
      rw [pow_one]
      have h1 := (hdiv_all i hi).1
      have h2 := dvd_trans (pow_dvd_pow _ (by decide : 1 ≤ 2)) (hdiv_all i hi).2.1
      rw [pow_one] at h2
      have hsub := dvd_sub h2 (dvd_mul_of_dvd_right h1 (Polynomial.C (2 * word i)))
      simpa using hsub
    simpa only [pow_one] using h
  have hDX_dvd_a0 : DX ∣ a0 := by
    have h := prod_X_sub_C_pow_dvd_gen hinj (hits := S3) (m := fun _ => 1) fun i hi => by
      rw [pow_one]
      have h1 := (hdiv_all i hi).1
      have h2 := dvd_trans (pow_dvd_pow _ (by decide : 1 ≤ 2)) (hdiv_all i hi).2.1
      rw [pow_one] at h2
      have ha1_i : (Polynomial.X - Polynomial.C (nodeF i)) ∣ a1 := by
        simpa using dvd_sub h2 (dvd_mul_of_dvd_right h1 (Polynomial.C (2 * word i)))
      have h3 := dvd_trans (pow_dvd_pow _ (by decide : 1 ≤ 3)) (hdiv_all i hi).2.2
      rw [pow_one] at h3
      have hsub := dvd_sub (dvd_sub h3 (dvd_mul_of_dvd_right h1 (Polynomial.C (word i ^ 2))))
        (dvd_mul_of_dvd_right ha1_i (Polynomial.C (word i)))
      have heq : (a0 + Polynomial.C (word i) * a1 + Polynomial.C (word i ^ 2) * a2) -
          Polynomial.C (word i ^ 2) * a2 - Polynomial.C (word i) * a1 = a0 := by ring
      rwa [heq] at hsub
    simpa only [pow_one] using h
  obtain ⟨b0, hb0⟩ := hDX_dvd_a0
  obtain ⟨b1, hb1⟩ := hDX_dvd_a1
  obtain ⟨b2, hb2⟩ := hDX_dvd_a2
  have hb0_deg : b0 ≠ 0 → b0.natDegree + S3.card ≤ W1 := fun hb => by
    have ha := hwt 0 (show a0 ≠ 0 by rw [hb0]; exact mul_ne_zero hDX_monic.ne_zero hb)
    change a0.natDegree + k_cw * 0 ≤ W1 at ha
    rw [hb0, Polynomial.natDegree_mul hDX_monic.ne_zero hb, hDX_deg] at ha; omega
  have hb1_deg : b1 ≠ 0 → b1.natDegree + S3.card + k_cw ≤ W1 := fun hb => by
    have ha := hwt 1 (show a1 ≠ 0 by rw [hb1]; exact mul_ne_zero hDX_monic.ne_zero hb)
    change a1.natDegree + k_cw * 1 ≤ W1 at ha
    rw [hb1, Polynomial.natDegree_mul hDX_monic.ne_zero hb, hDX_deg] at ha; omega
  have hb2_deg : b2 ≠ 0 → b2.natDegree + S3.card + 2 * k_cw ≤ W1 := fun hb => by
    have ha := hwt 2 (show a2 ≠ 0 by rw [hb2]; exact mul_ne_zero hDX_monic.ne_zero hb)
    change a2.natDegree + k_cw * 2 ≤ W1 at ha
    rw [hb2, Polynomial.natDegree_mul hDX_monic.ne_zero hb, hDX_deg] at ha; omega
  -- Multiplicity `≥ 2` on `b0, b1, b2` at every `i ∈ S3`.
  have hmult2 : ∀ i ∈ S3,
      (Polynomial.X - Polynomial.C (nodeF i)) ∣ b1 + Polynomial.C (2 * word i) * b2 ∧
      (Polynomial.X - Polynomial.C (nodeF i)) ^ 2 ∣
        b0 + Polynomial.C (word i) * b1 + Polynomial.C (word i ^ 2) * b2 := by
    intro i hi
    have hsplit : DX = (Polynomial.X - Polynomial.C (nodeF i)) *
        ∏ j ∈ S3.erase i, (Polynomial.X - Polynomial.C (nodeF j)) :=
      (Finset.mul_prod_erase S3 _ hi).symm
    let Di := ∏ j ∈ S3.erase i, (Polynomial.X - Polynomial.C (nodeF j))
    have hcop_i : IsCoprime (Polynomial.X - Polynomial.C (nodeF i)) Di := by
      refine IsCoprime.prod_right fun j hj => ?_
      have hne : nodeF i ≠ nodeF j := fun h => (Finset.ne_of_mem_erase hj).symm (hinj h)
      exact (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr (by
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C]; exact sub_ne_zero.mpr hne)
    have hxne : (Polynomial.X - Polynomial.C (nodeF i)) ≠ 0 := (Polynomial.monic_X_sub_C _).ne_zero
    constructor
    · have h2 := (hdiv_all i hi).2.1
      rw [hb1, hb2, show DX * b1 + Polynomial.C (2 * word i) * (DX * b2) =
        DX * (b1 + Polynomial.C (2 * word i) * b2) by ring, hsplit, sq] at h2
      obtain ⟨U, hU⟩ := h2
      have hcancel : Di * (b1 + Polynomial.C (2 * word i) * b2) =
          (Polynomial.X - Polynomial.C (nodeF i)) * U := by
        apply mul_left_cancel₀ hxne; linear_combination hU
      exact hcop_i.dvd_of_dvd_mul_left ⟨U, hcancel⟩
    · have h3 := (hdiv_all i hi).2.2
      rw [hb0, hb1, hb2, show DX * b0 + Polynomial.C (word i) * (DX * b1) +
        Polynomial.C (word i ^ 2) * (DX * b2) =
        DX * (b0 + Polynomial.C (word i) * b1 + Polynomial.C (word i ^ 2) * b2) by ring, hsplit] at h3
      obtain ⟨U, hU⟩ := h3
      have hcancel : Di * (b0 + Polynomial.C (word i) * b1 + Polynomial.C (word i ^ 2) * b2) =
          (Polynomial.X - Polynomial.C (nodeF i)) ^ 2 * U := by
        apply mul_left_cancel₀ hxne
        calc (Polynomial.X - Polynomial.C (nodeF i)) * (Di * (b0 + Polynomial.C (word i) * b1 +
              Polynomial.C (word i ^ 2) * b2))
            = (Polynomial.X - Polynomial.C (nodeF i)) * Di *
              (b0 + Polynomial.C (word i) * b1 + Polynomial.C (word i ^ 2) * b2) := by ring
          _ = (Polynomial.X - Polynomial.C (nodeF i)) ^ 3 * U := hU
          _ = (Polynomial.X - Polynomial.C (nodeF i)) * ((Polynomial.X - Polynomial.C (nodeF i)) ^ 2 * U) := by ring
      exact (hcop_i.pow_left (m := 2)).dvd_of_dvd_mul_left ⟨U, hcancel⟩
  -- Case split on `b2 = 0` vs `b2 ≠ 0`.
  by_cases hb2_0 : b2 = 0
  · by_cases hb1_0 : b1 = 0
    · -- `b0 ≠ 0` and `(X - x_i)^2 ∣ b0` -> `3 * S3.card ≤ W1`.
      left
      have hb0_ne : b0 ≠ 0 := by
        rcases ha_ne with h0 | h1 | h2
        · intro h; exact h0 (by rw [hb0, h, mul_zero])
        · exact (h1 (by rw [hb1, hb1_0, mul_zero])).elim
        · exact (h2 (by rw [hb2, hb2_0, mul_zero])).elim
      have hdvd2 : (∏ i ∈ S3, (Polynomial.X - Polynomial.C (nodeF i)) ^ 2) ∣ b0 :=
        prod_X_sub_C_pow_dvd_gen hinj fun i hi => by
          simpa [hb1_0, hb2_0] using (hmult2 i hi).2
      have hle := Polynomial.natDegree_le_of_dvd hdvd2 hb0_ne
      rw [natDegree_prod_X_sub_C_pow_gen, Finset.sum_const, smul_eq_mul] at hle
      have := hb0_deg hb0_ne; omega
    · -- `b1 ≠ 0` and `(X - x_i) ∣ b1` -> `2 * S3.card + k_cw ≤ W1`.
      right; left
      have hdvd1 : (∏ i ∈ S3, (Polynomial.X - Polynomial.C (nodeF i)) ^ 1) ∣ b1 :=
        prod_X_sub_C_pow_dvd_gen hinj fun i hi => by
          simpa [hb2_0] using (hmult2 i hi).1
      have hle := Polynomial.natDegree_le_of_dvd hdvd1 hb1_0
      rw [natDegree_prod_X_sub_C_pow_gen, Finset.sum_const, smul_eq_mul, mul_one] at hle
      have := hb1_deg hb1_0; omega
  · -- `b2 ≠ 0`: check `Disc = b1^2 - 4 * b2 * b0`.
    let Disc := b1 ^ 2 - Polynomial.C (4 : F) * b2 * b0
    by_cases hDisc : Disc ≠ 0
    · right; left
      have hDisc_dvd : (∏ i ∈ S3, (Polynomial.X - Polynomial.C (nodeF i)) ^ 2) ∣ Disc := by
        refine prod_X_sub_C_pow_dvd_gen hinj fun i hi => ?_
        have hident : Disc = (b1 + Polynomial.C (2 * word i) * b2) ^ 2 -
            Polynomial.C (4 : F) * b2 * (b0 + Polynomial.C (word i) * b1 + Polynomial.C (word i ^ 2) * b2) := by
          dsimp only [Disc]
          have hC4 : (Polynomial.C (4 : F) : Polynomial F) = 4 := map_ofNat Polynomial.C 4
          have hC2 : Polynomial.C (2 * word i) = (2 : Polynomial F) * Polynomial.C (word i) := by
            rw [map_mul, map_ofNat]
          have hCr2 : Polynomial.C (word i ^ 2) = Polynomial.C (word i) ^ 2 := map_pow _ _ _
          rw [hC4, hC2, hCr2]; ring
        rw [hident]
        exact dvd_sub (pow_dvd_pow_of_dvd (hmult2 i hi).1 2) (dvd_mul_of_dvd_right (hmult2 i hi).2 _)
      have hle_D := Polynomial.natDegree_le_of_dvd hDisc_dvd hDisc
      rw [natDegree_prod_X_sub_C_pow_gen, Finset.sum_const, smul_eq_mul] at hle_D
      have hD_ub : Disc.natDegree + 2 * S3.card + 2 * k_cw ≤ 2 * W1 := by
        have h1 : (b1 ^ 2).natDegree + 2 * S3.card + 2 * k_cw ≤ 2 * W1 := by
          by_cases hb1_0 : b1 = 0
          · rw [hb1_0, zero_pow two_ne_zero, Polynomial.natDegree_zero]
            have := hb2_deg hb2_0; omega
          · have := hb1_deg hb1_0
            have hp : (b1 ^ 2).natDegree ≤ 2 * b1.natDegree := Polynomial.natDegree_pow_le
            omega
        have h2' : (Polynomial.C (4 : F) * b2 * b0).natDegree + 2 * S3.card + 2 * k_cw ≤ 2 * W1 := by
          by_cases hb0_0 : b0 = 0
          · rw [hb0_0, mul_zero, Polynomial.natDegree_zero]
            have := hb2_deg hb2_0; omega
          · have hd2 := hb2_deg hb2_0; have hd0 := hb0_deg hb0_0
            have hm := Polynomial.natDegree_mul_le (p := Polynomial.C (4 : F) * b2) (q := b0)
            have hm2 := Polynomial.natDegree_mul_le (p := Polynomial.C (4 : F)) (q := b2)
            rw [Polynomial.natDegree_C, zero_add] at hm2
            omega
        have hsub_deg := Polynomial.natDegree_sub_le (b1 ^ 2) (Polynomial.C (4 : F) * b2 * b0)
        dsimp only [Disc]
        omega
      omega
    · -- Subcase `Disc = 0`: `4 * b2 * b0 = b1^2` -> `2 * A1_tilde = c0 * (p0 + p1 * Y)^2`!
      push Not at hDisc
      right; right
      have h2b2_ne : Polynomial.C (2 : F) * b2 ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr h2) hb2_0
      let g := EuclideanDomain.gcd (Polynomial.C (2 : F) * b2) b1
      have hg_ne : g ≠ 0 := fun h0 => h2b2_ne (by
        have : g ∣ Polynomial.C (2 : F) * b2 := EuclideanDomain.gcd_dvd_left (Polynomial.C (2 : F) * b2) b1
        rw [h0, zero_dvd_iff] at this; exact this)
      obtain ⟨p1, hp1_eq⟩ := EuclideanDomain.gcd_dvd_left (Polynomial.C (2 : F) * b2) b1
      obtain ⟨p0, hp0_eq⟩ := EuclideanDomain.gcd_dvd_right (Polynomial.C (2 : F) * b2) b1
      have hp1_ne : p1 ≠ 0 := fun h0 => h2b2_ne (by rw [hp1_eq, h0, mul_zero])
      have hcop_p : IsCoprime p1 p0 := by
        have hbez := (EuclideanDomain.gcd_eq_gcd_ab (Polynomial.C (2 : F) * b2) b1).symm
        refine ⟨EuclideanDomain.gcdA (Polynomial.C (2 : F) * b2) b1,
          EuclideanDomain.gcdB (Polynomial.C (2 : F) * b2) b1, ?_⟩
        apply mul_left_cancel₀ hg_ne
        calc g * (EuclideanDomain.gcdA (Polynomial.C (2 : F) * b2) b1 * p1 +
              EuclideanDomain.gcdB (Polynomial.C (2 : F) * b2) b1 * p0)
            = (g * p1) * EuclideanDomain.gcdA (Polynomial.C (2 : F) * b2) b1 +
              (g * p0) * EuclideanDomain.gcdB (Polynomial.C (2 : F) * b2) b1 := by ring
          _ = g := by rw [← hp1_eq, ← hp0_eq, hbez]
          _ = g * 1 := (mul_one g).symm
      -- `2 * p1 * b0 = g * p0^2`, so `p1 ∣ g`!
      have hrel : Polynomial.C (2 : F) * p1 * b0 = g * p0 ^ 2 := by
        have h4 : Polynomial.C (4 : F) * b2 * b0 = b1 ^ 2 := (sub_eq_zero.mp hDisc).symm
        have hC4 : (Polynomial.C (4 : F) : Polynomial F) = Polynomial.C 2 * Polynomial.C 2 := by
          rw [← map_mul]; norm_num
        rw [hC4] at h4
        apply mul_left_cancel₀ hg_ne
        calc g * (Polynomial.C 2 * p1 * b0)
            = Polynomial.C 2 * (g * p1) * b0 := by ring
          _ = Polynomial.C 2 * (Polynomial.C 2 * b2) * b0 := by rw [← hp1_eq]
          _ = Polynomial.C 2 * Polynomial.C 2 * b2 * b0 := by ring
          _ = b1 ^ 2 := h4
          _ = (g * p0) ^ 2 := by rw [hp0_eq]
          _ = g * (g * p0 ^ 2) := by ring
      have hp1_dvd_g : p1 ∣ g :=
        (hcop_p.pow_right (n := 2)).dvd_of_dvd_mul_right ⟨Polynomial.C 2 * b0, by linear_combination -hrel⟩
      obtain ⟨c0, hc0_eq⟩ := hp1_dvd_g
      have hc0_ne : c0 ≠ 0 := fun h0 => hg_ne (by rw [hc0_eq, h0, mul_zero])
      have hb2_fac : Polynomial.C (2 : F) * b2 = c0 * p1 ^ 2 := by
        change Polynomial.C (2 : F) * b2 = g * p1 at hp1_eq
        rw [hp1_eq, hc0_eq]; ring
      have hb1_fac : b1 = c0 * p1 * p0 := by
        change b1 = g * p0 at hp0_eq
        rw [hp0_eq, hc0_eq]; ring
      have hb0_fac : Polynomial.C (2 : F) * b0 = c0 * p0 ^ 2 := by
        apply mul_left_cancel₀ hp1_ne
        calc p1 * (Polynomial.C 2 * b0) = Polynomial.C 2 * p1 * b0 := by ring
          _ = g * p0 ^ 2 := hrel
          _ = p1 * (c0 * p0 ^ 2) := by rw [hc0_eq]; ring
      let W_L := max p0.natDegree (p1.natDegree + k_cw)
      have hWL_bound : c0.natDegree + 2 * W_L + S3.card ≤ W1 := by
        have hd2 := hb2_deg hb2_0
        have h2deg : (Polynomial.C (2 : F) * b2).natDegree = b2.natDegree := by
          rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr h2) hb2_0, Polynomial.natDegree_C, zero_add]
        have hp1_bd : c0.natDegree + 2 * (p1.natDegree + k_cw) + S3.card ≤ W1 := by
          rw [← h2deg, hb2_fac, Polynomial.natDegree_mul hc0_ne (pow_ne_zero 2 hp1_ne),
            Polynomial.natDegree_pow] at hd2
          omega
        have hp0_bd : c0.natDegree + 2 * p0.natDegree + S3.card ≤ W1 := by
          by_cases hp0_0 : p0 = 0
          · rw [hp0_0, Polynomial.natDegree_zero]; omega
          · have hb0_ne : b0 ≠ 0 := fun h0 => mul_ne_zero hc0_ne (pow_ne_zero 2 hp0_0)
              (by rw [← hb0_fac, h0, mul_zero])
            have hd0 := hb0_deg hb0_ne
            have h0deg : (Polynomial.C (2 : F) * b0).natDegree = b0.natDegree := by
              rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr h2) hb0_ne, Polynomial.natDegree_C, zero_add]
            rw [← h0deg, hb0_fac, Polynomial.natDegree_mul hc0_ne (pow_ne_zero 2 hp0_0),
              Polynomial.natDegree_pow] at hd0
            omega
        dsimp only [W_L]; omega
      have h2k_le : 2 * k_cw + S3.card ≤ W1 := by
        have : k_cw ≤ W_L := le_trans (Nat.le_add_left _ _) (le_max_right _ _)
        omega
      refine ⟨h2k_le, ?_⟩
      -- Split `S3` into `S_L = {i ∈ S3 | p0(x_i) + r_i * p1(x_i) = 0}` and `S_c = S3 \ S_L`.
      let S_L := S3.filter fun i => p0.eval (nodeF i) + word i * p1.eval (nodeF i) = 0
      let S_c := S3.filter fun i => p0.eval (nodeF i) + word i * p1.eval (nodeF i) ≠ 0
      have hSc_deg : 2 * S_c.card ≤ c0.natDegree := by
        have hdvd_c0 : (∏ i ∈ S_c, (Polynomial.X - Polynomial.C (nodeF i)) ^ 2) ∣ c0 := by
          refine prod_X_sub_C_pow_dvd_gen hinj fun i hi => ?_
          have hfi := Finset.mem_filter.mp hi
          have hsq := (hmult2 i hfi.1).2
          have h2sq : (Polynomial.X - Polynomial.C (nodeF i)) ^ 2 ∣
              c0 * (p0 + Polynomial.C (word i) * p1) ^ 2 := by
            have heq : Polynomial.C (2 : F) * (b0 + Polynomial.C (word i) * b1 +
                Polynomial.C (word i ^ 2) * b2) = c0 * (p0 + Polynomial.C (word i) * p1) ^ 2 := by
              have hCr2 : Polynomial.C (word i ^ 2) = Polynomial.C (word i) ^ 2 := map_pow _ _ _
              rw [hCr2]
              calc Polynomial.C 2 * (b0 + Polynomial.C (word i) * b1 + Polynomial.C (word i) ^ 2 * b2)
                  = (Polynomial.C 2 * b0) + Polynomial.C 2 * Polynomial.C (word i) * b1 +
                    Polynomial.C (word i) ^ 2 * (Polynomial.C 2 * b2) := by ring
                _ = c0 * p0 ^ 2 + Polynomial.C 2 * Polynomial.C (word i) * (c0 * p1 * p0) +
                    Polynomial.C (word i) ^ 2 * (c0 * p1 ^ 2) := by rw [hb0_fac, hb1_fac, hb2_fac]
                _ = c0 * (p0 + Polynomial.C (word i) * p1) ^ 2 := by rw [show (Polynomial.C (2 : F) : Polynomial F) = 2 from map_ofNat Polynomial.C 2]; ring
            rw [← heq]; exact dvd_mul_of_dvd_right hsq _
          have hcop_lin : IsCoprime (Polynomial.X - Polynomial.C (nodeF i))
              (p0 + Polynomial.C (word i) * p1) :=
            (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr (by
              rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_add,
                Polynomial.eval_mul, Polynomial.eval_C]; exact hfi.2)
          exact (hcop_lin.pow (m := 2) (n := 2)).dvd_of_dvd_mul_right h2sq
        have hle := Polynomial.natDegree_le_of_dvd hdvd_c0 hc0_ne
        rw [natDegree_prod_X_sub_C_pow_gen, Finset.sum_const, smul_eq_mul] at hle
        omega
      obtain ⟨Γ_bad, hbad_sub, hbad_card, hSL_bound⟩ :=
        linear_Y_hit_bound hinj word hp1_ne (fun _ => le_max_left _ _) (le_max_right _ _) S_L
          (fun i hi => (Finset.mem_filter.mp hi).2) Γ cw hcw_inj hcw_deg
      refine ⟨Γ_bad, hbad_sub, hbad_card, fun γ hγ => ?_⟩
      have hhit_le : (S3.filter fun i => (cw γ).eval (nodeF i) = word i).card ≤
          S_c.card + (S_L.filter fun i => (cw γ).eval (nodeF i) = word i).card := by
        have hsub : (S3.filter fun i => (cw γ).eval (nodeF i) = word i) ⊆
            S_c ∪ (S_L.filter fun i => (cw γ).eval (nodeF i) = word i) := by
          intro i hi; have hfi := Finset.mem_filter.mp hi
          rw [Finset.mem_union]
          by_cases hL : p0.eval (nodeF i) + word i * p1.eval (nodeF i) = 0
          · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hfi.1, hL⟩, hfi.2⟩)
          · exact Or.inl (Finset.mem_filter.mpr ⟨hfi.1, hL⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hSL := hSL_bound γ hγ
      omega

/-- **Theorem F2 (`rb = 3`):** For `A_1 ≠ 0` with `deg_Y ≤ 2` and `W1 ≤ 2 * k_cw`,
`3 * |S3| ≤ 2 * k_cw` (`|S3| ≤ (2/3) * k_cw`). -/
theorem theorem_F2_rb3 {ι : Type*} [DecidableEq ι]
    (h2 : (2 : F) ≠ 0) {nodeF : ι → F} (hinj : Function.Injective nodeF) (word : ι → F)
    {k_cw W1 : ℕ} (hW1 : W1 ≤ 2 * k_cw)
    {A1 : Polynomial (Polynomial F)} (hA1 : A1 ≠ 0) (hdeg : A1.natDegree ≤ 2)
    (hwt : BivWeightLE k_cw W1 A1)
    (S3 : Finset ι) (hS3 : ∀ i ∈ S3, ∀ u v, u + v < 3 → hasseXYEval u v (nodeF i) (word i) A1 = 0) :
    3 * S3.card ≤ 2 * k_cw := by
  have hd := degY_le_two_mult3_dichotomy h2 hinj word hA1 hdeg hwt S3 hS3
    (∅ : Finset Unit) (fun _ => 0) (by simp) (by simp)
  rcases hd with h1 | h2' | ⟨h3, _⟩ <;> omega

/-- **Theorem F2 (`rb = 4`):** For `A_1 ≠ 0` with `deg_Y ≤ 3` and `W1 ≤ 3 * k_cw`,
EITHER `S4 = ∅` (when `Hasse_Y^3(A_1) ≠ 0`), OR `S3.card ≤ k_cw` (when `Hasse_Y^3(A_1) = 0`). -/
theorem theorem_F2_rb4 {ι : Type*} [DecidableEq ι]
    (h2 : (2 : F) ≠ 0) {nodeF : ι → F} (hinj : Function.Injective nodeF) (word : ι → F)
    {k_cw W1 : ℕ} (hW1 : W1 ≤ 3 * k_cw)
    {A1 : Polynomial (Polynomial F)} (hA1 : A1 ≠ 0) (hdeg : A1.natDegree ≤ 3)
    (hwt : BivWeightLE k_cw W1 A1)
    (S3 S4 : Finset ι)
    (hS3 : ∀ i ∈ S3, ∀ u v, u + v < 3 → hasseXYEval u v (nodeF i) (word i) A1 = 0)
    (hS4 : ∀ i ∈ S4, hasseXYEval 0 3 (nodeF i) (word i) A1 = 0) :
    S4 = ∅ ∨ S3.card ≤ k_cw := by
  by_cases h3 : A1.coeff 3 ≠ 0
  · left
    have hdeg3 : (A1.coeff 3).natDegree = 0 := by have := hwt 3 h3; omega
    have hC3 : A1.coeff 3 = Polynomial.C ((A1.coeff 3).coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero hdeg3
    have hc0_ne : (A1.coeff 3).coeff 0 ≠ 0 := fun h0 => h3 (by rw [hC3, h0, map_zero])
    have hh3 : Polynomial.hasseDeriv 3 A1 = Polynomial.C (A1.coeff 3) := by
      apply Polynomial.ext; intro n; rw [Polynomial.hasseDeriv_coeff]
      rcases (by omega : n = 0 ∨ 1 ≤ n) with rfl | hn
      · simp
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero,
          Polynomial.coeff_C, ite_eq_right (by omega)]
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    have hz := hS4 i hi
    rw [hasseXYEval_zero_u, hh3, Polynomial.eval_C, hC3, Polynomial.eval_C] at hz
    exact hc0_ne hz
  · right; push Not at h3
    have hdeg2 : A1.natDegree ≤ 2 := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
      rcases (by omega : j = 3 ∨ 4 ≤ j) with rfl | hj4
      · exact h3
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hd := degY_le_two_mult3_dichotomy h2 hinj word hA1 hdeg2 hwt S3 hS3
      (∅ : Finset Unit) (fun _ => 0) (by simp) (by simp)
    rcases hd with h1 | h2' | ⟨h3', _⟩ <;> omega

/-- **Theorem F2 (`rb = 5`):** For `A_1 ≠ 0` with `deg_Y ≤ 4` and `W1 ≤ 4 * k_cw` (`(2 : F) ≠ 0`),
one of three exact bounds holds:
1. (Case 1, `Hasse_Y^3(A_1) ≠ 0`): `∃ Γ_bad ⊆ Γ, |Γ_bad| ≤ 1 ∧ ∀ γ ∈ Γ \ Γ_bad, |hit γ ∩ S4| ≤ k_cw`
2. (Case 2a): `2 * S3.card ≤ 3 * k_cw`
3. (Case 2b): `∃ Γ_bad ⊆ Γ, |Γ_bad| ≤ 1 ∧ ∀ γ ∈ Γ \ Γ_bad, 2 * |hit γ ∩ S3| + |S3| ≤ 4 * k_cw`. -/
theorem theorem_F2_rb5 {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (h2 : (2 : F) ≠ 0) {nodeF : ι → F} (hinj : Function.Injective nodeF) (word : ι → F)
    {k_cw W1 : ℕ} (hW1 : W1 ≤ 4 * k_cw)
    {A1 : Polynomial (Polynomial F)} (hA1 : A1 ≠ 0) (hdeg : A1.natDegree ≤ 4)
    (hwt : BivWeightLE k_cw W1 A1)
    (S3 S4 : Finset ι)
    (hS3 : ∀ i ∈ S3, ∀ u v, u + v < 3 → hasseXYEval u v (nodeF i) (word i) A1 = 0)
    (hS4 : ∀ i ∈ S4, hasseXYEval 0 3 (nodeF i) (word i) A1 = 0)
    (Γ : Finset α) (cw : α → Polynomial F)
    (hcw_inj : ∀ γ₁ ∈ Γ, ∀ γ₂ ∈ Γ, cw γ₁ = cw γ₂ → γ₁ = γ₂)
    (hcw_deg : ∀ γ ∈ Γ, (cw γ).natDegree ≤ k_cw) :
    (∃ Γ_bad ⊆ Γ, Γ_bad.card ≤ 1 ∧
      ∀ γ ∈ Γ \ Γ_bad, (S4.filter fun i => (cw γ).eval (nodeF i) = word i).card ≤ k_cw) ∨
    (2 * S3.card ≤ 3 * k_cw) ∨
    (∃ Γ_bad ⊆ Γ, Γ_bad.card ≤ 1 ∧
      ∀ γ ∈ Γ \ Γ_bad, 2 * (S3.filter fun i => (cw γ).eval (nodeF i) = word i).card + S3.card ≤ 4 * k_cw) := by
  have hh3_eq : Polynomial.hasseDeriv 3 A1 =
      Polynomial.C (A1.coeff 3) + Polynomial.C (Polynomial.C (4 : F) * A1.coeff 4) * Polynomial.X := by
    apply Polynomial.ext; intro n; rw [Polynomial.hasseDeriv_coeff]
    rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | hn
    · simp [Polynomial.coeff_X]
    · simp only [show 1 + 3 = 4 by rfl, show (4 : ℕ).choose 3 = 4 by decide,
        Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_mul_X, ite_eq_right one_ne_zero,
        zero_add, map_ofNat, Nat.cast_ofNat, if_true]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
      cases n with
      | zero => omega
      | succ m =>
        rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_mul_X,
          ite_eq_right (Nat.succ_ne_zero m), zero_add, Polynomial.coeff_C, ite_eq_right (by omega)]
  by_cases h4 : A1.coeff 4 ≠ 0
  · -- Case 1a: `deg_Y(Hasse_Y^3 A_1) = 1` -> `linear_Y_hit_bound`!
    left
    have h4F : (4 : F) ≠ 0 := by
      have : (4 : F) = (2 : F) * (2 : F) := by norm_num
      rw [this]; exact mul_ne_zero h2 h2
    let p₀ := A1.coeff 3
    let p₁ := Polynomial.C (4 : F) * A1.coeff 4
    have hp1_ne : p₁ ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr h4F) h4
    have hp0_deg : p₀ ≠ 0 → p₀.natDegree ≤ k_cw := fun h => by
      dsimp only [p₀]; have := hwt 3 h; omega
    have hp1_deg : p₁.natDegree + k_cw ≤ k_cw := by
      have := hwt 4 h4
      have hd : p₁.natDegree = (A1.coeff 4).natDegree := by
        rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr h4F) h4, Polynomial.natDegree_C, zero_add]
      omega
    have hS4_lin : ∀ i ∈ S4, p₀.eval (nodeF i) + word i * p₁.eval (nodeF i) = 0 := by
      intro i hi
      have hz := hS4 i hi
      rw [hasseXYEval_zero_u, hh3_eq, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C] at hz
      linear_combination hz
    exact linear_Y_hit_bound hinj word hp1_ne hp0_deg hp1_deg S4 hS4_lin Γ cw hcw_inj hcw_deg
  · push Not at h4
    by_cases h3 : A1.coeff 3 ≠ 0
    · -- Case 1b: `Hasse_Y^3 A_1 = A_1.coeff 3 ≠ 0`, univariate of `deg ≤ k_cw` -> `|S4| ≤ k_cw`!
      left
      refine ⟨∅, Finset.empty_subset _, by simp, fun γ _ => ?_⟩
      have hdeg3 : (A1.coeff 3).natDegree ≤ k_cw := by have := hwt 3 h3; omega
      have hsub : (S4.image nodeF) ⊆ (A1.coeff 3).roots.toFinset := by
        intro x hx; rw [Finset.mem_image] at hx; obtain ⟨i, hi, rfl⟩ := hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots h3, Polynomial.IsRoot.def]
        have hz := hS4 i hi
        rw [hasseXYEval_zero_u, hh3_eq, h4, mul_zero, map_zero, zero_mul, add_zero, Polynomial.eval_C] at hz
        exact hz
      have hS4_le : S4.card ≤ k_cw := by
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hinj] at hc
        exact hc.trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hdeg3))
      exact (Finset.card_filter_le _ _).trans hS4_le
    · -- Case 2: `A_1.coeff 3 = A_1.coeff 4 = 0`, so `deg_Y(A_1) ≤ 2` -> `degY_le_two_mult3_dichotomy`!
      push Not at h3
      have hdeg2 : A1.natDegree ≤ 2 := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
        rcases (by omega : j = 3 ∨ j = 4 ∨ 5 ≤ j) with rfl | rfl | hj5
        · exact h3
        · exact h4
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hd := degY_le_two_mult3_dichotomy h2 hinj word hA1 hdeg2 hwt S3 hS3 Γ cw hcw_inj hcw_deg
      rcases hd with h1 | h2' | ⟨_, Γ_bad, hsub, hcard, hbd⟩
      · right; left; omega
      · right; left; omega
      · right; right
        exact ⟨Γ_bad, hsub, hcard, fun γ hγ => (hbd γ hγ).trans hW1⟩

end TheoremF2

end

end Koala7065.QuadModR

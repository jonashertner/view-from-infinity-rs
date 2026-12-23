import ProximityPrize.SubmissionLower.QuadModRWrappers7065
import ProximityPrize.SubmissionLower.GraphSurface2InA4_7065

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 24000
set_option maxSynthPendingDepth 16

/-!
# Order-3 `0-pole` Static Extraction (`QuadZeroPole7065.lean`)

Zero-`along3` static extraction engine for `V(R)` (`A_0 = A_1 = 0`, `Lpole = 0`), combining
`QuadModRWrappers7065` (`rank3UBD3`, `twoVarBlockLB_diagD_L`, spatial chain rules) with
`GraphSurface2InA4_7065` (`graph_surface2_in_A4_bound`):

1. **Section 1 (Unconditional `quadSpace` Dimensions & `0-pole` Codimension Bounds):**
   - `finrank_quadSpace_exact_all`: exact `finrank` of `quadSpace k W B J C D` for ALL `W : ℕ`
     (zero `k * B ≤ W` precondition).
   - `finrank_quadSpace_ge_linear` and `finrank_quadSpace_lipschitz` / `finrank_quadSpace_le_add_card`.
   - `physicalJet3`, `modRPhysicalJet3`, `physicalJet3_codim_le_D3`, and
     `modRPhysicalJet3_codim_le_D3` (supporting any inner sub-box `(B_in, J_in, C_in, D_in)`
     satisfying `hWsub`).
2. **Section 2 (`0-pole` Donor Existence & Vanishing Lemmas):**
   - `exists_zero_pole_ordinary_D3` (handles BOTH `R` inside the box AND `R` exceeding the box
     with `subDim = 0`) and `exists_zero_pole_modR_D3`.
   - `evalAt3_zero_of_physicalJet3` and `evalAt3_zero_of_modRPhysicalJet3`.
   - Pole-free chain rule `sum_c_chain_le_zero_pole_X` and `sum_c_chain_le_zero_pole`.
3. **Section 3 (`jetPolys3ToPoly5s` Bridge, Multivariate Gauss's Lemma, & Primitive Extraction):**
   - `jetPolys3ToPoly5s : JetPolys3 L →+* Poly5s`, `isZFree5_jetPolys3ToPoly5s`,
     `hasCap5_jetPolys3ToPoly5s`, `trueWeightLT5_jetPolys3ToPoly5s`,
     `eval_polyJetPoint5_jetPolys3ToPoly5s`.
   - `IsPrimitiveJet3`, `jetPolys3ToPoly5s_not_dvd_of_primitive`, and
     `exists_primitive_jetPolys3_of_trueWeightLT5`.
4. **Section 4 (Master `0-pole` Cardinality Bounds):**
   - `zero_pole_ordinary_card_le`: unweighted `|Γ ∩ V(R)| ≤ total5 P_R P_0 k` via ordinary `0-pole`.
   - `zero_pole_johnson_dual_card_le`: single-threshold `W_use` `mod-R` `0-pole` + Johnson dual
     subset contradiction proving `|Γ ∩ V(R)| ≤ total5 P_R P_RW k + total5 P_R P_0 k + N_cut`.
-/

namespace Koala7065.QuadZeroPole

noncomputable section

open Polynomial MvPolynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (nodeL)
open Koala6971.Order2 (hasse2 hasse2_natDegree_le)
open Koala7000.IsolatedJet22J (p7000 BaseField)
open Koala7000.StaticDiff (n7000 b7000)
open Koala7065.QuadJetBase (Poly4_0 Poly5s Cap5 Support5Cap HasCap5 Chamber5 unitCap5
  emb45 polyJetPoint5 staticJetPoint5 IsZFree5 isZFree5_of_hasCap5 hasse3)
open Koala7065.Bezout5Cap (MV4)
open Koala7065.QuadNodeRank (JetPolys3 quadGrade quadJetOrder QuadBox contactWeight
  quadCard quadSumQ quadSumV quadBoxFinset mem_quadBoxFinset_iff quadBoxFinset_moments
  quadBoxSubmodule coeff3 mono3 supp3 mem_supp3_iff coeff3_zero coeff3_add coeff3_smul
  coeff3_sum coeff3_mono3 jetPolys3_as_sum jetPolys3_ext recenter3_mem_quadBoxSubmodule
  quadShift quadShift_apply quadShift_injective contactIdeal evalAt3 evalAt3_contact
  contactVal mem_contactIdeal_iff_contactVal quadSpace quadSpace_le_quadBoxSubmodule
  mem_quadSpace_iff_caps degQ degV degC degD trueWt box_inter_ideal_eq quadTrunc
  coeff3_quadTrunc ker_quadTrunc modRMap quotient_rank_le totalBlockImage
  finite_totalBlockImage quadTrunc_pureQuadShift_mem_totalBlockImage)
open Koala7065.QuadSource (hasse3_natDegree_le)
open Koala7065.QuadModRBlock (rank3LB)
open Koala7065.QuadModRVand (TwoVarBlockLB quadLocalRank_ge_rank3LB)
open Koala7065.QuadModRDiag (twoVarDiagDLB twoVarBlockLB_diagD_L)
open Koala7065.QuadModRUB (rank3UBD3 quadLocalRank_le_rank3UBD3)
open Koala7065.QuadModR (trueWt_nonneg_of_three_le prod_X_sub_C_pow_dvd_gen
  natDegree_prod_X_sub_C_pow_gen johnson_linear_quad_bound)
open Koala7065.QuadModRWrappers (finrank_totalBlockImage_le_rank3UBD3
  pderiv_spatial_iter_mem_contactIdeal natDegree_evalAt3_pderiv_le)
open Koala7065.GraphSurface2InA4 (TrueWeightLT5 embedL5 total5 graph_surface2_in_A4_bound)
open scoped Polynomial BigOperators Classical

/-! ### Section 1: Unconditional `quadSpace` Dimensions & `0-pole` Codimension Bounds -/

section QuadZeroPoleSpace

private def quadSpacePairsAll (k W B J C D : ℕ) : Finset ((Fin 4 →₀ ℕ) × ℕ) :=
  (quadBoxFinset B J C D).biUnion fun e =>
    (Finset.range (W + quadJetOrder e + 1 - k * quadGrade e)).image fun a => (e, a)

private lemma mem_quadSpacePairsAll_iff {k W B J C D : ℕ} {e : Fin 4 →₀ ℕ} {a : ℕ} :
    (e, a) ∈ quadSpacePairsAll k W B J C D ↔
      QuadBox B J C D e ∧ a + k * quadGrade e ≤ W + quadJetOrder e := by
  unfold quadSpacePairsAll
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range, mem_quadBoxFinset_iff]
  constructor
  · rintro ⟨e', he', a', ha', hEq⟩
    cases hEq
    exact ⟨he', by omega⟩
  · rintro ⟨he, hle⟩
    exact ⟨e, he, a, by omega, rfl⟩

/-- **Unconditional Exact Dimension of `quadSpace k W B J C D` (`finrank_quadSpace_exact_all`):**
Holds for ALL `k W B J C D : ℕ` with ZERO `k * B ≤ W` precondition! -/
theorem finrank_quadSpace_exact_all {F : Type*} [Field F] (k W B J C D : ℕ) :
    Module.Finite F (quadSpace (F := F) k W B J C D) ∧
    Module.finrank F (quadSpace (F := F) k W B J C D) =
      ∑ e ∈ quadBoxFinset B J C D, (W + quadJetOrder e + 1 - k * quadGrade e) := by
  let S := quadSpacePairsAll k W B J C D
  let v : S → JetPolys3 F := fun p => mono3 p.1.1 p.1.2 (1 : F)
  have hv_mem : ∀ p : S, v p ∈ quadSpace (F := F) k W B J C D := by
    intro ⟨⟨e, a⟩, hp⟩
    rw [mem_quadSpacePairsAll_iff] at hp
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
    have hcoeff := congrArg (fun P₀ => coeff3 P₀ i.1.1 i.1.2) hc
    rw [coeff3_zero, coeff3_sum, Finset.sum_eq_single i] at hcoeff
    · simpa [v, coeff3_smul, coeff3_mono3] using hcoeff
    · intro j _ hne
      rw [coeff3_smul, coeff3_mono3]
      split_ifs with h
      · exfalso; exact hne (Subtype.ext (Prod.ext h.1 h.2))
      · simp
    · intro hnot; exact (hnot (Finset.mem_univ i)).elim
  have hspan : Submodule.span F (Set.range v) = quadSpace (F := F) k W B J C D := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨p, rfl⟩; exact hv_mem p
    · intro P hP
      rw [jetPolys3_as_sum P]
      apply Submodule.sum_mem
      intro ea hea
      have hnz : coeff3 P ea.1 ea.2 ≠ 0 := mem_supp3_iff.mp hea
      have hpair : ea ∈ S := mem_quadSpacePairsAll_iff.mpr ⟨hP.1 ea.1 ea.2 hnz, hP.2 ea.1 ea.2 hnz⟩
      have hsmul : mono3 ea.1 ea.2 (coeff3 P ea.1 ea.2) = coeff3 P ea.1 ea.2 • v ⟨ea, hpair⟩ := by
        apply jetPolys3_ext; intro e' a'
        rw [coeff3_smul, coeff3_mono3, coeff3_mono3]; split_ifs <;> simp
      rw [hsmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨ea, hpair⟩, rfl⟩)
  have hfin : Module.Finite F (quadSpace (F := F) k W B J C D) := by
    rw [← hspan]; exact Module.Finite.span_of_finite F (Set.finite_range v)
  have hcard_S : S.card = ∑ e ∈ quadBoxFinset B J C D, (W + quadJetOrder e + 1 - k * quadGrade e) := by
    unfold S quadSpacePairsAll
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.card_image_of_injective _ (fun a₁ a₂ h => congrArg Prod.snd h), Finset.card_range]
    · intro e₁ _ e₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rw [Finset.mem_image] at hx₁ hx₂
      obtain ⟨_, _, rfl⟩ := hx₁
      obtain ⟨_, _, hEq⟩ := hx₂
      exact hne (congrArg Prod.fst hEq).symm
  refine ⟨hfin, ?_⟩
  rw [← hspan, finrank_span_eq_card hv_li, Fintype.card_coe, hcard_S]

/-- **Universal Linear Lower Bound on `finrank (quadSpace k W B J C D)` (`finrank_quadSpace_ge_linear`):**
Valid for ALL `k W B J C D : ℕ` without any `k * B ≤ W` precondition! -/
theorem finrank_quadSpace_ge_linear {F : Type*} [Field F] (k W B J C D : ℕ) :
    ((W + 1 : ℤ) * quadCard B J C D - (k : ℤ) * quadSumQ B J C D + quadSumV B J C D) ≤
      (Module.finrank F (quadSpace (F := F) k W B J C D) : ℤ) := by
  rw [(finrank_quadSpace_exact_all (F := F) k W B J C D).2]
  obtain ⟨hcard, hsumQ, hsumV⟩ := quadBoxFinset_moments B J C D
  have hterm : ∀ e ∈ quadBoxFinset B J C D,
      (W + 1 : ℤ) - (k : ℤ) * (quadGrade e : ℤ) + (quadJetOrder e : ℤ) ≤
        ((W + quadJetOrder e + 1 - k * quadGrade e : ℕ) : ℤ) := fun e _ => by
    by_cases hle : k * quadGrade e ≤ W + quadJetOrder e + 1
    · rw [Int.ofNat_sub hle]; push_cast; omega
    · have : W + quadJetOrder e + 1 - k * quadGrade e = 0 := by omega
      rw [this, Nat.cast_zero]; omega
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, ← Nat.cast_sum, ← Nat.cast_sum, hcard, hsumQ, hsumV] at hsum
  have hcast : ((∑ e ∈ quadBoxFinset B J C D, (W + quadJetOrder e + 1 - k * quadGrade e) : ℕ) : ℤ) =
      ∑ e ∈ quadBoxFinset B J C D, ((W + quadJetOrder e + 1 - k * quadGrade e : ℕ) : ℤ) := by
    push_cast; rfl
  rw [hcast]; linarith

/-- **Exact Lipschitz Upper Bound on `finrank (quadSpace k W B J C D)` (`finrank_quadSpace_lipschitz`):**
Counts only active monomials with `k * quadGrade e ≤ W + quadJetOrder e`. -/
theorem finrank_quadSpace_lipschitz {F : Type*} [Field F] (k B J C D : ℕ) {W₀ W : ℕ}
    (hW : W₀ ≤ W) :
    Module.finrank F (quadSpace (F := F) k W B J C D) ≤
      Module.finrank F (quadSpace (F := F) k W₀ B J C D) +
        ((quadBoxFinset B J C D).filter fun e => k * quadGrade e ≤ W + quadJetOrder e).card *
          (W - W₀) := by
  rw [(finrank_quadSpace_exact_all (F := F) k W B J C D).2,
    (finrank_quadSpace_exact_all (F := F) k W₀ B J C D).2]
  have hterm : ∀ e ∈ quadBoxFinset B J C D,
      (W + quadJetOrder e + 1 - k * quadGrade e) ≤
        (W₀ + quadJetOrder e + 1 - k * quadGrade e) +
          (if k * quadGrade e ≤ W + quadJetOrder e then W - W₀ else 0) := fun e _ => by
    split_ifs <;> omega
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, smul_eq_mul] at hsum
  exact hsum

/-- Global Lipschitz upper bound using `quadCard B J C D`. -/
theorem finrank_quadSpace_le_add_card {F : Type*} [Field F] (k B J C D : ℕ) {W₀ W : ℕ}
    (hW : W₀ ≤ W) :
    Module.finrank F (quadSpace (F := F) k W B J C D) ≤
      Module.finrank F (quadSpace (F := F) k W₀ B J C D) + quadCard B J C D * (W - W₀) := by
  refine (finrank_quadSpace_lipschitz (F := F) k B J C D hW).trans ?_
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  rw [← (quadBoxFinset_moments B J C D).1]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- Zero-pole ordinary physical contact subspace directly inside `JetPolys3 L`. -/
def physicalJet3 (word : I → L) (m : I → ℕ) : Submodule L (JetPolys3 L) where
  carrier := {Q | ∀ i : I, quadShift (nodeL i) (word i) Q ∈ contactIdeal (m i)}
  zero_mem' := fun _ => by simp
  add_mem' := fun {P Q} hP hQ i => by rw [map_add]; exact Submodule.add_mem _ (hP i) (hQ i)
  smul_mem' := fun c {P} hP i => by rw [map_smul, Algebra.smul_def]; exact Ideal.mul_mem_left _ _ (hP i)

/-- Zero-pole `mod-R` physical contact subspace directly inside `JetPolys3 L`. -/
def modRPhysicalJet3 (word : I → L) (R : JetPolys3 L) (m : I → ℕ) : Submodule L (JetPolys3 L) where
  carrier := {Q | ∀ i : I, quadShift (nodeL i) (word i) Q ∈
    contactIdeal (m i) ⊔ Ideal.span {quadShift (nodeL i) (word i) R}}
  zero_mem' := fun _ => by simp
  add_mem' := fun {P Q} hP hQ i => by rw [map_add]; exact Submodule.add_mem _ (hP i) (hQ i)
  smul_mem' := fun c {P} hP i => by rw [map_smul, Algebra.smul_def]; exact Ideal.mul_mem_left _ _ (hP i)

/-- **Ordinary `0-pole` Codimension Bound (`physicalJet3_codim_le_D3`):**
Uses `rank3UBD3` directly on `quadSpace k W B J C D` (zero `Source3` overhead). -/
theorem physicalJet3_codim_le_D3 (word : I → L) (m : I → ℕ) (k W B J C D : ℕ) :
    Module.finrank L (quadSpace (F := L) k W B J C D) ≤
      Module.finrank L ((quadSpace (F := L) k W B J C D ⊓ physicalJet3 word m : Submodule L (JetPolys3 L))) +
        ∑ i : I, rank3UBD3 (m i) B J C D := by
  let V := quadSpace (F := L) k W B J C D
  have : Module.Finite L V := (finrank_quadSpace_exact_all (F := L) k W B J C D).1
  have (i : I) : Module.Finite L (totalBlockImage (F := L) (m i) B J C D) :=
    finite_totalBlockImage (m i) B J C D
  let φ (i : I) : V →ₗ[L] totalBlockImage (F := L) (m i) B J C D :=
    { toFun := fun Q =>
        ⟨quadTrunc (m i) (quadShift (nodeL i) (word i) Q.1), by
          rw [quadShift_apply]
          exact quadTrunc_pureQuadShift_mem_totalBlockImage (m := m i)
            (recenter3_mem_quadBoxSubmodule (nodeL i) (word i) (quadSpace_le_quadBoxSubmodule k W B J C D Q.2))⟩
      map_add' := fun P Q => by apply Subtype.ext; simp [map_add]
      map_smul' := fun c P => by apply Subtype.ext; simp [map_smul] }
  let Φ : V →ₗ[L] (∀ i : I, totalBlockImage (F := L) (m i) B J C D) := LinearMap.pi φ
  have hker_le : Module.finrank L (LinearMap.ker Φ) ≤
      Module.finrank L ((V ⊓ physicalJet3 word m : Submodule L (JetPolys3 L))) := by
    let incl : LinearMap.ker Φ →ₗ[L] ((V ⊓ physicalJet3 word m : Submodule L (JetPolys3 L))) :=
      { toFun := fun x => ⟨x.1.1, x.1.2, fun i => by
          have h0 := congrArg Subtype.val (congrFun (LinearMap.mem_ker.mp x.2) i)
          have hker : quadShift (nodeL i) (word i) x.1.1 ∈ LinearMap.ker (quadTrunc (F := L) (m i)) :=
            LinearMap.mem_ker.mpr h0
          rwa [ker_quadTrunc] at hker⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective incl := fun a b h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : ↥(V ⊓ physicalJet3 word m : Submodule L (JetPolys3 L)) => z.1) h))
    have : Module.Finite L ((V ⊓ physicalJet3 word m : Submodule L (JetPolys3 L))) :=
      Module.Finite.of_injective (Submodule.inclusion inf_le_left) (Submodule.inclusion_injective inf_le_left)
    exact LinearMap.finrank_le_finrank_of_injective hinj
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  have hrng : Module.finrank L (LinearMap.range Φ) ≤ ∑ i : I, rank3UBD3 (m i) B J C D := by
    calc Module.finrank L (LinearMap.range Φ)
        ≤ Module.finrank L (∀ i : I, totalBlockImage (F := L) (m i) B J C D) :=
          Submodule.finrank_le _
      _ = ∑ i : I, Module.finrank L (totalBlockImage (F := L) (m i) B J C D) :=
          Module.finrank_pi_fintype L
      _ ≤ ∑ i : I, rank3UBD3 (m i) B J C D :=
          Finset.sum_le_sum fun i _ => finrank_totalBlockImage_le_rank3UBD3 (m i) B J C D
  dsimp only [V] at hrn hker_le
  omega

/-- **Inner-Sub-Box `mod-R` `0-pole` Codimension Bound (`modRPhysicalJet3_codim_le_D3`):**
Supports ANY inner sub-box `(B_in, J_in, C_in, D_in)` with `degQ R + B_in ≤ B`, ..., `degD R + D_in ≤ D`
and literal `hWsub : k * B_in + (m i - o_i) ≤ W - (trueWt k R).toNat`! -/
theorem modRPhysicalJet3_codim_le_D3 {pCap : ℕ} {lb2 : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ}
    (hlb2 : TwoVarBlockLB L pCap lb2) (word : I → L) {R : JetPolys3 L} (hR : R ≠ 0)
    (m : I → ℕ) (k W B J C D B_in J_in C_in D_in : ℕ)
    (hk : 3 ≤ k)
    (hB : degQ R hR + B_in ≤ B) (hJ : degV R hR + J_in ≤ J)
    (hC : degC R hR + C_in ≤ C) (hD : degD R hR + D_in ≤ D)
    (hWR : trueWt k R hR ≤ (W : ℤ))
    (hBp : B_in + 1 ≤ pCap) (hJp : J_in + 1 ≤ pCap)
    (hWsub : ∀ i : I, k * B_in + (m i - contactVal (quadShift (nodeL i) (word i) R)) ≤
      W - (trueWt k R hR).toNat) :
    Module.finrank L (quadSpace (F := L) k W B J C D) ≤
      Module.finrank L ((quadSpace (F := L) k W B J C D ⊓ modRPhysicalJet3 word R m :
        Submodule L (JetPolys3 L))) +
      ∑ i : I, (rank3UBD3 (m i) B J C D -
        rank3LB lb2 (m i - contactVal (quadShift (nodeL i) (word i) R)) B_in J_in C_in D_in) := by
  let V := quadSpace (F := L) k W B J C D
  let V_in := quadSpace (F := L) k (W - (trueWt k R hR).toNat) B_in J_in C_in D_in
  have : Module.Finite L V := (finrank_quadSpace_exact_all (F := L) k W B J C D).1
  have hWR0 := trueWt_nonneg_of_three_le hk hR
  have hR_sub : ∀ H ∈ V_in, R * H ∈ V := fun H hH => by
    by_cases hH0 : H = 0
    · subst hH0; simp
    · rw [mem_quadSpace_iff_caps hH0] at hH
      rw [mem_quadSpace_iff_caps (mul_ne_zero hR hH0), QuadNodeRank.degQ_mul hR hH0,
        QuadNodeRank.degV_mul hR hH0, QuadNodeRank.degC_mul hR hH0,
        QuadNodeRank.degD_mul hR hH0, QuadNodeRank.trueWt_mul k hR hH0]
      exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  let Rng (i : I) := LinearMap.range ((modRMap (nodeL i) (word i) R (m i)).domRestrict V)
  have (i : I) : Module.Finite L (Rng i) := Module.Finite.range _
  have hRng_le (i : I) : Module.finrank L (Rng i) ≤
      rank3UBD3 (m i) B J C D -
        rank3LB lb2 (m i - contactVal (quadShift (nodeL i) (word i) R)) B_in J_in C_in D_in := by
    have hq := quotient_rank_le (nodeL i) (word i) hR (m i) V V_in hR_sub
    have hub := quadLocalRank_le_rank3UBD3 (m := m i) (nodeL i) (word i) V
      (quadSpace_le_quadBoxSubmodule k W B J C D)
    have hlb := quadLocalRank_ge_rank3LB (C := C_in) (D := D_in)
      hlb2 (nodeL i) (word i) (hWsub i) hBp hJp
    change Module.finrank L (Rng i) + _ ≤ _ at hq
    change _ ≤ Module.finrank L
      ((quadTrunc (m i - contactVal (quadShift (nodeL i) (word i) R)) ∘ₗ
        (quadShift (nodeL i) (word i)).toLinearMap).domRestrict V_in).range at hlb
    omega
  let φ (i : I) : V →ₗ[L] Rng i :=
    { toFun := fun Q => ⟨modRMap (nodeL i) (word i) R (m i) Q.1, ⟨Q, rfl⟩⟩
      map_add' := fun _ _ => by apply Subtype.ext; simp [map_add]
      map_smul' := fun _ _ => by apply Subtype.ext; simp [map_smul] }
  let Φ : V →ₗ[L] (∀ i : I, Rng i) := LinearMap.pi φ
  have hker_le : Module.finrank L (LinearMap.ker Φ) ≤
      Module.finrank L ((V ⊓ modRPhysicalJet3 word R m : Submodule L (JetPolys3 L))) := by
    let incl : LinearMap.ker Φ →ₗ[L] ((V ⊓ modRPhysicalJet3 word R m : Submodule L (JetPolys3 L))) :=
      { toFun := fun x => ⟨x.1.1, x.1.2, fun i => by
          have h0 := congrArg Subtype.val (congrFun (LinearMap.mem_ker.mp x.2) i)
          exact (Submodule.Quotient.mk_eq_zero _).mp h0⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective incl := fun a b h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : ↥(V ⊓ modRPhysicalJet3 word R m : Submodule L (JetPolys3 L)) => z.1) h))
    have : Module.Finite L ((V ⊓ modRPhysicalJet3 word R m : Submodule L (JetPolys3 L))) :=
      Module.Finite.of_injective (Submodule.inclusion inf_le_left) (Submodule.inclusion_injective inf_le_left)
    exact LinearMap.finrank_le_finrank_of_injective hinj
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  have hrng : Module.finrank L (LinearMap.range Φ) ≤
      ∑ i : I, (rank3UBD3 (m i) B J C D -
        rank3LB lb2 (m i - contactVal (quadShift (nodeL i) (word i) R)) B_in J_in C_in D_in) := by
    calc Module.finrank L (LinearMap.range Φ)
        ≤ Module.finrank L (∀ i : I, Rng i) := Submodule.finrank_le _
      _ = ∑ i : I, Module.finrank L (Rng i) := Module.finrank_pi_fintype L
      _ ≤ _ := Finset.sum_le_sum fun i _ => hRng_le i
  dsimp only [V] at hrn hker_le
  omega

end QuadZeroPoleSpace

/-! ### Section 2: `0-pole` Donor Existence, Vanishing, & Pole-Free Chain Rules -/

section QuadZeroPoleExistence

/-- Exact dimension of `quadSpace k W B J C D ∩ ⟨R⟩` (returns `0` whenever `R` exceeds the box or `W`). -/
def subBoxFinrank (k W B J C D : ℕ) {R : JetPolys3 L} (hR : R ≠ 0) : ℕ :=
  if degQ R hR ≤ B ∧ degV R hR ≤ J ∧ degC R hR ≤ C ∧ degD R hR ≤ D ∧ trueWt k R hR ≤ (W : ℤ) then
    Module.finrank L (quadSpace (F := L) k (W - (trueWt k R hR).toNat)
      (B - degQ R hR) (J - degV R hR) (C - degC R hR) (D - degD R hR))
  else 0

private lemma exists_not_dvd_in_subspace {k W B J C D : ℕ} (hk : 3 ≤ k)
    {R : JetPolys3 L} (hR : R ≠ 0) {Ksp : Submodule L (JetPolys3 L)}
    (hKle : Ksp ≤ quadSpace (F := L) k W B J C D)
    (hgt : subBoxFinrank k W B J C D hR < Module.finrank L Ksp) :
    ∃ Q ∈ Ksp, ¬ (R ∣ Q) := by
  have : Module.Finite L (quadSpace (F := L) k W B J C D) :=
    (finrank_quadSpace_exact_all (F := L) k W B J C D).1
  have : Module.Finite L Ksp :=
    Module.Finite.of_injective (Submodule.inclusion hKle) (Submodule.inclusion_injective hKle)
  have hWR0 := trueWt_nonneg_of_three_le hk hR
  by_cases hfits : degQ R hR ≤ B ∧ degV R hR ≤ J ∧ degC R hR ≤ C ∧ degD R hR ≤ D ∧ trueWt k R hR ≤ (W : ℤ)
  · have hsub_eq : subBoxFinrank k W B J C D hR =
        Module.finrank L (quadSpace (F := L) k (W - (trueWt k R hR).toNat)
          (B - degQ R hR) (J - degV R hR) (C - degC R hR) (D - degD R hR)) := by
      unfold subBoxFinrank; rw [if_pos hfits]
    rw [hsub_eq] at hgt
    let V_sub := quadSpace (F := L) k (W - (trueWt k R hR).toNat)
      (B - degQ R hR) (J - degV R hR) (C - degC R hR) (D - degD R hR)
    have : Module.Finite L V_sub := (finrank_quadSpace_exact_all (F := L) _ _ _ _ _ _).1
    let μ : V_sub →ₗ[L] JetPolys3 L :=
      { toFun := fun H => R * H.1
        map_add' := fun _ _ => mul_add R _ _
        map_smul' := fun c H => by simp [mul_smul_comm] }
    have hμ_inj : Function.Injective μ := fun H₁ H₂ h =>
      Subtype.ext (mul_left_cancel₀ hR h)
    have hrank : Module.finrank L (LinearMap.range μ) = Module.finrank L V_sub :=
      LinearMap.finrank_range_of_inj hμ_inj
    have hnot_le : ¬ (Ksp ≤ LinearMap.range μ) := fun hle => by
      have : Module.Finite L (LinearMap.range μ) := Module.Finite.range μ
      have hle_fr := Submodule.finrank_mono hle
      rw [hrank] at hle_fr
      exact (not_le_of_gt hgt) hle_fr
    rw [IsConcreteLE.not_le_iff_exists] at hnot_le
    obtain ⟨Q, hQK, hQnot⟩ := hnot_le
    refine ⟨Q, hQK, fun hdvd => hQnot ?_⟩
    obtain ⟨H, hH, rfl⟩ := (box_inter_ideal_eq hR hfits.1 hfits.2.1 hfits.2.2.1 hfits.2.2.2.1
      hWR0 hfits.2.2.2.2 Q).mp ⟨hKle hQK, hdvd⟩
    exact ⟨⟨H, hH⟩, rfl⟩
  · have hsub0 : subBoxFinrank k W B J C D hR = 0 := by unfold subBoxFinrank; rw [if_neg hfits]
    rw [hsub0] at hgt
    have hnt : Nontrivial Ksp := Module.nontrivial_of_finrank_pos hgt
    obtain ⟨⟨Q, hQK⟩, hQne⟩ := exists_ne (0 : Ksp)
    have hQ0 : Q ≠ 0 := fun h0 => hQne (Subtype.ext h0)
    refine ⟨Q, hQK, ?_⟩
    rintro ⟨H, rfl⟩
    have hH0 : H ≠ 0 := fun h0 => hQ0 (by rw [h0, mul_zero])
    have hQmem := (mem_quadSpace_iff_caps hQ0).mp (hKle hQK)
    rw [QuadNodeRank.degQ_mul hR hH0, QuadNodeRank.degV_mul hR hH0,
      QuadNodeRank.degC_mul hR hH0, QuadNodeRank.degD_mul hR hH0,
      QuadNodeRank.trueWt_mul k hR hH0] at hQmem
    have hWH0 := trueWt_nonneg_of_three_le hk hH0
    exact hfits ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- **Ordinary `0-pole` Static Donor Existence (`exists_zero_pole_ordinary_D3`):**
Works uniformly whether `R` fits inside `(W, B, J, C, D)` or exceeds it (`subBoxFinrank = 0`)! -/
theorem exists_zero_pole_ordinary_D3 (word : I → L) {R : JetPolys3 L} (hR : R ≠ 0)
    (m : I → ℕ) (k W B J C D : ℕ) (hk : 3 ≤ k)
    (hgt : subBoxFinrank k W B J C D hR + ∑ i : I, rank3UBD3 (m i) B J C D <
      Module.finrank L (quadSpace (F := L) k W B J C D)) :
    ∃ Q ∈ quadSpace (F := L) k W B J C D, ¬ (R ∣ Q) ∧ Q ∈ physicalJet3 word m := by
  have hcodim := physicalJet3_codim_le_D3 word m k W B J C D
  obtain ⟨Q, hQK, hndvd⟩ := exists_not_dvd_in_subspace hk hR
    (Ksp := quadSpace (F := L) k W B J C D ⊓ physicalJet3 word m) inf_le_left (by omega)
  exact ⟨Q, hQK.1, hndvd, hQK.2⟩

/-- **Inner-Sub-Box `mod-R` `0-pole` Static Donor Existence (`exists_zero_pole_modR_D3`):**
Produces a nonzero static `Q ∈ quadSpace k W B J C D` with `¬ (R ∣ Q)` and `Q ∈ modRPhysicalJet3 word R m`. -/
theorem exists_zero_pole_modR_D3 {pCap : ℕ} {lb2 : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ}
    (hlb2 : TwoVarBlockLB L pCap lb2) (word : I → L) {R : JetPolys3 L} (hR : R ≠ 0)
    (m : I → ℕ) (k W B J C D B_in J_in C_in D_in : ℕ) (hk : 3 ≤ k)
    (hB : degQ R hR + B_in ≤ B) (hJ : degV R hR + J_in ≤ J)
    (hC : degC R hR + C_in ≤ C) (hD : degD R hR + D_in ≤ D)
    (hWR : trueWt k R hR ≤ (W : ℤ))
    (hBp : B_in + 1 ≤ pCap) (hJp : J_in + 1 ≤ pCap)
    (hWsub : ∀ i : I, k * B_in + (m i - contactVal (quadShift (nodeL i) (word i) R)) ≤
      W - (trueWt k R hR).toNat)
    (hgt : subBoxFinrank k W B J C D hR +
        ∑ i : I, (rank3UBD3 (m i) B J C D -
          rank3LB lb2 (m i - contactVal (quadShift (nodeL i) (word i) R)) B_in J_in C_in D_in) <
      Module.finrank L (quadSpace (F := L) k W B J C D)) :
    ∃ Q ∈ quadSpace (F := L) k W B J C D, ¬ (R ∣ Q) ∧ Q ∈ modRPhysicalJet3 word R m := by
  have hcodim := modRPhysicalJet3_codim_le_D3 hlb2 word hR m k W B J C D B_in J_in C_in D_in
    hk hB hJ hC hD hWR hBp hJp hWsub
  obtain ⟨Q, hQK, hndvd⟩ := exists_not_dvd_in_subspace hk hR
    (Ksp := quadSpace (F := L) k W B J C D ⊓ modRPhysicalJet3 word R m) inf_le_left (by omega)
  exact ⟨Q, hQK.1, hndvd, hQK.2⟩

/-- Exact univariate degree bound `(evalAt3 Q f).natDegree ≤ W` for `Q ∈ quadSpace k W B J C D`. -/
lemma natDegree_evalAt3_le_of_quadSpace {F : Type*} [Field F] {k W B J C D : ℕ}
    (hk : 3 ≤ k) {Q : JetPolys3 F} (hQ : Q ∈ quadSpace (F := F) k W B J C D)
    {f : Polynomial F} (hf : f.natDegree ≤ k) :
    (evalAt3 Q f).natDegree ≤ W := by
  have h1 : f.derivative.natDegree ≤ k - 1 := (Polynomial.natDegree_derivative_le (p := f)).trans (by omega)
  have h2 : (hasse2 f).natDegree ≤ k - 2 := (hasse2_natDegree_le f).trans (by omega)
  have h3 : (hasse3 f).natDegree ≤ k - 3 := (hasse3_natDegree_le f).trans (by omega)
  rw [evalAt3, Q.as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun e he => ?_
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
    (fun _ _ => pow_zero _), Fin.prod_univ_four]
  simp only [MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', RingHom.id_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_mul, map_pow]
  have hce_ne : Q.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
  set d0 := (Q.coeff e).natDegree
  have hld : coeff3 Q e d0 ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hce_ne
  have hwt := hQ.2 e d0 hld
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
  have hprod := Polynomial.natDegree_mul_le (p := Q.coeff e)
    (q := f ^ e 0 * f.derivative ^ e 1 * hasse2 f ^ e 2 * hasse3 f ^ e 3)
  change (Q.coeff e * (f ^ e 0 * f.derivative ^ e 1 * hasse2 f ^ e 2 * hasse3 f ^ e 3)).natDegree ≤ W
  omega

/-- Ordinary `0-pole` vanishing: `Q ∈ physicalJet3 word m` vanishes identically along `f` whenever
`W < ∑ i ∈ hits, m i`. -/
theorem evalAt3_zero_of_physicalJet3 {word : I → L} {m : I → ℕ} {k W B J C D : ℕ}
    (hk : 3 ≤ k) {Q : JetPolys3 L} (hQ : Q ∈ quadSpace (F := L) k W B J C D)
    (hphys : Q ∈ physicalJet3 word m) {f : Polynomial L} (hf : f.natDegree ≤ k)
    (hits : Finset I) (hhits : ∀ i ∈ hits, f.eval (nodeL i) = word i)
    (hsum : W < ∑ i ∈ hits, m i) :
    evalAt3 Q f = 0 := by
  by_contra hne
  have hnodeL_inj : Function.Injective nodeL := (algebraMap K L).injective.comp node.injective
  have hdvd : (∏ i ∈ hits, (Polynomial.X - Polynomial.C (nodeL i)) ^ (m i)) ∣ evalAt3 Q f :=
    prod_X_sub_C_pow_dvd_gen hnodeL_inj fun i hi => evalAt3_contact (hphys i) f (hhits i hi)
  have hdeg := (Polynomial.natDegree_le_of_dvd hdvd hne).trans (natDegree_evalAt3_le_of_quadSpace hk hQ hf)
  rw [natDegree_prod_X_sub_C_pow_gen] at hdeg
  omega

/-- `mod-R` `0-pole` vanishing: `Q ∈ modRPhysicalJet3 word R m` vanishes identically along any `f`
with `evalAt3 R f = 0` whenever `W < ∑ i ∈ hits, m i`. -/
theorem evalAt3_zero_of_modRPhysicalJet3 {word : I → L} {R : JetPolys3 L} {m : I → ℕ}
    {k W B J C D : ℕ} (hk : 3 ≤ k) {Q : JetPolys3 L} (hQ : Q ∈ quadSpace (F := L) k W B J C D)
    (hmodR : Q ∈ modRPhysicalJet3 word R m) {f : Polynomial L} (hf : f.natDegree ≤ k)
    (hRf0 : evalAt3 R f = 0) (hits : Finset I) (hhits : ∀ i ∈ hits, f.eval (nodeL i) = word i)
    (hsum : W < ∑ i ∈ hits, m i) :
    evalAt3 Q f = 0 := by
  by_contra hne
  have hnodeL_inj : Function.Injective nodeL := (algebraMap K L).injective.comp node.injective
  have hdvd : (∏ i ∈ hits, (Polynomial.X - Polynomial.C (nodeL i)) ^ (m i)) ∣ evalAt3 Q f := by
    refine prod_X_sub_C_pow_dvd_gen hnodeL_inj fun i hi => ?_
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (hmodR i)
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hv
    obtain ⟨g₀, hg₀⟩ := (QuadNodeRank.quadShift_bijective (nodeL i) (word i)).2 g
    have hu' : quadShift (nodeL i) (word i) (Q - R * g₀) ∈ contactIdeal (m i) := by
      rw [map_sub, map_mul, hg₀, ← huv, add_sub_cancel_right]; exact hu
    have hd := evalAt3_contact hu' f (hhits i hi)
    unfold evalAt3 at hd hRf0 ⊢
    rwa [map_sub, map_mul, hRf0, zero_mul, sub_zero] at hd
  have hdeg := (Polynomial.natDegree_le_of_dvd hdvd hne).trans (natDegree_evalAt3_le_of_quadSpace hk hQ hf)
  rw [natDegree_prod_X_sub_C_pow_gen] at hdeg
  omega

/-- **Pole-Free Spatial Chain Rule (`sum_c_chain_le_zero_pole_X`):**
For ANY spatial coordinate `j ∈ {1, 2, 3}` (`Z, E, W`), bounds the shifted contact sum along `hits`
by `(trueWt k R).toNat - (k - j.val)` with ZERO pole data! -/
theorem sum_c_chain_le_zero_pole_X {k : ℕ} (hk : 3 ≤ k) (word : I → L)
    {j : Fin 4} (hj : 1 ≤ j.val) {R : JetPolys3 L} (hR : R ≠ 0)
    (hW : k - j.val ≤ (trueWt k R hR).toNat)
    (f : Polynomial L) (hf : f.natDegree ≤ k)
    (hdR_ne : evalAt3 (MvPolynomial.pderiv j R) f ≠ 0)
    (hits : Finset I) (hhits : ∀ n ∈ hits, f.eval (nodeL n) = word n) :
    ∑ n ∈ hits, (contactVal (quadShift (nodeL n) (word n) R) -
        min (4 - j.val) (((4 - j.val) * contactVal (quadShift (nodeL n) (word n) R)) / 4)) ≤
      (trueWt k R hR).toNat - (k - j.val) := by
  have hnodeL_inj : Function.Injective nodeL := (algebraMap K L).injective.comp node.injective
  have hdvd : (∏ n ∈ hits, (Polynomial.X - Polynomial.C (nodeL n)) ^
      (contactVal (quadShift (nodeL n) (word n) R) -
        min (4 - j.val) (((4 - j.val) * contactVal (quadShift (nodeL n) (word n) R)) / 4))) ∣
      evalAt3 (MvPolynomial.pderiv j R) f := by
    refine prod_X_sub_C_pow_dvd_gen hnodeL_inj fun n hn => ?_
    have hL_ne : quadShift (nodeL n) (word n) R ≠ 0 :=
      fun h0 => hR (quadShift_injective (nodeL n) (word n) (h0.trans (map_zero _).symm))
    have hmem : quadShift (nodeL n) (word n) R ∈ contactIdeal (contactVal (quadShift (nodeL n) (word n) R)) :=
      (mem_contactIdeal_iff_contactVal hL_ne).mpr le_rfl
    have hchain := pderiv_spatial_iter_mem_contactIdeal hj (s := 1) hmem
    rw [Function.iterate_one, mul_one] at hchain
    exact evalAt3_contact hchain f (hhits n hn)
  have hdeg := (Polynomial.natDegree_le_of_dvd hdvd hdR_ne).trans
    (natDegree_evalAt3_pderiv_le hk j hR f hf hW)
  rwa [natDegree_prod_X_sub_C_pow_gen] at hdeg

/-- Pole-free `W`-chain rule (`j = 3`): `∑_{n ∈ hits} (o_n - min 1 (o_n / 4)) ≤ (trueWt k R).toNat - (k - 3)`. -/
theorem sum_c_chain_le_zero_pole {k : ℕ} (hk : 3 ≤ k) (word : I → L)
    {R : JetPolys3 L} (hR : R ≠ 0) (hW : k - 3 ≤ (trueWt k R hR).toNat)
    (f : Polynomial L) (hf : f.natDegree ≤ k)
    (hdRdW_ne : evalAt3 (MvPolynomial.pderiv 3 R) f ≠ 0)
    (hits : Finset I) (hhits : ∀ n ∈ hits, f.eval (nodeL n) = word n) :
    ∑ n ∈ hits, (contactVal (quadShift (nodeL n) (word n) R) -
        min 1 (contactVal (quadShift (nodeL n) (word n) R) / 4)) ≤
      (trueWt k R hR).toNat - (k - 3) := by
  have h := sum_c_chain_le_zero_pole_X hk word (j := 3) (by decide) hR hW f hf hdRdW_ne hits hhits
  simpa only [show (3 : Fin 4).val = 3 by decide, show 4 - 3 = 1 by decide, one_mul] using h

end QuadZeroPoleExistence

/-! ### Section 3: `jetPolys3ToPoly5s` Bridge, Multivariate Gauss's Lemma, & Primitive Extraction -/

section JetToPoly5sBridge

/-- Canonical embedding `JetPolys3 L = (L[X])[Y, Z, E, W] →+* Poly5s = BaseField[Y, Z, E, W, z]`. -/
def jetPolys3ToPoly5s : JetPolys3 L →+* Poly5s :=
  emb45.toRingHom.comp (MvPolynomial.map (algebraMap (Polynomial L) BaseField))

lemma jetPolys3ToPoly5s_injective : Function.Injective jetPolys3ToPoly5s :=
  (MvPolynomial.rename_injective _ (Fin.castSucc_injective 4)).comp
    (MvPolynomial.map_injective _ (IsFractionRing.injective (Polynomial L) BaseField))

@[simp] lemma jetPolys3ToPoly5s_C (p : Polynomial L) :
    jetPolys3ToPoly5s (MvPolynomial.C p) =
      MvPolynomial.C (algebraMap (Polynomial L) BaseField p) := by
  simp [jetPolys3ToPoly5s, emb45]

@[simp] lemma jetPolys3ToPoly5s_X (i : Fin 4) :
    jetPolys3ToPoly5s (MvPolynomial.X i) = MvPolynomial.X i.castSucc := by
  simp [jetPolys3ToPoly5s, emb45]

lemma isZFree5_jetPolys3ToPoly5s (Q : JetPolys3 L) : IsZFree5 (jetPolys3ToPoly5s Q) := by
  intro m hm
  change m ∈ (MvPolynomial.rename Fin.castSucc
    (MvPolynomial.map (algebraMap (Polynomial L) BaseField) Q)).support at hm
  rw [MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 4), Finset.mem_image] at hm
  obtain ⟨u, _, rfl⟩ := hm
  change Finsupp.mapDomain Fin.castSucc u (Fin.last 4) = 0
  rw [Finsupp.mapDomain_of_notMem_range]
  rintro ⟨j, hj⟩; exact Fin.castSucc_ne_last j hj

lemma pderiv_jetPolys3ToPoly5s (i : Fin 4) (Q : JetPolys3 L) :
    MvPolynomial.pderiv i.castSucc (jetPolys3ToPoly5s Q) =
      jetPolys3ToPoly5s (MvPolynomial.pderiv i Q) := by
  induction Q using MvPolynomial.induction_on with
  | C p => simp
  | add P₁ P₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | mul_X P₁ j h₁ =>
    rw [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, h₁,
      jetPolys3ToPoly5s_X, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X]
    congr 2
    by_cases hij : j = i
    · subst hij; simp
    · have hne : j.castSucc ≠ i.castSucc := fun h => hij (Fin.castSucc_injective 4 h)
      simp [hij, hne]

lemma hasCap5_jetPolys3ToPoly5s {B J C D : ℕ} {Q : JetPolys3 L}
    (hQ : Q ∈ quadBoxSubmodule B J C D) :
    HasCap5 (jetPolys3ToPoly5s Q) ((B, J, C, D), 0) := by
  intro m hm
  change m ∈ (MvPolynomial.rename Fin.castSucc
    (MvPolynomial.map (algebraMap (Polynomial L) BaseField) Q)).support at hm
  rw [MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 4), Finset.mem_image] at hm
  obtain ⟨e, he, rfl⟩ := hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map] at he
  have heQ : Q.coeff e ≠ 0 := fun h0 => he (by rw [h0, map_zero])
  obtain ⟨a, ha⟩ := Polynomial.support_nonempty.mpr heQ
  have hbox := hQ e a (Polynomial.mem_support_iff.mp ha)
  have hvals : ∀ j : Fin 4, Finsupp.mapDomain Fin.castSucc e j.castSucc = e j := fun j =>
    Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 4) e j
  have h4 : Finsupp.mapDomain Fin.castSucc e (4 : Fin 5) = 0 := by
    change Finsupp.mapDomain Fin.castSucc e (Fin.last 4) = 0
    rw [Finsupp.mapDomain_of_notMem_range]
    rintro ⟨j, hj⟩; exact Fin.castSucc_ne_last j hj
  have h0 : Finsupp.mapDomain Fin.castSucc e (0 : Fin 5) = e 0 := hvals 0
  have h1 : Finsupp.mapDomain Fin.castSucc e (1 : Fin 5) = e 1 := hvals 1
  have h2 : Finsupp.mapDomain Fin.castSucc e (2 : Fin 5) = e 2 := hvals 2
  have h3 : Finsupp.mapDomain Fin.castSucc e (3 : Fin 5) = e 3 := hvals 3
  simp only [Support5Cap, Set.mem_ofPred_eq]
  change Finsupp.mapDomain Fin.castSucc e 4 ≤ 0 ∧
    Finsupp.mapDomain Fin.castSucc e 0 + Finsupp.mapDomain Fin.castSucc e 1 +
      Finsupp.mapDomain Fin.castSucc e 2 + Finsupp.mapDomain Fin.castSucc e 3 ≤ B ∧
    Finsupp.mapDomain Fin.castSucc e 1 + 2 * Finsupp.mapDomain Fin.castSucc e 2 +
      3 * Finsupp.mapDomain Fin.castSucc e 3 ≤ J ∧
    Finsupp.mapDomain Fin.castSucc e 2 ≤ C ∧
    Finsupp.mapDomain Fin.castSucc e 3 ≤ D
  rw [h0, h1, h2, h3, h4]
  exact ⟨le_rfl, hbox.1, hbox.2.1, hbox.2.2.1, hbox.2.2.2⟩

/-- Lift `JetPolys3 L = (L[X])[Y, Z, E, W]` to `MvPolynomial (Fin 5) L` (`X ↦ X 4`). -/
def jet3ToMv5L : JetPolys3 L →+* MvPolynomial (Fin 5) L :=
  MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 4))
    ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3]

lemma embedL5_jet3ToMv5L (Q : JetPolys3 L) :
    embedL5 (jet3ToMv5L Q) = jetPolys3ToPoly5s Q := by
  induction Q using MvPolynomial.induction_on with
  | C p =>
    rw [jetPolys3ToPoly5s_C]
    simp only [jet3ToMv5L, MvPolynomial.eval₂Hom_C]
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | monomial n a =>
      simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, map_mul, map_pow]
      have hC : embedL5 (MvPolynomial.C a) = MvPolynomial.C (algebraMap L BaseField a) := by
        simp [embedL5]
      have hX4 : embedL5 (MvPolynomial.X 4) =
          MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X) := by
        simp [embedL5]
      rw [hC, hX4, ← MvPolynomial.C_pow, ← MvPolynomial.C_mul]
      congr 1
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]; rfl
  | add P₁ P₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | mul_X P₁ j h₁ =>
    rw [map_mul, map_mul, map_mul, h₁, jetPolys3ToPoly5s_X]
    congr 1
    fin_cases j <;> simp [jet3ToMv5L, embedL5]

lemma trueWeightLT5_jetPolys3ToPoly5s {k W B J C D M : ℕ} (hk : 3 ≤ k) (hWM : W < M)
    {Q : JetPolys3 L} (hQ : Q ∈ quadSpace (F := L) k W B J C D) :
    TrueWeightLT5 (jetPolys3ToPoly5s Q) k M := by
  refine ⟨jet3ToMv5L Q, 1, one_ne_zero, by rw [map_one, one_mul, embedL5_jet3ToMv5L], ?_⟩
  have hsupp_mono : ∀ (e : Fin 4 →₀ ℕ) (a : ℕ) (c : L),
      ∀ m ∈ (jet3ToMv5L (mono3 e a c)).support,
        m = Finsupp.mapDomain Fin.castSucc e + Finsupp.single 4 a := by
    intro e a c m hm
    have hval : jet3ToMv5L (mono3 e a c) =
        MvPolynomial.monomial (Finsupp.mapDomain Fin.castSucc e + Finsupp.single 4 a) c := by
      rw [QuadNodeRank.mono3_decomp, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow,
        map_pow, map_pow]
      simp only [jet3ToMv5L, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      rw [MvPolynomial.monomial_eq,
        Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      have hsingle : (Finsupp.single (4 : Fin 5) a).prod (fun n k => (MvPolynomial.X n : MvPolynomial (Fin 5) L) ^ k) =
          MvPolynomial.X 4 ^ a := Finsupp.prod_single_index (pow_zero _)
      rw [hsingle, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
        Fin.prod_univ_five]
      have hvals : ∀ j : Fin 4, Finsupp.mapDomain Fin.castSucc e j.castSucc = e j := fun j =>
        Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 4) e j
      have h4 : Finsupp.mapDomain Fin.castSucc e (4 : Fin 5) = 0 := by
        change Finsupp.mapDomain Fin.castSucc e (Fin.last 4) = 0
        rw [Finsupp.mapDomain_of_notMem_range]
        rintro ⟨j, hj⟩; exact Fin.castSucc_ne_last j hj
      have h0 : Finsupp.mapDomain Fin.castSucc e (0 : Fin 5) = e 0 := hvals 0
      have h1 : Finsupp.mapDomain Fin.castSucc e (1 : Fin 5) = e 1 := hvals 1
      have h2 : Finsupp.mapDomain Fin.castSucc e (2 : Fin 5) = e 2 := hvals 2
      have h3 : Finsupp.mapDomain Fin.castSucc e (3 : Fin 5) = e 3 := hvals 3
      rw [h0, h1, h2, h3, h4, pow_zero, mul_one]; ring
    rw [hval] at hm
    exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
  intro m hm
  rw [jetPolys3_as_sum Q, map_sum] at hm
  obtain ⟨⟨e, a⟩, hea, hm_ea⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
  have hmeq := hsupp_mono e a (coeff3 Q e a) m hm_ea
  subst hmeq
  have hvals : ∀ j : Fin 4, Finsupp.mapDomain Fin.castSucc e j.castSucc = e j := fun j =>
    Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 4) e j
  have h4 : Finsupp.mapDomain Fin.castSucc e (4 : Fin 5) = 0 := by
    change Finsupp.mapDomain Fin.castSucc e (Fin.last 4) = 0
    rw [Finsupp.mapDomain_of_notMem_range]
    rintro ⟨j, hj⟩; exact Fin.castSucc_ne_last j hj
  have h0 : Finsupp.mapDomain Fin.castSucc e (0 : Fin 5) = e 0 := hvals 0
  have h1 : Finsupp.mapDomain Fin.castSucc e (1 : Fin 5) = e 1 := hvals 1
  have h2 : Finsupp.mapDomain Fin.castSucc e (2 : Fin 5) = e 2 := hvals 2
  have h3 : Finsupp.mapDomain Fin.castSucc e (3 : Fin 5) = e 3 := hvals 3
  have hwt := hQ.2 e a (mem_supp3_iff.mp hea)
  unfold quadGrade quadJetOrder at hwt
  have hk1 : e 1 * (k - 1) + e 1 = e 1 * k := by rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
  have hk2 : e 2 * (k - 2) + 2 * e 2 = e 2 * k := by
    calc e 2 * (k - 2) + 2 * e 2 = e 2 * (k - 2) + e 2 * 2 := by ring
      _ = e 2 * ((k - 2) + 2) := (Nat.mul_add _ _ _).symm
      _ = e 2 * k := by rw [Nat.sub_add_cancel (by omega)]
  have hk3 : e 3 * (k - 3) + 3 * e 3 = e 3 * k := by
    calc e 3 * (k - 3) + 3 * e 3 = e 3 * (k - 3) + e 3 * 3 := by ring
      _ = e 3 * ((k - 3) + 3) := (Nat.mul_add _ _ _).symm
      _ = e 3 * k := by rw [Nat.sub_add_cancel hk]
  simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ite_false, ite_true]
  change (Finsupp.mapDomain Fin.castSucc e 4 + a) +
      k * (Finsupp.mapDomain Fin.castSucc e 0 + 0) +
      (k - 1) * (Finsupp.mapDomain Fin.castSucc e 1 + 0) +
      (k - 2) * (Finsupp.mapDomain Fin.castSucc e 2 + 0) +
      (k - 3) * (Finsupp.mapDomain Fin.castSucc e 3 + 0) < M
  rw [h0, h1, h2, h3, h4]
  simp only [zero_add, add_zero]
  have hlin : k * (e 0 + e 1 + e 2 + e 3) = k * e 0 + e 1 * k + e 2 * k + e 3 * k := by ring
  have hc1 : (k - 1) * e 1 = e 1 * (k - 1) := mul_comm _ _
  have hc2 : (k - 2) * e 2 = e 2 * (k - 2) := mul_comm _ _
  have hc3 : (k - 3) * e 3 = e 3 * (k - 3) := mul_comm _ _
  omega

/-- Exact evaluation compatibility: `eval (polyJetPoint5 f) (jetPolys3ToPoly5s Q) = ι (evalAt3 Q f)`. -/
theorem eval_polyJetPoint5_jetPolys3ToPoly5s (Q : JetPolys3 L) (f : Polynomial L) :
    MvPolynomial.eval (polyJetPoint5 f) (jetPolys3ToPoly5s Q) =
      algebraMap (Polynomial L) BaseField (evalAt3 Q f) := by
  induction Q using MvPolynomial.induction_on with
  | C p => simp [evalAt3]
  | add P₁ P₂ h₁ h₂ => unfold evalAt3 at h₁ h₂ ⊢; simp only [map_add, h₁, h₂]
  | mul_X P₁ j h₁ =>
    unfold evalAt3 at h₁ ⊢
    rw [map_mul, map_mul, map_mul, map_mul, h₁, jetPolys3ToPoly5s_X, MvPolynomial.eval_X]
    congr 1
    rw [MvPolynomial.eval₂Hom_X']
    fin_cases j <;> rfl

lemma eval_staticJetPoint5_jetPolys3ToPoly5s_eq_zero_iff {h_cap T : ℕ} {u del}
    (M_mod : P1.ModelAt h_cap u del) {Γ : Finset K} (F : P1.FamilyAt T M_mod Γ)
    (γ : K) (Q : JetPolys3 L) :
    MvPolynomial.eval (staticJetPoint5 M_mod F γ) (jetPolys3ToPoly5s Q) = 0 ↔
      evalAt3 Q (liftPoly (F.scalar γ)) = 0 := by
  rw [staticJetPoint5, eval_polyJetPoint5_jetPolys3ToPoly5s]
  constructor
  · intro h0
    exact IsFractionRing.injective (Polynomial L) BaseField (h0.trans (map_zero _).symm)
  · intro h0; rw [h0, map_zero]

/-- Primitivity of `R ∈ JetPolys3 L = (L[X])[Y, Z, E, W]`: no prime of `L[X]` divides all coefficients. -/
def IsPrimitiveJet3 (R : JetPolys3 L) : Prop :=
  R ≠ 0 ∧ ∀ p : Polynomial L, Prime p → ¬ (∀ e, p ∣ R.coeff e)

private lemma gauss_dvd_of_primitive {R H : JetPolys3 L} (hR : IsPrimitiveJet3 R)
    {p : Polynomial L} (hp : Prime p) (hdvd : ∀ e, p ∣ (R * H).coeff e) :
    ∀ e, p ∣ H.coeff e := by
  have hp_ideal : (Ideal.span ({p} : Set (Polynomial L))).IsPrime :=
    (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  let mk : Polynomial L →+* Polynomial L ⧸ Ideal.span ({p} : Set (Polynomial L)) :=
    Ideal.Quotient.mk _
  haveI : IsDomain (Polynomial L ⧸ Ideal.span ({p} : Set (Polynomial L))) :=
    Ideal.Quotient.isDomain _
  have hprod0 : MvPolynomial.map mk R * MvPolynomial.map mk H = 0 := by
    rw [← map_mul]; ext e
    rw [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (hdvd e))
  have hRne0 : MvPolynomial.map mk R ≠ 0 := fun h0 => hR.2 p hp fun e => by
    have hc := congrArg (fun q => q.coeff e) h0
    rw [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero] at hc
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hc)
  have hH0 : MvPolynomial.map mk H = 0 := (mul_eq_zero.mp hprod0).resolve_left hRne0
  intro e
  have hc := congrArg (fun q => q.coeff e) hH0
  rw [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero] at hc
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hc)

private lemma dvd_of_C_mul_dvd_primitive {R Q : JetPolys3 L} (hR : IsPrimitiveJet3 R)
    {d : Polynomial L} (hd : d ≠ 0) (h : R ∣ MvPolynomial.C d * Q) : R ∣ Q := by
  induction hn : (UniqueFactorizationMonoid.normalizedFactors d).card generalizing d with
  | zero =>
    have hu : IsUnit d := by
      by_contra hnu
      obtain ⟨p, hp_irr, hpd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hd
      obtain ⟨q, hq_mem, _⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hd hp_irr hpd
      have hpos : 0 < (UniqueFactorizationMonoid.normalizedFactors d).card :=
        Multiset.card_pos.mpr (fun h0 => by rw [h0] at hq_mem; simp at hq_mem)
      omega
    obtain ⟨u, rfl⟩ := hu
    obtain ⟨H, hH⟩ := h
    refine ⟨MvPolynomial.C (u⁻¹ : (Polynomial L)ˣ).val * H, ?_⟩
    have h1 : MvPolynomial.C (u⁻¹ : (Polynomial L)ˣ).val * (MvPolynomial.C (u : Polynomial L) * Q) =
        MvPolynomial.C (u⁻¹ : (Polynomial L)ˣ).val * (R * H) := congrArg _ hH
    rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul] at h1
    rw [h1]; ring
  | succ k ih =>
    have hne_nf : (UniqueFactorizationMonoid.normalizedFactors d) ≠ 0 := fun h0 => by
      rw [h0, Multiset.card_zero] at hn; omega
    obtain ⟨p, hp_mem⟩ := Multiset.exists_mem_of_ne_zero hne_nf
    have hp : Prime p := UniqueFactorizationMonoid.prime_of_normalized_factor p hp_mem
    obtain ⟨d', hd_eq⟩ := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hp_mem
    have hd'0 : d' ≠ 0 := fun h0 => hd (by rw [hd_eq, h0, mul_zero])
    obtain ⟨H, hH⟩ := h
    have hp_all : ∀ e, p ∣ (R * H).coeff e := fun e => by
      rw [← hH, hd_eq, MvPolynomial.coeff_C_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_right p d') _
    have hp_H := gauss_dvd_of_primitive hR hp hp_all
    choose! c hc using hp_H
    let H' : JetPolys3 L := ∑ e ∈ H.support, MvPolynomial.monomial e (c e)
    have hH_eq : H = MvPolynomial.C p * H' := by
      rw [Finset.mul_sum]; conv_lhs => rw [MvPolynomial.as_sum H]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [MvPolynomial.C_mul_monomial, ← hc e]
    have hd'_dvd : R ∣ MvPolynomial.C d' * Q := by
      refine ⟨H', ?_⟩
      have hmul : MvPolynomial.C p * (MvPolynomial.C d' * Q) = MvPolynomial.C p * (R * H') := by
        calc MvPolynomial.C p * (MvPolynomial.C d' * Q) = MvPolynomial.C (p * d') * Q := by
                rw [map_mul, mul_assoc]
          _ = MvPolynomial.C d * Q := by rw [← hd_eq]
          _ = R * (MvPolynomial.C p * H') := by rw [hH, hH_eq]
          _ = MvPolynomial.C p * (R * H') := by ring
      exact mul_left_cancel₀ (MvPolynomial.C_ne_zero.mpr hp.ne_zero) hmul
    have hcard_lt : (UniqueFactorizationMonoid.normalizedFactors d').card = k := by
      have hnf := UniqueFactorizationMonoid.normalizedFactors_mul hp.ne_zero hd'0
      have hcard := congrArg Multiset.card hnf
      rw [← hd_eq, hn, Multiset.card_add, UniqueFactorizationMonoid.normalizedFactors_irreducible hp.irreducible,
        Multiset.card_singleton] at hcard
      omega
    exact ih hd'0 hd'_dvd hcard_lt

/-- **Multivariate Gauss's Lemma Bridge (`jetPolys3ToPoly5s_not_dvd_of_primitive`):**
For ANY primitive `R ∈ JetPolys3 L`, `¬ (R ∣ Q)` in `JetPolys3 L` implies
`¬ (jetPolys3ToPoly5s R ∣ jetPolys3ToPoly5s Q)` in `Poly5s`! -/
theorem jetPolys3ToPoly5s_not_dvd_of_primitive {R Q : JetPolys3 L}
    (hR : IsPrimitiveJet3 R) (hndvd : ¬ (R ∣ Q)) :
    ¬ (jetPolys3ToPoly5s R ∣ jetPolys3ToPoly5s Q) := by
  rintro ⟨H5, hH5eq⟩
  have hQ0 : Q ≠ 0 := fun h0 => hndvd (h0 ▸ dvd_zero R)
  have hQ5_ne : jetPolys3ToPoly5s Q ≠ 0 := fun h0 =>
    hQ0 (jetPolys3ToPoly5s_injective (h0.trans (map_zero _).symm))
  have hR5_ne : jetPolys3ToPoly5s R ≠ 0 := fun h0 =>
    hR.1 (jetPolys3ToPoly5s_injective (h0.trans (map_zero _).symm))
  have hH5_ne : H5 ≠ 0 := fun h0 => hQ5_ne (by rw [hH5eq, h0, mul_zero])
  have hH5_z : IsZFree5 H5 := fun m hm => by
    have hdeg4 : (jetPolys3ToPoly5s R * H5).degreeOf 4 = 0 := by
      rw [← hH5eq, MvPolynomial.degreeOf_eq_sup]
      exact Nat.eq_zero_of_le_zero (Finset.sup_le fun u hu => (isZFree5_jetPolys3ToPoly5s Q u hu).le)
    rw [MvPolynomial.degreeOf_mul_eq hR5_ne hH5_ne] at hdeg4
    have hle : m 4 ≤ H5.degreeOf 4 := by
      rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 4) hm
    omega
  obtain ⟨H4, rfl⟩ := GraphSurface2InA4.exists_emb45_of_isZFree5 hH5_z
  have h4eq : MvPolynomial.map (algebraMap (Polynomial L) BaseField) Q =
      MvPolynomial.map (algebraMap (Polynomial L) BaseField) R * H4 := by
    apply MvPolynomial.rename_injective _ (Fin.castSucc_injective 4)
    rw [map_mul]; exact hH5eq
  -- Clear denominators of `H4` over `Polynomial L`
  have hsec : ∀ e ∈ H4.support, ∃ (n d : Polynomial L), d ≠ 0 ∧
      algebraMap (Polynomial L) BaseField d * H4.coeff e = algebraMap (Polynomial L) BaseField n := by
    intro e _
    let s := IsLocalization.sec (nonZeroDivisors (Polynomial L)) (H4.coeff e)
    refine ⟨s.1, s.2.1, nonZeroDivisors.ne_zero s.2.2, ?_⟩
    rw [mul_comm]; exact IsLocalization.sec_spec (nonZeroDivisors (Polynomial L)) (H4.coeff e)
  choose! num den hden_ne hden_eq using hsec
  let D : Polynomial L := ∏ e ∈ H4.support, den e
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun e he => hden_ne e he
  let H_int : JetPolys3 L :=
    ∑ e ∈ H4.support, MvPolynomial.monomial e (num e * ∏ e' ∈ H4.support.erase e, den e')
  have hHint_eq : MvPolynomial.map (algebraMap (Polynomial L) BaseField) H_int =
      MvPolynomial.C (algebraMap (Polynomial L) BaseField D) * H4 := by
    ext e
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]
    by_cases he : e ∈ H4.support
    · dsimp only [H_int]
      rw [MvPolynomial.coeff_sum, Finset.sum_eq_single e]
      · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl, map_mul, map_prod, ← hden_eq e he]
        dsimp only [D]
        rw [← Finset.mul_prod_erase H4.support den he, map_mul, map_prod]; ring
      · intro e' _ hne; rw [MvPolynomial.coeff_monomial, ite_eq_right hne]
      · intro hnot; exact (hnot he).elim
    · rw [MvPolynomial.notMem_support_iff.mp he, mul_zero]
      dsimp only [H_int]
      rw [MvPolynomial.coeff_sum, Finset.sum_eq_zero, map_zero]
      intro e' he'; rw [MvPolynomial.coeff_monomial, ite_eq_right (fun h => he (by rwa [← h]))]
  have hmul_eq : MvPolynomial.C D * Q = R * H_int := by
    apply MvPolynomial.map_injective (algebraMap (Polynomial L) BaseField)
      (IsFractionRing.injective (Polynomial L) BaseField)
    rw [map_mul, map_mul, MvPolynomial.map_C, hHint_eq, h4eq]; ring
  exact hndvd (dvd_of_C_mul_dvd_primitive hR hD_ne ⟨H_int, hmul_eq⟩)

/-- Inverse lift `MvPolynomial (Fin 5) L →+* JetPolys3 L` (`X 4 ↦ C Polynomial.X`). -/
def mv5LToJet3 : MvPolynomial (Fin 5) L →+* JetPolys3 L :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp Polynomial.C)
    ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3,
      MvPolynomial.C Polynomial.X]

lemma jetPolys3ToPoly5s_mv5LToJet3 (R0 : MvPolynomial (Fin 5) L) :
    jetPolys3ToPoly5s (mv5LToJet3 R0) = embedL5 R0 := by
  induction R0 using MvPolynomial.induction_on with
  | C a =>
    rw [mv5LToJet3, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, jetPolys3ToPoly5s_C]
    simp [embedL5]; rfl
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    fin_cases j <;> simp [mv5LToJet3, embedL5]

/-- **Primitive `JetPolys3 L` Extraction (`exists_primitive_jetPolys3_of_trueWeightLT5`):**
Converts ANY nonzero `R5 : Poly5s` with `TrueWeightLT5 R5 k M` into a primitive `R : JetPolys3 L`
such that `R5 = C c' * jetPolys3ToPoly5s R` (`c' ≠ 0`) and `trueWt k R < M`. -/
theorem exists_primitive_jetPolys3_of_trueWeightLT5 {R5 : Poly5s} {k M : ℕ} (hk : 3 ≤ k)
    (hR5ne : R5 ≠ 0) (hwt : TrueWeightLT5 R5 k M) :
    ∃ (R : JetPolys3 L) (c' : BaseField) (hR : IsPrimitiveJet3 R),
      c' ≠ 0 ∧ R5 = MvPolynomial.C c' * jetPolys3ToPoly5s R ∧
      trueWt k R hR.1 < (M : ℤ) := by
  obtain ⟨R0, c, hc0, hR5eq, hsupp⟩ := hwt
  let R_int : JetPolys3 L := mv5LToJet3 R0
  have hR5_int : R5 = MvPolynomial.C c * jetPolys3ToPoly5s R_int := by
    rw [hR5eq, ← jetPolys3ToPoly5s_mv5LToJet3]
  have hRint_ne : R_int ≠ 0 := fun h0 => hR5ne (by rw [hR5_int, h0, map_zero, mul_zero])
  let restr4 (m : Fin 5 →₀ ℕ) : Fin 4 →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm ![m 0, m 1, m 2, m 3]
  have hmv_mono : ∀ (m : Fin 5 →₀ ℕ) (a : L),
      mv5LToJet3 (MvPolynomial.monomial m a) = mono3 (restr4 m) (m 4) a := by
    intro m a
    rw [MvPolynomial.monomial_eq, map_mul, QuadNodeRank.mono3_decomp]
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      Fin.prod_univ_five]
    simp only [mv5LToJet3, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', RingHom.comp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_mul, map_pow]
    have h0 : restr4 m 0 = m 0 := rfl
    have h1 : restr4 m 1 = m 1 := rfl
    have h2 : restr4 m 2 = m 2 := rfl
    have h3 : restr4 m 3 = m 3 := rfl
    rw [h0, h1, h2, h3, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]; ring
  have hRint_wt : trueWt k R_int hRint_ne < (M : ℤ) := by
    unfold trueWt QuadNodeRank.maxWeight
    rw [Finset.sup'_lt_iff]
    rintro ⟨e, a⟩ hea
    have hnz : coeff3 R_int e a ≠ 0 := mem_supp3_iff.mp hea
    have hsum : R_int = ∑ m ∈ R0.support, mono3 (restr4 m) (m 4) (R0.coeff m) := by
      dsimp only [R_int]; conv_lhs => rw [MvPolynomial.as_sum R0]
      rw [map_sum]; exact Finset.sum_congr rfl fun m _ => hmv_mono m (R0.coeff m)
    rw [hsum, coeff3_sum] at hnz
    obtain ⟨m, hm, hm_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
    rw [coeff3_mono3] at hm_nz
    split_ifs at hm_nz with heq
    · obtain ⟨he_eq, ha_eq⟩ := heq
      have hlt := hsupp m hm
      have h0 : e 0 = m 0 := by rw [← he_eq]; rfl
      have h1 : e 1 = m 1 := by rw [← he_eq]; rfl
      have h2 : e 2 = m 2 := by rw [← he_eq]; rfl
      have h3 : e 3 = m 3 := by rw [← he_eq]; rfl
      unfold quadGrade quadJetOrder
      dsimp only
      rw [← ha_eq, h0, h1, h2, h3]
      have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      have hk2 : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
      have hk3 : ((k - 3 : ℕ) : ℤ) = (k : ℤ) - 3 := by omega
      have hltz : ((m 4 + k * m 0 + (k - 1) * m 1 + (k - 2) * m 2 + (k - 3) * m 3 : ℕ) : ℤ) < (M : ℤ) := by
        exact_mod_cast hlt
      push_cast at hltz ⊢
      rw [hk1, hk2, hk3] at hltz
      linarith
    · exact (hm_nz rfl).elim
  let g : Polynomial L := R_int.support.gcd R_int.coeff
  have hg0 : g ≠ 0 := by
    obtain ⟨e0, he0⟩ := MvPolynomial.support_nonempty.mpr hRint_ne
    intro h0
    have hd := Finset.gcd_dvd (f := R_int.coeff) he0
    rw [show R_int.support.gcd R_int.coeff = g from rfl, h0, zero_dvd_iff] at hd
    exact MvPolynomial.mem_support_iff.mp he0 hd
  have hdvd_g : ∀ e : Fin 4 →₀ ℕ, g ∣ R_int.coeff e := fun e => by
    by_cases he : e ∈ R_int.support
    · exact Finset.gcd_dvd he
    · rw [MvPolynomial.notMem_support_iff.mp he]; exact dvd_zero g
  choose! q hq using hdvd_g
  let R : JetPolys3 L := ∑ e ∈ R_int.support, MvPolynomial.monomial e (q e)
  have hRint_eq : R_int = MvPolynomial.C g * R := by
    rw [Finset.mul_sum]; conv_lhs => rw [MvPolynomial.as_sum R_int]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [MvPolynomial.C_mul_monomial, ← hq e]
  have hRne : R ≠ 0 := fun h0 => hRint_ne (by rw [hRint_eq, h0, mul_zero])
  have hRprim : IsPrimitiveJet3 R := by
    refine ⟨hRne, fun p hp hall => ?_⟩
    have hgp : g * p ∣ g := Finset.dvd_gcd fun e he => by
      have hcoeff : R_int.coeff e = g * R.coeff e := by rw [hRint_eq, MvPolynomial.coeff_C_mul]
      rw [hcoeff]; exact mul_dvd_mul_left g (hall e)
    obtain ⟨t, ht⟩ := hgp
    have h1 : p * t = 1 := mul_left_cancel₀ hg0 (by linear_combination -ht)
    exact hp.not_unit (isUnit_iff_exists_inv.mpr ⟨t, h1⟩)
  let c' : BaseField := c * algebraMap (Polynomial L) BaseField g
  have hc'0 : c' ≠ 0 := mul_ne_zero hc0 fun h0 =>
    hg0 (IsFractionRing.injective (Polynomial L) BaseField (h0.trans (map_zero _).symm))
  have hR5_eq' : R5 = MvPolynomial.C c' * jetPolys3ToPoly5s R := by
    rw [hR5_int, hRint_eq, map_mul, jetPolys3ToPoly5s_C, ← mul_assoc, ← map_mul]
  have hwt_R : trueWt k R hRprim.1 < (M : ℤ) := by
    have hCg_ne : (MvPolynomial.C g : JetPolys3 L) ≠ 0 := MvPolynomial.C_ne_zero.mpr hg0
    have hmul := QuadNodeRank.trueWt_mul k hCg_ne hRprim.1
    have hwt_eq : trueWt k R_int hRint_ne = trueWt k (MvPolynomial.C g * R) (mul_ne_zero hCg_ne hRprim.1) := by
      simp only [hRint_eq]
    rw [hwt_eq, hmul] at hRint_wt
    have hCg0 := trueWt_nonneg_of_three_le hk hCg_ne
    linarith
  exact ⟨R, c', hRprim, hc'0, hR5_eq', hwt_R⟩

end JetToPoly5sBridge

/-! ### Section 4: Master `0-pole` Cardinality Bounds (`zero_pole_ordinary_card_le` & `zero_pole_johnson_dual_card_le`) -/

section ZeroPoleCardBounds

/-- **Master Ordinary `0-pole` Cardinality Bound (`zero_pole_ordinary_card_le`):**
Produces a single static `Q_0 ∈ quadSpace k W_0 B_0 J_0 C_0 D_0` (`¬ R ∣ Q_0`) annihilating ALL
codewords on `Γ ∩ V(R5)` (`W_0 < T * m_0`), bounding `|Γ ∩ V(R5)| ≤ total5 P_R P_0 k`! -/
theorem zero_pole_ordinary_card_le {h_cap T : ℕ} {u del} (M_mod : P1.ModelAt h_cap u del)
    {Γ : Finset K} (F : P1.FamilyAt T M_mod Γ)
    (hT_lt : n7000 + 2 * (b7000 + M_mod.overhead.toNat) < 3 * T)
    (hkT : b7000 + M_mod.overhead.toNat < T)
    (h2Tk : 2 * (T - (b7000 + M_mod.overhead.toNat)) ≤ b7000 + M_mod.overhead.toNat)
    (hkp : b7000 + M_mod.overhead.toNat < p7000)
    {P_R P_0 : Cap5} (hChR : Chamber5 P_R) (hCh0 : Chamber5 P_0)
    (hBp : P_R.1 < p7000) (hL_bound : MV4 P_R P_0 unitCap5 unitCap5 < (p7000 : ℚ))
    {R : JetPolys3 L} (hRprim : IsPrimitiveJet3 R)
    (hR5irr : Irreducible (jetPolys3ToPoly5s R))
    (hR5cap : HasCap5 (jetPolys3ToPoly5s R) (P_R, 0))
    (hRW : 1 ≤ (jetPolys3ToPoly5s R).degreeOf 3)
    (hwtR : TrueWeightLT5 (jetPolys3ToPoly5s R) (b7000 + M_mod.overhead.toNat) p7000)
    {m_0 W_0 : ℕ} (hW0_p : W_0 < p7000) (hW0_hit : W_0 < T * m_0)
    (hgt : subBoxFinrank (b7000 + M_mod.overhead.toNat) W_0 P_0.1 P_0.2.1 P_0.2.2.1 P_0.2.2.2 hRprim.1 +
        Fintype.card I * rank3UBD3 m_0 P_0.1 P_0.2.1 P_0.2.2.1 P_0.2.2.2 <
      Module.finrank L (quadSpace (F := L) (b7000 + M_mod.overhead.toNat) W_0
        P_0.1 P_0.2.1 P_0.2.2.1 P_0.2.2.2)) :
    ((Γ.filter fun γ => MvPolynomial.eval (staticJetPoint5 M_mod F γ) (jetPolys3ToPoly5s R) = 0).card : ℚ) ≤
      total5 P_R P_0 (b7000 + M_mod.overhead.toNat) := by
  set k := b7000 + M_mod.overhead.toNat
  have hk3 : 3 ≤ k := by dsimp only [k, b7000]; omega
  let wordL : I → L := fun i => algebraMap K L (M_mod.word i)
  have hsum_eq : ∑ _i : I, rank3UBD3 m_0 P_0.1 P_0.2.1 P_0.2.2.1 P_0.2.2.2 =
      Fintype.card I * rank3UBD3 m_0 P_0.1 P_0.2.1 P_0.2.2.1 P_0.2.2.2 := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hgt' : subBoxFinrank k W_0 P_0.1 P_0.2.1 P_0.2.2.1 P_0.2.2.2 hRprim.1 +
      ∑ _i : I, rank3UBD3 m_0 P_0.1 P_0.2.1 P_0.2.2.1 P_0.2.2.2 <
      Module.finrank L (quadSpace (F := L) k W_0 P_0.1 P_0.2.1 P_0.2.2.1 P_0.2.2.2) := by
    rw [hsum_eq]; exact hgt
  obtain ⟨Q, hQsp, hndvd, hphys⟩ := exists_zero_pole_ordinary_D3 wordL hRprim.1 (fun _ => m_0)
    k W_0 P_0.1 P_0.2.1 P_0.2.2.1 P_0.2.2.2 hk3 hgt'
  have hQ5_ndvd : ¬ (jetPolys3ToPoly5s R ∣ jetPolys3ToPoly5s Q) :=
    jetPolys3ToPoly5s_not_dvd_of_primitive hRprim hndvd
  have hQ5_cap : HasCap5 (jetPolys3ToPoly5s Q) (P_0, 0) :=
    hasCap5_jetPolys3ToPoly5s (quadSpace_le_quadBoxSubmodule k W_0 _ _ _ _ hQsp)
  have hQ5_wt : TrueWeightLT5 (jetPolys3ToPoly5s Q) k p7000 :=
    trueWeightLT5_jetPolys3ToPoly5s hk3 hW0_p hQsp
  have hdeg_mark : ∀ γ ∈ Γ, (liftPoly (F.scalar γ)).natDegree ≤ k := fun γ hγ => by
    have hm := (F.mark γ hγ).scalar_degree
    rw [liftPoly, Polynomial.natDegree_map]
    rcases hm with h0 | hle
    · simp [h0]
    · have hk_val : (P1.k : ℤ) - 1 = (b7000 : ℤ) := by decide
      omega
  refine graph_surface2_in_A4_bound M_mod F hT_lt hkT h2Tk hkp hChR hCh0 hBp hL_bound
    hR5irr hQ5_ndvd hR5cap hQ5_cap hRW hwtR hQ5_wt (Finset.filter_subset _ _)
    (fun γ hγ => (Finset.mem_filter.mp hγ).2) (fun γ hγ => ?_)
  have hγΓ : γ ∈ Γ := (Finset.mem_filter.mp hγ).1
  rw [eval_staticJetPoint5_jetPolys3ToPoly5s_eq_zero_iff]
  have hsum_m : W_0 < ∑ _i ∈ (F.mark γ hγΓ).bad.support, m_0 := by
    rw [Finset.sum_const, smul_eq_mul]
    have hagr : T ≤ (F.mark γ hγΓ).bad.support.card := (F.mark γ hγΓ).bad.agreement
    exact lt_of_lt_of_le hW0_hit (Nat.mul_le_mul_right m_0 hagr)
  exact evalAt3_zero_of_physicalJet3 hk3 hQsp hphys (hdeg_mark γ hγΓ)
    (F.mark γ hγΓ).bad.support (fun i hi => by
      dsimp only [liftPoly, nodeL, wordL]
      rw [Polynomial.eval_map_apply, (F.mark γ hγΓ).scalar_hits i hi]) hsum_m

/-- **Master Single-Threshold `W_use` `mod-R` `0-pole` + Johnson Dual Bound (`zero_pole_johnson_dual_card_le`):**
Splits `Γ ∩ V(R5)` into `Γ_sing` (`dR/dW = 0`), `Γ_hi` (`∑_{i ∈ hit γ} m i ≥ W_use`, cut by ONE
static `0-pole` `mod-R` donor `Q_0`), and `Γ_lo` (`∑_{i ∈ hit γ} m i < W_use`, bounded by `N_cut`
via `Finset.exists_subset_card_eq` + `johnson_linear_quad_bound`), proving:
`(|Γ ∩ V(R5)| : ℚ) ≤ total5 P_R P_RW k + total5 P_R P_0 k + N_cut`! -/
theorem zero_pole_johnson_dual_card_le {h_cap T : ℕ} {u del} (M_mod : P1.ModelAt h_cap u del)
    {Γ : Finset K} (F : P1.FamilyAt T M_mod Γ)
    (hT_lt : n7000 + 2 * (b7000 + M_mod.overhead.toNat) < 3 * T)
    (hkT : b7000 + M_mod.overhead.toNat < T)
    (h2Tk : 2 * (T - (b7000 + M_mod.overhead.toNat)) ≤ b7000 + M_mod.overhead.toNat)
    (hkp : b7000 + M_mod.overhead.toNat < p7000)
    {P_R P_RW P_0 : Cap5} (hChR : Chamber5 P_R) (hChRW : Chamber5 P_RW) (hCh0 : Chamber5 P_0)
    (hBp : P_R.1 < p7000)
    (hL_RW : MV4 P_R P_RW unitCap5 unitCap5 < (p7000 : ℚ))
    (hL_0 : MV4 P_R P_0 unitCap5 unitCap5 < (p7000 : ℚ))
    {R : JetPolys3 L} (hRprim : IsPrimitiveJet3 R)
    (hR5irr : Irreducible (jetPolys3ToPoly5s R))
    (hR5cap : HasCap5 (jetPolys3ToPoly5s R) (P_R, 0))
    (hRWcap : HasCap5 (MvPolynomial.pderiv 3 (jetPolys3ToPoly5s R)) (P_RW, 0))
    (hRW : 1 ≤ (jetPolys3ToPoly5s R).degreeOf 3)
    (hwtR : TrueWeightLT5 (jetPolys3ToPoly5s R) (b7000 + M_mod.overhead.toNat) p7000)
    (hwtRW : TrueWeightLT5 (MvPolynomial.pderiv 3 (jetPolys3ToPoly5s R)) (b7000 + M_mod.overhead.toNat) p7000)
    (hndvd_RW : ¬ (jetPolys3ToPoly5s R ∣ MvPolynomial.pderiv 3 (jetPolys3ToPoly5s R)))
    {B_in J_in C_in D_in W_use : ℕ} (hWpos : 0 < W_use) (hWp : W_use < p7000)
    (hB_in : degQ R hRprim.1 + B_in ≤ P_0.1) (hJ_in : degV R hRprim.1 + J_in ≤ P_0.2.1)
    (hC_in : degC R hRprim.1 + C_in ≤ P_0.2.2.1) (hD_in : degD R hRprim.1 + D_in ≤ P_0.2.2.2)
    (hWR_le : trueWt (b7000 + M_mod.overhead.toNat) R hRprim.1 ≤ ((W_use - 1 : ℕ) : ℤ))
    (hWR_ge : (b7000 + M_mod.overhead.toNat) - 3 ≤ (trueWt (b7000 + M_mod.overhead.toNat) R hRprim.1).toNat)
    (hBp_in : B_in + 1 ≤ K1.p) (hJp_in : J_in + 1 ≤ K1.p)
    (m : I → ℕ)
    (hWsub : ∀ i : I,
      (b7000 + M_mod.overhead.toNat) * B_in +
        (m i - contactVal (quadShift (nodeL i) (algebraMap K L (M_mod.word i)) R)) ≤
      (W_use - 1) - (trueWt (b7000 + M_mod.overhead.toNat) R hRprim.1).toNat)
    (hdim_gt : subBoxFinrank (b7000 + M_mod.overhead.toNat) (W_use - 1) P_0.1 P_0.2.1 P_0.2.2.1 P_0.2.2.2 hRprim.1 +
        ∑ i : I, (rank3UBD3 (m i) P_0.1 P_0.2.1 P_0.2.2.1 P_0.2.2.2 -
          rank3LB twoVarDiagDLB
            (m i - contactVal (quadShift (nodeL i) (algebraMap K L (M_mod.word i)) R))
            B_in J_in C_in D_in) <
      Module.finrank L (quadSpace (F := L) (b7000 + M_mod.overhead.toNat) (W_use - 1)
        P_0.1 P_0.2.1 P_0.2.2.1 P_0.2.2.2))
    {N_cut : ℕ} {α β a b : ℤ} {w : I → ℤ}
    (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β) (hb0 : 0 ≤ b) (hab : b ≤ a)
    (hpt : ∀ i : I, ∀ x : ℤ, 0 ≤ x →
      a * x - b * x ^ 2 ≤
        x * (α * (m i : ℤ) + β *
          ((contactVal (quadShift (nodeL i) (algebraMap K L (M_mod.word i)) R) -
            min 1 (contactVal (quadShift (nodeL i) (algebraMap K L (M_mod.word i)) R) / 4) : ℕ) : ℤ)) + w i)
    (hdual_strict :
      (∑ i : I, w i) <
        (N_cut : ℤ) * ((a - b) * (T : ℤ) - α * ((W_use - 1 : ℕ) : ℤ) -
          β * (((trueWt (b7000 + M_mod.overhead.toNat) R hRprim.1).toNat -
            ((b7000 + M_mod.overhead.toNat) - 3) : ℕ) : ℤ)) -
        b * (N_cut : ℤ) * ((N_cut : ℤ) - 1) * ((b7000 + M_mod.overhead.toNat : ℕ) : ℤ)) :
    ((Γ.filter fun γ => MvPolynomial.eval (staticJetPoint5 M_mod F γ) (jetPolys3ToPoly5s R) = 0).card : ℚ) ≤
      total5 P_R P_RW (b7000 + M_mod.overhead.toNat) +
        total5 P_R P_0 (b7000 + M_mod.overhead.toNat) + (N_cut : ℚ) := by
  classical
  set k := b7000 + M_mod.overhead.toNat
  have hk3 : 3 ≤ k := by dsimp only [k, b7000]; omega
  let wordL : I → L := fun i => algebraMap K L (M_mod.word i)
  let R5 := jetPolys3ToPoly5s R
  let Γ_R := Γ.filter fun γ => MvPolynomial.eval (staticJetPoint5 M_mod F γ) R5 = 0
  let Γ_sing := Γ_R.filter fun γ =>
    MvPolynomial.eval (staticJetPoint5 M_mod F γ) (MvPolynomial.pderiv 3 R5) = 0
  let Γ_ns := Γ_R.filter fun γ =>
    MvPolynomial.eval (staticJetPoint5 M_mod F γ) (MvPolynomial.pderiv 3 R5) ≠ 0
  let hit : K → Finset I := fun γ => if h : γ ∈ Γ then (F.mark γ h).bad.support else ∅
  let Γ_hi := Γ_ns.filter fun γ => W_use ≤ ∑ i ∈ hit γ, m i
  let Γ_lo := Γ_ns.filter fun γ => ∑ i ∈ hit γ, m i < W_use
  have hdeg_mark : ∀ γ ∈ Γ, (liftPoly (F.scalar γ)).natDegree ≤ k := fun γ hγ => by
    have hm := (F.mark γ hγ).scalar_degree
    rw [liftPoly, Polynomial.natDegree_map]
    rcases hm with h0 | hle
    · simp [h0]
    · have hk_val : (P1.k : ℤ) - 1 = (b7000 : ℤ) := by decide
      omega
  -- Part 1: `Γ_sing` bounded by `total5 P_R P_RW k`
  have hsing_le : (Γ_sing.card : ℚ) ≤ total5 P_R P_RW k :=
    graph_surface2_in_A4_bound M_mod F hT_lt hkT h2Tk hkp hChR hChRW hBp hL_RW
      hR5irr hndvd_RW hR5cap hRWcap hRW hwtR hwtRW
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
      (fun γ hγ => (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).2)
      (fun γ hγ => (Finset.mem_filter.mp hγ).2)
  -- Part 2: `Γ_hi` cut by ONE static `mod-R` `0-pole` donor `Q ∈ quadSpace k (W_use - 1) P_0`
  obtain ⟨Q, hQsp, hQndvd, hQmodR⟩ := exists_zero_pole_modR_D3 twoVarBlockLB_diagD_L wordL
    hRprim.1 m k (W_use - 1) P_0.1 P_0.2.1 P_0.2.2.1 P_0.2.2.2 B_in J_in C_in D_in hk3
    hB_in hJ_in hC_in hD_in hWR_le hBp_in hJp_in hWsub hdim_gt
  have hQ5_ndvd : ¬ (R5 ∣ jetPolys3ToPoly5s Q) :=
    jetPolys3ToPoly5s_not_dvd_of_primitive hRprim hQndvd
  have hQ5_cap : HasCap5 (jetPolys3ToPoly5s Q) (P_0, 0) :=
    hasCap5_jetPolys3ToPoly5s (quadSpace_le_quadBoxSubmodule k (W_use - 1) _ _ _ _ hQsp)
  have hQ5_wt : TrueWeightLT5 (jetPolys3ToPoly5s Q) k p7000 :=
    trueWeightLT5_jetPolys3ToPoly5s hk3 (by omega) hQsp
  have hhi_le : (Γ_hi.card : ℚ) ≤ total5 P_R P_0 k := by
    refine graph_surface2_in_A4_bound M_mod F hT_lt hkT h2Tk hkp hChR hCh0 hBp hL_0
      hR5irr hQ5_ndvd hR5cap hQ5_cap hRW hwtR hQ5_wt
      ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))
      (fun γ hγ => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1).2)
      (fun γ hγ => ?_)
    have hγR := (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1
    have hγΓ : γ ∈ Γ := (Finset.mem_filter.mp hγR).1
    have hRf0 : evalAt3 R (liftPoly (F.scalar γ)) = 0 :=
      (eval_staticJetPoint5_jetPolys3ToPoly5s_eq_zero_iff M_mod F γ R).mp (Finset.mem_filter.mp hγR).2
    have hsum_hi : W_use - 1 < ∑ i ∈ (F.mark γ hγΓ).bad.support, m i := by
      have hge := (Finset.mem_filter.mp hγ).2
      dsimp only [hit] at hge; rw [dite_eq_left hγΓ] at hge; exact lt_of_lt_of_le (Nat.sub_lt hWpos Nat.one_pos) hge
    rw [eval_staticJetPoint5_jetPolys3ToPoly5s_eq_zero_iff]
    exact evalAt3_zero_of_modRPhysicalJet3 hk3 hQsp hQmodR (hdeg_mark γ hγΓ) hRf0
      (F.mark γ hγΓ).bad.support (fun i hi => by
        dsimp only [liftPoly, nodeL, wordL]
        rw [Polynomial.eval_map_apply, (F.mark γ hγΓ).scalar_hits i hi]) hsum_hi
  -- Part 3: `Γ_lo.card ≤ N_cut` via `Finset.exists_subset_card_eq` + `johnson_linear_quad_bound`
  have hlo_le : Γ_lo.card ≤ N_cut := by
    by_contra hgt_lo
    push Not at hgt_lo
    obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq (le_of_lt hgt_lo)
    have hS'Γ : ∀ γ ∈ S', γ ∈ Γ := fun γ hγ =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (hS'sub hγ)).1).1).1
    have hdist : ∀ γ₁ ∈ S', ∀ γ₂ ∈ S', γ₁ ≠ γ₂ → (hit γ₁ ∩ hit γ₂).card ≤ k := by
      intro γ₁ h₁ γ₂ h₂ hne
      have hγ₁ := hS'Γ γ₁ h₁; have hγ₂ := hS'Γ γ₂ h₂
      have hsc_ne : F.scalar γ₁ ≠ F.scalar γ₂ := fun h => hne (F.distinct hγ₁ hγ₂ h)
      let g := liftPoly (F.scalar γ₁) - liftPoly (F.scalar γ₂)
      have hg_ne : g ≠ 0 := fun h0 => hsc_ne (Polynomial.map_injective (algebraMap K L)
        (algebraMap K L).injective (sub_eq_zero.mp h0))
      have hg_deg : g.natDegree ≤ k :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le (hdeg_mark γ₁ hγ₁) (hdeg_mark γ₂ hγ₂))
      have hnodeL_inj : Function.Injective nodeL := (algebraMap K L).injective.comp node.injective
      have hsub_roots : (hit γ₁ ∩ hit γ₂).image nodeL ⊆ g.roots.toFinset := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hi1, hi2⟩ := Finset.mem_inter.mp hi
        dsimp only [hit] at hi1 hi2
        rw [dif_pos hγ₁] at hi1; rw [dif_pos hγ₂] at hi2
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hg_ne, Polynomial.IsRoot, Polynomial.eval_sub]
        have he1 : (liftPoly (F.scalar γ₁)).eval (nodeL i) = wordL i := by
          dsimp only [liftPoly, nodeL, wordL]; rw [Polynomial.eval_map_apply, (F.mark γ₁ hγ₁).scalar_hits i hi1]
        have he2 : (liftPoly (F.scalar γ₂)).eval (nodeL i) = wordL i := by
          dsimp only [liftPoly, nodeL, wordL]; rw [Polynomial.eval_map_apply, (F.mark γ₂ hγ₂).scalar_hits i hi2]
        rw [he1, he2, sub_self]
      calc (hit γ₁ ∩ hit γ₂).card
          = ((hit γ₁ ∩ hit γ₂).image nodeL).card := (Finset.card_image_of_injective _ hnodeL_inj).symm
        _ ≤ g.roots.toFinset.card := Finset.card_le_card hsub_roots
        _ ≤ g.roots.card := Multiset.toFinset_card_le _
        _ ≤ g.natDegree := Polynomial.card_roots' g
        _ ≤ k := hg_deg
    let c (i : I) : ℕ :=
      contactVal (quadShift (nodeL i) (wordL i) R) -
        min 1 (contactVal (quadShift (nodeL i) (wordL i) R) / 4)
    let m_comb (i : I) : ℤ := α * (m i : ℤ) + β * (c i : ℤ)
    have hj := johnson_linear_quad_bound S' hit k hdist m_comb w a b hb0 hpt
    have hhit_ge : (S'.card : ℤ) * (T : ℤ) ≤ ∑ γ ∈ S', ((hit γ).card : ℤ) := by
      have h1 : ∀ γ ∈ S', (T : ℤ) ≤ ((hit γ).card : ℤ) := fun γ hγ => by
        dsimp only [hit]; rw [dif_pos (hS'Γ γ hγ)]
        exact_mod_cast (F.mark γ (hS'Γ γ hγ)).bad.agreement
      have h2 := Finset.sum_le_sum h1
      rwa [Finset.sum_const, nsmul_eq_mul] at h2
    have hcomb_le : ∑ γ ∈ S', ∑ i ∈ hit γ, m_comb i ≤
        (S'.card : ℤ) * (α * ((W_use - 1 : ℕ) : ℤ) +
          β * (((trueWt k R hRprim.1).toNat - (k - 3) : ℕ) : ℤ)) := by
      have h1 : ∀ γ ∈ S', ∑ i ∈ hit γ, m_comb i ≤
          α * ((W_use - 1 : ℕ) : ℤ) + β * (((trueWt k R hRprim.1).toNat - (k - 3) : ℕ) : ℤ) := by
        intro γ hγ
        have hγlo := hS'sub hγ
        have hγns := (Finset.mem_filter.mp hγlo).1
        have hγΓ := hS'Γ γ hγ
        have hm_lt : ∑ i ∈ hit γ, m i < W_use := (Finset.mem_filter.mp hγlo).2
        have hm_le : ∑ i ∈ hit γ, (m i : ℤ) ≤ ((W_use - 1 : ℕ) : ℤ) := by
          have : ∑ i ∈ hit γ, m i ≤ W_use - 1 := by omega
          exact_mod_cast this
        have hdRdW_ne : evalAt3 (MvPolynomial.pderiv 3 R) (liftPoly (F.scalar γ)) ≠ 0 := by
          have hne5 : MvPolynomial.eval (staticJetPoint5 M_mod F γ)
              (MvPolynomial.pderiv (3 : Fin 4).castSucc (jetPolys3ToPoly5s R)) ≠ 0 :=
            (Finset.mem_filter.mp hγns).2
          rw [pderiv_jetPolys3ToPoly5s] at hne5
          exact mt (eval_staticJetPoint5_jetPolys3ToPoly5s_eq_zero_iff M_mod F γ _).mpr hne5
        have hc_le_nat : ∑ i ∈ hit γ, c i ≤ (trueWt k R hRprim.1).toNat - (k - 3) := by
          dsimp only [hit]; rw [dif_pos hγΓ]
          exact sum_c_chain_le_zero_pole hk3 wordL hRprim.1 hWR_ge (liftPoly (F.scalar γ))
            (hdeg_mark γ hγΓ) hdRdW_ne (F.mark γ hγΓ).bad.support (fun i hi => by
              dsimp only [liftPoly, nodeL, wordL]
              rw [Polynomial.eval_map_apply, (F.mark γ hγΓ).scalar_hits i hi])
        have hc_le : ∑ i ∈ hit γ, (c i : ℤ) ≤ (((trueWt k R hRprim.1).toNat - (k - 3) : ℕ) : ℤ) := by
          exact_mod_cast hc_le_nat
        dsimp only [m_comb]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have hαm := mul_le_mul_of_nonneg_left hm_le hα0
        have hβc := mul_le_mul_of_nonneg_left hc_le hβ0
        linarith
      have h2 := Finset.sum_le_sum h1
      rwa [Finset.sum_const, nsmul_eq_mul] at h2
    have hmul_ab : (a - b) * ((S'.card : ℤ) * (T : ℤ)) ≤ (a - b) * (∑ γ ∈ S', ((hit γ).card : ℤ)) :=
      mul_le_mul_of_nonneg_left hhit_ge (by omega)
    rw [hS'card] at hj hmul_ab hcomb_le
    linarith
  -- Combine `Γ_R = Γ_sing ∪ Γ_hi ∪ Γ_lo`
  have hsub_union : Γ_R ⊆ Γ_sing ∪ (Γ_hi ∪ Γ_lo) := fun γ hγ => by
    by_cases h1 : MvPolynomial.eval (staticJetPoint5 M_mod F γ) (MvPolynomial.pderiv 3 R5) = 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ, h1⟩)
    · apply Finset.mem_union_right
      have hns : γ ∈ Γ_ns := Finset.mem_filter.mpr ⟨hγ, h1⟩
      by_cases h2 : W_use ≤ ∑ i ∈ hit γ, m i
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hns, h2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hns, by omega⟩)
  have hcard_le : (Γ_R.card : ℚ) ≤ (Γ_sing.card : ℚ) + (Γ_hi.card : ℚ) + (Γ_lo.card : ℚ) := by
    have h1 : Γ_R.card ≤ Γ_sing.card + (Γ_hi.card + Γ_lo.card) :=
      (Finset.card_le_card hsub_union).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    have hq : (Γ_R.card : ℚ) ≤ (Γ_sing.card : ℚ) + ((Γ_hi.card : ℚ) + (Γ_lo.card : ℚ)) := by
      exact_mod_cast h1
    linarith
  have hlo_q : (Γ_lo.card : ℚ) ≤ (N_cut : ℚ) := by exact_mod_cast hlo_le
  linarith

end ZeroPoleCardBounds

end
end Koala7065.QuadZeroPole
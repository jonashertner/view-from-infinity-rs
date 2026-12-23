import ProximityPrize.SubmissionLower.QuadSupportTraj7065

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

/-!
# Order-3 `A^3` Support-Chart Closure (`QuadSupport7065.lean`)

Closes the entire Order-3 `W`-linear support-chart region (`2 <= rb`, `3 <= rj <= 4`, `1 <= deg_W R`)
across all Range 2 heights (`201 <= M.overhead <= 3,849`) using the simultaneous 2D support cap
`supportCap4 (rb + k * (rb - 1)) (rj + k * (rj - 2))`:

- Singular chart `Gamma_sing` (`a(Y, Z) = 0`): `graph_surface2_in_A4_bound` with `P_R = (max rb rj, rj, rc, rd)`
  and `Q_a = (rb - 1, rj - 3, 0, 0)` (`<= 14 T` across all target boxes).
- Regular chart `Gamma_reg` (`a(Y, Z) != 0`):
  - Branch 1 (`prolong3 a Fp (k + 1) = 0`): `dim = 3` char-`p` trajectory (`invariant_trajectory_char_p_A3`
    triple-cut) + `threefold_family_count_param` (`<= 1 + 14 * M4 C_P C_P ray1 <= supportRegBound`).
  - Branch 2 (`prolong3 a Fp (k + 1) != 0`): UFD `z`-free factorization `Sfacs`, splitting into
    `S_inv` (`dim = 2` char-`p` trajectory + `surface_family_count_param` with per-factor `exactCap4 S`
    linearity) and `S_noninv` (`divisorBound4_poly4` + finite-length iterated-flow dichotomy:
    high-length `Cstat k <= len` via `static_curve_count_of_mem`, escape `flowA3^[m] S notin C` via
    `curve_proper_cut_count` with `scaleCap4 len C_P`, and `flowA3`-invariant curves via `dim = 1`
    char-`p` trajectory + `curve_family_count_param` / `static_curve_count_constY`).
- Certified Range 2 corollaries for `T = T7000 = 178,808`, `201 <= M.overhead <= 3,849`:
  - `quad_support_rb12_rj4_le_7065`: `2 <= rb <= 12, 3 <= rj <= 4` -> `<= 147,400 T` (`<< 269,648 T`)
  - `quad_support_rb15_rj4_le_7065`: `2 <= rb <= 15, 3 <= rj <= 4` -> `<= 191,700 T` (`<< 269,648 T`)
  - `quad_support_rb45_rj3_le_7065`: `2 <= rb <= 45, rj = 3` -> `<= 160,350 T` (`<< 269,648 T`)
-/

namespace Koala7065.QuadSupport

open Polynomial MvPolynomial Finset
open K1 (I K node)
open K1_14 (L liftPoly)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 jetPoint)
open Koala7000.Bezout3Cap (pointKer4 LengthAt4 DimLE4 dimLE4_bot dimLE4_of_le dimLE4_after_section
  one_le_lengthAt4)
open Koala7014.Bezout4Cap (Cap4 Class4 Chamber4 HasCap4 leCap4 leClass4 addCap4 addClass4 scaleCap4 zeroCap4
  unitCap4 unitClass4 UClass4 J0Class4 Y0Class4 ray1 ray3 J4 M4 I4 J4Z M4Z cap4Z
  chamber4_zero chamber4_unit chamber4_U chamber4_J0 chamber4_Y0 chamber4_ray1 chamber4_ray3
  chamber4_add chamber4_scale leCap4_refl leCap4_trans leClass4_refl M4_diag M4_symm12 M4_symm23
  M4_add_left M4_scale_left M4_nonneg M4_mono J4_nonneg J4_mono CoversCoords4 coversCoords4_of_unit
  hasCap4_mono hasCap4_C hasCap4_sub hasCap4_X_0 hasCap4_X_3 mixedDeg4 mixedDeg4_nonneg
  properCut4_poly4 divisorBound4_poly4 curveDeg4 curveDeg4_scale curveDeg4_mono)
open Koala7000.StaticDiff (n7000 b7000 T7000 Cstat IsZFree isZFree_zero isZFree_C isZFree_add isZFree_mul
  staticJetPoint staticJetPoint_injOn polyJetPoint dX dX_C pderivX_X leClass4_mk
  mixedDeg4_curve_eq_curveDeg4_at static_curve_count_constY static_curve_count_of_mem
  curve_proper_cut_count natDegree_affineHilbertPolynomial_ext5_eq dimLE4_iff_hilbert_le
  natDegree_ext5_principalCut one_le_curveDeg4_J0_of_vertical)
open Koala7000.StaticSurface (coeffPoint jetCoeffAlgHom satBy le_satBy not_mem_associatedPrimes_satBy
  exists_scalar_making_unit affineDegree_le_linear_cut_of_nzd mccoy_nzd_LX exists_t2_nzd_Lt
  mixedDeg4_empty_eq_finrank mixedDeg4_satBy_le staticSurfaceIdeal staticSurfaceIdeal_isPrime_and_dim
  mixedDeg4_staticSurfaceIdeal_le exactCap4 chamber4_exactCap4 hasCap4_exactCap4
  leCap4_exactCap4_of_hasCap4 exactCap4_mul)
open Koala7065.QuadJetBase (Cap5 Class5 Chamber5 HasCap5 leCap5 addCap5 unitCap5 Poly5s IsZFree5
  emb4to5 polyJetPoint5 staticJetPoint5)
open Koala7065.Bezout5Cap (MV4Z MV4 MV4_mono MV4_nonneg)
open Koala7065.GraphSurface2InA4 (TrueWeightLT5 IsFree5 varCoeff5 isFree5_varCoeff5
  family_incidence_bound_param eval_fixedCoefficientEvaluation_coeffPoint_param
  curve_family_count_param surface_family_count_param
  total5 mix5 ray5 chamber5_ray5 graph_surface2_in_A4_bound)
open scoped Polynomial BigOperators

noncomputable section

local instance instCommRingPoly4SupportMain : CommRing Poly4 := inferInstance
local instance instCommRingPoly5sSupportMain : CommRing Poly5s := inferInstance

/-! ### Section 1: Exact `supportCap4` Volume Formulas & Branch-1 Comparison -/

lemma J4_supportCap4 (D U : ℕ) :
    J4 (supportCap4 D U) =
      6 * (((U + 1) / 2 : ℕ) : ℤ) ^ 2 *
        (((max D (2 * ((U + 1) / 2)) : ℕ) : ℤ) - (((U + 1) / 2 : ℕ) : ℤ)) := by
  unfold J4 J4Z supportCap4
  dsimp only
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  push_cast
  ring

lemma M4_supportCap4_ray1 (D U : ℕ) :
    M4 (supportCap4 D U) (supportCap4 D U) ray1 = 2 * (((U + 1) / 2 : ℕ) : ℤ) ^ 2 := by
  unfold M4 M4Z cap4Z supportCap4 ray1
  dsimp only
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  push_cast
  ring

lemma M4_supportCap4_ray3 (D U : ℕ) :
    M4 (supportCap4 D U) (supportCap4 D U) ray3 =
      4 * (((U + 1) / 2 : ℕ) : ℤ) *
        (((max D (2 * ((U + 1) / 2)) : ℕ) : ℤ) - (((U + 1) / 2 : ℕ) : ℤ)) := by
  unfold M4 M4Z cap4Z supportCap4 ray3
  dsimp only
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  push_cast
  ring

/-- Regular-chart support-cap bound `supportRegBound rb rj k`. -/
def supportRegBound (rb rj k : ℕ) : ℚ :=
  let L := rb + k * (rb - 1)
  let U := rj + k * (rj - 2)
  let C_P := supportCap4 L U
  (J4 C_P : ℚ) + (L : ℚ) + 6 * (M4 C_P C_P ray1 : ℚ) + (M4 C_P C_P ray3 : ℚ)

lemma branch1_le_supportRegBound {rb rj k : ℕ} (_hrb : 2 ≤ rb) (hrj : 3 ≤ rj) (hk : 3 ≤ k) :
    let L := rb + k * (rb - 1)
    let U := rj + k * (rj - 2)
    let C_P := supportCap4 L U
    1 + 14 * (M4 C_P C_P ray1 : ℚ) ≤ supportRegBound rb rj k := by
  dsimp only [supportRegBound]
  set L := rb + k * (rb - 1)
  set U := rj + k * (rj - 2)
  set h : ℕ := (U + 1) / 2
  set d : ℕ := max L (2 * h)
  have hU6 : 6 ≤ U := by
    have : 3 * 1 ≤ k * (rj - 2) := Nat.mul_le_mul hk (by omega)
    dsimp only [U]; omega
  have hh3 : 3 ≤ h := by dsimp only [h]; omega
  have hd2h : 2 * h ≤ d := le_max_right L (2 * h)
  have hJ4 : (J4 (supportCap4 L U) : ℚ) = 6 * (h : ℚ) ^ 2 * ((d : ℚ) - (h : ℚ)) := by
    have := J4_supportCap4 L U; exact_mod_cast this
  have hM1 : (M4 (supportCap4 L U) (supportCap4 L U) ray1 : ℚ) = 2 * (h : ℚ) ^ 2 := by
    have := M4_supportCap4_ray1 L U; exact_mod_cast this
  have hM3 : (M4 (supportCap4 L U) (supportCap4 L U) ray3 : ℚ) = 4 * (h : ℚ) * ((d : ℚ) - (h : ℚ)) := by
    have := M4_supportCap4_ray3 L U; exact_mod_cast this
  rw [hJ4, hM1, hM3]
  have hhQ : (3 : ℚ) ≤ (h : ℚ) := by exact_mod_cast hh3
  have hdQ : (h : ℚ) ≤ (d : ℚ) - (h : ℚ) := by
    have : h + h ≤ d := by omega
    have hq : (h : ℚ) + (h : ℚ) ≤ (d : ℚ) := by exact_mod_cast this
    linarith
  have hLnn : (0 : ℚ) ≤ (L : ℚ) := Nat.cast_nonneg L
  have h1 : (18 : ℚ) * (h : ℚ) ^ 2 ≤ 6 * (h : ℚ) ^ 2 * ((d : ℚ) - (h : ℚ)) := by nlinarith
  have h2 : (1 : ℚ) ≤ 4 * (h : ℚ) * ((d : ℚ) - (h : ℚ)) := by nlinarith
  nlinarith

/-! ### Section 2: `dim = 2` Degree Lower Bound & `dim = 3` Polynomial-Family Incidence Bound -/

/-- Any proper ideal of `MvPolynomial σ F` with affine Hilbert polynomial of degree `2`
has `1 ≤ affineDegree I` (via the 2nd finite difference `P(N+2) - 2*P(N+1) + P(N) = 2 * coeff 2`). -/
lemma one_le_affineDegree_of_natDegree_eq_two {F σ : Type*} [Field F] [Finite σ]
    {I : Ideal (MvPolynomial σ F)} (hI : I ≠ ⊤)
    (hdeg : (MvPolynomial.affineHilbertPolynomial I).natDegree = 2) :
    (1 : ℚ) ≤ MvPolynomial.affineDegree I := by
  set P := MvPolynomial.affineHilbertPolynomial I
  obtain ⟨N, hN⟩ := MvPolynomial.exists_eval_affineHilbertPolynomial I
  have h0 := hN N le_rfl
  have h1 := hN (N + 1) (Nat.le_succ N)
  have h2 := hN (N + 2) (by omega)
  have hquad : ∀ x : ℚ, P.eval x = P.coeff 0 + P.coeff 1 * x + P.coeff 2 * x ^ 2 := by
    intro x
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow, hdeg]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, pow_zero, pow_one, mul_one]
  have hdiff : 2 * P.coeff 2 =
      ((MvPolynomial.affineHilbertFunction I (N + 2) : ℤ) -
        2 * (MvPolynomial.affineHilbertFunction I (N + 1) : ℤ) +
        (MvPolynomial.affineHilbertFunction I N : ℤ) : ℤ) := by
    have e0 := hquad (N : ℚ); rw [h0] at e0
    have e1 := hquad ((N + 1 : ℕ) : ℚ); rw [h1, Nat.cast_add, Nat.cast_one] at e1
    have e2 := hquad ((N + 2 : ℕ) : ℚ); rw [h2, Nat.cast_add, Nat.cast_ofNat] at e2
    push_cast; linarith
  have hpos : 0 < P.coeff 2 := by
    have := MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos hI
    rwa [Polynomial.leadingCoeff, hdeg] at this
  set mZ : ℤ := (MvPolynomial.affineHilbertFunction I (N + 2) : ℤ) -
      2 * (MvPolynomial.affineHilbertFunction I (N + 1) : ℤ) +
      (MvPolynomial.affineHilbertFunction I N : ℤ)
  have hmZ_pos : (0 : ℤ) < mZ := by
    have : (0 : ℚ) < (mZ : ℚ) := by rw [← hdiff]; linarith
    exact_mod_cast this
  have hmZ_ge1 : (1 : ℚ) ≤ (mZ : ℚ) := by
    have : (1 : ℤ) ≤ mZ := by omega
    exact_mod_cast this
  rw [MvPolynomial.affineDegree, hdeg, show Nat.factorial 2 = 2 by decide, Nat.cast_ofNat,
    Polynomial.leadingCoeff, hdeg, hdiff]
  exact hmZ_ge1

/-- 3D polynomial-family incidence bound (`|Γ0| <= 1 + 14 * affineDegree A`). -/
lemma threefold_family_count_param {h_cap T : ℕ} {u del} (M : P1.ModelAt h_cap u del)
    {Γ : Finset K} (F : P1.FamilyAt T M Γ)
    (hT_lt : n7000 + 2 * (b7000 + M.overhead.toNat) < 3 * T)
    (hkT : b7000 + M.overhead.toNat < T)
    {A : Ideal (MvPolynomial (Fin (b7000 + M.overhead.toNat + 1)) BaseField)}
    (hA : A.IsPrime) (hdim : (MvPolynomial.affineHilbertPolynomial A).natDegree = 3)
    {Γ0 : Finset K} (hsub : Γ0 ⊆ Γ)
    (honA : ∀ γ ∈ Γ0, coeffPoint M F (b7000 + M.overhead.toNat) γ ∈ MvPolynomial.zeroLocus BaseField A) :
    (Γ0.card : ℚ) ≤ 1 + 14 * MvPolynomial.affineDegree A := by
  classical
  let k := b7000 + M.overhead.toNat
  have hdeg_le : ∀ γ ∈ Γ, (liftPoly (F.scalar γ)).natDegree ≤ k := fun γ hγ => by
    have hm := (F.mark γ hγ).scalar_degree
    rw [liftPoly, Polynomial.natDegree_map]
    rcases hm with h0 | hle
    · simp [h0]
    · have hk_val : (P1.k : ℤ) - 1 = (b7000 : ℤ) := by decide
      omega
  have hinc := family_incidence_bound_param M F hT_lt hkT hsub
    (by linarith [MvPolynomial.affineDegree_nonneg A]) (B := 7 * MvPolynomial.affineDegree A)
    fun x a ⟨γ0, hγ0, hne⟩ => by
    let cut := MvPolynomial.fixedCoefficientEvaluation (k + 1) (algebraMap L BaseField x) (algebraMap L BaseField a)
    have hcut_not : cut ∉ A := fun hmem => by
      have h0 := honA γ0 hγ0 cut hmem
      change MvPolynomial.eval (coeffPoint M F k γ0) cut = 0 at h0
      rw [eval_fixedCoefficientEvaluation_coeffPoint_param M F γ0 (hdeg_le γ0 (hsub hγ0)) x a] at h0
      exact hne (sub_eq_zero.mp ((map_eq_zero_iff _ (RingHom.injective (algebraMap L BaseField))).mp h0))
    let J := A ⊔ Ideal.span {cut}
    have hcut_deg : cut.totalDegree ≤ 1 := MvPolynomial.totalDegree_fixedCoefficientEvaluation_le _ _ _
    let H := Γ0.filter fun γ => (liftPoly (F.scalar γ)).eval x = a
    let Ts := J.minimalPrimesFinset
    have hcov : H ⊆ Ts.biUnion fun B => H.filter fun γ => coeffPoint M F k γ ∈ MvPolynomial.zeroLocus BaseField B := by
      intro γ hγ; obtain ⟨hγ0', hev⟩ := Finset.mem_filter.mp hγ
      have hzero : coeffPoint M F k γ ∈ MvPolynomial.zeroLocus BaseField J := by
        rw [MvPolynomial.mem_zeroLocus_sup_span_singleton_iff]
        refine ⟨honA γ hγ0', ?_⟩
        change MvPolynomial.eval (coeffPoint M F k γ) cut = 0
        rw [eval_fixedCoefficientEvaluation_coeffPoint_param M F γ (hdeg_le γ (hsub hγ0')) x a, hev, sub_self, map_zero]
      obtain ⟨B, hB, hxB⟩ := MvPolynomial.exists_retainedMinimalPrime_of_mem_zeroLocus J 1 _ hzero (by simp)
      exact Finset.mem_biUnion.mpr ⟨B, Ideal.mem_minimalPrimesFinset.mpr (Ideal.mem_retainedMinimalPrimes.mp hB).1,
        Finset.mem_filter.mpr ⟨hγ, hxB⟩⟩
    have hcard_le : (H.card : ℚ) ≤
        ∑ B ∈ Ts, ((H.filter fun γ => coeffPoint M F k γ ∈ MvPolynomial.zeroLocus BaseField B).card : ℚ) := by
      exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    refine hcard_le.trans ?_
    calc ∑ B ∈ Ts, ((H.filter fun γ => coeffPoint M F k γ ∈ MvPolynomial.zeroLocus BaseField B).card : ℚ)
        ≤ ∑ B ∈ Ts, 7 * MvPolynomial.affineDegree B := by
          refine Finset.sum_le_sum fun B hB => ?_
          have hBm : J.IsMinimalPrime B := Ideal.mem_minimalPrimesFinset.mp hB
          have hdB := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hcut_not hBm
          have hB2 : (MvPolynomial.affineHilbertPolynomial B).natDegree = 2 := by omega
          have hsubB : H.filter (fun γ => coeffPoint M F k γ ∈ MvPolynomial.zeroLocus BaseField B) ⊆ Γ :=
            (Finset.filter_subset _ H).trans ((Finset.filter_subset _ Γ0).trans hsub)
          have hcnt := surface_family_count_param M F hT_lt hkT hBm.isPrime hB2 hsubB
            (fun γ hγ => (Finset.mem_filter.mp hγ).2)
          have h1B : (1 : ℚ) ≤ MvPolynomial.affineDegree B :=
            one_le_affineDegree_of_natDegree_eq_two hBm.isPrime.ne_top hB2
          linarith
      _ = 7 * ∑ B ∈ Ts, MvPolynomial.affineDegree B := (Finset.mul_sum _ _ _).symm
      _ ≤ 7 * MvPolynomial.affineDegree A := by
          have hsum := MvPolynomial.principalCut_sum_affineDegree_minimalPrimes_le hcut_not hcut_deg
          simpa using mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℚ) ≤ 7)
  linarith

/-! ### Section 3: Finite-Length `Poly4` Iterated-Flow Dichotomy -/

/-- Polymorphic finite-length local annihilation lemma (avoids `OreLocalization` diamonds on `Poly4`). -/
private lemma exists_mul_pow_mem_of_length_gen {R : Type*} [CommRing R]
    {J C : Ideal R} [hC : C.IsPrime]
    (hfin : Module.length (Localization.AtPrime C)
      (Localization.AtPrime C ⧸ J.map (algebraMap R (Localization.AtPrime C))) ≠ ⊤)
    {h : R} (hh : h ∈ C) :
    ∃ s : R, s ∉ C ∧
      s * h ^ (Module.length (Localization.AtPrime C)
        (Localization.AtPrime C ⧸ J.map (algebraMap R (Localization.AtPrime C)))).toNat ∈ J := by
  let R_C := Localization.AtPrime C
  let ι : R →+* R_C := algebraMap R R_C
  let JC : Ideal R_C := J.map ι
  let mC : Ideal R_C := IsLocalRing.maximalIdeal R_C
  have hFL : IsFiniteLength R_C (R_C ⧸ JC) := Module.length_ne_top_iff.mp hfin
  obtain ⟨s, hs_bot, hs_top⟩ := isFiniteLength_iff_exists_compositionSeries.mp hFL
  have hs_len : (s.length : ℕ∞) = Module.length R_C (R_C ⧸ JC) := Module.length_compositionSeries s hs_bot hs_top
  have hL : s.length = (Module.length R_C (R_C ⧸ JC)).toNat := by rw [← hs_len]; simp
  have hstep : ∀ (i : Fin s.length) (a : R_C), a ∈ mC → ∀ x ∈ s i.succ, a • x ∈ s i.castSucc := by
    intro i a ha x hx
    by_contra hnot
    have hcov : s i.castSucc ⋖ s i.succ := s.step i
    have hlt : s i.castSucc < s i.castSucc ⊔ Submodule.span R_C {a • x} := by
      refine lt_of_le_of_ne le_sup_left fun heq => hnot ?_
      rw [heq]; exact Submodule.mem_sup_right (Submodule.subset_span rfl)
    have hle : s i.castSucc ⊔ Submodule.span R_C {a • x} ≤ s i.succ :=
      sup_le hcov.le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ((s i.succ).smul_mem a hx)))
    have heq_top : s i.castSucc ⊔ Submodule.span R_C {a • x} = s i.succ :=
      (hcov.eq_or_eq hlt.le hle).resolve_left hlt.ne'
    have hx_mem : x ∈ s i.castSucc ⊔ Submodule.span R_C {a • x} := heq_top ▸ hx
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hx_mem
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
    have hsub : (1 - r * a) • x = y := by
      rw [sub_smul, one_smul, mul_smul]; exact sub_eq_of_eq_add hyz.symm
    have hra : r * a ∈ mC := Ideal.mul_mem_left mC r ha
    have hu : IsUnit (1 - r * a) := by
      by_contra hnu
      have h1ra : 1 - r * a ∈ mC := (IsLocalRing.mem_maximalIdeal (1 - r * a)).mpr hnu
      have h1 : (1 : R_C) ∈ mC := by have := mC.add_mem h1ra hra; rwa [sub_add_cancel] at this
      exact (IsLocalRing.maximalIdeal.isMaximal R_C).ne_top (Ideal.eq_top_of_isUnit_mem mC h1 isUnit_one)
    obtain ⟨u, hu_eq⟩ := hu
    have hx_in : x ∈ s i.castSucc := by
      have h1 : ((u⁻¹ : R_Cˣ) : R_C) • ((1 - r * a) • x) ∈ s i.castSucc := by
        rw [hsub]; exact (s i.castSucc).smul_mem _ hy
      rwa [smul_smul, ← hu_eq, Units.inv_mul, one_smul] at h1
    exact hnot ((s i.castSucc).smul_mem a hx_in)
  have hpow_step : ∀ k : ℕ, k ≤ s.length → ∀ a ∈ mC, ∀ x : R_C ⧸ JC,
      a ^ k • x ∈ s ⟨s.length - k, by omega⟩ := by
    intro k
    induction k with
    | zero =>
      intro _ _ _ x; simp only [Nat.sub_zero]
      have hlast : s ⟨s.length, Nat.lt_succ_self _⟩ = ⊤ := hs_top; rw [hlast]; trivial
    | succ k ih =>
      intro hk a ha x
      have hx' : a ^ k • x ∈ s ⟨s.length - k, by omega⟩ := ih (by omega) a ha x
      let idx : Fin s.length := ⟨s.length - (k + 1), by omega⟩
      have hsucc : idx.succ = ⟨s.length - k, by omega⟩ := by ext; dsimp [idx]; omega
      have hcast : idx.castSucc = ⟨s.length - (k + 1), by omega⟩ := by ext; rfl
      rw [pow_succ', mul_smul, ← hcast]
      exact hstep idx a ha (a ^ k • x) (hsucc ▸ hx')
  have hh_mC : ι h ∈ mC := by
    dsimp only [mC]; rw [← Localization.AtPrime.map_eq_maximalIdeal (I := C)]
    exact Ideal.mem_map_of_mem ι hh
  have hzero : ι h ^ s.length • (1 : R_C ⧸ JC) = 0 := by
    have hmem := hpow_step s.length le_rfl (ι h) hh_mC 1
    have h0 : s ⟨s.length - s.length, by omega⟩ = ⊥ := by simp only [Nat.sub_self]; exact hs_bot
    rw [h0, Submodule.mem_bot] at hmem; exact hmem
  have hmemJC : ι (h ^ s.length) ∈ JC := by
    rw [map_pow]
    have hq : Ideal.Quotient.mk JC (ι h ^ s.length) = 0 := by
      have h1 : ι h ^ s.length • (Ideal.Quotient.mkₐ R_C JC 1) = 0 := hzero
      rw [← map_smul, smul_eq_mul, mul_one] at h1; exact h1
    exact Ideal.Quotient.eq_zero_iff_mem.mp hq
  obtain ⟨⟨⟨j, hj⟩, t⟩, heq⟩ := (IsLocalization.mem_map_algebraMap_iff C.primeCompl R_C).mp hmemJC
  have hEq : ι (h ^ s.length * t.1) = ι j := by rw [map_mul]; exact heq
  obtain ⟨u, hu⟩ := (IsLocalization.eq_iff_exists C.primeCompl R_C).mp hEq
  refine ⟨u.1 * t.1, fun hmem => (hC.mem_or_mem hmem).elim u.2 t.2, ?_⟩
  rw [← hL]
  have : u.1 * t.1 * h ^ s.length = u.1 * j := by linear_combination hu
  rw [this]; exact Ideal.mul_mem_left J u.1 hj

private lemma flowA3_iter_add (a Fp : Poly4) : ∀ (n : ℕ) (f g : Poly4),
    (flowA3 a Fp)^[n] (f + g) = (flowA3 a Fp)^[n] f + (flowA3 a Fp)^[n] g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      flowA3_iter_add a Fp n f g, flowA3_add]

private lemma flowA3_iter_zero (a Fp : Poly4) : ∀ n : ℕ, (flowA3 a Fp)^[n] 0 = 0
  | 0 => rfl
  | n + 1 => by rw [Function.iterate_succ_apply', flowA3_iter_zero a Fp n, flowA3_zero]

private lemma flowA3_iter_leibniz (a Fp : Poly4) : ∀ (n : ℕ) (u v : Poly4),
    (flowA3 a Fp)^[n] (u * v) =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : Poly4) * (flowA3 a Fp)^[i] u * (flowA3 a Fp)^[n - i] v
  | 0, u, v => by simp
  | n + 1, u, v => by
    rw [Function.iterate_succ_apply', flowA3_iter_leibniz a Fp n u v, flowA3_sum]
    have hterm : ∀ i ∈ Finset.range (n + 1),
        flowA3 a Fp ((n.choose i : Poly4) * (flowA3 a Fp)^[i] u * (flowA3 a Fp)^[n - i] v) =
          (n.choose i : Poly4) * (flowA3 a Fp)^[i + 1] u * (flowA3 a Fp)^[n - i] v +
          (n.choose i : Poly4) * (flowA3 a Fp)^[i] u * (flowA3 a Fp)^[n - i + 1] v := fun i _ => by
      rw [mul_assoc, flowA3_mul, show (n.choose i : Poly4) = MvPolynomial.C (n.choose i : BaseField) by simp,
        flowA3_C, show dX (n.choose i : BaseField) = 0 by
          have h : (n.choose i : BaseField) = algebraMap (Polynomial L) BaseField (Polynomial.C (n.choose i : L)) := by simp
          rw [h, dX_C],
        map_zero, mul_zero, mul_zero, add_zero, flowA3_mul,
        ← Function.iterate_succ_apply' (flowA3 a Fp) i u, ← Function.iterate_succ_apply' (flowA3 a Fp) (n - i) v]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hS1 : ∑ i ∈ Finset.range (n + 1), (n.choose i : Poly4) * (flowA3 a Fp)^[i + 1] u * (flowA3 a Fp)^[n - i] v =
        ∑ j ∈ Finset.range (n + 2),
          (if j = 0 then (0 : Poly4) else (n.choose (j - 1) : Poly4) * (flowA3 a Fp)^[j] u * (flowA3 a Fp)^[n + 1 - j] v) := by
      conv_rhs => rw [Finset.sum_range_succ', ite_eq_left rfl, add_zero]
      refine Finset.sum_congr rfl fun i _ => by simp
    have hS2 : ∑ i ∈ Finset.range (n + 1), (n.choose i : Poly4) * (flowA3 a Fp)^[i] u * (flowA3 a Fp)^[n - i + 1] v =
        ∑ j ∈ Finset.range (n + 2),
          (if j = n + 1 then (0 : Poly4) else (n.choose j : Poly4) * (flowA3 a Fp)^[j] u * (flowA3 a Fp)^[n + 1 - j] v) := by
      conv_rhs => rw [Finset.sum_range_succ, ite_eq_left rfl, add_zero]
      refine Finset.sum_congr rfl fun i hi => by
        have hlt : i < n + 1 := Finset.mem_range.mp hi
        rw [ite_eq_right (by omega), show n - i + 1 = n + 1 - i by omega]
    rw [hS1, hS2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    cases j with
    | zero => simp
    | succ j =>
      by_cases hjn : j = n
      · subst hjn; simp
      · rw [ite_eq_right (Nat.succ_ne_zero j), ite_eq_right (by omega), Nat.succ_sub_one,
          Nat.choose_succ_succ, Nat.cast_add]; ring

private lemma flowA3_iter_pow_sub_factorial_mem {a Fp : Poly4} {C : Ideal Poly4} {h : Poly4} (hh : h ∈ C) :
    ∀ n : ℕ, (∀ j < n, (flowA3 a Fp)^[j] (h ^ n) ∈ C) ∧
      (flowA3 a Fp)^[n] (h ^ n) - (n.factorial : Poly4) * (flowA3 a Fp h) ^ n ∈ C
  | 0 => ⟨fun _ hj => (Nat.not_lt_zero _ hj).elim, by simp⟩
  | n + 1 => by
    obtain ⟨ih_lt, ih_eq⟩ := flowA3_iter_pow_sub_factorial_mem hh n
    constructor
    · intro j hj
      rw [pow_succ', flowA3_iter_leibniz]
      refine Ideal.sum_mem C fun i hi => ?_
      have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      cases i with
      | zero => simp only [Function.iterate_zero, id_eq]; exact Ideal.mul_mem_right _ C (Ideal.mul_mem_left C _ hh)
      | succ i => exact Ideal.mul_mem_left C _ (ih_lt (j - (i + 1)) (by omega))
    · rw [pow_succ', flowA3_iter_leibniz, Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Function.iterate_zero, id_eq, Nat.sub_zero]
      have h0 : h * (flowA3 a Fp)^[n + 1] (h ^ n) ∈ C := Ideal.mul_mem_right _ C hh
      rw [Finset.sum_range_succ']
      simp only [Nat.zero_add, Nat.choose_one_right, Function.iterate_one, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      have htail : ∑ k ∈ Finset.range n,
          ((n + 1).choose (k + 1 + 1) : Poly4) * (flowA3 a Fp)^[k + 1 + 1] h * (flowA3 a Fp)^[n - (k + 1)] (h ^ n) ∈ C :=
        Ideal.sum_mem C fun k hk => Ideal.mul_mem_left C _ (ih_lt (n - (k + 1)) (by have := Finset.mem_range.mp hk; omega))
      have hmain : ((n + 1 : ℕ) : Poly4) * flowA3 a Fp h * (flowA3 a Fp)^[n] (h ^ n) -
          ((n + 1).factorial : Poly4) * (flowA3 a Fp h) ^ (n + 1) ∈ C := by
        have heq : ((n + 1 : ℕ) : Poly4) * flowA3 a Fp h * (flowA3 a Fp)^[n] (h ^ n) -
            ((n + 1).factorial : Poly4) * (flowA3 a Fp h) ^ (n + 1) =
            ((n + 1 : ℕ) : Poly4) * flowA3 a Fp h *
              ((flowA3 a Fp)^[n] (h ^ n) - (n.factorial : Poly4) * (flowA3 a Fp h) ^ n) := by
          rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']; ring
        rw [heq]; exact Ideal.mul_mem_left C _ ih_eq
      have htotal : (∑ k ∈ Finset.range n,
            ((n + 1).choose (k + 1 + 1) : Poly4) * (flowA3 a Fp)^[k + 1 + 1] h * (flowA3 a Fp)^[n - (k + 1)] (h ^ n)) +
          ((n + 1 : ℕ) : Poly4) * flowA3 a Fp h * (flowA3 a Fp)^[n] (h ^ n) + h * (flowA3 a Fp)^[n + 1] (h ^ n) -
          ((n + 1).factorial : Poly4) * (flowA3 a Fp h) ^ (n + 1) =
          (∑ k ∈ Finset.range n,
            ((n + 1).choose (k + 1 + 1) : Poly4) * (flowA3 a Fp)^[k + 1 + 1] h * (flowA3 a Fp)^[n - (k + 1)] (h ^ n)) +
          h * (flowA3 a Fp)^[n + 1] (h ^ n) +
          (((n + 1 : ℕ) : Poly4) * flowA3 a Fp h * (flowA3 a Fp)^[n] (h ^ n) -
            ((n + 1).factorial : Poly4) * (flowA3 a Fp h) ^ (n + 1)) := by ring
      rw [htotal]
      exact Ideal.add_mem C (Ideal.add_mem C htail h0) hmain

lemma hasCap2D_flowA3_iter {a Fp f : Poly4} {rb rj D U : ℕ}
    (hrb : 1 ≤ rb) (hrj : 3 ≤ rj)
    (ha : HasCap2D a (rb - 1) (rj - 3)) (hF : HasCap2D Fp rb rj) (hf : HasCap2D f D U) :
    ∀ n : ℕ, HasCap2D ((flowA3 a Fp)^[n] f) (D + n * (rb - 1)) (U + n * (rj - 2))
  | 0 => by simpa using hf
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    have ih := hasCap2D_flowA3_iter hrb hrj ha hF hf n
    exact hasCap2D_mono (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega)
      (hasCap2D_flowA3 hrb hrj ha hF ih)

lemma eval_flowA3_iter_polyJetPoint {a Fp : Poly4} (g : Polynomial L)
    (haZ : IsZFree a) (hFZ : IsZFree Fp)
    (hODE : MvPolynomial.eval (polyJetPoint g) a *
      algebraMap (Polynomial L) BaseField (Polynomial.derivative^[3] g) =
      MvPolynomial.eval (polyJetPoint g) (6 * Fp))
    {f : Poly4} (hfZ : IsZFree f) (hf0 : MvPolynomial.eval (polyJetPoint g) f = 0) :
    ∀ n : ℕ, IsZFree ((flowA3 a Fp)^[n] f) ∧ MvPolynomial.eval (polyJetPoint g) ((flowA3 a Fp)^[n] f) = 0
  | 0 => ⟨hfZ, hf0⟩
  | n + 1 => by
    obtain ⟨hZn, h0n⟩ := eval_flowA3_iter_polyJetPoint g haZ hFZ hODE hfZ hf0 n
    rw [Function.iterate_succ_apply']
    refine ⟨isZFree_flowA3 haZ hFZ hZn, ?_⟩
    have hd0 : dX (0 : BaseField) = 0 := by
      have h1 := dX_C (0 : L)
      rwa [Polynomial.C_0, map_zero] at h1
    rw [eval_flowA3_polyJetPoint g hODE hZn, h0n, hd0, mul_zero]

/-- **Iterated-Flow Dichotomy on `staticSurfaceIdeal S ⊔ ⟨flowA3 a Fp S⟩`:**
For any minimal prime `C` of `J_S := staticSurfaceIdeal S ⊔ ⟨flowA3 a Fp S⟩` with finite local length
`len = (LengthAt4 J_S C hCp).toNat < p7000`:
EITHER `C` is completely `flowA3 a Fp`-invariant (`∀ f ∈ C, flowA3 a Fp f ∈ C`),
OR some iterate `(flowA3 a Fp)^[m] S` (`2 ≤ m ≤ len + 1`) escapes `C`! -/
lemma flowA3_invariant_or_exists_iter_not_mem {a Fp S : Poly4} {C : Ideal Poly4} (hCp : C.IsPrime)
    (hmin : (staticSurfaceIdeal S ⊔ Ideal.span {flowA3 a Fp S}).IsMinimalPrime C)
    (hfin : LengthAt4 (staticSurfaceIdeal S ⊔ Ideal.span {flowA3 a Fp S}) C hCp ≠ ⊤)
    (hLlt : (LengthAt4 (staticSurfaceIdeal S ⊔ Ideal.span {flowA3 a Fp S}) C hCp).toNat < p7000) :
    (∀ f ∈ C, flowA3 a Fp f ∈ C) ∨
      (∃ m : ℕ, 2 ≤ m ∧ m ≤ (LengthAt4 (staticSurfaceIdeal S ⊔ Ideal.span {flowA3 a Fp S}) C hCp).toNat + 1 ∧
        (flowA3 a Fp)^[m] S ∉ C) := by
  classical
  let J := staticSurfaceIdeal S ⊔ Ideal.span {flowA3 a Fp S}
  set len := (LengthAt4 J C hCp).toNat
  by_cases hex : ∃ m : ℕ, 2 ≤ m ∧ m ≤ len + 1 ∧ (flowA3 a Fp)^[m] S ∉ C
  · exact Or.inr hex
  · left
    push Not at hex
    have hS_in : S ∈ C := hmin.1.2 (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert _ _)))
    have hX3_in : MvPolynomial.X 3 ∈ C := hmin.1.2 (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
    have hFS_in : flowA3 a Fp S ∈ C := hmin.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    have hS_all : ∀ r ≤ len + 1, (flowA3 a Fp)^[r] S ∈ C := fun r hr => by
      match r with
      | 0 => exact hS_in
      | 1 => simpa using hFS_in
      | r + 2 => exact hex (r + 2) (by omega) hr
    have hX3_all : ∀ r : ℕ, (flowA3 a Fp)^[r] (MvPolynomial.X 3) ∈ C := fun r => by
      cases r with
      | zero => exact hX3_in
      | succ r => rw [Function.iterate_succ_apply, flowA3_X3, flowA3_iter_zero]; exact C.zero_mem
    have hJ_all : ∀ g ∈ J, ∀ n ≤ len, (flowA3 a Fp)^[n] g ∈ C := by
      intro g hg
      have hJ_eq : J = Ideal.span ({S, MvPolynomial.X 3, flowA3 a Fp S} : Set Poly4) := by
        dsimp only [J, staticSurfaceIdeal]
        rw [← Ideal.span_union, Set.union_singleton, Set.insert_comm (flowA3 a Fp S) S,
          Set.pair_comm (flowA3 a Fp S) (MvPolynomial.X 3)]
      rw [hJ_eq] at hg
      refine Submodule.span_induction (p := fun u _ => ∀ n ≤ len, (flowA3 a Fp)^[n] u ∈ C) ?_ ?_ ?_ ?_ hg
      · rintro u (rfl | rfl | rfl) n hn
        · exact hS_all n (by omega)
        · exact hX3_all n
        · rw [← Function.iterate_succ_apply (flowA3 a Fp) n S]; exact hS_all (n + 1) (by omega)
      · intro n _; rw [flowA3_iter_zero]; exact C.zero_mem
      · intro x y _ _ hx hy n hn; rw [flowA3_iter_add]; exact C.add_mem (hx n hn) (hy n hn)
      · intro c x _ hx n hn
        rw [smul_eq_mul, flowA3_iter_leibniz]
        exact Ideal.sum_mem C fun i _ => Ideal.mul_mem_left C _ (hx (n - i) (by omega))
    intro h hh
    obtain ⟨s, hs_not, hsh⟩ := @exists_mul_pow_mem_of_length_gen Poly4 _ J C hCp hfin h hh
    have hmemC : (flowA3 a Fp)^[len] (s * h ^ len) ∈ C := hJ_all _ hsh len le_rfl
    rw [flowA3_iter_leibniz, Finset.sum_range_succ'] at hmemC
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Function.iterate_zero, id_eq, Nat.sub_zero] at hmemC
    obtain ⟨hpow_lt, hpow_eq⟩ := flowA3_iter_pow_sub_factorial_mem (a := a) (Fp := Fp) hh len
    have hrest : ∑ i ∈ Finset.range len,
        (len.choose (i + 1) : Poly4) * (flowA3 a Fp)^[i + 1] s * (flowA3 a Fp)^[len - (i + 1)] (h ^ len) ∈ C :=
      Ideal.sum_mem C fun i hi => Ideal.mul_mem_left C _ (hpow_lt (len - (i + 1)) (by have := Finset.mem_range.mp hi; omega))
    have hs_pow : s * (flowA3 a Fp)^[len] (h ^ len) ∈ C := by
      have : s * (flowA3 a Fp)^[len] (h ^ len) =
          ((∑ i ∈ Finset.range len, (len.choose (i + 1) : Poly4) * (flowA3 a Fp)^[i + 1] s * (flowA3 a Fp)^[len - (i + 1)] (h ^ len)) +
            s * (flowA3 a Fp)^[len] (h ^ len)) -
          (∑ i ∈ Finset.range len, (len.choose (i + 1) : Poly4) * (flowA3 a Fp)^[i + 1] s * (flowA3 a Fp)^[len - (i + 1)] (h ^ len)) := by ring
      rw [this]; exact Ideal.sub_mem C hmemC hrest
    have hfac_mem : s * ((len.factorial : Poly4) * (flowA3 a Fp h) ^ len) ∈ C := by
      have : s * ((len.factorial : Poly4) * (flowA3 a Fp h) ^ len) =
          s * (flowA3 a Fp)^[len] (h ^ len) - s * ((flowA3 a Fp)^[len] (h ^ len) - (len.factorial : Poly4) * (flowA3 a Fp h) ^ len) := by ring
      rw [this]; exact Ideal.sub_mem C hs_pow (Ideal.mul_mem_left C s hpow_eq)
    have hfac_only : (len.factorial : Poly4) * (flowA3 a Fp h) ^ len ∈ C := (hCp.mem_or_mem hfac_mem).resolve_left hs_not
    have hcharB : CharP BaseField p7000 := by
      have hK : CharP K p7000 := by unfold p7000; infer_instance
      have hL_ch : CharP L p7000 := charP_of_injective_algebraMap (algebraMap K L).injective p7000
      exact charP_of_injective_algebraMap (IsFractionRing.injective (Polynomial L) BaseField) p7000
    have hfac_ne : (len.factorial : BaseField) ≠ 0 := by
      intro h0
      have hdvd := (CharP.cast_eq_zero_iff BaseField p7000 len.factorial).mp h0
      have hle : p7000 ≤ len := (p7000_prime_supp.dvd_factorial).mp hdvd
      omega
    have hunit : IsUnit (len.factorial : Poly4) := by
      rw [show (len.factorial : Poly4) = MvPolynomial.C (len.factorial : BaseField) by simp]
      exact (isUnit_iff_ne_zero.mpr hfac_ne).map MvPolynomial.C
    have hpow_in : (flowA3 a Fp h) ^ len ∈ C := (hCp.mem_or_mem hfac_only).resolve_left fun hC1 =>
      hCp.ne_top (Ideal.eq_top_of_isUnit_mem C hC1 hunit)
    exact hCp.mem_of_pow_mem len hpow_in

/-! ### Section 4: UFD `z`-Free Factorization & Cap Additivity -/

private lemma exactCap4_one : exactCap4 (1 : Poly4) = zeroCap4 := by
  unfold exactCap4 zeroCap4
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    (apply Nat.eq_zero_of_le_zero; refine Finset.sup_le fun m hm => ?_;
     rw [MvPolynomial.support_one, Finset.mem_singleton] at hm; subst hm; simp)

private lemma M4_zero_left (P2 P3 : Cap4) : M4 zeroCap4 P2 P3 = 0 := by
  unfold M4 M4Z cap4Z zeroCap4; simp

/-- Every nonzero `z`-free polynomial `P : Poly4` factors into a Finset `Sfacs` of irreducible `z`-free
factors whose product divides `P`, with `Sfacs.card <= (exactCap4 P).1` and full prime coverage. -/
lemma factors_zfree_cover {P : Poly4} (hPZ : IsZFree P) (hPne : P ≠ 0) :
    ∃ Sfacs : Finset Poly4,
      (∀ S ∈ Sfacs, Irreducible S ∧ IsZFree S ∧ S ∣ P ∧ 1 ≤ (exactCap4 S).1) ∧
      (∏ S ∈ Sfacs, S) ∣ P ∧
      Sfacs.card ≤ (exactCap4 P).1 ∧
      (∀ Q : Ideal Poly4, Q.IsPrime → P ∈ Q → ∃ S ∈ Sfacs, S ∈ Q) := by
  classical
  let facs : Multiset Poly4 := UniqueFactorizationMonoid.factors P
  let Sfacs : Finset Poly4 := facs.toFinset
  have hprod_dvd : (∏ S ∈ Sfacs, S) ∣ P := by
    have hle : Sfacs.val ≤ facs := Multiset.dedup_le facs
    rw [Finset.prod_eq_multiset_prod, Multiset.map_id']
    exact (Multiset.prod_dvd_prod_of_le hle).trans (UniqueFactorizationMonoid.factors_prod hPne).dvd
  have hS_props : ∀ S ∈ Sfacs, Irreducible S ∧ IsZFree S ∧ S ∣ P ∧ 1 ≤ (exactCap4 S).1 := by
    intro S hS
    have hSirr : Irreducible S := UniqueFactorizationMonoid.irreducible_of_factor S (Multiset.mem_toFinset.mp hS)
    have hSdvd : S ∣ P := (Finset.dvd_prod_of_mem id hS).trans hprod_dvd
    obtain ⟨Q, hQ⟩ := hSdvd
    have hQne : Q ≠ 0 := fun h0 => hPne (by rw [hQ, h0, mul_zero])
    have hSZ : IsZFree S := by
      have hP3 : P.degreeOf 3 = 0 := by
        rw [MvPolynomial.degreeOf_eq_sup]
        exact Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => le_of_eq (hPZ m hm))
      have hmul3 := MvPolynomial.degreeOf_mul_eq (n := (3 : Fin 4)) hSirr.ne_zero hQne
      rw [← hQ, hP3] at hmul3
      intro m hm
      have hle : m 3 ≤ S.degreeOf 3 := by
        rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 3) hm
      omega
    have hS1 : 1 ≤ (exactCap4 S).1 := by
      by_contra h0
      have hsup0 : (exactCap4 S).1 = 0 := by omega
      have hdeg0 : S.totalDegree = 0 := by
        rw [MvPolynomial.totalDegree]
        refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => ?_)
        have h3 : m 3 = 0 := hSZ m hm
        have hle : m 0 + m 1 + m 2 ≤ (exactCap4 S).1 :=
          Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 0 + s 1 + s 2) hm
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four]; omega
      have hC : S = MvPolynomial.C (S.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
      have hc0 : S.coeff 0 ≠ 0 := fun hz => hSirr.ne_zero (by rw [hC, hz, map_zero])
      exact hSirr.not_isUnit (hC ▸ (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
    exact ⟨hSirr, hSZ, ⟨Q, hQ⟩, hS1⟩
  have hsum_cap : ∑ S ∈ Sfacs, (exactCap4 S).1 = (exactCap4 (∏ S ∈ Sfacs, S)).1 := by
    have hall_ne : ∀ S ∈ Sfacs, S ≠ 0 := fun S hS => (hS_props S hS).1.ne_zero
    clear hprod_dvd hS_props
    revert hall_ne
    induction Sfacs using Finset.induction_on with
    | empty => intro _; simp [exactCap4_one, zeroCap4]
    | insert a s ha ih =>
      intro hall_ne
      have ha_ne : a ≠ 0 := hall_ne a (Finset.mem_insert_self a s)
      have hs_ne : ∀ x ∈ s, x ≠ 0 := fun x hx => hall_ne x (Finset.mem_insert_of_mem hx)
      have hprod_ne : (∏ x ∈ s, x) ≠ 0 := Finset.prod_ne_zero_iff.mpr hs_ne
      rw [Finset.sum_insert ha, Finset.prod_insert ha, exactCap4_mul ha_ne hprod_ne, ih hs_ne]; rfl
  have hcard_le : Sfacs.card ≤ (exactCap4 P).1 := by
    obtain ⟨Q, hQ⟩ := hprod_dvd
    have hprod_ne : (∏ S ∈ Sfacs, S) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun S hS => (hS_props S hS).1.ne_zero
    have hQne : Q ≠ 0 := fun h0 => hPne (by rw [hQ, h0, mul_zero])
    calc Sfacs.card = ∑ _S ∈ Sfacs, 1 := by simp
      _ ≤ ∑ S ∈ Sfacs, (exactCap4 S).1 := Finset.sum_le_sum fun S hS => (hS_props S hS).2.2.2
      _ = (exactCap4 (∏ S ∈ Sfacs, S)).1 := hsum_cap
      _ ≤ (exactCap4 (∏ S ∈ Sfacs, S)).1 + (exactCap4 Q).1 := Nat.le_add_right _ _
      _ = (exactCap4 P).1 := by rw [hQ, exactCap4_mul hprod_ne hQne]; rfl
  refine ⟨Sfacs, hS_props, hprod_dvd, hcard_le, fun Q hQ hPQ => ?_⟩
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hPne
  have hprodQ : facs.prod ∈ Q := by
    have : facs.prod = (u⁻¹ : Poly4ˣ) * P := by rw [← hu, mul_comm _ (u : Poly4), ← mul_assoc, Units.inv_mul, one_mul]
    rw [this]; exact Ideal.mul_mem_left Q _ hPQ
  obtain ⟨S, hSfacs, hSQ⟩ := (hQ.multiset_prod_mem_iff_exists_mem facs).mp hprodQ
  exact ⟨S, Multiset.mem_toFinset.mpr hSfacs, hSQ⟩

lemma sum_M4_exactCap4_le_of_prod_dvd {Sfacs : Finset Poly4} (hS : ∀ S ∈ Sfacs, S ≠ 0)
    {P : Poly4} (hP : P ≠ 0) (hdvd : (∏ S ∈ Sfacs, S) ∣ P)
    {P2 P3 : Cap4} (hY : Chamber4 P2) (hZ : Chamber4 P3) :
    ∑ S ∈ Sfacs, M4 (exactCap4 S) P2 P3 ≤ M4 (exactCap4 P) P2 P3 := by
  classical
  have hsum_eq : ∑ S ∈ Sfacs, M4 (exactCap4 S) P2 P3 = M4 (exactCap4 (∏ S ∈ Sfacs, S)) P2 P3 := by
    clear hdvd hP
    revert hS
    induction Sfacs using Finset.induction_on with
    | empty => intro _; simp [exactCap4_one, M4_zero_left]
    | insert a s ha ih =>
      intro hS
      have ha_ne : a ≠ 0 := hS a (Finset.mem_insert_self a s)
      have hs_ne : ∀ x ∈ s, x ≠ 0 := fun x hx => hS x (Finset.mem_insert_of_mem hx)
      have hprod_ne : (∏ x ∈ s, x) ≠ 0 := Finset.prod_ne_zero_iff.mpr hs_ne
      rw [Finset.sum_insert ha, Finset.prod_insert ha, exactCap4_mul ha_ne hprod_ne, M4_add_left, ih hs_ne]
  rw [hsum_eq]
  obtain ⟨Q, hQ⟩ := hdvd
  have hprod_ne : (∏ S ∈ Sfacs, S) ≠ 0 := Finset.prod_ne_zero_iff.mpr hS
  have hQne : Q ≠ 0 := fun h0 => hP (by rw [hQ, h0, mul_zero])
  rw [hQ, exactCap4_mul hprod_ne hQne, M4_add_left]
  linarith [M4_nonneg (chamber4_exactCap4 Q) hY hZ]

/-! ### Section 5: Dimension-3, Dimension-2, and Dimension-1 Invariant Trajectory Counts -/

private lemma ideal_span_X3_prime_and_dim :
    (Ideal.span {MvPolynomial.X (3 : Fin 4)} : Ideal Poly4).IsPrime ∧
    (MvPolynomial.affineHilbertPolynomial (Ideal.span {MvPolynomial.X (3 : Fin 4)} : Ideal Poly4)).natDegree = 3 ∧
    DimLE4 (Ideal.span {MvPolynomial.X (3 : Fin 4)} : Ideal Poly4) 3 := by
  let I3 : Ideal Poly4 := Ideal.span {MvPolynomial.X 3}
  let ev3 : Poly4 →ₐ[BaseField] MvPolynomial (Fin 3) BaseField :=
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 0]
  let emb3 : MvPolynomial (Fin 3) BaseField →ₐ[BaseField] Poly4 := MvPolynomial.rename ![0, 1, 2]
  have hev3_emb3 : ∀ g : MvPolynomial (Fin 3) BaseField, ev3 (emb3 g) = g := fun g => by
    induction g using MvPolynomial.induction_on with
    | C c => simp [ev3, emb3]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | mul_X a i ha => rw [map_mul, map_mul, ha]; congr 1; fin_cases i <;> simp [ev3, emb3]
  have hker : RingHom.ker ev3.toRingHom = I3 := by
    apply le_antisymm
    · intro f hf
      have hdiv : ∀ p : Poly4, p - emb3 (ev3 p) ∈ I3 := fun p => by
        induction p using MvPolynomial.induction_on with
        | C c => simp [ev3, emb3]
        | add a b ha hb =>
          rw [map_add, map_add, show a + b - (emb3 (ev3 a) + emb3 (ev3 b)) = (a - emb3 (ev3 a)) + (b - emb3 (ev3 b)) by ring]
          exact Ideal.add_mem I3 ha hb
        | mul_X a i ha =>
          rw [map_mul, map_mul]
          have hi : MvPolynomial.X i - emb3 (ev3 (MvPolynomial.X i)) ∈ I3 := by
            fin_cases i <;> simp [ev3, emb3, I3]
          rw [show a * MvPolynomial.X i - emb3 (ev3 a) * emb3 (ev3 (MvPolynomial.X i)) =
            (a - emb3 (ev3 a)) * MvPolynomial.X i + emb3 (ev3 a) * (MvPolynomial.X i - emb3 (ev3 (MvPolynomial.X i))) by ring]
          exact Ideal.add_mem I3 (Ideal.mul_mem_right _ I3 ha) (Ideal.mul_mem_left I3 _ hi)
      have h1 := hdiv f
      have hf0 : ev3 f = 0 := RingHom.mem_ker.mp hf
      rwa [hf0, map_zero, sub_zero] at h1
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]; simp [ev3]
  have hprime : I3.IsPrime := hker ▸ RingHom.ker_isPrime ev3.toRingHom
  have hdim : (MvPolynomial.affineHilbertPolynomial I3).natDegree = 3 := by
    let ψ : MvPolynomial (Fin 3) BaseField →ₐ[BaseField] Poly4 ⧸ I3 :=
      (Ideal.Quotient.mkₐ BaseField I3).comp emb3
    have hψ_inj : Function.Injective ψ := fun x y hxy => by
      have hmem : emb3 (x - y) ∈ I3 := by
        rw [map_sub]; exact Ideal.Quotient.eq.mp hxy
      have h0 := RingHom.mem_ker.mp (hker ▸ hmem)
      change ev3 (emb3 (x - y)) = 0 at h0
      rw [hev3_emb3] at h0; exact sub_eq_zero.mp h0
    have hψ_surj : Function.Surjective ψ := fun q => by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
      refine ⟨ev3 p, Ideal.Quotient.eq.mpr ?_⟩
      change emb3 (ev3 p) - p ∈ I3
      have : emb3 (ev3 p) - p = -(p - emb3 (ev3 p)) := by ring
      rw [this]; apply I3.neg_mem
      have h0 : ev3 (p - emb3 (ev3 p)) = 0 := by rw [map_sub, hev3_emb3, sub_self]
      exact hker ▸ RingHom.mem_ker.mpr h0
    let _ : Algebra (MvPolynomial (Fin 3) BaseField) (Poly4 ⧸ I3) := ψ.toRingHom.toAlgebra
    have hψ_fin : Module.Finite (MvPolynomial (Fin 3) BaseField) (Poly4 ⧸ I3) := by
      refine ⟨⟨{1}, ?_⟩⟩
      rw [eq_top_iff]; intro q _
      obtain ⟨g, rfl⟩ := hψ_surj q
      have hsm : g • (1 : Poly4 ⧸ I3) = ψ g := by change ψ g * 1 = ψ g; rw [mul_one]
      rw [← hsm]; exact Submodule.smul_mem _ g (Submodule.subset_span (Finset.mem_singleton_self 1))
    have h1 := MvPolynomial.natDegree_affineHilbertPolynomial_eq_card_of_finite_of_injective ψ hψ_fin hψ_inj
    simpa [Nat.card_fin] using h1
  have hX3_reg : IsLeftRegular (Ideal.Quotient.mk (⊥ : Ideal Poly4) (MvPolynomial.X 3)) := fun x y hxy => by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x; obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
    dsimp only at hxy; rw [← map_mul, ← map_mul, Ideal.Quotient.eq] at hxy
    have hpq : p - q = 0 := (mul_eq_zero.mp (by simpa [mul_sub] using hxy)).resolve_left (MvPolynomial.X_ne_zero 3)
    exact Ideal.Quotient.eq.mpr (by simp [hpq])
  have hdimLE : DimLE4 I3 3 := by
    have := dimLE4_after_section hX3_reg dimLE4_bot
    rwa [bot_sup_eq] at this
  exact ⟨hprime, hdim, hdimLE⟩

private lemma not_mem_span_X3_of_isZFree_ne_zero {f : Poly4} (hfZ : IsZFree f) (hfne : f ≠ 0) :
    f ∉ (Ideal.span {MvPolynomial.X (3 : Fin 4)} : Ideal Poly4) := fun h => by
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp h
  have hqne : q ≠ 0 := fun h0 => hfne (by rw [hq, h0, mul_zero])
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hqne
  have hmul : Finsupp.single (3 : Fin 4) 1 + m ∈ f.support := by
    have hX_mon : (MvPolynomial.X (3 : Fin 4) : Poly4) = MvPolynomial.monomial (Finsupp.single 3 1) 1 := rfl
    rw [hq, hX_mon, MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial_mul', one_mul,
      ite_eq_left (le_self_add : Finsupp.single (3 : Fin 4) 1 ≤ _), add_tsub_cancel_left]
    exact MvPolynomial.mem_support_iff.mp hm
  have h0 := hfZ _ hmul; simp at h0

private lemma coversCoords4_of_supportCap4 {cs : Fin 4 → Class4} {L U : ℕ} (hU : 2 ≤ U)
    {i j : Fin 4} (hi : cs i = (supportCap4 L U, 0)) (hj : cs j = UClass4) :
    CoversCoords4 cs := by
  have hh1 : 1 ≤ (U + 1) / 2 := by omega
  have hd1 : 1 ≤ (supportCap4 L U).1 := by
    unfold supportCap4; dsimp only; exact le_trans (by omega) (le_max_right L _)
  have ht1 : 1 ≤ (supportCap4 L U).2.1 := by unfold supportCap4; dsimp only; omega
  have hu1 : 1 ≤ (supportCap4 L U).2.2.1 := by unfold supportCap4; dsimp only; omega
  have hw1 : 1 ≤ (supportCap4 L U).2.2.2 := by unfold supportCap4; dsimp only; omega
  refine ⟨⟨i, by rw [hi]; exact hd1⟩, ⟨i, by rw [hi]; exact ⟨ht1, hw1, hd1⟩⟩,
    ⟨i, by rw [hi]; exact ⟨hu1, ht1, hw1, hd1⟩⟩, ⟨j, by rw [hj]; simp [UClass4]⟩⟩

private lemma I4_static_three_U (P Q R : Cap4) :
    I4 (P, 0) (Q, 0) (R, 0) UClass4 = M4 P Q R := by
  unfold I4 UClass4; simp

/-- **Branch 1 (`prolong3 a Fp (k + 1) = 0`):** `dim = 3` char-`p` trajectory + triple generic cut
+ `threefold_family_count_param` gives `|Γ_reg| <= 1 + 14 * M4 C_P C_P ray1`. -/
private lemma dim3_inv_count_A3 {h_cap T : ℕ} {u del} (M : P1.ModelAt h_cap u del)
    {Γ : Finset K} (F : P1.FamilyAt T M Γ)
    (hT_lt : n7000 + 2 * (b7000 + M.overhead.toNat) < 3 * T)
    (hkT : b7000 + M.overhead.toNat < T)
    (hkp : b7000 + M.overhead.toNat < p7000)
    {rb rj : ℕ} (hrb : 2 ≤ rb) (hrj : 3 ≤ rj)
    {R : Poly5s} {a Fp : Poly4} (ha_ne : a ≠ 0)
    (haCap : HasCap2D a (rb - 1) (rj - 3)) (hFCap : HasCap2D Fp rb rj)
    (haE : ∀ m ∈ a.support, m 2 = 0)
    (hReq : R = emb4to5 a * MvPolynomial.X 3 - emb4to5 Fp)
    (hwtR : TrueWeightLT5 R (b7000 + M.overhead.toNat) p7000)
    (hP0 : prolong3 a Fp (b7000 + M.overhead.toNat + 1) = 0)
    {Γ_reg : Finset K} (hsub : Γ_reg ⊆ Γ)
    (honR : ∀ γ ∈ Γ_reg, MvPolynomial.eval (staticJetPoint5 M F γ) R = 0)
    (hane : ∀ γ ∈ Γ_reg, MvPolynomial.eval (staticJetPoint M F γ) a ≠ 0) :
    let k := b7000 + M.overhead.toNat
    let C_P := supportCap4 (rb + k * (rb - 1)) (rj + k * (rj - 2))
    (Γ_reg.card : ℚ) ≤ 1 + 14 * (M4 C_P C_P ray1 : ℚ) := by
  classical
  set k := b7000 + M.overhead.toNat
  have hk3 : 3 ≤ k := by dsimp only [k, b7000]; omega
  let D_P := rb + k * (rb - 1)
  let U := rj + k * (rj - 2)
  let C_P := supportCap4 D_P U
  have hChP : Chamber4 C_P := chamber4_supportCap4 D_P U
  have hU6 : 6 ≤ U := by
    have : 3 * 1 ≤ k * (rj - 2) := Nat.mul_le_mul hk3 (by omega)
    dsimp only [U]; omega
  have haZ : IsZFree a := isZFree_of_hasCap2D haCap
  have hFZ : IsZFree Fp := isZFree_of_hasCap2D hFCap
  let I0 : Ideal Poly4 := Ideal.span {MvPolynomial.X 3}
  obtain ⟨hI0_prime, hI0_dim, hI0_dimLE⟩ := ideal_span_X3_prime_and_dim
  have hX3_in : MvPolynomial.X 3 ∈ I0 := Ideal.mem_span_singleton_self _
  have ha_not : a ∉ I0 := not_mem_span_X3_of_isZFree_ne_zero haZ ha_ne
  have hflowI0 : ∀ f ∈ I0, flowA3 a Fp f ∈ I0 := fun f hf => by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf
    rw [flowA3_mul, flowA3_X3, mul_zero, add_zero]
    exact Ideal.mul_mem_right _ I0 hX3_in
  have hdrop : ∀ (Pτ : Ideal Poly4), Pτ.IsPrime → MvPolynomial.X 3 ∈ Pτ → Pτ ≤ I0 →
      (∀ f ∈ Pτ, flowA3 a Fp f ∈ Pτ) → prolong3 a Fp (k + 1) ∈ Pτ →
      (MvPolynomial.affineHilbertPolynomial Pτ).natDegree ≤ 3 := fun Pτ _ hX3 hle _ _ => by
    have heq : Pτ = I0 := le_antisymm hle ((Ideal.span_singleton_le_iff_mem _).mpr hX3)
    rw [heq, hI0_dim]
  obtain ⟨A_L, hA_prime, hA_dim, ha_not_A, honA, _, _, hfin_cut3⟩ :=
    invariant_trajectory_char_p_A3 M F hkp haZ hFZ haE hReq hwtR hI0_prime hX3_in ha_not
      (by rw [hP0]; exact I0.zero_mem) hflowI0 hI0_dim hdrop
  let xB : BaseField := algebraMap (Polynomial L) BaseField Polynomial.X
  let LX : MvPolynomial (Fin (k + 1)) BaseField :=
    ∑ j : Fin (k + 1), MvPolynomial.C (xB ^ (j : ℕ)) * MvPolynomial.X j
  let A := A_L.map (MvPolynomial.map (algebraMap L BaseField))
  have hLX_hom : LX.IsHomogeneous 1 := MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => by
    simpa using (MvPolynomial.isHomogeneous_C (Fin (k + 1)) (xB ^ (j : ℕ))).mul (MvPolynomial.isHomogeneous_X BaseField j)
  have hInf_B : Infinite BaseField :=
    Infinite.of_injective (algebraMap L BaseField)
      ((IsFractionRing.injective (Polynomial L) BaseField).comp Polynomial.C_injective)
  -- Cut 1 (`a1`): avoids `A`, `(A ⊔ ⟨φP a⟩).minimalPrimes`, and `I0`.
  let PsA1 : Finset (Ideal (MvPolynomial (Fin (k + 1)) BaseField)) :=
    insert A (A ⊔ Ideal.span {jetCoeffAlgHom k a}).minimalPrimesFinset
  obtain ⟨badA1, hbadA1⟩ := exists_scalar_avoiding_primes4 PsA1
    (fun Q hQ => by rcases Finset.mem_insert.mp hQ with rfl | hQm; exact hA_prime; exact (Ideal.mem_minimalPrimesFinset.mp hQm).isPrime)
    LX 1 (fun Q hQ h1 => by
      rcases Finset.mem_insert.mp hQ with rfl | hQm
      · exact hA_prime.ne_top (Ideal.eq_top_of_isUnit_mem A h1 isUnit_one)
      · exact (Ideal.mem_minimalPrimesFinset.mp hQm).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem Q h1 isUnit_one))
  obtain ⟨a1, ha1⟩ := Set.Infinite.nonempty (Set.infinite_univ.sdiff badA1.finite_toSet)
  have ha1_not : a1 ∉ badA1 := ha1.2
  have hLX_nA : LX - MvPolynomial.C a1 ∉ A := by simpa [mul_one] using hbadA1 a1 ha1_not A (Finset.mem_insert_self _ _)
  have hLX_nAa : ∀ Q ∈ (A ⊔ Ideal.span {jetCoeffAlgHom k a}).minimalPrimes, LX - MvPolynomial.C a1 ∉ Q := fun Q hQ => by
    simpa [mul_one] using hbadA1 a1 ha1_not Q (Finset.mem_insert_of_mem (Ideal.mem_minimalPrimesFinset.mpr hQ))
  obtain ⟨_, hnzd_LX⟩ := mccoy_nzd_LX k A_L
  let A1 := A ⊔ Ideal.span {LX - MvPolynomial.C a1}
  have hA1_drop : (MvPolynomial.affineHilbertPolynomial A1).natDegree ≤ 2 := by
    have hdeg1 : (LX - MvPolynomial.C a1).totalDegree ≤ 1 := (MvPolynomial.totalDegree_sub _ _).trans (max_le hLX_hom.totalDegree_le (by simp))
    have hcut := (MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime hA_prime hLX_nA hdeg1).1
    dsimp only [A1, A]; omega
  obtain ⟨hA1_dim2, hA_le_A1⟩ := affineDegree_le_linear_cut_of_nzd hA_prime.ne_top hLX_hom a1
    (by rw [hA_dim]; exact hA1_drop) hnzd_LX (by rw [hA_dim]; omega)
  rw [hA_dim] at hA1_dim2
  have hA1_ne_top : A1 ≠ ⊤ := fun htop => by
    dsimp only [A1, A] at htop; rw [htop, MvPolynomial.affineHilbertPolynomial_top, Polynomial.natDegree_zero] at hA1_dim2; omega
  have hA1a_le1 : (MvPolynomial.affineHilbertPolynomial (A1 ⊔ Ideal.span {jetCoeffAlgHom k a})).natDegree ≤ 1 := by
    have hAa_le2 : (MvPolynomial.affineHilbertPolynomial (A ⊔ Ideal.span {jetCoeffAlgHom k a})).natDegree ≤ 2 := by
      have hcut := (MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
        hA_prime ha_not_A (b := (jetCoeffAlgHom k a).totalDegree) le_rfl).1
      dsimp only [A, k] at hcut hA_dim ⊢; omega
    have heq : A1 ⊔ Ideal.span {jetCoeffAlgHom k a} = (A ⊔ Ideal.span {jetCoeffAlgHom k a}) ⊔ Ideal.span {LX - MvPolynomial.C a1} := by
      dsimp only [A1]; rw [sup_assoc, sup_comm (Ideal.span {LX - MvPolynomial.C a1}), ← sup_assoc]
    rw [heq]; exact natDegree_cut_le_pred4 (r := 2) (by omega) hAa_le2 hLX_nAa
  -- Cut 2 (`t2, a2`): drops `A1` (`dim 2`) -> `A2` (`dim 1`), `A1 ⊔ ⟨φP a⟩` (`dim ≤ 1`) -> `dim 0`, and cuts `I1 = satBy (I0 ⊔ ⟨X 0 - a1⟩) a`!
  obtain ⟨t2, _, hnzd_Lt2⟩ := exists_t2_nzd_Lt k A1
  let Lt2 : MvPolynomial (Fin (k + 1)) BaseField := ∑ j : Fin (k + 1), MvPolynomial.C (t2 ^ (j : ℕ)) * MvPolynomial.X j
  have hLt2_hom : Lt2.IsHomogeneous 1 := MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => by
    simpa using (MvPolynomial.isHomogeneous_C (Fin (k + 1)) (t2 ^ (j : ℕ))).mul (MvPolynomial.isHomogeneous_X BaseField j)
  let I01 := I0 ⊔ Ideal.span {MvPolynomial.X 0 - MvPolynomial.C a1}
  let I1 := satBy I01 a
  have hAss1_fin : (associatedPrimes Poly4 (Poly4 ⧸ I1)).Finite := associatedPrimes.finite Poly4 (Poly4 ⧸ I1)
  let PsA2 : Finset (Ideal (MvPolynomial (Fin (k + 1)) BaseField)) :=
    A1.minimalPrimesFinset ∪ (A1 ⊔ Ideal.span {jetCoeffAlgHom k a}).minimalPrimesFinset
  obtain ⟨badA2, hbadA2⟩ := exists_scalar_avoiding_primes4 PsA2
    (fun Q hQ => by
      rcases Finset.mem_union.mp hQ with h1 | h2
      · exact (Ideal.mem_minimalPrimesFinset.mp h1).isPrime
      · exact (Ideal.mem_minimalPrimesFinset.mp h2).isPrime)
    Lt2 1 (fun Q hQ h1 => by
      rcases Finset.mem_union.mp hQ with hA1m | hAam
      · exact (Ideal.mem_minimalPrimesFinset.mp hA1m).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem Q h1 isUnit_one)
      · exact (Ideal.mem_minimalPrimesFinset.mp hAam).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem Q h1 isUnit_one))
  let T2_0 := ∑ r ∈ Finset.range (k + 1), MvPolynomial.C ((t2 - xB) ^ r * ((r.factorial : ℕ) : BaseField)⁻¹) * clearedDerivA3 a Fp k r
  obtain ⟨badI1, hbadI1⟩ := exists_scalar_avoiding_primes4 hAss1_fin.toFinset
    (fun Q hQ => (hAss1_fin.mem_toFinset.mp hQ).1) T2_0 (a ^ (k - 2))
    (fun Q hQ hpow => not_mem_associatedPrimes_satBy I01 a (hAss1_fin.mem_toFinset.mp hQ)
      ((hAss1_fin.mem_toFinset.mp hQ).1.mem_of_pow_mem _ hpow))
  obtain ⟨a2, ha2⟩ := Set.Infinite.nonempty (Set.infinite_univ.sdiff (badA2 ∪ badI1).finite_toSet)
  have ha2_A : a2 ∉ badA2 := fun h => ha2.2 (Finset.mem_union_left _ h)
  have ha2_I : a2 ∉ badI1 := fun h => ha2.2 (Finset.mem_union_right _ h)
  let A2 := A1 ⊔ Ideal.span {Lt2 - MvPolynomial.C a2}
  have hA2_drop : (MvPolynomial.affineHilbertPolynomial A2).natDegree ≤ 1 :=
    natDegree_cut_le_pred4 (r := 2) (by omega) (le_of_eq hA1_dim2) fun Q hQ => by
      simpa [mul_one] using hbadA2 a2 ha2_A Q (Finset.mem_union_left _ (Ideal.mem_minimalPrimesFinset.mpr hQ))
  obtain ⟨hA2_dim1, hA1_le_A2⟩ := affineDegree_le_linear_cut_of_nzd hA1_ne_top hLt2_hom a2
    (by rw [hA1_dim2]; exact hA2_drop) hnzd_Lt2 (by rw [hA1_dim2]; omega)
  rw [hA1_dim2] at hA2_dim1
  have hA2_ne_top : A2 ≠ ⊤ := fun htop => by
    dsimp only [A2] at htop; rw [htop, MvPolynomial.affineHilbertPolynomial_top, Polynomial.natDegree_zero] at hA2_dim1; omega
  have hA2a_dim0 : (MvPolynomial.affineHilbertPolynomial (A2 ⊔ Ideal.span {jetCoeffAlgHom k a})).natDegree = 0 := by
    have heq : A2 ⊔ Ideal.span {jetCoeffAlgHom k a} = (A1 ⊔ Ideal.span {jetCoeffAlgHom k a}) ⊔ Ideal.span {Lt2 - MvPolynomial.C a2} := by
      dsimp only [A2]; rw [sup_assoc, sup_comm (Ideal.span {Lt2 - MvPolynomial.C a2}), ← sup_assoc]
    rw [heq]
    exact Nat.eq_zero_of_le_zero (natDegree_cut_le_pred4 (r := 1) le_rfl hA1a_le1 fun Q hQ => by
      simpa [mul_one] using hbadA2 a2 ha2_A Q (Finset.mem_union_right _ (Ideal.mem_minimalPrimesFinset.mpr hQ)))
  have hfin_A2a : Module.Finite BaseField (MvPolynomial (Fin (k + 1)) BaseField ⧸ (A2 ⊔ Ideal.span {jetCoeffAlgHom k a})) :=
    MvPolynomial.moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hA2a_dim0
  -- Cut 3 (`t3, a3`): drops `A2` (`dim 1`) -> `A3` (`dim 0`), makes `φP a` unit mod `A3`, and cuts `I2 = satBy (I1 ⊔ ⟨cutA3 t2 a2⟩) a`!
  obtain ⟨t3, _, hnzd_Lt3⟩ := exists_t2_nzd_Lt k A2
  let Lt3 : MvPolynomial (Fin (k + 1)) BaseField := ∑ j : Fin (k + 1), MvPolynomial.C (t3 ^ (j : ℕ)) * MvPolynomial.X j
  have hLt3_hom : Lt3.IsHomogeneous 1 := MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => by
    simpa using (MvPolynomial.isHomogeneous_C (Fin (k + 1)) (t3 ^ (j : ℕ))).mul (MvPolynomial.isHomogeneous_X BaseField j)
  let I12 := I1 ⊔ Ideal.span {cutA3 a Fp k t2 a2}
  let I2 := satBy I12 a
  have hAss2_fin : (associatedPrimes Poly4 (Poly4 ⧸ I2)).Finite := associatedPrimes.finite Poly4 (Poly4 ⧸ I2)
  obtain ⟨badA3, hbadA3⟩ := exists_scalar_avoiding_primes4 A2.minimalPrimesFinset
    (fun Q hQ => (Ideal.mem_minimalPrimesFinset.mp hQ).isPrime) Lt3 1
    (fun Q hQ h1 => (Ideal.mem_minimalPrimesFinset.mp hQ).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem Q h1 isUnit_one))
  let T3_0 := ∑ r ∈ Finset.range (k + 1), MvPolynomial.C ((t3 - xB) ^ r * ((r.factorial : ℕ) : BaseField)⁻¹) * clearedDerivA3 a Fp k r
  obtain ⟨badI2, hbadI2⟩ := exists_scalar_avoiding_primes4 hAss2_fin.toFinset
    (fun Q hQ => (hAss2_fin.mem_toFinset.mp hQ).1) T3_0 (a ^ (k - 2))
    (fun Q hQ hpow => not_mem_associatedPrimes_satBy I12 a (hAss2_fin.mem_toFinset.mp hQ)
      ((hAss2_fin.mem_toFinset.mp hQ).1.mem_of_pow_mem _ hpow))
  obtain ⟨a3, ha3_not, hua_A3⟩ := exists_scalar_making_unit A2 (jetCoeffAlgHom k a) Lt3 hfin_A2a (badA3 ∪ badI2)
  have ha3_A : a3 ∉ badA3 := fun h => ha3_not (Finset.mem_union_left _ h)
  have ha3_I : a3 ∉ badI2 := fun h => ha3_not (Finset.mem_union_right _ h)
  let A3 := A2 ⊔ Ideal.span {Lt3 - MvPolynomial.C a3}
  have hA3_eq : A3 = A ⊔ Ideal.span {LX - MvPolynomial.C a1, Lt2 - MvPolynomial.C a2, Lt3 - MvPolynomial.C a3} := by
    dsimp only [A3, A2, A1]
    rw [sup_assoc, sup_assoc, ← Ideal.span_union, ← Ideal.span_union]
    apply congrArg (A ⊔ ·); apply congrArg Ideal.span
    ext x; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hA3_dim0 : (MvPolynomial.affineHilbertPolynomial A3).natDegree = 0 :=
    Nat.eq_zero_of_le_zero (natDegree_cut_le_pred4 (r := 1) le_rfl (le_of_eq hA2_dim1) fun Q hQ => by
      simpa [mul_one] using hbadA3 a3 ha3_A Q (Ideal.mem_minimalPrimesFinset.mpr hQ))
  have hA2_le_A3 : MvPolynomial.affineDegree A2 ≤ MvPolynomial.affineDegree A3 :=
    (affineDegree_le_linear_cut_of_nzd hA2_ne_top hLt3_hom a3 (by rw [hA2_dim1, hA3_dim0]) hnzd_Lt3 (by rw [hA2_dim1])).2
  have : Module.Finite BaseField (MvPolynomial (Fin (k + 1)) BaseField ⧸ A3) :=
    MvPolynomial.moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hA3_dim0
  -- Proper cuts on `Poly4`: `I0` (`dim 3`) -> `I01` -> `I1` -> `I12` -> `I2` -> `I3` (`dim 0`).
  have hX0_not_I0 : MvPolynomial.X 0 - MvPolynomial.C a1 ∉ I0 := by
    refine not_mem_span_X3_of_isZFree_ne_zero ?_ ?_
    · rw [show (MvPolynomial.X 0 - MvPolynomial.C a1 : Poly4) = MvPolynomial.X 0 + MvPolynomial.C (-a1) by rw [map_neg, sub_eq_add_neg]]
      exact isZFree_add (fun m hm => by rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; simp) (isZFree_C _)
    · intro h0
      have hc := congrArg (fun p : Poly4 => p.coeff (Finsupp.single 0 1)) h0
      rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_C, ite_eq_left rfl,
        ite_eq_right (Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)), sub_zero,
        AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
      exact one_ne_zero hc
  have hX0_reg : IsLeftRegular (Ideal.Quotient.mk I0 (MvPolynomial.X 0 - MvPolynomial.C a1)) := by
    have : IsDomain (Poly4 ⧸ I0) := Ideal.Quotient.isDomain I0
    intro x y hxy; exact mul_left_cancel₀ (mt Ideal.Quotient.eq_zero_iff_mem.mp hX0_not_I0) hxy
  have hcut2_reg : IsLeftRegular (Ideal.Quotient.mk I1 (cutA3 a Fp k t2 a2)) := fun u v huv => by
    dsimp only at huv; have hsub0 : Ideal.Quotient.mk I1 (cutA3 a Fp k t2 a2) * (u - v) = 0 := by rw [mul_sub, huv, sub_self]
    by_contra hne
    have hzd : cutA3 a Fp k t2 a2 ∈ ⋃ Q ∈ associatedPrimes Poly4 (Poly4 ⧸ I1), (Q : Set Poly4) := by
      rw [biUnion_associatedPrimes_eq_zero_divisors]; exact ⟨u - v, sub_ne_zero.mpr hne, hsub0⟩
    obtain ⟨Q, hQ, hmem⟩ := Set.mem_iUnion₂.mp hzd
    exact hbadI1 a2 ha2_I Q (hAss1_fin.mem_toFinset.mpr hQ) hmem
  have hcut3_reg : IsLeftRegular (Ideal.Quotient.mk I2 (cutA3 a Fp k t3 a3)) := fun u v huv => by
    dsimp only at huv; have hsub0 : Ideal.Quotient.mk I2 (cutA3 a Fp k t3 a3) * (u - v) = 0 := by rw [mul_sub, huv, sub_self]
    by_contra hne
    have hzd : cutA3 a Fp k t3 a3 ∈ ⋃ Q ∈ associatedPrimes Poly4 (Poly4 ⧸ I2), (Q : Set Poly4) := by
      rw [biUnion_associatedPrimes_eq_zero_divisors]; exact ⟨u - v, sub_ne_zero.mpr hne, hsub0⟩
    obtain ⟨Q, hQ, hmem⟩ := Set.mem_iUnion₂.mp hzd
    exact hbadI2 a3 ha3_I Q (hAss2_fin.mem_toFinset.mpr hQ) hmem
  have hdim_I01 : DimLE4 I01 2 := dimLE4_after_section hX0_reg hI0_dimLE
  have hdim_I1 : DimLE4 I1 2 := dimLE4_of_le (le_satBy I01 a) hdim_I01
  have hdim_I12 : DimLE4 I12 1 := dimLE4_after_section hcut2_reg hdim_I1
  have hdim_I2 : DimLE4 I2 1 := dimLE4_of_le (le_satBy I12 a) hdim_I12
  let I3 := I2 ⊔ Ideal.span {cutA3 a Fp k t3 a3}
  have hdim_I3 : DimLE4 I3 0 := dimLE4_after_section hcut3_reg hdim_I2
  have hfin_I3 : Module.Finite BaseField (Poly4 ⧸ I3) := by
    by_cases htop : I3 = ⊤
    · rw [htop]; have : Subsingleton (Poly4 ⧸ (⊤ : Ideal Poly4)) := Ideal.Quotient.subsingleton_iff.mpr rfl; infer_instance
    · have h0 := (dimLE4_iff_hilbert_le htop 0).mp hdim_I3
      rw [natDegree_affineHilbertPolynomial_ext5_eq] at h0
      exact MvPolynomial.moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero (Nat.eq_zero_of_le_zero h0)
  let cs : Fin 4 → Class4 := ![(ray1, 0), (C_P, 0), (C_P, 0), UClass4]
  have hcs_ch : ∀ i, Chamber4 (cs i).1 := fun i => by fin_cases i <;> [exact chamber4_ray1; exact hChP; exact hChP; exact chamber4_U]
  have hcs_cov : CoversCoords4 cs := coversCoords4_of_supportCap4 (by omega) (i := 1) rfl (j := 3) rfl
  have hX0_cap : HasCap4 (MvPolynomial.X 0 - MvPolynomial.C a1) (ray1, 0) :=
    hasCap4_sub hasCap4_X_0 (hasCap4_C _ _)
  have hcut_cap : ∀ t0 v0 : BaseField, HasCap4 (cutA3 a Fp k t0 v0) (C_P, 0) := fun t0 v0 =>
    hasCap4_of_hasCap2D (hasCap2D_mono (by dsimp only [D_P]; have : (k - 2) * (rb - 1) ≤ k * (rb - 1) := Nat.mul_le_mul_right _ (by omega); omega)
      (by dsimp only [U]; have : (k - 2) * (rj - 2) ≤ k * (rj - 2) := Nat.mul_le_mul_right _ (by omega); omega)
      (hasCap2D_cutA3 (by omega) hrj hk3 haCap hFCap t0 v0))
  have hX3_reg : IsLeftRegular (Ideal.Quotient.mk (⊥ : Ideal Poly4) (MvPolynomial.X 3)) := fun x y hxy => by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x; obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
    dsimp only at hxy; rw [← map_mul, ← map_mul, Ideal.Quotient.eq] at hxy
    have hpq : p - q = 0 := (mul_eq_zero.mp (by simpa [mul_sub] using hxy)).resolve_left (MvPolynomial.X_ne_zero 3)
    exact Ideal.Quotient.eq.mpr (by simp [hpq])
  have hI3_deg : (Module.finrank BaseField (Poly4 ⧸ I3) : ℚ) ≤ (M4 C_P C_P ray1 : ℚ) := by
    rw [← mixedDeg4_empty_eq_finrank hcs_cov hdim_I3]
    have hcut3 := properCut4_poly4 cs I2 ∅ 2 (by decide) (by simpa using hdim_I2) (cutA3 a Fp k t3 a3) (by simpa [cs] using hcut_cap t3 a3) hcut3_reg
    have hsat2 := mixedDeg4_satBy_le hcs_cov (S := {2}) (by simpa using hdim_I12) a
    have hcut2 := properCut4_poly4 cs I1 {2} 1 (by decide) (by simpa using hdim_I1) (cutA3 a Fp k t2 a2) (by simpa [cs] using hcut_cap t2 a2) hcut2_reg
    have hsat1 := mixedDeg4_satBy_le hcs_cov (S := {1, 2}) (by simpa using hdim_I01) a
    have hcut1 := properCut4_poly4 cs I0 {1, 2} 0 (by decide) (by simpa using hI0_dimLE) (MvPolynomial.X 0 - MvPolynomial.C a1) (by simpa [cs] using hX0_cap) hX0_reg
    have hcut0 := properCut4_poly4 cs ⊥ {0, 1, 2} 3 (by decide) (by simpa using dimLE4_bot) (MvPolynomial.X 3) (by simpa [cs] using hasCap4_X_3) hX3_reg
    rw [bot_sup_eq] at hcut0
    have hs1 : insert (1 : Fin 4) ({2} : Finset (Fin 4)) = {1, 2} := by decide
    have hs2 : insert (0 : Fin 4) ({1, 2} : Finset (Fin 4)) = {0, 1, 2} := by decide
    have hs3 : insert (3 : Fin 4) ({0, 1, 2} : Finset (Fin 4)) = Finset.univ := by decide
    rw [hs1] at hcut2; rw [hs2] at hcut1; rw [hs3] at hcut0
    have hbot := Koala7014.Bezout4Cap.mixedDeg4_bot_eq_I4 cs hcs_ch
    have hI4_eq : (I4 (cs 0) (cs 1) (cs 2) (cs 3) : ℚ) = (M4 C_P C_P ray1 : ℚ) := by
      change (I4 (ray1, 0) (C_P, 0) (C_P, 0) UClass4 : ℚ) = _
      rw [I4_static_three_U, M4_symm12, M4_symm23]
    exact hcut3.trans (hsat2.trans (hcut2.trans (hsat1.trans (hcut1.trans (hcut0.trans (le_of_eq (hbot.trans hI4_eq)))))))
  have hfin_cmp : Module.finrank BaseField (MvPolynomial (Fin (k + 1)) BaseField ⧸ A3) ≤ Module.finrank BaseField (Poly4 ⧸ I3) := by
    have h := hfin_cut3 a1 t2 a2 t3 a3 I1 I2 (le_satBy I01 a) le_rfl (le_satBy I12 a) le_rfl (hA3_eq ▸ hua_A3) hfin_I3
    rwa [← hA3_eq] at h
  have hA_deg_le : MvPolynomial.affineDegree A ≤ (M4 C_P C_P ray1 : ℚ) :=
    hA_le_A1.trans (hA1_le_A2.trans (hA2_le_A3.trans ((le_of_eq (MvPolynomial.affineDegree_eq_finrank A3)).trans
      ((Nat.cast_le.mpr hfin_cmp).trans hI3_deg))))
  have hcnt := threefold_family_count_param M F hT_lt hkT hA_prime hA_dim hsub fun γ hγ =>
    honA γ (hsub hγ) ((Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr (by simp [staticJetPoint])))
      (hane γ hγ) (honR γ hγ)
  linarith

/-- **Dimension-2 Invariant Surface Count (`dim2_inv_count_A3`):**
For an irreducible `z`-free `S` with `S ∣ prolong3 a Fp (k + 1)` (`prolong3 (k + 1) ≠ 0`) and
`flowA3 a Fp S ∈ staticSurfaceIdeal S`, bounds `|Γ_Q| <= 1 + 6 * M4 (exactCap4 S) C_P ray1`. -/
private lemma dim2_inv_count_A3 {h_cap T : ℕ} {u del} (M : P1.ModelAt h_cap u del)
    {Γ : Finset K} (F : P1.FamilyAt T M Γ)
    (hT_lt : n7000 + 2 * (b7000 + M.overhead.toNat) < 3 * T)
    (hkT : b7000 + M.overhead.toNat < T)
    (hkp : b7000 + M.overhead.toNat < p7000)
    {rb rj : ℕ} (hrb : 2 ≤ rb) (hrj : 3 ≤ rj)
    {R : Poly5s} {a Fp : Poly4}
    (haCap : HasCap2D a (rb - 1) (rj - 3)) (hFCap : HasCap2D Fp rb rj)
    (haE : ∀ m ∈ a.support, m 2 = 0)
    (hReq : R = emb4to5 a * MvPolynomial.X 3 - emb4to5 Fp)
    (hwtR : TrueWeightLT5 R (b7000 + M.overhead.toNat) p7000)
    (hPne : prolong3 a Fp (b7000 + M.overhead.toNat + 1) ≠ 0)
    {S : Poly4} (hSirr : Irreducible S) (hSZ : IsZFree S)
    (hSdvd : S ∣ prolong3 a Fp (b7000 + M.overhead.toNat + 1))
    (hSinv : flowA3 a Fp S ∈ staticSurfaceIdeal S)
    {Γ_Q : Finset K} (hsub : Γ_Q ⊆ Γ)
    (honR : ∀ γ ∈ Γ_Q, MvPolynomial.eval (staticJetPoint5 M F γ) R = 0)
    (hane : ∀ γ ∈ Γ_Q, MvPolynomial.eval (staticJetPoint M F γ) a ≠ 0)
    (honS : ∀ γ ∈ Γ_Q, MvPolynomial.eval (staticJetPoint M F γ) S = 0) :
    let k := b7000 + M.overhead.toNat
    let C_P := supportCap4 (rb + k * (rb - 1)) (rj + k * (rj - 2))
    (Γ_Q.card : ℚ) ≤ 1 + 6 * (M4 (exactCap4 S) C_P ray1 : ℚ) := by
  classical
  set k := b7000 + M.overhead.toNat
  have hk3 : 3 ≤ k := by dsimp only [k, b7000]; omega
  let D_P := rb + k * (rb - 1)
  let U := rj + k * (rj - 2)
  let C_P := supportCap4 D_P U
  have hChP : Chamber4 C_P := chamber4_supportCap4 D_P U
  have hU6 : 6 ≤ U := by
    have : 3 * 1 ≤ k * (rj - 2) := Nat.mul_le_mul hk3 (by omega)
    dsimp only [U]; omega
  have haZ : IsZFree a := isZFree_of_hasCap2D haCap
  have hFZ : IsZFree Fp := isZFree_of_hasCap2D hFCap
  let Q := staticSurfaceIdeal S
  by_cases ha_in : a ∈ Q
  · have hemp : Γ_Q = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun γ hγ => hane γ hγ (by
      have honQ : Q ≤ pointKer4 (staticJetPoint M F γ) := by
        dsimp only [Q, staticSurfaceIdeal]; rw [Ideal.span_le]; rintro _ (rfl | rfl)
        · exact RingHom.mem_ker.mpr (honS γ hγ)
        · exact RingHom.mem_ker.mpr (by simp [staticJetPoint])
      exact RingHom.mem_ker.mp (honQ ha_in))
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    have hnn : (0 : ℚ) ≤ (M4 (exactCap4 S) C_P ray1 : ℚ) := by
      exact_mod_cast M4_nonneg (chamber4_exactCap4 S) hChP chamber4_ray1
    linarith
  obtain ⟨hQ_prime, hQ_dim, hQ_dimLE, _⟩ := staticSurfaceIdeal_isPrime_and_dim hSirr hSZ
  have hX3_in : MvPolynomial.X 3 ∈ Q := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hP_in : prolong3 a Fp (k + 1) ∈ Q := Ideal.mem_of_dvd Q hSdvd (Ideal.subset_span (Set.mem_insert _ _))
  have hflowQ : ∀ f ∈ Q, flowA3 a Fp f ∈ Q := fun f hf => by
    dsimp only [Q, staticSurfaceIdeal] at hf; rw [Ideal.mem_span_pair] at hf
    obtain ⟨u, v, rfl⟩ := hf
    rw [flowA3_add, flowA3_mul, flowA3_mul, flowA3_X3, mul_zero, zero_add]
    exact Ideal.add_mem Q (Ideal.add_mem Q (Ideal.mul_mem_left Q _ hSinv)
      (Ideal.mul_mem_right _ Q (Ideal.subset_span (Set.mem_insert _ _)))) (Ideal.mul_mem_right _ Q hX3_in)
  have hdrop : ∀ (Pτ : Ideal Poly4), Pτ.IsPrime → MvPolynomial.X 3 ∈ Pτ → Pτ ≤ Q →
      (∀ f ∈ Pτ, flowA3 a Fp f ∈ Pτ) → prolong3 a Fp (k + 1) ∈ Pτ →
      (MvPolynomial.affineHilbertPolynomial Pτ).natDegree ≤ 2 := fun Pτ _ hX3 _ _ hPτ => by
    obtain ⟨hI3_prime, hI3_dim, _⟩ := ideal_span_X3_prime_and_dim
    have hPnot : prolong3 a Fp (k + 1) ∉ (Ideal.span {MvPolynomial.X (3 : Fin 4)} : Ideal Poly4) :=
      not_mem_span_X3_of_isZFree_ne_zero (isZFree_prolong3 haZ hFZ _) hPne
    have hle : Ideal.span {MvPolynomial.X 3} ⊔ Ideal.span {prolong3 a Fp (k + 1)} ≤ Pτ :=
      sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hX3) ((Ideal.span_singleton_le_iff_mem _).mpr hPτ)
    have hcut := (MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
      hI3_prime hPnot (b := (prolong3 a Fp (k + 1)).totalDegree) le_rfl).1
    exact (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hle).trans (by omega)
  obtain ⟨A_L, hA_prime, hA_dim, ha_not_A, honA, _, hfin_cut2, _⟩ :=
    invariant_trajectory_char_p_A3 M F hkp haZ hFZ haE hReq hwtR hQ_prime hX3_in ha_in hP_in hflowQ hQ_dim hdrop
  let xB : BaseField := algebraMap (Polynomial L) BaseField Polynomial.X
  let LX : MvPolynomial (Fin (k + 1)) BaseField := ∑ j : Fin (k + 1), MvPolynomial.C (xB ^ (j : ℕ)) * MvPolynomial.X j
  let A := A_L.map (MvPolynomial.map (algebraMap L BaseField))
  have hLX_hom : LX.IsHomogeneous 1 := MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => by
    simpa using (MvPolynomial.isHomogeneous_C (Fin (k + 1)) (xB ^ (j : ℕ))).mul (MvPolynomial.isHomogeneous_X BaseField j)
  have hInf_B : Infinite BaseField :=
    Infinite.of_injective (algebraMap L BaseField)
      ((IsFractionRing.injective (Polynomial L) BaseField).comp Polynomial.C_injective)
  let PsA1 : Finset (Ideal (MvPolynomial (Fin (k + 1)) BaseField)) :=
    insert A (A ⊔ Ideal.span {jetCoeffAlgHom k a}).minimalPrimesFinset
  obtain ⟨badA1, hbadA1⟩ := exists_scalar_avoiding_primes4 PsA1
    (fun P0 hP0 => by rcases Finset.mem_insert.mp hP0 with rfl | hQm; exact hA_prime; exact (Ideal.mem_minimalPrimesFinset.mp hQm).isPrime)
    LX 1 (fun P0 hP0 h1 => by
      rcases Finset.mem_insert.mp hP0 with rfl | hQm
      · exact hA_prime.ne_top (Ideal.eq_top_of_isUnit_mem A h1 isUnit_one)
      · exact (Ideal.mem_minimalPrimesFinset.mp hQm).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem P0 h1 isUnit_one))
  obtain ⟨badQ1, hbadQ1⟩ := exists_scalar_avoiding_primes4 ({Q} : Finset (Ideal Poly4))
    (fun P0 hP0 => by rw [Finset.mem_singleton.mp hP0]; exact hQ_prime) (MvPolynomial.X 0) 1
    (fun P0 hP0 h1 => by rw [Finset.mem_singleton.mp hP0] at h1; exact hQ_prime.ne_top (Ideal.eq_top_of_isUnit_mem Q h1 isUnit_one))
  obtain ⟨a1, ha1⟩ := Set.Infinite.nonempty (Set.infinite_univ.sdiff (badA1 ∪ badQ1).finite_toSet)
  have ha1_A : a1 ∉ badA1 := fun h => ha1.2 (Finset.mem_union_left _ h)
  have ha1_Q : a1 ∉ badQ1 := fun h => ha1.2 (Finset.mem_union_right _ h)
  have hLX_nA : LX - MvPolynomial.C a1 ∉ A := by simpa [mul_one] using hbadA1 a1 ha1_A A (Finset.mem_insert_self _ _)
  have hLX_nAa : ∀ P0 ∈ (A ⊔ Ideal.span {jetCoeffAlgHom k a}).minimalPrimes, LX - MvPolynomial.C a1 ∉ P0 := fun P0 hP0 => by
    simpa [mul_one] using hbadA1 a1 ha1_A P0 (Finset.mem_insert_of_mem (Ideal.mem_minimalPrimesFinset.mpr hP0))
  have hX0_not_Q : MvPolynomial.X 0 - MvPolynomial.C a1 ∉ Q := by
    simpa [mul_one] using hbadQ1 a1 ha1_Q Q (Finset.mem_singleton_self Q)
  obtain ⟨_, hnzd_LX⟩ := mccoy_nzd_LX k A_L
  let A1 := A ⊔ Ideal.span {LX - MvPolynomial.C a1}
  have hA1_drop : (MvPolynomial.affineHilbertPolynomial A1).natDegree ≤ 1 := by
    have hdeg1 : (LX - MvPolynomial.C a1).totalDegree ≤ 1 := (MvPolynomial.totalDegree_sub _ _).trans (max_le hLX_hom.totalDegree_le (by simp))
    have hcut := (MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime hA_prime hLX_nA hdeg1).1
    dsimp only [A1, A]; omega
  obtain ⟨hA1_dim1, hA_le_A1⟩ := affineDegree_le_linear_cut_of_nzd hA_prime.ne_top hLX_hom a1
    (by rw [hA_dim]; exact hA1_drop) hnzd_LX (by rw [hA_dim]; omega)
  rw [hA_dim] at hA1_dim1
  have hA1_ne_top : A1 ≠ ⊤ := fun htop => by
    dsimp only [A1, A] at htop; rw [htop, MvPolynomial.affineHilbertPolynomial_top, Polynomial.natDegree_zero] at hA1_dim1; omega
  have hA1a_dim0 : (MvPolynomial.affineHilbertPolynomial (A1 ⊔ Ideal.span {jetCoeffAlgHom k a})).natDegree = 0 := by
    have hAa_le1 : (MvPolynomial.affineHilbertPolynomial (A ⊔ Ideal.span {jetCoeffAlgHom k a})).natDegree ≤ 1 := by
      have hcut := (MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
        hA_prime ha_not_A (b := (jetCoeffAlgHom k a).totalDegree) le_rfl).1
      dsimp only [A, k] at hcut hA_dim ⊢; omega
    have heq : A1 ⊔ Ideal.span {jetCoeffAlgHom k a} = (A ⊔ Ideal.span {jetCoeffAlgHom k a}) ⊔ Ideal.span {LX - MvPolynomial.C a1} := by
      dsimp only [A1]; rw [sup_assoc, sup_comm (Ideal.span {LX - MvPolynomial.C a1}), ← sup_assoc]
    rw [heq]; exact Nat.eq_zero_of_le_zero (natDegree_cut_le_pred4 (r := 1) le_rfl hAa_le1 hLX_nAa)
  have hfin_A1a : Module.Finite BaseField (MvPolynomial (Fin (k + 1)) BaseField ⧸ (A1 ⊔ Ideal.span {jetCoeffAlgHom k a})) :=
    MvPolynomial.moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hA1a_dim0
  obtain ⟨t2, _, hnzd_Lt2⟩ := exists_t2_nzd_Lt k A1
  let Lt2 : MvPolynomial (Fin (k + 1)) BaseField := ∑ j : Fin (k + 1), MvPolynomial.C (t2 ^ (j : ℕ)) * MvPolynomial.X j
  have hLt2_hom : Lt2.IsHomogeneous 1 := MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => by
    simpa using (MvPolynomial.isHomogeneous_C (Fin (k + 1)) (t2 ^ (j : ℕ))).mul (MvPolynomial.isHomogeneous_X BaseField j)
  let I01 := Q ⊔ Ideal.span {MvPolynomial.X 0 - MvPolynomial.C a1}
  let I1 := satBy I01 a
  have hAss_fin : (associatedPrimes Poly4 (Poly4 ⧸ I1)).Finite := associatedPrimes.finite Poly4 (Poly4 ⧸ I1)
  obtain ⟨badA2, hbadA2⟩ := exists_scalar_avoiding_primes4 A1.minimalPrimesFinset
    (fun P0 hP0 => (Ideal.mem_minimalPrimesFinset.mp hP0).isPrime) Lt2 1
    (fun P0 hP0 h1 => (Ideal.mem_minimalPrimesFinset.mp hP0).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem P0 h1 isUnit_one))
  let T0 := ∑ r ∈ Finset.range (k + 1), MvPolynomial.C ((t2 - xB) ^ r * ((r.factorial : ℕ) : BaseField)⁻¹) * clearedDerivA3 a Fp k r
  obtain ⟨badI1, hbadI1⟩ := exists_scalar_avoiding_primes4 hAss_fin.toFinset
    (fun P0 hP0 => (hAss_fin.mem_toFinset.mp hP0).1) T0 (a ^ (k - 2))
    (fun P0 hP0 hpow => not_mem_associatedPrimes_satBy I01 a (hAss_fin.mem_toFinset.mp hP0)
      ((hAss_fin.mem_toFinset.mp hP0).1.mem_of_pow_mem _ hpow))
  obtain ⟨a2, ha2_not, hua_A2⟩ := exists_scalar_making_unit A1 (jetCoeffAlgHom k a) Lt2 hfin_A1a (badA2 ∪ badI1)
  have ha2_A : a2 ∉ badA2 := fun h => ha2_not (Finset.mem_union_left _ h)
  have ha2_I : a2 ∉ badI1 := fun h => ha2_not (Finset.mem_union_right _ h)
  let A2 := A1 ⊔ Ideal.span {Lt2 - MvPolynomial.C a2}
  have hA2_eq : A2 = A ⊔ Ideal.span {LX - MvPolynomial.C a1, Lt2 - MvPolynomial.C a2} := by
    dsimp only [A2, A1]; rw [sup_assoc, ← Ideal.span_union, Set.union_singleton, Set.pair_comm]
  have hA2_dim0 : (MvPolynomial.affineHilbertPolynomial A2).natDegree = 0 :=
    Nat.eq_zero_of_le_zero (natDegree_cut_le_pred4 (r := 1) le_rfl (le_of_eq hA1_dim1) fun P0 hP0 => by
      simpa [mul_one] using hbadA2 a2 ha2_A P0 (Ideal.mem_minimalPrimesFinset.mpr hP0))
  have hA1_le_A2 : MvPolynomial.affineDegree A1 ≤ MvPolynomial.affineDegree A2 :=
    (affineDegree_le_linear_cut_of_nzd hA1_ne_top hLt2_hom a2 (by rw [hA1_dim1, hA2_dim0]) hnzd_Lt2 (by rw [hA1_dim1])).2
  have : Module.Finite BaseField (MvPolynomial (Fin (k + 1)) BaseField ⧸ A2) :=
    MvPolynomial.moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hA2_dim0
  have hX0_reg : IsLeftRegular (Ideal.Quotient.mk Q (MvPolynomial.X 0 - MvPolynomial.C a1)) := by
    have : IsDomain (Poly4 ⧸ Q) := Ideal.Quotient.isDomain Q
    intro x y hxy; exact mul_left_cancel₀ (mt Ideal.Quotient.eq_zero_iff_mem.mp hX0_not_Q) hxy
  have htay_reg : IsLeftRegular (Ideal.Quotient.mk I1 (cutA3 a Fp k t2 a2)) := fun u v huv => by
    dsimp only at huv; have hsub0 : Ideal.Quotient.mk I1 (cutA3 a Fp k t2 a2) * (u - v) = 0 := by rw [mul_sub, huv, sub_self]
    by_contra hne
    have hzd : cutA3 a Fp k t2 a2 ∈ ⋃ P0 ∈ associatedPrimes Poly4 (Poly4 ⧸ I1), (P0 : Set Poly4) := by
      rw [biUnion_associatedPrimes_eq_zero_divisors]; exact ⟨u - v, sub_ne_zero.mpr hne, hsub0⟩
    obtain ⟨P0, hP0, hmem⟩ := Set.mem_iUnion₂.mp hzd
    exact hbadI1 a2 ha2_I P0 (hAss_fin.mem_toFinset.mpr hP0) hmem
  have hdim_I01 : DimLE4 I01 1 := dimLE4_after_section hX0_reg hQ_dimLE
  have hdim_I1 : DimLE4 I1 1 := dimLE4_of_le (le_satBy I01 a) hdim_I01
  let I2 := I1 ⊔ Ideal.span {cutA3 a Fp k t2 a2}
  have hdim_I2 : DimLE4 I2 0 := dimLE4_after_section htay_reg hdim_I1
  have hfin_I2 : Module.Finite BaseField (Poly4 ⧸ I2) := by
    by_cases htop : I2 = ⊤
    · rw [htop]; have : Subsingleton (Poly4 ⧸ (⊤ : Ideal Poly4)) := Ideal.Quotient.subsingleton_iff.mpr rfl; infer_instance
    · have h0 := (dimLE4_iff_hilbert_le htop 0).mp hdim_I2
      rw [natDegree_affineHilbertPolynomial_ext5_eq] at h0
      exact MvPolynomial.moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero (Nat.eq_zero_of_le_zero h0)
  let cs : Fin 4 → Class4 := ![(exactCap4 S, 0), (ray1, 0), (C_P, 0), UClass4]
  have hcs_ch : ∀ i, Chamber4 (cs i).1 := fun i => by
    fin_cases i <;> [exact chamber4_exactCap4 S; exact chamber4_ray1; exact hChP; exact chamber4_U]
  have hcs_cov : CoversCoords4 cs := coversCoords4_of_supportCap4 (by omega) (i := 2) rfl (j := 3) rfl
  have hX0_cap : HasCap4 (MvPolynomial.X 0 - MvPolynomial.C a1) (ray1, 0) := hasCap4_sub hasCap4_X_0 (hasCap4_C _ _)
  have htay_cap : HasCap4 (cutA3 a Fp k t2 a2) (C_P, 0) :=
    hasCap4_of_hasCap2D (hasCap2D_mono (by dsimp only [D_P]; have : (k - 2) * (rb - 1) ≤ k * (rb - 1) := Nat.mul_le_mul_right _ (by omega); omega)
      (by dsimp only [U]; have : (k - 2) * (rj - 2) ≤ k * (rj - 2) := Nat.mul_le_mul_right _ (by omega); omega)
      (hasCap2D_cutA3 (by omega) hrj hk3 haCap hFCap t2 a2))
  have hI2_deg : (Module.finrank BaseField (Poly4 ⧸ I2) : ℚ) ≤ (M4 (exactCap4 S) C_P ray1 : ℚ) := by
    rw [← mixedDeg4_empty_eq_finrank hcs_cov hdim_I2]
    have hcut2 := properCut4_poly4 cs I1 ∅ 2 (by decide) (by simpa using hdim_I1) (cutA3 a Fp k t2 a2) (by simpa [cs] using htay_cap) htay_reg
    have hsat := mixedDeg4_satBy_le hcs_cov (S := {2}) (by simpa using hdim_I01) a
    have hcut1 := properCut4_poly4 cs Q {2} 1 (by decide) (by simpa using hQ_dimLE) (MvPolynomial.X 0 - MvPolynomial.C a1) (by simpa [cs] using hX0_cap) hX0_reg
    have hsurf := mixedDeg4_staticSurfaceIdeal_le hcs_ch hSirr hSZ (by simpa [cs] using hasCap4_exactCap4 hSZ) (by simpa [cs] using hasCap4_X_3)
    have hs1 : insert (1 : Fin 4) ({2} : Finset (Fin 4)) = {1, 2} := by decide
    rw [hs1] at hcut1
    have hI4_eq : (I4 (cs 0) (cs 1) (cs 2) (cs 3) : ℚ) = (M4 (exactCap4 S) C_P ray1 : ℚ) := by
      change (I4 (exactCap4 S, 0) (ray1, 0) (C_P, 0) UClass4 : ℚ) = _
      rw [I4_static_three_U, M4_symm23]
    exact hcut2.trans (hsat.trans (hcut1.trans (hsurf.trans (le_of_eq hI4_eq))))
  have hfin_cmp : Module.finrank BaseField (MvPolynomial (Fin (k + 1)) BaseField ⧸ A2) ≤ Module.finrank BaseField (Poly4 ⧸ I2) := by
    have h := hfin_cut2 a1 t2 a2 I1 (le_satBy I01 a) le_rfl (hA2_eq ▸ hua_A2) hfin_I2
    rwa [← hA2_eq] at h
  have hA_deg_le : MvPolynomial.affineDegree A ≤ (M4 (exactCap4 S) C_P ray1 : ℚ) :=
    hA_le_A1.trans (hA1_le_A2.trans ((le_of_eq (MvPolynomial.affineDegree_eq_finrank A2)).trans
      ((Nat.cast_le.mpr hfin_cmp).trans hI2_deg)))
  have hcnt := surface_family_count_param M F hT_lt hkT hA_prime hA_dim hsub fun γ hγ =>
    honA γ (hsub hγ) (by
      rw [staticSurfaceIdeal, Ideal.span_le]; rintro _ (rfl | rfl)
      · exact RingHom.mem_ker.mpr (honS γ hγ)
      · exact RingHom.mem_ker.mpr (by simp [staticJetPoint]))
      (hane γ hγ) (honR γ hγ)
  linarith

/-- **Dimension-1 Invariant Curve Count (`dim1_inv_count_A3`):**
For any `flowA3 a Fp`-invariant 1D prime `C` containing `X 3` and `prolong3 (k + 1)` that avoids `a`
and satisfies `hdrop` (no invariant factor `S ∈ S_inv` lies in `C`), bounds
`|Γ_C| <= 3 * curveDeg4 C (ray1, 0) + curveDeg4 C (ray3, 0)`. -/
private lemma dim1_inv_count_A3 {h_cap T : ℕ} {u del} (M : P1.ModelAt h_cap u del)
    {Γ : Finset K} (F : P1.FamilyAt T M Γ)
    (hT_lt : n7000 + 2 * (b7000 + M.overhead.toNat) < 3 * T)
    (hkT : b7000 + M.overhead.toNat < T)
    (hkp : b7000 + M.overhead.toNat < p7000)
    {R : Poly5s} {a Fp : Poly4}
    (haZ : IsZFree a) (hFZ : IsZFree Fp) (haE : ∀ m ∈ a.support, m 2 = 0)
    (hReq : R = emb4to5 a * MvPolynomial.X 3 - emb4to5 Fp)
    (hwtR : TrueWeightLT5 R (b7000 + M.overhead.toNat) p7000)
    {C : Ideal Poly4} (hC_prime : C.IsPrime)
    (hC_dim1 : (MvPolynomial.affineHilbertPolynomial C).natDegree = 1)
    (hX3_in : MvPolynomial.X 3 ∈ C) (ha_not : a ∉ C)
    (hP_in : prolong3 a Fp (b7000 + M.overhead.toNat + 1) ∈ C)
    (hflowC : ∀ f ∈ C, flowA3 a Fp f ∈ C)
    (hdrop : ∀ (Pτ : Ideal Poly4), Pτ.IsPrime → MvPolynomial.X 3 ∈ Pτ → Pτ ≤ C →
      (∀ f ∈ Pτ, flowA3 a Fp f ∈ Pτ) → prolong3 a Fp (b7000 + M.overhead.toNat + 1) ∈ Pτ →
      (MvPolynomial.affineHilbertPolynomial Pτ).natDegree ≤ 1)
    {Γ_C : Finset K} (hsub : Γ_C ⊆ Γ)
    (honC : ∀ γ ∈ Γ_C, C ≤ pointKer4 (staticJetPoint M F γ))
    (honR : ∀ γ ∈ Γ_C, MvPolynomial.eval (staticJetPoint5 M F γ) R = 0)
    (hane : ∀ γ ∈ Γ_C, MvPolynomial.eval (staticJetPoint M F γ) a ≠ 0) :
    (Γ_C.card : ℚ) ≤ 3 * curveDeg4 C (ray1, 0) + curveDeg4 C (ray3, 0) := by
  classical
  set k := b7000 + M.overhead.toNat
  have hdimC : DimLE4 C 1 := (dimLE4_iff_hilbert_le hC_prime.ne_top 1).mpr (by rw [natDegree_affineHilbertPolynomial_ext5_eq]; omega)
  have hnd0 : ¬ DimLE4 C 0 := fun h0 => by
    have := (dimLE4_iff_hilbert_le hC_prime.ne_top 0).mp h0
    rw [natDegree_affineHilbertPolynomial_ext5_eq] at this; omega
  have hnn1 : 0 ≤ curveDeg4 C (ray1, 0) := mixedDeg4_nonneg _ C {0} (by simpa using hdimC)
  have hnn3 : 0 ≤ curveDeg4 C (ray3, 0) := mixedDeg4_nonneg _ C {0} (by simpa using hdimC)
  by_cases hemp : Γ_C = ∅
  · rw [hemp, Finset.card_empty, Nat.cast_zero]; linarith
  obtain ⟨γ0, hγ0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
  by_cases hconstY : ∃ c0 : BaseField, MvPolynomial.X 0 - MvPolynomial.C c0 ∈ C
  · obtain ⟨c0, hc0⟩ := hconstY
    have hcnt := static_curve_count_constY M F hc0 (staticJetPoint M F) (fun _ _ => rfl) hsub honC
    have h1_le : (1 : ℚ) ≤ curveDeg4 C (ray3, 0) := by
      have hJ0 : 1 ≤ curveDeg4 C J0Class4 :=
        one_le_curveDeg4_J0_of_vertical hC_prime hdimC hnd0 (honC γ0 hγ0) (by simpa [staticJetPoint, polyJetPoint] using hX3_in)
      exact hJ0
    have hq : (Γ_C.card : ℚ) ≤ 1 := by exact_mod_cast hcnt
    linarith
  · push Not at hconstY
    obtain ⟨A_L, hA_prime, hA_dim, ha_not_A, honA, hfin_cut1, _, _⟩ :=
      invariant_trajectory_char_p_A3 M F hkp haZ hFZ haE hReq hwtR hC_prime hX3_in ha_not hP_in hflowC hC_dim1 hdrop
    let xB : BaseField := algebraMap (Polynomial L) BaseField Polynomial.X
    let LX : MvPolynomial (Fin (k + 1)) BaseField := ∑ j : Fin (k + 1), MvPolynomial.C (xB ^ (j : ℕ)) * MvPolynomial.X j
    let A := A_L.map (MvPolynomial.map (algebraMap L BaseField))
    have hLX_hom : LX.IsHomogeneous 1 := MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => by
      simpa using (MvPolynomial.isHomogeneous_C (Fin (k + 1)) (xB ^ (j : ℕ))).mul (MvPolynomial.isHomogeneous_X BaseField j)
    have hInf_B : Infinite BaseField :=
      Infinite.of_injective (algebraMap L BaseField)
        ((IsFractionRing.injective (Polynomial L) BaseField).comp Polynomial.C_injective)
    have hAa_dim0 : (MvPolynomial.affineHilbertPolynomial (A ⊔ Ideal.span {jetCoeffAlgHom k a})).natDegree = 0 := by
      have hcut := (MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
        hA_prime ha_not_A (b := (jetCoeffAlgHom k a).totalDegree) le_rfl).1
      dsimp only [A, k] at hcut hA_dim ⊢; omega
    have hfin_Aa : Module.Finite BaseField (MvPolynomial (Fin (k + 1)) BaseField ⧸ (A ⊔ Ideal.span {jetCoeffAlgHom k a})) :=
      MvPolynomial.moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hAa_dim0
    obtain ⟨bad1, hbad1⟩ := exists_scalar_avoiding_primes4 ({A} : Finset _)
      (fun Q hQ => by rw [Finset.mem_singleton.mp hQ]; exact hA_prime) LX 1
      (fun Q hQ h1 => by rw [Finset.mem_singleton.mp hQ] at h1; exact hA_prime.ne_top (Ideal.eq_top_of_isUnit_mem A h1 isUnit_one))
    obtain ⟨a1, ha1_not, hua_A1⟩ := exists_scalar_making_unit A (jetCoeffAlgHom k a) LX hfin_Aa bad1
    have hLX_nA : LX - MvPolynomial.C a1 ∉ A := by simpa [mul_one] using hbad1 a1 ha1_not A (Finset.mem_singleton_self _)
    obtain ⟨_, hnzd_LX⟩ := mccoy_nzd_LX k A_L
    let A1 := A ⊔ Ideal.span {LX - MvPolynomial.C a1}
    have hA1_dim0 : (MvPolynomial.affineHilbertPolynomial A1).natDegree = 0 := by
      have hdeg1 : (LX - MvPolynomial.C a1).totalDegree ≤ 1 := (MvPolynomial.totalDegree_sub _ _).trans (max_le hLX_hom.totalDegree_le (by simp))
      have hcut := (MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime hA_prime hLX_nA hdeg1).1
      dsimp only [A1, A]; omega
    have hA_le_A1 : MvPolynomial.affineDegree A ≤ MvPolynomial.affineDegree A1 :=
      (affineDegree_le_linear_cut_of_nzd hA_prime.ne_top hLX_hom a1 (by rw [hA_dim, hA1_dim0]) hnzd_LX (by rw [hA_dim])).2
    have : Module.Finite BaseField (MvPolynomial (Fin (k + 1)) BaseField ⧸ A1) :=
      MvPolynomial.moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hA1_dim0
    let I1 := C ⊔ Ideal.span {MvPolynomial.X 0 - MvPolynomial.C a1}
    have hX0_reg : IsLeftRegular (Ideal.Quotient.mk C (MvPolynomial.X 0 - MvPolynomial.C a1)) := by
      have := hC_prime; have : IsDomain (Poly4 ⧸ C) := Ideal.Quotient.isDomain C
      intro x y hxy; exact mul_left_cancel₀ (mt Ideal.Quotient.eq_zero_iff_mem.mp (hconstY a1)) hxy
    have hdim_I1 : DimLE4 I1 0 := dimLE4_after_section hX0_reg hdimC
    have hfin_I1 : Module.Finite BaseField (Poly4 ⧸ I1) := by
      by_cases htop : I1 = ⊤
      · rw [htop]; have : Subsingleton (Poly4 ⧸ (⊤ : Ideal Poly4)) := Ideal.Quotient.subsingleton_iff.mpr rfl; infer_instance
      · have h0 := (dimLE4_iff_hilbert_le htop 0).mp hdim_I1
        rw [natDegree_affineHilbertPolynomial_ext5_eq] at h0
        exact MvPolynomial.moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero (Nat.eq_zero_of_le_zero h0)
    let cs0 : Fin 4 → Class4 := ![(ray1, 0), unitClass4, unitClass4, unitClass4]
    have hcs0_cov : CoversCoords4 cs0 := coversCoords4_of_unit (i := 1) (by simp [cs0, leClass4, leCap4, unitClass4, unitCap4])
    have hX0_cap : HasCap4 (MvPolynomial.X 0 - MvPolynomial.C a1) (ray1, 0) := hasCap4_sub hasCap4_X_0 (hasCap4_C _ _)
    have hI1_deg : (Module.finrank BaseField (Poly4 ⧸ I1) : ℚ) ≤ curveDeg4 C (ray1, 0) := by
      rw [← mixedDeg4_empty_eq_finrank hcs0_cov hdim_I1]
      have hcut1 := properCut4_poly4 cs0 C ∅ 0 (by decide) (by simpa using hdimC)
        (MvPolynomial.X 0 - MvPolynomial.C a1) (by simpa [cs0] using hX0_cap) hX0_reg
      simpa [cs0, curveDeg4] using hcut1
    have hA_deg_le : MvPolynomial.affineDegree A ≤ curveDeg4 C (ray1, 0) :=
      hA_le_A1.trans ((le_of_eq (MvPolynomial.affineDegree_eq_finrank A1)).trans
        ((Nat.cast_le.mpr (hfin_cut1 a1 hua_A1 hfin_I1)).trans hI1_deg))
    have hcnt := curve_family_count_param M F hT_lt hkT hA_prime (le_of_eq hA_dim) hsub
      fun γ hγ => honA γ (hsub hγ) (honC γ hγ) (hane γ hγ) (honR γ hγ)
    linarith

/-! ### Section 6: Master Regular-Chart & Complete Support-Chart Bounds + Range 2 Corollaries -/

/-- **Regular-Chart Support-Cap Theorem (`regular_support_bound_A3`):**
For any `W`-linear static equation `R = emb4to5 a * W - emb4to5 Fp` (`2 <= rb`, `3 <= rj <= 4`,
`C_P.1 < p7000`, `TrueWeightLT5 R k p7000`), every regular shift set `Γ_reg` (`eval a ≠ 0`, `eval R = 0`)
satisfies `(|Γ_reg| : ℚ) <= supportRegBound rb rj k`. -/
theorem regular_support_bound_A3 {u del} (M : P1.ModelAt 35599 u del)
    {Γ : Finset K} (F : P1.FamilyAt T7000 M Γ)
    (hlo : 201 ≤ M.overhead) (hhi : M.overhead ≤ 3849)
    {rb rj : ℕ} (hrb : 2 ≤ rb) (hrj : 3 ≤ rj)
    (hCP_lt : (supportCap4 (rb + (b7000 + M.overhead.toNat) * (rb - 1))
      (rj + (b7000 + M.overhead.toNat) * (rj - 2))).1 < p7000)
    {R : Poly5s} {a Fp : Poly4} (ha_ne : a ≠ 0)
    (haCap : HasCap2D a (rb - 1) (rj - 3)) (hFCap : HasCap2D Fp rb rj)
    (haE : ∀ m ∈ a.support, m 2 = 0)
    (hReq : R = emb4to5 a * MvPolynomial.X 3 - emb4to5 Fp)
    (hwtR : TrueWeightLT5 R (b7000 + M.overhead.toNat) p7000)
    {Γ_reg : Finset K} (hsub : Γ_reg ⊆ Γ)
    (honR : ∀ γ ∈ Γ_reg, MvPolynomial.eval (staticJetPoint5 M F γ) R = 0)
    (hane : ∀ γ ∈ Γ_reg, MvPolynomial.eval (staticJetPoint M F γ) a ≠ 0) :
    (Γ_reg.card : ℚ) ≤ supportRegBound rb rj (b7000 + M.overhead.toNat) := by
  classical
  set k := b7000 + M.overhead.toNat
  have hk3 : 3 ≤ k := by dsimp only [k, b7000]; omega
  have hT_lt : n7000 + 2 * k < 3 * T7000 := by dsimp only [k, n7000, b7000, T7000]; omega
  have hkT : k < T7000 := by dsimp only [k, b7000, T7000]; omega
  have hkp : k < p7000 := by dsimp only [k, b7000, p7000]; omega
  have hhi4476 : M.overhead ≤ 4476 := by omega
  have hCstat_lt : Cstat k < p7000 := by
    have hk_le : k ≤ 134920 := by dsimp only [k, b7000]; omega
    have h4k : 4 * k < p7000 := by dsimp only [p7000]; omega
    have hdiv_le : (2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) ≤ 2 * k * (n7000 - T7000) + (T7000 - k) - 1 :=
      Nat.div_le_self _ _
    have hdiv_lt : 2 + (2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) < p7000 := by
      have hnum : 2 * k * (n7000 - T7000) + (T7000 - k) - 1 ≤ 2 * 134920 * 83336 + 178808 := by
        dsimp only [n7000, T7000]; omega
      have hden : 43888 ≤ T7000 - k := by dsimp only [T7000]; omega
      have hq : (2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) ≤ (2 * 134920 * 83336 + 178808) / 43888 :=
        (Nat.div_le_div_right hnum).trans (Nat.div_le_div_left hden (by decide))
      have : (2 * 134920 * 83336 + 178808) / 43888 < 1000000 := by decide
      dsimp only [p7000]; omega
    unfold Cstat; exact max_lt h4k hdiv_lt
  let D_P := rb + k * (rb - 1)
  let U := rj + k * (rj - 2)
  let C_P := supportCap4 D_P U
  have hChP : Chamber4 C_P := chamber4_supportCap4 D_P U
  have hU6 : 6 ≤ U := by
    have : 3 * 1 ≤ k * (rj - 2) := Nat.mul_le_mul hk3 (by omega)
    dsimp only [U]; omega
  have haZ : IsZFree a := isZFree_of_hasCap2D haCap
  have hFZ : IsZFree Fp := isZFree_of_hasCap2D hFCap
  let P := prolong3 a Fp (k + 1)
  by_cases hP0 : P = 0
  · -- **BRANCH 1 (`prolong3 a Fp (k + 1) = 0`):** `dim = 3` trajectory!
    exact (dim3_inv_count_A3 M F hT_lt hkT hkp hrb hrj ha_ne haCap hFCap haE hReq hwtR hP0 hsub honR hane).trans
      (branch1_le_supportRegBound hrb hrj hk3)
  · -- **BRANCH 2 (`prolong3 a Fp (k + 1) ≠ 0`):** UFD `z`-free factorization `Sfacs`!
    have hP_cap2D : HasCap2D P (rb + (k - 2) * (rb - 1)) (rj + (k - 2) * (rj - 2)) := by
      simpa only [show k + 1 - 3 = k - 2 by omega] using hasCap2D_prolong3 (by omega) hrj haCap hFCap (k + 1) (by omega)
    have hP_cap : HasCap4 P (C_P, 0) := hasCap4_of_hasCap2D (hasCap2D_mono
      (by dsimp only [D_P]; have : (k - 2) * (rb - 1) ≤ k * (rb - 1) := Nat.mul_le_mul_right _ (by omega); omega)
      (by dsimp only [U]; have : (k - 2) * (rj - 2) ≤ k * (rj - 2) := Nat.mul_le_mul_right _ (by omega); omega) hP_cap2D)
    have hPZ : IsZFree P := isZFree_of_hasCap2D hP_cap2D
    have hP_exact_le : leCap4 (exactCap4 P) C_P := leCap4_exactCap4_of_hasCap4 hP_cap
    have hP_deg_le_L : (exactCap4 P).1 ≤ D_P := by
      have h1 : (exactCap4 P).1 ≤ rb + (k - 2) * (rb - 1) := Finset.sup_le fun m hm => (hP_cap2D m hm).2.1
      have : (k - 2) * (rb - 1) ≤ k * (rb - 1) := Nat.mul_le_mul_right _ (by omega)
      dsimp only [D_P]; omega
    -- Every `γ ∈ Γ_reg` satisfies `hODE_g` and `eval P = 0`.
    have hODE_reg : ∀ γ ∈ Γ_reg,
        MvPolynomial.eval (polyJetPoint (liftPoly (F.scalar γ))) a *
          algebraMap (Polynomial L) BaseField (Polynomial.derivative^[3] (liftPoly (F.scalar γ))) =
          MvPolynomial.eval (polyJetPoint (liftPoly (F.scalar γ))) (6 * Fp) := fun γ hγ => by
      have h0 : MvPolynomial.eval (polyJetPoint5 (liftPoly (F.scalar γ))) R = 0 := honR γ hγ
      rw [hReq, map_sub, map_mul, eval_polyJetPoint5_emb4to5, eval_polyJetPoint5_emb4to5, MvPolynomial.eval_X, sub_eq_zero] at h0
      have h3 : (6 : BaseField) * polyJetPoint5 (liftPoly (F.scalar γ)) 3 =
          algebraMap (Polynomial L) BaseField (Polynomial.derivative^[3] (liftPoly (F.scalar γ))) := by
        have h6 := congrArg (algebraMap (Polynomial L) BaseField) (Koala7065.QuadJetBase.six_mul_hasse3 (liftPoly (F.scalar γ)))
        simpa only [polyJetPoint5, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, map_mul, map_ofNat] using h6
      rw [map_mul, map_ofNat, ← h0, ← h3]; ring
    have honP : ∀ γ ∈ Γ_reg, MvPolynomial.eval (staticJetPoint M F γ) P = 0 := fun γ hγ => by
      have hg_deg : (liftPoly (F.scalar γ)).natDegree ≤ k := by
        have hm := (F.mark γ (hsub hγ)).scalar_degree; rw [liftPoly, Polynomial.natDegree_map]
        rcases hm with h0 | hle
        · simp [h0]
        · have hk_val : (P1.k : ℤ) - 1 = (b7000 : ℤ) := by decide
          dsimp only [k]; omega
      change MvPolynomial.eval (polyJetPoint (liftPoly (F.scalar γ))) (prolong3 a Fp (k + 1)) = 0
      rw [eval_prolong3_polyJetPoint haZ hFZ haE (liftPoly (F.scalar γ)) (hODE_reg γ hγ) (k + 1) (by omega),
        Polynomial.iterate_derivative_eq_zero (lt_of_le_of_lt hg_deg (Nat.lt_succ_self k)), map_zero, mul_zero]
    obtain ⟨Sfacs, hS_props, hprod_dvd, hcard_le, hprime_cov⟩ := factors_zfree_cover hPZ hP0
    let S_inv := Sfacs.filter fun S => flowA3 a Fp S ∈ staticSurfaceIdeal S
    let S_noninv := Sfacs.filter fun S => flowA3 a Fp S ∉ staticSurfaceIdeal S
    let Γ_inv := Γ_reg.filter fun γ => ∃ S ∈ S_inv, MvPolynomial.eval (staticJetPoint M F γ) S = 0
    let Γ_rem := Γ_reg.filter fun γ => ∀ S ∈ S_inv, MvPolynomial.eval (staticJetPoint M F γ) S ≠ 0
    have hsplit : Γ_reg.card = Γ_inv.card + Γ_rem.card := by
      have h1 := Finset.card_filter_add_card_filter_not (s := Γ_reg)
        (p := fun γ => ∃ S ∈ S_inv, MvPolynomial.eval (staticJetPoint M F γ) S = 0)
      have heq : Γ_reg.filter (fun γ => ¬ ∃ S ∈ S_inv, MvPolynomial.eval (staticJetPoint M F γ) S = 0) = Γ_rem := by
        ext γ; simp [Γ_rem]
      rw [heq] at h1; exact h1.symm
    -- Piece 1: `Γ_inv` via `dim2_inv_count_A3` summed over `S ∈ S_inv`!
    have hinv_bound : (Γ_inv.card : ℚ) ≤
        (S_inv.card : ℚ) + 6 * ∑ S ∈ S_inv, (M4 (exactCap4 S) C_P ray1 : ℚ) := by
      have hcov : Γ_inv ⊆ S_inv.biUnion fun S => Γ_inv.filter fun γ => MvPolynomial.eval (staticJetPoint M F γ) S = 0 := by
        intro γ hγ; obtain ⟨_, S, hS, hS0⟩ := Finset.mem_filter.mp hγ
        exact Finset.mem_biUnion.mpr ⟨S, hS, Finset.mem_filter.mpr ⟨hγ, hS0⟩⟩
      have hcle : (Γ_inv.card : ℚ) ≤ ∑ S ∈ S_inv, ((Γ_inv.filter fun γ => MvPolynomial.eval (staticJetPoint M F γ) S = 0).card : ℚ) := by
        exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      refine hcle.trans ?_
      calc ∑ S ∈ S_inv, ((Γ_inv.filter fun γ => MvPolynomial.eval (staticJetPoint M F γ) S = 0).card : ℚ)
          ≤ ∑ S ∈ S_inv, (1 + 6 * (M4 (exactCap4 S) C_P ray1 : ℚ)) := by
            refine Finset.sum_le_sum fun S hS => ?_
            obtain ⟨hSfac, hSflow⟩ := Finset.mem_filter.mp hS
            obtain ⟨hSirr, hSZ, hSdvd, _⟩ := hS_props S hSfac
            exact dim2_inv_count_A3 M F hT_lt hkT hkp hrb hrj haCap hFCap haE hReq hwtR hP0 hSirr hSZ hSdvd hSflow
              ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hsub))
              (fun γ hγ => honR γ (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1)
              (fun γ hγ => hane γ (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1)
              (fun γ hγ => (Finset.mem_filter.mp hγ).2)
        _ = (S_inv.card : ℚ) + 6 * ∑ S ∈ S_inv, (M4 (exactCap4 S) C_P ray1 : ℚ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
    -- Piece 2: `Γ_rem` via `S_noninv`!
    have hrem_bound : (Γ_rem.card : ℚ) ≤
        ∑ S ∈ S_noninv, ((M4 (exactCap4 S) C_P C_P : ℚ) + 3 * (M4 (exactCap4 S) C_P ray1 : ℚ) + (M4 (exactCap4 S) C_P ray3 : ℚ)) := by
      have hcov_S : Γ_rem ⊆ S_noninv.biUnion fun S => Γ_rem.filter fun γ => MvPolynomial.eval (staticJetPoint M F γ) S = 0 := by
        intro γ hγ; obtain ⟨hγreg, hnoinv⟩ := Finset.mem_filter.mp hγ
        have hPker : P ∈ pointKer4 (staticJetPoint M F γ) := RingHom.mem_ker.mpr (honP γ hγreg)
        obtain ⟨S, hSfac, hSker⟩ := hprime_cov (pointKer4 (staticJetPoint M F γ)) (RingHom.ker_isPrime _) hPker
        have hS0 : MvPolynomial.eval (staticJetPoint M F γ) S = 0 := RingHom.mem_ker.mp hSker
        have hSnon : S ∈ S_noninv := Finset.mem_filter.mpr ⟨hSfac, fun hflow => hnoinv S (Finset.mem_filter.mpr ⟨hSfac, hflow⟩) hS0⟩
        exact Finset.mem_biUnion.mpr ⟨S, hSnon, Finset.mem_filter.mpr ⟨hγ, hS0⟩⟩
      have hcle_S : (Γ_rem.card : ℚ) ≤ ∑ S ∈ S_noninv, ((Γ_rem.filter fun γ => MvPolynomial.eval (staticJetPoint M F γ) S = 0).card : ℚ) := by
        exact_mod_cast (Finset.card_le_card hcov_S).trans Finset.card_biUnion_le
      refine hcle_S.trans (Finset.sum_le_sum fun S hS => ?_)
      obtain ⟨hSfac, hSnonflow⟩ := Finset.mem_filter.mp hS
      obtain ⟨hSirr, hSZ, hSdvd, _⟩ := hS_props S hSfac
      let Γ_S := Γ_rem.filter fun γ => MvPolynomial.eval (staticJetPoint M F γ) S = 0
      let Q := staticSurfaceIdeal S
      obtain ⟨hQ_prime, hQ_dim, hQ_dimLE, _⟩ := staticSurfaceIdeal_isPrime_and_dim hSirr hSZ
      let J_S := Q ⊔ Ideal.span {flowA3 a Fp S}
      let Ts := J_S.minimalPrimesFinset
      have hS_cap2D : HasCap2D S (rb + (k - 2) * (rb - 1)) (rj + (k - 2) * (rj - 2)) :=
        hasCap2D_of_dvd hP0 hP_cap2D hSdvd
      have hS_cap_CP : HasCap4 S (C_P, 0) := hasCap4_of_hasCap2D (hasCap2D_mono
        (by dsimp only [D_P]; have : (k - 2) * (rb - 1) ≤ k * (rb - 1) := Nat.mul_le_mul_right _ (by omega); omega)
        (by dsimp only [U]; have : (k - 2) * (rj - 2) ≤ k * (rj - 2) := Nat.mul_le_mul_right _ (by omega); omega) hS_cap2D)
      have hFS_cap_CP : HasCap4 (flowA3 a Fp S) (C_P, 0) := hasCap4_of_hasCap2D (hasCap2D_mono
        (by dsimp only [D_P]; have : (k - 2) * (rb - 1) + (rb - 1) ≤ k * (rb - 1) := by
              rw [show (k - 2) * (rb - 1) + (rb - 1) = (k - 2 + 1) * (rb - 1) by rw [Nat.add_mul, one_mul]]
              exact Nat.mul_le_mul_right _ (by omega)
            omega)
        (by dsimp only [U]; have : (k - 2) * (rj - 2) + (rj - 2) ≤ k * (rj - 2) := by
              rw [show (k - 2) * (rj - 2) + (rj - 2) = (k - 2 + 1) * (rj - 2) by rw [Nat.add_mul, one_mul]]
              exact Nat.mul_le_mul_right _ (by omega)
            omega)
        (hasCap2D_flowA3 (by omega) hrj haCap hFCap hS_cap2D))
      have honJS : ∀ γ ∈ Γ_S, J_S ≤ pointKer4 (staticJetPoint M F γ) := fun γ hγ => by
        obtain ⟨hγrem, hS0⟩ := Finset.mem_filter.mp hγ
        have hγreg := (Finset.mem_filter.mp hγrem).1
        refine sup_le (by dsimp only [Q, staticSurfaceIdeal]; rw [Ideal.span_le]; rintro _ (rfl | rfl)
                          · exact RingHom.mem_ker.mpr hS0
                          · exact RingHom.mem_ker.mpr (by simp [staticJetPoint]))
          ((Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr ?_))
        exact (eval_flowA3_iter_polyJetPoint (liftPoly (F.scalar γ)) haZ hFZ (hODE_reg γ hγreg) hSZ hS0 1).2
      have hcov_C : Γ_S ⊆ Ts.biUnion fun C => Γ_S.filter fun γ => C ≤ pointKer4 (staticJetPoint M F γ) := by
        intro γ hγ
        have : (pointKer4 (staticJetPoint M F γ)).IsPrime := RingHom.ker_isPrime _
        obtain ⟨C, hCmin, hCle⟩ := Ideal.exists_minimalPrimes_le (honJS γ hγ)
        exact Finset.mem_biUnion.mpr ⟨C, Ideal.mem_minimalPrimesFinset.mpr hCmin, Finset.mem_filter.mpr ⟨hγ, hCle⟩⟩
      have hcle_C : (Γ_S.card : ℚ) ≤ ∑ C ∈ Ts, ((Γ_S.filter fun γ => C ≤ pointKer4 (staticJetPoint M F γ)).card : ℚ) := by
        exact_mod_cast (Finset.card_le_card hcov_C).trans Finset.card_biUnion_le
      -- Weighted divisor bounds for `C_P`, `ray1`, and `ray3`!
      let wC (C : Ideal Poly4) : ℕ :=
        if h : J_S.IsMinimalPrime C then
          if (Cstat k : ℕ∞) ≤ LengthAt4 J_S C h.isPrime then Cstat k else (LengthAt4 J_S C h.isPrime).toNat
        else 1
      have hdiv_gen : ∀ (D0 : Cap4) (hD0 : Chamber4 D0) (wt : Ideal Poly4 → ℕ)
          (hwt_le : ∀ C ∈ Ts, ∃ hm : J_S.IsMinimalPrime C, (wt C : ℕ∞) ≤ LengthAt4 J_S C hm.isPrime),
          ∑ C ∈ Ts, (wt C : ℚ) * curveDeg4 C (D0, 0) ≤ (M4 (exactCap4 S) C_P D0 : ℚ) := fun D0 hD0 wt hwt_le => by
        let cs : Fin 4 → Class4 := ![(exactCap4 S, 0), (D0, 0), (C_P, 0), UClass4]
        have hcs_ch : ∀ i, Chamber4 (cs i).1 := fun i => by
          fin_cases i <;> [exact chamber4_exactCap4 S; exact hD0; exact hChP; exact chamber4_U]
        have hcs_cov : CoversCoords4 cs := coversCoords4_of_supportCap4 (by omega) (i := 2) rfl (j := 3) rfl
        have hdiv := divisorBound4_poly4 hcs_cov Q {1} 2 hQ_prime (by decide) (by simpa using hQ_dimLE)
          (flowA3 a Fp S) (by simpa [cs] using hFS_cap_CP) hSnonflow Ts id wt (Set.injOn_id _) hwt_le
        have hsurf := mixedDeg4_staticSurfaceIdeal_le hcs_ch hSirr hSZ
          (by simpa [cs] using hasCap4_exactCap4 hSZ) (by simpa [cs] using hasCap4_X_3)
        have h1 : ∑ C ∈ Ts, (wt C : ℚ) * mixedDeg4 cs C {1} = ∑ C ∈ Ts, (wt C : ℚ) * curveDeg4 C (D0, 0) := by
          refine Finset.sum_congr rfl fun C hC => ?_
          have hCm := Ideal.mem_minimalPrimesFinset.mp hC
          have hcut := natDegree_ext5_principalCut hQ_prime hSnonflow hCm
          rw [natDegree_affineHilbertPolynomial_ext5_eq Q, hQ_dim] at hcut
          have hdimC : DimLE4 C 1 := (dimLE4_iff_hilbert_le hCm.isPrime.ne_top 1).mpr (by omega)
          have hU1 : 1 ≤ C_P.1 ∧ 1 ≤ C_P.2.1 ∧ 1 ≤ C_P.2.2.1 ∧ 2 ≤ C_P.2.2.2 := by
            unfold C_P supportCap4; dsimp only; exact ⟨le_trans (by omega) (le_max_right D_P _), by omega, by omega, by omega⟩
          rw [mixedDeg4_curve_eq_curveDeg4_at hdimC hcs_ch (i := 1) (by
            simp only [cs, Equiv.swap_apply_def, Fin.reduceEq, ite_true, ite_false, leClass4, leCap4,
              addClass4, addCap4, unitClass4, unitCap4, UClass4, Matrix.cons_val_zero, Matrix.cons_val]
            exact ⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩)]; rfl
        simp only [id_eq] at hdiv; rw [h1] at hdiv
        have hset : insert (2 : Fin 4) ({1} : Finset (Fin 4)) = {1, 2} := by decide
        rw [hset] at hdiv
        have hI4_eq : (I4 (cs 0) (cs 1) (cs 2) (cs 3) : ℚ) = (M4 (exactCap4 S) C_P D0 : ℚ) := by
          change (I4 (exactCap4 S, 0) (D0, 0) (C_P, 0) UClass4 : ℚ) = _
          rw [I4_static_three_U, M4_symm23]
        exact hdiv.trans (hsurf.trans (le_of_eq hI4_eq))
      have hsum_CP : ∑ C ∈ Ts, (wC C : ℚ) * curveDeg4 C (C_P, 0) ≤ (M4 (exactCap4 S) C_P C_P : ℚ) :=
        hdiv_gen C_P hChP wC fun C hC => by
          have hCm : J_S.IsMinimalPrime C := Ideal.mem_minimalPrimesFinset.mp hC
          refine ⟨hCm, ?_⟩
          dsimp only [wC]; rw [dite_eq_left hCm]
          split_ifs with hbig
          · exact hbig
          · have hlt : LengthAt4 J_S C hCm.isPrime < (Cstat k : ℕ∞) := not_le.mp hbig
            have hne : LengthAt4 J_S C hCm.isPrime ≠ ⊤ := ne_top_of_lt hlt
            rw [ENat.natCast_toNat hne]
      have hsum_r1 : ∑ C ∈ Ts, curveDeg4 C (ray1, 0) ≤ (M4 (exactCap4 S) C_P ray1 : ℚ) := by
        simpa using hdiv_gen ray1 chamber4_ray1 (fun _ => 1) fun C hC =>
          ⟨Ideal.mem_minimalPrimesFinset.mp hC, one_le_lengthAt4 (Ideal.mem_minimalPrimesFinset.mp hC)⟩
      have hsum_r3 : ∑ C ∈ Ts, curveDeg4 C (ray3, 0) ≤ (M4 (exactCap4 S) C_P ray3 : ℚ) := by
        simpa using hdiv_gen ray3 chamber4_ray3 (fun _ => 1) fun C hC =>
          ⟨Ideal.mem_minimalPrimesFinset.mp hC, one_le_lengthAt4 (Ideal.mem_minimalPrimesFinset.mp hC)⟩
      -- Bound each 1D minimal prime `C ∈ Ts`!
      have hper_C : ∀ C ∈ Ts, ((Γ_S.filter fun γ => C ≤ pointKer4 (staticJetPoint M F γ)).card : ℚ) ≤
          (wC C : ℚ) * curveDeg4 C (C_P, 0) + 3 * curveDeg4 C (ray1, 0) + curveDeg4 C (ray3, 0) := fun C hC => by
        have hCm : J_S.IsMinimalPrime C := Ideal.mem_minimalPrimesFinset.mp hC
        have hcut := natDegree_ext5_principalCut hQ_prime hSnonflow hCm
        rw [natDegree_affineHilbertPolynomial_ext5_eq Q, hQ_dim] at hcut
        have hC_dim1 : (MvPolynomial.affineHilbertPolynomial C).natDegree = 1 := by
          rw [natDegree_affineHilbertPolynomial_ext5_eq C] at hcut; omega
        have hdimC : DimLE4 C 1 := (dimLE4_iff_hilbert_le hCm.isPrime.ne_top 1).mpr (by rw [natDegree_affineHilbertPolynomial_ext5_eq]; omega)
        have hnd0 : ¬ DimLE4 C 0 := fun h0 => by
          have := (dimLE4_iff_hilbert_le hCm.isPrime.ne_top 0).mp h0
          rw [natDegree_affineHilbertPolynomial_ext5_eq] at this; omega
        have hnnCP : 0 ≤ curveDeg4 C (C_P, 0) := mixedDeg4_nonneg _ C {0} (by simpa using hdimC)
        have hnn1 : 0 ≤ curveDeg4 C (ray1, 0) := mixedDeg4_nonneg _ C {0} (by simpa using hdimC)
        have hnn3 : 0 ≤ curveDeg4 C (ray3, 0) := mixedDeg4_nonneg _ C {0} (by simpa using hdimC)
        let Γ_C := Γ_S.filter fun γ => C ≤ pointKer4 (staticJetPoint M F γ)
        by_cases hemp : Γ_C = ∅
        · change (Γ_C.card : ℚ) ≤ _; rw [hemp, Finset.card_empty, Nat.cast_zero]
          have : 0 ≤ (wC C : ℚ) * curveDeg4 C (C_P, 0) := mul_nonneg (Nat.cast_nonneg _) hnnCP
          linarith
        obtain ⟨γ0, hγ0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        have hX3_C : MvPolynomial.X 3 ∈ C := hCm.1.2 (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
        have hS_C : S ∈ C := hCm.1.2 (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert _ _)))
        have hdeg_CP_pos : 1 ≤ curveDeg4 C (C_P, 0) := by
          have hJ0 : 1 ≤ curveDeg4 C J0Class4 :=
            one_le_curveDeg4_J0_of_vertical hCm.isPrime hdimC hnd0 (Finset.mem_filter.mp hγ0).2
              (by simpa [staticJetPoint, polyJetPoint] using hX3_C)
          have hU2 : 2 ≤ (supportCap4 D_P U).2.2.2 := by unfold supportCap4; dsimp only; omega
          have hD1 : 1 ≤ (supportCap4 D_P U).1 := by unfold supportCap4; dsimp only; exact le_trans (by omega) (le_max_right D_P _)
          have hT1 : 1 ≤ (supportCap4 D_P U).2.1 := by unfold supportCap4; dsimp only; omega
          have hU1 : 1 ≤ (supportCap4 D_P U).2.2.1 := by unfold supportCap4; dsimp only; omega
          exact hJ0.trans (curveDeg4_mono hdimC chamber4_J0 hChP (leClass4_mk hD1 hT1 hU1 hU2 le_rfl))
        by_cases hbig : (Cstat k : ℕ∞) ≤ LengthAt4 J_S C hCm.isPrime
        · -- **Case A (`Cstat k <= LengthAt4 J_S C`):** `static_curve_count_of_mem` gives `<= Cstat k * curveDeg4 C (C_P, 0)`!
          have hw_eq : (wC C : ℚ) = (Cstat k : ℚ) := by dsimp only [wC]; rw [dite_eq_left hCm, ite_eq_left hbig]
          rw [hw_eq]
          have hcnt := static_curve_count_of_mem M F hlo hhi4476 hCm.isPrime hdimC hChP hCP_lt hdeg_CP_pos
            hSirr.ne_zero hS_cap_CP hS_C
            (fun γ (hγ : γ ∈ Γ_C) => hsub (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1).1)
            (fun γ (hγ : γ ∈ Γ_C) => (Finset.mem_filter.mp hγ).2)
          linarith
        · -- **Case B (`LengthAt4 J_S C < Cstat k < p7000`):** finite-length iterated-flow dichotomy!
          have hlt : LengthAt4 J_S C hCm.isPrime < (Cstat k : ℕ∞) := not_le.mp hbig
          have hfin : LengthAt4 J_S C hCm.isPrime ≠ ⊤ := ne_top_of_lt hlt
          set len := (LengthAt4 J_S C hCm.isPrime).toNat
          have hlen_ge1 : 1 ≤ len := by
            have h1 := one_le_lengthAt4 hCm; rw [← ENat.natCast_toNat hfin] at h1; exact_mod_cast h1
          have hlen_lt_C : len < Cstat k := by
            rw [← ENat.natCast_toNat hfin] at hlt; exact_mod_cast hlt
          have hlen_lt_p : len < p7000 := lt_trans hlen_lt_C hCstat_lt
          have hw_eq : (wC C : ℚ) = (len : ℚ) := by dsimp only [wC]; rw [dite_eq_left hCm, ite_eq_right hbig]
          rw [hw_eq]
          rcases flowA3_invariant_or_exists_iter_not_mem hCm.isPrime hCm hfin hlen_lt_p with hflowC | ⟨m, hm2, hm_le, hm_not⟩
          · -- **Subcase B2 (`C` is `flowA3`-invariant):** `dim1_inv_count_A3`!
            have ha_nC : a ∉ C := fun haC =>
              hane γ0 (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hγ0).1).1).1
                (RingHom.mem_ker.mp ((Finset.mem_filter.mp hγ0).2 haC))
            have hP_C : P ∈ C := Ideal.mem_of_dvd C hSdvd hS_C
            have hno_inv_C : ∀ S0 ∈ S_inv, S0 ∉ C := fun S0 hS0 hS0C =>
              (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hγ0).1).1).2 S0 hS0
                (RingHom.mem_ker.mp ((Finset.mem_filter.mp hγ0).2 hS0C))
            have hdrop_C : ∀ (Pτ : Ideal Poly4), Pτ.IsPrime → MvPolynomial.X 3 ∈ Pτ → Pτ ≤ C →
                (∀ f ∈ Pτ, flowA3 a Fp f ∈ Pτ) → P ∈ Pτ → (MvPolynomial.affineHilbertPolynomial Pτ).natDegree ≤ 1 := by
              intro Pτ hPτ_pr hX3_Pτ hPτ_le hflowPτ hP_Pτ
              obtain ⟨S0, hS0fac, hS0_Pτ⟩ := hprime_cov Pτ hPτ_pr hP_Pτ
              have hS0_ninv : flowA3 a Fp S0 ∉ staticSurfaceIdeal S0 := fun hfl =>
                hno_inv_C S0 (Finset.mem_filter.mpr ⟨hS0fac, hfl⟩) (hPτ_le hS0_Pτ)
              obtain ⟨hS0_irr, hS0_Z, _, _⟩ := hS_props S0 hS0fac
              obtain ⟨hQ0_pr, hQ0_dim, _, _⟩ := staticSurfaceIdeal_isPrime_and_dim hS0_irr hS0_Z
              have hQ0_le : staticSurfaceIdeal S0 ⊔ Ideal.span {flowA3 a Fp S0} ≤ Pτ :=
                sup_le (by rw [staticSurfaceIdeal, Ideal.span_le]; rintro _ (rfl | rfl); exact hS0_Pτ; exact hX3_Pτ)
                  ((Ideal.span_singleton_le_iff_mem _).mpr (hflowPτ S0 hS0_Pτ))
              have hcut0 := (MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
                hQ0_pr hS0_ninv (b := (flowA3 a Fp S0).totalDegree) le_rfl).1
              exact (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hQ0_le).trans (by omega)
            have hcnt := dim1_inv_count_A3 M F hT_lt hkT hkp haZ hFZ haE hReq hwtR hCm.isPrime hC_dim1
              hX3_C ha_nC hP_C hflowC hdrop_C
              (fun γ (hγ : γ ∈ Γ_C) => hsub (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1).1)
              (fun γ (hγ : γ ∈ Γ_C) => (Finset.mem_filter.mp hγ).2)
              (fun γ (hγ : γ ∈ Γ_C) => honR γ (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1).1)
              (fun γ (hγ : γ ∈ Γ_C) => hane γ (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1).1)
            have : 0 ≤ (len : ℚ) * curveDeg4 C (C_P, 0) := mul_nonneg (Nat.cast_nonneg _) hnnCP
            linarith
          · -- **Subcase B1 (`(flowA3 a Fp)^[m] S ∉ C`, `2 ≤ m ≤ len + 1`):** `curve_proper_cut_count` with `scaleCap4 len C_P`!
            have hm_le' : m ≤ len + 1 := hm_le
            have hm_mul : k - 2 + m ≤ len * k := by
              by_cases hlen1 : len = 1
              · rw [hlen1, one_mul]; omega
              · have h1 : (len - 1) * 1 ≤ (len - 1) * (k - 1) := Nat.mul_le_mul_left _ (by omega)
                have h2 : len * k + 1 = (len - 1) * (k - 1) + len + k := by
                  zify [hlen_ge1, show 1 ≤ k by omega]; ring
                omega
            have hm_cap : HasCap4 ((flowA3 a Fp)^[m] S) (scaleCap4 len C_P, 0) := by
              have h2d := hasCap2D_flowA3_iter (by omega) hrj haCap hFCap hS_cap2D m
              have hD_le : rb + (k - 2) * (rb - 1) + m * (rb - 1) ≤ len * D_P := by
                dsimp only [D_P]
                have h1 : (k - 2) * (rb - 1) + m * (rb - 1) = (k - 2 + m) * (rb - 1) := (Nat.add_mul _ _ _).symm
                have h2 : (k - 2 + m) * (rb - 1) ≤ (len * k) * (rb - 1) := Nat.mul_le_mul_right _ hm_mul
                have h3 : rb ≤ len * rb := Nat.le_mul_of_pos_left rb hlen_ge1
                rw [Nat.mul_add, ← Nat.mul_assoc]; omega
              have hU_le : rj + (k - 2) * (rj - 2) + m * (rj - 2) ≤ len * U := by
                dsimp only [U]
                have h1 : (k - 2) * (rj - 2) + m * (rj - 2) = (k - 2 + m) * (rj - 2) := (Nat.add_mul _ _ _).symm
                have h2 : (k - 2 + m) * (rj - 2) ≤ (len * k) * (rj - 2) := Nat.mul_le_mul_right _ hm_mul
                have h3 : rj ≤ len * rj := Nat.le_mul_of_pos_left rj hlen_ge1
                rw [Nat.mul_add, ← Nat.mul_assoc]; omega
              have h2d' : HasCap2D ((flowA3 a Fp)^[m] S) (len * D_P) (len * U) := hasCap2D_mono hD_le hU_le h2d
              have hcap_le : leClass4 (supportCap4 (len * D_P) (len * U), 0) (scaleCap4 len C_P, 0) := by
                have hhalf : (len * U + 1) / 2 ≤ len * ((U + 1) / 2) := by
                  have hU_le2 : U ≤ 2 * ((U + 1) / 2) := by omega
                  have hmul : len * U ≤ len * (2 * ((U + 1) / 2)) := Nat.mul_le_mul_left len hU_le2
                  have hmul' : len * U ≤ 2 * (len * ((U + 1) / 2)) := by linarith
                  omega
                have hmax : max (len * D_P) (2 * ((len * U + 1) / 2)) ≤ len * max D_P (2 * ((U + 1) / 2)) := by
                  refine max_le (Nat.mul_le_mul_left len (le_max_left _ _)) ?_
                  calc 2 * ((len * U + 1) / 2) ≤ 2 * (len * ((U + 1) / 2)) := Nat.mul_le_mul_left 2 hhalf
                    _ = len * (2 * ((U + 1) / 2)) := by ring
                    _ ≤ len * max D_P (2 * ((U + 1) / 2)) := Nat.mul_le_mul_left len (le_max_right _ _)
                unfold C_P supportCap4 scaleCap4
                dsimp only
                rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2), Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
                exact leClass4_mk hmax (by calc 2 * ((len * U + 1) / 2) ≤ 2 * (len * ((U + 1) / 2)) := Nat.mul_le_mul_left 2 hhalf
                  _ = len * (2 * ((U + 1) / 2)) := by ring) hhalf (by calc 2 * ((len * U + 1) / 2) ≤ 2 * (len * ((U + 1) / 2)) := Nat.mul_le_mul_left 2 hhalf
                  _ = len * (2 * ((U + 1) / 2)) := by ring) le_rfl
              exact hasCap4_mono hcap_le (hasCap4_of_hasCap2D h2d')
            have hcnt := curve_proper_cut_count M F hCm.isPrime hdimC (chamber4_scale hChP len) hm_cap hm_not
              (staticJetPoint M F) (staticJetPoint_injOn M F)
              (fun γ (hγ : γ ∈ Γ_C) => hsub (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1).1)
              (fun γ (hγ : γ ∈ Γ_C) => (Finset.mem_filter.mp hγ).2)
              (fun γ (hγ : γ ∈ Γ_C) => (eval_flowA3_iter_polyJetPoint (liftPoly (F.scalar γ)) haZ hFZ
                (hODE_reg γ (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1).1) hSZ
                (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).2 m).2)
            have hsc := curveDeg4_scale hdimC hChP (n := len) (c := (C_P, 0))
            simp only [Koala7014.Bezout4Cap.scaleClass4, mul_zero] at hsc
            rw [hsc] at hcnt
            linarith
      calc (Γ_S.card : ℚ)
          ≤ ∑ C ∈ Ts, ((Γ_S.filter fun γ => C ≤ pointKer4 (staticJetPoint M F γ)).card : ℚ) := hcle_C
        _ ≤ ∑ C ∈ Ts, ((wC C : ℚ) * curveDeg4 C (C_P, 0) + 3 * curveDeg4 C (ray1, 0) + curveDeg4 C (ray3, 0)) :=
            Finset.sum_le_sum hper_C
        _ = (∑ C ∈ Ts, (wC C : ℚ) * curveDeg4 C (C_P, 0)) + 3 * (∑ C ∈ Ts, curveDeg4 C (ray1, 0)) +
              (∑ C ∈ Ts, curveDeg4 C (ray3, 0)) := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ (M4 (exactCap4 S) C_P C_P : ℚ) + 3 * (M4 (exactCap4 S) C_P ray1 : ℚ) + (M4 (exactCap4 S) C_P ray3 : ℚ) := by
            linarith
    -- Combine `Γ_inv` + `Γ_rem` using `sum_M4_exactCap4_le_of_prod_dvd`!
    have hS_ne : ∀ S ∈ Sfacs, S ≠ 0 := fun S hS => (hS_props S hS).1.ne_zero
    have hsum_CP_all : ∑ S ∈ S_noninv, (M4 (exactCap4 S) C_P C_P : ℚ) ≤ (J4 C_P : ℚ) := by
      have hsub1 : ∑ S ∈ S_noninv, M4 (exactCap4 S) C_P C_P ≤ ∑ S ∈ Sfacs, M4 (exactCap4 S) C_P C_P :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun S _ _ => M4_nonneg (chamber4_exactCap4 S) hChP hChP
      have hsum2 := sum_M4_exactCap4_le_of_prod_dvd hS_ne hP0 hprod_dvd hChP hChP
      have hmono := M4_mono (chamber4_exactCap4 P) hChP hChP hChP hChP hChP hP_exact_le (leCap4_refl C_P) (leCap4_refl C_P)
      rw [M4_diag] at hmono
      exact_mod_cast hsub1.trans (hsum2.trans hmono)
    have hsum_r1_all : 6 * (∑ S ∈ S_inv, (M4 (exactCap4 S) C_P ray1 : ℚ)) +
        3 * (∑ S ∈ S_noninv, (M4 (exactCap4 S) C_P ray1 : ℚ)) ≤ 6 * (M4 C_P C_P ray1 : ℚ) := by
      have hnn_non : 0 ≤ ∑ S ∈ S_noninv, (M4 (exactCap4 S) C_P ray1 : ℚ) :=
        Finset.sum_nonneg fun S _ => by exact_mod_cast M4_nonneg (chamber4_exactCap4 S) hChP chamber4_ray1
      have hpart_r1 : ∑ S ∈ S_inv, M4 (exactCap4 S) C_P ray1 + ∑ S ∈ S_noninv, M4 (exactCap4 S) C_P ray1 =
          ∑ S ∈ Sfacs, M4 (exactCap4 S) C_P ray1 :=
        Finset.sum_filter_add_sum_filter_not Sfacs (fun S => flowA3 a Fp S ∈ staticSurfaceIdeal S) _
      have hsum2 := sum_M4_exactCap4_le_of_prod_dvd hS_ne hP0 hprod_dvd hChP chamber4_ray1
      have hmono := M4_mono (chamber4_exactCap4 P) hChP hChP hChP chamber4_ray1 chamber4_ray1
        hP_exact_le (leCap4_refl C_P) (leCap4_refl ray1)
      have hallQ : (∑ S ∈ S_inv, (M4 (exactCap4 S) C_P ray1 : ℚ)) + (∑ S ∈ S_noninv, (M4 (exactCap4 S) C_P ray1 : ℚ)) ≤
          (M4 C_P C_P ray1 : ℚ) := by
        exact_mod_cast (hpart_r1.le.trans (hsum2.trans hmono))
      linarith
    have hsum_r3_all : ∑ S ∈ S_noninv, (M4 (exactCap4 S) C_P ray3 : ℚ) ≤ (M4 C_P C_P ray3 : ℚ) := by
      have hsub1 : ∑ S ∈ S_noninv, M4 (exactCap4 S) C_P ray3 ≤ ∑ S ∈ Sfacs, M4 (exactCap4 S) C_P ray3 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun S _ _ => M4_nonneg (chamber4_exactCap4 S) hChP chamber4_ray3
      have hsum2 := sum_M4_exactCap4_le_of_prod_dvd hS_ne hP0 hprod_dvd hChP chamber4_ray3
      have hmono := M4_mono (chamber4_exactCap4 P) hChP hChP hChP chamber4_ray3 chamber4_ray3
        hP_exact_le (leCap4_refl C_P) (leCap4_refl ray3)
      exact_mod_cast hsub1.trans (hsum2.trans hmono)
    have hSinv_le_L : (S_inv.card : ℚ) ≤ (D_P : ℚ) := by
      have : S_inv.card ≤ D_P := (Finset.card_le_card (Finset.filter_subset _ _)).trans (hcard_le.trans hP_deg_le_L)
      exact_mod_cast this
    have hsplitQ : (Γ_reg.card : ℚ) = (Γ_inv.card : ℚ) + (Γ_rem.card : ℚ) := by exact_mod_cast hsplit
    have hrem_exp : ∑ S ∈ S_noninv, ((M4 (exactCap4 S) C_P C_P : ℚ) + 3 * (M4 (exactCap4 S) C_P ray1 : ℚ) + (M4 (exactCap4 S) C_P ray3 : ℚ)) =
        (∑ S ∈ S_noninv, (M4 (exactCap4 S) C_P C_P : ℚ)) + 3 * (∑ S ∈ S_noninv, (M4 (exactCap4 S) C_P ray1 : ℚ)) +
        (∑ S ∈ S_noninv, (M4 (exactCap4 S) C_P ray3 : ℚ)) := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hrem_exp] at hrem_bound
    dsimp only [supportRegBound]
    linarith

/-- **Complete Order-3 Support-Chart Theorem (`quad_support_bound_7065`):**
For ANY irreducible static 3-fold `R : Poly5s` with `HasCap5 R ((rb, rj, rc, rd), 0)`, `2 <= rb`,
`3 <= rj <= 4`, `1 <= R.degreeOf 3`, `TrueWeightLT5 R k p7000`, and `C_P.1 < p7000`,
bounds ALL shifts `Γ_R` vanishing on `R` across Range 2 (`201 <= M.overhead <= 3,849`) by
`total5 (max rb rj, rj, rc, rd) (rb - 1, rj - 3, 0, 0) k + supportRegBound rb rj k`. -/
theorem quad_support_bound_7065 {u del} (M : P1.ModelAt 35599 u del)
    {Γ : Finset K} (F : P1.FamilyAt T7000 M Γ)
    (hlo : 201 ≤ M.overhead) (hhi : M.overhead ≤ 3849)
    {rb rj rc rd : ℕ} (hrb : 2 ≤ rb) (hrj3 : 3 ≤ rj) (hrj4 : rj ≤ 4)
    (hCP_lt : (supportCap4 (rb + (b7000 + M.overhead.toNat) * (rb - 1))
      (rj + (b7000 + M.overhead.toNat) * (rj - 2))).1 < p7000)
    {R : Poly5s} (hRirr : Irreducible R)
    (hRcap : HasCap5 R ((rb, rj, rc, rd), 0))
    (hRW : 1 ≤ R.degreeOf 3)
    (hwtR : TrueWeightLT5 R (b7000 + M.overhead.toNat) p7000)
    {Γ_R : Finset K} (hsub : Γ_R ⊆ Γ)
    (honR : ∀ γ ∈ Γ_R, MvPolynomial.eval (staticJetPoint5 M F γ) R = 0) :
    (Γ_R.card : ℚ) ≤
      total5 (max rb rj, rj, rc, rd) (rb - 1, rj - 3, 0, 0) (b7000 + M.overhead.toNat) +
        supportRegBound rb rj (b7000 + M.overhead.toNat) := by
  classical
  set k := b7000 + M.overhead.toNat
  have hT_lt : n7000 + 2 * k < 3 * T7000 := by dsimp only [k, n7000, b7000, T7000]; omega
  have hkT : k < T7000 := by dsimp only [k, b7000, T7000]; omega
  have h2Tk : 2 * (T7000 - k) ≤ k := by dsimp only [k, b7000, T7000]; omega
  have hkp : k < p7000 := by dsimp only [k, b7000, p7000]; omega
  obtain ⟨ha5_ne, hndvd, ha5_cap, ha5_wt, hReq, haCap, haE, hFCap⟩ :=
    extract_a_F hrb hrj3 hrj4 hRirr hRcap hRW hwtR
  set a5 := varCoeff5 3 1 R
  set F5 := -varCoeff5 3 0 R
  set a := dropW54 a5
  set Fp := dropW54 F5
  have ha_ne : a ≠ 0 := fun h0 => ha5_ne (by
    have hfree : IsFree5 3 a5 := isFree5_varCoeff5 3 1 R
    rw [← emb4to5_dropW54_of_isFree5 hfree]
    change emb4to5 a = 0; rw [h0, map_zero])
  have hev_a : ∀ γ : K, MvPolynomial.eval (staticJetPoint5 M F γ) a5 = MvPolynomial.eval (staticJetPoint M F γ) a := fun γ => by
    have hfree : IsFree5 3 a5 := isFree5_varCoeff5 3 1 R
    change MvPolynomial.eval (polyJetPoint5 (liftPoly (F.scalar γ))) a5 =
      MvPolynomial.eval (polyJetPoint (liftPoly (F.scalar γ))) (dropW54 a5)
    exact (eval_polyJetPoint_dropW54 (liftPoly (F.scalar γ)) hfree).symm
  let Γ_sing := Γ_R.filter fun γ => MvPolynomial.eval (staticJetPoint M F γ) a = 0
  let Γ_reg := Γ_R.filter fun γ => MvPolynomial.eval (staticJetPoint M F γ) a ≠ 0
  have hsplit : Γ_R.card = Γ_sing.card + Γ_reg.card :=
    (Finset.card_filter_add_card_filter_not (s := Γ_R) (p := fun γ => MvPolynomial.eval (staticJetPoint M F γ) a = 0)).symm
  let P_R : Cap5 := (max rb rj, rj, rc, rd)
  let Q_a : Cap5 := (rb - 1, rj - 3, 0, 0)
  have hChP : Chamber5 P_R := le_max_right rb rj
  have hChQ : Chamber5 Q_a := by dsimp only [Chamber5, Q_a]; omega
  have hrb_le_CP : rb ≤ (supportCap4 (rb + k * (rb - 1)) (rj + k * (rj - 2))).1 := by
    unfold supportCap4; dsimp only; exact le_trans (Nat.le_add_right rb _) (le_max_left _ _)
  have hBp : P_R.1 < p7000 := by dsimp only [P_R, p7000] at *; omega
  have hrb_small : rb ≤ 20000 := by
    have hk_lo : 131272 ≤ k := by dsimp only [k, b7000]; omega
    have h1 : k * (rb - 1) < p7000 := by
      have : rb + k * (rb - 1) ≤ (supportCap4 (rb + k * (rb - 1)) (rj + k * (rj - 2))).1 := le_max_left _ _
      omega
    have h2 : 131272 * (rb - 1) < 2130706433 := lt_of_le_of_lt (Nat.mul_le_mul_right _ hk_lo) h1
    omega
  have hL_bound : MV4 P_R Q_a unitCap5 unitCap5 < (p7000 : ℚ) := by
    have hleP : leCap5 P_R (20000, 4, rc, rd) := ⟨by dsimp only [P_R]; omega, hrj4, le_rfl, le_rfl⟩
    have hleQ : leCap5 Q_a (20000, 1, 0, 0) := ⟨by dsimp only [Q_a]; omega, by dsimp only [Q_a]; omega, le_rfl, le_rfl⟩
    have hleU : leCap5 unitCap5 unitCap5 := ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
    have hChU : Chamber5 unitCap5 := by unfold Chamber5 unitCap5; dsimp only; omega
    have hmono := MV4_mono hChP hChQ hChU hChU
      (by unfold Chamber5; dsimp only; omega : Chamber5 (20000, 4, rc, rd))
      (by unfold Chamber5; dsimp only; omega : Chamber5 (20000, 1, 0, 0))
      hChU hChU hleP hleQ hleU hleU
    have hnum : MV4 (20000, 4, rc, rd) (20000, 1, 0, 0) unitCap5 unitCap5 < (p7000 : ℚ) := by
      unfold MV4 MV4Z unitCap5 p7000; norm_num
    exact lt_of_le_of_lt hmono hnum
  have hRcap' : HasCap5 R (P_R, 0) := fun m hm => by
    have h := hRcap m hm
    simp only [Koala7065.QuadJetBase.Support5Cap, Set.mem_ofPred_eq, P_R] at h ⊢
    exact ⟨h.1, le_trans h.2.1 (le_max_left rb rj), h.2.2⟩
  have hsing := graph_surface2_in_A4_bound M F hT_lt hkT h2Tk hkp hChP hChQ hBp hL_bound
    hRirr hndvd hRcap' ha5_cap hRW hwtR ha5_wt ((Finset.filter_subset _ _).trans hsub)
    (fun γ hγ => honR γ (Finset.mem_filter.mp hγ).1)
    (fun γ hγ => (hev_a γ).trans (Finset.mem_filter.mp hγ).2)
  have hreg := regular_support_bound_A3 M F hlo hhi hrb hrj3 hCP_lt ha_ne haCap hFCap haE hReq hwtR
    ((Finset.filter_subset _ _).trans hsub)
    (fun γ hγ => honR γ (Finset.mem_filter.mp hγ).1)
    (fun γ hγ => (Finset.mem_filter.mp hγ).2)
  have hsplitQ : (Γ_R.card : ℚ) = (Γ_sing.card : ℚ) + (Γ_reg.card : ℚ) := by exact_mod_cast hsplit
  linarith

/-! ### Section 7: Certified Range 2 Numerical Corollaries (`201 <= M.overhead <= 3,849`) -/

private lemma total5_mono_of_le {P1 P2 Q1 Q2 : Cap5} {k1 k2 : ℕ}
    (hP1 : Chamber5 P1) (hP2 : Chamber5 P2) (hQ1 : Chamber5 Q1) (hQ2 : Chamber5 Q2)
    (hleP : leCap5 P1 P2) (hleQ : leCap5 Q1 Q2) (hk : k1 ≤ k2) :
    total5 P1 Q1 k1 ≤ total5 P2 Q2 k2 := by
  have hChA1 : Chamber5 (addCap5 P1 Q1) := by unfold Chamber5 at hP1 hQ1 ⊢; unfold addCap5; dsimp only at hP1 hQ1 ⊢; omega
  have hChA2 : Chamber5 (addCap5 P2 Q2) := by unfold Chamber5 at hP2 hQ2 ⊢; unfold addCap5; dsimp only at hP2 hQ2 ⊢; omega
  have hleA : leCap5 (addCap5 P1 Q1) (addCap5 P2 Q2) :=
    ⟨Nat.add_le_add hleP.1 hleQ.1, Nat.add_le_add hleP.2.1 hleQ.2.1,
     Nat.add_le_add hleP.2.2.1 hleQ.2.2.1, Nat.add_le_add hleP.2.2.2 hleQ.2.2.2⟩
  have h1 := MV4_mono hP1 hQ1 hP1 hP1 hP2 hQ2 hP2 hP2 hleP hleQ hleP hleP
  have h2 := MV4_mono hP1 hQ1 hChA1 hP1 hP2 hQ2 hChA2 hP2 hleP hleQ hleA hleP
  have h3 := MV4_mono hP1 hQ1 chamber5_ray5 hP1 hP2 hQ2 chamber5_ray5 hP2 hleP hleQ ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩ hleP
  have hnn1 := MV4_nonneg hP1 hQ1 hP1 hP1
  have hnn2 := MV4_nonneg hP1 hQ1 hChA1 hP1
  have hnn3 := MV4_nonneg hP1 hQ1 chamber5_ray5 hP1
  have hkQ : (k1 : ℚ) ≤ (k2 : ℚ) := by exact_mod_cast hk
  have hk1nn : (0 : ℚ) ≤ (k1 : ℚ) := Nat.cast_nonneg k1
  have hk_sq : ((k1 : ℚ) + 1) * (k1 : ℚ) ≤ ((k2 : ℚ) + 1) * (k2 : ℚ) := by nlinarith
  have ht1 : (34 * (k1 : ℚ) + 9) * MV4 P1 Q1 P1 P1 ≤ (34 * (k2 : ℚ) + 9) * MV4 P2 Q2 P2 P2 := by nlinarith
  have ht2 : (4 * (k1 : ℚ) + 2) * MV4 P1 Q1 (addCap5 P1 Q1) P1 ≤ (4 * (k2 : ℚ) + 2) * MV4 P2 Q2 (addCap5 P2 Q2) P2 := by nlinarith
  have ht3 : ((k1 : ℚ) + 1) * (k1 : ℚ) * (3 * MV4 P1 Q1 P1 P1 + 2 * MV4 P1 Q1 ray5 P1) ≤
      ((k2 : ℚ) + 1) * (k2 : ℚ) * (3 * MV4 P2 Q2 P2 P2 + 2 * MV4 P2 Q2 ray5 P2) :=
    mul_le_mul hk_sq (by linarith) (by linarith) (by nlinarith)
  unfold total5 mix5; linarith

private lemma supportRegBound_mono {rb1 rb2 rj1 rj2 k1 k2 : ℕ}
    (hrb1 : 2 ≤ rb1) (hrb : rb1 ≤ rb2) (hrj1 : 3 ≤ rj1) (hrj : rj1 ≤ rj2) (hk : k1 ≤ k2) :
    supportRegBound rb1 rj1 k1 ≤ supportRegBound rb2 rj2 k2 := by
  have hL : rb1 + k1 * (rb1 - 1) ≤ rb2 + k2 * (rb2 - 1) :=
    Nat.add_le_add hrb (Nat.mul_le_mul hk (by omega))
  have hU : rj1 + k1 * (rj1 - 2) ≤ rj2 + k2 * (rj2 - 2) :=
    Nat.add_le_add hrj (Nat.mul_le_mul hk (by omega))
  set C1 := supportCap4 (rb1 + k1 * (rb1 - 1)) (rj1 + k1 * (rj1 - 2))
  set C2 := supportCap4 (rb2 + k2 * (rb2 - 1)) (rj2 + k2 * (rj2 - 2))
  have hC1 : Chamber4 C1 := chamber4_supportCap4 _ _
  have hC2 : Chamber4 C2 := chamber4_supportCap4 _ _
  have hle : leCap4 C1 C2 := by
    have hh : (rj1 + k1 * (rj1 - 2) + 1) / 2 ≤ (rj2 + k2 * (rj2 - 2) + 1) / 2 := Nat.div_le_div_right (by omega)
    unfold leCap4 C1 C2 supportCap4
    dsimp only
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2), Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    exact ⟨max_le (le_trans hL (le_max_left _ _)) (le_trans (Nat.mul_le_mul_left 2 hh) (le_max_right _ _)),
      Nat.mul_le_mul_left 2 hh, hh, Nat.mul_le_mul_left 2 hh⟩
  have hJ : (J4 C1 : ℚ) ≤ (J4 C2 : ℚ) := by exact_mod_cast J4_mono hC1 hC2 hle
  have hM1 : (M4 C1 C1 ray1 : ℚ) ≤ (M4 C2 C2 ray1 : ℚ) := by
    exact_mod_cast M4_mono hC1 hC2 hC1 hC2 chamber4_ray1 chamber4_ray1 hle hle (leCap4_refl ray1)
  have hM3 : (M4 C1 C1 ray3 : ℚ) ≤ (M4 C2 C2 ray3 : ℚ) := by
    exact_mod_cast M4_mono hC1 hC2 hC1 hC2 chamber4_ray3 chamber4_ray3 hle hle (leCap4_refl ray3)
  have hLQ : ((rb1 + k1 * (rb1 - 1) : ℕ) : ℚ) ≤ ((rb2 + k2 * (rb2 - 1) : ℕ) : ℚ) := by exact_mod_cast hL
  unfold supportRegBound; linarith

/-- **Certified Box `(2 <= rb <= 12, 3 <= rj <= 4)`:** `Γ_R.card <= 147,400 T` across Range 2 (`201..3849`). -/
theorem quad_support_rb12_rj4_le_7065 {u del} (M : P1.ModelAt 35599 u del)
    {Γ : Finset K} (F : P1.FamilyAt T7000 M Γ)
    (hlo : 201 ≤ M.overhead) (hhi : M.overhead ≤ 3849)
    {rb rj rc rd : ℕ} (hrb2 : 2 ≤ rb) (hrb12 : rb ≤ 12) (hrj3 : 3 ≤ rj) (hrj4 : rj ≤ 4)
    {R : Poly5s} (hRirr : Irreducible R) (hRcap : HasCap5 R ((rb, rj, rc, rd), 0))
    (hRW : 1 ≤ R.degreeOf 3) (hwtR : TrueWeightLT5 R (b7000 + M.overhead.toNat) p7000)
    {Γ_R : Finset K} (hsub : Γ_R ⊆ Γ)
    (honR : ∀ γ ∈ Γ_R, MvPolynomial.eval (staticJetPoint5 M F γ) R = 0) :
    Γ_R.card ≤ 147400000000000000 := by
  have hk_le : b7000 + M.overhead.toNat ≤ 134920 := by dsimp only [b7000]; omega
  have hCP_lt : (supportCap4 (rb + (b7000 + M.overhead.toNat) * (rb - 1))
      (rj + (b7000 + M.overhead.toNat) * (rj - 2))).1 < p7000 := by
    have h1 : (b7000 + M.overhead.toNat) * (rb - 1) ≤ 134920 * 11 := Nat.mul_le_mul hk_le (by omega)
    have h2 : (b7000 + M.overhead.toNat) * (rj - 2) ≤ 134920 * 2 := Nat.mul_le_mul hk_le (by omega)
    unfold supportCap4; dsimp only [p7000]; omega
  have hbd := quad_support_bound_7065 M F hlo hhi hrb2 hrj3 hrj4 hCP_lt hRirr hRcap hRW hwtR hsub honR
  have htot : total5 (max rb rj, rj, rc, rd) (rb - 1, rj - 3, 0, 0) (b7000 + M.overhead.toNat) ≤
      total5 (12, 4, rc, rd) (11, 1, 0, 0) 134920 :=
    total5_mono_of_le (le_max_right _ _) (by unfold Chamber5; dsimp only; omega)
      (by unfold Chamber5; dsimp only; omega) (by unfold Chamber5; dsimp only; omega)
      ⟨by dsimp only; omega, hrj4, le_rfl, le_rfl⟩ ⟨by dsimp only; omega, by dsimp only; omega, le_rfl, le_rfl⟩ hk_le
  have hreg : supportRegBound rb rj (b7000 + M.overhead.toNat) ≤ supportRegBound 12 4 134920 :=
    supportRegBound_mono hrb2 hrb12 hrj3 hrj4 hk_le
  have hnum : total5 (12, 4, rc, rd) (11, 1, 0, 0) 134920 + supportRegBound 12 4 134920 ≤ 147400000000000000 := by
    unfold total5 mix5 MV4 MV4Z ray5 addCap5 supportRegBound J4 J4Z M4 M4Z cap4Z supportCap4 ray1 ray3
    norm_num
  have hQ : (Γ_R.card : ℚ) ≤ (147400000000000000 : ℕ) := by push_cast; linarith
  exact_mod_cast hQ

/-- **Certified Box `(2 <= rb <= 15, 3 <= rj <= 4)`:** `Γ_R.card <= 191,700 T` across Range 2 (`201..3849`). -/
theorem quad_support_rb15_rj4_le_7065 {u del} (M : P1.ModelAt 35599 u del)
    {Γ : Finset K} (F : P1.FamilyAt T7000 M Γ)
    (hlo : 201 ≤ M.overhead) (hhi : M.overhead ≤ 3849)
    {rb rj rc rd : ℕ} (hrb2 : 2 ≤ rb) (hrb15 : rb ≤ 15) (hrj3 : 3 ≤ rj) (hrj4 : rj ≤ 4)
    {R : Poly5s} (hRirr : Irreducible R) (hRcap : HasCap5 R ((rb, rj, rc, rd), 0))
    (hRW : 1 ≤ R.degreeOf 3) (hwtR : TrueWeightLT5 R (b7000 + M.overhead.toNat) p7000)
    {Γ_R : Finset K} (hsub : Γ_R ⊆ Γ)
    (honR : ∀ γ ∈ Γ_R, MvPolynomial.eval (staticJetPoint5 M F γ) R = 0) :
    Γ_R.card ≤ 191700000000000000 := by
  have hk_le : b7000 + M.overhead.toNat ≤ 134920 := by dsimp only [b7000]; omega
  have hCP_lt : (supportCap4 (rb + (b7000 + M.overhead.toNat) * (rb - 1))
      (rj + (b7000 + M.overhead.toNat) * (rj - 2))).1 < p7000 := by
    have h1 : (b7000 + M.overhead.toNat) * (rb - 1) ≤ 134920 * 14 := Nat.mul_le_mul hk_le (by omega)
    have h2 : (b7000 + M.overhead.toNat) * (rj - 2) ≤ 134920 * 2 := Nat.mul_le_mul hk_le (by omega)
    unfold supportCap4; dsimp only [p7000]; omega
  have hbd := quad_support_bound_7065 M F hlo hhi hrb2 hrj3 hrj4 hCP_lt hRirr hRcap hRW hwtR hsub honR
  have htot : total5 (max rb rj, rj, rc, rd) (rb - 1, rj - 3, 0, 0) (b7000 + M.overhead.toNat) ≤
      total5 (15, 4, rc, rd) (14, 1, 0, 0) 134920 :=
    total5_mono_of_le (le_max_right _ _) (by unfold Chamber5; dsimp only; omega)
      (by unfold Chamber5; dsimp only; omega) (by unfold Chamber5; dsimp only; omega)
      ⟨by dsimp only; omega, hrj4, le_rfl, le_rfl⟩ ⟨by dsimp only; omega, by dsimp only; omega, le_rfl, le_rfl⟩ hk_le
  have hreg : supportRegBound rb rj (b7000 + M.overhead.toNat) ≤ supportRegBound 15 4 134920 :=
    supportRegBound_mono hrb2 hrb15 hrj3 hrj4 hk_le
  have hnum : total5 (15, 4, rc, rd) (14, 1, 0, 0) 134920 + supportRegBound 15 4 134920 ≤ 191700000000000000 := by
    unfold total5 mix5 MV4 MV4Z ray5 addCap5 supportRegBound J4 J4Z M4 M4Z cap4Z supportCap4 ray1 ray3
    norm_num
  have hQ : (Γ_R.card : ℚ) ≤ (191700000000000000 : ℕ) := by push_cast; linarith
  exact_mod_cast hQ

/-- **Certified Box `(2 <= rb <= 45, rj = 3)`:** `Γ_R.card <= 160,350 T` across Range 2 (`201..3849`). -/
theorem quad_support_rb45_rj3_le_7065 {u del} (M : P1.ModelAt 35599 u del)
    {Γ : Finset K} (F : P1.FamilyAt T7000 M Γ)
    (hlo : 201 ≤ M.overhead) (hhi : M.overhead ≤ 3849)
    {rb rc rd : ℕ} (hrb2 : 2 ≤ rb) (hrb45 : rb ≤ 45)
    {R : Poly5s} (hRirr : Irreducible R) (hRcap : HasCap5 R ((rb, 3, rc, rd), 0))
    (hRW : 1 ≤ R.degreeOf 3) (hwtR : TrueWeightLT5 R (b7000 + M.overhead.toNat) p7000)
    {Γ_R : Finset K} (hsub : Γ_R ⊆ Γ)
    (honR : ∀ γ ∈ Γ_R, MvPolynomial.eval (staticJetPoint5 M F γ) R = 0) :
    Γ_R.card ≤ 160350000000000000 := by
  have hk_le : b7000 + M.overhead.toNat ≤ 134920 := by dsimp only [b7000]; omega
  have hCP_lt : (supportCap4 (rb + (b7000 + M.overhead.toNat) * (rb - 1))
      (3 + (b7000 + M.overhead.toNat) * (3 - 2))).1 < p7000 := by
    have h1 : (b7000 + M.overhead.toNat) * (rb - 1) ≤ 134920 * 44 := Nat.mul_le_mul hk_le (by omega)
    unfold supportCap4; dsimp only [p7000]; omega
  have hbd := quad_support_bound_7065 M F hlo hhi hrb2 le_rfl (by omega) hCP_lt hRirr hRcap hRW hwtR hsub honR
  have htot : total5 (max rb 3, 3, rc, rd) (rb - 1, 3 - 3, 0, 0) (b7000 + M.overhead.toNat) ≤
      total5 (45, 3, rc, rd) (44, 0, 0, 0) 134920 :=
    total5_mono_of_le (le_max_right _ _) (by unfold Chamber5; dsimp only; omega)
      (by unfold Chamber5; dsimp only; omega) (by unfold Chamber5; dsimp only; omega)
      ⟨by dsimp only; omega, le_rfl, le_rfl, le_rfl⟩ ⟨by dsimp only; omega, by dsimp only; omega, le_rfl, le_rfl⟩ hk_le
  have hreg : supportRegBound rb 3 (b7000 + M.overhead.toNat) ≤ supportRegBound 45 3 134920 :=
    supportRegBound_mono hrb2 hrb45 le_rfl le_rfl hk_le
  have hnum : total5 (45, 3, rc, rd) (44, 0, 0, 0) 134920 + supportRegBound 45 3 134920 ≤ 160350000000000000 := by
    unfold total5 mix5 MV4 MV4Z ray5 addCap5 supportRegBound J4 J4Z M4 M4Z cap4Z supportCap4 ray1 ray3
    norm_num
  have hQ : (Γ_R.card : ℚ) ≤ (160350000000000000 : ℕ) := by push_cast; linarith
  exact_mod_cast hQ

end

end Koala7065.QuadSupport

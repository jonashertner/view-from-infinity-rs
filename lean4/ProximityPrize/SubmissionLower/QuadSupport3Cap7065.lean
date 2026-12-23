import ProximityPrize.SubmissionLower.QuadSupport7065

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
set_option maxSynthPendingDepth 16

/-!
# Order-3 Three-Cap `(L, U, C)` Support-Chart Refinement (`QuadSupport3Cap7065.lean`)

Refines `Koala7065.QuadSupport` (`QuadSupport7065.lean`) by tracking the third monomial cap
`m 2 <= C` (`E`-degree) through `D0_4`, `flowA3`, `prolong3`, `clearedDerivA3`, and `cutA3`,
embedding directly into `Koala7014.Bezout4Cap.Cap4` via `supportCap3D L U C`:

1. `HasCap3D g D U C` (`m 3 = 0`, `m 0 + m 1 + m 2 <= D`, `m 1 + 2 * m 2 <= U`, `m 2 <= C`)
   and `supportCap3D L U C = (max L w, w, u, w)` (`u = min C ((U + 1) / 2)`, `w = max U (2 * u)`),
   with `Chamber4`, `HasCap4`, exact `J4` / `M4` formulas, and exact scaling `leCap4`.
2. Generalized `W`-linear extraction `extract_a_F_3cap` for arbitrary `rj >= 3` under `R.degreeOf 3 = 1`
   and `E`-free `W`-coefficient `a(X, Y, Z)` (which is automatic when `rj <= 4`, and explicit when
   `rj >= 5` since `Support5Cap` permits `E * W` whenever `rj >= 5` and `rc >= 1`).
3. Three-cap regular-chart bound `regular_support_bound_3cap_A3` and complete support-chart theorem
   `quad_support_3cap_bound_7065` across Range 2 (`201 <= M.overhead <= 3,849`).
4. Certified Range 2 numerical corollaries (`T = T7000 = 178,808`, budget `269,648 T`):
   - `quad_support_3cap_rb9_rj5_le_7065`: `2 <= rb <= 9, 3 <= rj <= 5, rc <= 2, E-free a` -> `<= 191,650 T < 200,000 T`
   - `quad_support_3cap_rb11_rj5_le_7065`: `2 <= rb <= 11, 3 <= rj <= 5, rc <= 2, E-free a` -> `<= 250,600 T < 269,648 T`
   - `quad_support_rb20_rj4_le_7065`: `2 <= rb <= 20, 3 <= rj <= 4` (unconditional `E-free a`) -> `<= 265,300 T < 269,648 T`
-/

namespace Koala7065.QuadSupport3Cap

open Polynomial MvPolynomial Finset
open K1 (I K node)
open K1_14 (L liftPoly)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 jetPoint)
open Koala7000.Bezout3Cap (pointKer4 LengthAt4 DimLE4 dimLE4_bot dimLE4_of_le dimLE4_after_section
  one_le_lengthAt4)
open Koala7014.Bezout4Cap (Cap4 Class4 Chamber4 HasCap4 Support4Cap leCap4 leClass4 addCap4
  scaleCap4 zeroCap4 unitCap4 unitClass4 UClass4 J0Class4 ray1 ray3 J4 M4 I4 J4Z M4Z cap4Z
  chamber4_unit chamber4_U chamber4_J0 chamber4_ray1 chamber4_ray3 chamber4_scale
  leCap4_refl M4_diag M4_symm12 M4_symm23 M4_nonneg M4_mono J4_nonneg J4_mono
  CoversCoords4 coversCoords4_of_unit hasCap4_mono hasCap4_C hasCap4_sub hasCap4_X_0 hasCap4_X_3
  mixedDeg4 mixedDeg4_nonneg properCut4_poly4 divisorBound4_poly4
  curveDeg4 curveDeg4_scale curveDeg4_mono)
open Koala7000.StaticDiff (n7000 b7000 T7000 Cstat IsZFree isZFree_C isZFree_add
  staticJetPoint staticJetPoint_injOn polyJetPoint pderivX support_pderivX_subset leClass4_mk
  mixedDeg4_curve_eq_curveDeg4_at static_curve_count_constY static_curve_count_of_mem
  curve_proper_cut_count natDegree_affineHilbertPolynomial_ext5_eq dimLE4_iff_hilbert_le
  natDegree_ext5_principalCut one_le_curveDeg4_J0_of_vertical)
open Koala7000.StaticSurface (sup_weight_mul_field coeffPoint jetCoeffAlgHom satBy le_satBy
  not_mem_associatedPrimes_satBy exists_scalar_making_unit affineDegree_le_linear_cut_of_nzd
  mccoy_nzd_LX exists_t2_nzd_Lt mixedDeg4_empty_eq_finrank mixedDeg4_satBy_le
  staticSurfaceIdeal staticSurfaceIdeal_isPrime_and_dim mixedDeg4_staticSurfaceIdeal_le
  exactCap4 chamber4_exactCap4 hasCap4_exactCap4 leCap4_exactCap4_of_hasCap4)
open Koala7065.QuadJetBase (Cap5 Class5 Chamber5 HasCap5 Support5Cap leCap5 addCap5 unitCap5
  Poly5s IsZFree5 emb4to5 polyJetPoint5 staticJetPoint5)
open Koala7065.Bezout5Cap (MV4Z MV4 MV4_mono MV4_nonneg)
open Koala7065.GraphSurface2InA4 (TrueWeightLT5 IsFree5 varCoeff5 coeff_varCoeff5
  isFree5_varCoeff5 eq_sum_varCoeff5 varCoeff5_degreeOf_ne_zero embedL5
  curve_family_count_param surface_family_count_param
  total5 mix5 ray5 chamber5_ray5 graph_surface2_in_A4_bound)
open Koala7065.QuadSupport (HasCap2D supportCap4 chamber4_supportCap4 D0_4 flowA3 prolong3
  clearedDerivA3 cutA3 dropW54 emb4to5_dropW54_of_isFree5 eval_polyJetPoint5_emb4to5
  eval_polyJetPoint_dropW54 eval_prolong3_polyJetPoint eval_flowA3_iter_polyJetPoint
  invariant_trajectory_char_p_A3 natDegree_cut_le_pred4 exists_scalar_avoiding_primes4
  threefold_family_count_param flowA3_invariant_or_exists_iter_not_mem
  factors_zfree_cover sum_M4_exactCap4_le_of_prod_dvd supportRegBound quad_support_bound_7065)
open scoped Polynomial BigOperators

noncomputable section

local instance instCommRingPoly4Support3Cap : CommRing Poly4 := inferInstance
local instance instCommRingPoly5sSupport3Cap : CommRing Poly5s := inferInstance

/-! ### Section 1: Three-Parameter Cap `HasCap3D` and `Chamber4` Embedding `supportCap3D` -/

/-- Three-parameter clipped cap on `z`-free `Poly4`:
`m 3 = 0`, `m 0 + m 1 + m 2 <= D`, `m 1 + 2 * m 2 <= U`, `m 2 <= C`. -/
def HasCap3D (g : Poly4) (D U C : ℕ) : Prop :=
  ∀ m ∈ g.support, m 3 = 0 ∧ m 0 + m 1 + m 2 ≤ D ∧ m 1 + 2 * m 2 ≤ U ∧ m 2 ≤ C

/-- `Chamber4` envelope for `HasCap3D _ L U C`: equals `(L, U, C, U)` whenever `2 * C <= U <= L`,
and reduces to `supportCap4 L U` whenever `(U + 1) / 2 <= C`. -/
def supportCap3D (L U C : ℕ) : Cap4 :=
  let u := min C ((U + 1) / 2)
  let w := max U (2 * u)
  (max L w, w, u, w)

lemma chamber4_supportCap3D (L U C : ℕ) : Chamber4 (supportCap3D L U C) := by
  unfold Chamber4 supportCap3D
  dsimp only
  omega

lemma isZFree_of_hasCap3D {g : Poly4} {D U C : ℕ} (hg : HasCap3D g D U C) : IsZFree g :=
  fun m hm => (hg m hm).1

lemma hasCap2D_of_hasCap3D {g : Poly4} {D U C : ℕ} (hg : HasCap3D g D U C) : HasCap2D g D U :=
  fun m hm => ⟨(hg m hm).1, (hg m hm).2.1, (hg m hm).2.2.1⟩

lemma hasCap4_of_hasCap3D {g : Poly4} {L U C : ℕ} (hg : HasCap3D g L U C) :
    HasCap4 g (supportCap3D L U C, 0) := by
  intro m hm
  obtain ⟨h3, hL, hU, hC⟩ := hg m hm
  simp only [Support4Cap, supportCap3D, Set.mem_ofPred_eq]
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

lemma hasCap3D_mono {g : Poly4} {D1 U1 C1 D2 U2 C2 : ℕ}
    (hD : D1 ≤ D2) (hU : U1 ≤ U2) (hC : C1 ≤ C2) (hg : HasCap3D g D1 U1 C1) :
    HasCap3D g D2 U2 C2 :=
  fun m hm => ⟨(hg m hm).1, (hg m hm).2.1.trans hD, (hg m hm).2.2.1.trans hU, (hg m hm).2.2.2.trans hC⟩

lemma hasCap3D_zero (D U C : ℕ) : HasCap3D 0 D U C := by
  intro m hm; simp at hm

lemma hasCap3D_C (c : BaseField) (D U C : ℕ) : HasCap3D (MvPolynomial.C c) D U C := by
  intro m hm
  have hm0 : m = 0 := Finset.mem_singleton.mp (MvPolynomial.support_C_subset hm)
  subst hm0; simp

lemma hasCap3D_X0 {D U C : ℕ} (hD : 1 ≤ D) : HasCap3D (MvPolynomial.X 0) D U C := by
  intro m hm
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
  subst hm; simp; omega

lemma hasCap3D_X1 {D U C : ℕ} (hD : 1 ≤ D) (hU : 1 ≤ U) : HasCap3D (MvPolynomial.X 1) D U C := by
  intro m hm
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
  subst hm; simp; omega

lemma hasCap3D_X2 {D U C : ℕ} (hD : 1 ≤ D) (hU : 2 ≤ U) (hC : 1 ≤ C) :
    HasCap3D (MvPolynomial.X 2) D U C := by
  intro m hm
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
  subst hm; simp; omega

lemma hasCap3D_add {f g : Poly4} {D U C : ℕ} (hf : HasCap3D f D U C) (hg : HasCap3D g D U C) :
    HasCap3D (f + g) D U C := fun m hm => by
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hf m h
  · exact hg m h

lemma hasCap3D_neg {f : Poly4} {D U C : ℕ} (hf : HasCap3D f D U C) : HasCap3D (-f) D U C :=
  fun m hm => by rw [MvPolynomial.support_neg] at hm; exact hf m hm

lemma hasCap3D_sub {f g : Poly4} {D U C : ℕ} (hf : HasCap3D f D U C) (hg : HasCap3D g D U C) :
    HasCap3D (f - g) D U C := by
  rw [sub_eq_add_neg]; exact hasCap3D_add hf (hasCap3D_neg hg)

lemma hasCap3D_mul {f g : Poly4} {D1 U1 C1 D2 U2 C2 : ℕ}
    (hf : HasCap3D f D1 U1 C1) (hg : HasCap3D g D2 U2 C2) :
    HasCap3D (f * g) (D1 + D2) (U1 + U2) (C1 + C2) := fun m hm => by
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul f g hm)
  obtain ⟨ha3, haD, haU, haC⟩ := hf a ha
  obtain ⟨hb3, hbD, hbU, hbC⟩ := hg b hb
  simp only [Finsupp.add_apply]; omega

lemma hasCap3D_C_mul (c : BaseField) {f : Poly4} {D U C : ℕ} (hf : HasCap3D f D U C) :
    HasCap3D (MvPolynomial.C c * f) D U C := by
  simpa using hasCap3D_mul (hasCap3D_C c 0 0 0) hf

lemma hasCap3D_pow {f : Poly4} {D U C : ℕ} (hf : HasCap3D f D U C) :
    ∀ n : ℕ, HasCap3D (f ^ n) (n * D) (n * U) (n * C)
  | 0 => by simpa using hasCap3D_C (1 : BaseField) 0 0 0
  | n + 1 => by
    rw [pow_succ, Nat.succ_mul, Nat.succ_mul, Nat.succ_mul]
    exact hasCap3D_mul (hasCap3D_pow hf n) hf

lemma hasCap3D_sum {ι : Type*} (s : Finset ι) (f : ι → Poly4) {D U C : ℕ}
    (hf : ∀ i ∈ s, HasCap3D (f i) D U C) : HasCap3D (∑ i ∈ s, f i) D U C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasCap3D_zero D U C
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hasCap3D_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma hasCap3D_of_dvd {P S : Poly4} {D U C : ℕ} (hPne : P ≠ 0) (hP : HasCap3D P D U C) (hdvd : S ∣ P) :
    HasCap3D S D U C := by
  obtain ⟨Q, hQ⟩ := hdvd
  have hSne : S ≠ 0 := fun h0 => hPne (by rw [hQ, h0, zero_mul])
  have hQne : Q ≠ 0 := fun h0 => hPne (by rw [hQ, h0, mul_zero])
  have h3 : S.support.sup (fun m : Fin 4 →₀ ℕ => m 3) ≤ 0 := by
    have hmul := sup_weight_mul_field (fun m : Fin 4 →₀ ℕ => m 3) (fun a b => by simp) hSne hQne
    have hle : (S * Q).support.sup (fun m : Fin 4 →₀ ℕ => m 3) ≤ 0 :=
      Finset.sup_le fun m hm => le_of_eq (hP m (hQ ▸ hm)).1
    omega
  have hD : S.support.sup (fun m : Fin 4 →₀ ℕ => m 0 + m 1 + m 2) ≤ D := by
    have hmul := sup_weight_mul_field (fun m : Fin 4 →₀ ℕ => m 0 + m 1 + m 2)
      (fun a b => by simp; omega) hSne hQne
    have hle : (S * Q).support.sup (fun m : Fin 4 →₀ ℕ => m 0 + m 1 + m 2) ≤ D :=
      Finset.sup_le fun m hm => (hP m (hQ ▸ hm)).2.1
    omega
  have hU : S.support.sup (fun m : Fin 4 →₀ ℕ => m 1 + 2 * m 2) ≤ U := by
    have hmul := sup_weight_mul_field (fun m : Fin 4 →₀ ℕ => m 1 + 2 * m 2)
      (fun a b => by simp; omega) hSne hQne
    have hle : (S * Q).support.sup (fun m : Fin 4 →₀ ℕ => m 1 + 2 * m 2) ≤ U :=
      Finset.sup_le fun m hm => (hP m (hQ ▸ hm)).2.2.1
    omega
  have hC : S.support.sup (fun m : Fin 4 →₀ ℕ => m 2) ≤ C := by
    have hmul := sup_weight_mul_field (fun m : Fin 4 →₀ ℕ => m 2) (fun a b => by simp) hSne hQne
    have hle : (S * Q).support.sup (fun m : Fin 4 →₀ ℕ => m 2) ≤ C :=
      Finset.sup_le fun m hm => (hP m (hQ ▸ hm)).2.2.2
    omega
  intro m hm
  exact ⟨Nat.eq_zero_of_le_zero ((Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u 3) hm).trans h3),
    (Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u 0 + u 1 + u 2) hm).trans hD,
    (Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u 1 + 2 * u 2) hm).trans hU,
    (Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u 2) hm).trans hC⟩

lemma leCap4_supportCap3D_scale (len L U C : ℕ) :
    leCap4 (supportCap3D (len * L) (len * U) (len * C)) (scaleCap4 len (supportCap3D L U C)) := by
  have hhalf : (len * U + 1) / 2 ≤ len * ((U + 1) / 2) := by
    have hU2 : U ≤ 2 * ((U + 1) / 2) := by omega
    have hmul : len * U ≤ len * (2 * ((U + 1) / 2)) := Nat.mul_le_mul_left len hU2
    have hmul' : len * U ≤ 2 * (len * ((U + 1) / 2)) := by linarith
    omega
  have hu_le : min (len * C) ((len * U + 1) / 2) ≤ len * min C ((U + 1) / 2) := by
    rcases le_total C ((U + 1) / 2) with h | h
    · rw [min_eq_left h]; exact min_le_left _ _
    · rw [min_eq_right h]; exact (min_le_right _ _).trans hhalf
  have hw_le : max (len * U) (2 * min (len * C) ((len * U + 1) / 2)) ≤
      len * max U (2 * min C ((U + 1) / 2)) := by
    refine max_le (Nat.mul_le_mul_left len (le_max_left _ _)) ?_
    calc 2 * min (len * C) ((len * U + 1) / 2)
        ≤ 2 * (len * min C ((U + 1) / 2)) := Nat.mul_le_mul_left 2 hu_le
      _ = len * (2 * min C ((U + 1) / 2)) := by ring
      _ ≤ len * max U (2 * min C ((U + 1) / 2)) := Nat.mul_le_mul_left len (le_max_right _ _)
  have hd_le : max (len * L) (max (len * U) (2 * min (len * C) ((len * U + 1) / 2))) ≤
      len * max L (max U (2 * min C ((U + 1) / 2))) :=
    max_le (Nat.mul_le_mul_left len (le_max_left _ _))
      (hw_le.trans (Nat.mul_le_mul_left len (le_max_right _ _)))
  exact ⟨hd_le, hw_le, hu_le, hw_le⟩

lemma leCap4_supportCap3D_mono {L1 L2 U1 U2 C1 C2 : ℕ}
    (hL : L1 ≤ L2) (hU : U1 ≤ U2) (hC : C1 ≤ C2) :
    leCap4 (supportCap3D L1 U1 C1) (supportCap3D L2 U2 C2) := by
  have hu : min C1 ((U1 + 1) / 2) ≤ min C2 ((U2 + 1) / 2) :=
    min_le_min hC (Nat.div_le_div_right (by omega))
  have hw : max U1 (2 * min C1 ((U1 + 1) / 2)) ≤ max U2 (2 * min C2 ((U2 + 1) / 2)) :=
    max_le_max hU (Nat.mul_le_mul_left 2 hu)
  exact ⟨max_le_max hL hw, hw, hu, hw⟩

/-! ### Section 2: Three-Cap Bounds for `D0_4`, `flowA3`, `prolong3`, `clearedDerivA3`, `cutA3` -/

lemma hasCap3D_D0_4 {f : Poly4} {D U C : ℕ} (hf : HasCap3D f D U C) :
    HasCap3D (D0_4 f) D (U + 1) (C + 1) := by
  refine hasCap3D_add (hasCap3D_add ?_ ?_) ?_
  · intro m hm
    obtain ⟨h3, hD, hU, hC⟩ := hf m (support_pderivX_subset f hm)
    exact ⟨h3, hD, by omega, by omega⟩
  · intro m hm
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
    rw [MvPolynomial.support_X, Finset.mem_singleton] at ha; subst ha
    have hb' : b + Finsupp.single (0 : Fin 4) 1 ∈ f.support := by
      rw [MvPolynomial.mem_support_iff] at hb ⊢
      rw [MvPolynomial.coeff_pderiv] at hb
      intro h0; exact hb (by simp [h0])
    obtain ⟨h3, hD, hU, hC⟩ := hf _ hb'
    simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ite_true, ite_false] at h3 hD hU hC ⊢
    exact ⟨by omega, by omega, by omega, by omega⟩
  · intro m hm
    have h2eq : (2 : Poly4) * MvPolynomial.X 2 * MvPolynomial.pderiv 1 f =
        MvPolynomial.C (2 : BaseField) * (MvPolynomial.X 2 * MvPolynomial.pderiv 1 f) := by
      rw [map_ofNat]; ring
    rw [h2eq] at hm
    have hm' : m ∈ (MvPolynomial.X 2 * MvPolynomial.pderiv 1 f).support := by
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      rw [MvPolynomial.coeff_C_mul] at hm
      exact right_ne_zero_of_mul hm
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm')
    rw [MvPolynomial.support_X, Finset.mem_singleton] at ha; subst ha
    have hb' : b + Finsupp.single (1 : Fin 4) 1 ∈ f.support := by
      rw [MvPolynomial.mem_support_iff] at hb ⊢
      rw [MvPolynomial.coeff_pderiv] at hb
      intro h0; exact hb (by simp [h0])
    obtain ⟨h3, hD, hU, hC⟩ := hf _ hb'
    simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ite_true, ite_false] at h3 hD hU hC ⊢
    exact ⟨by omega, by omega, by omega, by omega⟩

lemma hasCap3D_flowA3 {a Fp f : Poly4} {rb rj rc D U C : ℕ}
    (hrb : 1 ≤ rb) (hrj : 3 ≤ rj)
    (ha : HasCap3D a (rb - 1) (rj - 3) 0) (hF : HasCap3D Fp rb rj rc) (hf : HasCap3D f D U C) :
    HasCap3D (flowA3 a Fp f) (D + (rb - 1)) (U + (rj - 2)) (C + max 1 (rc - 1)) := by
  refine hasCap3D_add ?_ ?_
  · have h1 := hasCap3D_mul ha (hasCap3D_D0_4 hf)
    exact hasCap3D_mono (by omega) (by omega) (by omega) h1
  · intro m hm
    have h3eq : (3 : Poly4) * Fp * MvPolynomial.pderiv 2 f =
        MvPolynomial.C (3 : BaseField) * (Fp * MvPolynomial.pderiv 2 f) := by
      rw [map_ofNat]; ring
    rw [h3eq] at hm
    have hm' : m ∈ (Fp * MvPolynomial.pderiv 2 f).support := by
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      rw [MvPolynomial.coeff_C_mul] at hm
      exact right_ne_zero_of_mul hm
    obtain ⟨u, hu, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm')
    obtain ⟨hu3, huD, huU, huC⟩ := hF u hu
    have hb' : b + Finsupp.single (2 : Fin 4) 1 ∈ f.support := by
      rw [MvPolynomial.mem_support_iff] at hb ⊢
      rw [MvPolynomial.coeff_pderiv] at hb
      intro h0; exact hb (by simp [h0])
    obtain ⟨hb3, hbD, hbU, hbC⟩ := hf _ hb'
    simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ite_true, ite_false] at hb3 hbD hbU hbC ⊢
    exact ⟨by omega, by omega, by omega, by omega⟩

lemma hasCap3D_flowA3_iter {a Fp f : Poly4} {rb rj rc D U C : ℕ}
    (hrb : 1 ≤ rb) (hrj : 3 ≤ rj)
    (ha : HasCap3D a (rb - 1) (rj - 3) 0) (hF : HasCap3D Fp rb rj rc) (hf : HasCap3D f D U C) :
    ∀ n : ℕ, HasCap3D ((flowA3 a Fp)^[n] f)
      (D + n * (rb - 1)) (U + n * (rj - 2)) (C + n * max 1 (rc - 1))
  | 0 => by simpa using hf
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    have ih := hasCap3D_flowA3_iter hrb hrj ha hF hf n
    exact hasCap3D_mono (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega)
      (by rw [Nat.succ_mul]; omega) (hasCap3D_flowA3 hrb hrj ha hF ih)

lemma hasCap3D_prolong3 {a Fp : Poly4} {rb rj rc : ℕ}
    (hrb : 1 ≤ rb) (hrj : 3 ≤ rj)
    (ha : HasCap3D a (rb - 1) (rj - 3) 0) (hF : HasCap3D Fp rb rj rc) :
    ∀ j : ℕ, 3 ≤ j →
      HasCap3D (prolong3 a Fp j)
        (rb + (j - 3) * (rb - 1)) (rj + (j - 3) * (rj - 2)) (rc + (j - 3) * max 1 (rc - 1)) := by
  intro j hj
  induction j with
  | zero => omega
  | succ j ih =>
    match j with
    | 0 => omega
    | 1 => omega
    | 2 =>
      simp only [Nat.reduceAdd, Nat.sub_self, zero_mul, add_zero, prolong3]
      rw [show (6 : Poly4) * Fp = MvPolynomial.C (6 : BaseField) * Fp by rw [map_ofNat]]
      exact hasCap3D_C_mul _ hF
    | n + 3 =>
      have hprev := ih (by omega)
      simp only [prolong3]
      have h1 := hasCap3D_flowA3 hrb hrj ha hF hprev
      have h2 := hasCap3D_mul (hasCap3D_C_mul ((n + 1 : ℕ) : BaseField) (hasCap3D_D0_4 ha)) hprev
      refine hasCap3D_sub (hasCap3D_mono ?_ ?_ ?_ h1) (hasCap3D_mono ?_ ?_ ?_ h2)
      · rw [show n + 3 + 1 - 3 = (n + 3 - 3) + 1 by omega, Nat.add_mul, one_mul]; omega
      · rw [show n + 3 + 1 - 3 = (n + 3 - 3) + 1 by omega, Nat.add_mul, one_mul]; omega
      · rw [show n + 3 + 1 - 3 = (n + 3 - 3) + 1 by omega, Nat.add_mul, one_mul]; omega
      · rw [show n + 3 + 1 - 3 = (n + 3 - 3) + 1 by omega, Nat.add_mul, one_mul]; omega
      · rw [show n + 3 + 1 - 3 = (n + 3 - 3) + 1 by omega, Nat.add_mul, one_mul]; omega
      · rw [show n + 3 + 1 - 3 = (n + 3 - 3) + 1 by omega, Nat.add_mul, one_mul]; omega

lemma hasCap3D_clearedDerivA3 {a Fp : Poly4} {rb rj rc k : ℕ}
    (hrb : 1 ≤ rb) (hrj : 3 ≤ rj) (hk : 3 ≤ k)
    (ha : HasCap3D a (rb - 1) (rj - 3) 0) (hF : HasCap3D Fp rb rj rc)
    {r : ℕ} (hr : r ≤ k) :
    HasCap3D (clearedDerivA3 a Fp k r)
      (rb + (k - 2) * (rb - 1)) (rj + (k - 2) * (rj - 2)) (rc + (k - 2) * max 1 (rc - 1)) := by
  have hC1 : 1 ≤ rc + (k - 2) * max 1 (rc - 1) := by
    have : 1 * 1 ≤ (k - 2) * max 1 (rc - 1) := Nat.mul_le_mul (by omega) (le_max_left _ _)
    omega
  match r with
  | 0 =>
    exact hasCap3D_mono (by omega) (by
      have : (k - 2) * (rj - 3) ≤ (k - 2) * (rj - 2) := Nat.mul_le_mul_left _ (by omega)
      omega) (by simp) (hasCap3D_mul (hasCap3D_pow ha (k - 2)) (hasCap3D_X0 (D := 1) (U := 0) (C := 0) le_rfl))
  | 1 =>
    exact hasCap3D_mono (by omega) (by
      have : (k - 2) * (rj - 3) ≤ (k - 2) * (rj - 2) := Nat.mul_le_mul_left _ (by omega)
      omega) (by simp) (hasCap3D_mul (hasCap3D_pow ha (k - 2)) (hasCap3D_X1 (D := 1) (U := 1) (C := 0) le_rfl le_rfl))
  | 2 =>
    have h2X2 : HasCap3D ((2 : Poly4) * MvPolynomial.X 2) 1 2 1 := by
      rw [show (2 : Poly4) * MvPolynomial.X 2 = MvPolynomial.C (2 : BaseField) * MvPolynomial.X 2 by rw [map_ofNat]]
      exact hasCap3D_C_mul _ (hasCap3D_X2 le_rfl le_rfl le_rfl)
    exact hasCap3D_mono (by omega) (by
      have : (k - 2) * (rj - 3) ≤ (k - 2) * (rj - 2) := Nat.mul_le_mul_left _ (by omega)
      omega) (by simp; omega) (hasCap3D_mul (hasCap3D_pow ha (k - 2)) h2X2)
  | r + 3 =>
    have hpr := hasCap3D_prolong3 hrb hrj ha hF (r + 3) (by omega)
    have hmul := hasCap3D_mul (hasCap3D_pow ha (k - (r + 3))) hpr
    have h1 : (k - (r + 3)) * (rb - 1) + (rb + (r + 3 - 3) * (rb - 1)) ≤ rb + (k - 2) * (rb - 1) := by
      have hsum : (k - (r + 3)) * (rb - 1) + r * (rb - 1) = (k - 3) * (rb - 1) := by
        rw [← Nat.add_mul]; congr 1; omega
      have hle : (k - 3) * (rb - 1) ≤ (k - 2) * (rb - 1) := Nat.mul_le_mul_right _ (by omega)
      simp only [Nat.add_sub_cancel] at *; omega
    have h2 : (k - (r + 3)) * (rj - 3) + (rj + (r + 3 - 3) * (rj - 2)) ≤ rj + (k - 2) * (rj - 2) := by
      have hsub : (k - (r + 3)) * (rj - 3) ≤ (k - (r + 3)) * (rj - 2) := Nat.mul_le_mul_left _ (by omega)
      have hsum : (k - (r + 3)) * (rj - 2) + r * (rj - 2) = (k - 3) * (rj - 2) := by
        rw [← Nat.add_mul]; congr 1; omega
      have hle : (k - 3) * (rj - 2) ≤ (k - 2) * (rj - 2) := Nat.mul_le_mul_right _ (by omega)
      simp only [Nat.add_sub_cancel] at *; omega
    have h3 : (k - (r + 3)) * 0 + (rc + (r + 3 - 3) * max 1 (rc - 1)) ≤ rc + (k - 2) * max 1 (rc - 1) := by
      have hle : r * max 1 (rc - 1) ≤ (k - 2) * max 1 (rc - 1) := Nat.mul_le_mul_right _ (by omega)
      simp only [Nat.add_sub_cancel, mul_zero, zero_add] at *; omega
    exact hasCap3D_mono h1 h2 h3 hmul

lemma hasCap3D_cutA3 {a Fp : Poly4} {rb rj rc k : ℕ}
    (hrb : 1 ≤ rb) (hrj : 3 ≤ rj) (hk : 3 ≤ k)
    (ha : HasCap3D a (rb - 1) (rj - 3) 0) (hF : HasCap3D Fp rb rj rc) (t0 v0 : BaseField) :
    HasCap3D (cutA3 a Fp k t0 v0)
      (rb + (k - 2) * (rb - 1)) (rj + (k - 2) * (rj - 2)) (rc + (k - 2) * max 1 (rc - 1)) := by
  refine hasCap3D_sub (hasCap3D_sum _ _ fun r hr => ?_) ?_
  · exact hasCap3D_C_mul _ (hasCap3D_clearedDerivA3 hrb hrj hk ha hF (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)))
  · exact hasCap3D_C_mul _ (hasCap3D_mono (by omega) (by
      have : (k - 2) * (rj - 3) ≤ (k - 2) * (rj - 2) := Nat.mul_le_mul_left _ (by omega)
      omega) (by simp) (hasCap3D_pow ha (k - 2)))

/-! ### Section 3: Exact `supportCap3D` Volume Formulas & Generalized Extraction -/

lemma J4_supportCap3D (L U C : ℕ) :
    let u := min C ((U + 1) / 2)
    let w := max U (2 * u)
    let d := max L w
    J4 (supportCap3D L U C) = 3 * (u : ℤ) * ((w : ℤ) - u) * (2 * (d : ℤ) - w) := by
  unfold J4 J4Z supportCap3D
  dsimp only
  ring

lemma M4_supportCap3D_ray1 (L U C : ℕ) :
    let u := min C ((U + 1) / 2)
    let w := max U (2 * u)
    M4 (supportCap3D L U C) (supportCap3D L U C) ray1 = 2 * (u : ℤ) * ((w : ℤ) - u) := by
  unfold M4 M4Z cap4Z supportCap3D ray1
  dsimp only
  ring

/-- Three-cap regular-chart support bound `supportRegBound3Cap rb rj rc k`. -/
def supportRegBound3Cap (rb rj rc k : ℕ) : ℚ :=
  let L := rb + k * (rb - 1)
  let U := rj + k * (rj - 2)
  let C := rc + k * max 1 (rc - 1)
  let C_P := supportCap3D L U C
  (J4 C_P : ℚ) + (L : ℚ) + 6 * (M4 C_P C_P ray1 : ℚ) + (M4 C_P C_P ray3 : ℚ)

lemma branch1_le_supportRegBound3Cap {rb rj rc k : ℕ} (hrb : 2 ≤ rb) (hrj : 3 ≤ rj) (hk : 3 ≤ k) :
    let L := rb + k * (rb - 1)
    let U := rj + k * (rj - 2)
    let C := rc + k * max 1 (rc - 1)
    let C_P := supportCap3D L U C
    1 + 14 * (M4 C_P C_P ray1 : ℚ) ≤ supportRegBound3Cap rb rj rc k := by
  dsimp only [supportRegBound3Cap]
  set L := rb + k * (rb - 1)
  set U := rj + k * (rj - 2)
  set C := rc + k * max 1 (rc - 1)
  set u := min C ((U + 1) / 2)
  set w := max U (2 * u)
  set d := max L w
  have hU6 : 6 ≤ U := by
    have : 3 * 1 ≤ k * (rj - 2) := Nat.mul_le_mul hk (by omega)
    dsimp only [U]; omega
  have hw6 : 6 ≤ w := le_trans hU6 (le_max_left _ _)
  have hdw : w ≤ d := le_max_right _ _
  have huw : 2 * u ≤ w := le_max_right _ _
  have hJ4 : (J4 (supportCap3D L U C) : ℚ) = 3 * (u : ℚ) * ((w : ℚ) - u) * (2 * (d : ℚ) - w) := by
    have := J4_supportCap3D L U C; exact_mod_cast this
  have hM1 : (M4 (supportCap3D L U C) (supportCap3D L U C) ray1 : ℚ) = 2 * (u : ℚ) * ((w : ℚ) - u) := by
    have := M4_supportCap3D_ray1 L U C; exact_mod_cast this
  have hM3_nn : (0 : ℚ) ≤ (M4 (supportCap3D L U C) (supportCap3D L U C) ray3 : ℚ) := by
    exact_mod_cast M4_nonneg (chamber4_supportCap3D L U C) (chamber4_supportCap3D L U C) chamber4_ray3
  have hL1 : (1 : ℚ) ≤ (L : ℚ) := by
    have : 1 ≤ L := by dsimp only [L]; omega
    exact_mod_cast this
  have hprod_nn : (0 : ℚ) ≤ (u : ℚ) * ((w : ℚ) - u) := by
    have huQ : (0 : ℚ) ≤ (u : ℚ) := Nat.cast_nonneg u
    have hwuQ : (0 : ℚ) ≤ (w : ℚ) - u := by
      have : u ≤ w := by omega
      have hq : (u : ℚ) ≤ (w : ℚ) := by exact_mod_cast this
      linarith
    exact mul_nonneg huQ hwuQ
  have h2dw : (6 : ℚ) ≤ 2 * (d : ℚ) - w := by
    have h6 : (6 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hw6
    have hd : (w : ℚ) ≤ (d : ℚ) := by exact_mod_cast hdw
    linarith
  rw [hJ4, hM1]
  nlinarith

lemma hasCap3D_dropW54_of_hasCap5 {f : Poly5s} {D U C : ℕ}
    (hf3 : IsFree5 3 f) (hf : HasCap5 f ((D, U, C, 0), 0)) : HasCap3D (dropW54 f) D U C := by
  have hsub : (dropW54 f).support ⊆
      f.support.image (fun m : Fin 5 →₀ ℕ =>
        Finsupp.single (0 : Fin 4) (m 0) + Finsupp.single 1 (m 1) +
        Finsupp.single 2 (m 2) + Finsupp.single 3 (m 4)) := by
    intro u hu
    by_contra hnot
    apply MvPolynomial.mem_support_iff.mp hu
    conv_lhs => rw [← f.support_sum_monomial_coeff, map_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hm3 : m 3 = 0 := hf3 m hm
    have hmon : dropW54 (MvPolynomial.monomial m (f.coeff m)) =
        MvPolynomial.monomial (Finsupp.single (0 : Fin 4) (m 0) + Finsupp.single 1 (m 1) +
          Finsupp.single 2 (m 2) + Finsupp.single 3 (m 4)) (f.coeff m) := by
      rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, map_mul,
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
        Fin.prod_univ_five, Fin.prod_univ_four, hm3, pow_zero, mul_one]
      simp [dropW54, Finsupp.add_apply]
    rw [hmon, MvPolynomial.coeff_monomial]
    exact ite_eq_right fun heq => hnot (Finset.mem_image.mpr ⟨m, hm, heq⟩)
  intro u hu
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp (hsub hu)
  have hm3 : m 3 = 0 := hf3 m hm
  have hmc := hf m hm
  simp only [Support5Cap, Set.mem_ofPred_eq] at hmc
  obtain ⟨h4, hD, hU, hC, _⟩ := hmc
  simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ite_true, ite_false, add_zero, zero_add]
  omega

/-- Generalized `W`-linear extraction for ANY `rj >= 3` when `R.degreeOf 3 = 1` and the
`W`-coefficient `a5 = varCoeff5 3 1 R` is `E`-free (`∀ m ∈ a5.support, m 2 = 0`). -/
lemma extract_a_F_3cap {rb rj rc rd k : ℕ} (hrb : 2 ≤ rb) (hrj : 3 ≤ rj)
    {R : Poly5s} (hRirr : Irreducible R) (hRcap : HasCap5 R ((rb, rj, rc, rd), 0))
    (hdeg3 : R.degreeOf 3 = 1) (ha5E : ∀ m ∈ (varCoeff5 3 1 R).support, m 2 = 0)
    (hwt : TrueWeightLT5 R k p7000) :
    let a5 := varCoeff5 3 1 R
    let F5 := -varCoeff5 3 0 R
    let a := dropW54 a5
    let Fp := dropW54 F5
    a5 ≠ 0 ∧ ¬ R ∣ a5 ∧
    HasCap5 a5 ((rb - 1, rj - 3, 0, 0), 0) ∧
    TrueWeightLT5 a5 k p7000 ∧
    R = emb4to5 a * MvPolynomial.X 3 - emb4to5 Fp ∧
    HasCap3D a (rb - 1) (rj - 3) 0 ∧
    (∀ m ∈ a.support, m 2 = 0) ∧
    HasCap3D Fp rb rj rc := by
  intro a5 F5 a Fp
  have ha5_ne : a5 ≠ 0 := by
    have hne := varCoeff5_degreeOf_ne_zero 3 hRirr.ne_zero
    rwa [hdeg3] at hne
  have ha5_free : IsFree5 3 a5 := isFree5_varCoeff5 3 1 R
  have hF5_free : IsFree5 3 F5 := fun m hm => by
    rw [MvPolynomial.support_neg] at hm; exact isFree5_varCoeff5 3 0 R m hm
  have hndvd : ¬ R ∣ a5 := by
    rintro ⟨q, hq⟩
    have hqne : q ≠ 0 := fun h0 => ha5_ne (by rw [hq, h0, mul_zero])
    have hda : a5.degreeOf 3 = 0 := by
      rw [MvPolynomial.degreeOf_eq_sup]; apply Nat.eq_zero_of_le_zero
      exact Finset.sup_le fun m hm => le_of_eq (ha5_free m hm)
    have hmul := MvPolynomial.degreeOf_mul_eq (n := (3 : Fin 5)) hRirr.ne_zero hqne
    rw [← hq, hda, hdeg3] at hmul; omega
  have ha5_cap : HasCap5 a5 ((rb - 1, rj - 3, 0, 0), 0) := by
    intro u hu
    have hu2 : u 2 = 0 := ha5E u hu
    have hu_coeff : a5.coeff u ≠ 0 := MvPolynomial.mem_support_iff.mp hu
    rw [show a5 = varCoeff5 3 1 R from rfl, coeff_varCoeff5] at hu_coeff
    have hu3 : u 3 = 0 := by by_contra h; rw [ite_eq_right h] at hu_coeff; exact hu_coeff rfl
    rw [ite_eq_left hu3] at hu_coeff
    have hm_in : u + Finsupp.single (3 : Fin 5) 1 ∈ R.support := MvPolynomial.mem_support_iff.mpr hu_coeff
    have hmc := hRcap _ hm_in
    simp only [Support5Cap, Set.mem_ofPred_eq, Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq,
      ite_true, ite_false, add_zero] at hmc ⊢
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  have hF5_cap : HasCap5 F5 ((rb, rj, rc, 0), 0) := by
    intro u hu
    rw [show F5 = -varCoeff5 3 0 R from rfl, MvPolynomial.support_neg] at hu
    have hu_coeff : (varCoeff5 3 0 R).coeff u ≠ 0 := MvPolynomial.mem_support_iff.mp hu
    rw [coeff_varCoeff5] at hu_coeff
    have hu3 : u 3 = 0 := by by_contra h; rw [ite_eq_right h] at hu_coeff; exact hu_coeff rfl
    rw [ite_eq_left hu3, Finsupp.single_zero, add_zero] at hu_coeff
    have hmc := hRcap _ (MvPolynomial.mem_support_iff.mpr hu_coeff)
    simp only [Support5Cap, Set.mem_ofPred_eq] at hmc ⊢
    exact ⟨hmc.1, hmc.2.1, hmc.2.2.1, hmc.2.2.2.1, by omega⟩
  have hReq : R = emb4to5 a * MvPolynomial.X 3 - emb4to5 Fp := by
    have hsum := eq_sum_varCoeff5 3 R
    rw [hdeg3, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, mul_one, pow_one] at hsum
    rw [emb4to5_dropW54_of_isFree5 ha5_free, emb4to5_dropW54_of_isFree5 hF5_free]
    dsimp only [a5, F5]; conv_lhs => rw [hsum]
    ring
  have hwt_a5 : TrueWeightLT5 a5 k p7000 := by
    classical
    obtain ⟨R0, cR, hcR_ne, hR_eq, hR0_wt⟩ := hwt
    let a0 : MvPolynomial (Fin 5) L :=
      ∑ u ∈ R0.support.filter (fun u => u 3 = 1),
        MvPolynomial.monomial (u - Finsupp.single 3 1) (R0.coeff u)
    have ha5_eq : a5 = MvPolynomial.C cR * embedL5 a0 := by
      have hvc_C : ∀ p : Poly5s, varCoeff5 3 1 (MvPolynomial.C cR * p) = MvPolynomial.C cR * varCoeff5 3 1 p := fun p => by
        ext u; rw [MvPolynomial.coeff_C_mul, coeff_varCoeff5, coeff_varCoeff5]
        split_ifs
        · rw [MvPolynomial.coeff_C_mul]
        · rw [mul_zero]
      have hvc_sum : ∀ (s : Finset (Fin 5 →₀ ℕ)) (g : (Fin 5 →₀ ℕ) → Poly5s),
          varCoeff5 3 1 (∑ u ∈ s, g u) = ∑ u ∈ s, varCoeff5 3 1 (g u) := fun s g => by
        ext v; rw [coeff_varCoeff5, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
        split_ifs with hv3
        · exact Finset.sum_congr rfl fun u _ => by rw [coeff_varCoeff5, ite_eq_left hv3]
        · symm; exact Finset.sum_eq_zero fun u _ => by rw [coeff_varCoeff5, ite_eq_right hv3]
      have hvc_mon : ∀ u : Fin 5 →₀ ℕ,
          varCoeff5 3 1 (embedL5 (MvPolynomial.monomial u (R0.coeff u))) =
            if u 3 = 1 then embedL5 (MvPolynomial.monomial (u - Finsupp.single 3 1) (R0.coeff u)) else 0 := fun u => by
        have hemb_mon : ∀ w : Fin 5 →₀ ℕ,
            embedL5 (MvPolynomial.monomial w (R0.coeff u)) =
              MvPolynomial.monomial (Finsupp.single (0 : Fin 5) (w 0) + Finsupp.single 1 (w 1) +
                Finsupp.single 2 (w 2) + Finsupp.single 3 (w 3))
                (algebraMap L BaseField (R0.coeff u) * (algebraMap (Polynomial L) BaseField Polynomial.X) ^ w 4) := fun w => by
          rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, map_mul,
            Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
            Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
            Fin.prod_univ_five, Fin.prod_univ_five]
          simp only [embedL5, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, map_mul, map_pow,
            MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ite_true, ite_false, add_zero, zero_add,
            pow_zero, mul_one]
          ring
        rw [hemb_mon u]
        ext v
        rw [coeff_varCoeff5]
        by_cases hu3 : u 3 = 1
        · rw [ite_eq_left hu3, hemb_mon (u - Finsupp.single 3 1), MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
          by_cases hv3 : v 3 = 0
          · rw [ite_eq_left hv3]
            let u' : Fin 5 →₀ ℕ := u - Finsupp.single (3 : Fin 5) 1
            have hiff : (Finsupp.single (0 : Fin 5) (u 0) + Finsupp.single 1 (u 1) +
                  Finsupp.single 2 (u 2) + Finsupp.single 3 (u 3) = v + Finsupp.single 3 1) ↔
                (Finsupp.single (0 : Fin 5) (u' 0) + Finsupp.single 1 (u' 1) +
                  Finsupp.single 2 (u' 2) + Finsupp.single 3 (u' 3) = v) := by
              constructor <;> intro h <;> ext j <;> have hj := congrArg (fun s : Fin 5 →₀ ℕ => s j) h <;>
                fin_cases j <;> simp [u'] at hj ⊢ <;> omega
            have hu4 : u' 4 = u 4 := by simp [u']
            change (if Finsupp.single (0 : Fin 5) (u 0) + Finsupp.single 1 (u 1) +
                Finsupp.single 2 (u 2) + Finsupp.single 3 (u 3) = v + Finsupp.single 3 1 then _ else 0) =
              if Finsupp.single (0 : Fin 5) (u' 0) + Finsupp.single 1 (u' 1) +
                Finsupp.single 2 (u' 2) + Finsupp.single 3 (u' 3) = v then
                algebraMap L BaseField (R0.coeff u) * (algebraMap (Polynomial L) BaseField Polynomial.X) ^ u' 4 else 0
            rw [hu4]
            by_cases h1 : Finsupp.single (0 : Fin 5) (u 0) + Finsupp.single 1 (u 1) +
                Finsupp.single 2 (u 2) + Finsupp.single 3 (u 3) = v + Finsupp.single 3 1
            · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
            · rw [ite_eq_right h1, ite_eq_right (mt hiff.mpr h1)]
          · rw [ite_eq_right hv3]; symm
            refine ite_eq_right fun h => hv3 ?_
            have h3 := congrArg (fun s : Fin 5 →₀ ℕ => s 3) h
            simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, Fin.reduceEq,
              ite_true, ite_false, add_zero, hu3, tsub_self] at h3
            exact h3.symm
        · rw [ite_eq_right hu3, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
          split_ifs with hv3
          · rw [MvPolynomial.coeff_monomial]; refine ite_eq_right fun h => hu3 ?_
            have h3 := congrArg (fun s : Fin 5 →₀ ℕ => s 3) h
            simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ite_true, ite_false,
              add_zero, zero_add, hv3] at h3
            exact h3
          · rfl
      change varCoeff5 3 1 R = _
      rw [hR_eq, hvc_C, ← R0.support_sum_monomial_coeff, map_sum, hvc_sum]
      congr 1
      dsimp only [a0]; rw [map_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun u _ => hvc_mon u
    refine ⟨a0, cR, hcR_ne, ha5_eq, fun v hv => ?_⟩
    have hv_in : ∃ u ∈ R0.support.filter (fun u => u 3 = 1), u - Finsupp.single 3 1 = v := by
      by_contra hnot; push Not at hnot
      apply MvPolynomial.mem_support_iff.mp hv
      dsimp only [a0]; rw [MvPolynomial.coeff_sum]
      exact Finset.sum_eq_zero fun u hu => by rw [MvPolynomial.coeff_monomial, ite_eq_right (hnot u hu)]
    obtain ⟨u, hu, rfl⟩ := hv_in
    obtain ⟨huR, hu3⟩ := Finset.mem_filter.mp hu
    have hlt := hR0_wt u huR
    simp only [Finsupp.tsub_apply, Finsupp.single_apply, Fin.reduceEq, ite_true, ite_false,
      tsub_zero, hu3, tsub_self, mul_zero, add_zero]
    omega
  have ha_cap : HasCap3D a (rb - 1) (rj - 3) 0 := hasCap3D_dropW54_of_hasCap5 ha5_free ha5_cap
  have ha_Efree : ∀ m ∈ a.support, m 2 = 0 := fun m hm => Nat.eq_zero_of_le_zero (ha_cap m hm).2.2.2
  have hF_cap : HasCap3D Fp rb rj rc := hasCap3D_dropW54_of_hasCap5 hF5_free hF5_cap
  exact ⟨ha5_ne, hndvd, ha5_cap, hwt_a5, hReq, ha_cap, ha_Efree, hF_cap⟩

/-! ### Section 4: Three-Cap Invariant Trajectory & Regular-Chart Bounds -/

private lemma ideal_span_X3_prime_and_dim_3c :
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
      have hmem : emb3 (x - y) ∈ I3 := by rw [map_sub]; exact Ideal.Quotient.eq.mp hxy
      have h0 := RingHom.mem_ker.mp (hker ▸ hmem)
      change ev3 (emb3 (x - y)) = 0 at h0; rw [hev3_emb3] at h0; exact sub_eq_zero.mp h0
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
    simpa [Nat.card_fin] using MvPolynomial.natDegree_affineHilbertPolynomial_eq_card_of_finite_of_injective ψ hψ_fin hψ_inj
  have hX3_reg : IsLeftRegular (Ideal.Quotient.mk (⊥ : Ideal Poly4) (MvPolynomial.X 3)) := fun x y hxy => by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x; obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
    dsimp only at hxy; rw [← map_mul, ← map_mul, Ideal.Quotient.eq] at hxy
    have hpq : p - q = 0 := (mul_eq_zero.mp (by simpa [mul_sub] using hxy)).resolve_left (MvPolynomial.X_ne_zero 3)
    exact Ideal.Quotient.eq.mpr (by simp [hpq])
  exact ⟨hprime, hdim, by simpa only [bot_sup_eq] using dimLE4_after_section hX3_reg dimLE4_bot⟩

private lemma not_mem_span_X3_of_isZFree_ne_zero_3c {f : Poly4} (hfZ : IsZFree f) (hfne : f ≠ 0) :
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

private lemma coversCoords4_of_supportCap3D {cs : Fin 4 → Class4} {L U C : ℕ}
    (hU : 2 ≤ U) (hC : 1 ≤ C) {i j : Fin 4}
    (hi : cs i = (supportCap3D L U C, 0)) (hj : cs j = UClass4) :
    CoversCoords4 cs := by
  have hu1 : 1 ≤ (supportCap3D L U C).2.2.1 := by unfold supportCap3D; dsimp only; omega
  have hw1 : 1 ≤ (supportCap3D L U C).2.2.2 := by unfold supportCap3D; dsimp only; omega
  have ht1 : 1 ≤ (supportCap3D L U C).2.1 := by unfold supportCap3D; dsimp only; omega
  have hd1 : 1 ≤ (supportCap3D L U C).1 := by unfold supportCap3D; dsimp only; omega
  refine ⟨⟨i, by rw [hi]; exact hd1⟩, ⟨i, by rw [hi]; exact ⟨ht1, hw1, hd1⟩⟩,
    ⟨i, by rw [hi]; exact ⟨hu1, ht1, hw1, hd1⟩⟩, ⟨j, by rw [hj]; simp [UClass4]⟩⟩

private lemma I4_static_three_U_3c (P Q R : Cap4) :
    I4 (P, 0) (Q, 0) (R, 0) UClass4 = M4 P Q R := by
  unfold I4 UClass4; simp

private lemma dim3_inv_count_3cap_A3 {h_cap T : ℕ} {u del} (M : P1.ModelAt h_cap u del)
    {Γ : Finset K} (F : P1.FamilyAt T M Γ)
    (hT_lt : n7000 + 2 * (b7000 + M.overhead.toNat) < 3 * T)
    (hkT : b7000 + M.overhead.toNat < T)
    (hkp : b7000 + M.overhead.toNat < p7000)
    {rb rj rc : ℕ} (hrb : 2 ≤ rb) (hrj : 3 ≤ rj)
    {R : Poly5s} {a Fp : Poly4} (ha_ne : a ≠ 0)
    (haCap : HasCap3D a (rb - 1) (rj - 3) 0) (hFCap : HasCap3D Fp rb rj rc)
    (haE : ∀ m ∈ a.support, m 2 = 0)
    (hReq : R = emb4to5 a * MvPolynomial.X 3 - emb4to5 Fp)
    (hwtR : TrueWeightLT5 R (b7000 + M.overhead.toNat) p7000)
    (hP0 : prolong3 a Fp (b7000 + M.overhead.toNat + 1) = 0)
    {Γ_reg : Finset K} (hsub : Γ_reg ⊆ Γ)
    (honR : ∀ γ ∈ Γ_reg, MvPolynomial.eval (staticJetPoint5 M F γ) R = 0)
    (hane : ∀ γ ∈ Γ_reg, MvPolynomial.eval (staticJetPoint M F γ) a ≠ 0) :
    let k := b7000 + M.overhead.toNat
    let C_P := supportCap3D (rb + k * (rb - 1)) (rj + k * (rj - 2)) (rc + k * max 1 (rc - 1))
    (Γ_reg.card : ℚ) ≤ 1 + 14 * (M4 C_P C_P ray1 : ℚ) := by
  classical
  set k := b7000 + M.overhead.toNat
  have hk3 : 3 ≤ k := by dsimp only [k, b7000]; omega
  let D_P := rb + k * (rb - 1)
  let U := rj + k * (rj - 2)
  let C := rc + k * max 1 (rc - 1)
  let C_P := supportCap3D D_P U C
  have hChP : Chamber4 C_P := chamber4_supportCap3D D_P U C
  have hU6 : 6 ≤ U := by
    have : 3 * 1 ≤ k * (rj - 2) := Nat.mul_le_mul hk3 (by omega)
    dsimp only [U]; omega
  have hC1 : 1 ≤ C := by
    have : 3 * 1 ≤ k * max 1 (rc - 1) := Nat.mul_le_mul hk3 (le_max_left _ _)
    dsimp only [C]; omega
  have haZ : IsZFree a := isZFree_of_hasCap3D haCap
  have hFZ : IsZFree Fp := isZFree_of_hasCap3D hFCap
  let I0 : Ideal Poly4 := Ideal.span {MvPolynomial.X 3}
  obtain ⟨hI0_prime, hI0_dim, hI0_dimLE⟩ := ideal_span_X3_prime_and_dim_3c
  have hX3_in : MvPolynomial.X 3 ∈ I0 := Ideal.mem_span_singleton_self _
  have ha_not : a ∉ I0 := not_mem_span_X3_of_isZFree_ne_zero_3c haZ ha_ne
  have hflowI0 : ∀ f ∈ I0, flowA3 a Fp f ∈ I0 := fun f hf => by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf
    rw [Koala7065.QuadSupport.flowA3_mul, Koala7065.QuadSupport.flowA3_X3, mul_zero, add_zero]
    exact Ideal.mul_mem_right _ I0 hX3_in
  have hdrop : ∀ (Pτ : Ideal Poly4), Pτ.IsPrime → MvPolynomial.X 3 ∈ Pτ → Pτ ≤ I0 →
      (∀ f ∈ Pτ, flowA3 a Fp f ∈ Pτ) → prolong3 a Fp (k + 1) ∈ Pτ →
      (MvPolynomial.affineHilbertPolynomial Pτ).natDegree ≤ 3 := fun Pτ _ hX3 hle _ _ => by
    rw [le_antisymm hle ((Ideal.span_singleton_le_iff_mem _).mpr hX3), hI0_dim]
  obtain ⟨A_L, hA_prime, hA_dim, ha_not_A, honA, _, _, hfin_cut3⟩ :=
    invariant_trajectory_char_p_A3 M F hkp haZ hFZ haE hReq hwtR hI0_prime hX3_in ha_not
      (by rw [hP0]; exact I0.zero_mem) hflowI0 hI0_dim hdrop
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
    (fun Q hQ => by rcases Finset.mem_insert.mp hQ with rfl | hQm; exact hA_prime; exact (Ideal.mem_minimalPrimesFinset.mp hQm).isPrime)
    LX 1 (fun Q hQ h1 => by
      rcases Finset.mem_insert.mp hQ with rfl | hQm
      · exact hA_prime.ne_top (Ideal.eq_top_of_isUnit_mem A h1 isUnit_one)
      · exact (Ideal.mem_minimalPrimesFinset.mp hQm).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem Q h1 isUnit_one))
  obtain ⟨a1, ha1⟩ := Set.Infinite.nonempty (Set.infinite_univ.sdiff badA1.finite_toSet)
  have hLX_nA : LX - MvPolynomial.C a1 ∉ A := by simpa [mul_one] using hbadA1 a1 ha1.2 A (Finset.mem_insert_self _ _)
  have hLX_nAa : ∀ Q ∈ (A ⊔ Ideal.span {jetCoeffAlgHom k a}).minimalPrimes, LX - MvPolynomial.C a1 ∉ Q := fun Q hQ => by
    simpa [mul_one] using hbadA1 a1 ha1.2 Q (Finset.mem_insert_of_mem (Ideal.mem_minimalPrimesFinset.mpr hQ))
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
    (fun Q hQ => by rcases Finset.mem_union.mp hQ with h1 | h2 <;> exact (Ideal.mem_minimalPrimesFinset.mp ‹_›).isPrime)
    Lt2 1 (fun Q hQ h1 => by
      rcases Finset.mem_union.mp hQ with h1' | h2' <;>
        exact (Ideal.mem_minimalPrimesFinset.mp ‹_›).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem Q h1 isUnit_one))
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
  have hX0_not_I0 : MvPolynomial.X 0 - MvPolynomial.C a1 ∉ I0 := by
    refine not_mem_span_X3_of_isZFree_ne_zero_3c ?_ ?_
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
  have hcs_cov : CoversCoords4 cs := coversCoords4_of_supportCap3D (by omega) hC1 (i := 1) rfl (j := 3) rfl
  have hX0_cap : HasCap4 (MvPolynomial.X 0 - MvPolynomial.C a1) (ray1, 0) :=
    hasCap4_sub hasCap4_X_0 (hasCap4_C _ _)
  have hcut_cap : ∀ t0 v0 : BaseField, HasCap4 (cutA3 a Fp k t0 v0) (C_P, 0) := fun t0 v0 =>
    hasCap4_of_hasCap3D (hasCap3D_mono
      (by dsimp only [D_P]; have : (k - 2) * (rb - 1) ≤ k * (rb - 1) := Nat.mul_le_mul_right _ (by omega); omega)
      (by dsimp only [U]; have : (k - 2) * (rj - 2) ≤ k * (rj - 2) := Nat.mul_le_mul_right _ (by omega); omega)
      (by dsimp only [C]; have : (k - 2) * max 1 (rc - 1) ≤ k * max 1 (rc - 1) := Nat.mul_le_mul_right _ (by omega); omega)
      (hasCap3D_cutA3 (by omega) hrj hk3 haCap hFCap t0 v0))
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
      rw [I4_static_three_U_3c, M4_symm12, M4_symm23]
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

private lemma dim2_inv_count_3cap_A3 {h_cap T : ℕ} {u del} (M : P1.ModelAt h_cap u del)
    {Γ : Finset K} (F : P1.FamilyAt T M Γ)
    (hT_lt : n7000 + 2 * (b7000 + M.overhead.toNat) < 3 * T)
    (hkT : b7000 + M.overhead.toNat < T)
    (hkp : b7000 + M.overhead.toNat < p7000)
    {rb rj rc : ℕ} (hrb : 2 ≤ rb) (hrj : 3 ≤ rj)
    {R : Poly5s} {a Fp : Poly4}
    (haCap : HasCap3D a (rb - 1) (rj - 3) 0) (hFCap : HasCap3D Fp rb rj rc)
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
    let C_P := supportCap3D (rb + k * (rb - 1)) (rj + k * (rj - 2)) (rc + k * max 1 (rc - 1))
    (Γ_Q.card : ℚ) ≤ 1 + 6 * (M4 (exactCap4 S) C_P ray1 : ℚ) := by
  classical
  set k := b7000 + M.overhead.toNat
  have hk3 : 3 ≤ k := by dsimp only [k, b7000]; omega
  let D_P := rb + k * (rb - 1)
  let U := rj + k * (rj - 2)
  let C := rc + k * max 1 (rc - 1)
  let C_P := supportCap3D D_P U C
  have hChP : Chamber4 C_P := chamber4_supportCap3D D_P U C
  have hU6 : 6 ≤ U := by
    have : 3 * 1 ≤ k * (rj - 2) := Nat.mul_le_mul hk3 (by omega)
    dsimp only [U]; omega
  have hC1 : 1 ≤ C := by
    have : 3 * 1 ≤ k * max 1 (rc - 1) := Nat.mul_le_mul hk3 (le_max_left _ _)
    dsimp only [C]; omega
  have haZ : IsZFree a := isZFree_of_hasCap3D haCap
  have hFZ : IsZFree Fp := isZFree_of_hasCap3D hFCap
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
    rw [Koala7065.QuadSupport.flowA3_add, Koala7065.QuadSupport.flowA3_mul,
      Koala7065.QuadSupport.flowA3_mul, Koala7065.QuadSupport.flowA3_X3, mul_zero, zero_add]
    exact Ideal.add_mem Q (Ideal.add_mem Q (Ideal.mul_mem_left Q _ hSinv)
      (Ideal.mul_mem_right _ Q (Ideal.subset_span (Set.mem_insert _ _)))) (Ideal.mul_mem_right _ Q hX3_in)
  have hdrop : ∀ (Pτ : Ideal Poly4), Pτ.IsPrime → MvPolynomial.X 3 ∈ Pτ → Pτ ≤ Q →
      (∀ f ∈ Pτ, flowA3 a Fp f ∈ Pτ) → prolong3 a Fp (k + 1) ∈ Pτ →
      (MvPolynomial.affineHilbertPolynomial Pτ).natDegree ≤ 2 := fun Pτ _ hX3 _ _ hPτ => by
    obtain ⟨hI3_prime, hI3_dim, _⟩ := ideal_span_X3_prime_and_dim_3c
    have hPnot : prolong3 a Fp (k + 1) ∉ (Ideal.span {MvPolynomial.X (3 : Fin 4)} : Ideal Poly4) :=
      not_mem_span_X3_of_isZFree_ne_zero_3c (Koala7065.QuadSupport.isZFree_prolong3 haZ hFZ _) hPne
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
  have hcs_cov : CoversCoords4 cs := coversCoords4_of_supportCap3D (by omega) hC1 (i := 2) rfl (j := 3) rfl
  have hX0_cap : HasCap4 (MvPolynomial.X 0 - MvPolynomial.C a1) (ray1, 0) := hasCap4_sub hasCap4_X_0 (hasCap4_C _ _)
  have htay_cap : HasCap4 (cutA3 a Fp k t2 a2) (C_P, 0) :=
    hasCap4_of_hasCap3D (hasCap3D_mono
      (by dsimp only [D_P]; have : (k - 2) * (rb - 1) ≤ k * (rb - 1) := Nat.mul_le_mul_right _ (by omega); omega)
      (by dsimp only [U]; have : (k - 2) * (rj - 2) ≤ k * (rj - 2) := Nat.mul_le_mul_right _ (by omega); omega)
      (by dsimp only [C]; have : (k - 2) * max 1 (rc - 1) ≤ k * max 1 (rc - 1) := Nat.mul_le_mul_right _ (by omega); omega)
      (hasCap3D_cutA3 (by omega) hrj hk3 haCap hFCap t2 a2))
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
      rw [I4_static_three_U_3c, M4_symm23]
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

private lemma dim1_inv_count_3cap_A3 {h_cap T : ℕ} {u del} (M : P1.ModelAt h_cap u del)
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
    have h1_le : (1 : ℚ) ≤ curveDeg4 C (ray3, 0) :=
      one_le_curveDeg4_J0_of_vertical hC_prime hdimC hnd0 (honC γ0 hγ0) (by simpa [staticJetPoint, polyJetPoint] using hX3_in)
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

/-- **Three-Cap Regular-Chart Support Theorem (`regular_support_bound_3cap_A3`):**
For any `W`-linear static equation `R = emb4to5 a * W - emb4to5 Fp` (`2 <= rb`, `3 <= rj`,
`E`-free `a`, `C_P.1 < p7000`), bounds ALL regular shifts `Γ_reg` (`eval a ≠ 0`, `eval R = 0`)
by `supportRegBound3Cap rb rj rc k`. -/
theorem regular_support_bound_3cap_A3 {u del} (M : P1.ModelAt 35599 u del)
    {Γ : Finset K} (F : P1.FamilyAt T7000 M Γ)
    (hlo : 201 ≤ M.overhead) (hhi : M.overhead ≤ 3849)
    {rb rj rc : ℕ} (hrb : 2 ≤ rb) (hrj : 3 ≤ rj)
    (hCP_lt : (supportCap3D (rb + (b7000 + M.overhead.toNat) * (rb - 1))
      (rj + (b7000 + M.overhead.toNat) * (rj - 2))
      (rc + (b7000 + M.overhead.toNat) * max 1 (rc - 1))).1 < p7000)
    {R : Poly5s} {a Fp : Poly4} (ha_ne : a ≠ 0)
    (haCap : HasCap3D a (rb - 1) (rj - 3) 0) (hFCap : HasCap3D Fp rb rj rc)
    (haE : ∀ m ∈ a.support, m 2 = 0)
    (hReq : R = emb4to5 a * MvPolynomial.X 3 - emb4to5 Fp)
    (hwtR : TrueWeightLT5 R (b7000 + M.overhead.toNat) p7000)
    {Γ_reg : Finset K} (hsub : Γ_reg ⊆ Γ)
    (honR : ∀ γ ∈ Γ_reg, MvPolynomial.eval (staticJetPoint5 M F γ) R = 0)
    (hane : ∀ γ ∈ Γ_reg, MvPolynomial.eval (staticJetPoint M F γ) a ≠ 0) :
    (Γ_reg.card : ℚ) ≤ supportRegBound3Cap rb rj rc (b7000 + M.overhead.toNat) := by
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
  let C_lim := rc + k * max 1 (rc - 1)
  let C_P := supportCap3D D_P U C_lim
  have hChP : Chamber4 C_P := chamber4_supportCap3D D_P U C_lim
  have hU6 : 6 ≤ U := by
    have : 3 * 1 ≤ k * (rj - 2) := Nat.mul_le_mul hk3 (by omega)
    dsimp only [U]; omega
  have hC1 : 1 ≤ C_lim := by
    have : 3 * 1 ≤ k * max 1 (rc - 1) := Nat.mul_le_mul hk3 (le_max_left _ _)
    dsimp only [C_lim]; omega
  have haZ : IsZFree a := isZFree_of_hasCap3D haCap
  have hFZ : IsZFree Fp := isZFree_of_hasCap3D hFCap
  let P := prolong3 a Fp (k + 1)
  by_cases hP0 : P = 0
  · exact (dim3_inv_count_3cap_A3 M F hT_lt hkT hkp hrb hrj ha_ne haCap hFCap haE hReq hwtR hP0 hsub honR hane).trans
      (branch1_le_supportRegBound3Cap hrb hrj hk3)
  · have hP_cap3D : HasCap3D P (rb + (k - 2) * (rb - 1)) (rj + (k - 2) * (rj - 2)) (rc + (k - 2) * max 1 (rc - 1)) := by
      simpa only [show k + 1 - 3 = k - 2 by omega] using hasCap3D_prolong3 (by omega) hrj haCap hFCap (k + 1) (by omega)
    have hP_cap : HasCap4 P (C_P, 0) := hasCap4_of_hasCap3D (hasCap3D_mono
      (by dsimp only [D_P]; have : (k - 2) * (rb - 1) ≤ k * (rb - 1) := Nat.mul_le_mul_right _ (by omega); omega)
      (by dsimp only [U]; have : (k - 2) * (rj - 2) ≤ k * (rj - 2) := Nat.mul_le_mul_right _ (by omega); omega)
      (by dsimp only [C_lim]; have : (k - 2) * max 1 (rc - 1) ≤ k * max 1 (rc - 1) := Nat.mul_le_mul_right _ (by omega); omega)
      hP_cap3D)
    have hPZ : IsZFree P := isZFree_of_hasCap3D hP_cap3D
    have hP_exact_le : leCap4 (exactCap4 P) C_P := leCap4_exactCap4_of_hasCap4 hP_cap
    have hP_deg_le_L : (exactCap4 P).1 ≤ D_P := by
      have h1 : (exactCap4 P).1 ≤ rb + (k - 2) * (rb - 1) := Finset.sup_le fun m hm => (hP_cap3D m hm).2.1
      have : (k - 2) * (rb - 1) ≤ k * (rb - 1) := Nat.mul_le_mul_right _ (by omega)
      dsimp only [D_P]; omega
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
            exact dim2_inv_count_3cap_A3 M F hT_lt hkT hkp hrb hrj haCap hFCap haE hReq hwtR hP0 hSirr hSZ hSdvd hSflow
              ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hsub))
              (fun γ hγ => honR γ (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1)
              (fun γ hγ => hane γ (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1)
              (fun γ hγ => (Finset.mem_filter.mp hγ).2)
        _ = (S_inv.card : ℚ) + 6 * ∑ S ∈ S_inv, (M4 (exactCap4 S) C_P ray1 : ℚ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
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
      have hS_cap3D : HasCap3D S (rb + (k - 2) * (rb - 1)) (rj + (k - 2) * (rj - 2)) (rc + (k - 2) * max 1 (rc - 1)) :=
        hasCap3D_of_dvd hP0 hP_cap3D hSdvd
      have hS_cap_CP : HasCap4 S (C_P, 0) := hasCap4_of_hasCap3D (hasCap3D_mono
        (by dsimp only [D_P]; have : (k - 2) * (rb - 1) ≤ k * (rb - 1) := Nat.mul_le_mul_right _ (by omega); omega)
        (by dsimp only [U]; have : (k - 2) * (rj - 2) ≤ k * (rj - 2) := Nat.mul_le_mul_right _ (by omega); omega)
        (by dsimp only [C_lim]; have : (k - 2) * max 1 (rc - 1) ≤ k * max 1 (rc - 1) := Nat.mul_le_mul_right _ (by omega); omega)
        hS_cap3D)
      have hFS_cap_CP : HasCap4 (flowA3 a Fp S) (C_P, 0) := hasCap4_of_hasCap3D (hasCap3D_mono
        (by dsimp only [D_P]; have : (k - 2) * (rb - 1) + (rb - 1) ≤ k * (rb - 1) := by
              rw [show (k - 2) * (rb - 1) + (rb - 1) = (k - 2 + 1) * (rb - 1) by rw [Nat.add_mul, one_mul]]
              exact Nat.mul_le_mul_right _ (by omega)
            omega)
        (by dsimp only [U]; have : (k - 2) * (rj - 2) + (rj - 2) ≤ k * (rj - 2) := by
              rw [show (k - 2) * (rj - 2) + (rj - 2) = (k - 2 + 1) * (rj - 2) by rw [Nat.add_mul, one_mul]]
              exact Nat.mul_le_mul_right _ (by omega)
            omega)
        (by dsimp only [C_lim]; have : (k - 2) * max 1 (rc - 1) + max 1 (rc - 1) ≤ k * max 1 (rc - 1) := by
              rw [show (k - 2) * max 1 (rc - 1) + max 1 (rc - 1) = (k - 2 + 1) * max 1 (rc - 1) by rw [Nat.add_mul, one_mul]]
              exact Nat.mul_le_mul_right _ (by omega)
            omega)
        (hasCap3D_flowA3 (by omega) hrj haCap hFCap hS_cap3D))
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
        have hcs_cov : CoversCoords4 cs := coversCoords4_of_supportCap3D (by omega) hC1 (i := 2) rfl (j := 3) rfl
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
            unfold C_P supportCap3D; dsimp only; omega
          rw [mixedDeg4_curve_eq_curveDeg4_at hdimC hcs_ch (i := 1) (by
            simp only [cs, Equiv.swap_apply_def, Fin.reduceEq, ite_true, ite_false, leClass4, leCap4,
              Koala7014.Bezout4Cap.addClass4, addCap4, unitClass4, unitCap4, UClass4, Matrix.cons_val_zero, Matrix.cons_val]
            exact ⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩)]; rfl
        simp only [id_eq] at hdiv; rw [h1] at hdiv
        have hset : insert (2 : Fin 4) ({1} : Finset (Fin 4)) = {1, 2} := by decide
        rw [hset] at hdiv
        have hI4_eq : (I4 (cs 0) (cs 1) (cs 2) (cs 3) : ℚ) = (M4 (exactCap4 S) C_P D0 : ℚ) := by
          change (I4 (exactCap4 S, 0) (D0, 0) (C_P, 0) UClass4 : ℚ) = _
          rw [I4_static_three_U_3c, M4_symm23]
        exact hdiv.trans (hsurf.trans (le_of_eq hI4_eq))
      have hsum_CP : ∑ C ∈ Ts, (wC C : ℚ) * curveDeg4 C (C_P, 0) ≤ (M4 (exactCap4 S) C_P C_P : ℚ) :=
        hdiv_gen C_P hChP wC fun C hC => by
          have hCm : J_S.IsMinimalPrime C := Ideal.mem_minimalPrimesFinset.mp hC
          refine ⟨hCm, ?_⟩
          dsimp only [wC]; rw [dite_eq_left hCm]
          split_ifs with hbig
          · exact hbig
          · have hlt : LengthAt4 J_S C hCm.isPrime < (Cstat k : ℕ∞) := not_le.mp hbig
            rw [ENat.natCast_toNat (ne_top_of_lt hlt)]
      have hsum_r1 : ∑ C ∈ Ts, curveDeg4 C (ray1, 0) ≤ (M4 (exactCap4 S) C_P ray1 : ℚ) := by
        simpa using hdiv_gen ray1 chamber4_ray1 (fun _ => 1) fun C hC =>
          ⟨Ideal.mem_minimalPrimesFinset.mp hC, one_le_lengthAt4 (Ideal.mem_minimalPrimesFinset.mp hC)⟩
      have hsum_r3 : ∑ C ∈ Ts, curveDeg4 C (ray3, 0) ≤ (M4 (exactCap4 S) C_P ray3 : ℚ) := by
        simpa using hdiv_gen ray3 chamber4_ray3 (fun _ => 1) fun C hC =>
          ⟨Ideal.mem_minimalPrimesFinset.mp hC, one_le_lengthAt4 (Ideal.mem_minimalPrimesFinset.mp hC)⟩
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
          have h1s : 1 ≤ C_P.1 ∧ 1 ≤ C_P.2.1 ∧ 1 ≤ C_P.2.2.1 ∧ 2 ≤ C_P.2.2.2 := by
            unfold C_P supportCap3D; dsimp only; omega
          exact hJ0.trans (curveDeg4_mono hdimC chamber4_J0 hChP (leClass4_mk h1s.1 h1s.2.1 h1s.2.2.1 h1s.2.2.2 le_rfl))
        by_cases hbig : (Cstat k : ℕ∞) ≤ LengthAt4 J_S C hCm.isPrime
        · have hw_eq : (wC C : ℚ) = (Cstat k : ℚ) := by dsimp only [wC]; rw [dite_eq_left hCm, ite_eq_left hbig]
          rw [hw_eq]
          have hcnt := static_curve_count_of_mem M F hlo hhi4476 hCm.isPrime hdimC hChP hCP_lt hdeg_CP_pos
            hSirr.ne_zero hS_cap_CP hS_C
            (fun γ (hγ : γ ∈ Γ_C) => hsub (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1).1)
            (fun γ (hγ : γ ∈ Γ_C) => (Finset.mem_filter.mp hγ).2)
          linarith
        · have hlt : LengthAt4 J_S C hCm.isPrime < (Cstat k : ℕ∞) := not_le.mp hbig
          have hfin : LengthAt4 J_S C hCm.isPrime ≠ ⊤ := ne_top_of_lt hlt
          set len := (LengthAt4 J_S C hCm.isPrime).toNat
          have hlen_ge1 : 1 ≤ len := by
            have h1 := one_le_lengthAt4 hCm; rw [← ENat.natCast_toNat hfin] at h1; exact_mod_cast h1
          have hlen_lt_C : len < Cstat k := by rw [← ENat.natCast_toNat hfin] at hlt; exact_mod_cast hlt
          have hlen_lt_p : len < p7000 := lt_trans hlen_lt_C hCstat_lt
          have hw_eq : (wC C : ℚ) = (len : ℚ) := by dsimp only [wC]; rw [dite_eq_left hCm, ite_eq_right hbig]
          rw [hw_eq]
          rcases flowA3_invariant_or_exists_iter_not_mem hCm.isPrime hCm hfin hlen_lt_p with hflowC | ⟨m, hm2, hm_le, hm_not⟩
          · have ha_nC : a ∉ C := fun haC =>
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
            have hcnt := dim1_inv_count_3cap_A3 M F hT_lt hkT hkp haZ hFZ haE hReq hwtR hCm.isPrime hC_dim1
              hX3_C ha_nC hP_C hflowC hdrop_C
              (fun γ (hγ : γ ∈ Γ_C) => hsub (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1).1)
              (fun γ (hγ : γ ∈ Γ_C) => (Finset.mem_filter.mp hγ).2)
              (fun γ (hγ : γ ∈ Γ_C) => honR γ (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1).1)
              (fun γ (hγ : γ ∈ Γ_C) => hane γ (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1).1)
            have : 0 ≤ (len : ℚ) * curveDeg4 C (C_P, 0) := mul_nonneg (Nat.cast_nonneg _) hnnCP
            linarith
          · have hm_le' : m ≤ len + 1 := hm_le
            have hm_mul : k - 2 + m ≤ len * k := by
              by_cases hlen1 : len = 1
              · rw [hlen1, one_mul]; omega
              · have h1 : (len - 1) * 1 ≤ (len - 1) * (k - 1) := Nat.mul_le_mul_left _ (by omega)
                have h2 : len * k + 1 = (len - 1) * (k - 1) + len + k := by
                  zify [hlen_ge1, show 1 ≤ k by omega]; ring
                omega
            have hm_cap : HasCap4 ((flowA3 a Fp)^[m] S) (scaleCap4 len C_P, 0) := by
              have h3d := hasCap3D_flowA3_iter (by omega) hrj haCap hFCap hS_cap3D m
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
              have hC_le : rc + (k - 2) * max 1 (rc - 1) + m * max 1 (rc - 1) ≤ len * C_lim := by
                dsimp only [C_lim]
                have h1 : (k - 2) * max 1 (rc - 1) + m * max 1 (rc - 1) = (k - 2 + m) * max 1 (rc - 1) := (Nat.add_mul _ _ _).symm
                have h2 : (k - 2 + m) * max 1 (rc - 1) ≤ (len * k) * max 1 (rc - 1) := Nat.mul_le_mul_right _ hm_mul
                have h3 : rc ≤ len * rc := Nat.le_mul_of_pos_left rc hlen_ge1
                rw [Nat.mul_add, ← Nat.mul_assoc]; omega
              have hcap_le : leClass4 (supportCap3D (len * D_P) (len * U) (len * C_lim), 0) (scaleCap4 len C_P, 0) :=
                ⟨leCap4_supportCap3D_scale len D_P U C_lim, le_rfl⟩
              exact hasCap4_mono hcap_le
                (hasCap4_of_hasCap3D (hasCap3D_mono hD_le hU_le hC_le h3d))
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
              (∑ C ∈ Ts, curveDeg4 C (ray3, 0)) := by simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ (M4 (exactCap4 S) C_P C_P : ℚ) + 3 * (M4 (exactCap4 S) C_P ray1 : ℚ) + (M4 (exactCap4 S) C_P ray3 : ℚ) := by linarith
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
          (M4 C_P C_P ray1 : ℚ) := by exact_mod_cast (hpart_r1.le.trans (hsum2.trans hmono))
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
        (∑ S ∈ S_noninv, (M4 (exactCap4 S) C_P ray3 : ℚ)) := by simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hrem_exp] at hrem_bound
    dsimp only [supportRegBound3Cap]
    linarith

/-! ### Section 5: Complete 3-Cap Support-Chart Theorem & Certified Range 2 Corollaries -/

/-- **Complete Three-Cap Support-Chart Theorem (`quad_support_3cap_bound_7065`):**
For ANY irreducible static 3-fold `R : Poly5s` with `HasCap5 R ((rb, rj, rc, rd), 0)`, `2 <= rb`,
`3 <= rj`, `R.degreeOf 3 = 1`, `E`-free `W`-coefficient `a5 = varCoeff5 3 1 R`, `TrueWeightLT5 R k p7000`,
`C_P.1 < p7000`, `max rb rj < p7000`, and `MV4 P_R Q_a unitCap5 unitCap5 < p7000`, bounds ALL shifts
`Γ_R` vanishing on `R` across Range 2 (`201 <= M.overhead <= 3,849`). -/
theorem quad_support_3cap_bound_7065 {u del} (M : P1.ModelAt 35599 u del)
    {Γ : Finset K} (F : P1.FamilyAt T7000 M Γ)
    (hlo : 201 ≤ M.overhead) (hhi : M.overhead ≤ 3849)
    {rb rj rc rd : ℕ} (hrb : 2 ≤ rb) (hrj : 3 ≤ rj)
    (hCP_lt : (supportCap3D (rb + (b7000 + M.overhead.toNat) * (rb - 1))
      (rj + (b7000 + M.overhead.toNat) * (rj - 2))
      (rc + (b7000 + M.overhead.toNat) * max 1 (rc - 1))).1 < p7000)
    (hBp : max rb rj < p7000)
    (hL_bound : MV4 (max rb rj, rj, rc, rd) (rb - 1, rj - 3, 0, 0) unitCap5 unitCap5 < (p7000 : ℚ))
    (hChQa : rj - 3 ≤ rb - 1)
    {R : Poly5s} (hRirr : Irreducible R)
    (hRcap : HasCap5 R ((rb, rj, rc, rd), 0))
    (hdeg3 : R.degreeOf 3 = 1)
    (ha5E : ∀ m ∈ (varCoeff5 3 1 R).support, m 2 = 0)
    (hwtR : TrueWeightLT5 R (b7000 + M.overhead.toNat) p7000)
    {Γ_R : Finset K} (hsub : Γ_R ⊆ Γ)
    (honR : ∀ γ ∈ Γ_R, MvPolynomial.eval (staticJetPoint5 M F γ) R = 0) :
    (Γ_R.card : ℚ) ≤
      total5 (max rb rj, rj, rc, rd) (rb - 1, rj - 3, 0, 0) (b7000 + M.overhead.toNat) +
        supportRegBound3Cap rb rj rc (b7000 + M.overhead.toNat) := by
  classical
  set k := b7000 + M.overhead.toNat
  have hT_lt : n7000 + 2 * k < 3 * T7000 := by dsimp only [k, n7000, b7000, T7000]; omega
  have hkT : k < T7000 := by dsimp only [k, b7000, T7000]; omega
  have h2Tk : 2 * (T7000 - k) ≤ k := by dsimp only [k, b7000, T7000]; omega
  have hkp : k < p7000 := by dsimp only [k, b7000, p7000]; omega
  obtain ⟨ha5_ne, hndvd, ha5_cap, ha5_wt, hReq, haCap, haE, hFCap⟩ :=
    extract_a_F_3cap hrb hrj hRirr hRcap hdeg3 ha5E hwtR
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
  have hChQ : Chamber5 Q_a := hChQa
  have hRcap' : HasCap5 R (P_R, 0) := fun m hm => by
    have h := hRcap m hm
    simp only [Support5Cap, Set.mem_ofPred_eq, P_R] at h ⊢
    exact ⟨h.1, le_trans h.2.1 (le_max_left rb rj), h.2.2⟩
  have hsing := graph_surface2_in_A4_bound M F hT_lt hkT h2Tk hkp hChP hChQ hBp hL_bound
    hRirr hndvd hRcap' ha5_cap (by omega) hwtR ha5_wt ((Finset.filter_subset _ _).trans hsub)
    (fun γ hγ => honR γ (Finset.mem_filter.mp hγ).1)
    (fun γ hγ => (hev_a γ).trans (Finset.mem_filter.mp hγ).2)
  have hreg := regular_support_bound_3cap_A3 M F hlo hhi hrb hrj hCP_lt ha_ne haCap hFCap haE hReq hwtR
    ((Finset.filter_subset _ _).trans hsub)
    (fun γ hγ => honR γ (Finset.mem_filter.mp hγ).1)
    (fun γ hγ => (Finset.mem_filter.mp hγ).2)
  have hsplitQ : (Γ_R.card : ℚ) = (Γ_sing.card : ℚ) + (Γ_reg.card : ℚ) := by exact_mod_cast hsplit
  linarith

private lemma total5_mono_3c {P1 P2 Q1 Q2 : Cap5} {k1 k2 : ℕ}
    (hP1 : Chamber5 P1) (hP2 : Chamber5 P2) (hQ1 : Chamber5 Q1) (hQ2 : Chamber5 Q2)
    (hleP : leCap5 P1 P2) (hleQ : leCap5 Q1 Q2) (hk : k1 ≤ k2) :
    total5 P1 Q1 k1 ≤ total5 P2 Q2 k2 := by
  have hChA1 : Chamber5 (addCap5 P1 Q1) := by unfold Chamber5 addCap5 at *; dsimp only at *; omega
  have hChA2 : Chamber5 (addCap5 P2 Q2) := by unfold Chamber5 addCap5 at *; dsimp only at *; omega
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

private lemma supportRegBound3Cap_mono {rb1 rb2 rj1 rj2 rc1 rc2 k1 k2 : ℕ}
    (hrb1 : 2 ≤ rb1) (hrb : rb1 ≤ rb2) (hrj1 : 3 ≤ rj1) (hrj : rj1 ≤ rj2) (hrc : rc1 ≤ rc2) (hk : k1 ≤ k2) :
    supportRegBound3Cap rb1 rj1 rc1 k1 ≤ supportRegBound3Cap rb2 rj2 rc2 k2 := by
  have hL : rb1 + k1 * (rb1 - 1) ≤ rb2 + k2 * (rb2 - 1) :=
    Nat.add_le_add hrb (Nat.mul_le_mul hk (by omega))
  have hU : rj1 + k1 * (rj1 - 2) ≤ rj2 + k2 * (rj2 - 2) :=
    Nat.add_le_add hrj (Nat.mul_le_mul hk (by omega))
  have hC : rc1 + k1 * max 1 (rc1 - 1) ≤ rc2 + k2 * max 1 (rc2 - 1) :=
    Nat.add_le_add hrc (Nat.mul_le_mul hk (max_le_max le_rfl (by omega)))
  set C1 := supportCap3D (rb1 + k1 * (rb1 - 1)) (rj1 + k1 * (rj1 - 2)) (rc1 + k1 * max 1 (rc1 - 1))
  set C2 := supportCap3D (rb2 + k2 * (rb2 - 1)) (rj2 + k2 * (rj2 - 2)) (rc2 + k2 * max 1 (rc2 - 1))
  have hC1 : Chamber4 C1 := chamber4_supportCap3D _ _ _
  have hC2 : Chamber4 C2 := chamber4_supportCap3D _ _ _
  have hle : leCap4 C1 C2 := leCap4_supportCap3D_mono hL hU hC
  have hJ : (J4 C1 : ℚ) ≤ (J4 C2 : ℚ) := by exact_mod_cast J4_mono hC1 hC2 hle
  have hM1 : (M4 C1 C1 ray1 : ℚ) ≤ (M4 C2 C2 ray1 : ℚ) := by
    exact_mod_cast M4_mono hC1 hC2 hC1 hC2 chamber4_ray1 chamber4_ray1 hle hle (leCap4_refl ray1)
  have hM3 : (M4 C1 C1 ray3 : ℚ) ≤ (M4 C2 C2 ray3 : ℚ) := by
    exact_mod_cast M4_mono hC1 hC2 hC1 hC2 chamber4_ray3 chamber4_ray3 hle hle (leCap4_refl ray3)
  have hLQ : ((rb1 + k1 * (rb1 - 1) : ℕ) : ℚ) ≤ ((rb2 + k2 * (rb2 - 1) : ℕ) : ℚ) := by exact_mod_cast hL
  unfold supportRegBound3Cap; linarith

/-- **Certified 3-Cap Box `(3 <= rb <= 9, 3 <= rj <= 5, rc <= 2, E-free a)`:**
`Γ_R.card <= 191,650 T < 200,000 T` across Range 2 (`201 <= M.overhead <= 3,849`).
(2-cap exceeded `200,000 T` at `rb = 9, rj = 5` with `215,523 T`.) -/
theorem quad_support_3cap_rb9_rj5_le_7065 {u del} (M : P1.ModelAt 35599 u del)
    {Γ : Finset K} (F : P1.FamilyAt T7000 M Γ)
    (hlo : 201 ≤ M.overhead) (hhi : M.overhead ≤ 3849)
    {rb rj rc rd : ℕ} (hrb3 : 3 ≤ rb) (hrb9 : rb ≤ 9) (hrj3 : 3 ≤ rj) (hrj5 : rj ≤ 5) (hrc2 : rc ≤ 2)
    {R : Poly5s} (hRirr : Irreducible R) (hRcap : HasCap5 R ((rb, rj, rc, rd), 0))
    (hdeg3 : R.degreeOf 3 = 1) (ha5E : ∀ m ∈ (varCoeff5 3 1 R).support, m 2 = 0)
    (hwtR : TrueWeightLT5 R (b7000 + M.overhead.toNat) p7000)
    {Γ_R : Finset K} (hsub : Γ_R ⊆ Γ)
    (honR : ∀ γ ∈ Γ_R, MvPolynomial.eval (staticJetPoint5 M F γ) R = 0) :
    Γ_R.card ≤ 191650000000000000 := by
  have hk_le : b7000 + M.overhead.toNat ≤ 134920 := by dsimp only [b7000]; omega
  have hCP_lt : (supportCap3D (rb + (b7000 + M.overhead.toNat) * (rb - 1))
      (rj + (b7000 + M.overhead.toNat) * (rj - 2))
      (rc + (b7000 + M.overhead.toNat) * max 1 (rc - 1))).1 < p7000 := by
    have h1 : (b7000 + M.overhead.toNat) * (rb - 1) ≤ 134920 * 8 := Nat.mul_le_mul hk_le (by omega)
    have h2 : (b7000 + M.overhead.toNat) * (rj - 2) ≤ 134920 * 3 := Nat.mul_le_mul hk_le (by omega)
    have h3 : (b7000 + M.overhead.toNat) * max 1 (rc - 1) ≤ 134920 * 1 := Nat.mul_le_mul hk_le (by omega)
    unfold supportCap3D; dsimp only [p7000]; omega
  have hChU : Chamber5 unitCap5 := by unfold Chamber5 unitCap5; dsimp only; omega
  have hL_bound : MV4 (max rb rj, rj, rc, rd) (rb - 1, rj - 3, 0, 0) unitCap5 unitCap5 < (p7000 : ℚ) := by
    have hChP : Chamber5 (max rb rj, rj, rc, rd) := le_max_right rb rj
    have hChQ : Chamber5 (rb - 1, rj - 3, 0, 0) := by unfold Chamber5; dsimp only; omega
    have hChP2 : Chamber5 (9, 5, 2, rd) := by unfold Chamber5; dsimp only; omega
    have hChQ2 : Chamber5 (8, 2, 0, 0) := by unfold Chamber5; dsimp only; omega
    have hleP : leCap5 (max rb rj, rj, rc, rd) (9, 5, 2, rd) := ⟨by dsimp only; omega, hrj5, hrc2, le_rfl⟩
    have hleQ : leCap5 (rb - 1, rj - 3, 0, 0) (8, 2, 0, 0) := ⟨by dsimp only; omega, by dsimp only; omega, le_rfl, le_rfl⟩
    have hleU : leCap5 unitCap5 unitCap5 := ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
    have hmono := MV4_mono hChP hChQ hChU hChU hChP2 hChQ2 hChU hChU hleP hleQ hleU hleU
    have hnum : MV4 (9, 5, 2, rd) (8, 2, 0, 0) unitCap5 unitCap5 < (p7000 : ℚ) := by
      unfold MV4 MV4Z unitCap5 p7000; norm_num
    exact lt_of_le_of_lt hmono hnum
  have hbd := quad_support_3cap_bound_7065 M F hlo hhi (by omega) hrj3 hCP_lt (by unfold p7000; omega)
    hL_bound (by omega) hRirr hRcap hdeg3 ha5E hwtR hsub honR
  have htot : total5 (max rb rj, rj, rc, rd) (rb - 1, rj - 3, 0, 0) (b7000 + M.overhead.toNat) ≤
      total5 (9, 5, 2, rd) (8, 2, 0, 0) 134920 :=
    total5_mono_3c (le_max_right _ _) (by unfold Chamber5; dsimp only; omega)
      (by unfold Chamber5; dsimp only; omega) (by unfold Chamber5; dsimp only; omega)
      ⟨by dsimp only; omega, hrj5, hrc2, le_rfl⟩ ⟨by dsimp only; omega, by dsimp only; omega, le_rfl, le_rfl⟩ hk_le
  have hreg : supportRegBound3Cap rb rj rc (b7000 + M.overhead.toNat) ≤ supportRegBound3Cap 9 5 2 134920 :=
    supportRegBound3Cap_mono (by omega) hrb9 hrj3 hrj5 hrc2 hk_le
  have hnum : total5 (9, 5, 2, rd) (8, 2, 0, 0) 134920 + supportRegBound3Cap 9 5 2 134920 ≤ 191650000000000000 := by
    unfold total5 mix5 MV4 MV4Z ray5 addCap5 supportRegBound3Cap J4 J4Z M4 M4Z cap4Z supportCap3D ray1 ray3
    norm_num
  have hQ : (Γ_R.card : ℚ) ≤ (191650000000000000 : ℕ) := by push_cast; linarith
  exact_mod_cast hQ

/-- **Certified 3-Cap Box `(3 <= rb <= 11, 3 <= rj <= 5, rc <= 2, E-free a)`:**
`Γ_R.card <= 250,600 T < 269,648 T` across Range 2 (`201 <= M.overhead <= 3,849`).
(2-cap exceeded `269,648 T` at `rb = 11, rj = 5` with `281,838 T`.) -/
theorem quad_support_3cap_rb11_rj5_le_7065 {u del} (M : P1.ModelAt 35599 u del)
    {Γ : Finset K} (F : P1.FamilyAt T7000 M Γ)
    (hlo : 201 ≤ M.overhead) (hhi : M.overhead ≤ 3849)
    {rb rj rc rd : ℕ} (hrb3 : 3 ≤ rb) (hrb11 : rb ≤ 11) (hrj3 : 3 ≤ rj) (hrj5 : rj ≤ 5) (hrc2 : rc ≤ 2)
    {R : Poly5s} (hRirr : Irreducible R) (hRcap : HasCap5 R ((rb, rj, rc, rd), 0))
    (hdeg3 : R.degreeOf 3 = 1) (ha5E : ∀ m ∈ (varCoeff5 3 1 R).support, m 2 = 0)
    (hwtR : TrueWeightLT5 R (b7000 + M.overhead.toNat) p7000)
    {Γ_R : Finset K} (hsub : Γ_R ⊆ Γ)
    (honR : ∀ γ ∈ Γ_R, MvPolynomial.eval (staticJetPoint5 M F γ) R = 0) :
    Γ_R.card ≤ 250600000000000000 := by
  have hk_le : b7000 + M.overhead.toNat ≤ 134920 := by dsimp only [b7000]; omega
  have hCP_lt : (supportCap3D (rb + (b7000 + M.overhead.toNat) * (rb - 1))
      (rj + (b7000 + M.overhead.toNat) * (rj - 2))
      (rc + (b7000 + M.overhead.toNat) * max 1 (rc - 1))).1 < p7000 := by
    have h1 : (b7000 + M.overhead.toNat) * (rb - 1) ≤ 134920 * 10 := Nat.mul_le_mul hk_le (by omega)
    have h2 : (b7000 + M.overhead.toNat) * (rj - 2) ≤ 134920 * 3 := Nat.mul_le_mul hk_le (by omega)
    have h3 : (b7000 + M.overhead.toNat) * max 1 (rc - 1) ≤ 134920 * 1 := Nat.mul_le_mul hk_le (by omega)
    unfold supportCap3D; dsimp only [p7000]; omega
  have hChU : Chamber5 unitCap5 := by unfold Chamber5 unitCap5; dsimp only; omega
  have hL_bound : MV4 (max rb rj, rj, rc, rd) (rb - 1, rj - 3, 0, 0) unitCap5 unitCap5 < (p7000 : ℚ) := by
    have hChP : Chamber5 (max rb rj, rj, rc, rd) := le_max_right rb rj
    have hChQ : Chamber5 (rb - 1, rj - 3, 0, 0) := by unfold Chamber5; dsimp only; omega
    have hChP2 : Chamber5 (11, 5, 2, rd) := by unfold Chamber5; dsimp only; omega
    have hChQ2 : Chamber5 (10, 2, 0, 0) := by unfold Chamber5; dsimp only; omega
    have hleP : leCap5 (max rb rj, rj, rc, rd) (11, 5, 2, rd) := ⟨by dsimp only; omega, hrj5, hrc2, le_rfl⟩
    have hleQ : leCap5 (rb - 1, rj - 3, 0, 0) (10, 2, 0, 0) := ⟨by dsimp only; omega, by dsimp only; omega, le_rfl, le_rfl⟩
    have hleU : leCap5 unitCap5 unitCap5 := ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
    have hmono := MV4_mono hChP hChQ hChU hChU hChP2 hChQ2 hChU hChU hleP hleQ hleU hleU
    have hnum : MV4 (11, 5, 2, rd) (10, 2, 0, 0) unitCap5 unitCap5 < (p7000 : ℚ) := by
      unfold MV4 MV4Z unitCap5 p7000; norm_num
    exact lt_of_le_of_lt hmono hnum
  have hbd := quad_support_3cap_bound_7065 M F hlo hhi (by omega) hrj3 hCP_lt (by unfold p7000; omega)
    hL_bound (by omega) hRirr hRcap hdeg3 ha5E hwtR hsub honR
  have htot : total5 (max rb rj, rj, rc, rd) (rb - 1, rj - 3, 0, 0) (b7000 + M.overhead.toNat) ≤
      total5 (11, 5, 2, rd) (10, 2, 0, 0) 134920 :=
    total5_mono_3c (le_max_right _ _) (by unfold Chamber5; dsimp only; omega)
      (by unfold Chamber5; dsimp only; omega) (by unfold Chamber5; dsimp only; omega)
      ⟨by dsimp only; omega, hrj5, hrc2, le_rfl⟩ ⟨by dsimp only; omega, by dsimp only; omega, le_rfl, le_rfl⟩ hk_le
  have hreg : supportRegBound3Cap rb rj rc (b7000 + M.overhead.toNat) ≤ supportRegBound3Cap 11 5 2 134920 :=
    supportRegBound3Cap_mono (by omega) hrb11 hrj3 hrj5 hrc2 hk_le
  have hnum : total5 (11, 5, 2, rd) (10, 2, 0, 0) 134920 + supportRegBound3Cap 11 5 2 134920 ≤ 250600000000000000 := by
    unfold total5 mix5 MV4 MV4Z ray5 addCap5 supportRegBound3Cap J4 J4Z M4 M4Z cap4Z supportCap3D ray1 ray3
    norm_num
  have hQ : (Γ_R.card : ℚ) ≤ (250600000000000000 : ℕ) := by push_cast; linarith
  exact_mod_cast hQ

/-- **Extended Certified Box `(2 <= rb <= 20, 3 <= rj <= 4)`:**
`Γ_R.card <= 265,300 T < 269,648 T` across Range 2 (`201 <= M.overhead <= 3,849`), with
unconditional `E`-freeness of `a` directly from `QuadSupport7065.quad_support_bound_7065`. -/
theorem quad_support_rb20_rj4_le_7065 {u del} (M : P1.ModelAt 35599 u del)
    {Γ : Finset K} (F : P1.FamilyAt T7000 M Γ)
    (hlo : 201 ≤ M.overhead) (hhi : M.overhead ≤ 3849)
    {rb rj rc rd : ℕ} (hrb2 : 2 ≤ rb) (hrb20 : rb ≤ 20) (hrj3 : 3 ≤ rj) (hrj4 : rj ≤ 4)
    {R : Poly5s} (hRirr : Irreducible R) (hRcap : HasCap5 R ((rb, rj, rc, rd), 0))
    (hRW : 1 ≤ R.degreeOf 3) (hwtR : TrueWeightLT5 R (b7000 + M.overhead.toNat) p7000)
    {Γ_R : Finset K} (hsub : Γ_R ⊆ Γ)
    (honR : ∀ γ ∈ Γ_R, MvPolynomial.eval (staticJetPoint5 M F γ) R = 0) :
    Γ_R.card ≤ 265300000000000000 := by
  have hk_le : b7000 + M.overhead.toNat ≤ 134920 := by dsimp only [b7000]; omega
  have hCP_lt : (supportCap4 (rb + (b7000 + M.overhead.toNat) * (rb - 1))
      (rj + (b7000 + M.overhead.toNat) * (rj - 2))).1 < p7000 := by
    have h1 : (b7000 + M.overhead.toNat) * (rb - 1) ≤ 134920 * 19 := Nat.mul_le_mul hk_le (by omega)
    have h2 : (b7000 + M.overhead.toNat) * (rj - 2) ≤ 134920 * 2 := Nat.mul_le_mul hk_le (by omega)
    unfold supportCap4; dsimp only [p7000]; omega
  have hbd := quad_support_bound_7065 M F hlo hhi hrb2 hrj3 hrj4 hCP_lt hRirr hRcap hRW hwtR hsub honR
  have htot : total5 (max rb rj, rj, rc, rd) (rb - 1, rj - 3, 0, 0) (b7000 + M.overhead.toNat) ≤
      total5 (20, 4, rc, rd) (19, 1, 0, 0) 134920 :=
    total5_mono_3c (le_max_right _ _) (by unfold Chamber5; dsimp only; omega)
      (by unfold Chamber5; dsimp only; omega) (by unfold Chamber5; dsimp only; omega)
      ⟨by dsimp only; omega, hrj4, le_rfl, le_rfl⟩ ⟨by dsimp only; omega, by dsimp only; omega, le_rfl, le_rfl⟩ hk_le
  have hreg : supportRegBound rb rj (b7000 + M.overhead.toNat) ≤ supportRegBound 20 4 134920 := by
    have hL : rb + (b7000 + M.overhead.toNat) * (rb - 1) ≤ 20 + 134920 * 19 :=
      Nat.add_le_add hrb20 (Nat.mul_le_mul hk_le (by omega))
    have hU : rj + (b7000 + M.overhead.toNat) * (rj - 2) ≤ 4 + 134920 * 2 :=
      Nat.add_le_add hrj4 (Nat.mul_le_mul hk_le (by omega))
    set C1 := supportCap4 (rb + (b7000 + M.overhead.toNat) * (rb - 1)) (rj + (b7000 + M.overhead.toNat) * (rj - 2))
    set C2 := supportCap4 (20 + 134920 * 19) (4 + 134920 * 2)
    have hC1 : Chamber4 C1 := chamber4_supportCap4 _ _
    have hC2 : Chamber4 C2 := chamber4_supportCap4 _ _
    have hle : leCap4 C1 C2 := by
      have hh : (rj + (b7000 + M.overhead.toNat) * (rj - 2) + 1) / 2 ≤ (4 + 134920 * 2 + 1) / 2 :=
        Nat.div_le_div_right (by omega)
      unfold leCap4 C1 C2 supportCap4; dsimp only
      rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2), Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      exact ⟨max_le (le_trans hL (le_max_left _ _)) (le_trans (Nat.mul_le_mul_left 2 hh) (le_max_right _ _)),
        Nat.mul_le_mul_left 2 hh, hh, Nat.mul_le_mul_left 2 hh⟩
    have hJ : (J4 C1 : ℚ) ≤ (J4 C2 : ℚ) := by exact_mod_cast J4_mono hC1 hC2 hle
    have hM1 : (M4 C1 C1 ray1 : ℚ) ≤ (M4 C2 C2 ray1 : ℚ) := by
      exact_mod_cast M4_mono hC1 hC2 hC1 hC2 chamber4_ray1 chamber4_ray1 hle hle (leCap4_refl ray1)
    have hM3 : (M4 C1 C1 ray3 : ℚ) ≤ (M4 C2 C2 ray3 : ℚ) := by
      exact_mod_cast M4_mono hC1 hC2 hC1 hC2 chamber4_ray3 chamber4_ray3 hle hle (leCap4_refl ray3)
    have hLQ : ((rb + (b7000 + M.overhead.toNat) * (rb - 1) : ℕ) : ℚ) ≤ ((20 + 134920 * 19 : ℕ) : ℚ) := by
      exact_mod_cast hL
    unfold supportRegBound; linarith
  have hnum : total5 (20, 4, rc, rd) (19, 1, 0, 0) 134920 + supportRegBound 20 4 134920 ≤ 265300000000000000 := by
    unfold total5 mix5 MV4 MV4Z ray5 addCap5 supportRegBound J4 J4Z M4 M4Z cap4Z supportCap4 ray1 ray3
    norm_num
  have hQ : (Γ_R.card : ℚ) ≤ (265300000000000000 : ℕ) := by push_cast; linarith
  exact_mod_cast hQ

end

end Koala7065.QuadSupport3Cap

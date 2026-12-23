import ProximityPrize.SubmissionLower.QuadRouteSuiteCore7065

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

/-!
# Order-3 2-Branch Power-Ray Collapse & 6D Projection/Graph/Pillar Geometry (`QuadRouteSuiteGeo7065.lean`)

Companion geometry module to `QuadRouteSuiteCore7065.lean`:
- `cost6_append`, `march6_join_bot`, `ray_collapse6_dim2`, `ray_collapse6_dim1`, `ray_collapse6_dim0`
- `Separate6`, `FitsProjection6`, `Separate6.price`, `Separate6.price_bot`
- `sum_branch2_dim2`, `sum_branch2_dim1_joint`, `sum_branch2_dim1`, `sum_branch2_dim0`
- `simple6`, `absent6`, `frozen6_both_separate`, `fitsProjection6_spatial`
- `graph_line6_dim1`, `graph_line6_dim2`, `flatIdeal6`, `flat6_dim_pos_of_two`, `variesAt5_of_two`, `pillar6_facts`, `pillar6_insep`.
-/

namespace Koala7065.QuadRouteSuite

noncomputable section

open Finset MvPolynomial
open K1 (I K node)
open K1_13_6 (GeoField)
open K1_14 (L liftPoly)
open Koala7000.IsolatedJet22J (p7000 BaseField RatZ Poly4)
open Koala7000.StaticDiff (n7000 b7000)
open Koala7044.Seed (localLength)
open Koala6978.Jet4.AlgGeo (cycleLength cycleWeight)
open Koala6979.Solve15 (branches branch_mem cut cut_le)
open Koala7054.Rect (Axes movingAt liftIdeal)
open Koala7065.QuadJetBase
open Koala7065.Bezout5Cap
open Koala7065.IsolatedJet33J (Poly4Z toPoly4Z toPoly4Z_injective toPoly4Z_aeval_X4
  toPoly4Z_monomial_embed4 toPoly4Z_coeff_eq isLocalization_poly4Z proj4 embed4 poly5SubmonoidZ
  lamMode1_5 Kcost1_5 IsolatedCurve33J_7065 filteredJet5
  filtered_jet_7065 room4BJ room4BJ_iff count4BJ)
open Koala7065.QuadSlim (box5 chamber5_box5 grad4 reduce6 reduce6_pack6 reduce6_xyzw
  reduce6_zz reduce6_vv red6_D pass_in_power4)
open Koala7065.QuadBookSpring (Estimate twice card4BJDiff11 card4BJDiff11_add_le cardYW
  isPrime_map_toPoly4Z_of_dom_z mem_map_toPoly4Z_iff_of_dom_z bookspring_price_7065)
open Koala7065.QuadColumns (entry6 mix6 dense6 liftIdeal6 mem_pack6 mark6 mark6_isPrime Window6 stepWt6 wordWt6 iterateD6)
open Koala7065.QuadO2Tuned (O2BandCert)
open Koala7065.QuadSubT (FreeYZV6 embPoly56 embJets56 subT_escape6 subTBands7065
  subTBands7065_valid subTBands7065_covers subT_escape6_range2_7065)
open Koala7065.QuadPoolField
open Koala7065.QuadPoolHasse
open Koala7065.QuadPoolTower
open Koala7065.GraphSurface2InA4 (G5 static_curve_count_A4 curve_proper_cut_count_A4)
open scoped Classical BigOperators Pointwise ENat

local instance : Field BaseField := inferInstance
local instance : CommRing Poly5s := inferInstance
local instance : CommRing Poly6 := inferInstance
local instance : CommRing Jets6 := inferInstance
local instance : CommRing Poly4Z := inferInstance
local instance : CharP RatZ p7000 := Bezoutian3Cap7000.charP_ratZ
local instance : Infinite BaseField :=
  Infinite.of_injective _ (IsFractionRing.injective (Polynomial L) BaseField)

section SuiteTower6

/-! #### 3C. 2-Branch Power-Ray Collapse (`d6 = 2, 1, 0`) & 6D Projection/Graph Geometry -/

section PowerRayAndGeo6Sec
set_option synthInstance.maxHeartbeats 100000
open Koala6979 Koala6979.Solve15
open Koala7054.Rect (ray ray_generic ray_out)
open Koala7054.Rect.Ladder (shadow shadow_change lift_row shiftD limit)

/-- Prefix-suffix splitting of `cost6`: `cost6 V P (l₁ ++ l₂) = ∑ W ∈ branches (V ⊔ ofList l₁) P, cost6 V W l₁ * cost6 W P l₂`. -/
lemma cost6_append {V P : Ideal Poly6} {l₁ l₂ : List Poly6} (h : March6 V P (l₁ ++ l₂)) :
    cost6 V P (l₁ ++ l₂) = ∑ W ∈ branches (V ⊔ Ideal.ofList l₁) P, cost6 V W l₁ * cost6 W P l₂ := by
  induction l₁ generalizing V with
  | nil =>
    have := h.stop
    have hbr : branches V P = {V} := by
      ext W; rw [branch_mem, Finset.mem_singleton]
      exact ⟨fun ⟨hW, _⟩ => le_antisymm (hW.2 ⟨h.start, le_rfl⟩ hW.le) hW.le,
        fun hW => by subst hW; exact ⟨⟨⟨h.start, le_rfl⟩, fun _ hQ _ => hQ.2⟩, h.low⟩⟩
    simp [Ideal.ofList_nil, hbr, cost6]
  | cons a t ih =>
    have := h.stop
    rw [List.cons_append, cost6]
    have h1 : ∑ U ∈ branches (cut V a) P, cycleWeight (cut V a) U * cost6 U P (t ++ l₂) =
        ∑ U ∈ branches (cut V a) P, cycleWeight (cut V a) U *
          ∑ W ∈ branches (U ⊔ Ideal.ofList t) P, cost6 U W t * cost6 W P l₂ :=
      Finset.sum_congr rfl fun U hU => by rw [ih (h.down hU)]
    rw [h1]
    let S := branches (V ⊔ Ideal.ofList (a :: t)) P
    have hsub : ∀ U ∈ branches (cut V a) P, branches (U ⊔ Ideal.ofList t) P ⊆ S := fun U hU W hW => by
      obtain ⟨hUmin, _⟩ := branch_mem.mp hU; obtain ⟨hWmin, hWP⟩ := branch_mem.mp hW
      have hcap : CapAt6 (V ⊔ Ideal.ofList (a :: t)) P (d6 P + l₂.length) := by
        have hth := h.through; rw [Ideal.ofList_append] at hth
        exact cap_unwind6 (by rw [sup_assoc, ← Ideal.ofList_append]; exact h.final) h.stop (le_sup_right.trans hth)
      have hW_dim : d6 W = d6 P + l₂.length := by
        have hmU : March6 U P (t ++ l₂) := h.down hU
        have hthU : Ideal.ofList (t ++ l₂) ≤ P := hmU.through
        rw [Ideal.ofList_append] at hthU
        have hcapU : CapAt6 (U ⊔ Ideal.ofList t) P (d6 P + l₂.length) :=
          cap_unwind6 (by rw [sup_assoc, ← Ideal.ofList_append]; exact hmU.final) hmU.stop (le_sup_right.trans hthU)
        exact cap_dim6 hcapU (fun Q hQ => under_branch6 hmU.start (by have := hmU.rank; simp at this; omega) hQ) hWmin hWP
      rw [branch_mem]; refine ⟨⟨⟨hWmin.isPrime, ?_⟩, fun Q hQ hQW => ?_⟩, hWP⟩
      · rw [Ideal.ofList_cons, ← sup_assoc]; exact (sup_le_sup_right hUmin.le _).trans hWmin.le
      · have hQle := hcap Q hQ.1 hQ.2 (hQW.trans hWP)
        by_contra hnot; have := strict_dim6 hQ.1 hWmin.isPrime (lt_of_le_not_ge hQW hnot); omega
    have hswap : ∑ U ∈ branches (cut V a) P, cycleWeight (cut V a) U *
          ∑ W ∈ branches (U ⊔ Ideal.ofList t) P, cost6 U W t * cost6 W P l₂ =
        ∑ W ∈ S, (∑ U ∈ (branches (cut V a) P).filter (fun U => W ∈ branches (U ⊔ Ideal.ofList t) P),
          cycleWeight (cut V a) U * cost6 U W t) * cost6 W P l₂ := by
      have ha' : ∀ U ∈ branches (cut V a) P,
          cycleWeight (cut V a) U * ∑ W ∈ branches (U ⊔ Ideal.ofList t) P, cost6 U W t * cost6 W P l₂ =
          ∑ W ∈ S, if W ∈ branches (U ⊔ Ideal.ofList t) P then
            cycleWeight (cut V a) U * cost6 U W t * cost6 W P l₂ else 0 := fun U hU => by
        rw [Finset.mul_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hsub U hU)]
        exact Finset.sum_congr rfl fun W _ => by ring
      rw [Finset.sum_congr rfl ha', Finset.sum_comm]
      exact Finset.sum_congr rfl fun W _ => by rw [Finset.sum_mul, Finset.sum_filter]
    rw [hswap]; refine Finset.sum_congr rfl fun W hW => ?_; congr 1; rw [cost6]
    obtain ⟨hWmin, hWP⟩ := branch_mem.mp hW; have := hWmin.isPrime
    have hfil : (branches (cut V a) P).filter (fun U => W ∈ branches (U ⊔ Ideal.ofList t) P) = branches (cut V a) W := by
      ext U; rw [Finset.mem_filter, branch_mem, branch_mem, branch_mem]
      constructor
      · rintro ⟨⟨hUmin, _⟩, hWminU, _⟩; exact ⟨hUmin, le_sup_left.trans hWminU.le⟩
      · rintro ⟨hUmin, hUW⟩
        refine ⟨⟨hUmin, hUW.trans hWP⟩, ⟨⟨hWmin.isPrime, sup_le hUW ?_⟩, fun Q hQ hQW => ?_⟩, hWP⟩
        · have := hWmin.le; rw [Ideal.ofList_cons, ← sup_assoc] at this; exact le_sup_right.trans this
        · apply hWmin.2 ⟨hQ.1, ?_⟩ hQW
          rw [Ideal.ofList_cons, ← sup_assoc]
          exact sup_le (hUmin.le.trans (le_sup_left.trans hQ.2)) (le_sup_right.trans hQ.2)
    rw [hfil]

/-- Build `March6 ⊥ P (l₁ ++ l₂)` from `March6 W P l₂` on all `W ∈ branches (ofList l₁) P`. -/
lemma march6_join_bot {P : Ideal Poly6} {l₁ l₂ : List Poly6} (hP : P.IsPrime)
    (h1P : Ideal.ofList l₁ ≤ P) (h2P : Ideal.ofList l₂ ≤ P) (hrank : d6 P + (l₁.length + l₂.length) = 6)
    (hbr : ∀ W ∈ branches (Ideal.ofList l₁) P, March6 W P l₂) :
    March6 ⊥ P (l₁ ++ l₂) := by
  refine ⟨Ideal.isPrime_bot, hP, bot_le, ?_, ?_, fun J hJ hle hJP => ?_⟩
  · rw [Ideal.ofList_append]; exact sup_le h1P h2P
  · rw [ambient_dim6, List.length_append]; omega
  · rw [bot_sup_eq, Ideal.ofList_append] at hle
    have := hJ
    obtain ⟨W, hWmin, hWJ⟩ := Ideal.exists_minimalPrimes_le (le_sup_left.trans hle)
    have hW : W ∈ branches (Ideal.ofList l₁) P := branch_mem.mpr ⟨hWmin, hWJ.trans hJP⟩
    exact (hbr W hW).final J hJ (sup_le hWJ (le_sup_right.trans hle)) hJP

/-- **2-Branch Power-Ray Collapse at `d6 = 2`:**
Bounds `W4` (from `localLength (ofList [f0, f1, f2, ray (f3_0^p0) (f3_1^p1) c]) S`) by
`p0 * v4_0(S) + p1 * v4_1(S)`. -/
theorem ray_collapse6_dim2 {S : Ideal Poly6} {f0 f1 f2 f3_0 f3_1 : Poly6} {p0 p1 : ℕ}
    (hS : S.IsPrime) (hdimS : d6 S = 2) (hbel : BelowPoint6 S) (hp0 : 0 < p0) (hp1 : 0 < p1)
    (flag3 : Ideal Poly6 → Prop)
    (h1S : Ideal.ofList [f0, f1, f2] ≤ S) (hf30S : f3_0 ∈ S) (hf31S : f3_1 ∈ S)
    (hW : ∀ W ∈ branches (Ideal.ofList [f0, f1, f2]) S,
      (flag3 W → f3_0 ∈ W ∧ f3_1 ∉ W ∧ (cut W f3_1).IsMinimalPrime S) ∧
      (¬ flag3 W → f3_0 ∉ W ∧ (cut W f3_0).IsMinimalPrime S))
    {W4 : ℕ} (hfee : ∀ c : BaseField, (W4 : ℕ∞) ≤ localLength (Ideal.ofList [f0, f1, f2, ray (f3_0 ^ p0) (f3_1 ^ p1) c]) S hS) :
    W4 ≤ p0 * (∑ W ∈ (branches (Ideal.ofList [f0, f1, f2]) S).filter (fun W => ¬ flag3 W),
        cost6 ⊥ W [f0, f1, f2] * cycleWeight (cut W f3_0) S) +
      p1 * (∑ W ∈ (branches (Ideal.ofList [f0, f1, f2]) S).filter flag3,
        cost6 ⊥ W [f0, f1, f2] * cycleWeight (cut W f3_1) S) := by
  have := hS
  obtain ⟨c, _, hc⟩ := exists_ray_step6 hS (branches (Ideal.ofList [f0, f1, f2]) S) flag3 hp0 hp1 hf30S hf31S
    fun W hWm => ⟨(branch_mem.mp hWm).1.isPrime, (hW W hWm).1, (hW W hWm).2⟩
  set h := ray (f3_0 ^ p0) (f3_1 ^ p1) c
  have hhS : h ∈ S := S.add_mem (S.pow_mem_of_mem hf30S p0 hp0)
    ((S.restrictScalars BaseField).smul_mem c (S.pow_mem_of_mem hf31S p1 hp1))
  have hM : March6 ⊥ S ([f0, f1, f2] ++ [h]) :=
    march6_join_bot hS h1S (by simpa using (Ideal.span_singleton_le_iff_mem _).mpr hhS) (by simp [hdimS])
      fun W hWm => by
        obtain ⟨hWmin, hWS⟩ := branch_mem.mp hWm; obtain ⟨hnot, hmin, _⟩ := hc W hWm
        have hdW : d6 W = 3 := by have := next_dim6 hWmin.isPrime hnot hmin; omega
        exact ⟨hWmin.isPrime, hS, hWS, by simpa using (Ideal.span_singleton_le_iff_mem _).mpr hhS,
          by simp [hdW, hdimS], fun J hJ hle hJS => by rw [le_antisymm hJS (hmin.2 ⟨hJ, by simpa using hle⟩ hJS)]⟩
  have hpay := hM.pay_of_length hbel (hfee c)
  rw [hM.compute, bot_sup_eq] at hpay
  refine hpay.trans ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not (branches (Ideal.ofList [f0, f1, f2]) S) flag3, add_comm]
  refine add_le_add (Finset.sum_le_sum fun W hWm => ?_) (Finset.sum_le_sum fun W hWm => ?_)
  · obtain ⟨hWU, hfl⟩ := Finset.mem_filter.mp hWm
    have hcw := (hc W hWU).2.2; rw [ite_eq_right hfl] at hcw
    calc cost6 ⊥ W [f0, f1, f2] * cycleWeight (cut W h) S
        ≤ cost6 ⊥ W [f0, f1, f2] * (p0 * cycleWeight (cut W f3_0) S) := Nat.mul_le_mul_left _ hcw
      _ = p0 * (cost6 ⊥ W [f0, f1, f2] * cycleWeight (cut W f3_0) S) := by ring
  · obtain ⟨hWU, hfl⟩ := Finset.mem_filter.mp hWm
    have hcw := (hc W hWU).2.2; rw [ite_eq_left hfl] at hcw
    calc cost6 ⊥ W [f0, f1, f2] * cycleWeight (cut W h) S
        ≤ cost6 ⊥ W [f0, f1, f2] * (p1 * cycleWeight (cut W f3_1) S) := Nat.mul_le_mul_left _ hcw
      _ = p1 * (cost6 ⊥ W [f0, f1, f2] * cycleWeight (cut W f3_1) S) := by ring

/-- **2-Branch Power-Ray Collapse at `d6 = 1`:**
Reverse quantifier order (`k` fixed first, then `h`), using `interchange6` on Branch 0. -/
theorem ray_collapse6_dim1 {C : Ideal Poly6} {f0 f1 f2 f3_0 f3_1 f4_0 f4_1 : Poly6} {p0 p1 : ℕ}
    (hC : C.IsPrime) (hdimC : d6 C = 1) (hbel : BelowPoint6 C) (hp0 : 0 < p0) (hp1 : 0 < p1)
    (flag3 flag4 : Ideal Poly6 → Prop)
    (h1C : Ideal.ofList [f0, f1, f2] ≤ C) (hf30C : f3_0 ∈ C) (hf31C : f3_1 ∈ C)
    (hf40C : f4_0 ∈ C) (hf41C : f4_1 ∈ C)
    (hW : ∀ W ∈ branches (Ideal.ofList [f0, f1, f2]) C,
      (flag3 W → f3_0 ∈ W ∧ f3_1 ∉ W) ∧ (¬ flag3 W → f3_0 ∉ W))
    (hS : ∀ W ∈ branches (Ideal.ofList [f0, f1, f2]) C,
      ∀ S ∈ branches (cut W (if flag3 W then f3_1 else f3_0)) C,
        (flag4 S → f4_0 ∈ S ∧ f4_1 ∉ S ∧ (cut S f4_1).IsMinimalPrime C) ∧
        (¬ flag4 S → f4_0 ∉ S ∧ (cut S f4_0).IsMinimalPrime C))
    {W5 : ℕ} (hfee : ∀ c d : BaseField, (W5 : ℕ∞) ≤
      localLength (Ideal.ofList [f0, f1, f2, ray (f3_0 ^ p0) (f3_1 ^ p1) c, ray f4_0 f4_1 d]) C hC) :
    let g4 := fun S => if flag4 S then f4_1 else f4_0
    W5 ≤ p0 * (∑ W ∈ (branches (Ideal.ofList [f0, f1, f2]) C).filter (fun W => ¬ flag3 W),
        cost6 ⊥ W [f0, f1, f2] * ∑ S ∈ branches (cut W f3_0) C, cycleWeight (cut W f3_0) S * cycleWeight (cut S (g4 S)) C) +
      p1 * (∑ W ∈ (branches (Ideal.ofList [f0, f1, f2]) C).filter flag3,
        cost6 ⊥ W [f0, f1, f2] * ∑ S ∈ branches (cut W f3_1) C, cycleWeight (cut W f3_1) S * cycleWeight (cut S (g4 S)) C) := by
  have := hC
  let U3 := branches (Ideal.ofList [f0, f1, f2]) C
  let U2 := U3.biUnion fun W => branches (cut W (if flag3 W then f3_1 else f3_0)) C
  obtain ⟨d, _, hkS⟩ := exists_ray_step6 hC U2 flag4 Nat.one_pos Nat.one_pos hf40C hf41C fun S hSm => by
    obtain ⟨W, hWU, hSW⟩ := Finset.mem_biUnion.mp hSm
    exact ⟨(branch_mem.mp hSW).1.isPrime, (hS W hWU S hSW).1, (hS W hWU S hSW).2⟩
  set k := ray f4_0 f4_1 d
  have hk_eq : ray (f4_0 ^ 1) (f4_1 ^ 1) d = k := by simp [k, ray]
  have hkS' : ∀ S ∈ U2, k ∉ S ∧ (cut S k).IsMinimalPrime C ∧
      cycleWeight (cut S k) C ≤ cycleWeight (cut S (if flag4 S then f4_1 else f4_0)) C := fun S hSm => by
    have h1 := hkS S hSm; rw [hk_eq, one_mul, one_mul] at h1
    refine ⟨h1.1, h1.2.1, ?_⟩; split_ifs at h1 ⊢ <;> exact h1.2.2
  have hkC : k ∈ C := C.add_mem hf40C ((C.restrictScalars BaseField).smul_mem d hf41C)
  have hM_f30_k : ∀ W ∈ U3.filter (fun W => ¬ flag3 W), March6 W C [f3_0, k] := fun W hWm => by
    obtain ⟨hWU, hfl⟩ := Finset.mem_filter.mp hWm
    obtain ⟨hWmin, hWC⟩ := branch_mem.mp hWU
    have hf30n := (hW W hWU).2 hfl
    obtain ⟨S0, hS0min, hS0C⟩ := Ideal.exists_minimalPrimes_le (cut_le.mpr ⟨hWC, hf30C⟩)
    have hS0U : S0 ∈ U2 := Finset.mem_biUnion.mpr ⟨W, hWU, by simpa [ite_eq_right hfl] using branch_mem.mpr ⟨hS0min, hS0C⟩⟩
    have hdS0 : d6 S0 = 2 := by have := next_dim6 hS0min.isPrime (hkS' S0 hS0U).1 (hkS' S0 hS0U).2.1; omega
    have hdW : d6 W = 3 := by have := next_dim6 hWmin.isPrime hf30n hS0min; omega
    refine ⟨hWmin.isPrime, hC, hWC, ?_, by simp [hdW, hdimC], fun J hJ hle hJC => ?_⟩
    · simp only [Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq]
      exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hf30C) ((Ideal.span_singleton_le_iff_mem _).mpr hkC)
    · have := hJ; simp only [Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq] at hle
      obtain ⟨S, hSmin, hSJ⟩ := Ideal.exists_minimalPrimes_le (show cut W f3_0 ≤ J from
        sup_le (le_sup_left.trans hle) (le_sup_left.trans (le_sup_right.trans hle)))
      have hSU : S ∈ U2 := Finset.mem_biUnion.mpr ⟨W, hWU, by simpa [ite_eq_right hfl] using branch_mem.mpr ⟨hSmin, hSJ.trans hJC⟩⟩
      rw [le_antisymm hJC ((hkS' S hSU).2.1.2 ⟨hJ, sup_le hSJ (le_sup_right.trans (le_sup_right.trans hle))⟩ hJC)]
  let U2' := (U3.filter (fun W => ¬ flag3 W)).biUnion fun W => branches (cut W k) C
  obtain ⟨c, hc0, hc⟩ := exists_ray_step6 hC U2' (fun _ => False) hp0 hp1 hf30C hf31C fun S' hS'm => by
    obtain ⟨W, hWm, hS'W⟩ := Finset.mem_biUnion.mp hS'm
    have hMkf := march6_perm (hM_f30_k W hWm) (List.Perm.swap k f3_0 [])
    exact ⟨(branch_mem.mp hS'W).1.isPrime, fun hf => hf.elim, fun _ => ⟨(hMkf.down hS'W).off, (hMkf.down hS'W).single⟩⟩
  set h := ray (f3_0 ^ p0) (f3_1 ^ p1) c
  have hhC : h ∈ C := C.add_mem (C.pow_mem_of_mem hf30C p0 hp0)
    ((C.restrictScalars BaseField).smul_mem c (C.pow_mem_of_mem hf31C p1 hp1))
  have hM_hk : ∀ W ∈ U3, March6 W C [h, k] ∧ cost6 W C [h, k] ≤
      if flag3 W then
        p1 * ∑ S ∈ branches (cut W f3_1) C, cycleWeight (cut W f3_1) S * cycleWeight (cut S (if flag4 S then f4_1 else f4_0)) C
      else
        p0 * ∑ S ∈ branches (cut W f3_0) C, cycleWeight (cut W f3_0) S * cycleWeight (cut S (if flag4 S then f4_1 else f4_0)) C := fun W hWU => by
    obtain ⟨hWmin, hWC⟩ := branch_mem.mp hWU
    by_cases hfl : flag3 W
    · obtain ⟨hf30W, hf31n⟩ := (hW W hWU).1 hfl
      have hcut_eq : cut W h = cut W (f3_1 ^ p1) := cut_ray_of_mem6 (b := f3_1 ^ p1) (W.pow_mem_of_mem hf30W p0 hp0) hc0
      have hbr_eq : branches (cut W h) C = branches (cut W f3_1) C := by
        rw [hcut_eq]; ext S; rw [branch_mem, branch_mem]
        exact ⟨fun ⟨hSmin, hSC⟩ => ⟨⟨⟨hSmin.isPrime, sup_le (le_sup_left.trans hSmin.le)
          ((Ideal.span_singleton_le_iff_mem _).mpr (hSmin.isPrime.mem_of_pow_mem p1 (hSmin.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))))⟩,
          fun Q hQ hQS => hSmin.2 ⟨hQ.1, sup_le (le_sup_left.trans hQ.2)
            ((Ideal.span_singleton_le_iff_mem _).mpr (Q.pow_mem_of_mem (hQ.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))) p1 hp1))⟩ hQS⟩, hSC⟩,
          fun ⟨hSmin, hSC⟩ => ⟨(cycleWeight_cut_pow6 hWmin.isPrime hf31n hp1 hSmin).1, hSC⟩⟩
      obtain ⟨S0, hS0min, hS0C⟩ := Ideal.exists_minimalPrimes_le (cut_le.mpr ⟨hWC, hf31C⟩)
      have hS0U : S0 ∈ U2 := Finset.mem_biUnion.mpr ⟨W, hWU, by simpa [ite_eq_left hfl] using branch_mem.mpr ⟨hS0min, hS0C⟩⟩
      have hdW : d6 W = 3 := by
        have := next_dim6 hS0min.isPrime (hkS' S0 hS0U).1 (hkS' S0 hS0U).2.1
        have := next_dim6 hWmin.isPrime hf31n hS0min; omega
      have hM1 : March6 W C [h, k] := by
        refine ⟨hWmin.isPrime, hC, hWC, ?_, by simp [hdW, hdimC], fun J hJ hle hJC => ?_⟩
        · simp only [Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq]
          exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hhC) ((Ideal.span_singleton_le_iff_mem _).mpr hkC)
        · have := hJ; simp only [Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq] at hle
          obtain ⟨S, hSmin, hSJ⟩ := Ideal.exists_minimalPrimes_le (show cut W h ≤ J from
            sup_le (le_sup_left.trans hle) (le_sup_left.trans (le_sup_right.trans hle)))
          have hS1 : S ∈ branches (cut W f3_1) C := hbr_eq ▸ branch_mem.mpr ⟨hSmin, hSJ.trans hJC⟩
          have hSU : S ∈ U2 := Finset.mem_biUnion.mpr ⟨W, hWU, by simpa [ite_eq_left hfl] using hS1⟩
          rw [le_antisymm hJC ((hkS' S hSU).2.1.2 ⟨hJ, sup_le hSJ (le_sup_right.trans (le_sup_right.trans hle))⟩ hJC)]
      refine ⟨hM1, ?_⟩
      rw [ite_eq_left hfl, cost6, hbr_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun S hS1 => ?_
      have hSU : S ∈ U2 := Finset.mem_biUnion.mpr ⟨W, hWU, by simpa [ite_eq_left hfl] using hS1⟩
      have hcw_h : cycleWeight (cut W h) S = p1 * cycleWeight (cut W f3_1) S := by
        rw [hcut_eq]; exact (cycleWeight_cut_pow6 hWmin.isPrime hf31n hp1 (branch_mem.mp hS1).1).2
      have hbrC : branches (cut S k) C = {C} := by
        ext Q; rw [branch_mem, Finset.mem_singleton]
        exact ⟨fun ⟨hQ, hQC⟩ => le_antisymm hQC ((hkS' S hSU).2.1.2 ⟨hQ.isPrime, hQ.le⟩ hQC),
          fun hQ => by subst hQ; exact ⟨(hkS' S hSU).2.1, le_rfl⟩⟩
      simp only [cost6, hbrC, Finset.sum_singleton, ite_true, mul_one, hcw_h]
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hkS' S hSU).2.2)
    · have hWm : W ∈ U3.filter (fun W => ¬ flag3 W) := Finset.mem_filter.mpr ⟨hWU, hfl⟩
      have hMf := hM_f30_k W hWm
      have hMkf := march6_perm hMf (List.Perm.swap k f3_0 [])
      have hMkh : March6 W C [k, h] := by
        refine ⟨hWmin.isPrime, hC, hWC, ?_, hMkf.rank, fun J hJ hle hJC => ?_⟩
        · simp only [Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq]
          exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hkC) ((Ideal.span_singleton_le_iff_mem _).mpr hhC)
        · have := hJ; simp only [Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq] at hle
          obtain ⟨S', hS'min, hS'J⟩ := Ideal.exists_minimalPrimes_le (show cut W k ≤ J from
            sup_le (le_sup_left.trans hle) (le_sup_left.trans (le_sup_right.trans hle)))
          have hS'U : S' ∈ U2' := Finset.mem_biUnion.mpr ⟨W, hWm, branch_mem.mpr ⟨hS'min, hS'J.trans hJC⟩⟩
          rw [le_antisymm hJC ((hc S' hS'U).2.1.2 ⟨hJ, sup_le hS'J (le_sup_right.trans (le_sup_right.trans hle))⟩ hJC)]
      have hMhk := march6_perm hMkh (List.Perm.swap h k [])
      refine ⟨hMhk, ?_⟩
      rw [ite_eq_right hfl, interchange6 hMhk]
      have hle1 : cost6 W C [k, h] ≤ p0 * cost6 W C [k, f3_0] := by
        simp only [cost6, Finset.mul_sum]
        refine Finset.sum_le_sum fun S' hS' => ?_
        have hS'U : S' ∈ U2' := Finset.mem_biUnion.mpr ⟨W, hWm, hS'⟩
        have hbrh : branches (cut S' h) C = {C} := by
          ext Q; rw [branch_mem, Finset.mem_singleton]
          exact ⟨fun ⟨hQ, hQC⟩ => le_antisymm hQC ((hc S' hS'U).2.1.2 ⟨hQ.isPrime, hQ.le⟩ hQC),
            fun hQ => by subst hQ; exact ⟨(hc S' hS'U).2.1, le_rfl⟩⟩
        have hbrf : branches (cut S' f3_0) C = {C} := by
          ext Q; rw [branch_mem, Finset.mem_singleton]
          exact ⟨fun ⟨hQ, hQC⟩ => le_antisymm hQC ((hMkf.down hS').single.2 ⟨hQ.isPrime, hQ.le⟩ hQC),
            fun hQ => by subst hQ; exact ⟨(hMkf.down hS').single, le_rfl⟩⟩
        simp only [hbrh, hbrf, Finset.sum_singleton, ite_true, mul_one]
        have hcw := (hc S' hS'U).2.2; simp only [ite_false] at hcw
        calc cycleWeight (cut W k) S' * cycleWeight (cut S' h) C
            ≤ cycleWeight (cut W k) S' * (p0 * cycleWeight (cut S' f3_0) C) := Nat.mul_le_mul_left _ hcw
          _ = p0 * (cycleWeight (cut W k) S' * cycleWeight (cut S' f3_0) C) := by ring
      refine hle1.trans ?_
      rw [interchange6 hMkf]
      refine Nat.mul_le_mul_left p0 ?_
      simp only [cost6]
      refine Finset.sum_le_sum fun S hS0 => ?_
      have hSU : S ∈ U2 := Finset.mem_biUnion.mpr ⟨W, hWU, by simpa [ite_eq_right hfl] using hS0⟩
      have hbrC : branches (cut S k) C = {C} := by
        ext Q; rw [branch_mem, Finset.mem_singleton]
        exact ⟨fun ⟨hQ, hQC⟩ => le_antisymm hQC ((hkS' S hSU).2.1.2 ⟨hQ.isPrime, hQ.le⟩ hQC),
          fun hQ => by subst hQ; exact ⟨(hkS' S hSU).2.1, le_rfl⟩⟩
      simp only [hbrC, Finset.sum_singleton, ite_true, mul_one]
      exact Nat.mul_le_mul_left _ (hkS' S hSU).2.2
  have hM : March6 ⊥ C ([f0, f1, f2] ++ [h, k]) :=
    march6_join_bot hC h1C
      (by simp only [Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq]
          exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hhC) ((Ideal.span_singleton_le_iff_mem _).mpr hkC))
      (by simp [hdimC]) (fun W hWm => (hM_hk W hWm).1)
  have hpay := hM.pay_of_length hbel (hfee c d)
  rw [cost6_append hM, bot_sup_eq] at hpay
  refine hpay.trans ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not U3 flag3, add_comm]
  refine add_le_add (Finset.sum_le_sum fun W hWm => ?_) (Finset.sum_le_sum fun W hWm => ?_)
  · obtain ⟨hWU, hfl⟩ := Finset.mem_filter.mp hWm
    have hb := (hM_hk W hWU).2; rw [ite_eq_right hfl] at hb
    calc cost6 ⊥ W [f0, f1, f2] * cost6 W C [h, k]
        ≤ cost6 ⊥ W [f0, f1, f2] * (p0 * _) := Nat.mul_le_mul_left _ hb
      _ = p0 * (cost6 ⊥ W [f0, f1, f2] * _) := by ring
  · obtain ⟨hWU, hfl⟩ := Finset.mem_filter.mp hWm
    have hb := (hM_hk W hWU).2; rw [ite_eq_left hfl] at hb
    calc cost6 ⊥ W [f0, f1, f2] * cost6 W C [h, k]
        ≤ cost6 ⊥ W [f0, f1, f2] * (p1 * _) := Nat.mul_le_mul_left _ hb
      _ = p1 * (cost6 ⊥ W [f0, f1, f2] * _) := by ring

/-- **2-Branch Power-Ray Collapse at `d6 = 0` (`mark6`):**
Reverse quantifier order (`m` fixed first, then `k`, then `h`), using `march6_cost_invariant`! -/
theorem ray_collapse6_dim0 {M_p : Ideal Poly6} {f0 f1 f2 f3_0 f3_1 f4_0 f4_1 f5_0 f5_1 : Poly6} {p0 p1 : ℕ}
    (hMp : M_p.IsPrime) (hdimM : d6 M_p = 0) (hbel : BelowPoint6 M_p) (hp0 : 0 < p0) (hp1 : 0 < p1)
    (flag3 flag4 flag5 : Ideal Poly6 → Prop)
    (h1M : Ideal.ofList [f0, f1, f2] ≤ M_p)
    (hf30M : f3_0 ∈ M_p) (hf31M : f3_1 ∈ M_p) (hf40M : f4_0 ∈ M_p) (hf41M : f4_1 ∈ M_p)
    (hf50M : f5_0 ∈ M_p) (hf51M : f5_1 ∈ M_p)
    (hW : ∀ W ∈ branches (Ideal.ofList [f0, f1, f2]) M_p,
      (flag3 W → f3_0 ∈ W ∧ f3_1 ∉ W) ∧ (¬ flag3 W → f3_0 ∉ W))
    (hS : ∀ W ∈ branches (Ideal.ofList [f0, f1, f2]) M_p,
      ∀ S ∈ branches (cut W (if flag3 W then f3_1 else f3_0)) M_p,
        (flag4 S → f4_0 ∈ S ∧ f4_1 ∉ S) ∧ (¬ flag4 S → f4_0 ∉ S))
    (hC : ∀ W ∈ branches (Ideal.ofList [f0, f1, f2]) M_p,
      ∀ S ∈ branches (cut W (if flag3 W then f3_1 else f3_0)) M_p,
        ∀ C ∈ branches (cut S (if flag4 S then f4_1 else f4_0)) M_p,
          (flag5 C → f5_0 ∈ C ∧ f5_1 ∉ C ∧ (cut C f5_1).IsMinimalPrime M_p) ∧
          (¬ flag5 C → f5_0 ∉ C ∧ (cut C f5_0).IsMinimalPrime M_p))
    {W6 : ℕ} (hfee : ∀ c d u : BaseField, (W6 : ℕ∞) ≤
      localLength (Ideal.ofList [f0, f1, f2, ray (f3_0 ^ p0) (f3_1 ^ p1) c, ray f4_0 f4_1 d, ray f5_0 f5_1 u]) M_p hMp) :
    let g4 := fun S => if flag4 S then f4_1 else f4_0
    let g5 := fun C => if flag5 C then f5_1 else f5_0
    W6 ≤ p0 * (∑ W ∈ (branches (Ideal.ofList [f0, f1, f2]) M_p).filter (fun W => ¬ flag3 W),
        cost6 ⊥ W [f0, f1, f2] * ∑ S ∈ branches (cut W f3_0) M_p, cycleWeight (cut W f3_0) S *
          ∑ C ∈ branches (cut S (g4 S)) M_p, cycleWeight (cut S (g4 S)) C * cycleWeight (cut C (g5 C)) M_p) +
      p1 * (∑ W ∈ (branches (Ideal.ofList [f0, f1, f2]) M_p).filter flag3,
        cost6 ⊥ W [f0, f1, f2] * ∑ S ∈ branches (cut W f3_1) M_p, cycleWeight (cut W f3_1) S *
          ∑ C ∈ branches (cut S (g4 S)) M_p, cycleWeight (cut S (g4 S)) C * cycleWeight (cut C (g5 C)) M_p) := by
  have := hMp
  let U3 := branches (Ideal.ofList [f0, f1, f2]) M_p
  let U2 := U3.biUnion fun W => branches (cut W (if flag3 W then f3_1 else f3_0)) M_p
  let U1 := U2.biUnion fun S => branches (cut S (if flag4 S then f4_1 else f4_0)) M_p
  -- Step 1: pick `u` (`m := ray f5_0 f5_1 u`) over all `C ∈ U1`
  obtain ⟨u, _, hmC⟩ := exists_ray_step6 hMp U1 flag5 Nat.one_pos Nat.one_pos hf50M hf51M fun C hCm => by
    obtain ⟨S, hSU, hCS⟩ := Finset.mem_biUnion.mp hCm
    obtain ⟨W, hWU, hSW⟩ := Finset.mem_biUnion.mp hSU
    exact ⟨(branch_mem.mp hCS).1.isPrime, (hC W hWU S hSW C hCS).1, (hC W hWU S hSW C hCS).2⟩
  set m := ray f5_0 f5_1 u
  have hm_eq : ray (f5_0 ^ 1) (f5_1 ^ 1) u = m := by simp [m, ray]
  have hmC' : ∀ C ∈ U1, m ∉ C ∧ (cut C m).IsMinimalPrime M_p ∧
      cycleWeight (cut C m) M_p ≤ cycleWeight (cut C (if flag5 C then f5_1 else f5_0)) M_p := fun C hCm => by
    have h1 := hmC C hCm; rw [hm_eq, one_mul, one_mul] at h1
    refine ⟨h1.1, h1.2.1, ?_⟩; split_ifs at h1 ⊢ <;> exact h1.2.2
  have hmM : m ∈ M_p := M_p.add_mem hf50M ((M_p.restrictScalars BaseField).smul_mem u hf51M)
  -- Step 2: `March6 S M_p [f4_0, m]` for `S ∈ U2` with `¬ flag4 S`, then pick `d ≠ 0` (`k := ray f4_0 f4_1 d`)
  have hM_f40_m : ∀ S ∈ U2.filter (fun S => ¬ flag4 S), March6 S M_p [f4_0, m] := fun S hSm => by
    obtain ⟨hSU, hfl⟩ := Finset.mem_filter.mp hSm
    obtain ⟨W, hWU, hSW⟩ := Finset.mem_biUnion.mp hSU
    obtain ⟨hSmin, hSM⟩ := branch_mem.mp hSW
    have hf40n := (hS W hWU S hSW).2 hfl
    obtain ⟨C0, hC0min, hC0M⟩ := Ideal.exists_minimalPrimes_le (cut_le.mpr ⟨hSM, hf40M⟩)
    have hC0U : C0 ∈ U1 := Finset.mem_biUnion.mpr ⟨S, hSU, by simpa [ite_eq_right hfl] using branch_mem.mpr ⟨hC0min, hC0M⟩⟩
    have hdC0 : d6 C0 = 1 := by have := next_dim6 hC0min.isPrime (hmC' C0 hC0U).1 (hmC' C0 hC0U).2.1; omega
    have hdS : d6 S = 2 := by have := next_dim6 hSmin.isPrime hf40n hC0min; omega
    refine ⟨hSmin.isPrime, hMp, hSM, ?_, by simp [hdS, hdimM], fun J hJ hle hJM => ?_⟩
    · simp only [Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq]
      exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hf40M) ((Ideal.span_singleton_le_iff_mem _).mpr hmM)
    · have := hJ; simp only [Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq] at hle
      obtain ⟨C, hCmin, hCJ⟩ := Ideal.exists_minimalPrimes_le (show cut S f4_0 ≤ J from
        sup_le (le_sup_left.trans hle) (le_sup_left.trans (le_sup_right.trans hle)))
      have hCU : C ∈ U1 := Finset.mem_biUnion.mpr ⟨S, hSU, by simpa [ite_eq_right hfl] using branch_mem.mpr ⟨hCmin, hCJ.trans hJM⟩⟩
      rw [le_antisymm hJM ((hmC' C hCU).2.1.2 ⟨hJ, sup_le hCJ (le_sup_right.trans (le_sup_right.trans hle))⟩ hJM)]
  let U1_k := (U2.filter (fun S => ¬ flag4 S)).biUnion fun S => branches (cut S m) M_p
  obtain ⟨d, hd0, hd⟩ := exists_ray_step6 hMp U1_k (fun _ => False) Nat.one_pos Nat.one_pos hf40M hf41M fun C' hC'm => by
    obtain ⟨S, hSm, hC'S⟩ := Finset.mem_biUnion.mp hC'm
    have hMmf := march6_perm (hM_f40_m S hSm) (List.Perm.swap m f4_0 [])
    exact ⟨(branch_mem.mp hC'S).1.isPrime, fun hf => hf.elim, fun _ => ⟨(hMmf.down hC'S).off, (hMmf.down hC'S).single⟩⟩
  set k := ray f4_0 f4_1 d
  have hk_eq : ray (f4_0 ^ 1) (f4_1 ^ 1) d = k := by simp [k, ray]
  have hd' : ∀ C' ∈ U1_k, k ∉ C' ∧ (cut C' k).IsMinimalPrime M_p ∧
      cycleWeight (cut C' k) M_p ≤ cycleWeight (cut C' f4_0) M_p := fun C' hC'm => by
    have h1 := hd C' hC'm; rw [hk_eq, ite_false, one_mul] at h1; exact h1
  have hkM : k ∈ M_p := M_p.add_mem hf40M ((M_p.restrictScalars BaseField).smul_mem d hf41M)
  have hM_km : ∀ S ∈ U2, March6 S M_p [k, m] ∧ cost6 S M_p [k, m] ≤
      ∑ C ∈ branches (cut S (if flag4 S then f4_1 else f4_0)) M_p,
        cycleWeight (cut S (if flag4 S then f4_1 else f4_0)) C * cycleWeight (cut C (if flag5 C then f5_1 else f5_0)) M_p := fun S hSU => by
    obtain ⟨W, hWU, hSW⟩ := Finset.mem_biUnion.mp hSU
    obtain ⟨hSmin, hSM⟩ := branch_mem.mp hSW
    by_cases hfl : flag4 S
    · obtain ⟨hf40S, hf41n⟩ := (hS W hWU S hSW).1 hfl
      have hcut_eq : cut S k = cut S f4_1 := cut_ray_of_mem6 hf40S hd0
      obtain ⟨C0, hC0min, hC0M⟩ := Ideal.exists_minimalPrimes_le (cut_le.mpr ⟨hSM, hf41M⟩)
      have hC0U : C0 ∈ U1 := Finset.mem_biUnion.mpr ⟨S, hSU, by simpa [ite_eq_left hfl] using branch_mem.mpr ⟨hC0min, hC0M⟩⟩
      have hdS : d6 S = 2 := by
        have := next_dim6 hC0min.isPrime (hmC' C0 hC0U).1 (hmC' C0 hC0U).2.1
        have := next_dim6 hSmin.isPrime hf41n hC0min; omega
      have hM1 : March6 S M_p [k, m] := by
        refine ⟨hSmin.isPrime, hMp, hSM, ?_, by simp [hdS, hdimM], fun J hJ hle hJM => ?_⟩
        · simp only [Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq]
          exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hkM) ((Ideal.span_singleton_le_iff_mem _).mpr hmM)
        · have := hJ; simp only [Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq] at hle
          obtain ⟨C, hCmin, hCJ⟩ := Ideal.exists_minimalPrimes_le (show cut S k ≤ J from
            sup_le (le_sup_left.trans hle) (le_sup_left.trans (le_sup_right.trans hle)))
          have hC1 : C ∈ branches (cut S f4_1) M_p := by rw [← hcut_eq]; exact branch_mem.mpr ⟨hCmin, hCJ.trans hJM⟩
          have hCU : C ∈ U1 := Finset.mem_biUnion.mpr ⟨S, hSU, by simpa [ite_eq_left hfl] using hC1⟩
          rw [le_antisymm hJM ((hmC' C hCU).2.1.2 ⟨hJ, sup_le hCJ (le_sup_right.trans (le_sup_right.trans hle))⟩ hJM)]
      refine ⟨hM1, ?_⟩
      rw [ite_eq_left hfl, cost6, hcut_eq]
      refine Finset.sum_le_sum fun C hC1 => ?_
      have hCU : C ∈ U1 := Finset.mem_biUnion.mpr ⟨S, hSU, by simpa [ite_eq_left hfl] using hC1⟩
      have hbrM : branches (cut C m) M_p = {M_p} := by
        ext Q; rw [branch_mem, Finset.mem_singleton]
        exact ⟨fun ⟨hQ, hQM⟩ => le_antisymm hQM ((hmC' C hCU).2.1.2 ⟨hQ.isPrime, hQ.le⟩ hQM),
          fun hQ => by subst hQ; exact ⟨(hmC' C hCU).2.1, le_rfl⟩⟩
      simp only [cost6, hbrM, Finset.sum_singleton, ite_true, mul_one]
      exact Nat.mul_le_mul_left _ (hmC' C hCU).2.2
    · have hSm : S ∈ U2.filter (fun S => ¬ flag4 S) := Finset.mem_filter.mpr ⟨hSU, hfl⟩
      have hMf := hM_f40_m S hSm
      have hMmf := march6_perm hMf (List.Perm.swap m f4_0 [])
      have hMmk : March6 S M_p [m, k] := by
        refine ⟨hSmin.isPrime, hMp, hSM, ?_, hMmf.rank, fun J hJ hle hJM => ?_⟩
        · simp only [Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq]
          exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hmM) ((Ideal.span_singleton_le_iff_mem _).mpr hkM)
        · have := hJ; simp only [Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq] at hle
          obtain ⟨C', hC'min, hC'J⟩ := Ideal.exists_minimalPrimes_le (show cut S m ≤ J from
            sup_le (le_sup_left.trans hle) (le_sup_left.trans (le_sup_right.trans hle)))
          have hC'U : C' ∈ U1_k := Finset.mem_biUnion.mpr ⟨S, hSm, branch_mem.mpr ⟨hC'min, hC'J.trans hJM⟩⟩
          rw [le_antisymm hJM ((hd' C' hC'U).2.1.2 ⟨hJ, sup_le hC'J (le_sup_right.trans (le_sup_right.trans hle))⟩ hJM)]
      have hMkm := march6_perm hMmk (List.Perm.swap k m [])
      refine ⟨hMkm, ?_⟩
      rw [ite_eq_right hfl, interchange6 hMkm]
      have hle1 : cost6 S M_p [m, k] ≤ cost6 S M_p [m, f4_0] := by
        simp only [cost6]
        refine Finset.sum_le_sum fun C' hC' => ?_
        have hC'U : C' ∈ U1_k := Finset.mem_biUnion.mpr ⟨S, hSm, hC'⟩
        have hbrk : branches (cut C' k) M_p = {M_p} := by
          ext Q; rw [branch_mem, Finset.mem_singleton]
          exact ⟨fun ⟨hQ, hQM⟩ => le_antisymm hQM ((hd' C' hC'U).2.1.2 ⟨hQ.isPrime, hQ.le⟩ hQM),
            fun hQ => by subst hQ; exact ⟨(hd' C' hC'U).2.1, le_rfl⟩⟩
        have hbrf : branches (cut C' f4_0) M_p = {M_p} := by
          ext Q; rw [branch_mem, Finset.mem_singleton]
          exact ⟨fun ⟨hQ, hQM⟩ => le_antisymm hQM ((hMmf.down hC').single.2 ⟨hQ.isPrime, hQ.le⟩ hQM),
            fun hQ => by subst hQ; exact ⟨(hMmf.down hC').single, le_rfl⟩⟩
        simp only [hbrk, hbrf, Finset.sum_singleton, ite_true, mul_one]
        exact Nat.mul_le_mul_left _ (hd' C' hC'U).2.2
      refine hle1.trans ?_
      rw [interchange6 hMmf]; simp only [cost6]
      refine Finset.sum_le_sum fun C hC0 => ?_
      have hCU : C ∈ U1 := Finset.mem_biUnion.mpr ⟨S, hSU, by simpa [ite_eq_right hfl] using hC0⟩
      have hbrM : branches (cut C m) M_p = {M_p} := by
        ext Q; rw [branch_mem, Finset.mem_singleton]
        exact ⟨fun ⟨hQ, hQM⟩ => le_antisymm hQM ((hmC' C hCU).2.1.2 ⟨hQ.isPrime, hQ.le⟩ hQM),
          fun hQ => by subst hQ; exact ⟨(hmC' C hCU).2.1, le_rfl⟩⟩
      simp only [hbrM, Finset.sum_singleton, ite_true, mul_one]
      exact Nat.mul_le_mul_left _ (hmC' C hCU).2.2
  -- Step 3: `March6 W M_p [f3_0, k, m]` for `W ∈ U3` with `¬ flag3 W`, permute to `[k, m, f3_0]`, pick `c ≠ 0`
  have hperm_rot : ∀ a b c : Poly6, [a, b, c].Perm [b, c, a] := fun a b c =>
    (List.Perm.swap b a [c]).trans (List.Perm.cons b (List.Perm.swap c a []))
  have hM_f30_km : ∀ W ∈ U3.filter (fun W => ¬ flag3 W), March6 W M_p [f3_0, k, m] := fun W hWm => by
    obtain ⟨hWU, hfl⟩ := Finset.mem_filter.mp hWm
    obtain ⟨hWmin, hWM⟩ := branch_mem.mp hWU
    have hf30n := (hW W hWU).2 hfl
    obtain ⟨S0, hS0min, hS0M⟩ := Ideal.exists_minimalPrimes_le (cut_le.mpr ⟨hWM, hf30M⟩)
    have hS0U : S0 ∈ U2 := Finset.mem_biUnion.mpr ⟨W, hWU, by simpa [ite_eq_right hfl] using branch_mem.mpr ⟨hS0min, hS0M⟩⟩
    have hdS0 : d6 S0 = 2 := by have := (hM_km S0 hS0U).1.rank; simp [hdimM] at this; exact this
    have hdW : d6 W = 3 := by have := next_dim6 hWmin.isPrime hf30n hS0min; omega
    refine ⟨hWmin.isPrime, hMp, hWM, ?_, by simp [hdW, hdimM], fun J hJ hle hJM => ?_⟩
    · simp only [Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq]
      exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hf30M)
        (sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hkM) ((Ideal.span_singleton_le_iff_mem _).mpr hmM))
    · have := hJ; simp only [Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq] at hle
      obtain ⟨S, hSmin, hSJ⟩ := Ideal.exists_minimalPrimes_le (show cut W f3_0 ≤ J from
        sup_le (le_sup_left.trans hle) (le_sup_left.trans (le_sup_right.trans hle)))
      have hSU : S ∈ U2 := Finset.mem_biUnion.mpr ⟨W, hWU, by simpa [ite_eq_right hfl] using branch_mem.mpr ⟨hSmin, hSJ.trans hJM⟩⟩
      exact (hM_km S hSU).1.final J hJ (by simp only [Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq]; exact sup_le hSJ (le_sup_right.trans (le_sup_right.trans hle))) hJM
  let U1_h := (U3.filter (fun W => ¬ flag3 W)).biUnion fun W => branches (W ⊔ Ideal.ofList [k, m]) M_p
  obtain ⟨c, hc0, hc⟩ := exists_ray_step6 hMp U1_h (fun _ => False) hp0 hp1 hf30M hf31M fun C' hC'm => by
    obtain ⟨W, hWm, hC'W⟩ := Finset.mem_biUnion.mp hC'm
    have hMrot := march6_perm (hM_f30_km W hWm) (hperm_rot f3_0 k m)
    have hMrot_app : March6 W M_p ([k, m] ++ [f3_0]) := hMrot
    have hspl := hMrot_app.split hC'W
    exact ⟨(branch_mem.mp hC'W).1.isPrime, fun hf => hf.elim, fun _ => ⟨hspl.2.off, hspl.2.single⟩⟩
  set h := ray (f3_0 ^ p0) (f3_1 ^ p1) c
  have hhM : h ∈ M_p := M_p.add_mem (M_p.pow_mem_of_mem hf30M p0 hp0)
    ((M_p.restrictScalars BaseField).smul_mem c (M_p.pow_mem_of_mem hf31M p1 hp1))
  have hM_hkm : ∀ W ∈ U3, March6 W M_p [h, k, m] ∧ cost6 W M_p [h, k, m] ≤
      if flag3 W then
        p1 * ∑ S ∈ branches (cut W f3_1) M_p, cycleWeight (cut W f3_1) S *
          ∑ C ∈ branches (cut S (if flag4 S then f4_1 else f4_0)) M_p,
            cycleWeight (cut S (if flag4 S then f4_1 else f4_0)) C * cycleWeight (cut C (if flag5 C then f5_1 else f5_0)) M_p
      else
        p0 * ∑ S ∈ branches (cut W f3_0) M_p, cycleWeight (cut W f3_0) S *
          ∑ C ∈ branches (cut S (if flag4 S then f4_1 else f4_0)) M_p,
            cycleWeight (cut S (if flag4 S then f4_1 else f4_0)) C * cycleWeight (cut C (if flag5 C then f5_1 else f5_0)) M_p := fun W hWU => by
    obtain ⟨hWmin, hWM⟩ := branch_mem.mp hWU
    by_cases hfl : flag3 W
    · obtain ⟨hf30W, hf31n⟩ := (hW W hWU).1 hfl
      have hcut_eq : cut W h = cut W (f3_1 ^ p1) := cut_ray_of_mem6 (b := f3_1 ^ p1) (W.pow_mem_of_mem hf30W p0 hp0) hc0
      have hbr_eq : branches (cut W h) M_p = branches (cut W f3_1) M_p := by
        rw [hcut_eq]; ext S; rw [branch_mem, branch_mem]
        exact ⟨fun ⟨hSmin, hSM⟩ => ⟨⟨⟨hSmin.isPrime, sup_le (le_sup_left.trans hSmin.le)
          ((Ideal.span_singleton_le_iff_mem _).mpr (hSmin.isPrime.mem_of_pow_mem p1 (hSmin.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))))⟩,
          fun Q hQ hQS => hSmin.2 ⟨hQ.1, sup_le (le_sup_left.trans hQ.2)
            ((Ideal.span_singleton_le_iff_mem _).mpr (Q.pow_mem_of_mem (hQ.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))) p1 hp1))⟩ hQS⟩, hSM⟩,
          fun ⟨hSmin, hSM⟩ => ⟨(cycleWeight_cut_pow6 hWmin.isPrime hf31n hp1 hSmin).1, hSM⟩⟩
      obtain ⟨S0, hS0min, hS0M⟩ := Ideal.exists_minimalPrimes_le (cut_le.mpr ⟨hWM, hf31M⟩)
      have hS0U : S0 ∈ U2 := Finset.mem_biUnion.mpr ⟨W, hWU, by simpa [ite_eq_left hfl] using branch_mem.mpr ⟨hS0min, hS0M⟩⟩
      have hdW : d6 W = 3 := by
        have := (hM_km S0 hS0U).1.rank; simp [hdimM] at this
        have := next_dim6 hWmin.isPrime hf31n hS0min; omega
      have hM1 : March6 W M_p [h, k, m] := by
        refine ⟨hWmin.isPrime, hMp, hWM, ?_, by simp [hdW, hdimM], fun J hJ hle hJM => ?_⟩
        · simp only [Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq]
          exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hhM)
            (sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hkM) ((Ideal.span_singleton_le_iff_mem _).mpr hmM))
        · have := hJ; simp only [Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq] at hle
          obtain ⟨S, hSmin, hSJ⟩ := Ideal.exists_minimalPrimes_le (show cut W h ≤ J from
            sup_le (le_sup_left.trans hle) (le_sup_left.trans (le_sup_right.trans hle)))
          have hS1 : S ∈ branches (cut W f3_1) M_p := hbr_eq ▸ branch_mem.mpr ⟨hSmin, hSJ.trans hJM⟩
          have hSU : S ∈ U2 := Finset.mem_biUnion.mpr ⟨W, hWU, by simpa [ite_eq_left hfl] using hS1⟩
          exact (hM_km S hSU).1.final J hJ (by simp only [Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq]; exact sup_le hSJ (le_sup_right.trans (le_sup_right.trans hle))) hJM
      refine ⟨hM1, ?_⟩
      rw [ite_eq_left hfl, cost6, hbr_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun S hS1 => ?_
      have hSU : S ∈ U2 := Finset.mem_biUnion.mpr ⟨W, hWU, by simpa [ite_eq_left hfl] using hS1⟩
      have hcw_h : cycleWeight (cut W h) S = p1 * cycleWeight (cut W f3_1) S := by
        rw [hcut_eq]; exact (cycleWeight_cut_pow6 hWmin.isPrime hf31n hp1 (branch_mem.mp hS1).1).2
      rw [hcw_h, mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hM_km S hSU).2)
    · have hWm : W ∈ U3.filter (fun W => ¬ flag3 W) := Finset.mem_filter.mpr ⟨hWU, hfl⟩
      have hMf := hM_f30_km W hWm
      have hMrot := march6_perm hMf (hperm_rot f3_0 k m)
      have hMkmh : March6 W M_p ([k, m] ++ [h]) := by
        refine ⟨hWmin.isPrime, hMp, hWM, ?_, hMrot.rank, fun J hJ hle hJM => ?_⟩
        · rw [Ideal.ofList_append]
          exact sup_le (by simp only [Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq]; exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hkM) ((Ideal.span_singleton_le_iff_mem _).mpr hmM))
            (by simpa using (Ideal.span_singleton_le_iff_mem _).mpr hhM)
        · have := hJ; rw [Ideal.ofList_append, ← sup_assoc] at hle
          obtain ⟨C', hC'min, hC'J⟩ := Ideal.exists_minimalPrimes_le (le_sup_left.trans hle)
          have hC'U : C' ∈ U1_h := Finset.mem_biUnion.mpr ⟨W, hWm, branch_mem.mpr ⟨hC'min, hC'J.trans hJM⟩⟩
          rw [le_antisymm hJM ((hc C' hC'U).2.1.2 ⟨hJ, sup_le hC'J (by simpa using le_sup_right.trans hle)⟩ hJM)]
      have hMhkm : March6 W M_p [h, k, m] := march6_perm hMkmh (hperm_rot h k m).symm
      refine ⟨hMhkm, ?_⟩
      rw [ite_eq_right hfl, march6_cost_invariant hMhkm (hperm_rot h k m)]
      have hle1 : cost6 W M_p ([k, m] ++ [h]) ≤ p0 * cost6 W M_p ([k, m] ++ [f3_0]) := by
        rw [hMkmh.compute, hMrot.compute, Finset.mul_sum]
        refine Finset.sum_le_sum fun C' hC' => ?_
        have hC'U : C' ∈ U1_h := Finset.mem_biUnion.mpr ⟨W, hWm, hC'⟩
        have hcw := (hc C' hC'U).2.2; simp only [ite_false] at hcw
        calc cost6 W C' [k, m] * cycleWeight (cut C' h) M_p
            ≤ cost6 W C' [k, m] * (p0 * cycleWeight (cut C' f3_0) M_p) := Nat.mul_le_mul_left _ hcw
          _ = p0 * (cost6 W C' [k, m] * cycleWeight (cut C' f3_0) M_p) := by ring
      refine hle1.trans ?_
      change p0 * cost6 W M_p [k, m, f3_0] ≤ _
      rw [march6_cost_invariant hMrot (hperm_rot f3_0 k m).symm]
      refine Nat.mul_le_mul_left p0 ?_; simp only [cost6]
      refine Finset.sum_le_sum fun S hS0 => Nat.mul_le_mul_left _ (hM_km S (Finset.mem_biUnion.mpr ⟨W, hWU, by simpa [ite_eq_right hfl] using hS0⟩)).2
  have hM : March6 ⊥ M_p ([f0, f1, f2] ++ [h, k, m]) :=
    march6_join_bot hMp h1M
      (by simp only [Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq]
          exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hhM)
            (sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hkM) ((Ideal.span_singleton_le_iff_mem _).mpr hmM)))
      (by simp [hdimM]) (fun W hWm => (hM_hkm W hWm).1)
  have hpay := hM.pay_of_length hbel (hfee c d u)
  rw [cost6_append hM, bot_sup_eq] at hpay
  refine hpay.trans ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not U3 flag3, add_comm]
  refine add_le_add (Finset.sum_le_sum fun W hWm => ?_) (Finset.sum_le_sum fun W hWm => ?_)
  · obtain ⟨hWU, hfl⟩ := Finset.mem_filter.mp hWm
    have hb := (hM_hkm W hWU).2; rw [ite_eq_right hfl] at hb
    calc cost6 ⊥ W [f0, f1, f2] * cost6 W M_p [h, k, m]
        ≤ cost6 ⊥ W [f0, f1, f2] * (p0 * _) := Nat.mul_le_mul_left _ hb
      _ = p0 * (cost6 ⊥ W [f0, f1, f2] * _) := by ring
  · obtain ⟨hWU, hfl⟩ := Finset.mem_filter.mp hWm
    have hb := (hM_hkm W hWU).2; rw [ite_eq_left hfl] at hb
    calc cost6 ⊥ W [f0, f1, f2] * cost6 W M_p [h, k, m]
        ≤ cost6 ⊥ W [f0, f1, f2] * (p1 * _) := Nat.mul_le_mul_left _ hb
      _ = p1 * (cost6 ⊥ W [f0, f1, f2] * _) := by ring

/-- **6D `Separate6`, `FitsProjection6`, and `Separate6.price`** (exact 6-scaled lift of `ProofRectLadder7054`). -/
def Separate6 {σ : Type} (R : Ideal (MvPolynomial σ BaseField)) (P : Ideal Jets6)
    (a₀ : MvPolynomial σ BaseField →ₐ[BaseField] Jets6) {r : ℕ} (v : Fin r → Jets6) : Prop :=
  ∀ f : Fin r → MvPolynomial σ BaseField, (∑ i, v i * a₀ (f i)) ∈ P → ∀ i, f i ∈ R

def FitsProjection6 {σ : Type} (D : Bounds6) (I : Finset (Fin 6)) (φ : σ → Fin 6) : Prop :=
  Function.Injective φ ∧ I.Nonempty ∧ ∃ (U T : Set Exponent6),
    (∀ i ∈ I, layers6 D.c D.b i = U) ∧ 0 ∈ T ∧ (∀ i, Finsupp.single (φ i) 1 ∈ T) ∧ 6 • T ⊆ U

private lemma six_mul_shiftD (d : ℕ) {P : Polynomial ℚ} (hd : P.natDegree = d)
    {A : ℕ → ℚ} {r : ℚ} {j N : ℕ} (h : ∀ n, N ≤ n → A n = r * P.eval (6 * (n + (j : ℚ)))) :
    ∀ n, N ≤ n → (shiftD^[d] A) n = r * (d.factorial * P.leadingCoeff) * 6 ^ d := by
  induction d generalizing j A P with
  | zero => intro n hn; rw [Function.iterate_zero_apply, h n hn, Polynomial.eq_C_of_natDegree_eq_zero hd]; simp
  | succ d ih =>
    obtain ⟨he, hf⟩ := Polynomial.natDegree_backwardDifference_eq_and_leadingCoeff_of_ne_zero
      (show (6 : ℚ) ≠ 0 by norm_num) (P := P) (by omega)
    have h1 (n) (hn : N ≤ n) : shiftD A n =
        r * (Polynomial.backwardDifference 6 P).eval (6 * (n + ((j + 1 : ℕ) : ℚ))) := by
      rw [shiftD, h _ (by omega : N ≤ n + 1), h n hn, Polynomial.eval_backwardDifference, Nat.cast_succ, Nat.cast_succ,
        show 6 * ((n : ℚ) + (j + 1)) - 6 = 6 * (n + j) by ring, show (n : ℚ) + 1 + j = n + (j + 1) by ring, mul_sub]
    intro n hn; rw [hd, Nat.add_sub_cancel] at he
    rw [Function.iterate_succ_apply, ih he h1 n hn, hf, hd, Nat.factorial_succ, Nat.cast_mul, pow_succ]; ring

private lemma sf6_apply (I : Finset (Fin 6)) (i : Fin 6) : squarefree6 I i = if i ∈ I then 1 else 0 := by
  simp [squarefree6, unitGrade6, Finsupp.finsetSum_apply, Finsupp.single_apply, eq_comm]

private lemma sf6_degree (I : Finset (Fin 6)) : (squarefree6 I).degree = I.card := by
  simp [Finsupp.degree_eq_sum, sf6_apply]

private lemma sf6_insert {I : Finset (Fin 6)} {i : Fin 6} (hi : i ∉ I) :
    squarefree6 (insert i I) = squarefree6 I + unitGrade6 i := by
  simp [squarefree6, Finset.sum_insert hi, add_comm]

private def prev6 (i : Fin 6) : Form6 →+* Form6 :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun j => MvPolynomial.X j + MvPolynomial.C (if j = i then -1 else 0))

private def bdiff6 (i : Fin 6) : Form6 →+ Form6 :=
  AddMonoidHom.id Form6 - (prev6 i).toAddMonoidHom

private lemma prev6_eval (i : Fin 6) (p : Form6) (t : Grade6) :
    MvPolynomial.eval (fun j => ((t + unitGrade6 i) j : ℚ)) (prev6 i p) = MvPolynomial.eval (fun j => (t j : ℚ)) p := by
  let L := (MvPolynomial.eval (fun j => ((t + unitGrade6 i) j : ℚ))).comp (prev6 i)
  let R := MvPolynomial.eval (fun j => (t j : ℚ))
  have h : L = R := by
    ext j
    · simp [L, R, prev6]
    · by_cases hij : i = j
      · subst j; simp [L, R, prev6, unitGrade6]
      · simp [L, R, prev6, unitGrade6, Finsupp.single_apply, hij, Ne.symm hij]
  exact DFunLike.congr_fun h p

private lemma bdiff6_eval (i : Fin 6) (p : Form6) (t : Grade6) :
    MvPolynomial.eval (fun j => ((t + unitGrade6 i) j : ℚ)) (bdiff6 i p) =
      MvPolynomial.eval (fun j => ((t + unitGrade6 i) j : ℚ)) p - MvPolynomial.eval (fun j => (t j : ℚ)) p := by
  change MvPolynomial.eval _ (p - prev6 i p) = _; rw [map_sub, prev6_eval]

private lemma bdiff6_monomial (i : Fin 6) (a : Grade6) (r : ℚ) :
    bdiff6 i (MvPolynomial.monomial a r) =
      ∑ k ∈ Finset.range (a i), MvPolynomial.monomial (a.erase i + Finsupp.single i k)
        (-(r * ((-1 : ℚ) ^ (a i - k) * ((a i).choose k : ℚ)))) := by
  have her : prev6 i (MvPolynomial.monomial (a.erase i) r) = MvPolynomial.monomial (a.erase i) r := by
    rw [prev6, MvPolynomial.eval₂Hom_monomial, MvPolynomial.monomial_eq]
    congr 1; refine Finsupp.prod_congr fun j hj => ?_
    have hji : j ≠ i := fun h => (Finsupp.mem_support_iff.mp hj) (by simp [h])
    simp [hji]
  have hm : MvPolynomial.monomial a r = MvPolynomial.X i ^ a i * MvPolynomial.monomial (a.erase i) r := by
    conv_lhs => rw [← Finsupp.erase_add_single i a, add_comm]; exact MvPolynomial.monomial_single_add
  have hsh : prev6 i (MvPolynomial.monomial a r) =
      ∑ k ∈ Finset.range (a i + 1), MvPolynomial.monomial (a.erase i + Finsupp.single i k)
        (r * ((-1 : ℚ) ^ (a i - k) * ((a i).choose k : ℚ))) := by
    rw [hm, map_mul, map_pow, her, show prev6 i (MvPolynomial.X i) = MvPolynomial.X i + MvPolynomial.C (-1) by
      simp [prev6], add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← map_pow, ← map_natCast (MvPolynomial.C : ℚ →+* Form6) ((a i).choose k)]
    calc _ = (MvPolynomial.C ((-1 : ℚ) ^ (a i - k)) * MvPolynomial.C ((a i).choose k : ℚ)) *
            (MvPolynomial.X i ^ k * MvPolynomial.monomial (a.erase i) r) := by ring
      _ = _ := by rw [← map_mul, ← MvPolynomial.monomial_single_add, MvPolynomial.C_mul_monomial,
            add_comm (Finsupp.single i k) (a.erase i), mul_comm _ r]
  change MvPolynomial.monomial a r - prev6 i (MvPolynomial.monomial a r) = _
  rw [hsh, Finset.sum_range_succ]; simp [Finsupp.erase_add_single, ← Finset.sum_neg_distrib]

private lemma bdiff6_deg_le (i : Fin 6) {p : Form6} {d : ℕ} (h : p.totalDegree ≤ d + 1) :
    (bdiff6 i p).totalDegree ≤ d := by
  have hcz : ∀ a : Grade6, p.totalDegree ≤ a.degree → (bdiff6 i p).coeff a = 0 := fun a ha => by
    rw [← p.support_sum_monomial_coeff, map_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hb' : b.degree ≤ a.degree := (MvPolynomial.le_totalDegree hb).trans ha
    rw [bdiff6_monomial, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun k hk => MvPolynomial.coeff_eq_zero_of_totalDegree_lt ?_
    have hd : (b.erase i).degree + b i = b.degree := by simpa using congrArg Finsupp.degree (Finsupp.erase_add_single i b)
    have hk' := Finset.mem_range.mp hk
    have hlt : (b.erase i + Finsupp.single i k).degree < a.degree := by
      rw [map_add, Finsupp.degree_single]; omega
    exact (MvPolynomial.totalDegree_monomial_le _ _).trans_lt hlt
  refine Finset.sup_le fun a ha => ?_; by_contra! hda
  exact (MvPolynomial.mem_support_iff.mp ha) (hcz a (h.trans hda))

private lemma bdiff6_coeff_sq (i : Fin 6) {I : Finset (Fin 6)} (hi : i ∉ I) {p : Form6}
    (h : p.totalDegree ≤ I.card + 1) : (bdiff6 i p).coeff (squarefree6 I) = p.coeff (squarefree6 (insert i I)) := by
  have ha : squarefree6 I i = 0 := by simp [sf6_apply, hi]
  rw [sf6_insert hi, ← p.support_sum_monomial_coeff, map_sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hbd : b.degree ≤ (squarefree6 I).degree + 1 := by rw [sf6_degree]; exact (MvPolynomial.le_totalDegree hb).trans h
  rw [bdiff6_monomial, MvPolynomial.coeff_sum]
  by_cases he : b = squarefree6 I + unitGrade6 i
  · subst b
    have hv : (squarefree6 I + unitGrade6 i) i = 1 := by simp [unitGrade6, ha]
    have herr : (squarefree6 I + unitGrade6 i).erase i + Finsupp.single i 0 = squarefree6 I := by
      ext j; by_cases hj : j = i <;> simp [unitGrade6, hj, ha]
    rw [hv, Finset.sum_range_one, herr]; norm_num
  · rw [MvPolynomial.coeff_monomial, ite_eq_right he]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [MvPolynomial.coeff_monomial, ite_eq_right]; intro heq
    have hk0 : k = 0 := by simpa [ha] using congrArg (fun t : Grade6 => t i) heq
    subst k
    have heq' : squarefree6 I = b.erase i := by simpa using heq.symm
    have hd : (b.erase i).degree + b i = b.degree := by simpa using congrArg Finsupp.degree (Finsupp.erase_add_single i b)
    have hk' := Finset.mem_range.mp hk; rw [← heq'] at hd
    have hbi : b i = 1 := by omega
    exact he (by rw [heq', unitGrade6, ← hbi, Finsupp.erase_add_single])

private lemma spread_product6 {S U : Set Exponent6} {a b : Jets6}
    (ha : a ∈ MvPolynomial.restrictSupport BaseField S) (hb : b ∈ MvPolynomial.restrictSupport BaseField U) :
    a * b ∈ MvPolynomial.restrictSupport BaseField (S + U) := by
  rw [MvPolynomial.mem_restrictSupport_iff] at ha hb ⊢
  intro m hm; obtain ⟨i, hi, j, hj, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul a b hm)
  exact ⟨i, ha hi, j, hb hj, rfl⟩

/-- **6D `Separate6.price`:** If `Separate6 R (liftIdeal6 W) (rename φ) v` and `FitsProjection6 D I φ`
with `Bound6 W I.card` and `(affineHilbertPolynomial R).natDegree = I.card`, then
`(r : ℚ) * MvPolynomial.affineDegree R ≤ mass6 D W I`. -/
theorem Separate6.price {σ : Type} [Finite σ] {R : Ideal (MvPolynomial σ BaseField)} {W : Ideal Poly6}
    {φ : σ → Fin 6} {r : ℕ} {v : Fin r → Jets6} {D : Bounds6} {I : Finset (Fin 6)}
    (h : Separate6 R (liftIdeal6 W) (MvPolynomial.rename φ) v)
    (hf : FitsProjection6 D I φ) (hw : Bound6 W I.card)
    (hr : (MvPolynomial.affineHilbertPolynomial R).natDegree = I.card) :
    (r : ℚ) * MvPolynomial.affineDegree R ≤ mass6 D W I := by
  obtain ⟨hi, hI, U, T, hU, h0T, hφT, h6T⟩ := hf
  let B := layers6 D.c D.b
  have h0B : ∀ i, 0 ∈ B i := zero_mem_layers6 D.c D.b
  obtain ⟨p, hp_rep⟩ := exists_represents6_local B (geo6 W)
  have hp_deg : p.totalDegree ≤ I.card := totalDegree_le_of_represents6 B h0B (geo6 W) hw hp_rep
  have hmd : mass6 D W I = p.coeff (squarefree6 I) / (6 : ℚ) ^ I.card :=
    mixedDegree6_eq 6 B h0B (geo6 W) I hp_rep
  let seq (t : Grade6) (n : ℕ) : ℚ :=
    (Module.finrank BaseField (shadow (liftIdeal6 W) (diagonalExponents6 B t + n • U)) : ℚ)
  have hseq_eq (t : Grade6) (n : ℕ) :
      seq t n = (Module.finrank GeoField (shadow (geo6 W) (diagonalExponents6 B t + n • U)) : ℚ) := by
    dsimp only [seq]; rw [geo6_eq]
    exact congrArg Nat.cast (shadow_change (E := GeoField) (liftIdeal6 W) _).symm
  have hseq_diag (t : Grade6) :
      (gradedHilbert6 (slot6 B) (gradedIdeal6 B (geo6 W)) t : ℚ) = seq t 0 := by
    rw [hseq_eq, zero_smul, add_zero, gradedHilbert6_eq_finrank_restrict B h0B (geo6 W) t]
  obtain ⟨N0, hN0⟩ := hp_rep
  have hfold : ∀ (dirs : List (Fin 6)), dirs.Nodup → (∀ i ∈ dirs, B i = U) →
      ∀ (q : Form6), q.totalDegree ≤ dirs.length →
        (∃ z : Grade6, ∀ t : Grade6, (∀ j, N0 ≤ t j) →
          MvPolynomial.eval (fun j => ((t + z) j : ℚ)) (dirs.foldl (fun acc i => bdiff6 i acc) q) =
            (shiftD^[dirs.length] (seq t)) 0) →
        ∀ t : Grade6, (∀ j, N0 ≤ t j) →
          (shiftD^[dirs.length] (seq t)) 0 = q.coeff (squarefree6 dirs.toFinset) := fun dirs hnd _ q hq ⟨z, hz⟩ t ht => by
    have hult : ∀ (ds : List (Fin 6)), ds.Nodup → ∀ (r0 : Form6), r0.totalDegree ≤ ds.length →
        ds.foldl (fun acc i => bdiff6 i acc) r0 = MvPolynomial.C (r0.coeff (squarefree6 ds.toFinset)) := fun ds => by
      induction ds with
      | nil =>
        intro _ r0 hr0; have hz0 : r0.totalDegree = 0 := Nat.eq_zero_of_le_zero hr0
        simpa only [List.foldl_nil, List.toFinset_nil, squarefree6, Finset.sum_empty] using
          (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hz0)
      | cons a ds ih =>
        intro hnd' r0 hr0
        obtain ⟨ha, hds⟩ := List.nodup_cons.mp hnd'
        have ha' : a ∉ ds.toFinset := by simpa using ha
        have hcr : ds.toFinset.card = ds.length := List.toFinset_card_of_nodup hds
        rw [List.foldl_cons, ih hds _ (bdiff6_deg_le a (by simpa using hr0)),
          bdiff6_coeff_sq a ha' (by rw [hcr]; simpa using hr0), List.toFinset_cons]
    have H := hz t ht; rw [hult dirs hnd q hq, MvPolynomial.eval_C] at H; exact H.symm
  have hstep_seq (t : Grade6) {i : Fin 6} (hiU : B i = U) (n : ℕ) :
      seq (t + unitGrade6 i) n = seq t (n + 1) := by
    dsimp only [seq]
    have hd : diagonalExponents6 B (t + unitGrade6 i) = diagonalExponents6 B t + U := by
      rw [diagonal_sum6, diagonal_sum6]
      have hsplit : ∑ j : Fin 6, ((t + unitGrade6 i) j) • B j = (∑ j : Fin 6, (t j) • B j) + B i := by
        have h1 : ∀ j : Fin 6, ((t + unitGrade6 i) j) • B j = (t j) • B j + ((unitGrade6 i) j) • B j :=
          fun j => by rw [Finsupp.add_apply, add_nsmul]
        have h2 : ∑ j : Fin 6, ((t j) • B j + ((unitGrade6 i) j) • B j) =
            (∑ j : Fin 6, (t j) • B j) + ∑ j : Fin 6, ((unitGrade6 i) j) • B j := by
          simp only [Fin.sum_univ_six]; ac_rfl
        have h3 : ∑ j : Fin 6, ((unitGrade6 i) j) • B j = B i := by
          rw [Finset.sum_eq_single i]
          · simp [unitGrade6]
          · intro j _ hji; simp [unitGrade6, Ne.symm hji]
          · intro hn; exact (hn (Finset.mem_univ _)).elim
        simp_rw [h1]; rw [h2, h3]
      rw [hsplit, hiU]
    rw [hd, add_assoc, add_comm U, ← succ_nsmul]
  have hshift_move : ∀ {F G : ℕ → ℚ}, (∀ n, F n = G (n + 1)) → ∀ d n, (shiftD^[d] F) n = (shiftD^[d] G) (n + 1) := by
    intro F G he d; induction d with
    | zero => exact he
    | succ d ih => intro n; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', shiftD, shiftD, ih, ih]
  have hind : ∀ (dirs : List (Fin 6)), (∀ i ∈ dirs, B i = U) →
      ∃ z : Grade6, ∀ t : Grade6, (∀ j, N0 ≤ t j) →
        MvPolynomial.eval (fun j => ((t + z) j : ℚ)) (dirs.foldl (fun acc i => bdiff6 i acc) p) =
          (shiftD^[dirs.length] (seq t)) 0 := fun dirs => by
    induction dirs using List.reverseRecOn with
    | nil =>
      intro _; refine ⟨0, fun t ht => ?_⟩
      simpa only [add_zero, List.foldl_nil, List.length_nil, Function.iterate_zero_apply, ← hseq_diag] using hN0 t ht
    | append_singleton ds a ih =>
      intro hds
      obtain ⟨z, hz⟩ := ih fun j hj => hds j (List.mem_append_left _ hj)
      refine ⟨z + unitGrade6 a, fun t ht => ?_⟩
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton]
      rw [← add_assoc, bdiff6_eval, hz t ht, add_right_comm t z,
        hz (t + unitGrade6 a) (fun j => (ht j).trans (Nat.le_add_right _ _)),
        hshift_move (hstep_seq t (hds a (by simp))), Function.iterate_succ_apply', shiftD]
  have htop0 : ∀ t : Grade6, (∀ j, N0 ≤ t j) → (shiftD^[I.card] (seq t)) 0 = p.coeff (squarefree6 I) := fun t ht => by
    have h1 := hfold I.toList I.nodup_toList (fun i hi => hU i (Finset.mem_toList.mp hi)) p
      (by simpa using hp_deg) (hind I.toList (fun i hi => hU i (Finset.mem_toList.mp hi))) t ht
    simpa [Finset.length_toList, Finset.toList_toFinset] using h1
  obtain ⟨i0, hi0⟩ := hI
  have htop : ∀ t : Grade6, (∀ j, N0 ≤ t j) → ∀ n : ℕ, (shiftD^[I.card] (seq t)) n = p.coeff (squarefree6 I) := fun t ht n => by
    induction n generalizing t with
    | zero => exact htop0 t ht
    | succ n ih =>
      rw [← hshift_move (hstep_seq t (hU i0 hi0))]
      exact ih (t + unitGrade6 i0) (fun j => (ht j).trans (Nat.le_add_right _ _))
  have hpad : ∀ (i : Fin 6) {m : Exponent6}, m ∈ B i → m ∈ ∑ j : Fin 6, B j := fun i m hm => by
    let f : Fin 6 → Exponent6 := fun j => if j = i then m else 0
    have he : m = ∑ j, f j := by simp [f]
    rw [he]; apply Set.finsetSum_mem_finsetSum; intro j _; by_cases hj : j = i
    · simpa [hj, f] using hm
    · simpa [hj, f] using h0B j
  have hwithin : ∀ f : Jets6, ∃ m : ℕ, ∀ k, m ≤ k → f ∈ MvPolynomial.restrictSupport BaseField (k • ∑ j : Fin 6, B j) := by
    have h0S : (0 : Exponent6) ∈ ∑ j : Fin 6, B j := hpad 0 (h0B 0)
    intro f; induction f using MvPolynomial.induction_on with
    | C a =>
      refine ⟨0, fun k _ => ?_⟩
      rw [MvPolynomial.mem_restrictSupport_iff]; intro m hm
      rw [Finset.mem_singleton.mp (MvPolynomial.support_C_subset hm)]
      simpa using Set.nsmul_mem_nsmul (n := k) h0S
    | add a b ha hb =>
      obtain ⟨m1, hm1⟩ := ha; obtain ⟨m2, hm2⟩ := hb
      exact ⟨m1 + m2, fun k hk => Submodule.add_mem _ (hm1 k (by omega)) (hm2 k (by omega))⟩
    | mul_X a j ha =>
      obtain ⟨i, hi_m⟩ := D.coords j
      have hx : MvPolynomial.X j ∈ MvPolynomial.restrictSupport BaseField (∑ l : Fin 6, B l) := by
        rw [MvPolynomial.mem_restrictSupport_iff, MvPolynomial.support_X, Finset.coe_singleton, Set.singleton_subset_iff]
        exact hpad i hi_m
      obtain ⟨m1, hm1⟩ := ha; refine ⟨m1 + 1, fun k hk => ?_⟩
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [succ_nsmul]; exact spread_product6 (hm1 k' (by omega)) hx
  choose mOf hmOf using fun i : Fin r => hwithin (v i)
  let K0 := N0 + Finset.univ.sup mOf
  let t0 : Grade6 := Finsupp.equivFunOnFinite.symm fun _ => K0
  have ht0_ge : ∀ j, N0 ≤ t0 j := fun j => by simp [t0, K0]
  have hv_mem : ∀ i : Fin r, v i ∈ MvPolynomial.restrictSupport BaseField (diagonalExponents6 B t0) := fun i => by
    rw [diagonal_sum6]
    have hsum_eq : ∑ j : Fin 6, (t0 j) • B j = K0 • ∑ j : Fin 6, B j := by
      have ht0j : ∀ j, t0 j = K0 := fun j => by simp [t0]
      simp_rw [ht0j]; induction K0 with
      | zero => simp
      | succ k ih => simp only [succ_nsmul, Finset.sum_add_distrib, ih]
    rw [hsum_eq]; exact hmOf i K0 ((Finset.le_sup (f := mOf) (Finset.mem_univ i)).trans (Nat.le_add_left _ _))
  have hmul6 : ∀ m : ℕ, (6 * m) • T ⊆ m • U := fun m => by
    induction m with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, add_nsmul, succ_nsmul]; exact Set.add_subset_add ih h6T
  have hlow (n : ℕ) : ((r * MvPolynomial.affineHilbertFunction R (6 * n) : ℕ) : ℚ) ≤ seq t0 n := by
    apply Nat.cast_le.mpr
    obtain ⟨e, he⟩ := lift_row R (6 * n)
    have hinj_row : ∀ f : MvPolynomial σ BaseField, f.totalDegree ≤ 6 * n →
        MvPolynomial.rename φ f ∈ MvPolynomial.restrictSupport BaseField (n • U) := fun f hf_deg => by
      rw [MvPolynomial.mem_restrictSupport_iff, MvPolynomial.support_rename_of_injective hi]
      intro m hm; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hm
      have ha6 : (∑ j ∈ a.support, Finsupp.single (φ j) (a j)) ∈ (6 * n) • T := by
        refine Set.nsmul_subset_nsmul_right h0T ((MvPolynomial.le_totalDegree ha).trans hf_deg) ?_
        change (∑ j ∈ a.support, Finsupp.single (φ j) (a j)) ∈ (∑ j ∈ a.support, a j) • T
        rw [← Finset.sum_nsmul_assoc]
        apply Set.finsetSum_mem_finsetSum; intro j _
        simpa [← Finsupp.single_smul] using Set.nsmul_mem_nsmul (n := a j) (hφT j)
      exact hmul6 n ha6
    let cLin : (Fin r → MvPolynomial.quotientDegreeLE R (6 * n)) →ₗ[BaseField] Jets6 :=
      { toFun := fun g => ∑ i, v i * MvPolynomial.rename φ (e (g i))
        map_add' := fun g1 g2 => by simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
        map_smul' := fun k g => by simp only [Pi.smul_apply, map_smul, mul_smul_comm, Finset.smul_sum, RingHom.id_apply] }
    let fLin := ((Ideal.Quotient.mkₐ BaseField (liftIdeal6 W)).toLinearMap.comp cLin).codRestrict
      (shadow (liftIdeal6 W) (diagonalExponents6 B t0 + n • U)) fun g =>
      ⟨cLin g, Submodule.sum_mem _ fun i _ => spread_product6 (hv_mem i) (hinj_row _ (he _).1), rfl⟩
    have hf_inj : Function.Injective fLin := by
      rw [injective_iff_map_eq_zero]; intro g hg
      have h0 := h (fun i => e (g i)) (Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val hg))
      funext i; apply Subtype.ext; exact (he _).2.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr (h0 i))
    have hfinU : Finite ↥U := by rw [← hU i0 hi0]; infer_instance
    have hfinD : Finite ↥(diagonalExponents6 B t0) := by
      rw [diagonal_sum6]
      have hnsm : ∀ (k : ℕ) (S : Set Exponent6), Finite ↥S → Finite ↥(k • S) := fun k S hS => by
        induction k with | zero => rw [zero_smul]; infer_instance | succ k ih => rw [succ_nsmul]; exact ((Set.toFinite _).add (Set.toFinite _)).to_subtype
      have hfin_j : ∀ j : Fin 6, Finite ↥((t0 j) • B j) := fun j => hnsm (t0 j) (B j) inferInstance
      simp only [Fin.sum_univ_six]
      exact (((((Set.toFinite _).add (Set.toFinite _)).add (Set.toFinite _)).add (Set.toFinite _)).add (Set.toFinite _)).add (Set.toFinite _) |>.to_subtype
    have hfinN : ∀ m : ℕ, Finite ↥(m • U) := fun m => by
      induction m with
      | zero => rw [zero_smul]; infer_instance
      | succ k ih =>
        have : Finite ↥(k • U) := ih
        rw [succ_nsmul]; exact ((Set.toFinite _).add (Set.toFinite _)).to_subtype
    have : Finite ↥(n • U) := hfinN n
    have : Finite ↥(diagonalExponents6 B t0 + n • U) := ((Set.toFinite _).add (Set.toFinite _)).to_subtype
    let _ : Module.Finite BaseField (MvPolynomial.restrictSupport BaseField (diagonalExponents6 B t0 + n • U)) :=
      Module.Finite.of_basis (MvPolynomial.basisRestrictSupport BaseField _)
    have hl := LinearMap.finrank_le_finrank_of_injective hf_inj
    simpa only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, MvPolynomial.affineHilbertFunction] using hl
  obtain ⟨M0, hM0⟩ := Filter.eventually_atTop.1 (MvPolynomial.eventually_eval_affineHilbertPolynomial R)
  have hA (n : ℕ) (hn : M0 ≤ n) : ((r * MvPolynomial.affineHilbertFunction R (6 * n) : ℕ) : ℚ) =
      (r : ℚ) * (MvPolynomial.affineHilbertPolynomial R).eval (6 * (n + ((0 : ℕ) : ℚ))) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, add_zero] using
      congrArg (fun x : ℚ => (r : ℚ) * x) (hM0 (6 * n) (by omega)).symm
  have hstep := limit I.card (six_mul_shiftD _ hr hA) (fun n _ => htop t0 ht0_ge n) (fun n _ => hlow n)
  rw [hmd, le_div_iff₀ (by positivity)]
  simpa only [MvPolynomial.affineDegree, hr] using hstep

theorem Separate6.price_bot {σ : Type} [Finite σ] {W : Ideal Poly6}
    {φ : σ → Fin 6} {r : ℕ} {v : Fin r → Jets6} {D : Bounds6} {I : Finset (Fin 6)}
    (h : Separate6 (⊥ : Ideal (MvPolynomial σ BaseField)) (liftIdeal6 W) (MvPolynomial.rename φ) v)
    (hf : FitsProjection6 D I φ) (hw : Bound6 W I.card) (hr : Nat.card σ = I.card) :
    (r : ℚ) ≤ mass6 D W I := by
  simpa only [MvPolynomial.affineDegree_bot, mul_one] using h.price hf hw
    (MvPolynomial.natDegree_affineHilbertPolynomial_bot.trans hr)

/-! #### 3D. 2-Branch `Chain6` Sums & 6D Geometric Exits (`absent6`, `graph_line6`, `flat6`, `pillar6`) -/

private lemma threeFunds6 (D : Bounds6) {g0 g1 g2 : Move6}
    (h0 : ∀ V, Size6 (g0 V) (D.c 0) (D.b 0)) (h1 : ∀ V, Size6 (g1 V) (D.c 1) (D.b 1))
    (h2 : ∀ V, Size6 (g2 V) (D.c 2) (D.b 2)) :
    Chain6 D [g0, g1, g2] {3, 4, 5} Finset.univ := by
  have hU : insert (0 : Fin 6) (insert 1 (insert 2 ({3, 4, 5} : Finset (Fin 6)))) = Finset.univ := by decide
  rw [← hU]
  exact Chain6.cons (by decide) h0 (Chain6.cons (by decide) h1 (Chain6.cons (by decide) h2 (Chain6.nil {3, 4, 5})))

private lemma fold_pairs6 {α β : Type*} [DecidableEq α] [DecidableEq β]
    (T : Finset α) (br : α → Finset β) (a : β → ℚ) (w : β → α → ℚ) (m : α → ℚ) :
    ∑ P ∈ T, (∑ W ∈ br P, a W * w W P) * m P =
      ∑ W ∈ T.biUnion br, a W * ∑ P ∈ T.filter (fun P => W ∈ br P), w W P * m P := by
  simp_rw [Finset.sum_mul, mul_assoc]
  calc ∑ P ∈ T, ∑ W ∈ br P, a W * (w W P * m P)
      = ∑ P ∈ T, ∑ W ∈ T.biUnion br, if W ∈ br P then a W * (w W P * m P) else 0 :=
        Finset.sum_congr rfl fun P hP => by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.subset_biUnion_of_mem br hP)]
    _ = ∑ W ∈ T.biUnion br, ∑ P ∈ T, if W ∈ br P then a W * (w W P * m P) else 0 := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun W _ => by rw [← Finset.sum_filter, Finset.mul_sum]

/-- Single-branch `d6 = 2` weighted `mass6` sum bounded by `area6 D` (works for BOTH `¬ flag3` and `flag3`!). -/
lemma sum_branch2_dim2 (D : Bounds6) {f0 f1 f2 f3 : Poly6} (P3 : Ideal Poly6 → Prop)
    (h0 : Size6 f0 (D.c 0) (D.b 0)) (h1 : Size6 f1 (D.c 1) (D.b 1))
    (h2 : Size6 f2 (D.c 2) (D.b 2)) (h3 : Size6 f3 (D.c 3) (D.b 3))
    (T : Finset (Ideal Poly6))
    (hT : ∀ S ∈ T, ∀ W ∈ (branches (Ideal.ofList [f0, f1, f2]) S).filter P3,
      Pass6 W [fun _ => f0, fun _ => f1, fun _ => f2] ⊥ ∧ f3 ∉ W ∧ (cut W f3).IsMinimalPrime S) :
    (∑ S ∈ T, ((∑ W ∈ (branches (Ideal.ofList [f0, f1, f2]) S).filter P3,
        cost6 ⊥ W [f0, f1, f2] * cycleWeight (cut W f3) S : ℕ) : ℚ) * mass6 D S {4, 5}) ≤ area6 D := by
  let br3 : Ideal Poly6 → Finset (Ideal Poly6) := fun S => (branches (Ideal.ofList [f0, f1, f2]) S).filter P3
  have hexp : ∑ S ∈ T, ((∑ W ∈ br3 S, cost6 ⊥ W [f0, f1, f2] * cycleWeight (cut W f3) S : ℕ) : ℚ) * mass6 D S {4, 5} =
      ∑ W ∈ T.biUnion br3, (cost6 ⊥ W [f0, f1, f2] : ℚ) *
        ∑ S ∈ T.filter (fun S => W ∈ br3 S), (cycleWeight (cut W f3) S : ℚ) * mass6 D S {4, 5} := by
    simp only [Nat.cast_sum, Nat.cast_mul]
    exact fold_pairs6 T br3 (fun W => (cost6 ⊥ W [f0, f1, f2] : ℚ))
      (fun W S => (cycleWeight (cut W f3) S : ℚ)) (fun S => mass6 D S {4, 5})
  rw [hexp]
  have hW_pass : ∀ W ∈ T.biUnion br3, Pass6 W [fun _ => f0, fun _ => f1, fun _ => f2] ⊥ := fun W hW => by
    obtain ⟨S, hST, hWS⟩ := Finset.mem_biUnion.mp hW; exact (hT S hST W hWS).1
  have hstep : ∀ W ∈ T.biUnion br3,
      (cost6 ⊥ W [f0, f1, f2] : ℚ) * ∑ S ∈ T.filter (fun S => W ∈ br3 S), (cycleWeight (cut W f3) S : ℚ) * mass6 D S {4, 5} ≤
      (visit6 W [fun _ => f0, fun _ => f1, fun _ => f2] ⊥ : ℚ) * mass6 D W {3, 4, 5} := fun W hW => by
    obtain ⟨S0, hS0T, hWS0⟩ := Finset.mem_biUnion.mp hW
    obtain ⟨hP, hf3n, _⟩ := hT S0 hS0T W hWS0
    have hWp : W.IsPrime := hP.2.1
    have hinfo := hP.from_bot hWp (n := 3) (by simp)
    have htm := (Pass6.to_march (l := [f0, f1, f2]) hP hWp Ideal.isPrime_bot).2
    change visit6 W [fun _ => f0, fun _ => f1, fun _ => f2] ⊥ = cost6 ⊥ W [f0, f1, f2] at htm
    rw [htm]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hdiv := divisor_poly6 D W {4, 5} 3 hWp (by decide) (by simpa using hinfo.2.1) f3 h3 hf3n
      (T.filter fun S => W ∈ br3 S) id (cycleWeight (cut W f3)) (Set.injOn_id _) fun S hS => by
        obtain ⟨hST, hWS⟩ := Finset.mem_filter.mp hS
        have hminS := (hT S hST W hWS).2.2
        exact ⟨hminS, (cycles6 hminS).le⟩
    simpa using hdiv
  exact (Finset.sum_le_sum hstep).trans
    (Chain6.from_bot (threeFunds6 D (fun _ => h0) (fun _ => h1) (fun _ => h2)) (T.biUnion br3) hW_pass)

/-- Single-branch joint `d6 = 2` (`T2`) + `d6 = 1` (`T1`) weighted `mass6` sum bounded by `area6 D`. -/
lemma sum_branch2_dim1_joint (D : Bounds6) {f0 f1 f2 f3 : Poly6} {g4 : Move6} (P3 : Ideal Poly6 → Prop)
    (h0 : Size6 f0 (D.c 0) (D.b 0)) (h1 : Size6 f1 (D.c 1) (D.b 1))
    (h2 : Size6 f2 (D.c 2) (D.b 2)) (h3 : Size6 f3 (D.c 3) (D.b 3))
    (h4 : ∀ S, Size6 (g4 S) (D.c 4) (D.b 4))
    (T2 T1 : Finset (Ideal Poly6))
    (hT2 : ∀ S ∈ T2, ∀ W ∈ (branches (Ideal.ofList [f0, f1, f2]) S).filter P3,
      Pass6 W [fun _ => f0, fun _ => f1, fun _ => f2] ⊥ ∧ f3 ∉ W ∧ (cut W f3).IsMinimalPrime S)
    (hT1 : ∀ C ∈ T1, ∀ W ∈ (branches (Ideal.ofList [f0, f1, f2]) C).filter P3,
      Pass6 W [fun _ => f0, fun _ => f1, fun _ => f2] ⊥ ∧ f3 ∉ W ∧
      ∀ S ∈ branches (cut W f3) C, S ∉ T2 ∧ g4 S ∉ S ∧ (cut S (g4 S)).IsMinimalPrime C) :
    (∑ S ∈ T2, ((∑ W ∈ (branches (Ideal.ofList [f0, f1, f2]) S).filter P3,
        cost6 ⊥ W [f0, f1, f2] * cycleWeight (cut W f3) S : ℕ) : ℚ) * mass6 D S {4, 5}) +
    (∑ C ∈ T1, ((∑ W ∈ (branches (Ideal.ofList [f0, f1, f2]) C).filter P3,
        cost6 ⊥ W [f0, f1, f2] * ∑ S ∈ branches (cut W f3) C, cycleWeight (cut W f3) S * cycleWeight (cut S (g4 S)) C : ℕ) : ℚ) *
        mass6 D C {5}) ≤ area6 D := by
  let br3 : Ideal Poly6 → Finset (Ideal Poly6) := fun P => (branches (Ideal.ofList [f0, f1, f2]) P).filter P3
  let U3 := (T2.biUnion br3) ∪ (T1.biUnion br3)
  have hW_pass : ∀ W ∈ U3, Pass6 W [fun _ => f0, fun _ => f1, fun _ => f2] ⊥ := fun W hW => by
    rcases Finset.mem_union.mp hW with h1 | h2
    · obtain ⟨S, hS, hWS⟩ := Finset.mem_biUnion.mp h1; exact (hT2 S hS W hWS).1
    · obtain ⟨C, hC, hWC⟩ := Finset.mem_biUnion.mp h2; exact (hT1 C hC W hWC).1
  have h1_swap : ∑ S ∈ T2, ((∑ W ∈ br3 S, cost6 ⊥ W [f0, f1, f2] * cycleWeight (cut W f3) S : ℕ) : ℚ) * mass6 D S {4, 5} =
      ∑ W ∈ U3, (cost6 ⊥ W [f0, f1, f2] : ℚ) *
        ∑ S ∈ T2.filter (fun S => W ∈ br3 S), (cycleWeight (cut W f3) S : ℚ) * mass6 D S {4, 5} := by
    simp only [Nat.cast_sum, Nat.cast_mul]
    rw [fold_pairs6 T2 br3 (fun W => (cost6 ⊥ W [f0, f1, f2] : ℚ))
      (fun W S => (cycleWeight (cut W f3) S : ℚ)) (fun S => mass6 D S {4, 5})]
    refine Finset.sum_subset Finset.subset_union_left fun W _ hWn => ?_
    have hem : T2.filter (fun S => W ∈ br3 S) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun S hS => hWn (Finset.mem_biUnion.mpr ⟨S, (Finset.mem_filter.mp hS).1, (Finset.mem_filter.mp hS).2⟩)
    simp [hem]
  have h2_swap : ∑ C ∈ T1, ((∑ W ∈ br3 C, cost6 ⊥ W [f0, f1, f2] *
        ∑ S ∈ branches (cut W f3) C, cycleWeight (cut W f3) S * cycleWeight (cut S (g4 S)) C : ℕ) : ℚ) * mass6 D C {5} =
      ∑ W ∈ U3, (cost6 ⊥ W [f0, f1, f2] : ℚ) *
        ∑ S ∈ (T1.filter (fun C => W ∈ br3 C)).biUnion (branches (cut W f3)), (cycleWeight (cut W f3) S : ℚ) *
          ∑ C ∈ (T1.filter (fun C => W ∈ br3 C)).filter (fun C => S ∈ branches (cut W f3) C),
            (cycleWeight (cut S (g4 S)) C : ℚ) * mass6 D C {5} := by
    simp only [Nat.cast_sum, Nat.cast_mul]
    rw [fold_pairs6 T1 br3 (fun W => (cost6 ⊥ W [f0, f1, f2] : ℚ))
      (fun W C => ∑ S ∈ branches (cut W f3) C, (cycleWeight (cut W f3) S : ℚ) * (cycleWeight (cut S (g4 S)) C : ℚ))
      (fun C => mass6 D C {5})]
    rw [← Finset.sum_subset Finset.subset_union_right fun W _ hWn => by
      have hem : T1.filter (fun C => W ∈ br3 C) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun C hC => hWn (Finset.mem_biUnion.mpr ⟨C, (Finset.mem_filter.mp hC).1, (Finset.mem_filter.mp hC).2⟩)
      simp [hem]]
    refine Finset.sum_congr rfl fun W _ => by
      congr 1
      exact fold_pairs6 (T1.filter fun C => W ∈ br3 C) (branches (cut W f3))
        (fun S => (cycleWeight (cut W f3) S : ℚ)) (fun S C => (cycleWeight (cut S (g4 S)) C : ℚ)) (fun C => mass6 D C {5})
  rw [h1_swap, h2_swap, ← Finset.sum_add_distrib]
  refine (Finset.sum_le_sum fun W hW => ?_).trans
    (Chain6.from_bot (threeFunds6 D (fun _ => h0) (fun _ => h1) (fun _ => h2)) U3 hW_pass)
  rw [← mul_add]
  have hP := hW_pass W hW
  have hWp : W.IsPrime := hP.2.1
  have hf3n : f3 ∉ W := by
    rcases Finset.mem_union.mp hW with h1 | h2
    · obtain ⟨S, hS, hWS⟩ := Finset.mem_biUnion.mp h1; exact (hT2 S hS W hWS).2.1
    · obtain ⟨C, hC, hWC⟩ := Finset.mem_biUnion.mp h2; exact (hT1 C hC W hWC).2.1
  have hBW : Bound6 W 3 := (hP.from_bot hWp (n := 3) (by simp)).2.1
  have htm := (Pass6.to_march (l := [f0, f1, f2]) hP hWp Ideal.isPrime_bot).2
  change visit6 W [fun _ => f0, fun _ => f1, fun _ => f2] ⊥ = cost6 ⊥ W [f0, f1, f2] at htm
  rw [htm]; refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  let A2 := T2.filter (fun S => W ∈ br3 S)
  let B2 := (T1.filter (fun C => W ∈ br3 C)).biUnion (branches (cut W f3))
  have hdisj : Disjoint A2 B2 := Finset.disjoint_left.mpr fun S hSA hSB => by
    obtain ⟨C, hCf, hSC⟩ := Finset.mem_biUnion.mp hSB
    exact ((hT1 C (Finset.mem_filter.mp hCf).1 W (Finset.mem_filter.mp hCf).2).2.2 S hSC).1 (Finset.mem_filter.mp hSA).1
  have hB2_le : ∑ S ∈ B2, (cycleWeight (cut W f3) S : ℚ) *
        ∑ C ∈ (T1.filter (fun C => W ∈ br3 C)).filter (fun C => S ∈ branches (cut W f3) C),
          (cycleWeight (cut S (g4 S)) C : ℚ) * mass6 D C {5} ≤
      ∑ S ∈ B2, (cycleWeight (cut W f3) S : ℚ) * mass6 D S {4, 5} := by
    refine Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    obtain ⟨C0, hC0f, hSC0⟩ := Finset.mem_biUnion.mp hS
    have hC0p : C0.IsPrime := ((hT1 C0 (Finset.mem_filter.mp hC0f).1 W (Finset.mem_filter.mp hC0f).2).2.2 S hSC0).2.2.isPrime
    have hSp : S.IsPrime := (branch_mem.mp hSC0).1.isPrime
    have hBS : Bound6 S 2 := after_prime6 hWp hBW hf3n (branch_mem.mp hSC0).1.le
    have hg4n := ((hT1 C0 (Finset.mem_filter.mp hC0f).1 W (Finset.mem_filter.mp hC0f).2).2.2 S hSC0).2.1
    have hdiv := divisor_poly6 D S {5} 4 hSp (by decide) (by simpa using hBS) (g4 S) (h4 S) hg4n
      ((T1.filter (fun C => W ∈ br3 C)).filter (fun C => S ∈ branches (cut W f3) C)) id (cycleWeight (cut S (g4 S)))
      (Set.injOn_id _) fun C hCm => by
        obtain ⟨hCf, hSC⟩ := Finset.mem_filter.mp hCm
        have hminC := ((hT1 C (Finset.mem_filter.mp hCf).1 W (Finset.mem_filter.mp hCf).2).2.2 S hSC).2.2
        exact ⟨hminC, (cycles6 hminC).le⟩
    simpa using hdiv
  refine (add_le_add le_rfl hB2_le).trans ?_
  rw [← Finset.sum_union hdisj]
  have hdivW := divisor_poly6 D W {4, 5} 3 hWp (by decide) (by simpa using hBW) f3 h3 hf3n
    (A2 ∪ B2) id (cycleWeight (cut W f3)) (Set.injOn_id _) fun S hS => by
      rcases Finset.mem_union.mp hS with hSA | hSB
      · have hminS := (hT2 S (Finset.mem_filter.mp hSA).1 W (Finset.mem_filter.mp hSA).2).2.2
        exact ⟨hminS, (cycles6 hminS).le⟩
      · obtain ⟨C0, hC0f, hSC⟩ := Finset.mem_biUnion.mp hSB
        have : C0.IsPrime := ((hT1 C0 (Finset.mem_filter.mp hC0f).1 W (Finset.mem_filter.mp hC0f).2).2.2 S hSC).2.2.isPrime
        exact ⟨(branch_mem.mp hSC).1, (cycles6 (branch_mem.mp hSC).1).le⟩
  simpa using hdivW

lemma sum_branch2_dim1 (D : Bounds6) {f0 f1 f2 f3 : Poly6} {g4 : Move6} (P3 : Ideal Poly6 → Prop)
    (h0 : Size6 f0 (D.c 0) (D.b 0)) (h1 : Size6 f1 (D.c 1) (D.b 1))
    (h2 : Size6 f2 (D.c 2) (D.b 2)) (h3 : Size6 f3 (D.c 3) (D.b 3))
    (h4 : ∀ S, Size6 (g4 S) (D.c 4) (D.b 4))
    (T1 : Finset (Ideal Poly6))
    (hT1 : ∀ C ∈ T1, ∀ W ∈ (branches (Ideal.ofList [f0, f1, f2]) C).filter P3,
      Pass6 W [fun _ => f0, fun _ => f1, fun _ => f2] ⊥ ∧ f3 ∉ W ∧
      ∀ S ∈ branches (cut W f3) C, g4 S ∉ S ∧ (cut S (g4 S)).IsMinimalPrime C) :
    (∑ C ∈ T1, ((∑ W ∈ (branches (Ideal.ofList [f0, f1, f2]) C).filter P3,
        cost6 ⊥ W [f0, f1, f2] * ∑ S ∈ branches (cut W f3) C, cycleWeight (cut W f3) S * cycleWeight (cut S (g4 S)) C : ℕ) : ℚ) *
        mass6 D C {5}) ≤ area6 D := by
  have h := sum_branch2_dim1_joint D P3 h0 h1 h2 h3 h4 ∅ T1 (fun _ hS => (Finset.notMem_empty _ hS).elim)
    fun C hC W hW => ⟨(hT1 C hC W hW).1, (hT1 C hC W hW).2.1, fun S hS => ⟨Finset.notMem_empty _, (hT1 C hC W hW).2.2 S hS⟩⟩
  simpa using h

lemma sum_branch2_dim0 (D : Bounds6) {f0 f1 f2 f3 : Poly6} {g4 g5 : Move6} (P3 : Ideal Poly6 → Prop)
    (h0 : Size6 f0 (D.c 0) (D.b 0)) (h1 : Size6 f1 (D.c 1) (D.b 1))
    (h2 : Size6 f2 (D.c 2) (D.b 2)) (h3 : Size6 f3 (D.c 3) (D.b 3))
    (h4 : ∀ S, Size6 (g4 S) (D.c 4) (D.b 4)) (h5 : ∀ C, Size6 (g5 C) (D.c 5) (D.b 5))
    (T0 : Finset (Ideal Poly6)) (hT0p : ∀ M_p ∈ T0, M_p.IsPrime)
    (hT0 : ∀ M_p ∈ T0, ∀ W ∈ (branches (Ideal.ofList [f0, f1, f2]) M_p).filter P3,
      Pass6 W [fun _ => f0, fun _ => f1, fun _ => f2] ⊥ ∧ f3 ∉ W ∧
      ∀ S ∈ branches (cut W f3) M_p, g4 S ∉ S ∧
      ∀ C ∈ branches (cut S (g4 S)) M_p, g5 C ∉ C ∧ (cut C (g5 C)).IsMinimalPrime M_p) :
    (∑ M_p ∈ T0, ((∑ W ∈ (branches (Ideal.ofList [f0, f1, f2]) M_p).filter P3,
        cost6 ⊥ W [f0, f1, f2] * ∑ S ∈ branches (cut W f3) M_p, cycleWeight (cut W f3) S *
          ∑ C ∈ branches (cut S (g4 S)) M_p, cycleWeight (cut S (g4 S)) C * cycleWeight (cut C (g5 C)) M_p : ℕ) : ℚ) *
        mass6 D M_p ∅) ≤ area6 D := by
  let br3 : Ideal Poly6 → Finset (Ideal Poly6) := fun P => (branches (Ideal.ofList [f0, f1, f2]) P).filter P3
  let U3 := T0.biUnion br3
  have hW_pass : ∀ W ∈ U3, Pass6 W [fun _ => f0, fun _ => f1, fun _ => f2] ⊥ := fun W hW => by
    obtain ⟨M_p, hM, hWM⟩ := Finset.mem_biUnion.mp hW; exact (hT0 M_p hM W hWM).1
  simp only [Nat.cast_sum, Nat.cast_mul]
  rw [fold_pairs6 T0 br3 (fun W => (cost6 ⊥ W [f0, f1, f2] : ℚ))
    (fun W M_p => ∑ S ∈ branches (cut W f3) M_p, (cycleWeight (cut W f3) S : ℚ) *
      ∑ C ∈ branches (cut S (g4 S)) M_p, (cycleWeight (cut S (g4 S)) C : ℚ) * (cycleWeight (cut C (g5 C)) M_p : ℚ))
    (fun M_p => mass6 D M_p ∅)]
  refine (Finset.sum_le_sum fun W hW => ?_).trans
    (Chain6.from_bot (threeFunds6 D (fun _ => h0) (fun _ => h1) (fun _ => h2)) U3 hW_pass)
  obtain ⟨M0, hM0, hWM0⟩ := Finset.mem_biUnion.mp hW
  have hP := (hT0 M0 hM0 W hWM0).1
  have hWp : W.IsPrime := hP.2.1
  have hf3n := (hT0 M0 hM0 W hWM0).2.1
  have hBW : Bound6 W 3 := (hP.from_bot hWp (n := 3) (by simp)).2.1
  have htm := (Pass6.to_march (l := [f0, f1, f2]) hP hWp Ideal.isPrime_bot).2
  change visit6 W [fun _ => f0, fun _ => f1, fun _ => f2] ⊥ = cost6 ⊥ W [f0, f1, f2] at htm
  rw [htm]; refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  let TW := T0.filter fun M_p => W ∈ br3 M_p
  rw [fold_pairs6 TW (branches (cut W f3)) (fun S => (cycleWeight (cut W f3) S : ℚ))
    (fun S M_p => ∑ C ∈ branches (cut S (g4 S)) M_p, (cycleWeight (cut S (g4 S)) C : ℚ) * (cycleWeight (cut C (g5 C)) M_p : ℚ))
    (fun M_p => mass6 D M_p ∅)]
  have hS_le : ∀ S ∈ TW.biUnion (branches (cut W f3)),
      (cycleWeight (cut W f3) S : ℚ) * ∑ M_p ∈ TW.filter (fun M_p => S ∈ branches (cut W f3) M_p),
        (∑ C ∈ branches (cut S (g4 S)) M_p, (cycleWeight (cut S (g4 S)) C : ℚ) * (cycleWeight (cut C (g5 C)) M_p : ℚ)) * mass6 D M_p ∅ ≤
      (cycleWeight (cut W f3) S : ℚ) * mass6 D S {4, 5} := fun S hS => by
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    obtain ⟨M1, hM1f, hSM1⟩ := Finset.mem_biUnion.mp hS
    have : M1.IsPrime := hT0p M1 (Finset.mem_filter.mp hM1f).1
    have hSp : S.IsPrime := (branch_mem.mp hSM1).1.isPrime
    have hBS : Bound6 S 2 := after_prime6 hWp hBW hf3n (branch_mem.mp hSM1).1.le
    have hg4n := ((hT0 M1 (Finset.mem_filter.mp hM1f).1 W (Finset.mem_filter.mp hM1f).2).2.2 S hSM1).1
    let TS := TW.filter fun M_p => S ∈ branches (cut W f3) M_p
    rw [fold_pairs6 TS (branches (cut S (g4 S))) (fun C => (cycleWeight (cut S (g4 S)) C : ℚ))
      (fun C M_p => (cycleWeight (cut C (g5 C)) M_p : ℚ)) (fun M_p => mass6 D M_p ∅)]
    have hC_le : ∀ C ∈ TS.biUnion (branches (cut S (g4 S))),
        (cycleWeight (cut S (g4 S)) C : ℚ) * ∑ M_p ∈ TS.filter (fun M_p => C ∈ branches (cut S (g4 S)) M_p),
          (cycleWeight (cut C (g5 C)) M_p : ℚ) * mass6 D M_p ∅ ≤
        (cycleWeight (cut S (g4 S)) C : ℚ) * mass6 D C {5} := fun C hC => by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      obtain ⟨M2, hM2s, hCM2⟩ := Finset.mem_biUnion.mp hC
      have hM2f := (Finset.mem_filter.mp hM2s).1
      have : M2.IsPrime := hT0p M2 (Finset.mem_filter.mp hM2f).1
      have hCp : C.IsPrime := (branch_mem.mp hCM2).1.isPrime
      have hBC : Bound6 C 1 := after_prime6 hSp hBS hg4n (branch_mem.mp hCM2).1.le
      have hg5n := (((hT0 M2 (Finset.mem_filter.mp hM2f).1 W (Finset.mem_filter.mp hM2f).2).2.2 S
        (Finset.mem_filter.mp hM2s).2).2 C hCM2).1
      have hdivC := divisor_poly6 D C ∅ 5 hCp (by decide) (by rw [Finset.card_empty]; exact hBC) (g5 C) (h5 C) hg5n
        (TS.filter fun M_p => C ∈ branches (cut S (g4 S)) M_p) id (cycleWeight (cut C (g5 C)))
        (Set.injOn_id _) fun M_p hMm => by
          obtain ⟨hMs, hCM⟩ := Finset.mem_filter.mp hMm
          obtain ⟨hMf, hSM⟩ := Finset.mem_filter.mp hMs
          have hminM := (((hT0 M_p (Finset.mem_filter.mp hMf).1 W (Finset.mem_filter.mp hMf).2).2.2 S hSM).2 C hCM).2
          exact ⟨hminM, (cycles6 hminM).le⟩
      simpa using hdivC
    refine (Finset.sum_le_sum hC_le).trans ?_
    have hdivS := divisor_poly6 D S {5} 4 hSp (by decide) (by rw [Finset.card_singleton]; exact hBS) (g4 S) (h4 S) hg4n
      (TS.biUnion (branches (cut S (g4 S)))) id (cycleWeight (cut S (g4 S))) (Set.injOn_id _) fun C hC => by
        obtain ⟨M2, hM2s, hCM⟩ := Finset.mem_biUnion.mp hC
        have : M2.IsPrime := hT0p M2 (Finset.mem_filter.mp (Finset.mem_filter.mp hM2s).1).1
        exact ⟨(branch_mem.mp hCM).1, (cycles6 (branch_mem.mp hCM).1).le⟩
    simpa using hdivS
  refine (Finset.sum_le_sum hS_le).trans ?_
  have hdivW := divisor_poly6 D W {4, 5} 3 hWp (by decide) (by simpa using hBW) f3 h3 hf3n
    (TW.biUnion (branches (cut W f3))) id (cycleWeight (cut W f3)) (Set.injOn_id _) fun S hS => by
      obtain ⟨M1, hM1f, hSM⟩ := Finset.mem_biUnion.mp hS
      have : M1.IsPrime := hT0p M1 (Finset.mem_filter.mp hM1f).1
      exact ⟨(branch_mem.mp hSM).1, (cycles6 (branch_mem.mp hSM).1).le⟩
  simpa using hdivW

/-! ##### 6D `simple6`, `absent6`, `frozen6`, `graph_line6`, `flat6`, `pillar6`, `flat6_count_A4` -/

def simple6 (P : Ideal Jets6) (t s₀ : Fin 6) : Prop :=
  ∀ f ∈ P, MvPolynomial.pderiv s₀ f = 0 → MvPolynomial.pderiv t f ∈ P

lemma free_deriv6 {σ : Type} {φ : σ → Fin 6} {t : Fin 6} (h : ∀ i, φ i ≠ t)
    (f : MvPolynomial σ BaseField) : MvPolynomial.pderiv t (MvPolynomial.rename φ f) = 0 := by
  induction f using MvPolynomial.induction_on with
  | C _ => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | mul_X a i ha => rw [map_mul, MvPolynomial.rename_X, Derivation.leibniz, ha, MvPolynomial.pderiv_X_of_ne (h i)]; simp

/-- Prime-free 6D `simple6.separate6`: works for ANY ideal `P : Ideal Jets6` (including non-prime cuts!). -/
lemma simple6.separate6 {σ : Type} {R : Ideal (MvPolynomial σ BaseField)} {P : Ideal Jets6}
    {a₀ : MvPolynomial σ BaseField →ₐ[BaseField] Jets6} {t s₀ : Fin 6} {r : ℕ}
    (hs : simple6 P t s₀) (hne : t ≠ s₀)
    (ha : ∀ f, MvPolynomial.pderiv t (a₀ f) = 0) (hb : ∀ f, MvPolynomial.pderiv s₀ (a₀ f) = 0)
    (he : ∀ f, a₀ f ∈ P ↔ f ∈ R) (hr : r ≤ p7000) :
    Separate6 R P a₀ (fun i : Fin r => MvPolynomial.X t ^ (i : ℕ)) := by
  have hflat : ∀ {k : ℕ} (f : Fin k → MvPolynomial σ BaseField),
      MvPolynomial.pderiv s₀ (∑ i : Fin k, MvPolynomial.X t ^ (i : ℕ) * a₀ (f i)) = 0 := fun f => by
    rw [map_sum]; exact Finset.sum_eq_zero fun i _ => by
      rw [Derivation.leibniz, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne hne, hb]; simp
  have hshift : ∀ {k : ℕ} (f : Fin (k + 1) → MvPolynomial σ BaseField),
      MvPolynomial.pderiv t (∑ i : Fin (k + 1), MvPolynomial.X t ^ (i : ℕ) * a₀ (f i)) =
        ∑ i : Fin k, MvPolynomial.X t ^ (i : ℕ) * a₀ ((i.succ.val : MvPolynomial σ BaseField) * f i.succ) := fun f => by
    rw [Fin.sum_univ_succ, map_add, map_sum]
    simp only [Fin.val_zero, pow_zero, one_mul, ha, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.leibniz, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, ha, map_mul, map_natCast]
    simp only [Fin.val_succ, Nat.add_sub_cancel, smul_eq_mul]; ring
  induction r with
  | zero => exact fun _ _ i => Fin.elim0 i
  | succ r ih =>
    intro f hf
    have hd := hs _ hf (hflat f)
    rw [hshift] at hd
    have hv (i : Fin r) : a₀ (f i.succ) ∈ P := by
      have hsub := ih (by omega) (fun j : Fin r => (j.succ.val : MvPolynomial σ BaseField) * f j.succ) hd i
      have hm := (he _).mpr hsub
      rw [map_mul, map_natCast, ← MvPolynomial.C_eq_natCast] at hm
      have hne0 : (i.succ.val : BaseField) ≠ 0 := fun hz => by
        have hdvd := (CharP.cast_eq_zero_iff BaseField p7000 i.succ.val).mp hz
        exact absurd (Nat.le_of_dvd (Nat.succ_pos _) hdvd) (not_le_of_gt (by have := i.isLt; omega))
      have hmul := P.mul_mem_left (MvPolynomial.C (i.succ.val : BaseField)⁻¹) hm
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne0, map_one, one_mul] at hmul
    intro i; apply (he _).mp
    refine Fin.cases ?_ hv i
    simp only [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul] at hf
    exact (P.add_mem_iff_left (P.sum_mem fun j _ => P.mul_mem_left _ (hv j))).mp hf

lemma absent6 {P : Ideal Jets6} (hP : P.IsPrime) (ho : ¬ ∃ x y, Axes6 P x y) :
    simple6 P 4 5 ∨ simple6 P 5 4 := by
  by_cases hz : movingAt6 P 4
  · right; obtain ⟨x, hx, hzx⟩ := hz
    intro f hf h5; by_contra hv
    apply ho; refine ⟨_, _, Axes6.of_jac hP hx hf ?_⟩
    rw [jac6, h5, mul_zero, sub_zero]
    exact fun ht => (hP.mem_or_mem ht).elim hzx hv
  · left; exact fun f hf _ => Classical.byContradiction fun hg => hz ⟨f, hf, hg⟩

/-- Both `z` and `v` frozen (`¬ awake6 P`): separates `p7000 * p7000` monomials `X 4^i * X 5^j`. -/
lemma frozen6_both_separate {σ : Type} {R : Ideal (MvPolynomial σ BaseField)} {P : Ideal Jets6}
    {a₀ : MvPolynomial σ BaseField →ₐ[BaseField] Jets6}
    (h4 : ¬ movingAt6 P 4) (h5 : ¬ movingAt6 P 5)
    (ha4 : ∀ f, MvPolynomial.pderiv 4 (a₀ f) = 0) (ha5 : ∀ f, MvPolynomial.pderiv 5 (a₀ f) = 0)
    (he : ∀ f, a₀ f ∈ P ↔ f ∈ R) :
    Separate6 R P a₀ (fun k : Fin (p7000 * p7000) =>
      MvPolynomial.X (4 : Fin 6) ^ ((finProdFinEquiv.symm k).1 : ℕ) *
      MvPolynomial.X (5 : Fin 6) ^ ((finProdFinEquiv.symm k).2 : ℕ)) := by
  have hs4 : ∀ g ∈ P, MvPolynomial.pderiv 4 g ∈ P := fun g hg => Classical.byContradiction fun hn => h4 ⟨g, hg, hn⟩
  have hs5 : simple6 P 5 4 := fun g hg _ => Classical.byContradiction fun hn => h5 ⟨g, hg, hn⟩
  have houter : ∀ (r : ℕ), r ≤ p7000 → ∀ g : Fin r → Fin p7000 → MvPolynomial σ BaseField,
      (∑ i : Fin r, MvPolynomial.X (4 : Fin 6) ^ (i : ℕ) *
        (∑ j : Fin p7000, MvPolynomial.X (5 : Fin 6) ^ (j : ℕ) * a₀ (g i j))) ∈ P →
      ∀ i j, g i j ∈ R := fun r => by
    induction r with
    | zero => intro _ _ _ i; exact Fin.elim0 i
    | succ r ih =>
      intro hr g hg
      have hpd4_inner : ∀ (h : Fin p7000 → MvPolynomial σ BaseField),
          MvPolynomial.pderiv 4 (∑ j : Fin p7000, MvPolynomial.X (5 : Fin 6) ^ (j : ℕ) * a₀ (h j)) = 0 := fun h => by
        rw [map_sum]; exact Finset.sum_eq_zero fun j _ => by
          rw [Derivation.leibniz, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne (by decide), ha4]; simp
      have hd := hs4 _ hg
      rw [Fin.sum_univ_succ, map_add, map_sum] at hd
      simp only [Fin.val_zero, pow_zero, one_mul, hpd4_inner, zero_add] at hd
      have hrew : (∑ i : Fin r, MvPolynomial.pderiv 4 (MvPolynomial.X (4 : Fin 6) ^ (i.succ : ℕ) *
            ∑ j : Fin p7000, MvPolynomial.X (5 : Fin 6) ^ (j : ℕ) * a₀ (g i.succ j))) =
          ∑ i : Fin r, MvPolynomial.X (4 : Fin 6) ^ (i : ℕ) *
            ∑ j : Fin p7000, MvPolynomial.X (5 : Fin 6) ^ (j : ℕ) *
              a₀ ((i.succ.val : MvPolynomial σ BaseField) * g i.succ j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Derivation.leibniz, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, hpd4_inner,
          Fin.val_succ, Nat.add_sub_cancel, smul_eq_mul, smul_eq_mul, mul_zero, zero_add, mul_one]
        rw [show (∑ j : Fin p7000, MvPolynomial.X (5 : Fin 6) ^ (j : ℕ) * a₀ (g i.succ j)) *
            ((↑(i.val + 1) : Jets6) * MvPolynomial.X (4 : Fin 6) ^ i.val) =
            MvPolynomial.X (4 : Fin 6) ^ i.val * ∑ j : Fin p7000,
              MvPolynomial.X (5 : Fin 6) ^ (j : ℕ) * ((↑(i.val + 1) : Jets6) * a₀ (g i.succ j)) by
            rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring]
        refine congrArg (MvPolynomial.X (4 : Fin 6) ^ i.val * ·) (Finset.sum_congr rfl fun j _ => ?_)
        rw [map_mul, map_natCast]
      rw [hrew] at hd
      have hsucc : ∀ (i : Fin r) (j : Fin p7000), g i.succ j ∈ R := fun i j => by
        have h1 := ih (by omega) (fun i' j' => (i'.succ.val : MvPolynomial σ BaseField) * g i'.succ j') hd i j
        have hm := (he _).mpr h1
        rw [map_mul, map_natCast, ← MvPolynomial.C_eq_natCast] at hm
        have hne0 : (i.succ.val : BaseField) ≠ 0 := fun hz => by
          have hdvd := (CharP.cast_eq_zero_iff BaseField p7000 i.succ.val).mp hz
          exact absurd (Nat.le_of_dvd (Nat.succ_pos _) hdvd) (not_le_of_gt (by have := i.isLt; omega))
        have hmul := P.mul_mem_left (MvPolynomial.C (i.succ.val : BaseField)⁻¹) hm
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne0, map_one, one_mul] at hmul
        exact (he _).mp hmul
      have h0 : (∑ j : Fin p7000, MvPolynomial.X (5 : Fin 6) ^ (j : ℕ) * a₀ (g 0 j)) ∈ P := by
        rw [Fin.sum_univ_succ] at hg; simp only [Fin.val_zero, pow_zero, one_mul] at hg
        exact (P.add_mem_iff_left (P.sum_mem fun i _ => P.mul_mem_left _ (P.sum_mem fun j _ =>
          P.mul_mem_left _ ((he _).mpr (hsucc i j))))).mp hg
      have hg0 : ∀ j, g 0 j ∈ R := hs5.separate6 (by decide) ha5 ha4 he le_rfl (g 0) h0
      exact Fin.cases hg0 hsucc
  intro f hf k
  have hsum : (∑ i : Fin p7000, MvPolynomial.X (4 : Fin 6) ^ (i : ℕ) *
      ∑ j : Fin p7000, MvPolynomial.X (5 : Fin 6) ^ (j : ℕ) * a₀ (f (finProdFinEquiv (i, j)))) ∈ P := by
    have heq : (∑ i : Fin p7000, MvPolynomial.X (4 : Fin 6) ^ (i : ℕ) *
        ∑ j : Fin p7000, MvPolynomial.X (5 : Fin 6) ^ (j : ℕ) * a₀ (f (finProdFinEquiv (i, j)))) =
        ∑ m : Fin (p7000 * p7000), (MvPolynomial.X (4 : Fin 6) ^ ((finProdFinEquiv.symm m).1 : ℕ) *
          MvPolynomial.X (5 : Fin 6) ^ ((finProdFinEquiv.symm m).2 : ℕ)) * a₀ (f m) := by
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by simp [mul_assoc]
    rwa [heq]
  have hres := houter p7000 le_rfl (fun i j => f (finProdFinEquiv (i, j))) hsum
    (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  rwa [Prod.mk.eta, Equiv.apply_symm_apply] at hres

/-- Spatial inclusion `Fin 4 → Fin 6` (`0, 1, 2, 3` = `Y, Z, E, W`). -/
def front4 : Fin 4 → Fin 6 := fun i => ⟨i.val, by omega⟩

lemma front4_inj : Function.Injective front4 := fun i j h => Fin.ext (by simpa [front4] using congrArg Fin.val h)

lemma fitsProjection6_spatial {D : Bounds6} {I : Finset (Fin 6)} (hI : I.Nonempty)
    {a b : ℕ} (hU : ∀ i ∈ I, D.c i = (box5 3 3, a) ∧ D.b i = b) :
    FitsProjection6 D I front4 := by
  obtain ⟨i0, hi0⟩ := hI
  let T : Set Exponent6 := {0, Finsupp.single 0 1, Finsupp.single 1 1, Finsupp.single 2 1, Finsupp.single 3 1}
  refine ⟨front4_inj, ⟨i0, hi0⟩, layers6 D.c D.b i0, T, fun i hi => ?_, by simp [T], fun j => by fin_cases j <;> simp [T, front4], ?_⟩
  · simp only [layers6, (hU i hi).1, (hU i hi).2, (hU i0 hi0).1, (hU i0 hi0).2]
  · have hstep : ∀ k : ℕ, ∀ m ∈ k • T, m 4 = 0 ∧ m 5 = 0 ∧ m 0 + m 1 + m 2 + m 3 ≤ k ∧
        m 1 + 2 * m 2 + 3 * m 3 ≤ 3 * k := fun k => by
      induction k with
      | zero => intro m hm; rw [zero_smul, Set.mem_zero] at hm; subst hm; simp
      | succ k ih =>
        intro m hm; rw [succ_nsmul] at hm; obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_add.mp hm
        obtain ⟨u4, u5, uq, uj⟩ := ih u hu
        have hv' : v 4 = 0 ∧ v 5 = 0 ∧ v 0 + v 1 + v 2 + v 3 ≤ 1 ∧ v 1 + 2 * v 2 + 3 * v 3 ≤ 3 := by
          rcases hv with rfl | rfl | rfl | rfl | rfl <;> simp
        simp only [Finsupp.add_apply]; omega
    intro m hm; obtain ⟨h4, h5, hq, hj⟩ := hstep 6 m hm
    refine ⟨m, ⟨Finsupp.equivFunOnFinite.symm ![m 0, m 1, m 2, m 3, 0], ?_, ?_⟩, 0, zero_mem_nsmul_lastSlotSet6 _, add_zero m⟩
    · simp only [(hU i0 hi0).1, scaleClass5, scaleCap5, box5, Support5BJ, Set.mem_ofPred_eq]
      simp; omega
    · ext k; fin_cases k
      · change Finsupp.mapDomain Fin.castSucc (Finsupp.equivFunOnFinite.symm ![m 0, m 1, m 2, m 3, 0]) (Fin.castSucc (0 : Fin 5)) = _
        rw [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 5)]; simp
      · change Finsupp.mapDomain Fin.castSucc (Finsupp.equivFunOnFinite.symm ![m 0, m 1, m 2, m 3, 0]) (Fin.castSucc (1 : Fin 5)) = _
        rw [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 5)]; simp
      · change Finsupp.mapDomain Fin.castSucc (Finsupp.equivFunOnFinite.symm ![m 0, m 1, m 2, m 3, 0]) (Fin.castSucc (2 : Fin 5)) = _
        rw [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 5)]; simp
      · change Finsupp.mapDomain Fin.castSucc (Finsupp.equivFunOnFinite.symm ![m 0, m 1, m 2, m 3, 0]) (Fin.castSucc (3 : Fin 5)) = _
        rw [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 5)]; simp
      · change Finsupp.mapDomain Fin.castSucc (Finsupp.equivFunOnFinite.symm ![m 0, m 1, m 2, m 3, 0]) (Fin.castSucc (4 : Fin 5)) = _
        rw [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 5)]; simp [h4]
      · change emb56Exp _ (Fin.last 5) = m (Fin.last 5); rw [emb56Exp_apply_last]; exact h5.symm

lemma size6_X_sub_C_const (c : BaseField) :
    Size6 (Polynomial.X - Polynomial.C (MvPolynomial.C c) : Poly6) (zeroCap5, 0) 1 := by
  refine ⟨(Polynomial.natDegree_sub_le _ _).trans (by simp [Polynomial.natDegree_X, Polynomial.natDegree_C]), fun j a ha => ?_⟩
  have ha0 : a = 0 := by
    by_contra hne
    apply MvPolynomial.mem_support_iff.mp ha
    rw [Polynomial.coeff_sub, MvPolynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
    have h1 : ((if 1 = j then (1 : Poly5s) else 0)).coeff a = 0 := by
      split_ifs
      · rw [MvPolynomial.coeff_one, ite_eq_right (Ne.symm hne)]
      · simp
    have h2 : ((if j = 0 then MvPolynomial.C c else 0) : Poly5s).coeff a = 0 := by
      split_ifs
      · rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hne)]
      · simp
    rw [h1, h2, sub_zero]
  subst ha0; simp [Support5Cap, zeroCap5]

lemma size6_C_X_sub_C (i : Fin 5) (c : BaseField) {C : Cap5} {A0 b : ℕ}
    (hX : (i.val < 4 → 1 ≤ C.1 ∧ i.val ≤ C.2.1 ∧ (i.val = 2 → 1 ≤ C.2.2.1) ∧ (i.val = 3 → 1 ≤ C.2.2.2)) ∧
      (i = 4 → 1 ≤ A0)) :
    Size6 (Polynomial.C (MvPolynomial.X i - MvPolynomial.C c) : Poly6) (C, A0) b := by
  refine ⟨by simp, fun j a ha => ?_⟩
  rw [Polynomial.coeff_C] at ha; split_ifs at ha with hj
  · have hcases : a = Finsupp.single i 1 ∨ a = 0 := by
      by_contra hnot; push Not at hnot
      apply MvPolynomial.mem_support_iff.mp ha
      rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_C,
        ite_eq_right (Ne.symm hnot.1), ite_eq_right (Ne.symm hnot.2), sub_zero]
    rcases hcases with rfl | rfl
    · simp only [Support5Cap, Set.mem_ofPred_eq]
      fin_cases i
      · have h0 := hX.1 (by decide); simp at h0 ⊢; omega
      · have h1' := hX.1 (by decide); simp at h1' ⊢; omega
      · have h2' := hX.1 (by decide); simp at h2' ⊢; omega
      · have h3' := hX.1 (by decide); simp at h3' ⊢; omega
      · have h4' := hX.2 rfl; simp; omega
    · simp [Support5Cap]
  · simp at ha

private lemma cut_dv_eq_cut_dz_pow6 {V : Ideal Poly6} (hV : V.IsPrime) (z0 : BaseField)
    (hg : graph6 parameter5 ∈ V)
    (hz : Polynomial.C (MvPolynomial.X (4 : Fin 5) - MvPolynomial.C z0) ∉ V) :
    let dz : Poly6 := Polynomial.C (MvPolynomial.X (4 : Fin 5) - MvPolynomial.C z0)
    let dv : Poly6 := Polynomial.X - Polynomial.C (MvPolynomial.C (z0 ^ p7000))
    cut V dv = cut V (dz ^ p7000) ∧ dv ∉ V := by
  intro dz dv
  have hpow_eq : dz ^ p7000 = Polynomial.C (parameter5 - MvPolynomial.C (z0 ^ p7000)) := by
    dsimp only [dz]; rw [← map_pow, sub_pow_char_of_commute (p := p7000) (Commute.all _ _), map_pow]; rfl
  have hdiff : dv - dz ^ p7000 = graph6 parameter5 := by
    dsimp only [dv]; rw [hpow_eq, graph6, map_sub]; ring
  refine ⟨le_antisymm ?_ ?_, fun hm => hz (hV.mem_of_pow_mem p7000 ?_)⟩
  · refine sup_le le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    rw [show dv = graph6 parameter5 + dz ^ p7000 by rw [← hdiff]; ring]
    exact (cut V (dz ^ p7000)).add_mem (Ideal.mem_sup_left hg) (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  · refine sup_le le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    rw [show dz ^ p7000 = dv - graph6 parameter5 by rw [← hdiff]; ring]
    exact (cut V dv).sub_mem (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)) (Ideal.mem_sup_left hg)
  · rw [show dz ^ p7000 = dv - graph6 parameter5 by rw [← hdiff]; ring]; exact V.sub_mem hm hg

/-- **Unified `Sky5` Graph-Line Lower Bound (`d6 C = 1`):**
If `graph6 parameter5 ∈ C`, `C ≤ mark6 M F γ`, and `z - z_γ ∉ C`, then cutting `C` by `v - z_γ^p ∈ V1`
gives `(p7000 : ℚ) ≤ mass6 D C {5}`. -/
lemma graph_line6_dim1 {h_fam A_fam : ℕ} {u del} (M : P1.ModelAt h_fam u del) {Γ : Finset K}
    (F : P1.FamilyAt A_fam M Γ) (γ : K) {C : Ideal Poly6} {D : Bounds6}
    (hC : C.IsPrime) (hdim : d6 C = 1) (hB : Bound6 C 1)
    (hg : graph6 parameter5 ∈ C) (hle : C ≤ mark6 M F γ)
    (hz : Polynomial.C (MvPolynomial.X (4 : Fin 5) - MvPolynomial.C (jetPoint5 M F γ 4)) ∉ C)
    (hD5 : leClass5 (zeroCap5, 0) (D.c 5) ∧ 1 ≤ D.b 5) :
    (p7000 : ℚ) ≤ mass6 D C {5} := by
  let z0 := jetPoint5 M F γ 4
  let dz : Poly6 := Polynomial.C (MvPolynomial.X (4 : Fin 5) - MvPolynomial.C z0)
  let dv : Poly6 := Polynomial.X - Polynomial.C (MvPolynomial.C (z0 ^ p7000))
  have hdv_sz : Size6 dv (D.c 5) (D.b 5) := size6_mono hD5.1 hD5.2 (size6_X_sub_C_const (z0 ^ p7000))
  obtain ⟨hcut_eq, hdv_not⟩ := cut_dv_eq_cut_dz_pow6 hC z0 hg hz
  have hdzM : dz ∈ mark6 M F γ := by
    rw [mark6_eq_locus6, mem_locus6_parameter5, specFrob6_C, pointKer5, RingHom.mem_ker]; simp [z0]
  have hmin_dz : (cut C dz).IsMinimalPrime (mark6 M F γ) := by
    refine ⟨⟨mark6_isPrime M F γ, cut_le.mpr ⟨hle, hdzM⟩⟩, fun Q hQ hQM => ?_⟩
    by_contra hne; have hlt := strict_dim6 hQ.1 (mark6_isPrime M F γ) (lt_of_le_not_ge hQM hne)
    rw [dim6_mark6] at hlt
    have := hQ.1; obtain ⟨Q0, hQ0, hQ0Q⟩ := Ideal.exists_minimalPrimes_le hQ.2
    have := next_dim6 hC hz hQ0
    have : d6 Q ≤ d6 Q0 := hQ0Q.eq_or_lt.elim (fun h => by rw [h]) (fun h => (strict_dim6 hQ0.isPrime hQ.1 h).le)
    omega
  obtain ⟨hmin_pow, hcw_pow⟩ := cycleWeight_cut_pow6 hC hz (Bezoutian3Cap7000.prime_p7000.pos) hmin_dz
  have hmin_dv : (cut C dv).IsMinimalPrime (mark6 M F γ) := by rw [hcut_eq]; exact hmin_pow
  have hdiv := divisor_poly6 D C ∅ 5 hC (by decide) (by rw [Finset.card_empty]; exact hB) dv hdv_sz hdv_not
    {mark6 M F γ} id (cycleWeight (cut C dv)) (Set.injOn_id _)
    (fun Q hQ => by rw [Finset.mem_singleton.mp hQ]; exact ⟨hmin_dv, (cycles6 hmin_dv).le⟩)
  rw [Finset.sum_singleton, id_eq, mass6_mark6, mul_one, show insert (5 : Fin 6) ∅ = ({5} : Finset (Fin 6)) from rfl] at hdiv
  refine le_trans ?_ hdiv
  rw [hcut_eq, hcw_pow, Nat.cast_mul]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast cycle6_ge_one hmin_dz)

/-- **Unified `Sky4` Graph-Line Lower Bound (`d6 V = 2`):**
If `graph6 parameter5 ∈ V`, `V ≤ mark6 M F γ`, and `z - z_γ ∉ V`, then cutting `V` by `v - z_γ^p ∈ V1` (slot 5)
and a spatial coordinate `X_i - x_i(γ) ∈ RAY4` (slot 4) gives `(p7000 : ℚ) ≤ mass6 D V {4, 5}`. -/
lemma graph_line6_dim2 {h_fam A_fam : ℕ} {u del} (M : P1.ModelAt h_fam u del) {Γ : Finset K}
    (F : P1.FamilyAt A_fam M Γ) (γ : K) {V : Ideal Poly6} {D : Bounds6}
    (hV : V.IsPrime) (hdim : d6 V = 2) (hB : Bound6 V 2)
    (hg : graph6 parameter5 ∈ V) (hle : V ≤ mark6 M F γ)
    (hz : Polynomial.C (MvPolynomial.X (4 : Fin 5) - MvPolynomial.C (jetPoint5 M F γ 4)) ∉ V)
    (hD4 : leClass5 (box5 3 3, 0) (D.c 4))
    (hD5 : leClass5 (zeroCap5, 0) (D.c 5) ∧ 1 ≤ D.b 5) :
    (p7000 : ℚ) ≤ mass6 D V {4, 5} := by
  let z0 := jetPoint5 M F γ 4
  let dz : Poly6 := Polynomial.C (MvPolynomial.X (4 : Fin 5) - MvPolynomial.C z0)
  let dv : Poly6 := Polynomial.X - Polynomial.C (MvPolynomial.C (z0 ^ p7000))
  have hdv_sz : Size6 dv (D.c 5) (D.b 5) := size6_mono hD5.1 hD5.2 (size6_X_sub_C_const (z0 ^ p7000))
  obtain ⟨hcut_eq, hdv_not⟩ := cut_dv_eq_cut_dz_pow6 hV z0 hg hz
  have hdzM : dz ∈ mark6 M F γ := by
    rw [mark6_eq_locus6, mem_locus6_parameter5, specFrob6_C, pointKer5, RingHom.mem_ker]; simp [z0]
  have := mark6_isPrime M F γ
  obtain ⟨C', hC'min, hC'M⟩ := Ideal.exists_minimalPrimes_le (cut_le.mpr ⟨hle, hdzM⟩)
  have hC'p : C'.IsPrime := hC'min.isPrime
  have hC'dim : d6 C' = 1 := by have := next_dim6 hV hz hC'min; omega
  obtain ⟨hmin_pow, hcw_pow⟩ := cycleWeight_cut_pow6 hV hz (Bezoutian3Cap7000.prime_p7000.pos) hC'min
  have hmin_dv : (cut V dv).IsMinimalPrime C' := by rw [hcut_eq]; exact hmin_pow
  have hBC' : Bound6 C' 1 := after_prime6 hV hB hdv_not hmin_dv.le
  have hcoords : ∃ i : Fin 4, Polynomial.C (MvPolynomial.X i.castSucc - MvPolynomial.C (jetPoint5 M F γ i.castSucc)) ∉ C' := by
    by_contra hall; push Not at hall
    have hleM : mark6 M F γ ≤ C' := by
      intro f hf
      rw [mark6_eq_locus6, mem_locus6_parameter5] at hf
      have hsf_in : Polynomial.C (specFrob6 f) ∈ C' := by
        have hsub : ∀ p : Poly5s, p - MvPolynomial.C (MvPolynomial.eval (jetPoint5 M F γ) p) ∈ C'.comap Polynomial.C := fun p => by
          induction p using MvPolynomial.induction_on with
          | C c => simp
          | add a b ha hb =>
            rw [map_add, map_add, show a + b - (MvPolynomial.C (MvPolynomial.eval (jetPoint5 M F γ) a) +
              MvPolynomial.C (MvPolynomial.eval (jetPoint5 M F γ) b)) =
              (a - MvPolynomial.C (MvPolynomial.eval (jetPoint5 M F γ) a)) +
              (b - MvPolynomial.C (MvPolynomial.eval (jetPoint5 M F γ) b)) by ring]; exact Ideal.add_mem _ ha hb
          | mul_X a j ha =>
            rw [map_mul, MvPolynomial.eval_X, map_mul]
            have hlin : MvPolynomial.X j - MvPolynomial.C (jetPoint5 M F γ j) ∈ C'.comap Polynomial.C := by
              rw [Ideal.mem_comap]; fin_cases j
              · exact hall 0
              · exact hall 1
              · exact hall 2
              · exact hall 3
              · exact hC'min.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self dz))
            have heq : a * MvPolynomial.X j - MvPolynomial.C (MvPolynomial.eval (jetPoint5 M F γ) a) * MvPolynomial.C (jetPoint5 M F γ j) =
                (a - MvPolynomial.C (MvPolynomial.eval (jetPoint5 M F γ) a)) * MvPolynomial.X j +
                MvPolynomial.C (MvPolynomial.eval (jetPoint5 M F γ) a) * (MvPolynomial.X j - MvPolynomial.C (jetPoint5 M F γ j)) := by ring
            rw [heq]; exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_left _ _ hlin)
        have h0 : MvPolynomial.eval (jetPoint5 M F γ) (specFrob6 f) = 0 := RingHom.mem_ker.mp hf
        have h1 := hsub (specFrob6 f); rw [h0, map_zero, sub_zero, Ideal.mem_comap] at h1; exact h1
      have hrem : f - Polynomial.C (specFrob6 f) ∈ Ideal.span {graph6 parameter5} := by
        rw [specFrob6_eq_eval]; exact Ideal.mem_span_singleton.mpr (Polynomial.X_sub_C_dvd_sub_C_eval (p := f) (a := parameter5))
      have hgC' : graph6 parameter5 ∈ C' := hC'min.le (Ideal.mem_sup_left hg)
      exact (C'.sub_mem_iff_left hsf_in).mp ((Ideal.span_singleton_le_iff_mem _).mpr hgC' hrem)
    have heq : C' = mark6 M F γ := le_antisymm hC'M hleM
    have := dim6_mark6 M F γ; rw [← heq] at this; omega
  obtain ⟨i, hi_not⟩ := hcoords
  let dx : Poly6 := Polynomial.C (MvPolynomial.X i.castSucc - MvPolynomial.C (jetPoint5 M F γ i.castSucc))
  have hdx_sz : Size6 dx (D.c 4) (D.b 4) :=
    size6_mono hD4 (Nat.zero_le _) (size6_C_X_sub_C i.castSucc _ ⟨fun _ => by fin_cases i <;> simp [box5], fun h => by exact absurd h (Fin.castSucc_ne_last i)⟩)
  have hdxM : dx ∈ mark6 M F γ := by
    rw [mark6_eq_locus6, mem_locus6_parameter5, specFrob6_C, pointKer5, RingHom.mem_ker]; simp
  have hmin_dx : (cut C' dx).IsMinimalPrime (mark6 M F γ) := by
    refine ⟨⟨mark6_isPrime M F γ, cut_le.mpr ⟨hC'M, hdxM⟩⟩, fun Q hQ hQM => ?_⟩
    by_contra hne; have hlt := strict_dim6 hQ.1 (mark6_isPrime M F γ) (lt_of_le_not_ge hQM hne)
    rw [dim6_mark6] at hlt
    have := hQ.1; obtain ⟨Q0, hQ0, hQ0Q⟩ := Ideal.exists_minimalPrimes_le hQ.2
    have := next_dim6 hC'p hi_not hQ0
    have : d6 Q ≤ d6 Q0 := hQ0Q.eq_or_lt.elim (fun h => by rw [h]) (fun h => (strict_dim6 hQ0.isPrime hQ.1 h).le)
    omega
  have hmassC' : (1 : ℚ) ≤ mass6 D C' {4} := by
    have hdiv := divisor_poly6 D C' ∅ 4 hC'p (by decide) (by rw [Finset.card_empty]; exact hBC') dx hdx_sz hi_not
      {mark6 M F γ} id (cycleWeight (cut C' dx)) (Set.injOn_id _)
      (fun Q hQ => by rw [Finset.mem_singleton.mp hQ]; exact ⟨hmin_dx, (cycles6 hmin_dx).le⟩)
    rw [Finset.sum_singleton, id_eq, mass6_mark6, mul_one, show insert (4 : Fin 6) ∅ = ({4} : Finset (Fin 6)) from rfl] at hdiv
    exact (by exact_mod_cast cycle6_ge_one hmin_dx : (1 : ℚ) ≤ _).trans hdiv
  have hdivV := divisor_poly6 D V {4} 5 hV (by decide) (by rw [Finset.card_singleton]; exact hB) dv hdv_sz hdv_not
    {C'} id (cycleWeight (cut V dv)) (Set.injOn_id _)
    (fun Q hQ => by rw [Finset.mem_singleton.mp hQ]; exact ⟨hmin_dv, (cycles6 hmin_dv).le⟩)
  rw [Finset.sum_singleton, id_eq, show insert (5 : Fin 6) ({4} : Finset (Fin 6)) = {4, 5} by decide] at hdivV
  calc (p7000 : ℚ) = (p7000 : ℚ) * 1 := (mul_one _).symm
    _ ≤ (cycleWeight (cut V dv) C' : ℚ) * mass6 D C' {4} := by
        refine mul_le_mul ?_ hmassC' (by positivity) (Nat.cast_nonneg _)
        rw [hcut_eq, hcw_pow, Nat.cast_mul]
        exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast cycle6_ge_one hC'min)
    _ ≤ mass6 D V {4, 5} := hdivV

/-- Spatial projection ideal `flatIdeal6 W = (liftIdeal6 W) ∩ BaseField[Y, Z, E, W]`. -/
def flatIdeal6 (W : Ideal Poly6) : Ideal (MvPolynomial (Fin 4) BaseField) :=
  (liftIdeal6 W).comap (MvPolynomial.rename front4).toRingHom

lemma flatIdeal6_isPrime {W : Ideal Poly6} (hW : W.IsPrime) : (flatIdeal6 W).IsPrime := by
  have := liftIdeal6_isPrime hW
  exact Ideal.IsPrime.comap (MvPolynomial.rename front4).toRingHom

lemma flatIdeal6_dim_le (W : Ideal Poly6) :
    (MvPolynomial.affineHilbertPolynomial (flatIdeal6 W)).natDegree ≤ d6 W := by
  let φ : MvPolynomial (Fin 4) BaseField ⧸ flatIdeal6 W →ₐ[BaseField] Jets6 ⧸ liftIdeal6 W :=
    Ideal.quotientMapₐ (liftIdeal6 W) (MvPolynomial.rename front4) le_rfl
  exact MvPolynomial.natDegree_affineHilbertPolynomial_le_of_injective φ Ideal.quotientMap_injective

lemma one_le_affineDegree_le2 {σ : Type} [Finite σ] {R : Ideal (MvPolynomial σ BaseField)}
    (hR : R ≠ ⊤) (hd : (MvPolynomial.affineHilbertPolynomial R).natDegree = 1 ∨
      (MvPolynomial.affineHilbertPolynomial R).natDegree = 2) :
    (1 : ℚ) ≤ MvPolynomial.affineDegree R := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (MvPolynomial.eventually_eval_affineHilbertPolynomial R)
  have hpos := MvPolynomial.affineDegree_pos hR
  set H := MvPolynomial.affineHilbertPolynomial R
  rcases hd with h1 | h2
  · have heval (n : ℕ) : H.eval (n : ℚ) = H.coeff 0 + H.coeff 1 * (n : ℚ) := by
      rw [Polynomial.eval_eq_sum_range' (n := 2) (by omega), Finset.sum_range_succ, Finset.sum_range_one]; ring
    have hdeg : MvPolynomial.affineDegree R = H.coeff 1 := by
      rw [MvPolynomial.affineDegree, Polynomial.leadingCoeff]; dsimp only [H] at h1 ⊢; rw [h1]; simp
    set z : ℤ := (MvPolynomial.affineHilbertFunction R (N + 1) : ℤ) - (MvPolynomial.affineHilbertFunction R N : ℤ)
    have hdiff : (z : ℚ) = MvPolynomial.affineDegree R := by
      push_cast [z]; rw [← hN (N + 1) (by omega), ← hN N le_rfl, heval (N + 1), heval N, hdeg, Nat.cast_add, Nat.cast_one]; ring
    have hz : (0 : ℤ) < z := by exact_mod_cast (show (0 : ℚ) < (z : ℚ) by rw [hdiff]; exact hpos)
    rw [← hdiff]; exact_mod_cast (show (1 : ℤ) ≤ z by omega)
  · have heval (n : ℕ) : H.eval (n : ℚ) = H.coeff 0 + H.coeff 1 * (n : ℚ) + H.coeff 2 * (n : ℚ) ^ 2 := by
      rw [Polynomial.eval_eq_sum_range' (n := 3) (by omega), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; ring
    have hdeg : MvPolynomial.affineDegree R = 2 * H.coeff 2 := by
      rw [MvPolynomial.affineDegree, Polynomial.leadingCoeff]; dsimp only [H] at h2 ⊢; rw [h2]; simp [Nat.factorial]
    set z : ℤ := (MvPolynomial.affineHilbertFunction R (N + 2) : ℤ) -
      2 * (MvPolynomial.affineHilbertFunction R (N + 1) : ℤ) + (MvPolynomial.affineHilbertFunction R N : ℤ)
    have hdiff : (z : ℚ) = MvPolynomial.affineDegree R := by
      push_cast [z]; rw [← hN (N + 2) (by omega), ← hN (N + 1) (by omega), ← hN N le_rfl,
        heval (N + 2), heval (N + 1), heval N, hdeg, Nat.cast_add, Nat.cast_add]; norm_num; ring
    have hz : (0 : ℤ) < z := by exact_mod_cast (show (0 : ℚ) < (z : ℚ) by rw [hdiff]; exact hpos)
    rw [← hdiff]; exact_mod_cast (show (1 : ℤ) ≤ z by omega)

lemma flat6_dim_pos_of_two {h_fam A_fam : ℕ} {u del} (M : P1.ModelAt h_fam u del) {Γ : Finset K}
    (F : P1.FamilyAt A_fam M Γ) {W : Ideal Poly6} (hW : W.IsPrime)
    {γ1 γ2 : K} (h1 : γ1 ∈ Γ) (h2 : γ2 ∈ Γ) (hne : γ1 ≠ γ2)
    (hle1 : W ≤ mark6 M F γ1) (hle2 : W ≤ mark6 M F γ2) :
    1 ≤ (MvPolynomial.affineHilbertPolynomial (flatIdeal6 W)).natDegree := by
  by_contra h0; push Not at h0
  have hd0 : (MvPolynomial.affineHilbertPolynomial (flatIdeal6 W)).natDegree = 0 := by omega
  have hFp := flatIdeal6_isPrime hW
  have hfin : Module.Finite BaseField (MvPolynomial (Fin 4) BaseField ⧸ flatIdeal6 W) :=
    MvPolynomial.moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hd0
  have : IsDomain (MvPolynomial (Fin 4) BaseField ⧸ flatIdeal6 W) := Ideal.Quotient.isDomain (flatIdeal6 W)
  have : Algebra.IsIntegral BaseField (MvPolynomial (Fin 4) BaseField ⧸ flatIdeal6 W) := Algebra.IsIntegral.of_finite BaseField _
  have : IsField (MvPolynomial (Fin 4) BaseField ⧸ flatIdeal6 W) := by
    convert isField_of_isIntegral_of_isField' (S := MvPolynomial (Fin 4) BaseField ⧸ flatIdeal6 W) (Field.toIsField BaseField)
  have hmax : (flatIdeal6 W).IsMaximal := Ideal.Quotient.maximal_ideal_iff_isField_quotient _ |>.mpr ‹_›
  have hker (γ : K) (hle : W ≤ mark6 M F γ) :
      flatIdeal6 W ≤ RingHom.ker (MvPolynomial.eval (fun i : Fin 4 => jetPoint5 M F γ i.castSucc)) := fun f hf => by
    rw [RingHom.mem_ker]
    have hm : Polynomial.C (MvPolynomial.rename Fin.castSucc f) ∈ mark6 M F γ := by
      have h1' : MvPolynomial.rename front4 f ∈ liftIdeal6 (mark6 M F γ) := Ideal.map_mono hle hf
      have heq : pack6 BaseField (Polynomial.C (MvPolynomial.rename Fin.castSucc f)) = MvPolynomial.rename front4 f := by
        rw [pack6_C, MvPolynomial.rename_rename]; rfl
      exact mem_pack6.mp (heq.symm ▸ h1')
    rw [mark6_eq_locus6, mem_locus6_parameter5, specFrob6_C, pointKer5, RingHom.mem_ker] at hm
    change MvPolynomial.eval (jetPoint5 M F γ) (MvPolynomial.rename Fin.castSucc f) = 0 at hm
    rw [MvPolynomial.eval_rename] at hm; exact hm
  have hne_top (γ : K) : RingHom.ker (MvPolynomial.eval (fun i : Fin 4 => jetPoint5 M F γ i.castSucc)) ≠ ⊤ :=
    RingHom.ker_ne_top _
  have heq1 := hmax.eq_of_le (hne_top γ1) (hker γ1 hle1)
  have heq2 := hmax.eq_of_le (hne_top γ2) (hker γ2 hle2)
  have hX0 : MvPolynomial.X (0 : Fin 4) - MvPolynomial.C (jetPoint5 M F γ1 0) ∈ flatIdeal6 W := by
    rw [heq1, RingHom.mem_ker]; simp
  rw [heq2, RingHom.mem_ker] at hX0
  simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero] at hX0
  change algebraMap (Polynomial L) BaseField (liftPoly (F.scalar γ2)) =
    algebraMap (Polynomial L) BaseField (liftPoly (F.scalar γ1)) at hX0
  exact hne (F.distinct h2 h1 (Polynomial.map_injective (algebraMap K L) (RingHom.injective _)
    (IsFractionRing.injective (Polynomial L) BaseField hX0))).symm

lemma variesAt5_of_two {h_fam A_fam : ℕ} {u del} (M : P1.ModelAt h_fam u del) {Γ : Finset K}
    (F : P1.FamilyAt A_fam M Γ) {C : Ideal Poly5s} (hC : C.IsPrime)
    {γ1 γ2 : K} (h1 : γ1 ∈ Γ) (h2 : γ2 ∈ Γ) (hne : γ1 ≠ γ2)
    (hle1 : C ≤ pointKer5 (jetPoint5 M F γ1)) (hle2 : C ≤ pointKer5 (jetPoint5 M F γ2)) :
    variesAt5 C 4 ∧ variesAt5 C 0 := by
  have hgo : ∀ i : Fin 5, jetPoint5 M F γ1 i ≠ jetPoint5 M F γ2 i → variesAt5 C i := fun i hne_pt => by
    intro p hp_ne hp_in
    have hlin : ∀ (q : Polynomial BaseField), q ≠ 0 → Polynomial.aeval (MvPolynomial.X i) q ∈ C →
        q.eval (jetPoint5 M F γ1 i) = 0 → MvPolynomial.X i - MvPolynomial.C (jetPoint5 M F γ1 i) ∈ C := by
      intro q
      induction hdeg : q.natDegree using Nat.strong_induction_on generalizing q with
      | ind n ih =>
        intro hq_ne hqC hq_root
        obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hq_root
        have hprod : (MvPolynomial.X i - MvPolynomial.C (jetPoint5 M F γ1 i)) * Polynomial.aeval (MvPolynomial.X i) r ∈ C := by
          have : (MvPolynomial.X i - MvPolynomial.C (jetPoint5 M F γ1 i)) * Polynomial.aeval (MvPolynomial.X i) r =
              Polynomial.aeval (MvPolynomial.X i) q := by rw [hr, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]; rfl
          rwa [this]
        rcases hC.mem_or_mem hprod with hl | hrC
        · exact hl
        · have hr_ne : r ≠ 0 := fun h0 => hq_ne (by rw [hr, h0, mul_zero])
          have hr_deg : r.natDegree < n := by
            rw [← hdeg, hr, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hr_ne, Polynomial.natDegree_X_sub_C]; omega
          have hr_root : r.eval (jetPoint5 M F γ1 i) = 0 := by
            have hev : MvPolynomial.eval (jetPoint5 M F γ1) (Polynomial.aeval (MvPolynomial.X i) r) = 0 := RingHom.mem_ker.mp (hle1 hrC)
            have hfev : ∀ u : Polynomial BaseField, MvPolynomial.eval (jetPoint5 M F γ1) (Polynomial.aeval (MvPolynomial.X i) u) =
                u.eval (jetPoint5 M F γ1 i) := fun u => by
              induction u using Polynomial.induction_on' with
              | add a b ha hb => rw [map_add, map_add, Polynomial.eval_add, ha, hb]
              | monomial d c => simp
            rwa [hfev] at hev
          exact ih r.natDegree hr_deg r rfl hr_ne hrC hr_root
    have hp_root : p.eval (jetPoint5 M F γ1 i) = 0 := by
      have hev : MvPolynomial.eval (jetPoint5 M F γ1) (Polynomial.aeval (MvPolynomial.X i) p) = 0 := RingHom.mem_ker.mp (hle1 hp_in)
      have hfev : ∀ u : Polynomial BaseField, MvPolynomial.eval (jetPoint5 M F γ1) (Polynomial.aeval (MvPolynomial.X i) u) =
          u.eval (jetPoint5 M F γ1 i) := fun u => by
        induction u using Polynomial.induction_on' with
        | add a b ha hb => rw [map_add, map_add, Polynomial.eval_add, ha, hb]
        | monomial d c => simp
      rwa [hfev] at hev
    have hX := hlin p hp_ne hp_in hp_root
    have hev2 : MvPolynomial.eval (jetPoint5 M F γ2) (MvPolynomial.X i - MvPolynomial.C (jetPoint5 M F γ1 i)) = 0 :=
      RingHom.mem_ker.mp (hle2 hX)
    simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero] at hev2
    exact hne_pt hev2.symm
  refine ⟨hgo 4 fun heq => hne ?_, hgo 0 fun heq => hne ?_⟩
  · change algebraMap (Polynomial L) BaseField (Polynomial.C (algebraMap K L (M.label γ1))) =
      algebraMap (Polynomial L) BaseField (Polynomial.C (algebraMap K L (M.label γ2))) at heq
    have h := (algebraMap K L).injective (Polynomial.C_injective (IsFractionRing.injective (Polynomial L) BaseField heq))
    change γ1 - M.shift = γ2 - M.shift at h; exact sub_left_inj.mp h
  · change algebraMap (Polynomial L) BaseField (liftPoly (F.scalar γ1)) =
      algebraMap (Polynomial L) BaseField (liftPoly (F.scalar γ2)) at heq
    exact F.distinct h1 h2 (Polynomial.map_injective (algebraMap K L) (RingHom.injective _)
      (IsFractionRing.injective (Polynomial L) BaseField heq))

def emb45 : MvPolynomial (Fin 4) BaseField →ₐ[BaseField] Poly5s :=
  MvPolynomial.rename Fin.castSucc

def proj54 : Poly5s →ₐ[BaseField] MvPolynomial (Fin 4) BaseField :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3, 0]

def e45 : Poly5s ≃ₐ[BaseField] Polynomial (MvPolynomial (Fin 4) BaseField) :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval ![Polynomial.C (MvPolynomial.X 0), Polynomial.C (MvPolynomial.X 1),
      Polynomial.C (MvPolynomial.X 2), Polynomial.C (MvPolynomial.X 3), Polynomial.X])
    (Polynomial.eval₂AlgHom emb45 (MvPolynomial.X (4 : Fin 5)) (fun _ => Commute.all _ _))
    (by
      apply Polynomial.algHom_ext'
      · apply MvPolynomial.algHom_ext; intro j; fin_cases j <;> simp [emb45]
      · simp)
    (by apply MvPolynomial.algHom_ext; intro k; fin_cases k <;> simp [emb45])

lemma ker_mapRingHom_quotient {R : Type*} [CommRing R] {I : Ideal R} :
    RingHom.ker (Polynomial.mapRingHom (Ideal.Quotient.mk I)) = I.map Polynomial.C := by
  ext p; rw [RingHom.mem_ker, Polynomial.coe_mapRingHom]
  constructor
  · intro h; rw [p.as_sum_range_C_mul_X_pow]
    refine Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ?_)
    have hk := congrArg (fun q : Polynomial (R ⧸ I) => q.coeff k) h
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hk
    exact Ideal.Quotient.eq_zero_iff_mem.mp hk
  · intro hp
    have hcoeff : ∀ q ∈ I.map (Polynomial.C : R →+* Polynomial R), ∀ k, q.coeff k ∈ I := fun q hq => by
      refine Submodule.span_induction ?_ (fun _ => by simp) (fun _ _ _ _ hx hy k => by
        rw [Polynomial.coeff_add]; exact I.add_mem (hx k) (hy k)) (fun a b _ hb k => ?_) hq
      · rintro _ ⟨r, hr, rfl⟩ k; rw [Polynomial.coeff_C]; split_ifs <;> [exact hr; exact I.zero_mem]
      · rw [smul_eq_mul, Polynomial.coeff_mul]; exact I.sum_mem fun uv _ => I.mul_mem_left _ (hb uv.2)
    ext k; rw [Polynomial.coeff_map, Polynomial.coeff_zero, Ideal.Quotient.eq_zero_iff_mem]
    exact hcoeff p hp k

lemma dim_map_C6 {C : Ideal Poly5s} (hC : C.IsPrime) :
    (C.map Polynomial.C).IsPrime ∧ d6 (C.map Polynomial.C) = (MvPolynomial.affineHilbertPolynomial C).natDegree + 1 := by
  have : IsDomain (Poly5s ⧸ C) := Ideal.Quotient.isDomain C
  have hpr : (C.map (Polynomial.C : Poly5s →+* Poly6)).IsPrime := by
    rw [← ker_mapRingHom_quotient]; exact RingHom.ker_isPrime _
  have hXnot : (Polynomial.X : Poly6) ∉ C.map Polynomial.C := by
    intro hm; rw [← ker_mapRingHom_quotient, RingHom.mem_ker, Polynomial.coe_mapRingHom] at hm
    have h1 := congrArg (fun p : Polynomial (Poly5s ⧸ C) => p.coeff 1) hm
    rw [Polynomial.coeff_map, Polynomial.coeff_X_one, Polynomial.coeff_zero, map_one] at h1
    exact one_ne_zero h1
  have hcut_eq : cut (C.map Polynomial.C) Polynomial.X = locus6 0 C := by
    apply le_antisymm
    · refine sup_le (Ideal.map_le_iff_le_comap.mpr fun f hf => by simp [locus6, hf])
        ((Ideal.span_singleton_le_iff_mem _).mpr (by simp [locus6]))
    · intro p hp
      have hsub : p - Polynomial.C (Polynomial.eval 0 p) ∈ Ideal.span {Polynomial.X} :=
        Ideal.mem_span_singleton.mpr (by simpa using Polynomial.X_sub_C_dvd_sub_C_eval (p := p) (a := (0 : Poly5s)))
      have hp0 : Polynomial.eval 0 p ∈ C := by simpa [locus6] using hp
      have : p = Polynomial.C (Polynomial.eval 0 p) + (p - Polynomial.C (Polynomial.eval 0 p)) := by ring
      rw [this]; exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hp0)) (Ideal.mem_sup_right hsub)
  have hloc_pr : (locus6 0 C).IsPrime := by
    have : locus6 0 C = RingHom.ker ((Ideal.Quotient.mk C).comp (Polynomial.evalRingHom 0)) := by
      ext f; simp [locus6, RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
    rw [this]; exact RingHom.ker_isPrime _
  have hmin : (cut (C.map Polynomial.C) Polynomial.X).IsMinimalPrime (locus6 0 C) := by
    rw [hcut_eq]; exact ⟨⟨hloc_pr, le_rfl⟩, fun _ h _ => h.2⟩
  have hloc_dim : d6 (locus6 0 C) = (MvPolynomial.affineHilbertPolynomial C).natDegree := by
    let ev0 : Jets6 →ₐ[BaseField] Poly5s ⧸ C :=
      ((Ideal.Quotient.mkₐ BaseField C).comp (Polynomial.eval₂AlgHom (AlgHom.id BaseField Poly5s) 0
        (fun _ => Commute.all _ _))).comp (pack6 BaseField).symm.toAlgHom
    have hsurj : Function.Surjective ev0 := fun y => by
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
      refine ⟨pack6 BaseField (Polynomial.C f), ?_⟩
      change Ideal.Quotient.mk C (Polynomial.eval 0 ((pack6 BaseField).symm (pack6 BaseField (Polynomial.C f)))) = _
      rw [AlgEquiv.symm_apply_apply, Polynomial.eval_C]
    have hker : RingHom.ker ev0.toRingHom = liftIdeal6 (locus6 0 C) := by
      ext q; obtain ⟨f, rfl⟩ := (pack6 BaseField).surjective q
      rw [RingHom.mem_ker, mem_pack6, locus6]
      change Ideal.Quotient.mk C (Polynomial.eval 0 ((pack6 BaseField).symm (pack6 BaseField f))) = 0 ↔ _
      rw [AlgEquiv.symm_apply_apply, Ideal.Quotient.eq_zero_iff_mem]; rfl
    let eQ := (Ideal.quotientEquivAlgOfEq BaseField hker.symm).trans (Ideal.quotientKerAlgEquivOfSurjective hsurj)
    exact le_antisymm
      (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_injective eQ.toAlgHom eQ.injective)
      (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_injective eQ.symm.toAlgHom eQ.symm.injective)
  exact ⟨hpr, by rw [← next_dim6 hpr hXnot hmin, hloc_dim]⟩

/-- **Case 4 (Pillar `S = C_S.map C`):** `DimLE5 C_S 1`, `S ≤ locus6 parameter5 C_S`,
`cut S X = locus6 0 C_S`, and if `¬ movingAt6 (liftIdeal6 S) 4` then `p7000 * affineDegree (flatIdeal6 S) ≤ mass6 D S {4, 5}`. -/
lemma pillar6_facts {S : Ideal Poly6} (hS : S.IsPrime) (hdimS : d6 S = 2)
    (heq : S = (S.comap Polynomial.C).map Polynomial.C) :
    let C_S := S.comap Polynomial.C
    C_S.IsPrime ∧ DimLE5 C_S 1 ∧ S ≤ locus6 parameter5 C_S ∧
    Polynomial.X ∉ S ∧ cut S Polynomial.X = locus6 0 C_S := by
  intro C_S
  have hCp : C_S.IsPrime := Ideal.IsPrime.comap Polynomial.C
  obtain ⟨_, hdim_map⟩ := dim_map_C6 hCp
  rw [← heq, hdimS] at hdim_map
  have hdim1 : (MvPolynomial.affineHilbertPolynomial C_S).natDegree = 1 := by omega
  have hD1 : DimLE5 C_S 1 := (dimLE5_iff_hilbert_le hCp.ne_top 1).mpr hdim1.le
  have hle_par : S ≤ locus6 parameter5 C_S := by
    rw [heq]; refine Ideal.map_le_iff_le_comap.mpr fun f hf => ?_
    rw [Ideal.mem_comap, mem_locus6_parameter5, specFrob6_C]; exact hf
  have : IsDomain (Poly5s ⧸ C_S) := Ideal.Quotient.isDomain C_S
  have hXnot : (Polynomial.X : Poly6) ∉ S := by
    rw [heq, ← ker_mapRingHom_quotient, RingHom.mem_ker, Polynomial.coe_mapRingHom]; intro hm
    have h1 := congrArg (fun p : Polynomial (Poly5s ⧸ C_S) => p.coeff 1) hm
    rw [Polynomial.coeff_map, Polynomial.coeff_X_one, Polynomial.coeff_zero, map_one] at h1
    exact one_ne_zero h1
  have hcut : cut S Polynomial.X = locus6 0 C_S := by
    rw [heq]; apply le_antisymm
    · refine sup_le (Ideal.map_le_iff_le_comap.mpr fun f hf => by
        simp only [Ideal.mem_comap, locus6, Polynomial.coe_evalRingHom, Polynomial.eval_C]; exact hf)
        ((Ideal.span_singleton_le_iff_mem _).mpr (by simp [locus6]))
    · intro p hp
      have hsub : p - Polynomial.C (Polynomial.eval 0 p) ∈ Ideal.span {Polynomial.X} :=
        Ideal.mem_span_singleton.mpr (by simpa using Polynomial.X_sub_C_dvd_sub_C_eval (p := p) (a := (0 : Poly5s)))
      have hp0 : Polynomial.eval 0 p ∈ C_S := by simpa [locus6] using hp
      rw [show p = Polynomial.C (Polynomial.eval 0 p) + (p - Polynomial.C (Polynomial.eval 0 p)) by ring]
      exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hp0)) (Ideal.mem_sup_right hsub)
  exact ⟨hCp, hD1, hle_par, hXnot, hcut⟩

lemma pillar6_insep {S : Ideal Poly6} {D : Bounds6}
    (hS : S.IsPrime) (hdimS : d6 S = 2) (hBS : Bound6 S 2)
    (heq : S = (S.comap Polynomial.C).map Polynomial.C)
    (hFdim : (MvPolynomial.affineHilbertPolynomial (flatIdeal6 S)).natDegree = 1)
    (hn4 : ¬ movingAt6 (liftIdeal6 S) 4)
    (hD4 : D.c 4 = (box5 3 3, 0) ∧ D.b 4 = 0)
    (hD5 : leClass5 (zeroCap5, 0) (D.c 5) ∧ 1 ≤ D.b 5) :
    (p7000 : ℚ) * MvPolynomial.affineDegree (flatIdeal6 S) ≤ mass6 D S {4, 5} := by
  obtain ⟨hCp, _, _, hXnot, hcut⟩ := pillar6_facts hS hdimS heq
  have := hS
  have hreg : IsLeftRegular (Ideal.Quotient.mk S Polynomial.X) :=
    IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hXnot)
  have hBcut : Bound6 (cut S Polynomial.X) 1 := after_section6 hreg hBS
  have hXsz : Size6 (Polynomial.X : Poly6) (D.c 5) (D.b 5) :=
    size6_mono hD5.1 hD5.2 (by simpa using size6_X_sub_C_const 0)
  have hcut_le : mass6 D (cut S Polynomial.X) {4} ≤ mass6 D S {4, 5} := by
    have h := cut_mass6 D S {4} 5 (by decide) (by rw [Finset.card_singleton]; exact hBS) Polynomial.X hXsz hreg
    rwa [show insert (5 : Fin 6) ({4} : Finset (Fin 6)) = {4, 5} by decide] at h
  have hcomap : ∀ f : MvPolynomial (Fin 4) BaseField,
      MvPolynomial.rename front4 f ∈ liftIdeal6 (cut S Polynomial.X) ↔ f ∈ flatIdeal6 S := fun f => by
    rw [hcut]
    have hpk : MvPolynomial.rename front4 f = pack6 BaseField (Polynomial.C (emb45 f)) := by
      rw [pack6_C, emb45, MvPolynomial.rename_rename]; rfl
    change MvPolynomial.rename front4 f ∈ liftIdeal6 (locus6 0 (S.comap Polynomial.C)) ↔
      MvPolynomial.rename front4 f ∈ liftIdeal6 S
    rw [hpk, mem_pack6, mem_pack6]
    simp [locus6, Ideal.mem_comap]
  have hsimp : simple6 (liftIdeal6 (cut S Polynomial.X)) 4 5 := fun g hg _ => by
    have hsup : liftIdeal6 (cut S Polynomial.X) = liftIdeal6 S ⊔ Ideal.span {MvPolynomial.X (5 : Fin 6)} := by
      rw [cut, liftIdeal6, Ideal.map_sup, Ideal.map_span, Set.image_singleton]
      change liftIdeal6 S ⊔ Ideal.span {pack6 BaseField Polynomial.X} = _
      rw [pack6_X]
    rw [hsup] at hg ⊢
    obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.mp hg
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp ht
    rw [map_add, Derivation.leibniz, MvPolynomial.pderiv_X_of_ne (by decide), smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
    refine Ideal.add_mem _ (Ideal.mem_sup_left (Classical.byContradiction fun h => hn4 ⟨s, hs, h⟩))
      (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨MvPolynomial.pderiv 4 q, rfl⟩))
  have hsep := hsimp.separate6 (by decide) (free_deriv6 fun i => by fin_cases i <;> decide)
    (free_deriv6 fun i => by fin_cases i <;> decide) hcomap le_rfl
  have hfits : FitsProjection6 D {4} front4 :=
    fitsProjection6_spatial ⟨4, by simp⟩ (fun i hi => by rw [Finset.mem_singleton.mp hi]; exact hD4)
  exact (hsep.price hfits (by simpa using hBcut) (by simpa using hFdim)).trans hcut_le


end PowerRayAndGeo6Sec

end SuiteTower6

end
end Koala7065.QuadRouteSuite

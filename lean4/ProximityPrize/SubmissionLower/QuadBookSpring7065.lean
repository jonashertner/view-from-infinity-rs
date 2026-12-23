import ProximityPrize.SubmissionLower.QuadBookSpringCore7065

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

/-!
# 4D Order-3 `BookSpring` Isolation & `plain5` Pricing (`QuadBookSpring7065.lean`)

Implements the 4D Order-3 `BookSpring` curve isolation and pricing engine on `Poly4Z` / `Poly5s`:
1. Exact 4D combinatorial lower bounds `card4BJDiff11` (two-face boundary difference for
   `Q_1` avoiding `Q_0` when `deg(Q_0) >= 1` and `idx(Q_0) >= 1`) and `cardYW`
   (the `(Y, X_t)` monomial lattice for `Q_2` under `alone4`).
2. `alone4 (P : Ideal Poly4Z) (n : ℕ)` and Branch 1 (`¬ alone4`):
   - `plain5`, `scalarMap5`, `scalarCurve5`, `clear_line5`, `finrank_le_curveDeg5_Y0`,
     `projection5_aux`, `scalar5_isolated`, `plain5_price`, and `plain5_price_cap`
     wired directly into `IsolatedJet33J7065.filtered_jet_7065 false false false`.
3. Branch 2 (`alone4 P D_Y`):
   - `q1_avoid_of_alone` (uses `deg(Q_0) >= 1` and `idx(Q_0) >= 1` to drop `(B1, J1)` to `(B1-1, J1-1)`).
   - `q2_avoid_yw_of_alone` & `bound4_step_yw_of_alone` (the `(Y, X_t)` transcendence lemma
     via `exists_isTranscendenceBasis_between` + `IsAlgebraic.trans`).
   - `compress4_cover` (wires `QuadBookSpringCore7065.count_bound` on the `Support5BJ4 j_step 3`
     Veronese chart into `Cover4BJ (d * j_step) (d * 3) P`).
   - `Cover4BJ.replace_three_of_alone` and unified `bookspring_price_7065` closing both branches
     directly into `IsolatedJet33J7065.{filtered_jet_7065, isolated_jet_33J_7065}`!
-/

namespace Koala7065.QuadBookSpring

noncomputable section

open Finset MvPolynomial Module
open K1 (K)
open K1_14 (L liftPoly)
open Koala7000.IsolatedJet22J (BaseField RatZ p7000)
open Koala7054.Slim.Wide (Wider)
open Koala7065.QuadJetBase (Poly5s Cap5 Class5 Chamber5 addCap5 scaleCap5 scaleClass5 leCap5 leClass5
  zeroCap5 zeroClass5 unitCap5 unitClass5 Y0Class5 UClass5 chamber5_unit chamber5_zero
  chamber5_Y0 chamber5_U chamber5_add chamber5_scale Support5Cap HasCap5 Support5BJ4
  Support5BJ4_finite zero_mem_Support5BJ4 hasCap5_X_0 hasCap5_X_1 hasCap5_X_2 hasCap5_X_3
  hasCap5_X_4 jetPoint5 b7065 n7065)
open Koala7065.Bezout5Cap (DimLE5 dimLE5_bot dimLE5_of_le dimLE5_after_section dimLE5_iff_hilbert_le
  MV4 MV4Z I5 I5Tuple CoversCoords5 mixedDeg5 mixedDeg5_bot_eq_I5 mixedDeg5_nonneg
  properCut5_poly5 mixedDeg5_empty_eq_finrank curveDeg5 curveDeg5_nonneg curveDeg5_scale
  curveDeg5_mono deg5Cap deg5Cap_eq_curveDeg5)
open Koala7065.IsolatedJet33J (Poly4Z toPoly4Z toPoly4Z_injective toPoly4Z_aeval_X4
  poly5SubmonoidZ isLocalization_poly4Z lamMode1_5 Kcost1_5 IsolatedCurve33J_7065
  filteredJet5 filtered_jet_7065 isolated_jet_33J_7065 bound4 finish4
  room4BJ room4BJ_iff rows4BJ count4BJ finrank_room4BJ first_row4BJ second4BJ
  prime_part4 pair_bound4 mem_room4BJ_iff product_room4BJ room4BJ_dvd
  Cover4BJ bound4.stepBJ exists_two_algIndep_coords4
  sumSet4 sumSet4_subset_support5BJ4 support5BJ4_subset_sumSet4_step3
  pull4)
open Koala7065.QuadSlim (box5 chamber5_box5 idx4 idx4_le td4_le)
open scoped Classical BigOperators Pointwise

local instance : Field BaseField := inferInstance
local instance : CommRing Poly5s := inferInstance
local instance : CommRing Poly4Z := inferInstance
local instance : Infinite RatZ :=
  Infinite.of_injective _ (IsFractionRing.injective (Polynomial BaseField) RatZ)
local instance : CharP RatZ p7000 := Bezoutian3Cap7000.charP_ratZ
local instance : Infinite BaseField :=
  Infinite.of_injective _ (IsFractionRing.injective (Polynomial L) BaseField)

/-! ### Section 1: `alone4`, Two-Face Difference `card4BJDiff11`, and `(Y, X_t)` Count `cardYW` -/

/-- No nonzero `Y`-only polynomial of degree at most `n` lies in `P : Ideal Poly4Z`. -/
def alone4 (P : Ideal Poly4Z) (n : ℕ) : Prop :=
  ∀ f ∈ room4BJ n 0, f ∈ P → f = 0

lemma alone4_mono {P : Ideal Poly4Z} {m n : ℕ} (hmn : m ≤ n) (h : alone4 P n) : alone4 P m := by
  intro f hf hP
  refine h f (fun a ha => ?_) hP
  have ha' := room4BJ_iff.mp hf a ha
  simp only [Support5BJ4, Set.mem_ofPred_eq] at ha' ⊢
  omega

/-- Exact count of the two disjoint boundary faces of `Support5BJ4 B J \ Support5BJ4 (B-1) (J-1)`
for `1 <= J <= B`:
- Face 1 (`y+z+e+w = B`, `z+2e+3w <= J`),
- Face 2 (`y+z+e+w <= B - 1`, `z+2e+3w = J`). -/
def card4BJDiff11 (B J : ℕ) : ℕ :=
  if B < 1 ∨ J < 1 ∨ B < J then 0
  else
    let face1 := ∑ w ∈ Finset.range (J / 3 + 1),
      let rem := J - 3 * w
      let ne := rem / 2 + 1
      ne * (rem + 1) - ne * (ne - 1)
    let face2 := ∑ w ∈ Finset.range (J / 3 + 1),
      let rem := J - 3 * w
      ∑ e ∈ Finset.range (rem / 2 + 1),
        let z := rem - 2 * e
        let s := z + e + w
        if s ≤ B - 1 then B - s else 0
    face1 + face2

private lemma sum_ze_count (rem : ℕ) :
    (∑ e ∈ Finset.range (rem / 2 + 1), (rem - 2 * e + 1)) =
      (rem / 2 + 1) * (rem + 1) - (rem / 2 + 1) * (rem / 2) := by
  have haux : ∀ k : ℕ, 2 * k ≤ rem →
      (∑ e ∈ Finset.range (k + 1), (rem - 2 * e + 1)) + (k + 1) * k = (k + 1) * (rem + 1) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have ih' := ih (by omega)
      have hle : 2 * (k + 1) ≤ rem := hk
      have h1 : rem - 2 * (k + 1) + 1 + 2 * (k + 1) = rem + 1 := by omega
      nlinarith only [ih', h1]
  have h2 := haux (rem / 2) (by omega)
  omega

private lemma single4_eval (a b c d : ℕ) :
    let m : Fin 4 →₀ ℕ :=
      Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c + Finsupp.single 3 d
    m 0 = a ∧ m 1 = b ∧ m 2 = c ∧ m 3 = d := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp

/-- Exact disjoint-face lower bound `count4BJ (B - 1) (J - 1) + card4BJDiff11 B J ≤ count4BJ B J`. -/
theorem card4BJDiff11_add_le {B J : ℕ} (hB : 1 ≤ B) (hJ : 1 ≤ J) (hJB : J ≤ B) :
    count4BJ (B - 1) (J - 1) + card4BJDiff11 B J ≤ count4BJ B J := by
  classical
  have hfin : (Support5BJ4 B J).Finite := Support5BJ4_finite B J
  have hfin_sub : (Support5BJ4 (B - 1) (J - 1)).Finite := Support5BJ4_finite (B - 1) (J - 1)
  let S := hfin.toFinset
  let S0 := hfin_sub.toFinset
  let F1 := S.filter fun m => m 0 + m 1 + m 2 + m 3 = B
  let F2 := S.filter fun m => m 0 + m 1 + m 2 + m 3 ≤ B - 1 ∧ m 1 + 2 * m 2 + 3 * m 3 = J
  have hS0_sub : S0 ⊆ S := by
    intro m hm
    have hm' := hfin_sub.mem_toFinset.mp hm
    rw [Set.Finite.mem_toFinset]
    simp only [Support5BJ4, Set.mem_ofPred_eq] at hm' ⊢
    omega
  have hdisj01 : Disjoint S0 F1 := by
    rw [Finset.disjoint_left]
    intro m hm0 hm1
    have h0 := hfin_sub.mem_toFinset.mp hm0
    have h1 := (Finset.mem_filter.mp hm1).2
    simp only [Support5BJ4, Set.mem_ofPred_eq] at h0
    omega
  have hdisj02 : Disjoint S0 F2 := by
    rw [Finset.disjoint_left]
    intro m hm0 hm2
    have h0 := hfin_sub.mem_toFinset.mp hm0
    have h2 := (Finset.mem_filter.mp hm2).2
    simp only [Support5BJ4, Set.mem_ofPred_eq] at h0
    omega
  have hdisj12 : Disjoint F1 F2 := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    have h1 := (Finset.mem_filter.mp hm1).2
    have h2 := (Finset.mem_filter.mp hm2).2
    omega
  have hunion_sub : S0 ∪ (F1 ∪ F2) ⊆ S :=
    Finset.union_subset hS0_sub (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hcard_le : S0.card + (F1.card + F2.card) ≤ S.card := by
    rw [← Finset.card_union_of_disjoint hdisj12,
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj01, hdisj02⟩)]
    exact Finset.card_le_card hunion_sub
  -- Compute `F1.card`
  have hF1_card : F1.card = ∑ w ∈ Finset.range (J / 3 + 1),
      let rem := J - 3 * w
      let ne := rem / 2 + 1
      ne * (rem + 1) - ne * (ne - 1) := by
    let idx1 := (Finset.range (J / 3 + 1)).sigma fun w =>
      (Finset.range ((J - 3 * w) / 2 + 1)).sigma fun e =>
        Finset.range (J - 3 * w - 2 * e + 1)
    have hbij : F1.card = idx1.card := by
      symm
      refine Finset.card_bij
        (fun x _ => Finsupp.single 0 (B - (x.2.2 + x.2.1 + x.1)) +
          Finsupp.single 1 x.2.2 + Finsupp.single 2 x.2.1 + Finsupp.single 3 x.1) ?_ ?_ ?_
      · intro x hx
        simp only [idx1, Finset.mem_sigma, Finset.mem_range] at hx
        obtain ⟨hw, he, hz⟩ := hx
        rw [Finset.mem_filter, Set.Finite.mem_toFinset]
        obtain ⟨hm0, hm1, hm2, hm3⟩ := single4_eval (B - (x.2.2 + x.2.1 + x.1)) x.2.2 x.2.1 x.1
        simp only [Support5BJ4, Set.mem_ofPred_eq, hm0, hm1, hm2, hm3]
        have : x.2.2 + x.2.1 + x.1 ≤ J := by omega
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · intro x hx y hy heq
        simp only [idx1, Finset.mem_sigma, Finset.mem_range] at hx hy
        rcases x with ⟨w1, e1, z1⟩; rcases y with ⟨w2, e2, z2⟩
        obtain ⟨_, hx1, hx2, hx3⟩ := single4_eval (B - (z1 + e1 + w1)) z1 e1 w1
        obtain ⟨_, hy1, hy2, hy3⟩ := single4_eval (B - (z2 + e2 + w2)) z2 e2 w2
        have h1 : z1 = z2 := by simpa [hx1, hy1] using DFunLike.congr_fun heq (1 : Fin 4)
        have h2 : e1 = e2 := by simpa [hx2, hy2] using DFunLike.congr_fun heq (2 : Fin 4)
        have h3 : w1 = w2 := by simpa [hx3, hy3] using DFunLike.congr_fun heq (3 : Fin 4)
        subst h1; subst h2; subst h3; rfl
      · intro m hm
        rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hm
        obtain ⟨⟨hsum, hjet⟩, hEqB⟩ := hm
        refine ⟨⟨m 3, ⟨m 2, m 1⟩⟩, ?_, ?_⟩
        · simp only [idx1, Finset.mem_sigma, Finset.mem_range]; omega
        · ext i; fin_cases i <;> (simp; try omega)
    rw [hbij]
    simp only [idx1, Finset.card_sigma, Finset.card_range]
    refine Finset.sum_congr rfl fun w _ => ?_
    simpa [Nat.add_sub_cancel] using sum_ze_count (J - 3 * w)
  -- Compute `F2.card`
  have hF2_card : F2.card = ∑ w ∈ Finset.range (J / 3 + 1),
      let rem := J - 3 * w
      ∑ e ∈ Finset.range (rem / 2 + 1),
        let z := rem - 2 * e
        let s := z + e + w
        if s ≤ B - 1 then B - s else 0 := by
    let idx2 := (Finset.range (J / 3 + 1)).sigma fun w =>
      (Finset.range ((J - 3 * w) / 2 + 1)).sigma fun e =>
        Finset.range (if (J - 3 * w - 2 * e) + e + w ≤ B - 1 then
          B - ((J - 3 * w - 2 * e) + e + w) else 0)
    have hbij : F2.card = idx2.card := by
      symm
      refine Finset.card_bij
        (fun x _ => Finsupp.single 0 x.2.2 +
          Finsupp.single 1 (J - 3 * x.1 - 2 * x.2.1) +
          Finsupp.single 2 x.2.1 + Finsupp.single 3 x.1) ?_ ?_ ?_
      · intro x hx
        simp only [idx2, Finset.mem_sigma, Finset.mem_range] at hx
        obtain ⟨hw, he, hy⟩ := hx
        split_ifs at hy with hs
        · rw [Finset.mem_filter, Set.Finite.mem_toFinset]
          obtain ⟨hm0, hm1, hm2, hm3⟩ := single4_eval x.2.2 (J - 3 * x.1 - 2 * x.2.1) x.2.1 x.1
          simp only [Support5BJ4, Set.mem_ofPred_eq, hm0, hm1, hm2, hm3]
          refine ⟨⟨by omega, by omega⟩, by omega, by omega⟩
        · omega
      · intro x hx y hy heq
        rcases x with ⟨w1, e1, y1⟩; rcases y with ⟨w2, e2, y2⟩
        obtain ⟨hx0, _, hx2, hx3⟩ := single4_eval y1 (J - 3 * w1 - 2 * e1) e1 w1
        obtain ⟨hy0, _, hy2, hy3⟩ := single4_eval y2 (J - 3 * w2 - 2 * e2) e2 w2
        have h0 : y1 = y2 := by simpa [hx0, hy0] using DFunLike.congr_fun heq (0 : Fin 4)
        have h2 : e1 = e2 := by simpa [hx2, hy2] using DFunLike.congr_fun heq (2 : Fin 4)
        have h3 : w1 = w2 := by simpa [hx3, hy3] using DFunLike.congr_fun heq (3 : Fin 4)
        subst h0; subst h2; subst h3; rfl
      · intro m hm
        rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hm
        obtain ⟨⟨hsum, hjet⟩, hlt, hEqJ⟩ := hm
        have hm1 : m 1 = J - 3 * m 3 - 2 * m 2 := by omega
        have hs : (J - 3 * m 3 - 2 * m 2) + m 2 + m 3 ≤ B - 1 := by omega
        refine ⟨⟨m 3, ⟨m 2, m 0⟩⟩, ?_, ?_⟩
        · simp only [idx2, Finset.mem_sigma, Finset.mem_range, ite_eq_left hs]; omega
        · ext i; fin_cases i <;> (simp; try omega)
    rw [hbij]
    simp only [idx2, Finset.card_sigma, Finset.card_range]
  have hcond : ¬ (B < 1 ∨ J < 1 ∨ B < J) := by omega
  have hS_eq : S.card = count4BJ B J := by
    rw [count4BJ, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hS0_eq : S0.card = count4BJ (B - 1) (J - 1) := by
    rw [count4BJ, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  rw [card4BJDiff11, ite_eq_right hcond, ← hS_eq, ← hS0_eq, ← hF1_card, ← hF2_card]
  exact hcard_le

/-- 2-variable exponent set `{(i, j) : i + j <= B2 ∧ j <= J2 / 3}` for `(Y, X_t)` cuts under `alone4`. -/
def ywSet (B2 J2 : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (B2 + 1)) ×ˢ (Finset.range (J2 / 3 + 1))).filter fun p => p.1 + p.2 ≤ B2

/-- Closed-form cardinality of `ywSet B2 J2` for `J2 <= B2`. -/
def cardYW (B2 J2 : ℕ) : ℕ :=
  (J2 / 3 + 1) * (B2 + 1) - (J2 / 3) * (J2 / 3 + 1) / 2

lemma card_ywSet_eq {B2 J2 : ℕ} (hJB : J2 ≤ B2) : (ywSet B2 J2).card = cardYW B2 J2 := by
  have hk : J2 / 3 ≤ B2 := by omega
  have haux : ∀ k : ℕ, k ≤ B2 →
      (((Finset.range (B2 + 1)) ×ˢ (Finset.range (k + 1))).filter fun p => p.1 + p.2 ≤ B2).card =
        (k + 1) * (B2 + 1) - k * (k + 1) / 2 := by
    intro k hk'
    have hbij : (((Finset.range (B2 + 1)) ×ˢ (Finset.range (k + 1))).filter fun p => p.1 + p.2 ≤ B2).card =
        ∑ j ∈ Finset.range (k + 1), (B2 + 1 - j) := by
      have hsig : ((Finset.range (k + 1)).sigma fun j => Finset.range (B2 + 1 - j)).card =
          ∑ j ∈ Finset.range (k + 1), (B2 + 1 - j) := by
        simp [Finset.card_sigma, Finset.card_range]
      rw [← hsig]
      refine Finset.card_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        simp only [Finset.mem_sigma, Finset.mem_range]; omega
      · intro p _ q _ heq
        rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        exact Prod.ext heq.2 heq.1
      · intro x hx
        simp only [Finset.mem_sigma, Finset.mem_range] at hx
        refine ⟨(x.2, x.1), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
    rw [hbij]
    have hsum : ∀ n : ℕ, n ≤ B2 →
        2 * (∑ j ∈ Finset.range (n + 1), (B2 + 1 - j)) + n * (n + 1) = 2 * ((n + 1) * (B2 + 1)) := by
      intro n hn
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ]
        have ih' := ih (by omega)
        have h1 : B2 + 1 - (n + 1) + (n + 1) = B2 + 1 := by omega
        nlinarith only [ih', h1]
    have hs := hsum k hk'
    have heven : 2 ∣ k * (k + 1) := Nat.even_mul_succ_self k |>.two_dvd
    have h2 : 2 * (k * (k + 1) / 2) = k * (k + 1) := Nat.mul_div_cancel' heven
    omega
  exact haux (J2 / 3) hk

/-! ### Section 2: Branch 1 (`¬ alone4`) -> `plain5_price` -> `filtered_jet_7065 false false false` -/

/-- Pure `Y`-degree 5-cap `(n, 0, 0, 0)` with zero jet-derivative weight (`J = 0`). -/
def plain5 (n : ℕ) : Cap5 := box5 n 0

lemma chamber5_plain5 (n : ℕ) : Chamber5 (plain5 n) := Nat.zero_le n

/-- Retraction `Poly5s →ₐ[BaseField] Poly5s` zeroing `Z, E, W` (`X 1, X 2, X 3`) and keeping `Y, z`. -/
def scalarMap5 : Poly5s →ₐ[BaseField] Poly5s :=
  MvPolynomial.aeval ![MvPolynomial.X 0, 0, 0, 0, MvPolynomial.X 4]

/-- Plane scalar curve `⟨f, Z, E, W⟩ ≤ Poly5s` generated by a `(Y, z)` polynomial `f`. -/
def scalarCurve5 (f : Poly5s) : Ideal Poly5s :=
  Ideal.span ({f, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3} : Set Poly5s)

private lemma sup_exp5 {P : Poly5s} {m : Fin 5 →₀ ℕ} (hm : m ∈ P.support) (i : Fin 5) :
    m i ≤ P.degreeOf i := by
  rw [MvPolynomial.degreeOf_eq_sup]
  exact Finset.le_sup (f := fun t : Fin 5 →₀ ℕ => t i) hm

lemma scalar5_fixed {P : Poly5s} (h1 : P.degreeOf 1 = 0) (h2 : P.degreeOf 2 = 0)
    (h3 : P.degreeOf 3 = 0) : scalarMap5 P = P := by
  conv_lhs => rw [P.as_sum, map_sum]
  conv_rhs => rw [P.as_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have ha : m 1 = 0 := Nat.eq_zero_of_le_zero ((sup_exp5 hm 1).trans h1.le)
  have hb : m 2 = 0 := Nat.eq_zero_of_le_zero ((sup_exp5 hm 2).trans h2.le)
  have hc : m 3 = 0 := Nat.eq_zero_of_le_zero ((sup_exp5 hm 3).trans h3.le)
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro i; simp),
    Fin.prod_univ_five, ha, hb, hc]
  simp [scalarMap5, MvPolynomial.algebraMap_eq]

private lemma scalar5_X (f : Poly5s) (i : Fin 5) :
    MvPolynomial.X i - scalarMap5 (MvPolynomial.X i) ∈ scalarCurve5 f := by
  have h1 : MvPolynomial.X (1 : Fin 5) ∈ scalarCurve5 f := Ideal.subset_span (by simp)
  have h2 : MvPolynomial.X (2 : Fin 5) ∈ scalarCurve5 f := Ideal.subset_span (by simp)
  have h3 : MvPolynomial.X (3 : Fin 5) ∈ scalarCurve5 f := Ideal.subset_span (by simp)
  fin_cases i <;> simp [scalarMap5, h1, h2, h3]

private lemma vanish_scalar5 (f P : Poly5s) : P - scalarMap5 P ∈ scalarCurve5 f := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [scalarMap5]
  | add p q hp hq => rw [map_add, add_sub_add_comm]; exact Ideal.add_mem _ hp hq
  | mul_X p k hp =>
    rw [map_mul]
    convert Ideal.add_mem (scalarCurve5 f) (Ideal.mul_mem_right (MvPolynomial.X k) _ hp)
      (Ideal.mul_mem_left _ (scalarMap5 p) (scalar5_X f k)) using 1
    ring

lemma scalar5_mem {f : Poly5s} (hfix : scalarMap5 f = f) (Q : Poly5s) :
    Q ∈ scalarCurve5 f ↔ f ∣ scalarMap5 Q := by
  constructor
  · intro h
    have hle : scalarCurve5 f ≤ Ideal.comap scalarMap5.toRingHom (Ideal.span {f}) := by
      rw [scalarCurve5, Ideal.span_le]
      rintro q (rfl | rfl | rfl | rfl) <;> rw [SetLike.mem_coe, Ideal.mem_comap]
      · exact Ideal.mem_span_singleton.mpr (by rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hfix])
      · simp [scalarMap5]
      · simp [scalarMap5]
      · simp [scalarMap5]
    exact Ideal.mem_span_singleton.mp (hle h)
  · rintro ⟨u, hu⟩
    have hf : f ∈ scalarCurve5 f := Ideal.subset_span (by simp)
    have hm : scalarMap5 Q ∈ scalarCurve5 f := by rw [hu]; exact Ideal.mul_mem_right u _ hf
    simpa using Ideal.add_mem _ (vanish_scalar5 f Q) hm

lemma scalar5_prime {f : Poly5s} (hf : Irreducible f) (hfix : scalarMap5 f = f) :
    (scalarCurve5 f).IsPrime := by
  have hp := UniqueFactorizationMonoid.irreducible_iff_prime.mp hf
  constructor
  · intro htop
    have hu := (scalar5_mem hfix 1).mp (by rw [htop]; trivial)
    rw [map_one] at hu
    exact hf.not_isUnit (isUnit_of_dvd_one hu)
  · intro a b hab
    rw [scalar5_mem hfix, map_mul] at hab
    rw [scalar5_mem hfix, scalar5_mem hfix]
    exact hp.dvd_or_dvd hab

lemma scalar5_cap {f : Poly5s} (h1 : f.degreeOf 1 = 0) (h2 : f.degreeOf 2 = 0)
    (h3 : f.degreeOf 3 = 0) :
    HasCap5 f (plain5 (f.degreeOf 0), f.degreeOf 4) := by
  intro m hm
  have ha : m 1 = 0 := Nat.eq_zero_of_le_zero ((sup_exp5 hm 1).trans h1.le)
  have hb : m 2 = 0 := Nat.eq_zero_of_le_zero ((sup_exp5 hm 2).trans h2.le)
  have hc : m 3 = 0 := Nat.eq_zero_of_le_zero ((sup_exp5 hm 3).trans h3.le)
  simp [Support5Cap, plain5, box5, ha, hb, hc, sup_exp5 hm 0, sup_exp5 hm 4]

private lemma prime_X_span5 :
    (Ideal.span ({MvPolynomial.X (1 : Fin 5)} : Set Poly5s)).IsPrime ∧
    (Ideal.span ({MvPolynomial.X (1 : Fin 5), MvPolynomial.X 2} : Set Poly5s)).IsPrime ∧
    (Ideal.span ({MvPolynomial.X (1 : Fin 5), MvPolynomial.X 2, MvPolynomial.X 3} : Set Poly5s)).IsPrime := by
  have h1 : (Ideal.span ({MvPolynomial.X (1 : Fin 5)} : Set Poly5s)).IsPrime :=
    (Ideal.span_singleton_prime (MvPolynomial.X_ne_zero 1)).mpr MvPolynomial.prime_X
  have h2 : (Ideal.span ({MvPolynomial.X (1 : Fin 5), MvPolynomial.X 2} : Set Poly5s)).IsPrime := by
    let φ2 : Poly5s →ₐ[BaseField] MvPolynomial (Fin 3) BaseField :=
      MvPolynomial.aeval ![MvPolynomial.X 0, 0, 0, MvPolynomial.X 1, MvPolynomial.X 2]
    have hker : RingHom.ker φ2.toRingHom =
        Ideal.span ({MvPolynomial.X (1 : Fin 5), MvPolynomial.X 2} : Set Poly5s) := by
      apply le_antisymm
      · intro p hp
        let ψ2 : MvPolynomial (Fin 3) BaseField →ₐ[BaseField] Poly5s :=
          MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 3, MvPolynomial.X 4]
        have hdiff : ∀ q : Poly5s, q - ψ2 (φ2 q) ∈
            Ideal.span ({MvPolynomial.X (1 : Fin 5), MvPolynomial.X 2} : Set Poly5s) := fun q => by
          induction q using MvPolynomial.induction_on with
          | C r => simp [φ2, ψ2]
          | add a b ha hb => rw [map_add, map_add, add_sub_add_comm]; exact Ideal.add_mem _ ha hb
          | mul_X a k ha =>
            rw [map_mul, map_mul]
            have hx : MvPolynomial.X k - ψ2 (φ2 (MvPolynomial.X k)) ∈
                Ideal.span ({MvPolynomial.X (1 : Fin 5), MvPolynomial.X 2} : Set Poly5s) := by
              fin_cases k <;> simp [φ2, ψ2]
              · exact Ideal.subset_span (by simp)
              · exact Ideal.subset_span (by simp)
            convert Ideal.add_mem _ (Ideal.mul_mem_right (MvPolynomial.X k) _ ha)
              (Ideal.mul_mem_left _ (ψ2 (φ2 a)) hx) using 1
            ring
        have h0 : φ2 p = 0 := RingHom.mem_ker.mp hp
        have hd := hdiff p
        rw [h0, map_zero, sub_zero] at hd; exact hd
      · rw [Ideal.span_le]
        rintro q (rfl | rfl) <;> simp [φ2]
    rw [← hker]
    exact RingHom.ker_isPrime φ2.toRingHom
  have h3 : (Ideal.span ({MvPolynomial.X (1 : Fin 5), MvPolynomial.X 2, MvPolynomial.X 3} : Set Poly5s)).IsPrime := by
    let φ3 : Poly5s →ₐ[BaseField] MvPolynomial (Fin 2) BaseField :=
      MvPolynomial.aeval ![MvPolynomial.X 0, 0, 0, 0, MvPolynomial.X 1]
    have hker : RingHom.ker φ3.toRingHom =
        Ideal.span ({MvPolynomial.X (1 : Fin 5), MvPolynomial.X 2, MvPolynomial.X 3} : Set Poly5s) := by
      apply le_antisymm
      · intro p hp
        let ψ3 : MvPolynomial (Fin 2) BaseField →ₐ[BaseField] Poly5s :=
          MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 4]
        have hdiff : ∀ q : Poly5s, q - ψ3 (φ3 q) ∈
            Ideal.span ({MvPolynomial.X (1 : Fin 5), MvPolynomial.X 2, MvPolynomial.X 3} : Set Poly5s) := fun q => by
          induction q using MvPolynomial.induction_on with
          | C r => simp [φ3, ψ3]
          | add a b ha hb => rw [map_add, map_add, add_sub_add_comm]; exact Ideal.add_mem _ ha hb
          | mul_X a k ha =>
            rw [map_mul, map_mul]
            have hx : MvPolynomial.X k - ψ3 (φ3 (MvPolynomial.X k)) ∈
                Ideal.span ({MvPolynomial.X (1 : Fin 5), MvPolynomial.X 2, MvPolynomial.X 3} : Set Poly5s) := by
              fin_cases k <;> simp [φ3, ψ3]
              · exact Ideal.subset_span (by simp)
              · exact Ideal.subset_span (by simp)
              · exact Ideal.subset_span (by simp)
            convert Ideal.add_mem _ (Ideal.mul_mem_right (MvPolynomial.X k) _ ha)
              (Ideal.mul_mem_left _ (ψ3 (φ3 a)) hx) using 1
            ring
        have h0 : φ3 p = 0 := RingHom.mem_ker.mp hp
        have hd := hdiff p
        rw [h0, map_zero, sub_zero] at hd; exact hd
      · rw [Ideal.span_le]
        rintro q (rfl | rfl | rfl) <;> simp [φ3]
    rw [← hker]
    exact RingHom.ker_isPrime φ3.toRingHom
  exact ⟨h1, h2, h3⟩

lemma scalar5_dim {f : Poly5s} (hf : f ≠ 0) (hfix : scalarMap5 f = f) :
    DimLE5 (scalarCurve5 f) 1 := by
  obtain ⟨hp1, hp2, hp3⟩ := prime_X_span5
  let I1 := Ideal.span ({MvPolynomial.X (1 : Fin 5)} : Set Poly5s)
  let I2 := Ideal.span ({MvPolynomial.X (1 : Fin 5), MvPolynomial.X 2} : Set Poly5s)
  let I3 := Ideal.span ({MvPolynomial.X (1 : Fin 5), MvPolynomial.X 2, MvPolynomial.X 3} : Set Poly5s)
  have hreg1 : IsLeftRegular (Ideal.Quotient.mk (⊥ : Ideal Poly5s) (MvPolynomial.X 1)) :=
    IsLeftCancelMulZero.mul_left_cancel_of_ne_zero
      (mt Ideal.Quotient.eq_zero_iff_mem.mp (by simp))
  have hd1 : DimLE5 I1 4 := by
    have h := dimLE5_after_section hreg1 dimLE5_bot
    simpa [I1] using h
  have hX2_not : MvPolynomial.X (2 : Fin 5) ∉ I1 := by
    intro hmem
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hmem
    have hev := congrArg (MvPolynomial.eval (![0, 0, 1, 0, 0] : Fin 5 → BaseField)) hu
    simp at hev
  have hreg2 : IsLeftRegular (Ideal.Quotient.mk I1 (MvPolynomial.X 2)) := by
    have : IsDomain (Poly5s ⧸ I1) := Ideal.Quotient.isDomain I1
    exact IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hX2_not)
  have hI2_eq : I1 ⊔ Ideal.span {MvPolynomial.X 2} = I2 := by
    simp [I1, I2, Ideal.span_insert]
  have hd2 : DimLE5 I2 3 := by
    rw [← hI2_eq]; exact dimLE5_after_section hreg2 hd1
  have hX3_not : MvPolynomial.X (3 : Fin 5) ∉ I2 := by
    intro hmem
    have hle : I2 ≤ RingHom.ker (MvPolynomial.eval (![0, 0, 0, 1, 0] : Fin 5 → BaseField)) := by
      rw [Ideal.span_le]; rintro q (rfl | rfl) <;> simp
    have h0 := hle hmem
    simp at h0
  have hreg3 : IsLeftRegular (Ideal.Quotient.mk I2 (MvPolynomial.X 3)) := by
    have : IsDomain (Poly5s ⧸ I2) := Ideal.Quotient.isDomain I2
    exact IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hX3_not)
  have hI3_eq : I2 ⊔ Ideal.span {MvPolynomial.X 3} = I3 := by
    apply le_antisymm
    · exact sup_le (Ideal.span_mono (by intro q hq; rcases hq with rfl | rfl <;> simp))
        (Ideal.span_singleton_le_iff_mem _ |>.mpr (Ideal.subset_span (by simp)))
    · rw [Ideal.span_le]
      rintro q (rfl | rfl | rfl)
      · exact Ideal.mem_sup_left (Ideal.subset_span (by simp))
      · exact Ideal.mem_sup_left (Ideal.subset_span (by simp))
      · exact Ideal.mem_sup_right (Ideal.subset_span rfl)
  have hd3 : DimLE5 I3 2 := by
    rw [← hI3_eq]; exact dimLE5_after_section hreg3 hd2
  have hf_not : f ∉ I3 := by
    intro hmem
    have hle : I3 ≤ RingHom.ker scalarMap5.toRingHom := by
      rw [Ideal.span_le]; rintro q (rfl | rfl | rfl) <;> simp [scalarMap5]
    have h0 : scalarMap5 f = 0 := hle hmem
    exact hf (hfix ▸ h0)
  have hreg4 : IsLeftRegular (Ideal.Quotient.mk I3 f) := by
    have : IsDomain (Poly5s ⧸ I3) := Ideal.Quotient.isDomain I3
    exact IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hf_not)
  have hsc_eq : I3 ⊔ Ideal.span {f} = scalarCurve5 f := by
    apply le_antisymm
    · exact sup_le (Ideal.span_mono (by intro q hq; rcases hq with rfl | rfl | rfl <;> simp))
        (Ideal.span_singleton_le_iff_mem _ |>.mpr (Ideal.subset_span (by simp)))
    · rw [scalarCurve5, Ideal.span_le]
      rintro q (rfl | rfl | rfl | rfl)
      · exact Ideal.mem_sup_right (Ideal.subset_span rfl)
      · exact Ideal.mem_sup_left (Ideal.subset_span (by simp))
      · exact Ideal.mem_sup_left (Ideal.subset_span (by simp))
      · exact Ideal.mem_sup_left (Ideal.subset_span (by simp))
  rw [← hsc_eq]
  exact dimLE5_after_section hreg4 hd3

/-- Exact `deg5Cap` upper bound for the plane curve `scalarCurve5 f`:
`deg5Cap (scalarCurve5 f) (plain5 m) <= m * f.degreeOf 4`! -/
lemma scalar5_deg_le {f : Poly5s} (hf : f ≠ 0) (h1 : f.degreeOf 1 = 0)
    (h2 : f.degreeOf 2 = 0) (h3 : f.degreeOf 3 = 0) (h4pos : 1 ≤ f.degreeOf 4) (m : ℕ) :
    deg5Cap (scalarCurve5 f) (plain5 m) ≤ (m : ℚ) * (f.degreeOf 4 : ℚ) := by
  have hfix := scalar5_fixed h1 h2 h3
  have hdim := scalar5_dim hf hfix
  rw [deg5Cap_eq_curveDeg5 hdim (chamber5_plain5 m)]
  obtain ⟨hp1, hp2, hp3⟩ := prime_X_span5
  let c0 : Class5 := (plain5 m, 0)
  let c1 : Class5 := ((1, 1, 0, 0), 0)
  let c2 : Class5 := ((2, 2, 1, 0), 0)
  let c3 : Class5 := ((3, 3, 0, 1), 0)
  let c4 : Class5 := (plain5 (f.degreeOf 0), f.degreeOf 4)
  let cs : Fin 5 → Class5 := ![c0, c1, c2, c3, c4]
  have hcs : ∀ i, Chamber5 (cs i).1 := fun i => by
    fin_cases i
    · exact chamber5_plain5 m
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact chamber5_plain5 _
  have herase0 : Finset.univ.erase (0 : Fin 5) = ({1, 2, 3, 4} : Finset (Fin 5)) := by decide
  have hB3 : 3 ≤ ∑ j ∈ Finset.univ.erase (0 : Fin 5), (cs j).1.1 := by
    rw [herase0]; simp [cs, c1, c2, c3, c4, plain5, box5]; omega
  have hJ3 : 3 ≤ ∑ j ∈ Finset.univ.erase (0 : Fin 5), (cs j).1.2.1 := by
    rw [herase0]; simp [cs, c1, c2, c3, c4, plain5, box5]
  have hA1 : 1 ≤ ∑ j ∈ Finset.univ.erase (0 : Fin 5), (cs j).2 := by
    rw [herase0]; simp [cs, c1, c2, c3, c4]; exact h4pos
  have hcurve_eq : curveDeg5 (scalarCurve5 f) c0 = mixedDeg5 cs (scalarCurve5 f) {0} := by
    have hswap := Koala7065.Bezout5Cap.mixedDeg5_curve_eq_curveDeg5_at hdim (cs := cs) hcs (i := 0)
      hB3 hJ3 hA1
    exact hswap.symm
  rw [hcurve_eq]
  let I1 := Ideal.span ({MvPolynomial.X (1 : Fin 5)} : Set Poly5s)
  let I2 := Ideal.span ({MvPolynomial.X (1 : Fin 5), MvPolynomial.X 2} : Set Poly5s)
  let I3 := Ideal.span ({MvPolynomial.X (1 : Fin 5), MvPolynomial.X 2, MvPolynomial.X 3} : Set Poly5s)
  have hreg1 : IsLeftRegular (Ideal.Quotient.mk (⊥ : Ideal Poly5s) (MvPolynomial.X 1)) :=
    IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp (by simp))
  have hd1 : DimLE5 I1 4 := by simpa [I1] using dimLE5_after_section hreg1 dimLE5_bot
  have hX2_not : MvPolynomial.X (2 : Fin 5) ∉ I1 := by
    intro hm; obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hm
    have hev := congrArg (MvPolynomial.eval (![0, 0, 1, 0, 0] : Fin 5 → BaseField)) hu; simp at hev
  have hreg2 : IsLeftRegular (Ideal.Quotient.mk I1 (MvPolynomial.X 2)) := by
    have : IsDomain (Poly5s ⧸ I1) := Ideal.Quotient.isDomain I1
    exact IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hX2_not)
  have hI2_eq : I1 ⊔ Ideal.span {MvPolynomial.X 2} = I2 := by
    simp [I1, I2, Ideal.span_insert]
  have hd2 : DimLE5 I2 3 := by rw [← hI2_eq]; exact dimLE5_after_section hreg2 hd1
  have hX3_not : MvPolynomial.X (3 : Fin 5) ∉ I2 := by
    intro hm
    have hle : I2 ≤ RingHom.ker (MvPolynomial.eval (![0, 0, 0, 1, 0] : Fin 5 → BaseField)) := by
      rw [Ideal.span_le]; rintro q (rfl | rfl) <;> simp
    have h0 := hle hm; simp at h0
  have hreg3 : IsLeftRegular (Ideal.Quotient.mk I2 (MvPolynomial.X 3)) := by
    have : IsDomain (Poly5s ⧸ I2) := Ideal.Quotient.isDomain I2
    exact IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hX3_not)
  have hI3_eq : I2 ⊔ Ideal.span {MvPolynomial.X 3} = I3 := by
    apply le_antisymm
    · exact sup_le (Ideal.span_mono (by intro q hq; rcases hq with rfl | rfl <;> simp))
        (Ideal.span_singleton_le_iff_mem _ |>.mpr (Ideal.subset_span (by simp)))
    · rw [Ideal.span_le]; rintro q (rfl | rfl | rfl)
      · exact Ideal.mem_sup_left (Ideal.subset_span (by simp))
      · exact Ideal.mem_sup_left (Ideal.subset_span (by simp))
      · exact Ideal.mem_sup_right (Ideal.subset_span rfl)
  have hd3 : DimLE5 I3 2 := by rw [← hI3_eq]; exact dimLE5_after_section hreg3 hd2
  have hf_not : f ∉ I3 := by
    intro hm
    have hle : I3 ≤ RingHom.ker scalarMap5.toRingHom := by
      rw [Ideal.span_le]; rintro q (rfl | rfl | rfl) <;> simp [scalarMap5]
    exact hf (hfix ▸ hle hm)
  have hreg4 : IsLeftRegular (Ideal.Quotient.mk I3 f) := by
    have : IsDomain (Poly5s ⧸ I3) := Ideal.Quotient.isDomain I3
    exact IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hf_not)
  have hsc_eq : I3 ⊔ Ideal.span {f} = scalarCurve5 f := by
    apply le_antisymm
    · exact sup_le (Ideal.span_mono (by intro q hq; rcases hq with rfl | rfl | rfl <;> simp))
        (Ideal.span_singleton_le_iff_mem _ |>.mpr (Ideal.subset_span (by simp)))
    · rw [scalarCurve5, Ideal.span_le]; rintro q (rfl | rfl | rfl | rfl)
      · exact Ideal.mem_sup_right (Ideal.subset_span rfl)
      · exact Ideal.mem_sup_left (Ideal.subset_span (by simp))
      · exact Ideal.mem_sup_left (Ideal.subset_span (by simp))
      · exact Ideal.mem_sup_left (Ideal.subset_span (by simp))
  have hcap2 : HasCap5 (MvPolynomial.X (2 : Fin 5)) c2 := by
    intro e he; have := hasCap5_X_2 e he; simp only [Support5Cap, Set.mem_ofPred_eq, c2] at this ⊢; omega
  have hcap3 : HasCap5 (MvPolynomial.X (3 : Fin 5)) c3 := by
    intro e he; have := hasCap5_X_3 e he; simp only [Support5Cap, Set.mem_ofPred_eq, c3] at this ⊢; omega
  have hstep4 : mixedDeg5 cs (scalarCurve5 f) {0} ≤ mixedDeg5 cs I3 {4, 0} := by
    rw [← hsc_eq]
    exact properCut5_poly5 cs I3 {0} 4 (by decide) hd3 f (scalar5_cap h1 h2 h3) hreg4
  have hstep3 : mixedDeg5 cs I3 {4, 0} ≤ mixedDeg5 cs I2 {3, 4, 0} := by
    rw [← hI3_eq]
    exact properCut5_poly5 cs I2 {4, 0} 3 (by decide) hd2 (MvPolynomial.X 3) hcap3 hreg3
  have hstep2 : mixedDeg5 cs I2 {3, 4, 0} ≤ mixedDeg5 cs I1 {2, 3, 4, 0} := by
    rw [← hI2_eq]
    exact properCut5_poly5 cs I1 {3, 4, 0} 2 (by decide) hd1 (MvPolynomial.X 2) hcap2 hreg2
  have hstep1 : mixedDeg5 cs I1 {2, 3, 4, 0} ≤ mixedDeg5 cs ⊥ Finset.univ := by
    have hu : insert (1 : Fin 5) ({2, 3, 4, 0} : Finset (Fin 5)) = Finset.univ := by decide
    rw [← hu]
    have hI1_eq : (⊥ : Ideal Poly5s) ⊔ Ideal.span {MvPolynomial.X 1} = I1 := by simp [I1]
    rw [← hI1_eq]
    exact properCut5_poly5 cs ⊥ {2, 3, 4, 0} 1 (by decide) dimLE5_bot (MvPolynomial.X 1) hasCap5_X_1 hreg1
  have hbot : mixedDeg5 cs ⊥ Finset.univ = I5Tuple cs := mixedDeg5_bot_eq_I5 cs hcs
  have hI5_eq : I5Tuple cs = (m : ℚ) * (f.degreeOf 4 : ℚ) := by
    dsimp only [I5Tuple, I5, cs, c0, c1, c2, c3, c4, plain5, box5, MV4, MV4Z]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast
    ring
  calc mixedDeg5 cs (scalarCurve5 f) {0}
      ≤ mixedDeg5 cs I3 {4, 0} := hstep4
    _ ≤ mixedDeg5 cs I2 {3, 4, 0} := hstep3
    _ ≤ mixedDeg5 cs I1 {2, 3, 4, 0} := hstep2
    _ ≤ mixedDeg5 cs ⊥ Finset.univ := hstep1
    _ = (m : ℚ) * (f.degreeOf 4 : ℚ) := hbot.trans hI5_eq

lemma isPrime_map_toPoly4Z_of_dom_z {C : Ideal Poly5s} (hC : C.IsPrime)
    (hz : ∀ p : Polynomial BaseField, p ≠ 0 → Polynomial.aeval (MvPolynomial.X (4 : Fin 5)) p ∉ C) :
    (C.map toPoly4Z).IsPrime := by
  let : Algebra Poly5s Poly4Z := toPoly4Z.toAlgebra
  have hloc := isLocalization_poly4Z
  have hdisj : Disjoint (poly5SubmonoidZ : Set Poly5s) (C : Set Poly5s) := by
    rw [Set.disjoint_left]
    rintro _ ⟨f, hf, rfl⟩ hmem
    exact hz f hf hmem
  exact IsLocalization.isPrime_of_isPrime_disjoint poly5SubmonoidZ Poly4Z C hC hdisj

lemma mem_map_toPoly4Z_iff_of_dom_z {C : Ideal Poly5s} (hC : C.IsPrime)
    (hz : ∀ p : Polynomial BaseField, p ≠ 0 → Polynomial.aeval (MvPolynomial.X (4 : Fin 5)) p ∉ C)
    (p : Poly5s) : toPoly4Z p ∈ C.map toPoly4Z ↔ p ∈ C := by
  constructor
  · intro hp
    let : Algebra Poly5s Poly4Z := toPoly4Z.toAlgebra
    have hloc := isLocalization_poly4Z
    change toPoly4Z p ∈ C.map (algebraMap Poly5s Poly4Z) at hp
    rw [IsLocalization.mem_map_algebraMap_iff poly5SubmonoidZ Poly4Z] at hp
    obtain ⟨⟨⟨c, hcC⟩, ⟨s, f, hf, rfl⟩⟩, hEq⟩ := hp
    have hmul : Polynomial.aeval (MvPolynomial.X 4) f * p = c :=
      toPoly4Z_injective (by rw [map_mul, mul_comm]; exact hEq)
    exact (hC.mem_or_mem (hmul ▸ hcC)).resolve_left (hz f hf)
  · exact fun hp => Ideal.mem_map_of_mem toPoly4Z hp

lemma pos_dim5 {C : Ideal Poly5s} (hC : C.IsPrime)
    (hz : ∀ p : Polynomial BaseField, p ≠ 0 → Polynomial.aeval (MvPolynomial.X (4 : Fin 5)) p ∉ C) :
    ¬ DimLE5 C 0 := by
  intro hd
  have hdeg : (MvPolynomial.affineHilbertPolynomial C).natDegree = 0 :=
    Nat.eq_zero_of_le_zero ((dimLE5_iff_hilbert_le hC.ne_top 0).mp hd)
  have hfinC : Module.Finite BaseField (Poly5s ⧸ C) :=
    MvPolynomial.moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hdeg
  obtain ⟨p, hp, he⟩ :=
    (Algebra.IsIntegral.of_finite BaseField (Poly5s ⧸ C)).isIntegral
      (Ideal.Quotient.mk C (MvPolynomial.X (4 : Fin 5)))
  apply hz p hp.ne_zero
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hev : ∀ q : Polynomial BaseField,
      Polynomial.aeval (Ideal.Quotient.mk C (MvPolynomial.X (4 : Fin 5))) q =
        Ideal.Quotient.mk C (Polynomial.aeval (MvPolynomial.X (4 : Fin 5)) q) := fun q => by
    induction q using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | monomial n c => rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, map_mul, map_pow]; rfl
  rwa [← hev]

lemma scalar5_ker {C : Ideal Poly5s} (hC : C.IsPrime)
    (hz : ∀ p : Polynomial BaseField, p ≠ 0 → Polynomial.aeval (MvPolynomial.X (4 : Fin 5)) p ∉ C)
    {f : Poly5s} (hf : Irreducible f) (h1 : f.degreeOf 1 = 0) (h2 : f.degreeOf 2 = 0)
    (h3 : f.degreeOf 3 = 0) (hfc : f ∈ C) :
    Ideal.comap scalarMap5.toRingHom C = scalarCurve5 f := by
  let J := Ideal.comap scalarMap5.toRingHom C
  have hp : J.IsPrime := hC.comap _
  have hn : ¬ DimLE5 J 0 := by
    apply pos_dim5 hp
    intro q hq he
    apply hz q hq
    change scalarMap5 (Polynomial.aeval (MvPolynomial.X 4) q) ∈ C at he
    have h : scalarMap5 (Polynomial.aeval (MvPolynomial.X 4) q) =
        Polynomial.aeval (MvPolynomial.X 4) q := by
      clear hq he
      induction q using Polynomial.induction_on' with
      | add a b ha hb => rw [map_add, map_add, ha, hb]
      | monomial n c => simp [Polynomial.aeval_monomial, scalarMap5, MvPolynomial.algebraMap_eq]
    rwa [h] at he
  have hfix := scalar5_fixed h1 h2 h3
  have hle : scalarCurve5 f ≤ J := by
    intro q hq
    change scalarMap5 q ∈ C
    obtain ⟨v, hv⟩ := (scalar5_mem hfix q).mp hq
    rw [hv]
    exact Ideal.mul_mem_right v _ hfc
  apply le_antisymm _ hle
  intro q hq
  by_contra bad
  haveI : (scalarCurve5 f).IsPrime := scalar5_prime hf hfix
  have hreg : IsLeftRegular (Ideal.Quotient.mk (scalarCurve5 f) q) :=
    IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp bad)
  exact hn (dimLE5_of_le (sup_le hle ((Ideal.span_singleton_le_iff_mem _).mpr hq))
    (dimLE5_after_section hreg (scalar5_dim hf.ne_zero hfix)))

/-- Clear `z`-denominators from a `Y`-only polynomial `g ∈ room4BJ n 0`. -/
lemma clear_line5 {n : ℕ} {g : Poly4Z} (hg : g ∈ room4BJ n 0) :
    ∃ (d : Polynomial BaseField) (f : Poly5s),
      d ≠ 0 ∧ (f.degreeOf 1 = 0 ∧ f.degreeOf 2 = 0 ∧ f.degreeOf 3 = 0 ∧ f.degreeOf 0 ≤ n) ∧
      toPoly4Z (Polynomial.aeval (MvPolynomial.X (4 : Fin 5)) d) * g = toPoly4Z f := by
  classical
  let ι : Polynomial BaseField →+* RatZ := algebraMap (Polynomial BaseField) RatZ
  have hrat : ∀ q : RatZ, ∃ (num den : Polynomial BaseField), den ≠ 0 ∧ ι den * q = ι num := fun q => by
    obtain ⟨⟨num, den⟩, hq⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial BaseField)) q
    refine ⟨num, den.1, mem_nonZeroDivisors_iff_ne_zero.mp den.2, ?_⟩
    rw [mul_comm]; exact hq
  choose numOf denOf hden_ne hden_eq using fun m : Fin 4 →₀ ℕ => hrat (g.coeff m)
  let d : Polynomial BaseField := ∏ m ∈ g.support, denOf m
  have hd_ne : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ => hden_ne m
  let f : Poly5s := ∑ m ∈ g.support,
    Polynomial.aeval (MvPolynomial.X (4 : Fin 5)) (numOf m * ∏ k ∈ g.support.erase m, denOf k) *
      (MvPolynomial.X 0) ^ (m 0)
  have h4 (p : Polynomial BaseField) (i : Fin 5) (hi : i ≠ 4) :
      (Polynomial.aeval (MvPolynomial.X (4 : Fin 5)) p : Poly5s).degreeOf i ≤ 0 := by
    rw [Polynomial.aeval_eq_sum_range]
    refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun k _ => ?_)
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    exact (MvPolynomial.degreeOf_mul_le _ _ _).trans
      (by rw [MvPolynomial.degreeOf_C, MvPolynomial.degreeOf_X_pow_of_ne k hi])
  have hh (i : Fin 5) (hi : i ≠ 4) : f.degreeOf i ≤ if i = 0 then n else 0 := by
    refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun m hm => ?_)
    have hy := room4BJ_iff.mp hg m hm
    simp only [Support5BJ4, Set.mem_ofPred_eq] at hy
    refine (MvPolynomial.degreeOf_mul_le _ _ _).trans
      ((Nat.add_le_add (h4 _ _ hi) (MvPolynomial.degreeOf_pow_le _ _ _)).trans ?_)
    rw [MvPolynomial.degreeOf_X]
    split_ifs <;> omega
  refine ⟨d, f, hd_ne, ⟨Nat.eq_zero_of_le_zero (hh 1 (by decide)),
    Nat.eq_zero_of_le_zero (hh 2 (by decide)), Nat.eq_zero_of_le_zero (hh 3 (by decide)),
    hh 0 (by decide)⟩, ?_⟩
  rw [toPoly4Z_aeval_X4]
  conv_lhs => rw [g.as_sum, Finset.mul_sum]
  dsimp only [f]; rw [map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hy := room4BJ_iff.mp hg m hm
  simp only [Support5BJ4, Set.mem_ofPred_eq] at hy
  have hm1 : m 1 = 0 := by omega
  have hm2 : m 2 = 0 := by omega
  have hm3 : m 3 = 0 := by omega
  rw [map_mul, toPoly4Z_aeval_X4, MvPolynomial.monomial_eq,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
    Fin.prod_univ_four, hm1, hm2, hm3, pow_zero, pow_zero, pow_zero, mul_one, mul_one, mul_one]
  simp only [map_pow, toPoly4Z, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero]
  rw [← mul_assoc, ← MvPolynomial.C_mul]
  congr 1; congr 1
  have hd_split : d = (∏ k ∈ g.support.erase m, denOf k) * denOf m := by
    dsimp only [d]; rw [mul_comm, Finset.mul_prod_erase _ _ hm]
  rw [hd_split, map_mul, mul_assoc, hden_eq m, mul_comm, map_mul]

private lemma prime_part5 {C : Ideal Poly5s} (hC : C.IsPrime) (P : Poly5s) (hP : P ≠ 0) (h : P ∈ C) :
    ∃ f : Poly5s, Irreducible f ∧ f ∈ C ∧ f ∣ P := by
  induction P using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hP
  | h₂ u hu => exact (hC.ne_top (Ideal.eq_top_of_isUnit_mem _ h hu)).elim
  | h₃ a q ha hq ih =>
    rcases hC.mem_or_mem h with h1 | h2
    · exact ⟨q, hq.irreducible, h1, dvd_mul_right _ _⟩
    · obtain ⟨f, hf, hfC, hfd⟩ := ih ha h2
      exact ⟨f, hf, hfC, dvd_mul_of_dvd_right hfd _⟩

private lemma degreeOf_part5 {P f : Poly5s} (hP : P ≠ 0) (hf : f ∣ P) (v : Fin 5) :
    f.degreeOf v ≤ P.degreeOf v := by
  obtain ⟨g, rfl⟩ := hf
  rw [MvPolynomial.degreeOf_mul_eq (left_ne_zero_of_mul hP) (right_ne_zero_of_mul hP)]
  omega

private lemma loc_isDomain {R : Type*} [CommRing R] [IsDomain R] {S : Submonoid R}
    (hS : S ≤ nonZeroDivisors R) : IsDomain (Localization S) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors (Localization S) hS

set_option backward.isDefEq.respectTransparency true in
/-- Generic fiber lower bound: if `f(Y, z) ∈ C` is irreducible with `Z, E, W`-degree `0` on a 1D
prime `C ≤ Poly5s` dominating both `Y` and `z`, then `f.degreeOf 4 ≤ curveDeg5 C Y0Class5`. -/
theorem deg_z_le_curveDeg5_Y0 {C : Ideal Poly5s} (hC : C.IsPrime) (hdim : DimLE5 C 1)
    (hz : ∀ p : Polynomial BaseField, p ≠ 0 → Polynomial.aeval (MvPolynomial.X (4 : Fin 5)) p ∉ C)
    (hy : ∀ p : Polynomial BaseField, p ≠ 0 → Polynomial.aeval (MvPolynomial.X (0 : Fin 5)) p ∉ C)
    {f : Poly5s} (hf : Irreducible f) (h1 : f.degreeOf 1 = 0) (h2 : f.degreeOf 2 = 0)
    (h3 : f.degreeOf 3 = 0) (hfc : f ∈ C) :
    (f.degreeOf 4 : ℚ) ≤ curveDeg5 C Y0Class5 := by
  classical
  set a := f.degreeOf 4
  by_cases ha0 : a = 0
  · rw [ha0, Nat.cast_zero]; exact curveDeg5_nonneg hdim Y0Class5
  have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
  let A := Poly5s ⧸ C
  haveI : IsDomain A := Ideal.Quotient.isDomain C
  let ι : Polynomial BaseField →ₐ[BaseField] A :=
    Polynomial.aeval (Ideal.Quotient.mk C (MvPolynomial.X (0 : Fin 5)))
  have hι_apply (p : Polynomial BaseField) :
      ι p = Ideal.Quotient.mk C (Polynomial.aeval (MvPolynomial.X (0 : Fin 5)) p) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial n c =>
      simp only [ι, Polynomial.aeval_monomial, map_mul, map_pow]
      rfl
  have hι_inj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    rw [hι_apply] at hp
    exact hy p hp0 (Ideal.Quotient.eq_zero_iff_mem.mp hp)
  -- Each generator `mk C (X j)` is algebraic over `Polynomial BaseField` because `DimLE5 C 1`
  -- and `mk C (X 0)` is transcendental over `BaseField`.
  have htrdeg : Algebra.trdeg BaseField A ≤ 1 := by
    have hdeg1 : (MvPolynomial.affineHilbertPolynomial C).natDegree ≤ 1 :=
      (dimLE5_iff_hilbert_le hC.ne_top 1).mp hdim
    obtain ⟨s, g, hg_inj, hg_fin⟩ := exists_finite_inj_algHom_of_fg BaseField A
    have hs := MvPolynomial.natDegree_affineHilbertPolynomial_eq_card_of_finite_of_injective g hg_fin hg_inj
    rw [Nat.card_fin] at hs
    let t : Fin s → A := fun i => g (MvPolynomial.X i)
    have ht_ind : AlgebraicIndependent BaseField t := by
      rw [algebraicIndependent_iff_injective_aeval]
      have heq : (MvPolynomial.aeval t).toRingHom = g.toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [Algebra.algebraMap_eq_smul_one]
        · intro i; simp [t]
      change Function.Injective (MvPolynomial.aeval t).toRingHom
      rw [heq]; exact hg_inj
    have hA_alg : Algebra.IsAlgebraic (Algebra.adjoin BaseField (Set.range t)) A := by
      refine ⟨fun q => ?_⟩
      obtain ⟨p, hp_mon, hp_ev⟩ :=
        (@Algebra.IsIntegral.of_finite (MvPolynomial (Fin s) BaseField) A _ _ g.toRingHom.toAlgebra hg_fin).isIntegral q
      let toAdj : MvPolynomial (Fin s) BaseField →ₐ[BaseField] Algebra.adjoin BaseField (Set.range t) :=
        MvPolynomial.aeval fun i : Fin s => (⟨t i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin BaseField (Set.range t))
      refine ⟨p.map toAdj.toRingHom, (hp_mon.map toAdj.toRingHom).ne_zero, ?_⟩
      have hcomp : ∀ r : MvPolynomial (Fin s) BaseField,
          ((toAdj r : Algebra.adjoin BaseField (Set.range t)) : A) = g r := fun r => by
        induction r using MvPolynomial.induction_on with
        | C c => simp [toAdj, Algebra.algebraMap_eq_smul_one]
        | add u v hu hv => simp [map_add, hu, hv]
        | mul_X u i hu => rw [map_mul, Subalgebra.coe_mul, hu, map_mul]; congr 1; simp [toAdj, t]
      have hev : ∀ p0 : Polynomial (MvPolynomial (Fin s) BaseField),
          Polynomial.aeval q (p0.map toAdj.toRingHom) = Polynomial.eval₂ g.toRingHom q p0 := fun p0 => by
        induction p0 using Polynomial.induction_on' with
        | add u v hu hv => rw [Polynomial.map_add, map_add, Polynomial.eval₂_add, hu, hv]
        | monomial n c =>
          rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.eval₂_monomial]
          congr 1; exact hcomp c
      have hp_ev' : Polynomial.eval₂ g.toRingHom q p = 0 := hp_ev
      rw [hev p, hp_ev']
    have htb : IsTranscendenceBasis BaseField t := ht_ind.isTranscendenceBasis_iff_isAlgebraic.mpr hA_alg
    have hcard := htb.lift_cardinalMk_eq_trdeg
    simp only [Cardinal.mk_fintype, Fintype.card_fin, Cardinal.lift_id] at hcard
    rw [← hcard]
    exact_mod_cast (by omega : s ≤ 1)
  have halg_gen : ∀ j : Fin 5, ∃ p : Polynomial (Polynomial BaseField),
      p ≠ 0 ∧ Polynomial.eval₂ ι.toRingHom (Ideal.Quotient.mk C (MvPolynomial.X j)) p = 0 := by
    intro j
    by_contra hno
    push Not at hno
    have hind : AlgebraicIndependent BaseField
        ![Ideal.Quotient.mk C (MvPolynomial.X (0 : Fin 5)), Ideal.Quotient.mk C (MvPolynomial.X j)] := by
      rw [algebraicIndependent_iff]
      intro q hq
      -- Direct explicit conversion avoiding equivalences:
      let toP : MvPolynomial (Fin 2) BaseField →ₐ[BaseField] Polynomial (Polynomial BaseField) :=
        MvPolynomial.aeval (R := BaseField) (S₁ := Polynomial (Polynomial BaseField))
          ![(Polynomial.C Polynomial.X : Polynomial (Polynomial BaseField)), Polynomial.X]
      have htoP_inj : Function.Injective toP := by
        rw [injective_iff_map_eq_zero]
        intro r hr
        ext m
        have hcoeff : ((toP r).coeff (m 1)).coeff (m 0) = r.coeff m := by
          conv_lhs => rw [r.as_sum, map_sum, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
          rw [Finset.sum_eq_single m]
          · rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              Fin.prod_univ_two]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.algebraMap_apply,
              Algebra.algebraMap_self, RingHom.id_apply, ← Polynomial.C_pow, ← mul_assoc,
              ← Polynomial.C_mul, ite_true, Polynomial.coeff_C_mul,
              Polynomial.coeff_X_pow, mul_one]
          · intro n _ hnm
            rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              Fin.prod_univ_two]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.algebraMap_apply,
              Algebra.algebraMap_self, RingHom.id_apply, ← Polynomial.C_pow, ← mul_assoc,
              ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]
            split_ifs with h1
            · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right, mul_zero]
              intro h0; apply hnm; ext t; fin_cases t <;> [exact h0.symm; exact h1.symm]
            · simp
          · intro hnot; rw [MvPolynomial.notMem_support_iff.mp hnot]
            simp
        rw [← hcoeff, hr, Polynomial.coeff_zero, Polynomial.coeff_zero]
        rfl
      have heval_eq : ∀ q' : MvPolynomial (Fin 2) BaseField,
          Polynomial.eval₂ ι.toRingHom (Ideal.Quotient.mk C (MvPolynomial.X j)) (toP q') =
          MvPolynomial.aeval ![Ideal.Quotient.mk C (MvPolynomial.X (0 : Fin 5)),
            Ideal.Quotient.mk C (MvPolynomial.X j)] q' := fun q' => by
        induction q' using MvPolynomial.induction_on with
        | C c => simp [toP, ι]; rfl
        | add u v hu hv => rw [map_add, Polynomial.eval₂_add, map_add, hu, hv]
        | mul_X u k hu =>
          rw [map_mul, Polynomial.eval₂_mul, map_mul, hu]
          fin_cases k <;> simp [toP, ι]
      have h0 : toP q = 0 := by
        by_contra hne
        exact hno (toP q) hne ((heval_eq q).trans hq)
      exact htoP_inj (h0.trans (map_zero toP).symm)
    have h2 := hind.lift_cardinalMk_le_trdeg.trans (Cardinal.lift_le.mpr htrdeg)
    simp at h2
  choose p_gen hp_ne hp_ev using halg_gen
  let D : Polynomial BaseField := ∏ j : Fin 5, (p_gen j).leadingCoeff
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ =>
    Polynomial.leadingCoeff_ne_zero.mpr (hp_ne j)
  -- Localize `Polynomial BaseField` and `A` at `S_D = Submonoid.powers D` via an abstract
  -- `[CommRing]` specialization so `OreLocalization` never interferes with typeclass synthesis.
  letI : Algebra (Polynomial BaseField) A := ι.toRingHom.toAlgebra
  haveI : IsScalarTower BaseField (Polynomial BaseField) A :=
    IsScalarTower.of_algebraMap_eq' ι.comp_algebraMap.symm
  let S_D : Submonoid (Polynomial BaseField) := Submonoid.powers D
  have hSD_nzd : S_D ≤ nonZeroDivisors (Polynomial BaseField) := by
    rintro _ ⟨k, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k hD_ne)
  have hSD_map_nzd : S_D.map ι.toRingHom ≤ nonZeroDivisors A := by
    rintro _ ⟨s, hs, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero fun h0 =>
      nonZeroDivisors.ne_zero (hSD_nzd hs) (hι_inj (h0.trans (map_zero ι).symm))
  suffices hmain : ∀ (R_D A_D : Type) [CommRing R_D] [CommRing A_D] [IsDomain R_D] [IsDomain A_D]
      [Algebra (Polynomial BaseField) R_D] [Algebra BaseField R_D]
      [IsScalarTower BaseField (Polynomial BaseField) R_D]
      [IsLocalization S_D R_D]
      [Algebra A A_D] [Algebra BaseField A_D] [IsScalarTower BaseField A A_D]
      [IsLocalization (S_D.map ι.toRingHom) A_D]
      (φ_loc : R_D →+* A_D),
      (∀ p : Polynomial BaseField, φ_loc (algebraMap (Polynomial BaseField) R_D p) = algebraMap A A_D (ι p)) →
      (a : ℚ) ≤ curveDeg5 C Y0Class5 by
    haveI : IsDomain (Localization S_D) := loc_isDomain hSD_nzd
    haveI : IsDomain (Localization (S_D.map ι.toRingHom)) := loc_isDomain hSD_map_nzd
    exact hmain (Localization S_D) (Localization (S_D.map ι.toRingHom))
      (IsLocalization.map (S := Localization S_D) (T := S_D.map ι.toRingHom)
        (Localization (S_D.map ι.toRingHom)) ι.toRingHom
        (Submonoid.le_comap_map (f := ι.toRingHom) (S := S_D)))
      (fun p => IsLocalization.map_eq _ p)
  intro R_D A_D _ _ _ _ _ _ _ _ _ _ _ _ φ_loc hφ_eq
  letI : Algebra R_D A_D := φ_loc.toAlgebra
  haveI : IsScalarTower BaseField R_D A_D :=
    IsScalarTower.of_algebraMap_eq fun c => by
      change algebraMap BaseField A_D c = φ_loc (algebraMap BaseField R_D c)
      rw [IsScalarTower.algebraMap_apply BaseField (Polynomial BaseField) R_D, hφ_eq,
        IsScalarTower.algebraMap_apply BaseField A A_D]
      congr 1
      exact (AlgHom.commutes ι c).symm
  have hφ_inj : Function.Injective φ_loc := by
    intro x y hxy
    obtain ⟨⟨nx, dx⟩, hx⟩ := IsLocalization.surj S_D x
    obtain ⟨⟨ny, dy⟩, hy⟩ := IsLocalization.surj S_D y
    have hmul : φ_loc (algebraMap (Polynomial BaseField) R_D (nx * dy.1)) =
        φ_loc (algebraMap (Polynomial BaseField) R_D (ny * dx.1)) := by
      have h1 : x * algebraMap (Polynomial BaseField) R_D (dx.1 * dy.1) =
          algebraMap (Polynomial BaseField) R_D (nx * dy.1) := by
        rw [map_mul, ← mul_assoc, hx, map_mul]
      have h2 : y * algebraMap (Polynomial BaseField) R_D (dx.1 * dy.1) =
          algebraMap (Polynomial BaseField) R_D (ny * dx.1) := by
        rw [map_mul, mul_comm (algebraMap _ R_D dx.1), ← mul_assoc, hy, map_mul]
      calc φ_loc (algebraMap (Polynomial BaseField) R_D (nx * dy.1))
          = φ_loc (x * algebraMap (Polynomial BaseField) R_D (dx.1 * dy.1)) := by rw [← h1]
        _ = φ_loc x * φ_loc (algebraMap (Polynomial BaseField) R_D (dx.1 * dy.1)) := map_mul φ_loc _ _
        _ = φ_loc y * φ_loc (algebraMap (Polynomial BaseField) R_D (dx.1 * dy.1)) := by rw [hxy]
        _ = φ_loc (y * algebraMap (Polynomial BaseField) R_D (dx.1 * dy.1)) := (map_mul φ_loc _ _).symm
        _ = φ_loc (algebraMap (Polynomial BaseField) R_D (ny * dx.1)) := by rw [h2]
    rw [hφ_eq, hφ_eq] at hmul
    have h_eq := (IsLocalization.eq_iff_exists (S_D.map ι.toRingHom) A_D).mp hmul
    obtain ⟨⟨_, s, hs, rfl⟩, hmul'⟩ := h_eq
    have hmul_poly : s * (nx * dy.1) = s * (ny * dx.1) :=
      hι_inj (by simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul] using hmul')
    have hs_ne : s ≠ 0 := nonZeroDivisors.ne_zero (hSD_nzd hs)
    have hnxdy : nx * dy.1 = ny * dx.1 := mul_left_cancel₀ hs_ne hmul_poly
    have hdx_u : IsUnit (algebraMap (Polynomial BaseField) R_D dx.1) := IsLocalization.map_units R_D dx
    have hdy_u : IsUnit (algebraMap (Polynomial BaseField) R_D dy.1) := IsLocalization.map_units R_D dy
    apply hdx_u.mul_right_cancel
    apply hdy_u.mul_right_cancel
    calc x * algebraMap _ R_D dx.1 * algebraMap _ R_D dy.1
        = algebraMap _ R_D (nx * dy.1) := by rw [hx, map_mul]
      _ = algebraMap _ R_D (ny * dx.1) := by rw [hnxdy]
      _ = y * algebraMap _ R_D dy.1 * algebraMap _ R_D dx.1 := by rw [hy, map_mul]
      _ = y * algebraMap _ R_D dx.1 * algebraMap _ R_D dy.1 := by ring
  -- Every generator `algebraMap A A_D (mk C (X j))` is integral over `R_D`.
  have hint_gen : ∀ j : Fin 5, IsIntegral R_D (algebraMap A A_D (Ideal.Quotient.mk C (MvPolynomial.X j))) := by
    intro j
    let lc : Polynomial BaseField := (p_gen j).leadingCoeff
    have hlc_dvd : lc ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have hD_unit : IsUnit (algebraMap (Polynomial BaseField) R_D D) :=
      IsLocalization.map_units R_D (⟨D, ⟨1, pow_one D⟩⟩ : S_D)
    obtain ⟨u_lc, hu_lc⟩ := isUnit_of_dvd_unit (map_dvd (algebraMap (Polynomial BaseField) R_D) hlc_dvd) hD_unit
    let q : Polynomial R_D := Polynomial.C (↑u_lc⁻¹ : R_D) * (p_gen j).map (algebraMap (Polynomial BaseField) R_D)
    have hlc_map_ne : algebraMap (Polynomial BaseField) R_D lc ≠ 0 := by
      rw [← hu_lc]; exact u_lc.ne_zero
    have hq_monic : q.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hlc_map_ne, ← hu_lc]
      exact Units.inv_mul u_lc
    refine ⟨q, hq_monic, ?_⟩
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_map]
    have hcomp : (algebraMap R_D A_D).comp (algebraMap (Polynomial BaseField) R_D) =
        (algebraMap A A_D).comp ι.toRingHom :=
      RingHom.ext fun x => hφ_eq x
    rw [hcomp, ← Polynomial.hom_eval₂ (p_gen j) ι.toRingHom (algebraMap A A_D), hp_ev j, map_zero, mul_zero]
  -- `A_D` is generated as an `R_D`-algebra by `{algebraMap A A_D (mk C (X j)) : j : Fin 5}`.
  have hAD_top : Algebra.adjoin R_D (Set.range fun j : Fin 5 => algebraMap A A_D (Ideal.Quotient.mk C (MvPolynomial.X j))) = ⊤ := by
    have hx_mem : ∀ x : A, algebraMap A A_D x ∈
        Algebra.adjoin R_D (Set.range fun j : Fin 5 => algebraMap A A_D (Ideal.Quotient.mk C (MvPolynomial.X j))) := by
      intro x
      obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
      induction P using MvPolynomial.induction_on with
      | C c =>
        have hEq : algebraMap A A_D (Ideal.Quotient.mk C (MvPolynomial.C c)) =
            algebraMap R_D A_D (algebraMap BaseField R_D c) := by
          change algebraMap A A_D (algebraMap BaseField A c) = _
          rw [← IsScalarTower.algebraMap_apply BaseField A A_D,
            IsScalarTower.algebraMap_apply BaseField R_D A_D]
        rw [hEq]; exact Subalgebra.algebraMap_mem _ _
      | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
      | mul_X p j hp => rw [map_mul, map_mul]; exact mul_mem hp (Algebra.subset_adjoin ⟨j, rfl⟩)
    rw [eq_top_iff]
    intro z _
    obtain ⟨⟨x, ⟨_, s, hs, rfl⟩⟩, hz⟩ := IsLocalization.surj (S_D.map ι.toRingHom) z
    have hs_unit : IsUnit (algebraMap (Polynomial BaseField) R_D s) := IsLocalization.map_units R_D ⟨s, hs⟩
    obtain ⟨us, hus⟩ := hs_unit
    have hz_eq : z = algebraMap R_D A_D (↑us⁻¹ : R_D) * algebraMap A A_D x := by
      have h1 : algebraMap R_D A_D (↑us : R_D) = algebraMap A A_D (ι s) := by
        rw [hus]; exact hφ_eq s
      have h2 : z * algebraMap R_D A_D (↑us : R_D) = algebraMap A A_D x := by
        rw [h1]; exact hz
      calc z = z * (algebraMap R_D A_D (↑us : R_D) * algebraMap R_D A_D (↑us⁻¹ : R_D)) := by
            rw [← map_mul, Units.mul_inv, map_one, mul_one]
        _ = (z * algebraMap R_D A_D (↑us : R_D)) * algebraMap R_D A_D (↑us⁻¹ : R_D) := by ring
        _ = algebraMap R_D A_D (↑us⁻¹ : R_D) * algebraMap A A_D x := by rw [h2, mul_comm]
    rw [hz_eq]
    exact mul_mem (Subalgebra.algebraMap_mem _ _) (hx_mem x)
  haveI : Algebra.IsIntegral R_D A_D := by
    have hle : Algebra.adjoin R_D (Set.range fun j : Fin 5 => algebraMap A A_D (Ideal.Quotient.mk C (MvPolynomial.X j))) ≤
        integralClosure R_D A_D := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      exact hint_gen j
    exact ⟨fun x => hle (show x ∈ Algebra.adjoin R_D _ by rw [hAD_top]; trivial)⟩
  haveI : Algebra.FiniteType R_D A_D :=
    ⟨⟨(Finset.univ.image fun j : Fin 5 => algebraMap A A_D (Ideal.Quotient.mk C (MvPolynomial.X j))), by
      simpa [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hAD_top⟩⟩
  haveI : Module.Finite R_D A_D :=
    Algebra.finite_iff_isIntegral_and_finiteType.mpr ⟨inferInstance, inferInstance⟩
  haveI : IsPrincipalIdealRing R_D :=
    ⟨fun I => by
      obtain ⟨p, hp⟩ := IsPrincipalIdealRing.principal (I.comap (algebraMap (Polynomial BaseField) R_D))
      refine ⟨algebraMap (Polynomial BaseField) R_D p, le_antisymm ?_ ?_⟩
      · intro x hx
        obtain ⟨⟨n, d⟩, hnd⟩ := IsLocalization.surj S_D x
        have hnI : n ∈ I.comap (algebraMap (Polynomial BaseField) R_D) := by
          rw [Ideal.mem_comap, ← hnd]
          exact I.mul_mem_right _ hx
        rw [hp] at hnI
        obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hnI
        obtain ⟨ud, hud⟩ := IsLocalization.map_units R_D d
        rw [Ideal.mem_span_singleton]
        refine ⟨algebraMap (Polynomial BaseField) R_D q * (↑ud⁻¹ : R_D), ?_⟩
        calc x = (x * (↑ud : R_D)) * (↑ud⁻¹ : R_D) := by rw [mul_assoc, Units.mul_inv, mul_one]
          _ = algebraMap (Polynomial BaseField) R_D (p * q) * (↑ud⁻¹ : R_D) := by rw [hud, hnd]
          _ = algebraMap (Polynomial BaseField) R_D p *
                (algebraMap (Polynomial BaseField) R_D q * (↑ud⁻¹ : R_D)) := by rw [map_mul, mul_assoc]
      · rw [Ideal.span_singleton_le_iff_mem]
        have hp_mem : p ∈ I.comap (algebraMap (Polynomial BaseField) R_D) := by
          rw [hp]; exact Ideal.mem_span_singleton_self p
        exact Ideal.mem_comap.mp hp_mem⟩
  haveI : NoZeroSMulDivisors R_D A_D :=
    ⟨fun {r x} hr => by
      rw [Algebra.smul_def, mul_eq_zero] at hr
      exact hr.imp_left fun h => hφ_inj (h.trans (map_zero φ_loc).symm)⟩
  haveI : Module.IsTorsionFree R_D A_D := inferInstance
  haveI : Module.Free R_D A_D := Module.free_of_finite_type_torsion_free'
  let bas := Module.Free.chooseBasis R_D A_D
  let ι_b := Module.Free.ChooseBasisIndex R_D A_D
  haveI : Fintype ι_b := Module.Free.ChooseBasisIndex.fintype R_D A_D
  -- Step A: `a ≤ Fintype.card ι_b` via `R_D`-linear independence of `1, z, ..., z^{a-1}` in `A_D`.
  have hli_z : LinearIndependent R_D
      (fun k : Fin a => algebraMap A A_D (Ideal.Quotient.mk C (MvPolynomial.X (4 : Fin 5) ^ (k : ℕ)))) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    -- Clear `S_D`-denominators of `g : Fin a → R_D`.
    have hsurj : ∀ k : Fin a, ∃ (n : Polynomial BaseField) (d : S_D),
        g k * algebraMap (Polynomial BaseField) R_D d.1 = algebraMap (Polynomial BaseField) R_D n :=
      fun k => by obtain ⟨⟨n, d⟩, h⟩ := IsLocalization.surj S_D (g k); exact ⟨n, d, h⟩
    choose n_of d_of hd_eq using hsurj
    let d_all : S_D := ∏ k : Fin a, d_of k
    let c_of : Fin a → Polynomial BaseField := fun k => n_of k * ∏ j ∈ Finset.univ.erase k, (d_of j).1
    have hcg : ∀ k : Fin a, algebraMap (Polynomial BaseField) R_D (c_of k) =
        algebraMap (Polynomial BaseField) R_D d_all.1 * g k := fun k => by
      have hd_sp : d_all.1 = (d_of k).1 * ∏ j ∈ Finset.univ.erase k, (d_of j).1 := by
        change S_D.subtype (∏ j : Fin a, d_of j) = _
        rw [map_prod]
        exact (Finset.mul_prod_erase Finset.univ (fun j => (d_of j).1) (Finset.mem_univ k)).symm
      rw [hd_sp, map_mul, map_mul, mul_comm (algebraMap _ _ (d_of k).1), mul_assoc,
        mul_comm _ (g k), hd_eq k, mul_comm]
    let Q_poly : Poly5s := ∑ k : Fin a,
      Polynomial.aeval (MvPolynomial.X (0 : Fin 5)) (c_of k) * MvPolynomial.X (4 : Fin 5) ^ (k : ℕ)
    have hQ_mem : Q_poly ∈ C := by
      have h0 : algebraMap A A_D (Ideal.Quotient.mk C Q_poly) = 0 := by
        dsimp only [Q_poly]
        rw [map_sum, map_sum]
        have hterm : ∀ k : Fin a,
            algebraMap A A_D (Ideal.Quotient.mk C
              (Polynomial.aeval (MvPolynomial.X (0 : Fin 5)) (c_of k) * MvPolynomial.X (4 : Fin 5) ^ (k : ℕ))) =
            algebraMap R_D A_D (algebraMap (Polynomial BaseField) R_D d_all.1) *
              (g k • algebraMap A A_D (Ideal.Quotient.mk C (MvPolynomial.X (4 : Fin 5) ^ (k : ℕ)))) := fun k => by
          rw [map_mul (Ideal.Quotient.mk C), map_mul (algebraMap A A_D), ← hι_apply, Algebra.smul_def,
            ← mul_assoc, ← map_mul (algebraMap R_D A_D), ← hcg k]
          congr 1
          exact (hφ_eq (c_of k)).symm
        rw [Finset.sum_congr rfl fun k _ => hterm k, ← Finset.mul_sum, hg, mul_zero]
      have hinjA : Function.Injective (algebraMap A A_D) :=
        IsLocalization.injective A_D hSD_map_nzd
      exact Ideal.Quotient.eq_zero_iff_mem.mp (hinjA (h0.trans (map_zero _).symm))
    -- Yet `Q_poly` depends only on `Y, z` and has `z`-degree `< a = f.degreeOf 4`, so `f ∣ Q_poly` forces `Q_poly = 0`!
    have hQ1 : Q_poly.degreeOf 1 = 0 := by
      refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun k _ => ?_))
      refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
      have ha1 : (Polynomial.aeval (MvPolynomial.X (0 : Fin 5)) (c_of k) : Poly5s).degreeOf 1 = 0 := by
        rw [Polynomial.aeval_eq_sum_range]
        refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun r _ => ?_))
        rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
        exact (MvPolynomial.degreeOf_mul_le _ _ _).trans
          (by rw [MvPolynomial.degreeOf_C, MvPolynomial.degreeOf_X_pow_of_ne r (by decide)])
      rw [ha1, MvPolynomial.degreeOf_X_pow_of_ne _ (by decide)]
    have hQ2 : Q_poly.degreeOf 2 = 0 := by
      refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun k _ => ?_))
      refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
      have ha2 : (Polynomial.aeval (MvPolynomial.X (0 : Fin 5)) (c_of k) : Poly5s).degreeOf 2 = 0 := by
        rw [Polynomial.aeval_eq_sum_range]
        refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun r _ => ?_))
        rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
        exact (MvPolynomial.degreeOf_mul_le _ _ _).trans
          (by rw [MvPolynomial.degreeOf_C, MvPolynomial.degreeOf_X_pow_of_ne r (by decide)])
      rw [ha2, MvPolynomial.degreeOf_X_pow_of_ne _ (by decide)]
    have hQ3 : Q_poly.degreeOf 3 = 0 := by
      refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun k _ => ?_))
      refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
      have ha3 : (Polynomial.aeval (MvPolynomial.X (0 : Fin 5)) (c_of k) : Poly5s).degreeOf 3 = 0 := by
        rw [Polynomial.aeval_eq_sum_range]
        refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun r _ => ?_))
        rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
        exact (MvPolynomial.degreeOf_mul_le _ _ _).trans
          (by rw [MvPolynomial.degreeOf_C, MvPolynomial.degreeOf_X_pow_of_ne r (by decide)])
      rw [ha3, MvPolynomial.degreeOf_X_pow_of_ne _ (by decide)]
    have hQ4 : Q_poly.degreeOf 4 < a := by
      rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_lt_iff ha_pos]
      intro m hm
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hm
      obtain ⟨k, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
      rw [Polynomial.aeval_eq_sum_range, Finset.sum_mul, MvPolynomial.coeff_sum] at hne
      obtain ⟨r, _, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
        MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial] at hne2
      split_ifs at hne2 with heq
      · rw [← heq]; simp [k.2]
      · exact (hne2 rfl).elim
    have hQ_zero : Q_poly = 0 := by
      by_contra hQne
      have hsc : Q_poly ∈ scalarCurve5 f := by
        rw [← scalar5_ker hC hz hf h1 h2 h3 hfc]
        change scalarMap5 Q_poly ∈ C
        rwa [scalar5_fixed hQ1 hQ2 hQ3]
      have hdiv := (scalar5_mem (scalar5_fixed h1 h2 h3) Q_poly).mp hsc
      rw [scalar5_fixed hQ1 hQ2 hQ3] at hdiv
      exact hQ4.not_ge (degreeOf_part5 hQne hdiv 4)
    intro k
    have hc_zero : c_of k = 0 := by
      ext r
      have h0 : Q_poly.coeff (Finsupp.single 0 r + Finsupp.single 4 k.1) = 0 := by rw [hQ_zero]; simp
      dsimp only [Q_poly] at h0
      rw [MvPolynomial.coeff_sum] at h0
      have hterm : ∀ k' : Fin a,
          (Polynomial.aeval (MvPolynomial.X (0 : Fin 5)) (c_of k') * MvPolynomial.X (4 : Fin 5) ^ (k' : ℕ)).coeff
            (Finsupp.single 0 r + Finsupp.single 4 k.1) =
          if k' = k then (c_of k').coeff r else 0 := fun k' => by
        rw [Polynomial.aeval_eq_sum_range, Finset.sum_mul, MvPolynomial.coeff_sum]
        have hinner : ∀ r' ∈ Finset.range ((c_of k').natDegree + 1),
            ((c_of k').coeff r' • (MvPolynomial.X (0 : Fin 5) : Poly5s) ^ r' * MvPolynomial.X (4 : Fin 5) ^ (k' : ℕ)).coeff
              (Finsupp.single 0 r + Finsupp.single 4 k.1) =
            if r' = r ∧ k' = k then (c_of k').coeff r' else 0 := fun r' _ => by
          rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
            MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
          have hiff : Finsupp.single (0 : Fin 5) r' + Finsupp.single 4 k'.1 =
              Finsupp.single 0 r + Finsupp.single 4 k.1 ↔ r' = r ∧ k' = k := by
            constructor
            · intro h
              have h0' := DFunLike.congr_fun h (0 : Fin 5)
              have h4' := DFunLike.congr_fun h (4 : Fin 5)
              simp at h0' h4'
              exact ⟨h0', Fin.ext h4'⟩
            · rintro ⟨rfl, rfl⟩; rfl
          by_cases hrk : r' = r ∧ k' = k
          · rw [ite_eq_left (hiff.mpr hrk), ite_eq_left hrk]
          · rw [ite_eq_right (mt hiff.mp hrk), ite_eq_right hrk]
        rw [Finset.sum_congr rfl hinner]
        by_cases hk' : k' = k
        · subst hk'
          rw [ite_eq_left rfl]
          by_cases hr_lt : r ∈ Finset.range ((c_of k').natDegree + 1)
          · rw [Finset.sum_eq_single r (fun r' _ hrr => ite_eq_right fun h => hrr h.1)
              (fun h => (h hr_lt).elim), ite_eq_left ⟨rfl, rfl⟩]
          · have hsum0 : (∑ r' ∈ Finset.range ((c_of k').natDegree + 1),
                if r' = r ∧ k' = k' then (c_of k').coeff r' else 0) = 0 :=
              Finset.sum_eq_zero fun r' hr' => ite_eq_right (fun (h : r' = r ∧ k' = k') => hr_lt (h.1 ▸ hr'))
            rw [hsum0,
              Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Finset.mem_range] at hr_lt; omega)]
        · rw [ite_eq_right hk']
          exact Finset.sum_eq_zero fun r' _ => ite_eq_right fun h => hk' h.2
      rw [Finset.sum_congr rfl (fun k' _ => hterm k'),
        Finset.sum_eq_single k (fun k' _ hk' => ite_eq_right hk') (fun h => (h (Finset.mem_univ k)).elim),
        ite_eq_left rfl] at h0
      exact h0
    have hmul0 : algebraMap (Polynomial BaseField) R_D d_all.1 * g k = 0 := by
      rw [← hcg k, hc_zero, map_zero]
    have hu_all : IsUnit (algebraMap (Polynomial BaseField) R_D d_all.1) :=
      IsLocalization.map_units R_D d_all
    exact hu_all.mul_right_eq_zero.mp hmul0
  have ha_le_card : a ≤ Fintype.card ι_b := by
    have hcard_le := hli_z.cardinal_le_rank
    have hrank : Module.rank R_D A_D = Fintype.card ι_b := by
      rw [← bas.mk_eq_rank'', Cardinal.mk_fintype]
    rw [hrank, Cardinal.mk_fintype, Fintype.card_fin] at hcard_le
    exact_mod_cast hcard_le
  -- Step B: Pick `α : BaseField` with `D.eval α ≠ 0` and build a surjection
  -- `Poly5s ⧸ (C ⊔ Ideal.span {X 0 - C α}) →ₗ[BaseField] (ι_b → BaseField)`.
  have hex_α : ∃ α : BaseField, D.eval α ≠ 0 := by
    by_contra! hall
    have hsub : (Set.univ : Set BaseField) ⊆ (D.roots.toFinset : Set BaseField) := by
      intro x _
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hD_ne, Polynomial.IsRoot]
      exact hall x
    exact Set.infinite_univ ((D.roots.toFinset.finite_toSet).subset hsub)
  obtain ⟨α, hα⟩ := hex_α
  let ev_α :=
    IsLocalization.lift (M := S_D) (S := R_D) (g := Polynomial.evalRingHom α) (by
      rintro ⟨_, k, rfl⟩
      simp only [Polynomial.coe_evalRingHom, map_pow]
      exact (isUnit_iff_ne_zero.mpr hα).pow k)
  have hev_α_eq (p : Polynomial BaseField) :
      ev_α (algebraMap (Polynomial BaseField) R_D p) = p.eval α :=
    IsLocalization.lift_eq _ p
  have hev_α_C (c : BaseField) : ev_α (algebraMap BaseField R_D c) = c := by
    rw [IsScalarTower.algebraMap_apply BaseField (Polynomial BaseField) R_D,
      hev_α_eq, Polynomial.algebraMap_apply, Polynomial.eval_C]
    simp
  let Φ_raw : Poly5s →ₗ[BaseField] (ι_b → BaseField) :=
    { toFun := fun P i => ev_α (bas.repr (algebraMap A A_D (Ideal.Quotient.mk C P)) i)
      map_add' := fun P Q => by ext i; simp [map_add]
      map_smul' := fun c P => by
        ext i
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        have hq_sm : Ideal.Quotient.mk C (c • P) = c • Ideal.Quotient.mk C P :=
          map_smul (Ideal.Quotient.mkₐ BaseField C) c P
        have hsm : algebraMap A A_D (c • Ideal.Quotient.mk C P) =
            (algebraMap BaseField R_D c) • algebraMap A A_D (Ideal.Quotient.mk C P) := by
          rw [Algebra.smul_def, Algebra.smul_def (A := A), map_mul]
          congr 1
          rw [← IsScalarTower.algebraMap_apply BaseField A A_D,
            IsScalarTower.algebraMap_apply BaseField R_D A_D]
        rw [hq_sm, hsm, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, hev_α_C] }
  let J_α : Ideal Poly5s := C ⊔ Ideal.span {MvPolynomial.X (0 : Fin 5) - MvPolynomial.C α}
  have hker_J : J_α.restrictScalars BaseField ≤ LinearMap.ker Φ_raw := by
    intro P hP
    rw [LinearMap.mem_ker]
    obtain ⟨c, hc, q, hq, rfl⟩ := Submodule.mem_sup.mp hP
    rw [map_add]
    have hc0 : Φ_raw c = 0 := by
      ext i; simp [Φ_raw, Ideal.Quotient.eq_zero_iff_mem.mpr hc]
    obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp hq
    have hq0 : Φ_raw ((MvPolynomial.X (0 : Fin 5) - MvPolynomial.C α) * u) = 0 := by
      ext i
      dsimp only [Φ_raw, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      have hfactor : algebraMap A A_D (Ideal.Quotient.mk C ((MvPolynomial.X 0 - MvPolynomial.C α) * u)) =
          (algebraMap (Polynomial BaseField) R_D (Polynomial.X - Polynomial.C α)) •
            algebraMap A A_D (Ideal.Quotient.mk C u) := by
        rw [Algebra.smul_def, map_mul, map_mul]
        congr 1
        have hlin : Ideal.Quotient.mk C (MvPolynomial.X (0 : Fin 5) - MvPolynomial.C α) =
            ι (Polynomial.X - Polynomial.C α) := by
          rw [hι_apply]; simp
        rw [hlin]
        exact (hφ_eq _).symm
      rw [hfactor, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, hev_α_eq]
      simp
    rw [hc0, hq0, add_zero]
  let Φ : (Poly5s ⧸ J_α) →ₗ[BaseField] (ι_b → BaseField) :=
    Submodule.liftQ (J_α.restrictScalars BaseField) Φ_raw hker_J
  have hΦ_surj : Function.Surjective Φ := by
    intro v
    have hlift : ∀ i : ι_b, ∃ (P : Poly5s) (d : S_D),
        bas i * algebraMap A A_D (ι d.1) = algebraMap A A_D (Ideal.Quotient.mk C P) := fun i => by
      obtain ⟨⟨x, ⟨_, s, hs, rfl⟩⟩, hx⟩ := IsLocalization.surj (S_D.map ι.toRingHom) (bas i)
      obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact ⟨P, ⟨s, hs⟩, hx⟩
    choose P_of d_of hPd_eq using hlift
    have hda_ne : ∀ i : ι_b, (d_of i).1.eval α ≠ 0 := fun i => by
      obtain ⟨k, hk⟩ := (d_of i).2
      rw [← hk, Polynomial.eval_pow]; exact pow_ne_zero k hα
    let P_sum : Poly5s := ∑ i : ι_b, (v i * ((d_of i).1.eval α)⁻¹) • P_of i
    refine ⟨Ideal.Quotient.mk J_α P_sum, ?_⟩
    change Φ_raw P_sum = v
    ext j
    have hPi : ∀ i : ι_b, Φ_raw (P_of i) j = if i = j then (d_of i).1.eval α else 0 := fun i => by
      dsimp only [Φ_raw, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← hPd_eq i]
      have hsm : bas i * algebraMap A A_D (ι (d_of i).1) =
          algebraMap (Polynomial BaseField) R_D (d_of i).1 • bas i := by
        rw [Algebra.smul_def, mul_comm]
        congr 1
        exact (hφ_eq (d_of i).1).symm
      rw [hsm, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, hev_α_eq, bas.repr_self,
        Finsupp.single_apply]
      split_ifs <;> simp
    dsimp only [P_sum]
    rw [map_sum, Finset.sum_apply]
    simp_rw [map_smul, Pi.smul_apply, smul_eq_mul, hPi]
    rw [Finset.sum_eq_single j]
    · simp only [ite_true, mul_assoc, inv_mul_cancel₀ (hda_ne j), mul_one]
    · intro i _ hij; simp [hij]
    · intro h; exact (h (Finset.mem_univ j)).elim
  -- Step C: `Fintype.card ι_b ≤ finrank BaseField (Poly5s ⧸ J_α) ≤ curveDeg5 C Y0Class5`.
  have hXα_not : MvPolynomial.X (0 : Fin 5) - MvPolynomial.C α ∉ C := by
    have hEq : MvPolynomial.X (0 : Fin 5) - MvPolynomial.C α =
        Polynomial.aeval (MvPolynomial.X (0 : Fin 5)) (Polynomial.X - Polynomial.C α) := by simp
    rw [hEq]
    exact hy _ (Polynomial.X_sub_C_ne_zero α)
  have hreg_α : IsLeftRegular (Ideal.Quotient.mk C (MvPolynomial.X (0 : Fin 5) - MvPolynomial.C α)) :=
    IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hXα_not)
  have hdim0 : DimLE5 J_α 0 := dimLE5_after_section hreg_α hdim
  have hfinQ : Module.Finite BaseField (Poly5s ⧸ J_α) := by
    by_cases htop : J_α = ⊤
    · rw [htop]; infer_instance
    · exact MvPolynomial.moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero
        (Nat.eq_zero_of_le_zero ((dimLE5_iff_hilbert_le htop 0).mp hdim0))
  have hcard_le_fin : Fintype.card ι_b ≤ Module.finrank BaseField (Poly5s ⧸ J_α) := by
    have h1 := LinearMap.finrank_le_finrank_of_surjective hΦ_surj
    rwa [Module.finrank_pi] at h1
  let cs : Fin 5 → Class5 := ![Y0Class5, unitClass5, unitClass5, unitClass5, unitClass5]
  have hcov : CoversCoords5 cs :=
    ⟨⟨1, by simp [cs, unitClass5, unitCap5]⟩, ⟨1, by simp [cs, unitClass5, unitCap5]⟩,
     ⟨1, by simp [cs, unitClass5, unitCap5]⟩, ⟨1, by simp [cs, unitClass5, unitCap5]⟩,
     ⟨1, by simp [cs, unitClass5, unitCap5]⟩⟩
  have hcap_α : HasCap5 (MvPolynomial.X (0 : Fin 5) - MvPolynomial.C α) Y0Class5 := by
    intro m hm
    rw [sub_eq_add_neg] at hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hm1 | hm2
    · exact hasCap5_X_0 m hm1
    · rw [MvPolynomial.support_neg] at hm2
      have hm0 : m = 0 := Finset.mem_singleton.mp (MvPolynomial.support_C_subset hm2)
      subst hm0; simp [Support5Cap, Y0Class5]
  have hcut : mixedDeg5 cs J_α ∅ ≤ curveDeg5 C Y0Class5 := by
    have h := properCut5_poly5 cs C ∅ 0 (by simp) (by simpa using hdim)
      (MvPolynomial.X 0 - MvPolynomial.C α) hcap_α hreg_α
    simpa [curveDeg5, cs] using h
  rw [mixedDeg5_empty_eq_finrank hcov hdim0] at hcut
  exact le_trans (by exact_mod_cast ha_le_card.trans hcard_le_fin) hcut

theorem projection5_aux {C : Ideal Poly5s} (hC : C.IsPrime) (hdim : DimLE5 C 1)
    (hz : ∀ p : Polynomial BaseField, p ≠ 0 → Polynomial.aeval (MvPolynomial.X (4 : Fin 5)) p ∉ C)
    (hy : ∀ p : Polynomial BaseField, p ≠ 0 → Polynomial.aeval (MvPolynomial.X (0 : Fin 5)) p ∉ C)
    {n : ℕ} {g : Poly4Z} (hg : g ∈ room4BJ n 0) (hn : g ≠ 0) (hm : g ∈ C.map toPoly4Z) :
    ∃ f : Poly5s, Irreducible f ∧ f ∈ C ∧
      f.degreeOf 1 = 0 ∧ f.degreeOf 2 = 0 ∧ f.degreeOf 3 = 0 ∧
      f.degreeOf 0 ≤ n ∧ (f.degreeOf 4 : ℚ) ≤ curveDeg5 C Y0Class5 := by
  obtain ⟨d, P, hdn, ⟨h1, h2, h3, h0⟩, he⟩ := clear_line5 hg
  have hPc : P ∈ C := (mem_map_toPoly4Z_iff_of_dom_z hC hz P).mp
    (he ▸ (C.map toPoly4Z).mul_mem_left (toPoly4Z (Polynomial.aeval (MvPolynomial.X 4) d)) hm)
  have ha : toPoly4Z (Polynomial.aeval (MvPolynomial.X (4 : Fin 5)) d) ≠ 0 := by
    rw [← map_zero toPoly4Z]
    exact toPoly4Z_injective.ne fun h => hz d hdn (h.symm ▸ C.zero_mem)
  have hP : P ≠ 0 := fun h => mul_ne_zero ha hn (by rw [he, h, map_zero])
  obtain ⟨f, hf, hfc, hfp⟩ := prime_part5 hC P hP hPc
  have h1f := Nat.eq_zero_of_le_zero ((degreeOf_part5 hP hfp 1).trans h1.le)
  have h2f := Nat.eq_zero_of_le_zero ((degreeOf_part5 hP hfp 2).trans h2.le)
  have h3f := Nat.eq_zero_of_le_zero ((degreeOf_part5 hP hfp 3).trans h3.le)
  exact ⟨f, hf, hfc, h1f, h2f, h3f, (degreeOf_part5 hP hfp 0).trans h0,
    deg_z_le_curveDeg5_Y0 hC hdim hz hy hf h1f h2f h3f hfc⟩

private lemma toPoly4Z_monomial_eq (a : Fin 5 →₀ ℕ) (c : BaseField) :
    toPoly4Z (MvPolynomial.monomial a c) =
      MvPolynomial.monomial
        (Finsupp.single 0 (a 0) + Finsupp.single 1 (a 1) +
          Finsupp.single 2 (a 2) + Finsupp.single 3 (a 3))
        (algebraMap (Polynomial BaseField) RatZ (Polynomial.C c * Polynomial.X ^ a 4)) := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_five]
  simp only [map_mul, map_pow, toPoly4Z, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
    RingHom.coe_comp, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hc : algebraMap BaseField RatZ c = algebraMap (Polynomial BaseField) RatZ (Polynomial.C c) := rfl
  rw [hc, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial]
  simp only [MvPolynomial.monomial_mul_monomial, mul_one]
  rw [mul_comm (MvPolynomial.monomial _ (1 : RatZ)) (MvPolynomial.C _ ^ a 4), ← mul_assoc,
    ← map_pow MvPolynomial.C, ← map_mul MvPolynomial.C, MvPolynomial.C_mul_monomial, mul_one,
    ← map_pow (algebraMap (Polynomial BaseField) RatZ), ← map_mul (algebraMap (Polynomial BaseField) RatZ)]

private lemma scalar5_fin_over_z {f : Poly5s} (hf : Irreducible f)
    (h1 : f.degreeOf 1 = 0) (h2 : f.degreeOf 2 = 0) (h3 : f.degreeOf 3 = 0)
    (hz : ∀ p : Polynomial BaseField, p ≠ 0 → Polynomial.aeval (MvPolynomial.X (4 : Fin 5)) p ∉ scalarCurve5 f) :
    Module.Finite RatZ (Poly4Z ⧸ (scalarCurve5 f).map toPoly4Z) ∧
    1 ≤ Module.finrank RatZ (Poly4Z ⧸ (scalarCurve5 f).map toPoly4Z) ∧
    Module.finrank RatZ (Poly4Z ⧸ (scalarCurve5 f).map toPoly4Z) ≤ f.degreeOf 0 := by
  have hfix := scalar5_fixed h1 h2 h3
  have hP_prime : ((scalarCurve5 f).map toPoly4Z).IsPrime :=
    isPrime_map_toPoly4Z_of_dom_z (scalar5_prime hf hfix) hz
  set P := (scalarCurve5 f).map toPoly4Z
  -- `toPoly4Z f` is a nonzero `Y`-only polynomial in `P` of `Y`-degree `d0 := f.degreeOf 0 ≥ 1`.
  let pf : Poly4Z := toPoly4Z f
  have hpf_mem : pf ∈ P := Ideal.mem_map_of_mem toPoly4Z (Ideal.subset_span (by simp [scalarCurve5]))
  have hpf_ne : pf ≠ 0 := by
    intro h0; exact hf.ne_zero (toPoly4Z_injective (h0.trans (map_zero _).symm))
  have hpf_supp : ∀ m ∈ pf.support, m 0 ≤ f.degreeOf 0 ∧ m 1 = 0 ∧ m 2 = 0 ∧ m 3 = 0 := by
    intro m hm
    have hcoeff_ne : pf.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    -- Pull `pf = toPoly4Z f` back to `f.support`.
    have hex : ∃ a ∈ f.support, a 0 = m 0 ∧ a 1 = m 1 ∧ a 2 = m 2 ∧ a 3 = m 3 := by
      by_contra! hno
      apply hcoeff_ne
      dsimp only [pf]
      rw [f.as_sum, map_sum, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun a ha => ?_
      rw [toPoly4Z_monomial_eq, MvPolynomial.coeff_monomial, ite_eq_right]
      intro heq
      obtain ⟨h0', h1', h2', h3'⟩ := single4_eval (a 0) (a 1) (a 2) (a 3)
      have hm0 : a 0 = m 0 := by simpa [h0'] using DFunLike.congr_fun heq (0 : Fin 4)
      have hm1 : a 1 = m 1 := by simpa [h1'] using DFunLike.congr_fun heq (1 : Fin 4)
      have hm2 : a 2 = m 2 := by simpa [h2'] using DFunLike.congr_fun heq (2 : Fin 4)
      have hm3 : a 3 = m 3 := by simpa [h3'] using DFunLike.congr_fun heq (3 : Fin 4)
      exact hno a ha hm0 hm1 hm2 hm3
    obtain ⟨a, ha, ha0, ha1, ha2, ha3⟩ := hex
    exact ⟨ha0 ▸ sup_exp5 ha 0, ha1 ▸ Nat.eq_zero_of_le_zero ((sup_exp5 ha 1).trans h1.le),
      ha2 ▸ Nat.eq_zero_of_le_zero ((sup_exp5 ha 2).trans h2.le),
      ha3 ▸ Nat.eq_zero_of_le_zero ((sup_exp5 ha 3).trans h3.le)⟩
  -- Build a univariate polynomial `qY : Polynomial RatZ` representing `pf` in `X 0`.
  let qY : Polynomial RatZ := ∑ m ∈ pf.support, Polynomial.monomial (m 0) (pf.coeff m)
  have hqY_eval : Polynomial.aeval (MvPolynomial.X (0 : Fin 4)) qY = pf := by
    dsimp only [qY]
    rw [map_sum]
    conv_rhs => rw [pf.as_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    obtain ⟨_, hm1, hm2, hm3⟩ := hpf_supp m hm
    rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.C_mul_monomial, mul_one]
    have hexp : Finsupp.single (0 : Fin 4) (m 0) = m := by
      ext i; fin_cases i <;> simp [hm1, hm2, hm3]
    rw [hexp]
  have hqY_ne : qY ≠ 0 := fun h0 => hpf_ne (by rw [← hqY_eval, h0, map_zero])
  have hqY_deg : qY.natDegree ≤ f.degreeOf 0 := by
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun m hm => ?_)
    exact (Polynomial.natDegree_monomial_le _).trans (hpf_supp m hm).1
  -- Every element of `Poly4Z ⧸ P` lies in `span RatZ {mk P (X 0 ^ j) | j < qY.natDegree}`.
  let basFun : Fin qY.natDegree → Poly4Z ⧸ P := fun j => Ideal.Quotient.mk P (MvPolynomial.X 0 ^ (j : ℕ))
  have hspan_top : Submodule.span RatZ (Set.range basFun) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
    -- First project `g` to `RatZ[X 0]` modulo `X 1, X 2, X 3 ∈ P`.
    let π0 : Poly4Z →ₐ[RatZ] Polynomial RatZ := MvPolynomial.aeval ![Polynomial.X, 0, 0, 0]
    have hX1 : MvPolynomial.X (1 : Fin 4) ∈ P := by
      have : toPoly4Z (MvPolynomial.X (1 : Fin 5)) ∈ P :=
        Ideal.mem_map_of_mem toPoly4Z (Ideal.subset_span (by simp))
      simpa [toPoly4Z] using this
    have hX2 : MvPolynomial.X (2 : Fin 4) ∈ P := by
      have : toPoly4Z (MvPolynomial.X (2 : Fin 5)) ∈ P :=
        Ideal.mem_map_of_mem toPoly4Z (Ideal.subset_span (by simp))
      simpa [toPoly4Z] using this
    have hX3 : MvPolynomial.X (3 : Fin 4) ∈ P := by
      have : toPoly4Z (MvPolynomial.X (3 : Fin 5)) ∈ P :=
        Ideal.mem_map_of_mem toPoly4Z (Ideal.subset_span (by simp))
      simpa [toPoly4Z] using this
    have hg_mod : ∀ g0 : Poly4Z, Ideal.Quotient.mk P g0 =
        Ideal.Quotient.mk P (Polynomial.aeval (MvPolynomial.X 0) (π0 g0)) := fun g0 => by
      apply sub_eq_zero.mp; rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      induction g0 using MvPolynomial.induction_on with
      | C r => simp [π0, MvPolynomial.algebraMap_eq]
      | add a b ha hb => rw [map_add, map_add, add_sub_add_comm]; exact P.add_mem ha hb
      | mul_X a k ha =>
        rw [map_mul, map_mul]
        have hx : MvPolynomial.X k - Polynomial.aeval (MvPolynomial.X 0) (π0 (MvPolynomial.X k)) ∈ P := by
          fin_cases k <;> simp [π0, hX1, hX2, hX3]
        convert P.add_mem (P.mul_mem_right (MvPolynomial.X k) ha)
          (P.mul_mem_left (Polynomial.aeval (MvPolynomial.X 0) (π0 a)) hx) using 1
        ring
    rw [hg_mod g]
    have hrem_eq : Ideal.Quotient.mk P (Polynomial.aeval (MvPolynomial.X 0) (π0 g)) =
        Ideal.Quotient.mk P (Polynomial.aeval (MvPolynomial.X 0) (π0 g % qY)) := by
      have hdiv' : π0 g = qY * (π0 g / qY) + π0 g % qY := (EuclideanDomain.div_add_mod _ _).symm
      conv_lhs => rw [hdiv']
      rw [map_add, map_mul, map_add, map_mul, hqY_eval,
        Ideal.Quotient.eq_zero_iff_mem.mpr hpf_mem, zero_mul, zero_add]
    have hrem_lt : (π0 g % qY).degree < qY.degree := EuclideanDomain.mod_lt _ hqY_ne
    rw [hrem_eq, (π0 g % qY).as_sum_range_C_mul_X_pow, map_sum, map_sum]
    refine Submodule.sum_mem _ fun j hj => ?_
    rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, MvPolynomial.algebraMap_eq]
    by_cases hcz : (π0 g % qY).coeff j = 0
    · simp [hcz]
    · have hj_lt : j < qY.natDegree := by
        have hle : (j : WithBot ℕ) ≤ (π0 g % qY).degree := Polynomial.le_degree_of_ne_zero hcz
        have hlt := hle.trans_lt hrem_lt
        rw [Polynomial.degree_eq_natDegree hqY_ne] at hlt
        exact WithBot.coe_lt_coe.mp hlt
      have hsm : Ideal.Quotient.mk P (MvPolynomial.C ((π0 g % qY).coeff j) * MvPolynomial.X (0 : Fin 4) ^ j) =
          ((π0 g % qY).coeff j) • basFun ⟨j, hj_lt⟩ := by
        rw [← MvPolynomial.smul_eq_C_mul]
        exact map_smul (Ideal.Quotient.mkₐ RatZ P) ((π0 g % qY).coeff j) (MvPolynomial.X 0 ^ j)
      rw [hsm]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, hj_lt⟩, rfl⟩)
  have hfin : Module.Finite RatZ (Poly4Z ⧸ P) :=
    Module.Finite.of_fg_top ⟨Finset.univ.image basFun, by
      simpa [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hspan_top⟩
  have hpos : 1 ≤ Module.finrank RatZ (Poly4Z ⧸ P) := by
    haveI : Nontrivial (Poly4Z ⧸ P) := Ideal.Quotient.nontrivial_iff.mpr hP_prime.ne_top
    exact Module.finrank_pos
  have hle : Module.finrank RatZ (Poly4Z ⧸ P) ≤ f.degreeOf 0 := by
    have h1 := finrank_span_le_card (R := RatZ) (Set.range basFun)
    have h2 : (Set.range basFun).toFinset.card ≤ qY.natDegree :=
      (Set.toFinset_range basFun ▸ Finset.card_image_le).trans (by simp)
    rw [hspan_top, finrank_top] at h1
    exact (h1.trans (by simpa using h2)).trans hqY_deg
  exact ⟨hfin, hpos, hle⟩

/-- Construct `IsolatedCurve33J_7065 T k (plain5 (n + 2)) (scalarCurve5 f)` for any `(Y, z)`
irreducible `f ∈ C` with `f.degreeOf 0 ≤ n`. -/
theorem scalar5_isolated {T k n : ℕ} {C : Ideal Poly5s} (hC : C.IsPrime)
    (hz : ∀ p : Polynomial BaseField, p ≠ 0 → Polynomial.aeval (MvPolynomial.X (4 : Fin 5)) p ∉ C)
    (hy : ∀ p : Polynomial BaseField, p ≠ 0 → Polynomial.aeval (MvPolynomial.X (0 : Fin 5)) p ∉ C)
    {f : Poly5s} (hf : Irreducible f) (hfc : f ∈ C)
    (h1 : f.degreeOf 1 = 0) (h2 : f.degreeOf 2 = 0) (h3 : f.degreeOf 3 = 0)
    (hfn : f.degreeOf 0 ≤ n) (hsmall : n < p7000)
    (heps : 1000 * lamMode1_5 T k (plain5 (n + 2)) < 129 * p7000) :
    IsolatedCurve33J_7065 T k (plain5 (n + 2)) (scalarCurve5 f) := by
  have hfix := scalar5_fixed h1 h2 h3
  have hsc_prime : (scalarCurve5 f).IsPrime := scalar5_prime hf hfix
  have hker := scalar5_ker hC hz hf h1 h2 h3 hfc
  have hdom_z : ∀ p : Polynomial BaseField, p ≠ 0 →
      Polynomial.aeval (MvPolynomial.X (4 : Fin 5)) p ∉ scalarCurve5 f := by
    intro p hp hmem
    rw [← hker] at hmem
    change scalarMap5 (Polynomial.aeval (MvPolynomial.X 4) p) ∈ C at hmem
    have heq : scalarMap5 (Polynomial.aeval (MvPolynomial.X (4 : Fin 5)) p) =
        Polynomial.aeval (MvPolynomial.X (4 : Fin 5)) p := by
      clear hp hmem
      induction p using Polynomial.induction_on' with
      | add a b ha hb => rw [map_add, map_add, ha, hb]
      | monomial m c => simp [Polynomial.aeval_monomial, scalarMap5, MvPolynomial.algebraMap_eq]
    exact hz p hp (heq ▸ hmem)
  have hdom_Y : ∀ p : Polynomial BaseField, p ≠ 0 →
      Polynomial.aeval (MvPolynomial.X (0 : Fin 5)) p ∉ scalarCurve5 f := by
    intro p hp hmem
    rw [← hker] at hmem
    change scalarMap5 (Polynomial.aeval (MvPolynomial.X 0) p) ∈ C at hmem
    have heq : scalarMap5 (Polynomial.aeval (MvPolynomial.X (0 : Fin 5)) p) =
        Polynomial.aeval (MvPolynomial.X (0 : Fin 5)) p := by
      clear hp hmem
      induction p using Polynomial.induction_on' with
      | add a b ha hb => rw [map_add, map_add, ha, hb]
      | monomial m c => simp [Polynomial.aeval_monomial, scalarMap5, MvPolynomial.algebraMap_eq]
    exact hy p hp (heq ▸ hmem)
  obtain ⟨hfin, hpos, hle⟩ := scalar5_fin_over_z hf h1 h2 h3 hdom_z
  have hmap_prime : ((scalarCurve5 f).map toPoly4Z).IsPrime :=
    isPrime_map_toPoly4Z_of_dom_z hsc_prime hdom_z
  let s : Fin 4 → Cap5 := ![box5 (f.degreeOf 0) 0, box5 1 1, box5 2 2, box5 3 3]
  let P : Fin 4 → Poly4Z := ![toPoly4Z f, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3]
  have hspan_eq : Ideal.span ({P 0, P 1, P 2, P 3} : Set Poly4Z) = (scalarCurve5 f).map toPoly4Z := by
    dsimp only [scalarCurve5, P]
    rw [Ideal.map_span]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨f, Or.inl rfl, rfl⟩
      · exact ⟨MvPolynomial.X 1, Or.inr (Or.inl rfl), by simp [toPoly4Z]⟩
      · exact ⟨MvPolynomial.X 2, Or.inr (Or.inr (Or.inl rfl)), by simp [toPoly4Z]⟩
      · exact ⟨MvPolynomial.X 3, Or.inr (Or.inr (Or.inr rfl)), by simp [toPoly4Z]⟩
    · rintro ⟨y, rfl | rfl | rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (by simp [toPoly4Z]))
      · exact Or.inr (Or.inr (Or.inl (by simp [toPoly4Z])))
      · exact Or.inr (Or.inr (Or.inr (by simp [toPoly4Z])))
  have hsupp_f : ∀ m ∈ (toPoly4Z f).support, m ∈ Support5BJ4 (f.degreeOf 0) 0 := by
    intro m hm
    have hne : (toPoly4Z f).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    have hex : ∃ a ∈ f.support, a 0 = m 0 ∧ a 1 = m 1 ∧ a 2 = m 2 ∧ a 3 = m 3 := by
      by_contra! hno
      apply hne
      rw [f.as_sum, map_sum, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun a ha => ?_
      rw [toPoly4Z_monomial_eq, MvPolynomial.coeff_monomial, ite_eq_right]
      intro heq
      obtain ⟨h0', h1', h2', h3'⟩ := single4_eval (a 0) (a 1) (a 2) (a 3)
      have hm0 : a 0 = m 0 := by simpa [h0'] using DFunLike.congr_fun heq (0 : Fin 4)
      have hm1 : a 1 = m 1 := by simpa [h1'] using DFunLike.congr_fun heq (1 : Fin 4)
      have hm2 : a 2 = m 2 := by simpa [h2'] using DFunLike.congr_fun heq (2 : Fin 4)
      have hm3 : a 3 = m 3 := by simpa [h3'] using DFunLike.congr_fun heq (3 : Fin 4)
      exact hno a ha hm0 hm1 hm2 hm3
    obtain ⟨a, ha, ha0, ha1, ha2, ha3⟩ := hex
    have h0a := sup_exp5 ha 0
    have h1a := Nat.eq_zero_of_le_zero ((sup_exp5 ha 1).trans h1.le)
    have h2a := Nat.eq_zero_of_le_zero ((sup_exp5 ha 2).trans h2.le)
    have h3a := Nat.eq_zero_of_le_zero ((sup_exp5 ha 3).trans h3.le)
    simp only [Support5BJ4, Set.mem_ofPred_eq]; omega
  refine ⟨hsc_prime, chamber5_plain5 (n + 2), by simp [plain5, box5], heps,
    hdom_z, hdom_Y, hfin, hpos, hle.trans_lt (hfn.trans_lt hsmall), s, P, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [s, Chamber5, box5]
  · simp only [s, plain5, box5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
  · simp only [s, plain5, box5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
  · intro i m hm
    fin_cases i
    · exact hsupp_f m hm
    · have : m = Finsupp.single 1 1 := by simpa [P, MvPolynomial.support_X] using hm
      subst this; simp [s, box5, Support5BJ4]
    · have : m = Finsupp.single 2 1 := by simpa [P, MvPolynomial.support_X] using hm
      subst this; simp [s, box5, Support5BJ4]
    · have : m = Finsupp.single 3 1 := by simpa [P, MvPolynomial.support_X] using hm
      subst this; simp [s, box5, Support5BJ4]
  · rw [hspan_eq]
    exact ⟨⟨hmap_prime, le_rfl⟩, fun _ h _ => h.2⟩

private lemma scalar5_aeval_filtered {h A : ℕ} {u del} (M : P1.ModelAt h u del)
    {Γ : Finset K} (F : P1.FamilyAt A M Γ) (γ : K) (P : Poly5s) :
    MvPolynomial.aeval (filteredJet5 false false false M F γ) P =
      MvPolynomial.aeval (jetPoint5 M F γ) (scalarMap5 P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [scalarMap5]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p k hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    fin_cases k <;> simp [scalarMap5, filteredJet5, jetPoint5]

lemma Kcost1_5_mono {T k : ℕ} {c L : Cap5}
    (hlam : lamMode1_5 T k c ≤ lamMode1_5 T k L)
    (hguard : 1000 * lamMode1_5 T k L < 129 * p7000) :
    Kcost1_5 T k c ≤ Kcost1_5 T k L := by
  unfold Kcost1_5
  set D : ℕ := 129 * p7000
  set n1 : ℕ := D - 1000 * lamMode1_5 T k c
  set n2 : ℕ := D - 1000 * lamMode1_5 T k L
  have hn_le : n2 ≤ n1 := Nat.sub_le_sub_left (Nat.mul_le_mul_left 1000 hlam) D
  have hn2_pos : 0 < n2 := Nat.sub_pos_of_lt hguard
  have hn1_pos : 0 < n1 := lt_of_lt_of_le hn2_pos hn_le
  apply max_le_max_left
  have h1sq : 0 < n1 * n1 := Nat.mul_pos hn1_pos hn1_pos
  have h2sq : 0 < n2 * n2 := Nat.mul_pos hn2_pos hn2_pos
  have hcross : (40000 * D * (D + n1)) * (n2 * n2) ≤ (40000 * D * (D + n2)) * (n1 * n1) := by
    have h1 : n2 * n2 ≤ n1 * n1 := Nat.mul_le_mul hn_le hn_le
    have h2 : n2 * (n1 * n2) ≤ n1 * (n1 * n2) := Nat.mul_le_mul_right _ hn_le
    have h3 : (D + n1) * (n2 * n2) ≤ (D + n2) * (n1 * n1) := by nlinarith
    calc (40000 * D * (D + n1)) * (n2 * n2) = (40000 * D) * ((D + n1) * (n2 * n2)) := by ring
      _ ≤ (40000 * D) * ((D + n2) * (n1 * n1)) := Nat.mul_le_mul_left _ h3
      _ = (40000 * D * (D + n2)) * (n1 * n1) := by ring
  set M2 := 40000 * D * (D + n2)
  set m2 := n2 * n2
  set q2 := (M2 + m2 - 1) / m2
  have hq2_ge : M2 ≤ q2 * m2 := by
    have h1 := Nat.div_add_mod (M2 + m2 - 1) m2
    have h2 := Nat.mod_lt (M2 + m2 - 1) h2sq
    rw [mul_comm] at h1
    change q2 * m2 + (M2 + m2 - 1) % m2 = M2 + m2 - 1 at h1
    omega
  have hmul1 : (40000 * D * (D + n1)) * m2 ≤ q2 * (n1 * n1) * m2 := by
    calc (40000 * D * (D + n1)) * m2 ≤ M2 * (n1 * n1) := hcross
      _ ≤ q2 * m2 * (n1 * n1) := Nat.mul_le_mul_right _ hq2_ge
      _ = q2 * (n1 * n1) * m2 := by ring
  have hmul2 : 40000 * D * (D + n1) ≤ q2 * (n1 * n1) := Nat.le_of_mul_le_mul_right hmul1 h2sq
  rw [Nat.div_le_iff_le_mul_add_pred h1sq]
  have hsub : 40000 * D * (D + n1) + n1 * n1 - 1 = 40000 * D * (D + n1) + (n1 * n1 - 1) := by omega
  rw [hsub, mul_comm (n1 * n1) q2]; exact Nat.add_le_add_right hmul2 (n1 * n1 - 1)

lemma plain5_lam {T k m : ℕ} {L : Cap5} (hT : n7065 ≤ 2 * T) (hc : Chamber5 L) (hm : m ≤ L.1) :
    lamMode1_5 T k (plain5 m) ≤ lamMode1_5 T k L := by
  simp only [lamMode1_5, plain5, box5, Nat.sub_zero, mul_zero, add_zero]
  have h1 : n7065 + k - 2 * T ≤ k := by omega
  have h2 : L.2.1 ≤ L.1 := hc
  have h3 := Nat.mul_le_mul_left (n7065 + k - 2 * T) hm
  have h4 := Nat.mul_le_mul_right L.2.1 h1
  have h5 := congrArg (fun u => (n7065 + k - 2 * T) * u) (Nat.sub_add_cancel h2)
  rw [mul_add] at h5
  rw [← h5] at h3
  exact h3.trans (Nat.add_le_add_left h4 _)

/-- **Branch 1 (`plain5_price`):** Whenever `¬ alone4 (C.map toPoly4Z) n` (a nonzero `Y`-only
polynomial of degree `≤ n` lies in `C.map toPoly4Z`), `filtered_jet_7065 false false false` prices
`Γ_C` directly at `(plain5 (n + 2))`! -/
theorem plain5_price (T h_cap : ℕ) (ohLo ohHi : ℤ)
    (hoh_nn : 0 ≤ ohLo)
    (hmargin : n7065 < 7 * (T - (b7065 + ohHi.toNat)))
    (hkT : b7065 + ohHi.toNat < T)
    (hgap : 0 < n7065 + (b7065 + ohLo.toNat) - 2 * T)
    {u del} (M : P1.ModelAt h_cap u del) {Γ : Finset K} (F : P1.FamilyAt T M Γ)
    (hoh_lo : ohLo ≤ M.overhead) (hoh_hi : M.overhead ≤ ohHi)
    {C : Ideal Poly5s} (hC : C.IsPrime) (hdim : DimLE5 C 1)
    (hz : ∀ p : Polynomial BaseField, p ≠ 0 → Polynomial.aeval (MvPolynomial.X (4 : Fin 5)) p ∉ C)
    (hy : ∀ p : Polynomial BaseField, p ≠ 0 → Polynomial.aeval (MvPolynomial.X (0 : Fin 5)) p ∉ C)
    {n : ℕ} (hsmall : n < p7000)
    (heps : 1000 * lamMode1_5 T (b7065 + M.overhead.toNat) (plain5 (n + 2)) < 129 * p7000)
    (hnot : ¬ alone4 (C.map toPoly4Z) n)
    {Γ_C : Finset K} (hΓ_sub : Γ_C ⊆ Γ)
    (hΓ_vanish : ∀ γ ∈ Γ_C, ∀ p ∈ C, MvPolynomial.aeval (jetPoint5 M F γ) p = 0) :
    ((10000 * Γ_C.card : ℕ) : ℚ) ≤
      (Kcost1_5 T (b7065 + M.overhead.toNat) (plain5 (n + 2)) : ℚ) *
        (((n + 2 : ℕ) : ℚ) * curveDeg5 C Y0Class5) := by
  unfold alone4 at hnot; push Not at hnot
  obtain ⟨g, hg, hgm, hgn⟩ := hnot
  obtain ⟨f, hf, hfc, h1, h2, h3, hfn, hfz⟩ := projection5_aux hC hdim hz hy hg hgn hgm
  have hiso := scalar5_isolated hC hz hy hf hfc h1 h2 h3 hfn hsmall heps
  have hfix := scalar5_fixed h1 h2 h3
  have hvan : ∀ γ ∈ Γ_C, ∀ p ∈ scalarCurve5 f,
      MvPolynomial.aeval (filteredJet5 false false false M F γ) p = 0 := by
    intro γ hγ p hp
    obtain ⟨w, hw⟩ := (scalar5_mem hfix p).mp hp
    rw [scalar5_aeval_filtered, hw, map_mul, hΓ_vanish γ hγ f hfc, zero_mul]
  have hcnt := filtered_jet_7065 false false false T h_cap ohLo ohHi hoh_nn hmargin hkT hgap
    M F hoh_lo hoh_hi (plain5 (n + 2)) (scalarCurve5 f)
    (Or.inr rfl) (Or.inr (by simp [plain5, box5])) (Or.inr (by simp [plain5, box5]))
    hiso Γ_C hΓ_sub hvan
  have h4pos : 1 ≤ f.degreeOf 4 := by
    by_contra! h0
    have h4z : f.degreeOf 4 = 0 := Nat.eq_zero_of_le_zero (by omega)
    let pY : Polynomial BaseField := ∑ m ∈ f.support, Polynomial.monomial (m 0) (f.coeff m)
    have hpY_eq : Polynomial.aeval (MvPolynomial.X (0 : Fin 5)) pY = f := by
      dsimp only [pY]; rw [map_sum]; conv_rhs => rw [f.as_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm1 := Nat.eq_zero_of_le_zero ((sup_exp5 hm 1).trans h1.le)
      have hm2 := Nat.eq_zero_of_le_zero ((sup_exp5 hm 2).trans h2.le)
      have hm3 := Nat.eq_zero_of_le_zero ((sup_exp5 hm 3).trans h3.le)
      have hm4 := Nat.eq_zero_of_le_zero ((sup_exp5 hm 4).trans h4z.le)
      rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.C_mul_monomial, mul_one]
      have hexp : Finsupp.single (0 : Fin 5) (m 0) = m := by
        ext i; fin_cases i <;> simp [hm1, hm2, hm3, hm4]
      rw [hexp]
    have hpY_ne : pY ≠ 0 := fun hz0 => hf.ne_zero (by rw [← hpY_eq, hz0, map_zero])
    exact hy pY hpY_ne (hpY_eq.symm ▸ hfc)
  have hdeg := scalar5_deg_le hf.ne_zero h1 h2 h3 h4pos (n + 2)
  have hdeg_le : deg5Cap (scalarCurve5 f) (plain5 (n + 2)) ≤ ((n + 2 : ℕ) : ℚ) * curveDeg5 C Y0Class5 :=
    hdeg.trans (mul_le_mul_of_nonneg_left hfz (Nat.cast_nonneg _))
  exact hcnt.trans (mul_le_mul_of_nonneg_left hdeg_le (Nat.cast_nonneg _))

/-- Target-cap lifted Branch 1 pricing: if `n + 2 ≤ L.1` and `n7065 ≤ 2 * T`, `¬ alone4` yields
the exact same `Kcost1_5 T k L * deg5Cap C L` bound as Branch 2! -/
theorem plain5_price_cap (T h_cap : ℕ) (ohLo ohHi : ℤ)
    (hoh_nn : 0 ≤ ohLo)
    (hmargin : n7065 < 7 * (T - (b7065 + ohHi.toNat)))
    (hkT : b7065 + ohHi.toNat < T)
    (hgap : 0 < n7065 + (b7065 + ohLo.toNat) - 2 * T)
    (hT2 : n7065 ≤ 2 * T)
    {u del} (M : P1.ModelAt h_cap u del) {Γ : Finset K} (F : P1.FamilyAt T M Γ)
    (hoh_lo : ohLo ≤ M.overhead) (hoh_hi : M.overhead ≤ ohHi)
    {C : Ideal Poly5s} (hC : C.IsPrime) (hdim : DimLE5 C 1)
    (hz : ∀ p : Polynomial BaseField, p ≠ 0 → Polynomial.aeval (MvPolynomial.X (4 : Fin 5)) p ∉ C)
    (hy : ∀ p : Polynomial BaseField, p ≠ 0 → Polynomial.aeval (MvPolynomial.X (0 : Fin 5)) p ∉ C)
    {n : ℕ} {L : Cap5} (hcL : Chamber5 L) (hnL : n + 2 ≤ L.1) (hsmall : n < p7000)
    (hepsL : 1000 * lamMode1_5 T (b7065 + M.overhead.toNat) L < 129 * p7000)
    (hnot : ¬ alone4 (C.map toPoly4Z) n)
    {Γ_C : Finset K} (hΓ_sub : Γ_C ⊆ Γ)
    (hΓ_vanish : ∀ γ ∈ Γ_C, ∀ p ∈ C, MvPolynomial.aeval (jetPoint5 M F γ) p = 0) :
    ((10000 * Γ_C.card : ℕ) : ℚ) ≤
      (Kcost1_5 T (b7065 + M.overhead.toNat) L : ℚ) * deg5Cap C L := by
  have hlam := plain5_lam (k := b7065 + M.overhead.toNat) hT2 hcL hnL
  have heps := (Nat.mul_le_mul_left 1000 hlam).trans_lt hepsL
  have hcnt := plain5_price T h_cap ohLo ohHi hoh_nn hmargin hkT hgap M F hoh_lo hoh_hi
    hC hdim hz hy hsmall heps hnot hΓ_sub hΓ_vanish
  have hK : (Kcost1_5 T (b7065 + M.overhead.toNat) (plain5 (n + 2)) : ℚ) ≤
      (Kcost1_5 T (b7065 + M.overhead.toNat) L : ℚ) :=
    Nat.cast_le.mpr (Kcost1_5_mono hlam hepsL)
  have hdeg_plain : ((n + 2 : ℕ) : ℚ) * curveDeg5 C Y0Class5 = curveDeg5 C (plain5 (n + 2), 0) := by
    have h := curveDeg5_scale hdim chamber5_Y0 (n + 2)
    simpa [scaleClass5, scaleCap5, Y0Class5, plain5, box5] using h.symm
  have hdeg_le : ((n + 2 : ℕ) : ℚ) * curveDeg5 C Y0Class5 ≤ deg5Cap C L := by
    rw [hdeg_plain, deg5Cap_eq_curveDeg5 hdim hcL]
    exact curveDeg5_mono hdim (chamber5_plain5 (n + 2)) hcL
      ⟨⟨hnL, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩, le_rfl⟩
  have hdeg_nn : 0 ≤ ((n + 2 : ℕ) : ℚ) * curveDeg5 C Y0Class5 :=
    mul_nonneg (Nat.cast_nonneg _) (curveDeg5_nonneg hdim Y0Class5)
  exact hcnt.trans (mul_le_mul hK hdeg_le hdeg_nn (Nat.cast_nonneg _))

/-! ### Section 3: Branch 2 (`alone4 P D_Y`) - `q1_avoid_of_alone` & `(Y, X_t)` `q2_avoid_yw_of_alone` -/

/-- Under `alone4 P B0`, any prime factor `a ∈ rows4BJ B0 J0 P` has BOTH `totalDegree >= 1`
AND `idx4 >= 1`, so `a * y ∈ room4BJ B1 J1` forces `y ∈ room4BJ (B1 - 1) (J1 - 1)`! -/
theorem q1_avoid_of_alone {P : Ideal Poly4Z} [Module.Finite RatZ (Poly4Z ⧸ P)]
    {a : Poly4Z} {B0 J0 B1 J1 : ℕ}
    (ha_prime : Prime a) (ha_mem : a ∈ rows4BJ B0 J0 P) (halone : alone4 P B0)
    (hB1 : 1 ≤ B1) (hJ1 : 1 ≤ J1)
    (hcnt : Module.finrank RatZ (Poly4Z ⧸ P) + count4BJ (B1 - 1) (J1 - 1) < count4BJ B1 J1) :
    ∃ b ∈ rows4BJ B1 J1 P, ¬ a ∣ b := by
  have hdeg : 1 ≤ a.totalDegree := by
    by_contra! h0
    have he := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
      (Nat.eq_zero_of_le_zero (by omega : a.totalDegree ≤ 0))
    have hne : a.coeff 0 ≠ 0 := fun hz => ha_prime.ne_zero (by rw [he, hz, map_zero])
    exact ha_prime.not_isUnit (he ▸ (isUnit_iff_ne_zero.mpr hne).map MvPolynomial.C)
  have hidx : 1 ≤ idx4 a := by
    by_contra! h0
    have ha_y : a ∈ room4BJ B0 0 := by
      have ha_bj := mem_room4BJ_iff.mp ha_mem.1
      exact mem_room4BJ_iff.mpr ⟨ha_bj.1, by change idx4 a ≤ 0 at *; omega⟩
    exact ha_prime.ne_zero (halone a ha_y ha_mem.2)
  refine second4BJ (Be := B1 - 1) (Je := J1 - 1) hcnt ?_
  intro y hy
  by_cases hz : y = 0
  · rw [hz]; exact Submodule.zero_mem _
  have hh := product_room4BJ ha_prime.ne_zero hz hy
  change a.totalDegree + y.totalDegree ≤ B1 ∧ idx4 a + idx4 y ≤ J1 at hh
  rw [mem_room4BJ_iff]
  exact ⟨by omega, by change idx4 y ≤ J1 - 1; omega⟩

/-- Corollary using the closed-form two-face boundary count `card4BJDiff11 B1 J1`. -/
theorem q1_avoid_of_alone_diff11 {P : Ideal Poly4Z} [Module.Finite RatZ (Poly4Z ⧸ P)]
    {a : Poly4Z} {B0 J0 B1 J1 : ℕ}
    (ha_prime : Prime a) (ha_mem : a ∈ rows4BJ B0 J0 P) (halone : alone4 P B0)
    (hB1 : 1 ≤ B1) (hJ1 : 1 ≤ J1) (hJB : J1 ≤ B1)
    (hcnt : Module.finrank RatZ (Poly4Z ⧸ P) < card4BJDiff11 B1 J1) :
    ∃ b ∈ rows4BJ B1 J1 P, ¬ a ∣ b :=
  q1_avoid_of_alone ha_prime ha_mem halone hB1 hJ1
    (lt_of_lt_of_le (Nat.add_lt_add_right hcnt _)
      (by rw [add_comm]; exact card4BJDiff11_add_le hB1 hJ1 hJB))

private lemma trdeg_quot4_eq {Q : Ideal Poly4Z} (hQ : Q.IsPrime) :
    Algebra.trdeg RatZ (Poly4Z ⧸ Q) = ((MvPolynomial.affineHilbertPolynomial Q).natDegree : Cardinal) := by
  let H := Poly4Z ⧸ Q
  have : IsDomain H := Ideal.Quotient.isDomain Q
  obtain ⟨d, ψ, hψ_inj, hψ_fin⟩ := exists_finite_inj_algHom_of_fg RatZ H
  have hd : (MvPolynomial.affineHilbertPolynomial Q).natDegree = d := by
    simpa [Nat.card_fin] using
      MvPolynomial.natDegree_affineHilbertPolynomial_eq_card_of_finite_of_injective ψ hψ_fin hψ_inj
  let t : Fin d → H := fun i => ψ (MvPolynomial.X i)
  have ht_ind : AlgebraicIndependent RatZ t := by
    rw [algebraicIndependent_iff_injective_aeval]
    have heq : (MvPolynomial.aeval t).toRingHom = ψ.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [Algebra.algebraMap_eq_smul_one]
      · intro i; simp [t]
    change Function.Injective (MvPolynomial.aeval t).toRingHom
    rw [heq]; exact hψ_inj
  have hH_alg : Algebra.IsAlgebraic (Algebra.adjoin RatZ (Set.range t)) H := by
    refine ⟨fun q => ?_⟩
    obtain ⟨p, hp_mon, hp_ev⟩ :=
      (@Algebra.IsIntegral.of_finite (MvPolynomial (Fin d) RatZ) H _ _ ψ.toRingHom.toAlgebra hψ_fin).isIntegral q
    let toAdj : MvPolynomial (Fin d) RatZ →ₐ[RatZ] Algebra.adjoin RatZ (Set.range t) :=
      MvPolynomial.aeval fun i : Fin d => (⟨t i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin RatZ (Set.range t))
    refine ⟨p.map toAdj.toRingHom, (hp_mon.map toAdj.toRingHom).ne_zero, ?_⟩
    have hcomp : ∀ r : MvPolynomial (Fin d) RatZ, ((toAdj r : Algebra.adjoin RatZ (Set.range t)) : H) = ψ r := by
      intro r; induction r using MvPolynomial.induction_on with
      | C c => simp [toAdj, Algebra.algebraMap_eq_smul_one]
      | add a b ha hb => simp [map_add, ha, hb]
      | mul_X a i ha => rw [map_mul, Subalgebra.coe_mul, ha, map_mul]; congr 1; simp [toAdj, t]
    have hev : ∀ p0 : Polynomial (MvPolynomial (Fin d) RatZ),
        Polynomial.aeval q (p0.map toAdj.toRingHom) = Polynomial.eval₂ ψ.toRingHom q p0 := by
      intro p0; induction p0 using Polynomial.induction_on' with
      | add a b ha hb => rw [Polynomial.map_add, map_add, Polynomial.eval₂_add, ha, hb]
      | monomial n c =>
        rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.eval₂_monomial]
        congr 1; exact hcomp c
    have hp_ev' : Polynomial.eval₂ ψ.toRingHom q p = 0 := hp_ev
    rw [hev p, hp_ev']
  have htb : IsTranscendenceBasis RatZ t := ht_ind.isTranscendenceBasis_iff_isAlgebraic.mpr hH_alg
  have hcard := htb.lift_cardinalMk_eq_trdeg
  simp only [Cardinal.mk_fintype, Fintype.card_fin, Cardinal.lift_id] at hcard
  rw [hd, ← hcard]

set_option backward.isDefEq.respectTransparency true in
/-- **5-Line `(Y, X_t)` Transcendence Lemma:**
For any prime `Q : Ideal Poly4Z` of dimension `≥ 2`, there exists a coordinate `t ∈ {1, 2, 3}`
(`t ≠ 0`) such that for every polynomial `F(Y, X_t) = ∑_j c_j(Y) X_t^j ∈ Q`, every `c_j(Y) ∈ Q`! -/
theorem exists_transcendental_over_Y_mod_prime {Q : Ideal Poly4Z} (hQ : Q.IsPrime)
    (hdim : 2 ≤ (MvPolynomial.affineHilbertPolynomial Q).natDegree) :
    ∃ t : Fin 4, t ≠ 0 ∧
      ∀ (k : ℕ) (c : Fin k → Polynomial RatZ),
        (∑ j : Fin k, Polynomial.aeval (MvPolynomial.X (0 : Fin 4)) (c j) *
          MvPolynomial.X t ^ (j : ℕ)) ∈ Q →
        ∀ j : Fin k, Polynomial.aeval (MvPolynomial.X (0 : Fin 4)) (c j) ∈ Q := by
  classical
  let H := Poly4Z ⧸ Q
  haveI : IsDomain H := Ideal.Quotient.isDomain Q
  let gen : Fin 4 → H := fun i => Ideal.Quotient.mk Q (MvPolynomial.X i)
  let S : Set H := Set.range gen
  have hgen_top : Algebra.adjoin RatZ S = ⊤ := by
    have hmk : ∀ f : Poly4Z, Ideal.Quotient.mk Q f ∈ Algebra.adjoin RatZ S := fun f => by
      induction f using MvPolynomial.induction_on with
      | C r => exact Subalgebra.algebraMap_mem _ r
      | add a b ha hb => rw [map_add]; exact Subalgebra.add_mem _ ha hb
      | mul_X a i ha => rw [map_mul]; exact Subalgebra.mul_mem _ ha (Algebra.subset_adjoin ⟨i, rfl⟩)
    rw [eq_top_iff]; intro x _
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact hmk f
  by_cases hy_alg : IsAlgebraic RatZ (gen 0)
  · -- Case 1: `Y = gen 0` is algebraic over `RatZ`. Pick `t ≠ 0` transcendental over `RatZ`.
    obtain ⟨i, j, hij, hind⟩ := exists_two_algIndep_coords4 hQ hdim
    have ht_ex : ∃ t : Fin 4, t ≠ 0 ∧ ¬ IsAlgebraic RatZ (gen t) := by
      have hi_tr : ¬ IsAlgebraic RatZ (gen i) := fun ha => by
        obtain ⟨p, hp0, hpev⟩ := ha
        let p2 : MvPolynomial (Fin 2) RatZ := Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) p
        have hp2_ne : p2 ≠ 0 := by
          intro hz
          apply hp0; ext d
          have h0 : p2.coeff (Finsupp.single 0 d) = 0 := by rw [hz]; simp
          dsimp only [p2] at h0
          rw [Polynomial.aeval_eq_sum_range, MvPolynomial.coeff_sum] at h0
          have hterm : ∀ r ∈ Finset.range (p.natDegree + 1),
              (p.coeff r • (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) RatZ) ^ r).coeff
                (Finsupp.single 0 d) = if r = d then p.coeff r else 0 := fun r _ => by
            rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.X_pow_eq_monomial,
              MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
            have hiff : Finsupp.single (0 : Fin 2) r = Finsupp.single 0 d ↔ r = d := by
              constructor
              · intro h; simpa using DFunLike.congr_fun h (0 : Fin 2)
              · rintro rfl; rfl
            by_cases hrd : r = d
            · rw [ite_eq_left (hiff.mpr hrd), ite_eq_left hrd]
            · rw [ite_eq_right (mt hiff.mp hrd), ite_eq_right hrd]
          rw [Finset.sum_congr rfl hterm] at h0
          by_cases hd_mem : d ∈ Finset.range (p.natDegree + 1)
          · rw [Finset.sum_eq_single d (fun r _ hr => ite_eq_right hr) (fun h => (h hd_mem).elim),
              ite_eq_left rfl] at h0
            exact h0
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Finset.mem_range] at hd_mem; omega)
        have hp2_ev : MvPolynomial.aeval ![gen i, gen j] p2 = 0 := by
          dsimp only [p2]
          have hcomp : (MvPolynomial.aeval (R := RatZ) ![gen i, gen j]).comp
              (Polynomial.aeval (MvPolynomial.X (0 : Fin 2))) = Polynomial.aeval (gen i) :=
            Polynomial.algHom_ext (by simp)
          exact (AlgHom.congr_fun hcomp p).trans hpev
        exact hp2_ne ((algebraicIndependent_iff.mp hind) p2 hp2_ev)
      have hj_tr : ¬ IsAlgebraic RatZ (gen j) := fun ha => by
        obtain ⟨p, hp0, hpev⟩ := ha
        let p2 : MvPolynomial (Fin 2) RatZ := Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) p
        have hp2_ne : p2 ≠ 0 := by
          intro hz
          apply hp0; ext d
          have h0 : p2.coeff (Finsupp.single 1 d) = 0 := by rw [hz]; simp
          dsimp only [p2] at h0
          rw [Polynomial.aeval_eq_sum_range, MvPolynomial.coeff_sum] at h0
          have hterm : ∀ r ∈ Finset.range (p.natDegree + 1),
              (p.coeff r • (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) RatZ) ^ r).coeff
                (Finsupp.single 1 d) = if r = d then p.coeff r else 0 := fun r _ => by
            rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.X_pow_eq_monomial,
              MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
            have hiff : Finsupp.single (1 : Fin 2) r = Finsupp.single 1 d ↔ r = d := by
              constructor
              · intro h; simpa using DFunLike.congr_fun h (1 : Fin 2)
              · rintro rfl; rfl
            by_cases hrd : r = d
            · rw [ite_eq_left (hiff.mpr hrd), ite_eq_left hrd]
            · rw [ite_eq_right (mt hiff.mp hrd), ite_eq_right hrd]
          rw [Finset.sum_congr rfl hterm] at h0
          by_cases hd_mem : d ∈ Finset.range (p.natDegree + 1)
          · rw [Finset.sum_eq_single d (fun r _ hr => ite_eq_right hr) (fun h => (h hd_mem).elim),
              ite_eq_left rfl] at h0
            exact h0
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Finset.mem_range] at hd_mem; omega)
        have hp2_ev : MvPolynomial.aeval ![gen i, gen j] p2 = 0 := by
          dsimp only [p2]
          have hcomp : (MvPolynomial.aeval (R := RatZ) ![gen i, gen j]).comp
              (Polynomial.aeval (MvPolynomial.X (1 : Fin 2))) = Polynomial.aeval (gen j) :=
            Polynomial.algHom_ext (by simp)
          exact (AlgHom.congr_fun hcomp p).trans hpev
        exact hp2_ne ((algebraicIndependent_iff.mp hind) p2 hp2_ev)
      exact if hi0 : i = 0 then ⟨j, ne_of_gt (hi0 ▸ hij), hj_tr⟩ else ⟨i, hi0, hi_tr⟩
    obtain ⟨t, ht0, ht_tr⟩ := ht_ex
    refine ⟨t, ht0, fun k c hmem => ?_⟩
    -- Embed `H ↪ FractionRing H` and work over the finite algebraic field `AY := RatZ(gen 0)`.
    let KQ := FractionRing H
    let ιKQ : H →ₐ[RatZ] KQ := IsScalarTower.toAlgHom RatZ H KQ
    have hι_inj : Function.Injective ιKQ := IsFractionRing.injective H KQ
    let yK : KQ := ιKQ (gen 0)
    let xK : KQ := ιKQ (gen t)
    have hyK_alg : IsAlgebraic RatZ yK := by
      obtain ⟨p, hp0, hpev⟩ := hy_alg
      refine ⟨p, hp0, ?_⟩
      change Polynomial.aeval (ιKQ (gen 0)) p = 0
      rw [Polynomial.aeval_algHom_apply, hpev, map_zero]
    have hxK_tr : ¬ IsAlgebraic RatZ xK := fun ⟨p, hp0, hpev⟩ => by
      change Polynomial.aeval (ιKQ (gen t)) p = 0 at hpev
      rw [Polynomial.aeval_algHom_apply] at hpev
      exact ht_tr ⟨p, hp0, hι_inj (hpev.trans (map_zero ιKQ).symm)⟩
    let AY : IntermediateField RatZ KQ := IntermediateField.adjoin RatZ {yK}
    haveI : FiniteDimensional RatZ AY :=
      IntermediateField.adjoin.finiteDimensional hyK_alg.isIntegral
    haveI : Algebra.IsIntegral RatZ AY := Algebra.IsIntegral.of_finite RatZ AY
    have hcoeff_mem (j : Fin k) : ιKQ (Ideal.Quotient.mk Q (Polynomial.aeval (MvPolynomial.X 0) (c j))) ∈ AY := by
      have hev : ιKQ (Ideal.Quotient.mk Q (Polynomial.aeval (MvPolynomial.X (0 : Fin 4)) (c j))) =
          Polynomial.aeval yK (c j) := by
        induction c j using Polynomial.induction_on' with
        | add a b ha hb => simp only [map_add, ha, hb]
        | monomial m r =>
          simp only [Polynomial.aeval_monomial, map_mul, map_pow, yK, gen]
          rfl
      rw [hev]
      rw [Polynomial.aeval_eq_sum_range]
      exact AY.sum_mem fun r _ => AY.smul_mem
        (AY.pow_mem (IntermediateField.mem_adjoin_simple_self RatZ yK) r)
    let qAY : Polynomial AY := ∑ j : Fin k,
      Polynomial.monomial (j : ℕ) ⟨ιKQ (Ideal.Quotient.mk Q (Polynomial.aeval (MvPolynomial.X 0) (c j))), hcoeff_mem j⟩
    have hqAY_ev : Polynomial.aeval xK qAY = 0 := by
      dsimp only [qAY]
      rw [map_sum]
      have h0 : ιKQ (Ideal.Quotient.mk Q (∑ j : Fin k,
          Polynomial.aeval (MvPolynomial.X (0 : Fin 4)) (c j) * MvPolynomial.X t ^ (j : ℕ))) = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
      rw [map_sum, map_sum] at h0
      refine (Finset.sum_congr rfl fun j _ => ?_).trans h0
      rw [Polynomial.aeval_monomial, map_mul, map_mul, map_pow, map_pow]
      rfl
    have hqAY_zero : qAY = 0 := by
      by_contra hne
      have hx_alg_AY : IsAlgebraic AY xK := ⟨qAY, hne, hqAY_ev⟩
      have hx_int : IsIntegral RatZ xK :=
        isIntegral_trans (R := RatZ) (A := AY) xK hx_alg_AY.isIntegral
      exact hxK_tr hx_int.isAlgebraic
    intro j
    have hc0 : qAY.coeff (j : ℕ) = 0 := by rw [hqAY_zero, Polynomial.coeff_zero]
    dsimp only [qAY] at hc0
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j] at hc0
    · rw [Polynomial.coeff_monomial_same] at hc0
      have hv := congrArg Subtype.val hc0
      exact Ideal.Quotient.eq_zero_iff_mem.mp (hι_inj (hv.trans (map_zero ιKQ).symm))
    · intro l _ hlj
      simp [Polynomial.coeff_monomial, Fin.val_inj.ne.mpr hlj]
    · intro h; exact (h (Finset.mem_univ j)).elim
  · -- Case 2: `Y = gen 0` is transcendental over `RatZ`. Extend `{gen 0}` to a transcendence basis!
    have hy_indep : AlgebraicIndepOn RatZ id ({gen 0} : Set H) := by
      rw [AlgebraicIndepOn, algebraicIndependent_iff]
      intro p hp
      letI : Unique ({gen 0} : Set H) := Set.uniqueSingleton (gen 0)
      let toP : MvPolynomial ({gen 0} : Set H) RatZ →ₐ[RatZ] Polynomial RatZ :=
        MvPolynomial.aeval fun _ => Polynomial.X
      have htoP_inj : Function.Injective toP := by
        rw [injective_iff_map_eq_zero]
        intro r hr
        ext m
        have hcoeff : (toP r).coeff (m default) = r.coeff m := by
          conv_lhs => rw [r.as_sum, map_sum, Polynomial.finsetSum_coeff]
          rw [Finset.sum_eq_single m]
          · rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              Fintype.prod_unique]
            simp
          · intro n _ hnm
            rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              Fintype.prod_unique]
            simp only [toP, Algebra.algebraMap_self, RingHom.id_apply, Polynomial.algebraMap_apply,
              Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
            rw [ite_eq_right, mul_zero]
            intro heq
            apply hnm; apply Finsupp.ext; intro v
            rw [Unique.eq_default v]; exact heq.symm
          · intro hnot; rw [MvPolynomial.notMem_support_iff.mp hnot]
            simp
        rw [← hcoeff, hr, Polynomial.coeff_zero]; rfl
      have hev : ∀ p' : MvPolynomial ({gen 0} : Set H) RatZ,
          Polynomial.aeval (gen 0) (toP p') =
          MvPolynomial.aeval (Subtype.val : ({gen 0} : Set H) → H) p' := fun p' => by
        induction p' using MvPolynomial.induction_on with
        | C c => simp [toP]
        | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
        | mul_X a v ha =>
          have hv : v.val = gen 0 := Set.mem_singleton_iff.mp v.2
          rw [map_mul, map_mul, map_mul, ha]
          simp only [toP, MvPolynomial.aeval_X, Polynomial.aeval_X, hv]
      have h0 : toP p = 0 := by
        by_contra hne; exact hy_alg ⟨toP p, hne, (hev p).trans hp⟩
      exact htoP_inj (h0.trans (map_zero toP).symm)
    haveI : Algebra.IsAlgebraic (Algebra.adjoin RatZ S) H := by
      rw [hgen_top]
      exact ⟨fun x => (isIntegral_algebraMap (R := (⊤ : Subalgebra RatZ H)) (A := H) (x := ⟨x, trivial⟩)).isAlgebraic⟩
    obtain ⟨u, hyu, huS, htb⟩ := exists_isTranscendenceBasis_between ({gen 0} : Set H) S
      (Set.singleton_subset_iff.mpr ⟨0, rfl⟩) hy_indep
    have hu_card : (2 : Cardinal) ≤ Cardinal.mk u := by
      have hcard := htb.lift_cardinalMk_eq_trdeg
      simp only [Cardinal.lift_id] at hcard
      rw [hcard, trdeg_quot4_eq hQ]
      exact_mod_cast hdim
    have hex_y : ∃ x ∈ u, x ≠ gen 0 := by
      by_contra! h
      have heq : u = {gen 0} := Set.Subset.antisymm (fun x hx => h x hx) hyu
      rw [heq, Cardinal.mk_singleton] at hu_card
      norm_num at hu_card
    obtain ⟨x, hxu, hxne⟩ := hex_y
    obtain ⟨t, rfl⟩ := huS hxu
    have ht0 : t ≠ 0 := fun h => hxne (by rw [h])
    have hind : AlgebraicIndependent RatZ ![gen 0, gen t] := by
      let v : Fin 2 → u := ![⟨gen 0, hyu (Set.mem_singleton _)⟩, ⟨gen t, hxu⟩]
      have hv : Function.Injective v := by
        intro r s hrs
        have he := congrArg Subtype.val hrs
        fin_cases r <;> fin_cases s <;> first | rfl | exact (hxne he.symm).elim | exact (hxne he).elim
      have h := htb.1.comp v hv
      have hfun : (Subtype.val ∘ v) = ![gen 0, gen t] := by ext a; fin_cases a <;> rfl
      rwa [← hfun]
    refine ⟨t, ht0, fun k c hmem => ?_⟩
    let F2 : MvPolynomial (Fin 2) RatZ :=
      ∑ j : Fin k, Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (c j) * MvPolynomial.X (1 : Fin 2) ^ (j : ℕ)
    have hF2_ev : MvPolynomial.aeval ![gen 0, gen t] F2 = 0 := by
      dsimp only [F2]
      have h0 : Ideal.Quotient.mk Q (∑ j : Fin k,
          Polynomial.aeval (MvPolynomial.X (0 : Fin 4)) (c j) * MvPolynomial.X t ^ (j : ℕ)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hmem
      rw [map_sum]
      rw [map_sum] at h0
      refine (Finset.sum_congr rfl fun j _ => ?_).trans h0
      rw [map_mul, map_mul, map_pow, map_pow, MvPolynomial.aeval_X]
      simp only [Matrix.cons_val_one]
      congr 1
      induction c j using Polynomial.induction_on' with
      | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
      | monomial m r =>
        simp only [Polynomial.aeval_monomial, map_mul, map_pow, MvPolynomial.aeval_X,
          Matrix.cons_val_zero, AlgHom.commutes, gen]
        rfl
    have hF2_zero : F2 = 0 := (algebraicIndependent_iff.mp hind) F2 hF2_ev
    intro j
    have hcj0 : c j = 0 := by
      ext r
      have h0 : F2.coeff (Finsupp.single 0 r + Finsupp.single 1 j.1) = 0 := by rw [hF2_zero]; simp
      dsimp only [F2] at h0
      rw [MvPolynomial.coeff_sum] at h0
      have hterm : ∀ j' : Fin k,
          (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (c j') * MvPolynomial.X (1 : Fin 2) ^ (j' : ℕ)).coeff
            (Finsupp.single 0 r + Finsupp.single 1 j.1) =
          if j' = j then (c j').coeff r else 0 := fun j' => by
        rw [Polynomial.aeval_eq_sum_range, Finset.sum_mul, MvPolynomial.coeff_sum]
        have hinner : ∀ r' ∈ Finset.range ((c j').natDegree + 1),
            ((c j').coeff r' • (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) RatZ) ^ r' *
              MvPolynomial.X (1 : Fin 2) ^ (j' : ℕ)).coeff
              (Finsupp.single 0 r + Finsupp.single 1 j.1) =
            if r' = r ∧ j' = j then (c j').coeff r' else 0 := fun r' _ => by
          rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
            MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
          have hiff : Finsupp.single (0 : Fin 2) r' + Finsupp.single 1 j'.1 =
              Finsupp.single 0 r + Finsupp.single 1 j.1 ↔ r' = r ∧ j' = j := by
            constructor
            · intro h
              have h0' := DFunLike.congr_fun h (0 : Fin 2)
              have h1' := DFunLike.congr_fun h (1 : Fin 2)
              simp at h0' h1'
              exact ⟨h0', Fin.ext h1'⟩
            · rintro ⟨rfl, rfl⟩; rfl
          by_cases hrj : r' = r ∧ j' = j
          · rw [ite_eq_left (hiff.mpr hrj), ite_eq_left hrj]
          · rw [ite_eq_right (mt hiff.mp hrj), ite_eq_right hrj]
        rw [Finset.sum_congr rfl hinner]
        by_cases hj' : j' = j
        · subst hj'
          rw [ite_eq_left rfl]
          by_cases hr_lt : r ∈ Finset.range ((c j').natDegree + 1)
          · rw [Finset.sum_eq_single r (fun r' _ hrr => ite_eq_right fun h => hrr h.1)
              (fun h => (h hr_lt).elim), ite_eq_left ⟨rfl, rfl⟩]
          · have hsum0 : (∑ r' ∈ Finset.range ((c j').natDegree + 1),
                if r' = r ∧ j' = j' then (c j').coeff r' else 0) = 0 :=
              Finset.sum_eq_zero fun r' hr' => ite_eq_right (fun (h : r' = r ∧ j' = j') => hr_lt (h.1 ▸ hr'))
            rw [hsum0,
              Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Finset.mem_range] at hr_lt; omega)]
        · rw [ite_eq_right hj']
          exact Finset.sum_eq_zero fun r' _ => ite_eq_right fun h => hj' h.2
      rw [Finset.sum_congr rfl (fun j' _ => hterm j'),
        Finset.sum_eq_single j (fun j' _ hj' => ite_eq_right hj') (fun h => (h (Finset.mem_univ j)).elim),
        ite_eq_left rfl] at h0
      exact h0
    rw [hcj0, map_zero]; exact Q.zero_mem

/-- **Third-Cut Escape under `alone4` (`q2_avoid_yw_of_alone`):**
Whenever `Q < P` is prime with `dim Q ≥ 2`, `alone4 P B2`, `J2 ≤ B2`, and
`finrank (Poly4Z ⧸ P) < cardYW B2 J2`, there exists `c ∈ rows4BJ B2 J2 P` outside `Q`! -/
theorem q2_avoid_yw_of_alone {P Q : Ideal Poly4Z} [Module.Finite RatZ (Poly4Z ⧸ P)]
    {B2 J2 : ℕ} (hQ : Q.IsPrime) (hQP : Q ≤ P)
    (hdim : 2 ≤ (MvPolynomial.affineHilbertPolynomial Q).natDegree)
    (halone : alone4 P B2) (hJB : J2 ≤ B2)
    (hcnt : Module.finrank RatZ (Poly4Z ⧸ P) < cardYW B2 J2) :
    ∃ c ∈ rows4BJ B2 J2 P, c ∉ Q := by
  classical
  obtain ⟨t, ht0, htrans⟩ := exists_transcendental_over_Y_mod_prime hQ hdim
  let expOf : ℕ × ℕ → (Fin 4 →₀ ℕ) := fun p => p.1 • Finsupp.single 0 1 + p.2 • Finsupp.single t 1
  have hexp_mem : ∀ p ∈ ywSet B2 J2, expOf p ∈ Support5BJ4 B2 J2 := fun p hp => by
    simp only [ywSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    simp only [Support5BJ4, Set.mem_ofPred_eq, expOf, Finsupp.add_apply, Finsupp.smul_apply,
      smul_eq_mul, Finsupp.single_apply]
    fin_cases t
    · exact (ht0 rfl).elim
    · simp; omega
    · simp; omega
    · simp; omega
  let b : ywSet B2 J2 → Poly4Z := fun p => MvPolynomial.monomial (expOf p.1) (1 : RatZ)
  let mkQ : Poly4Z →ₗ[RatZ] (Poly4Z ⧸ Q) := (Ideal.Quotient.mkₐ RatZ Q).toLinearMap
  have hli_Q : LinearIndependent RatZ (fun p : ywSet B2 J2 => mkQ (b p)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg p0
    let k := J2 / 3 + 1
    let c : Fin k → Polynomial RatZ := fun j =>
      ∑ i ∈ Finset.range (B2 + 1),
        if h : (i, j.1) ∈ ywSet B2 J2 then Polynomial.monomial i (g ⟨(i, j.1), h⟩) else 0
    have hsum_eq : (∑ j : Fin k, Polynomial.aeval (MvPolynomial.X (0 : Fin 4)) (c j) * MvPolynomial.X t ^ (j : ℕ)) =
        ∑ p : ywSet B2 J2, g p • b p := by
      have hterm : ∀ j : Fin k,
          Polynomial.aeval (MvPolynomial.X (0 : Fin 4)) (c j) * MvPolynomial.X t ^ (j : ℕ) =
          ∑ i ∈ Finset.range (B2 + 1),
            if h : (i, j.1) ∈ ywSet B2 J2 then g ⟨(i, j.1), h⟩ • b ⟨(i, j.1), h⟩ else 0 := fun j => by
        dsimp only [c]
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with h
        · rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
            MvPolynomial.monomial_mul_monomial, mul_one]
          dsimp only [b, expOf]
          rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one, Finsupp.smul_single, Finsupp.smul_single,
            smul_eq_mul, smul_eq_mul, mul_one, mul_one]
        · simp
      simp_rw [hterm]
      rw [← Finset.sum_product']
      have hbij : (∑ x ∈ (Finset.univ : Finset (Fin k)) ×ˢ Finset.range (B2 + 1),
            if h : (x.2, x.1.1) ∈ ywSet B2 J2 then g ⟨(x.2, x.1.1), h⟩ • b ⟨(x.2, x.1.1), h⟩ else 0) =
          ∑ p : ywSet B2 J2, g p • b p := by
        let f' : (Fin k × ℕ) → Poly4Z := fun x =>
          if h : (x.2, x.1.1) ∈ ywSet B2 J2 then g ⟨(x.2, x.1.1), h⟩ • b ⟨(x.2, x.1.1), h⟩ else 0
        have hf' : (∑ x ∈ (Finset.univ : Finset (Fin k)) ×ˢ Finset.range (B2 + 1), f' x) =
            ∑ x ∈ ((Finset.univ : Finset (Fin k)) ×ˢ Finset.range (B2 + 1)).filter
              (fun x => (x.2, x.1.1) ∈ ywSet B2 J2), f' x := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases h : (x.2, x.1.1) ∈ ywSet B2 J2
          · simp [f', h]
          · simp [f', h]
        change (∑ x ∈ (Finset.univ : Finset (Fin k)) ×ˢ Finset.range (B2 + 1), f' x) = _
        rw [hf']
        refine Finset.sum_bij (fun x hx => ⟨(x.2, x.1.1), (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro x _ y _ heq
          have hpair := congrArg Subtype.val heq
          rcases Prod.mk.inj hpair with ⟨h2, h1⟩
          exact Prod.ext (Fin.ext h1) h2
        · intro p _
          have hp := p.2
          simp only [ywSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
          refine ⟨(⟨p.1.2, hp.1.2⟩, p.1.1), ?_, Subtype.ext (by ext <;> rfl)⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hp.1.1⟩, p.2⟩
        · intro x hx; simp [f', (Finset.mem_filter.mp hx).2]
      exact hbij
    have hmemQ : (∑ j : Fin k, Polynomial.aeval (MvPolynomial.X (0 : Fin 4)) (c j) * MvPolynomial.X t ^ (j : ℕ)) ∈ Q := by
      rw [hsum_eq, ← Ideal.Quotient.eq_zero_iff_mem]
      change mkQ (∑ p : ywSet B2 J2, g p • b p) = 0
      rw [map_sum]
      simpa only [map_smul] using hg
    have hallQ := htrans k c hmemQ
    have hp0_mem := p0.2
    simp only [ywSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp0_mem
    let j0 : Fin k := ⟨p0.1.2, hp0_mem.1.2⟩
    have hj0_P : Polynomial.aeval (MvPolynomial.X (0 : Fin 4)) (c j0) ∈ P := hQP (hallQ j0)
    have hj0_room : Polynomial.aeval (MvPolynomial.X (0 : Fin 4)) (c j0) ∈ room4BJ B2 0 := by
      dsimp only [c]
      rw [map_sum]
      refine Submodule.sum_mem _ fun i hi => ?_
      split_ifs with h
      · rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.C_mul_monomial, mul_one]
        intro m hm
        have hEq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
        subst hEq
        rw [Finset.mem_range] at hi
        simp [Support5BJ4]; omega
      · rw [map_zero]; exact Submodule.zero_mem _
    have hj0_zero : Polynomial.aeval (MvPolynomial.X (0 : Fin 4)) (c j0) = 0 :=
      halone _ hj0_room hj0_P
    have hcoeff0 : (Polynomial.aeval (MvPolynomial.X (0 : Fin 4) : Poly4Z) (c j0)).coeff
        (Finsupp.single 0 p0.1.1) = 0 := by
      rw [hj0_zero]; simp
    dsimp only [c] at hcoeff0
    rw [map_sum, MvPolynomial.coeff_sum, Finset.sum_eq_single p0.1.1] at hcoeff0
    · rw [dite_eq_left p0.2, Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
        MvPolynomial.coeff_monomial, ite_eq_left rfl] at hcoeff0
      exact hcoeff0
    · intro i _ hip
      split_ifs with h
      · rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
          MvPolynomial.coeff_monomial, ite_eq_right]
        intro heq; apply hip; simpa using DFunLike.congr_fun heq (0 : Fin 4)
      · simp
    · intro h; exact (h (Finset.mem_range.mpr hp0_mem.1.1)).elim
  have hli_b : LinearIndependent RatZ b := hli_Q.of_comp mkQ
  let V : Submodule RatZ Poly4Z := Submodule.span RatZ (Set.range b)
  have hV_sub : V ≤ room4BJ B2 J2 := by
    rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩ m hm
    exact (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)) ▸ hexp_mem p.1 p.2
  have hV_fin : Module.Finite RatZ V := Module.Finite.of_injective
    (Submodule.inclusion hV_sub) (Submodule.inclusion_injective hV_sub)
  have hV_rank : Module.finrank RatZ V = cardYW B2 J2 := by
    rw [← card_ywSet_eq hJB, show (ywSet B2 J2).card = Fintype.card (ywSet B2 J2) by simp]
    exact finrank_span_eq_card hli_b
  let lP : V →ₗ[RatZ] (Poly4Z ⧸ P) := (Ideal.Quotient.mkₐ RatZ P).toLinearMap.comp V.subtype
  have hker_ne : LinearMap.ker lP ≠ ⊥ := by
    intro hbot
    have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
    rw [hV_rank] at hle
    omega
  obtain ⟨⟨c, hcV⟩, hker, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨c, ⟨hV_sub hcV, Ideal.Quotient.eq_zero_iff_mem.mp hker⟩, ?_⟩
  intro hcQ
  let hbas : Module.Basis (ywSet B2 J2) RatZ V := Module.Basis.span hli_b
  have hcomb : c = ∑ p : ywSet B2 J2, (hbas.repr ⟨c, hcV⟩ p) • b p := by
    have hr := hbas.sum_repr ⟨c, hcV⟩
    have hv := congr_arg Subtype.val hr
    have hbv : ∀ p, (hbas p : Poly4Z) = b p := fun p =>
      congrArg Subtype.val (Module.Basis.span_apply hli_b p)
    simpa [Submodule.coe_sum, Submodule.coe_smul_of_tower, hbv] using hv.symm
  have hsumQ : ∑ p : ywSet B2 J2, (hbas.repr ⟨c, hcV⟩ p) • mkQ (b p) = 0 := by
    calc ∑ p : ywSet B2 J2, (hbas.repr ⟨c, hcV⟩ p) • mkQ (b p)
        = ∑ p : ywSet B2 J2, mkQ ((hbas.repr ⟨c, hcV⟩ p) • b p) :=
          Finset.sum_congr rfl fun p _ => (map_smul mkQ _ _).symm
      _ = mkQ (∑ p : ywSet B2 J2, (hbas.repr ⟨c, hcV⟩ p) • b p) := (map_sum mkQ _ _).symm
      _ = mkQ c := by rw [← hcomb]
      _ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hcQ
  have hall0 := Fintype.linearIndependent_iff.mp hli_Q _ hsumQ
  apply hne; apply Subtype.ext; change c = 0; rw [hcomb]
  exact Finset.sum_eq_zero fun p _ => by rw [hall0 p, zero_smul]

lemma bound4_step_yw_of_alone {B2 J2 : ℕ} {I P : Ideal Poly4Z} [Module.Finite RatZ (Poly4Z ⧸ P)]
    (h : bound4 I P 2) (halone : alone4 P B2) (hJB : J2 ≤ B2)
    (hcnt : Module.finrank RatZ (Poly4Z ⧸ P) < cardYW B2 J2) :
    ∃ c ∈ rows4BJ B2 J2 P, bound4 (I ⊔ Ideal.span {c}) P 1 := by
  let T := I.minimalPrimesFinset.filter (fun Q => Q < P ∧ (MvPolynomial.affineHilbertPolynomial Q).natDegree = 2)
  let W := fun Q : Ideal Poly4Z => (Q.restrictScalars RatZ).comap (rows4BJ B2 J2 P).subtype
  have hw : ∀ Q ∈ T, W Q ≠ ⊤ := by
    intro Q hQ htop
    obtain ⟨hq, hlt, hdim⟩ := Finset.mem_filter.mp hQ
    obtain ⟨c, hc, hn⟩ := q2_avoid_yw_of_alone (Ideal.mem_minimalPrimesFinset.mp hq).isPrime hlt.le
      (by omega) halone hJB hcnt
    exact hn (show (⟨c, hc⟩ : rows4BJ B2 J2 P) ∈ W Q by rw [htop]; trivial)
  obtain ⟨c, hc⟩ := Koala7000.FloorBeforeFrob.exists_not_mem_finset_proper_subspace
    (F := RatZ) (V := ↥(rows4BJ B2 J2 P)) T W hw
  refine ⟨c.val, c.property, ?_⟩
  intro V hv hle hlt
  have := hv
  obtain ⟨Q, hQ, hqv⟩ := Ideal.exists_minimalPrimes_le (show I ≤ V from le_sup_left.trans hle)
  have hqp : Q < P := lt_of_le_of_lt hqv hlt
  have h1 := h Q hQ.isPrime hQ.le hqp
  by_cases hQ2 : (MvPolynomial.affineHilbertPolynomial Q).natDegree = 2
  · have hn : c.val ∉ Q := hc Q (Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hQ, hqp, hQ2⟩)
    have h2 := (MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
      hQ.isPrime hn le_rfl).1
    have h3 := MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le
      (show Q ⊔ Ideal.span {c.val} ≤ V from sup_le hqv (le_sup_right.trans hle))
    omega
  · have h3 := MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hqv
    omega

/-! ### Section 4: 4D `BookSpring` `Compress4` (`compress4_cover`) & Unified `bookspring_price_7065` -/

abbrev axis4 : Poly4Z := MvPolynomial.X (0 : Fin 4)

private lemma axis4_mem {i a t : ℕ} (hi : i ≤ a) : axis4 ^ i ∈ room4BJ a t := by
  intro m hm
  have hEq : m = Finsupp.single 0 i := by
    have hs : (MvPolynomial.X (0 : Fin 4) ^ i : Poly4Z).support = {Finsupp.single 0 i} :=
      MvPolynomial.support_X_pow (0 : Fin 4) i
    exact Finset.mem_singleton.mp (hs ▸ hm)
  subst hEq
  simp [Support5BJ4]; omega

private lemma axis4_zero {n : ℕ} {g : Fin (n + 1) → RatZ}
    (h : ∑ i, g i • axis4 ^ i.val = 0) (i : Fin (n + 1)) : g i = 0 := by
  have hh := congrArg (fun f : Poly4Z => f.coeff (Finsupp.single 0 i.val)) h
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single i] at hh
  · simpa [axis4, MvPolynomial.coeff_X_pow] using hh
  · intro l _ hl
    have hne : Finsupp.single (0 : Fin 4) l.val ≠ Finsupp.single 0 i.val := fun he =>
      hl (Fin.ext (by simpa using DFunLike.congr_fun he (0 : Fin 4)))
    simp [axis4, MvPolynomial.coeff_X_pow, hne]
  · simp

private lemma pull4_eq {r₀ : ℕ} {φ : Wider r₀ →ₐ[RatZ] Poly4Z}
    (h1 : Function.Surjective φ) (I : Ideal Poly4Z) :
    Nonempty ((Wider r₀ ⧸ pull4 φ I) ≃ₐ[RatZ] (Poly4Z ⧸ I)) := by
  let u := (Ideal.Quotient.mkₐ RatZ I).comp φ
  have h2 : Function.Surjective u := (Ideal.Quotient.mkₐ_surjective RatZ I).comp h1
  have he : pull4 φ I = RingHom.ker u := by
    ext x; exact (Ideal.Quotient.eq_zero_iff_mem (I := I)).symm
  exact ⟨(Ideal.quotientEquivAlgOfEq RatZ he).trans (Ideal.quotientKerAlgEquivOfSurjective h2)⟩

private lemma pull4_lt {r₀ : ℕ} {φ : Wider r₀ →ₐ[RatZ] Poly4Z}
    (h1 : Function.Surjective φ) {I P : Ideal Poly4Z} (h2 : I < P) :
    pull4 φ I < pull4 φ P := by
  refine lt_of_le_of_ne (Ideal.comap_mono h2.le) ?_
  intro he
  exact h2.ne (by
    rw [← Ideal.map_comap_of_surjective φ.toRingHom h1 I,
      ← Ideal.map_comap_of_surjective φ.toRingHom h1 P]
    exact congrArg (Ideal.map φ.toRingHom) he)

private lemma pull4_high {r₀ : ℕ} {φ : Wider r₀ →ₐ[RatZ] Poly4Z}
    (h1 : Function.Surjective φ) (I P : Ideal Poly4Z) (m : ℕ) :
    pull4 φ (I ⊔ P ^ m) = pull4 φ I ⊔ (pull4 φ P) ^ m := by
  have hm : Ideal.map φ.toRingHom (pull4 φ I ⊔ (pull4 φ P) ^ m) = I ⊔ P ^ m := by
    rw [Ideal.map_sup, Ideal.map_pow, pull4, pull4,
      Ideal.map_comap_of_surjective φ.toRingHom h1,
      Ideal.map_comap_of_surjective φ.toRingHom h1]
  have hle : Ideal.comap φ.toRingHom ⊥ ≤ pull4 φ I ⊔ (pull4 φ P) ^ m :=
    le_trans (fun x hx => by
      change φ.toRingHom x ∈ I
      have hx0 : φ.toRingHom x = 0 := Ideal.mem_bot.mp hx
      rw [hx0]; exact I.zero_mem) le_sup_left
  rw [← hm, pull4, Ideal.comap_map_of_surjective φ.toRingHom h1, sup_eq_left.mpr hle]

/-- **4D Order-3 `BookSpring` Compression Cover (`compress4_cover`):**
Combines `QuadBookSpringCore7065.count_bound` with the `Support5BJ4 j_step 3` Veronese chart
to produce `Cover4BJ (d * j_step) (d * 3) P` directly from `Estimate j_step b m n d k`
and `alone4 P (j_step * d)`! -/
theorem compress4_cover {j_step B_in J_in b m n d k : ℕ} {P : Ideal Poly4Z}
    [Module.Finite RatZ (Poly4Z ⧸ P)]
    (hj : 3 ≤ j_step) (hB : B_in ≤ b * j_step) (hJ : J_in / 2 + 1 ≤ b)
    (hest : Estimate j_step b m n d k) (hd : d < p7000) (hm : 0 < m)
    (halone : alone4 P (j_step * d))
    (hp : P.IsMaximal) (hn : Module.finrank RatZ (Poly4Z ⧸ P) ≤ n)
    (hs : ∀ I : Ideal Poly4Z, I.IsPrime → I < P →
      ∃ q : Poly4Z, q ∉ I ∧ q ∈ P ^ m ∧ q ∈ room4BJ B_in J_in) :
    Cover4BJ (d * j_step) (d * 3) P := by
  classical
  let S : Set (Fin 4 →₀ ℕ) := Support5BJ4 j_step 3
  have : Finite S := (Support5BJ4_finite j_step 3).to_subtype
  let e := Finite.equivFin S
  let r₀ := Nat.card S
  let v : Fin r₀ → Poly4Z := fun i => MvPolynomial.monomial (e.symm i).val (1 : RatZ)
  let φ : Wider r₀ →ₐ[RatZ] Poly4Z := MvPolynomial.aeval v
  have hφ_image : ∀ (deg : ℕ) (p : Wider r₀), p.totalDegree ≤ deg →
      ∀ a ∈ (φ p).support, a ∈ sumSet4 S deg := by
    have hmon : ∀ (a : Fin r₀ →₀ ℕ) (c : RatZ) (deg : ℕ),
        (MvPolynomial.monomial a c).totalDegree ≤ deg →
        ∀ m ∈ (φ (MvPolynomial.monomial a c)).support, m ∈ sumSet4 S deg := by
      refine MvPolynomial.induction_on_monomial
        (motive := fun p : Wider r₀ => ∀ deg, p.totalDegree ≤ deg →
          ∀ m ∈ (φ p).support, m ∈ sumSet4 S deg) ?_ ?_
      · intro c deg _ m hm
        have hC : φ (MvPolynomial.C c) = MvPolynomial.C c := by simp [φ, MvPolynomial.algebraMap_eq]
        rw [hC] at hm
        obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_C_subset hm)
        have hzero : ∀ d : ℕ, (0 : Fin 4 →₀ ℕ) ∈ sumSet4 S d := fun d => by
          induction d with
          | zero => exact Set.mem_singleton 0
          | succ d ih => exact ⟨0, ih, 0, zero_mem_Support5BJ4 _ _, by simp⟩
        exact hzero deg
      · intro p i ih deg hdeg m hm
        by_cases hp0 : p = 0
        · simp [hp0] at hm
        rw [MvPolynomial.totalDegree_mul_of_isDomain hp0 (MvPolynomial.X_ne_zero i),
          MvPolynomial.totalDegree_X] at hdeg
        cases deg with
        | zero => omega
        | succ deg =>
          rw [map_mul] at hm
          obtain ⟨u, hu, w, hw, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
          have hw_eq : w = (e.symm i).val := by
            dsimp only [φ] at hw; rw [MvPolynomial.aeval_X] at hw
            exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hw)
          exact ⟨u, ih deg (by omega) u hu, w, hw_eq ▸ (e.symm i).property, rfl⟩
    intro deg p hp_deg m hm
    rw [MvPolynomial.as_sum p, map_sum] at hm
    obtain ⟨a, ha, hm'⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
    exact hmon a (p.coeff a) deg
      ((MvPolynomial.totalDegree_monomial_le a _).trans ((MvPolynomial.le_totalDegree ha).trans hp_deg))
      m hm'
  have hφ_pre : ∀ (deg : ℕ) (f : Poly4Z), (∀ a ∈ f.support, a ∈ sumSet4 S deg) →
      ∃ q : Wider r₀, q.totalDegree ≤ deg ∧ φ q = f := by
    have hpreterm : ∀ (deg : ℕ) (c : RatZ) (a : Fin 4 →₀ ℕ), a ∈ sumSet4 S deg →
        ∃ q : Wider r₀, q.totalDegree ≤ deg ∧ φ q = MvPolynomial.monomial a c := by
      intro deg c
      induction deg with
      | zero =>
        intro a ha
        obtain rfl := Set.mem_singleton_iff.mp ha
        exact ⟨MvPolynomial.C c, by simp, by simp [φ, MvPolynomial.monomial_zero']⟩
      | succ deg ih =>
        rintro a ⟨u, hu, w, hw, rfl⟩
        obtain ⟨q, hq, heq⟩ := ih u hu
        refine ⟨q * MvPolynomial.X (e ⟨w, hw⟩), (MvPolynomial.totalDegree_mul _ _).trans ?_, ?_⟩
        · rw [MvPolynomial.totalDegree_X]; omega
        · rw [map_mul, heq]; dsimp only [φ]; rw [MvPolynomial.aeval_X]; dsimp only [v]
          rw [Equiv.symm_apply_apply, MvPolynomial.monomial_mul_monomial, mul_one]
    intro deg f hf
    have hx : ∀ a ∈ f.support, ∃ q : Wider r₀, q.totalDegree ≤ deg ∧ φ q = MvPolynomial.monomial a (f.coeff a) :=
      fun a ha => hpreterm deg (f.coeff a) a (hf a ha)
    choose! q hq he using hx
    refine ⟨∑ a ∈ f.support, q a, ?_, ?_⟩
    · rw [← MvPolynomial.mem_restrictTotalDegree]
      exact Submodule.sum_mem _ fun a ha => (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (hq a ha)
    · rw [map_sum]
      exact (Finset.sum_congr rfl he).trans (MvPolynomial.as_sum f).symm
  have hφ_surj : Function.Surjective φ := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C a => exact ⟨MvPolynomial.C a, by simp [φ, MvPolynomial.algebraMap_eq]⟩
    | add a b hA hB' => obtain ⟨q, rfl⟩ := hA; obtain ⟨r, rfl⟩ := hB'; exact ⟨q + r, map_add ..⟩
    | mul_X a i hA =>
      obtain ⟨q, rfl⟩ := hA
      have hx : Finsupp.single i 1 ∈ S := by
        simp only [S, Support5BJ4, Set.mem_ofPred_eq]; fin_cases i <;> simp <;> omega
      refine ⟨q * MvPolynomial.X (e ⟨Finsupp.single i 1, hx⟩), ?_⟩
      rw [map_mul]; congr 1
      dsimp only [φ]; rw [MvPolynomial.aeval_X]; dsimp only [v]; rw [Equiv.symm_apply_apply]; rfl
  intro I hi hl
  by_contra! hr
  obtain ⟨q, hq_not, hq_pow, hq_room⟩ := hs I hi hl
  have hq_sum : ∀ a ∈ q.support, a ∈ sumSet4 S b := fun a ha =>
    support5BJ4_subset_sumSet4_step3 hj hB hJ (room4BJ_iff.mp hq_room a ha)
  obtain ⟨q_pre, hq_deg, rfl⟩ := hφ_pre b q hq_sum
  obtain ⟨uP⟩ := pull4_eq hφ_surj P
  let eP := uP.toLinearEquiv
  have : Module.Finite RatZ (Wider r₀ ⧸ pull4 φ P) :=
    Module.Finite.of_surjective eP.symm.toLinearMap eP.symm.surjective
  have hph : (pull4 φ P).IsMaximal := Ideal.comap_isMaximal_of_surjective _ hφ_surj
  have hpr : (pull4 φ I).IsPrime := hi.comap _
  let A := Wider r₀ ⧸ pull4 φ I
  haveI : IsDomain A := Ideal.Quotient.isDomain _
  let E := FractionRing A
  let w : A →ₐ[RatZ] E := IsScalarTower.toAlgHom RatZ A E
  have hw : Function.Injective w := IsFractionRing.injective A E
  have h0 : 0 < Module.finrank RatZ (Wider r₀ ⧸ pull4 φ P) := by
    haveI := Ideal.Quotient.nontrivial_iff.mpr hph.ne_top
    exact Module.finrank_pos
  have he_div : ∀ z : E, ∃ x y : A, w x / w y = z := fun z => by
    obtain ⟨x, y, _, he⟩ := IsFractionRing.div_surjective A z
    exact ⟨x, y, he⟩
  obtain ⟨a_ax, ha_ax⟩ := hφ_surj axis4
  have hstrip : Strip (base w) (w (Ideal.Quotient.mk (pull4 φ I) a_ax)) j_step := by
    intro i hi_le
    rw [← map_pow, ← map_pow]
    have hmem1 : ∀ t ∈ (axis4 ^ i).support, t ∈ sumSet4 S 1 := fun t ht => by
      have ht' := room4BJ_iff.mp (axis4_mem (t := 3) hi_le) t ht
      exact ⟨0, Set.mem_singleton 0, t, ht', by simp⟩
    obtain ⟨qi, hqi_deg, hqi_eq⟩ := hφ_pre 1 (axis4 ^ i) hmem1
    refine ⟨Ideal.Quotient.mk (pull4 φ I) qi, MvPolynomial.mem_quotientDegreeLE.mpr ⟨qi, hqi_deg, rfl⟩, ?_⟩
    apply congrArg w
    apply sub_eq_zero.mp
    change Ideal.Quotient.mk (pull4 φ I) qi - Ideal.Quotient.mk (pull4 φ I) (a_ax ^ i) = 0
    rw [← map_sub]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change φ (qi - a_ax ^ i) ∈ I
    rw [map_sub, map_pow, ha_ax, hqi_eq, sub_self]
    exact I.zero_mem
  have hfree : Free RatZ (w (Ideal.Quotient.mk (pull4 φ I) a_ax)) (j_step * d + 1) := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg i
    let f := ∑ j : Fin (j_step * d + 1), g j • a_ax ^ j.val
    have hm_pull : f ∈ pull4 φ I := by
      have hz : w (Ideal.Quotient.mkₐ RatZ (pull4 φ I) f) = 0 := by
        simp only [f, map_sum, map_smul, map_pow]; exact hg
      exact Ideal.Quotient.eq_zero_iff_mem.mp (hw (hz.trans (map_zero w).symm))
    have hhP : φ f ∈ P := hl.le hm_pull
    have h1 : φ f = ∑ j : Fin (j_step * d + 1), g j • axis4 ^ j.val := by
      simp only [f, map_sum, map_smul, map_pow, ha_ax]
    rw [h1] at hhP
    exact axis4_zero (halone _ (Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (axis4_mem (Nat.le_of_lt_succ l.isLt))) hhP) i
  have hrise : Rise (base w) b (m * Module.finrank RatZ (Wider r₀ ⧸ pull4 φ P)) :=
    base_rise hw hph hpr (pull4_lt hφ_surj hl) hq_not
      (by rw [← pull4_high hφ_surj]; exact Ideal.mem_sup_right hq_pow) hq_deg
  have htall : Module.finrank RatZ (Poly4Z ⧸ P) < MvPolynomial.affineHilbertFunction (pull4 φ I) d := by
    rw [← eP.finrank_eq, ← base_size hw]
    exact count_bound Bezoutian3Cap7000.prime_p7000 hd hest
      (base_fg w) (base_generate he_div) hstrip hfree hm h0 (by rwa [eP.finrank_eq]) hrise
  have hsmall : MvPolynomial.affineHilbertFunction (pull4 φ I) d ≤ Module.finrank RatZ (Poly4Z ⧸ P) := by
    let l := ((Ideal.Quotient.liftₐ (pull4 φ I) ((Ideal.Quotient.mkₐ RatZ P).comp φ)
      (fun y hy => Ideal.Quotient.eq_zero_iff_mem.mpr (hl.le hy))).toLinearMap).domRestrict
        (MvPolynomial.quotientDegreeLE (pull4 φ I) d)
    have hinj : Function.Injective l := by
      apply (injective_iff_map_eq_zero l).mpr
      rintro ⟨a, ha⟩ h0
      obtain ⟨p, hp_deg, rfl⟩ := MvPolynomial.mem_quotientDegreeLE.mp ha
      have hm_room : φ p ∈ room4BJ (d * j_step) (d * 3) := fun m hm =>
        sumSet4_subset_support5BJ4 d (hφ_image d p hp_deg m hm)
      have hm_I : φ p ∈ I := hr _ ⟨hm_room, Ideal.Quotient.eq_zero_iff_mem.mp h0⟩
      exact Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr hm_I)
    exact LinearMap.finrank_le_finrank_of_injective hinj
  exact htall.not_ge hsmall

/-- **Sharp 4D `alone4` 4-Equation Replacement (`Cover4BJ.replace_three_of_alone`):**
Combines `Q_0 ∈ room4BJ B0 J0`, `Q_1 ∈ room4BJ B1 J1` (`card4BJDiff11`), `Q_2 ∈ room4BJ B2 J2`
(`cardYW`), and `Q_3 ∈ room4BJ B_cov J_cov` (`Cover4BJ`) under `alone4 P (max B0 B2)`! -/
theorem Cover4BJ.replace_three_of_alone {B_cov J_cov B0 J0 B1 J1 B2 J2 : ℕ} {P : Ideal Poly4Z}
    [Module.Finite RatZ (Poly4Z ⧸ P)]
    (h : Cover4BJ B_cov J_cov P) (hp : P.IsPrime)
    (halone : alone4 P (max B0 B2))
    (hB1 : 1 ≤ B1) (hJ1 : 1 ≤ J1) (hJ1B1 : J1 ≤ B1) (hJ2B2 : J2 ≤ B2)
    (h1 : Module.finrank RatZ (Poly4Z ⧸ P) < count4BJ B0 J0)
    (h2 : Module.finrank RatZ (Poly4Z ⧸ P) < card4BJDiff11 B1 J1)
    (h3 : Module.finrank RatZ (Poly4Z ⧸ P) < cardYW B2 J2) :
    ∃ a ∈ room4BJ B0 J0, ∃ b ∈ room4BJ B1 J1, ∃ c ∈ room4BJ B2 J2, ∃ q ∈ room4BJ B_cov J_cov,
      (Ideal.span ({a, b, c, q} : Set Poly4Z)).IsMinimalPrime P := by
  obtain ⟨v, hv, hv0⟩ := first_row4BJ h1
  obtain ⟨a, ha, hap, hav⟩ := prime_part4 hp hv.2 hv0
  have ha_room : a ∈ room4BJ B0 J0 := room4BJ_dvd hv.1 hv0 hav
  obtain ⟨b, hb, hnb⟩ := q1_avoid_of_alone_diff11 ha ⟨ha_room, hap⟩
    (alone4_mono (le_max_left B0 B2) halone) hB1 hJ1 hJ1B1 h2
  obtain ⟨c, hc, hbd1⟩ := bound4_step_yw_of_alone (pair_bound4 ha hnb)
    (alone4_mono (le_max_right B0 B2) halone) hJ2B2 h3
  obtain ⟨q, hq, hbd0⟩ := hbd1.stepBJ h
  exact ⟨a, ha_room, b, hb.1, c, hc.1, q, hq.1, finish4 hap hb.2 hc.2 hq.2 hp hbd0⟩

/-- **Unified 4D `BookSpring` Pricing Theorem (`bookspring_price_7065`):**
Splits cleanly on `alone4 (C.map toPoly4Z) D_Y` (`D_Y = max B0 (max B2 (j_step * d))`):
- `¬ alone4`: priced directly via `plain5_price_cap` (`filtered_jet_7065 false false false`).
- `alone4`: isolated via `compress4_cover` + `Cover4BJ.replace_three_of_alone` ->
  `IsolatedCurve33J_7065 T k L C` -> `isolated_jet_33J_7065`! -/
theorem bookspring_price_7065 (T h_cap : ℕ) (ohLo ohHi : ℤ)
    (hoh_nn : 0 ≤ ohLo)
    (hmargin : n7065 < 7 * (T - (b7065 + ohHi.toNat)))
    (hkT : b7065 + ohHi.toNat < T)
    (hgap : 0 < n7065 + (b7065 + ohLo.toNat) - 2 * T)
    (hT2 : n7065 ≤ 2 * T)
    {u del} (M : P1.ModelAt h_cap u del) {Γ : Finset K} (F : P1.FamilyAt T M Γ)
    (hoh_lo : ohLo ≤ M.overhead) (hoh_hi : M.overhead ≤ ohHi)
    {C : Ideal Poly5s} (hC : C.IsPrime) (hdim : DimLE5 C 1)
    (hz : ∀ p : Polynomial BaseField, p ≠ 0 → Polynomial.aeval (MvPolynomial.X (4 : Fin 5)) p ∉ C)
    (hy : ∀ p : Polynomial BaseField, p ≠ 0 → Polynomial.aeval (MvPolynomial.X (0 : Fin 5)) p ∉ C)
    [Module.Finite RatZ (Poly4Z ⧸ C.map toPoly4Z)]
    (hdeg_pos : 1 ≤ Module.finrank RatZ (Poly4Z ⧸ C.map toPoly4Z))
    {n j_step B_in J_in b m d k B0 J0 B1 J1 B2 J2 : ℕ} {L : Cap5}
    (hn_le : Module.finrank RatZ (Poly4Z ⧸ C.map toPoly4Z) ≤ n)
    (hn_lt : n < p7000)
    (hcL : Chamber5 L) (hL1 : 1 ≤ L.1)
    (hepsL : 1000 * lamMode1_5 T (b7065 + M.overhead.toNat) L < 129 * p7000)
    (hj : 3 ≤ j_step) (hB_in : B_in ≤ b * j_step) (hJ_in : J_in / 2 + 1 ≤ b)
    (hest : Estimate j_step b m n d k) (hd_lt : d < p7000) (hm_pos : 0 < m)
    (hJ0B0 : J0 ≤ B0) (hB1 : 1 ≤ B1) (hJ1 : 1 ≤ J1) (hJ1B1 : J1 ≤ B1) (hJ2B2 : J2 ≤ B2)
    (hDY_lt : max B0 (max B2 (j_step * d)) < p7000)
    (hDY_L : max B0 (max B2 (j_step * d)) + 2 ≤ L.1)
    (h1 : n < count4BJ B0 J0)
    (h2 : n < card4BJDiff11 B1 J1)
    (h3 : n < cardYW B2 J2)
    (hsumB : B0 + B1 + B2 + d * j_step ≤ L.1 + 4)
    (hsumJ : J0 + J1 + J2 + d * 3 ≤ L.2.1 + 6)
    (hs : ∀ I : Ideal Poly4Z, I.IsPrime → I < C.map toPoly4Z →
      ∃ q : Poly4Z, q ∉ I ∧ q ∈ (C.map toPoly4Z) ^ m ∧ q ∈ room4BJ B_in J_in)
    {Γ_C : Finset K} (hΓ_sub : Γ_C ⊆ Γ)
    (hΓ_vanish : ∀ γ ∈ Γ_C, ∀ p ∈ C, MvPolynomial.aeval (jetPoint5 M F γ) p = 0) :
    ((10000 * Γ_C.card : ℕ) : ℚ) ≤
      (Kcost1_5 T (b7065 + M.overhead.toNat) L : ℚ) * deg5Cap C L := by
  let DY := max B0 (max B2 (j_step * d))
  by_cases halone : alone4 (C.map toPoly4Z) DY
  · have hP_prime : (C.map toPoly4Z).IsPrime := isPrime_map_toPoly4Z_of_dom_z hC hz
    have hP_max : (C.map toPoly4Z).IsMaximal := by
      haveI : IsDomain (Poly4Z ⧸ C.map toPoly4Z) := Ideal.Quotient.isDomain _
      haveI : Algebra.IsIntegral RatZ (Poly4Z ⧸ C.map toPoly4Z) :=
        Algebra.IsIntegral.of_finite RatZ _
      have hfield : IsField (Poly4Z ⧸ C.map toPoly4Z) :=
        (Algebra.IsIntegral.isField_iff_isField (R := RatZ) (S := Poly4Z ⧸ C.map toPoly4Z)
          (RingHom.injective _)).mp (Field.toIsField RatZ)
      exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mpr hfield
    have hcov : Cover4BJ (d * j_step) (d * 3) (C.map toPoly4Z) :=
      compress4_cover hj hB_in hJ_in hest hd_lt hm_pos
        (alone4_mono ((le_max_right B2 _).trans (le_max_right B0 _)) halone)
        hP_max hn_le hs
    obtain ⟨a, ha, bq, hb, c, hc, q, hq, hmin⟩ :=
      Cover4BJ.replace_three_of_alone hcov hP_prime
        (alone4_mono (max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))) halone)
        hB1 hJ1 hJ1B1 hJ2B2
        (lt_of_le_of_lt hn_le h1) (lt_of_le_of_lt hn_le h2) (lt_of_le_of_lt hn_le h3)
    let sc : Fin 4 → Cap5 := ![box5 B0 J0, box5 B1 J1, box5 B2 J2, box5 (d * j_step) (d * 3)]
    let eqs : Fin 4 → Poly4Z := ![a, bq, c, q]
    have hiso : IsolatedCurve33J_7065 T (b7065 + M.overhead.toNat) L C := by
      refine ⟨hC, hcL, hL1, hepsL, hz, hy, inferInstance, hdeg_pos, lt_of_le_of_lt hn_le hn_lt,
        sc, eqs, ?_, ?_, ?_, ?_, ?_⟩
      · intro i; fin_cases i
        · exact chamber5_box5 hJ0B0
        · exact chamber5_box5 hJ1B1
        · exact chamber5_box5 hJ2B2
        · exact chamber5_box5 (Nat.mul_le_mul_left d hj)
      · simpa [sc, box5] using hsumB
      · simpa [sc, box5] using hsumJ
      · intro i m hm
        fin_cases i
        · exact room4BJ_iff.mp ha m hm
        · exact room4BJ_iff.mp hb m hm
        · exact room4BJ_iff.mp hc m hm
        · exact room4BJ_iff.mp hq m hm
      · simpa [eqs] using hmin
    exact isolated_jet_33J_7065 T h_cap ohLo ohHi hoh_nn hmargin hkT hgap
      M F hoh_lo hoh_hi L C hiso Γ_C hΓ_sub hΓ_vanish
  · exact plain5_price_cap T h_cap ohLo ohHi hoh_nn hmargin hkT hgap hT2
      M F hoh_lo hoh_hi hC hdim hz hy hcL hDY_L hDY_lt hepsL halone hΓ_sub hΓ_vanish

end

end Koala7065.QuadBookSpring

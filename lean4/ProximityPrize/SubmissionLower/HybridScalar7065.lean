import ProximityPrize.SubmissionLower.DdZZ6ou4c
import ProximityPrize.SubmissionLower.Steps7034
import ProximityPrize.SubmissionLower.QuadNodeRank7065

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option linter.constructorNameAsVariable false

/-!
# Hybrid Order-2 / Order-3 Scalar List Bound at 70.65 (`HybridScalar7065.lean`)

Certified scalar list-decoding stack for KoalaBear `70.65` bits (`p/q = 261/821`,
`A = 178,808`, `E = 83,336`, `gap = 47,737`, `H = 35,599`):

1. **Order-2 `small7065 = (838, 1141, 371, 169)` Interpolation (`small_equation_7065`)**:
   Exact moments (`card = 33008815`, `sumQ = 21792288525`, `sumV = 7927577020`),
   prefix rank `<= 7971748597`, positive surplus `+2095436537`.
2. **Order-3 `donor7065 = (89, 120, 50, 25, 16)` Interpolation (`donor3_interpolant_7065`)**:
   Wired directly to `Koala7065.QuadNodeRank` (`card = 416232`, `rank3 = 10385869`,
   certified kernel dimension `>= 20761295447`).
3. **Derivative-Ladder Nonregular Theorem (`nonregular_ladder_7065`)**:
   Cuts `V(Q, dQ/dE)` on `small7065` from `20,012.5 T` down to `<= 89.32 T` (`224x` reduction)
   using `ProperCharts7065` per-component derivative-ladder charts and 0D principal cuts
   with zero symbolic-power or saturation assumptions.
4. **Certified `ScalarList` Theorems at `A = 178,808`**:
   - `scalar_list_7065_unconditional : CJ0.ScalarList 178808 20153006446207745` (`<= 20154 T`),
     100% unconditional via `P5_8.bo8` (`donorMargin7065 = 4120161288783340`) and `nonregular_ladder_7065`.
   - `scalar_list_7065_of_common_cap : CommonCutoff7065 -> CJ0.ScalarList 178808 2150000000000000` (`<= 2,150 T`),
     matching `Koala7065.Switch.nominalListCap7065` directly.
-/

namespace Koala7065.HybridScalar

abbrev A7065 : ℕ := 178808
abbrev donorMargin7065 : ℕ := 4120161288783340
abbrev donorMargin3_7065 : ℕ := 20761295447
abbrev uncondListCap7065 : ℕ := 20153006446207745
abbrev nominalListCap7065 : ℕ := 2150000000000000

/-! ### Part 1: Order-2 `small7065 = (838, 1141, 371, 169)` at `A = 178,808` -/

section Small7065Core
open CJ1 (total total_eq_sum)
open CJ0 (Jet blockRows blockCols blockMatrix ShapeOK mem_fullBox fullBox)
open Finset Koala7034
open scoped BigOperators

def small7065Core : CJ0.Source := ⟨838, 1141, 371, 169, CJ0.fullBox 1141 371 169⟩

private def rowLoS (q u h : ℕ) := u + 2 * q + h + 1 - 1209
private def rowHiS (q u h : ℕ) := min (q + 1 - h) (u + 2 * q + h + 1 - 371)
private def rowLenS (q u h : ℕ) := rowHiS q u h - rowLoS q u h
private def colLoS (u b : ℕ) := (372 - (u + b)) / 2
private def colHiS (q b : ℕ) := min 170 (min (q - b + 1) ((371 - b) / 2 + 1))
private def colLenS (q u b : ℕ) := colHiS q b - colLoS u b

private abbrev RowS (q u : ℕ) := (h : Fin (q + 1)) × Fin (rowLenS q u h)
private abbrev ColS (q u : ℕ) := (b : Fin (min q 371 + 1)) × Fin (colLenS q u b)

private def rowJetS (q u : ℕ) (r : RowS q u) : CJ0.Jet :=
  let d := rowLoS q u r.1 + r.2
  ⟨q - (r.1 + d), d, r.1⟩

private def colJetS (q u : ℕ) (s : ColS q u) : CJ0.Jet :=
  let c := colLoS u s.1 + s.2
  ⟨c, s.1, q - (s.1 + c)⟩

private def packetS (q u : ℕ) : Matrix (RowS q u) (ColS q u) (ZMod CJ0.p) :=
  fun r s => CJ0.blockEntry (rowJetS q u r) (colJetS q u s)

private def rowsS (q u : ℕ) := total (rowLenS q u) (q + 1)
private def colsS (q u : ℕ) := total (colLenS q u) (min q 371 + 1)
private def nominalS (q u : ℕ) := min (rowsS q u) (colsS q u)

private theorem row_bounds_S (q u c d h : ℕ)
    (hr : (⟨c, d, h⟩ : Jet) ∈ blockRows 838 q ((u : ℤ) - 371)) :
    h < q + 1 ∧ rowLoS q u h ≤ d ∧ d < rowHiS q u h ∧ q - (h + d) = c := by
  simp only [blockRows, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range,
    Finset.mem_singleton, Jet.v, Jet.b, Jet.c, Jet.a, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] at hr
  unfold rowLoS rowHiS
  omega

private theorem col_bounds_S (q u c b a : ℕ)
    (hs : (⟨c, b, a⟩ : Jet) ∈ blockCols small7065Core q ((u : ℤ) - 371)) :
    b < min q 371 + 1 ∧ colLoS u b ≤ c ∧ c < colHiS q b ∧ q - (b + c) = a := by
  obtain ⟨hE, hq, hpos⟩ := Finset.mem_filter.mp hs
  change (⟨c, b, a⟩ : Jet) ∈ CJ0.fullBox 1141 371 169 at hE
  rw [CJ0.mem_fullBox (by decide) (by decide)] at hE
  simp only [Jet.q, Jet.v, Jet.a, Jet.b, Jet.c, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] at *
  unfold colLoS colHiS
  omega

private def rowIndexS (q u : ℕ) :
    ↥(blockRows 838 q ((u : ℤ) - 371)) → RowS q u
  | ⟨⟨c, d, h⟩, hr⟩ =>
    let H := row_bounds_S q u c d h hr
    ⟨⟨h, H.1⟩, ⟨d - rowLoS q u h, by
      change d - rowLoS q u h < rowHiS q u h - rowLoS q u h
      obtain ⟨_, hlo, hhi, _⟩ := H
      omega⟩⟩

private def colIndexS (q u : ℕ) :
    ↥(blockCols small7065Core q ((u : ℤ) - 371)) → ColS q u
  | ⟨⟨c, b, a⟩, hs⟩ =>
    let H := col_bounds_S q u c b a hs
    ⟨⟨b, H.1⟩, ⟨c - colLoS u b, by
      change c - colLoS u b < colHiS q b - colLoS u b
      obtain ⟨_, hlo, hhi, _⟩ := H
      omega⟩⟩

private theorem block_rank_le_S (q u : ℕ) :
    (blockMatrix small7065Core q ((u : ℤ) - 371)).rank ≤ nominalS q u := by
  have he : blockMatrix small7065Core q ((u : ℤ) - 371) =
      (packetS q u).submatrix (rowIndexS q u) (colIndexS q u) := by
    ext r s
    rcases r with ⟨⟨c₁, d₁, h₁⟩, hr⟩
    rcases s with ⟨⟨c₂, b₂, a₂⟩, hs⟩
    have hr' := row_bounds_S q u c₁ d₁ h₁ hr
    have hs' := col_bounds_S q u c₂ b₂ a₂ hs
    change CJ0.blockEntry ⟨c₁, d₁, h₁⟩ ⟨c₂, b₂, a₂⟩ =
      CJ0.blockEntry
        ⟨q - (h₁ + (rowLoS q u h₁ + (d₁ - rowLoS q u h₁))), rowLoS q u h₁ + (d₁ - rowLoS q u h₁), h₁⟩
        ⟨colLoS u b₂ + (c₂ - colLoS u b₂), b₂, q - (b₂ + (colLoS u b₂ + (c₂ - colLoS u b₂)))⟩
    rw [Nat.add_sub_of_le hr'.2.1, hr'.2.2.2, Nat.add_sub_of_le hs'.2.1, hs'.2.2.2]
  rw [he]
  have hcr : Fintype.card (RowS q u) = rowsS q u := by
    simp only [RowS, Fintype.card_sigma, Fintype.card_fin, rowsS, total_eq_sum,
      Finset.sum_fin_eq_sum_range]
    exact Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.mp hi]
  have hcc : Fintype.card (ColS q u) = colsS q u := by
    simp only [ColS, Fintype.card_sigma, Fintype.card_fin, colsS, total_eq_sum,
      Finset.sum_fin_eq_sum_range]
    exact Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.mp hi]
  exact (Matrix.rank_submatrix_le _ _ _).trans
    (le_min ((packetS q u).rank_le_card_height.trans_eq hcr)
      ((packetS q u).rank_le_card_width.trans_eq hcc))

private def sumNat (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => Nat.add (sumNat f n) (f n)

private lemma sumNat_eq_sum (f : ℕ → ℕ) (n : ℕ) : sumNat f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih => rw [sumNat, Finset.sum_range_succ, ih]; rfl

private lemma sumNat_add (f : ℕ → ℕ) {a b x y : ℕ} (hp : sumNat f a = x)
    (ht : sumNat (fun i => f (a + i)) b = y) : sumNat f (a + b) = x + y := by
  rw [sumNat_eq_sum] at hp ht ⊢
  rw [sum_range_add, hp, ht]

private def low (x y : ℕ) : ℕ := if Nat.ble x y then x else y
private lemma low_eq (x y : ℕ) : low x y = min x y := by
  unfold low
  cases h : Nat.ble x y with
  | true =>
    have hle := Nat.le_of_ble_eq_true h
    simp [min_eq_left hle]
  | false =>
    have hgt : y < x := by
      by_contra hle
      have h' : x ≤ y := by omega
      have := Nat.ble_eq_true_of_le h'
      rw [h] at this; exact Bool.false_ne_true this
    simp [min_eq_right hgt.le]

private def slope1 (s n : ℕ) : ℕ :=
  let m := low s n
  m * s - m * (m - 1) / 2

private def slope2 (s n : ℕ) : ℕ :=
  let m := low n ((s + 1) / 2)
  m * (s + 1 - m)

private lemma slope1_eq (s n : ℕ) : slope1 s n = ∑ i ∈ range n, (s - i) := by
  let m := min s n
  have hc : (∑ i ∈ range m, (s - i)) = ∑ i ∈ range n, (s - i) := by
    apply sum_subset (range_mono (min_le_right _ _))
    intro i hi hn; rw [mem_range] at hi hn; omega
  have h : (∑ i ∈ range m, (s - i)) + ∑ i ∈ range m, i = ∑ _i ∈ range m, s := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi; unfold m at hi; omega
  rw [sum_range_id, sum_const, card_range, smul_eq_mul] at h
  rw [← hc]; simp only [slope1, low_eq]
  change m * s - m * (m - 1) / 2 = _; omega

private lemma slope2_eq (s n : ℕ) : slope2 s n = ∑ i ∈ range n, (s - 2 * i) := by
  simp only [slope2, low_eq]
  change cutAt s n * (s + 1 - cutAt s n) = steps s n
  rw [← steps_cut]
  have hm : cutAt s n ≤ (s + 1) / 2 := min_le_right _ _
  have h := steps_eq _ _ hm
  rw [← Int.natCast_inj, Nat.cast_mul, Nat.cast_sub (by omega), h]
  push_cast; rfl

private def wedge (q n s : ℕ) := slope2 s n - slope1 (s - (q + 1)) n

private lemma wedge_eq (q n s : ℕ) (hn : n ≤ q + 1) :
    wedge q n s = ∑ i ∈ range n, min (q + 1 - i) (s - 2 * i) := by
  unfold wedge; rw [slope2_eq, slope1_eq]
  have h : (∑ i ∈ range n, min (q + 1 - i) (s - 2 * i)) + (∑ i ∈ range n, (s - (q + 1) - i)) =
      ∑ i ∈ range n, (s - 2 * i) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi; omega
  omega

private lemma wedge_zero (q n : ℕ) (hn : n ≤ q + 1) : wedge q n 0 = 0 := by
  rw [wedge_eq q n 0 hn]; simp

private lemma wedge_extend (q n s : ℕ) (hn : n ≤ q + 1) (hs : s ≤ 2 * n) :
    wedge q n s = wedge q (q + 1) s := by
  rw [wedge_eq q n s hn, wedge_eq q (q + 1) s le_rfl]
  apply Finset.sum_subset (Finset.range_mono hn)
  intro i _ hni
  rw [Finset.mem_range] at hni
  have h0 : s - 2 * i = 0 := by omega
  simp [h0]

private lemma six_dvd_triple (a : ℕ) : 6 ∣ a * (a + 1) * (a + 2) := by
  induction a with
  | zero => simp
  | succ a ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨k, hk⟩ := even_iff_two_dvd.mp (Nat.even_mul_succ_self (a + 1))
    refine ⟨m + k, ?_⟩
    have h1 : (a + 1) * (a + 2) * (a + 3) = a * (a + 1) * (a + 2) + 3 * ((a + 1) * (a + 2)) := by ring
    calc (a + 1) * (a + 1 + 1) * (a + 1 + 2)
        = (a + 1) * (a + 2) * (a + 3) := by ring
      _ = a * (a + 1) * (a + 2) + 3 * ((a + 1) * (a + 2)) := h1
      _ = 6 * m + 3 * (2 * k) := by rw [hm, hk]
      _ = 6 * (m + k) := by ring

private lemma six_dvd_quad (k : ℕ) : 6 ∣ k * (k + 1) * (4 * k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => decide
    | succ k =>
      obtain ⟨m, hm⟩ := ih
      refine ⟨m + (k + 2) * (2 * k + 3), ?_⟩
      have h1 : (k + 2) * (k + 3) * (4 * (k + 2) - 1) =
          (k + 1) * (k + 2) * (4 * (k + 1) - 1) + 6 * ((k + 2) * (2 * k + 3)) := by
        zify [show 1 ≤ 4 * (k + 1) by omega, show 1 ≤ 4 * (k + 2) by omega]; ring
      have h2 : (k + 1 + 1) * (k + 1 + 1 + 1) * (4 * (k + 1 + 1) - 1) =
          (k + 2) * (k + 3) * (4 * (k + 2) - 1) := by ring_nf
      rw [h2, h1, hm]; ring

private def sumSlope1 (n a : ℕ) : ℕ :=
  if Nat.ble a n then (a - 1) * a * (a + 1) / 6
  else
    let d := a - n
    (n - 1) * n * (n + 1) / 6 + d * (n * (n + 1) / 2) + n * (d * (d - 1) / 2)

private lemma sumSlope1_eq (n a : ℕ) : sumSlope1 n a = ∑ s ∈ range a, slope1 s n := by
  induction a with
  | zero => simp [sumSlope1]
  | succ a ih =>
    rw [Finset.sum_range_succ, ← ih]
    unfold sumSlope1 slope1
    simp only [low_eq]
    by_cases h1 : a + 1 ≤ n
    · have h0 : a ≤ n := by omega
      simp only [Nat.ble_eq_true_of_le h1, Nat.ble_eq_true_of_le h0, ↓reduceIte, min_eq_left h0,
        Nat.add_sub_cancel]
      have hd1 : 6 ∣ (a - 1) * a * (a + 1) := by
        cases a with
        | zero => simp
        | succ a => simpa [Nat.add_sub_cancel] using six_dvd_triple a
      have hd2 : 6 ∣ a * (a + 1) * (a + 2) := six_dvd_triple a
      have h2 : 2 ∣ a * (a - 1) := by
        cases a with
        | zero => simp
        | succ a => simpa [Nat.mul_comm] using even_iff_two_dvd.mp (Nat.even_mul_succ_self a)
      obtain ⟨u, hu⟩ := hd1; obtain ⟨v, hv⟩ := hd2; obtain ⟨w, hw⟩ := h2
      have hrel : a * (a + 1) * (a + 2) + 3 * (a * (a - 1)) = (a - 1) * a * (a + 1) + 6 * (a * a) := by
        cases a with
        | zero => simp
        | succ a => simp only [Nat.add_sub_cancel]; ring
      have hnorm : a * (a + 1) * (a + 1 + 1) = a * (a + 1) * (a + 2) := by ring
      rw [hnorm, hu, hv, hw]
      have hle : w ≤ a * a := by
        have : a * (a - 1) ≤ a * a := Nat.mul_le_mul_left a (Nat.sub_le a 1)
        omega
      omega
    · by_cases h0 : a ≤ n
      · have han : a = n := by omega
        subst han
        have hfalse : Nat.ble (a + 1) a = false := by
          cases h : Nat.ble (a + 1) a with
          | false => rfl
          | true => have := Nat.le_of_ble_eq_true h; omega
        simp only [hfalse, Nat.ble_eq_true_of_le le_rfl, Bool.false_eq_true, ↓reduceIte,
          min_eq_left le_rfl, Nat.add_sub_cancel_left]
        have h2a : 2 ∣ a * (a + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self a)
        have h2b : 2 ∣ a * (a - 1) := by
          cases a with
          | zero => simp
          | succ a => simpa [Nat.mul_comm] using even_iff_two_dvd.mp (Nat.even_mul_succ_self a)
        obtain ⟨u, hu⟩ := h2a; obtain ⟨v, hv⟩ := h2b
        have hrel : a * (a + 1) + a * (a - 1) = 2 * (a * a) := by
          cases a with
          | zero => simp
          | succ a => simp only [Nat.add_sub_cancel]; ring
        rw [hu, hv]; omega
      · have hgt : n < a := by omega
        have hf1 : Nat.ble (a + 1) n = false := by
          cases h : Nat.ble (a + 1) n with
          | false => rfl
          | true => have := Nat.le_of_ble_eq_true h; omega
        have hf0 : Nat.ble a n = false := by
          cases h : Nat.ble a n with
          | false => rfl
          | true => have := Nat.le_of_ble_eq_true h; omega
        simp only [hf1, hf0, Bool.false_eq_true, ↓reduceIte, min_eq_right hgt.le]
        set d := a - n
        have hd_eq : a + 1 - n = d + 1 := by omega
        rw [hd_eq, Nat.add_sub_cancel]
        have h2n1 : 2 ∣ n * (n + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self n)
        have h2n0 : 2 ∣ n * (n - 1) := by
          cases n with
          | zero => simp
          | succ n => simpa [Nat.mul_comm] using even_iff_two_dvd.mp (Nat.even_mul_succ_self n)
        have h2d1 : 2 ∣ (d + 1) * d := by simpa [Nat.mul_comm] using even_iff_two_dvd.mp (Nat.even_mul_succ_self d)
        have h2d0 : 2 ∣ d * (d - 1) := by
          cases d with
          | zero => simp
          | succ d => simpa [Nat.mul_comm] using even_iff_two_dvd.mp (Nat.even_mul_succ_self d)
        obtain ⟨u1, hu1⟩ := h2n1; obtain ⟨u0, hu0⟩ := h2n0
        obtain ⟨v1, hv1⟩ := h2d1; obtain ⟨v0, hv0⟩ := h2d0
        have hrel_n : n * (n + 1) + n * (n - 1) = 2 * (n * n) := by
          cases n with
          | zero => simp
          | succ n => simp only [Nat.add_sub_cancel]; ring
        have hrel_d : (d + 1) * d = d * (d - 1) + 2 * d := by
          cases d with
          | zero => simp
          | succ d => simp only [Nat.add_sub_cancel]; ring
        have ha_eq : a = n + d := by omega
        have hmul_a : n * a = n * n + n * d := by rw [ha_eq, Nat.mul_add]
        have hstep1 : (d + 1) * u1 = d * u1 + u1 := by rw [Nat.add_mul, Nat.one_mul]
        have hstep2 : n * v1 = n * v0 + n * d := by
          have : v1 = v0 + d := by omega
          rw [this, Nat.mul_add]
        rw [hu1, hu0, hv1, hv0]
        simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
        omega

private def sumSlope2 (n a : ℕ) : ℕ :=
  if Nat.ble a (2 * n) then
    let k := a / 2
    if a % 2 == 0 then k * (k + 1) * (4 * k - 1) / 6
    else k * (k + 1) * (4 * k + 5) / 6
  else
    let d := a - 2 * n
    n * (n + 1) * (4 * n - 1) / 6 + d * (n * (n + 1)) + n * (d * (d - 1) / 2)

private lemma sumSlope2_eq (n a : ℕ) : sumSlope2 n a = ∑ s ∈ range a, slope2 s n := by
  induction a with
  | zero => simp [sumSlope2]
  | succ a ih =>
    rw [Finset.sum_range_succ, ← ih]
    unfold sumSlope2 slope2
    simp only [low_eq]
    by_cases h1 : a + 1 ≤ 2 * n
    · have h0 : a ≤ 2 * n := by omega
      have hm : (a + 1) / 2 ≤ n := by omega
      simp only [Nat.ble_eq_true_of_le h1, Nat.ble_eq_true_of_le h0, ↓reduceIte, min_eq_right hm]
      rcases Nat.even_or_odd a with ⟨k, hk⟩ | ⟨k, hk⟩
      · have ha : a = 2 * k := by omega
        subst ha
        have hm0 : (2 * k) % 2 = 0 := by omega
        have hm1 : (2 * k + 1) % 2 = 1 := by omega
        have hd0 : (2 * k) / 2 = k := by omega
        have hd1 : (2 * k + 1) / 2 = k := by omega
        simp only [hm0, hm1, hd0, hd1, beq_self_eq_true, ↓reduceIte]
        have hfalse : (1 == 0) = false := rfl
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        have hq := six_dvd_quad k
        obtain ⟨u, hu⟩ := hq
        cases k with
        | zero => simp
        | succ k =>
          have hrel : (k + 1) * (k + 1 + 1) * (4 * (k + 1) + 5) =
              (k + 1) * (k + 1 + 1) * (4 * (k + 1) - 1) + 6 * ((k + 1) * (k + 2)) := by
            zify [show 1 ≤ 4 * (k + 1) by omega]; ring
          have hsub : 2 * (k + 1) + 1 - (k + 1) = k + 2 := by omega
          rw [hrel, hu, hsub]
          have hadd : 6 * u + 6 * ((k + 1) * (k + 2)) = 6 * (u + (k + 1) * (k + 2)) := by ring
          rw [hadd]
          simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 6)]
      · have ha : a = 2 * k + 1 := by omega
        subst ha
        have hm0 : (2 * k + 1) % 2 = 1 := by omega
        have hm1 : (2 * k + 1 + 1) % 2 = 0 := by omega
        have hd0 : (2 * k + 1) / 2 = k := by omega
        have hd1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
        simp only [hm0, hm1, hd0, hd1, beq_self_eq_true, ↓reduceIte]
        have hfalse : (1 == 0) = false := rfl
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        have hq0 := six_dvd_quad k
        have hq1 := six_dvd_quad (k + 1)
        obtain ⟨u0, hu0⟩ := hq0; obtain ⟨u1, hu1⟩ := hq1
        have hrel1 : k * (k + 1) * (4 * k + 5) = k * (k + 1) * (4 * k - 1) + 6 * (k * (k + 1)) := by
          cases k with
          | zero => simp
          | succ k => zify [show 1 ≤ 4 * (k + 1) by omega]; ring
        have hrel2 : (k + 1) * (k + 1 + 1) * (4 * (k + 1) - 1) =
            k * (k + 1) * (4 * k + 5) + 6 * ((k + 1) * (k + 1)) := by
          cases k with
          | zero => decide
          | succ k => zify [show 1 ≤ 4 * (k + 2) by omega]; ring
        have hsub : 2 * k + 1 + 1 - (k + 1) = k + 1 := by omega
        rw [hsub, hrel2, hrel1, hu0]
        have hadd1 : 6 * u0 + 6 * (k * (k + 1)) = 6 * (u0 + k * (k + 1)) := by ring
        have hadd2 : 6 * (u0 + k * (k + 1)) + 6 * ((k + 1) * (k + 1)) =
            6 * (u0 + k * (k + 1) + (k + 1) * (k + 1)) := by ring
        rw [hadd1, hadd2]
        simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 6)]
    · by_cases h0 : a ≤ 2 * n
      · have han : a = 2 * n := by omega
        subst han
        have hfalse : Nat.ble (2 * n + 1) (2 * n) = false := by
          cases h : Nat.ble (2 * n + 1) (2 * n) with
          | false => rfl
          | true => have := Nat.le_of_ble_eq_true h; omega
        have hm0 : (2 * n) % 2 = 0 := by omega
        have hd0 : (2 * n) / 2 = n := by omega
        have hm1 : (2 * n + 1) / 2 = n := by omega
        simp only [hfalse, Nat.ble_eq_true_of_le le_rfl, Bool.false_eq_true, ↓reduceIte,
          hm0, hd0, hm1, beq_self_eq_true, min_eq_left le_rfl, Nat.add_sub_cancel_left]
        have hsub : 2 * n + 1 - n = n + 1 := by omega
        rw [hsub]; simp
      · have hgt : 2 * n < a := by omega
        have hf1 : Nat.ble (a + 1) (2 * n) = false := by
          cases h : Nat.ble (a + 1) (2 * n) with
          | false => rfl
          | true => have := Nat.le_of_ble_eq_true h; omega
        have hf0 : Nat.ble a (2 * n) = false := by
          cases h : Nat.ble a (2 * n) with
          | false => rfl
          | true => have := Nat.le_of_ble_eq_true h; omega
        have hm : n ≤ (a + 1) / 2 := by omega
        simp only [hf1, hf0, Bool.false_eq_true, ↓reduceIte, min_eq_left hm]
        set d := a - 2 * n
        have hd_eq : a + 1 - 2 * n = d + 1 := by omega
        rw [hd_eq, Nat.add_sub_cancel]
        have h2d1 : 2 ∣ (d + 1) * d := by simpa [Nat.mul_comm] using even_iff_two_dvd.mp (Nat.even_mul_succ_self d)
        have h2d0 : 2 ∣ d * (d - 1) := by
          cases d with
          | zero => simp
          | succ d => simpa [Nat.mul_comm] using even_iff_two_dvd.mp (Nat.even_mul_succ_self d)
        obtain ⟨v1, hv1⟩ := h2d1; obtain ⟨v0, hv0⟩ := h2d0
        have hrel_d : (d + 1) * d = d * (d - 1) + 2 * d := by
          cases d with
          | zero => simp
          | succ d => simp only [Nat.add_sub_cancel]; ring
        have hstep1 : (d + 1) * (n * (n + 1)) = d * (n * (n + 1)) + n * (n + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
        have hstep2 : n * v1 = n * v0 + n * d := by
          have : v1 = v0 + d := by omega
          rw [this, Nat.mul_add]
        have hsub : a + 1 - n = n + 1 + d := by omega
        have hmul_nd : n * (n + 1 + d) = n * (n + 1) + n * d := Nat.mul_add n (n + 1) d
        rw [hv1, hv0, hsub, hmul_nd]
        simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
        omega

private def sumWedge (q n a : ℕ) : ℕ := sumSlope2 n a - sumSlope1 n (a - (q + 1))

private lemma sumWedge_eq (q n a : ℕ) (hn : n ≤ q + 1) :
    sumWedge q n a = ∑ s ∈ range a, wedge q n s := by
  have h1 : sumSlope1 n (a - (q + 1)) = ∑ s ∈ range a, slope1 (s - (q + 1)) n := by
    rw [sumSlope1_eq]
    by_cases ha : a ≤ q + 1
    · have h0 : a - (q + 1) = 0 := by omega
      rw [h0, Finset.sum_range_zero]
      symm
      apply Finset.sum_eq_zero
      intro s hs
      have hlt := Finset.mem_range.mp hs
      have hsub : s - (q + 1) = 0 := by omega
      rw [hsub, slope1_eq]; simp
    · have hge : q + 1 ≤ a := by omega
      rw [← Finset.sum_range_add_sum_Ico (fun s => slope1 (s - (q + 1)) n) hge]
      have hleft : (∑ s ∈ range (q + 1), slope1 (s - (q + 1)) n) = 0 := by
        apply Finset.sum_eq_zero; intro s hs
        have hsub : s - (q + 1) = 0 := by have := Finset.mem_range.mp hs; omega
        rw [hsub, slope1_eq]; simp
      rw [hleft, zero_add]
      symm
      refine Finset.sum_nbij (fun s => s - (q + 1)) ?_ ?_ ?_ ?_
      · intro s hs; rw [Finset.mem_Ico] at hs; rw [Finset.mem_range]; omega
      · intro s1 hs1 s2 hs2 heq; simp only [Finset.mem_coe, Finset.mem_Ico] at hs1 hs2; dsimp only at heq; omega
      · intro t ht; simp only [Finset.mem_coe, Finset.mem_range] at ht
        exact ⟨t + (q + 1), Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
      · intro s _; rfl
  unfold sumWedge
  rw [sumSlope2_eq, h1]
  symm
  apply Finset.sum_tsub_distrib
  intro s _
  rw [slope1_eq, slope2_eq]
  apply Finset.sum_le_sum
  intro i hi
  have := Finset.mem_range.mp hi
  omega

private lemma sum_wedge_sub_range (q n c u : ℕ) (hn : n ≤ q + 1) :
    (∑ v ∈ range u, wedge q n (c - v)) = sumWedge q n (c + 1) - sumWedge q n (c + 1 - u) := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases huc : u ≤ c
    · have h1 : sumWedge q n (c + 1 - u) = sumWedge q n (c + 1 - (u + 1)) + wedge q n (c - u) := by
        have heq : c + 1 - u = (c - u) + 1 := by omega
        have heq2 : c + 1 - (u + 1) = c - u := by omega
        rw [heq, heq2, sumWedge_eq q n _ hn, sumWedge_eq q n _ hn, Finset.sum_range_succ]
      have hmono : sumWedge q n (c + 1 - u) ≤ sumWedge q n (c + 1) := by
        rw [sumWedge_eq q n _ hn, sumWedge_eq q n _ hn]
        exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      omega
    · have h0 : c - u = 0 := by omega
      have h1 : c + 1 - u = 0 := by omega
      have h2 : c + 1 - (u + 1) = 0 := by omega
      rw [h0, h1, h2, wedge_zero q n hn, add_zero]

private lemma sum_wedge_Ico (q n c u N : ℕ) (hn : n ≤ q + 1) (huN : u ≤ N) (hcN : c ≤ N) :
    (∑ v ∈ Ico u N, wedge q n (c - v)) = sumWedge q n (c - u + 1) := by
  have hshift : (∑ v ∈ Ico u N, wedge q n (c - v)) = ∑ i ∈ range (N - u), wedge q n ((c - u) - i) := by
    refine Finset.sum_nbij (fun v => v - u) ?_ ?_ ?_ ?_
    · intro v hv; rw [Finset.mem_Ico] at hv; rw [Finset.mem_range]; omega
    · intro v1 hv1 v2 hv2 heq; simp only [Finset.mem_coe, Finset.mem_Ico] at hv1 hv2; dsimp only at heq; omega
    · intro i hi; simp only [Finset.mem_coe, Finset.mem_range] at hi
      exact ⟨u + i, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
    · intro v hv; rw [Finset.mem_Ico] at hv
      have : c - v = c - u - (v - u) := by omega
      rw [this]
  rw [hshift, sum_wedge_sub_range q n (c - u) (N - u) hn]
  have hle1 : c - u + 1 - (N - u) ≤ 1 := by omega
  have hzero : sumWedge q n (c - u + 1 - (N - u)) = 0 := by
    rw [sumWedge_eq q n _ hn]
    apply Finset.sum_eq_zero; intro s hs
    have hlt := Finset.mem_range.mp hs
    have hs0 : s = 0 := by omega
    rw [hs0]; exact wedge_zero q n hn
  rw [hzero, Nat.sub_zero]

private lemma sum_min_split (f g : ℕ → ℕ) {N u1 u2 : ℕ} (h12 : u1 ≤ u2) (h2N : u2 ≤ N) :
    (∑ u ∈ range N, min (f u) (g u)) ≤
      ((∑ u ∈ range N, f u) - (∑ u ∈ Ico u1 N, f u)) +
      ((∑ u ∈ range u2, g u) - (∑ u ∈ range u1, g u)) +
      (∑ u ∈ Ico u2 N, f u) := by
  have h1 : (∑ u ∈ range N, min (f u) (g u)) =
      (∑ u ∈ range u1, min (f u) (g u)) + (∑ u ∈ Ico u1 u2, min (f u) (g u)) +
      (∑ u ∈ Ico u2 N, min (f u) (g u)) := by
    have hA := Finset.sum_range_add_sum_Ico (fun u => min (f u) (g u)) (h12.trans h2N)
    have hB := Finset.sum_Ico_consecutive (fun u => min (f u) (g u)) h12 h2N
    omega
  have hA : (∑ u ∈ range u1, min (f u) (g u)) ≤ (∑ u ∈ range N, f u) - (∑ u ∈ Ico u1 N, f u) := by
    have hf := Finset.sum_range_add_sum_Ico f (h12.trans h2N)
    have hle : (∑ u ∈ range u1, min (f u) (g u)) ≤ ∑ u ∈ range u1, f u :=
      Finset.sum_le_sum fun u _ => min_le_left _ _
    omega
  have hB : (∑ u ∈ Ico u1 u2, min (f u) (g u)) ≤ (∑ u ∈ range u2, g u) - (∑ u ∈ range u1, g u) := by
    have hg := Finset.sum_range_add_sum_Ico g h12
    have hle : (∑ u ∈ Ico u1 u2, min (f u) (g u)) ≤ ∑ u ∈ Ico u1 u2, g u :=
      Finset.sum_le_sum fun u _ => min_le_right _ _
    omega
  have hC : (∑ u ∈ Ico u2 N, min (f u) (g u)) ≤ ∑ u ∈ Ico u2 N, f u :=
    Finset.sum_le_sum fun u _ => min_le_left _ _
  omega

private def rowSumS (q u : ℕ) :=
  wedge q (q + 1) (1209 - q - u) - wedge q (q + 1) (371 - q - u)

private lemma rowSumS_eq (q u : ℕ) : rowSumS q u = rowsS q u := by
  rw [rowSumS, rowsS, total_eq_sum, wedge_eq _ _ _ le_rfl, wedge_eq _ _ _ le_rfl]
  have h : (∑ h ∈ range (q + 1), rowLenS q u h) +
      (∑ h ∈ range (q + 1), min (q + 1 - h) (371 - q - u - 2 * h)) =
      ∑ h ∈ range (q + 1), min (q + 1 - h) (1209 - q - u - 2 * h) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi; unfold rowLenS rowLoS rowHiS; omega
  omega

private def colSumS (q u : ℕ) :=
  wedge q (low 170 (q + 1)) 372 - wedge q (low 170 (q + 1)) (371 - u)

private lemma subcount (n a b : ℕ) (hb : b ≤ n) :
    b - a = ∑ i ∈ range n, if a ≤ i ∧ i < b then 1 else 0 := by
  have hf : (range n).filter (fun i => a ≤ i ∧ i < b) = Ico a b := by
    ext i; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [← sum_filter, hf, sum_const, Nat.card_Ico, smul_eq_mul, mul_one]

private lemma colSumS_eq (q u : ℕ) : colSumS q u = colsS q u := by
  let n := min 170 (q + 1)
  let m := min q 371 + 1
  have hn : n ≤ q + 1 := min_le_right _ _
  simp only [colSumS, low_eq, colsS, total_eq_sum]
  rw [wedge_eq _ _ _ hn, wedge_eq _ _ _ hn]
  have hv (i : ℕ) :
      (min (q + 1 - i) (372 - 2 * i) - min (q + 1 - i) (371 - u - 2 * i)) =
       ∑ b ∈ range m, if min (q + 1 - i) (371 - u - 2 * i) ≤ b ∧ b < min (q + 1 - i) (372 - 2 * i)
         then 1 else 0 := subcount _ _ _ (by unfold m; omega)
  have h : (∑ b ∈ range m, colLenS q u b) =
      ∑ i ∈ range n, (min (q + 1 - i) (372 - 2 * i) - min (q + 1 - i) (371 - u - 2 * i)) := by
    simp_rw [hv]; rw [sum_comm]
    refine sum_congr rfl fun b hb => ?_
    rw [mem_range] at hb; unfold m at hb; unfold colLenS
    rw [subcount n _ _ (by unfold n colHiS; omega)]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi; unfold n at hi; unfold colLoS colHiS
    split_ifs <;> omega
  rw [h]; symm
  apply Finset.sum_tsub_distrib
  intro i _; omega

private def sumRowTailS (q u : ℕ) : ℕ :=
  sumWedge q (q + 1) (1209 - q - u + 1) - sumWedge q (q + 1) (371 - q - u + 1)

private def sumColPrefS (q u : ℕ) : ℕ :=
  let n := low 170 (q + 1)
  u * wedge q n 372 - (sumWedge q n 372 - sumWedge q n (372 - u))

private lemma sumRowTailS_eq (q u : ℕ) (hu : u ≤ 1209 - q) :
    sumRowTailS q u = ∑ v ∈ Ico u (1209 - q), rowSumS q v := by
  unfold sumRowTailS rowSumS
  rw [← sum_wedge_Ico q (q + 1) (1209 - q) u (1209 - q) le_rfl hu le_rfl,
      ← sum_wedge_Ico q (q + 1) (371 - q) u (1209 - q) le_rfl hu (by omega)]
  symm
  apply Finset.sum_tsub_distrib
  intro v _
  rw [wedge_eq q (q + 1) _ le_rfl, wedge_eq q (q + 1) _ le_rfl]
  exact Finset.sum_le_sum fun i _ => by omega

private lemma sumColPrefS_eq (q u : ℕ) :
    sumColPrefS q u = ∑ v ∈ range u, colSumS q v := by
  unfold sumColPrefS colSumS
  dsimp only
  have hn : low 170 (q + 1) ≤ q + 1 := by rw [low_eq]; exact min_le_right _ _
  have hsub := sum_wedge_sub_range q (low 170 (q + 1)) 371 u hn
  change (∑ v ∈ range u, wedge q (low 170 (q + 1)) (371 - v)) =
      sumWedge q (low 170 (q + 1)) 372 - sumWedge q (low 170 (q + 1)) (372 - u) at hsub
  rw [← hsub]
  have hconst : u * wedge q (low 170 (q + 1)) 372 =
      ∑ _v ∈ range u, wedge q (low 170 (q + 1)) 372 := by
    simp [Finset.sum_const, smul_eq_mul]
  rw [hconst]
  symm
  apply Finset.sum_tsub_distrib
  intro v _
  rw [wedge_eq _ _ _ hn, wedge_eq _ _ _ hn]
  exact Finset.sum_le_sum fun i _ => by omega

private def bsearchU2S (q : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | s + 1, lo, hi =>
    let mid := (lo + hi) / 2
    if Nat.blt (colSumS q mid) (rowSumS q mid) then bsearchU2S q s (mid + 1) hi
    else bsearchU2S q s lo mid

private def gradeUpperS (q : ℕ) : ℕ :=
  let u1 := low (if q == 0 then 0 else 371 - 3 * q) (1209 - q)
  let u2 := max u1 (low (bsearchU2S q 11 u1 (1209 - q)) (1209 - q))
  (sumRowTailS q 0 - sumRowTailS q u1) + (sumColPrefS q u2 - sumColPrefS q u1) + sumRowTailS q u2

private lemma gradeUpperS_ge (q : ℕ) :
    (∑ u ∈ range (1209 - q), nominalS q u) ≤ gradeUpperS q := by
  unfold gradeUpperS
  dsimp only
  set u1 := low (if q == 0 then 0 else 371 - 3 * q) (1209 - q)
  set u2 := max u1 (low (bsearchU2S q 11 u1 (1209 - q)) (1209 - q))
  have h12 : u1 ≤ u2 := le_max_left _ _
  have h2N : u2 ≤ 1209 - q := by
    have h1N : u1 ≤ 1209 - q := by unfold u1; rw [low_eq]; exact min_le_right _ _
    have h2' : low (bsearchU2S q 11 u1 (1209 - q)) (1209 - q) ≤ 1209 - q := by rw [low_eq]; exact min_le_right _ _
    exact max_le h1N h2'
  have hnom : (∑ u ∈ range (1209 - q), nominalS q u) =
      ∑ u ∈ range (1209 - q), min (rowSumS q u) (colSumS q u) :=
    Finset.sum_congr rfl fun u _ => by simp only [nominalS, rowSumS_eq, colSumS_eq]
  rw [hnom, sumRowTailS_eq q 0 (Nat.zero_le _), sumRowTailS_eq q u1 (h12.trans h2N),
      sumRowTailS_eq q u2 h2N, sumColPrefS_eq q u2, sumColPrefS_eq q u1]
  have h0 : Ico 0 (1209 - q) = range (1209 - q) := Nat.Ico_zero_eq_range _
  rw [h0]
  exact sum_min_split (rowSumS q) (colSumS q) h12 h2N

private lemma prefS_0 : sumNat gradeUpperS 0 = 0 := rfl
private lemma prefS_191 : sumNat gradeUpperS 191 = 819268108 :=
  sumNat_add gradeUpperS (b := 191) (y := 819268108) prefS_0 (by decide +kernel)
private lemma prefS_382 : sumNat gradeUpperS 382 = 3863143100 :=
  sumNat_add gradeUpperS (b := 191) (y := 3043874992) prefS_191 (by decide +kernel)
private lemma prefS_573 : sumNat gradeUpperS 573 = 6245435704 :=
  sumNat_add gradeUpperS (b := 191) (y := 2382292604) prefS_382 (by decide +kernel)
private lemma prefS_764 : sumNat gradeUpperS 764 = 7476669749 :=
  sumNat_add gradeUpperS (b := 191) (y := 1231234045) prefS_573 (by decide +kernel)
private lemma prefS_955 : sumNat gradeUpperS 955 = 7907867072 :=
  sumNat_add gradeUpperS (b := 191) (y := 431197323) prefS_764 (by decide +kernel)
private lemma prefS_1142 : sumNat gradeUpperS 1142 = 7971748597 :=
  sumNat_add gradeUpperS (b := 187) (y := 63881525) prefS_955 (by decide +kernel)

theorem prefix_bound_small7065 : CJ0.prefixRank small7065Core 1142 ≤ 7971748597 := by
  change (∑ q ∈ range 1142, ∑ u ∈ range (1209 - q),
    (CJ0.blockMatrix small7065Core q ((u : ℤ) - 371)).rank) ≤ _
  calc
    _ ≤ ∑ q ∈ range 1142, ∑ u ∈ range (1209 - q), nominalS q u :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun u _ => block_rank_le_S q u
    _ ≤ ∑ q ∈ range 1142, gradeUpperS q :=
      Finset.sum_le_sum fun q _ => gradeUpperS_ge q
    _ = sumNat gradeUpperS 1142 := (sumNat_eq_sum gradeUpperS 1142).symm
    _ = 7971748597 := prefS_1142

theorem small7065Core_shape : ShapeOK small7065Core := by
  have hmem := mem_fullBox (B := 1141) (J := 371) (C := 169) (by decide) (by decide)
  refine ⟨by decide, by decide, by decide, by decide, by decide, fun j hj => (hmem j).mp hj, ?_⟩
  intro j hj _
  obtain ⟨hq, hv, hc⟩ := (hmem j).mp hj
  apply (hmem _).mpr
  refine ⟨?_, hv, hc⟩
  change j.a - 1 + j.b + j.c ≤ 1141
  unfold Jet.q at hq; omega

private def runLengthS (c b : ℕ) := 1141 - (b + c) + 1
private def bRangeS (c : ℕ) := range (371 - 2 * c + 1)

private theorem explicit_box_S : small7065Core.E = (range 170).sigma fun c =>
    (bRangeS c).sigma fun b => range (runLengthS c b) := by
  ext x
  obtain ⟨c, b, a⟩ := x
  change (⟨c, b, a⟩ : CJ0.Jet) ∈ CJ0.fullBox 1141 371 169 ↔ _
  rw [mem_fullBox (by decide) (by decide)]
  simp only [mem_sigma, mem_range, bRangeS, runLengthS, Jet.q, Jet.v, Jet.a, Jet.b, Jet.c]
  omega

private def countRowS (c : ℕ) := sumNat (fun b => runLengthS c b) (371 - 2 * c + 1)
private def totalRowS (c : ℕ) := sumNat (fun b =>
  runLengthS c b * (runLengthS c b - 1) / 2 + runLengthS c b * (b + c)) (371 - 2 * c + 1)
private def indexRowS (c : ℕ) := sumNat (fun b => runLengthS c b * (b + 2 * c)) (371 - 2 * c + 1)

private theorem box_count_S : small7065Core.E.card = sumNat countRowS 170 := by
  rw [sumNat_eq_sum]
  simp only [explicit_box_S, card_sigma, card_range, countRowS, sumNat_eq_sum, bRangeS, runLengthS]

private theorem box_total_S : (∑ j ∈ small7065Core.E, j.q) = sumNat totalRowS 170 := by
  rw [sumNat_eq_sum]
  simp only [explicit_box_S, sum_sigma, totalRowS, sumNat_eq_sum, bRangeS, runLengthS, Jet.q, Jet.a, Jet.b, Jet.c]
  apply sum_congr rfl; intro c _; apply sum_congr rfl; intro b _
  simp only [Nat.add_assoc, sum_add_distrib, sum_range_id, sum_const, card_range, smul_eq_mul, Nat.mul_add]

private theorem box_index_S : (∑ j ∈ small7065Core.E, j.v) = sumNat indexRowS 170 := by
  rw [sumNat_eq_sum]
  simp only [explicit_box_S, sum_sigma, indexRowS, sumNat_eq_sum, bRangeS, runLengthS, Jet.v, Jet.b, Jet.c,
    sum_const, card_range, smul_eq_mul]

private lemma mom_chunk_0 :
    sumNat (fun i => countRowS (0 + i)) 34 = 11024619 ∧
    sumNat (fun i => totalRowS (0 + i)) 34 = 7256333533 ∧
    sumNat (fun i => indexRowS (0 + i)) 34 = 2109222708 := by decide +kernel
private lemma mom_chunk_1 :
    sumNat (fun i => countRowS (34 + i)) 34 = 8813191 ∧
    sumNat (fun i => totalRowS (34 + i)) 34 = 5816710667 ∧
    sumNat (fun i => indexRowS (34 + i)) 34 = 2016376256 := by decide +kernel
private lemma mom_chunk_2 :
    sumNat (fun i => countRowS (68 + i)) 34 = 6601763 ∧
    sumNat (fun i => totalRowS (68 + i)) 34 = 4366436417 ∧
    sumNat (fun i => indexRowS (68 + i)) 34 = 1751849932 := by decide +kernel
private lemma mom_chunk_3 :
    sumNat (fun i => countRowS (102 + i)) 34 = 4390335 ∧
    sumNat (fun i => totalRowS (102 + i)) 34 = 2908183455 ∧
    sumNat (fun i => indexRowS (102 + i)) 34 = 1320989080 := by decide +kernel
private lemma mom_chunk_4 :
    sumNat (fun i => countRowS (136 + i)) 34 = 2178907 ∧
    sumNat (fun i => totalRowS (136 + i)) 34 = 1444624453 ∧
    sumNat (fun i => indexRowS (136 + i)) 34 = 729139044 := by decide +kernel

theorem moments_small7065 :
    small7065Core.E.card = 33008815 ∧
    (∑ j ∈ small7065Core.E, j.q) = 21792288525 ∧
    (∑ j ∈ small7065Core.E, j.v) = 7927577020 := by
  have hc0 : sumNat countRowS 0 = 0 := rfl
  have hq0 : sumNat totalRowS 0 = 0 := rfl
  have hv0 : sumNat indexRowS 0 = 0 := rfl
  have hc34 : sumNat countRowS 34 = 11024619 := sumNat_add countRowS hc0 mom_chunk_0.1
  have hq34 : sumNat totalRowS 34 = 7256333533 := sumNat_add totalRowS hq0 mom_chunk_0.2.1
  have hv34 : sumNat indexRowS 34 = 2109222708 := sumNat_add indexRowS hv0 mom_chunk_0.2.2
  have hc68 : sumNat countRowS 68 = 19837810 := sumNat_add countRowS hc34 mom_chunk_1.1
  have hq68 : sumNat totalRowS 68 = 13073044200 := sumNat_add totalRowS hq34 mom_chunk_1.2.1
  have hv68 : sumNat indexRowS 68 = 4125598964 := sumNat_add indexRowS hv34 mom_chunk_1.2.2
  have hc102 : sumNat countRowS 102 = 26439573 := sumNat_add countRowS hc68 mom_chunk_2.1
  have hq102 : sumNat totalRowS 102 = 17439480617 := sumNat_add totalRowS hq68 mom_chunk_2.2.1
  have hv102 : sumNat indexRowS 102 = 5877448896 := sumNat_add indexRowS hv68 mom_chunk_2.2.2
  have hc136 : sumNat countRowS 136 = 30829908 := sumNat_add countRowS hc102 mom_chunk_3.1
  have hq136 : sumNat totalRowS 136 = 20347664072 := sumNat_add totalRowS hq102 mom_chunk_3.2.1
  have hv136 : sumNat indexRowS 136 = 7198437976 := sumNat_add indexRowS hv102 mom_chunk_3.2.2
  have hc170 : sumNat countRowS 170 = 33008815 := sumNat_add countRowS hc136 mom_chunk_4.1
  have hq170 : sumNat totalRowS 170 = 21792288525 := sumNat_add totalRowS hq136 mom_chunk_4.2.1
  have hv170 : sumNat indexRowS 170 = 7927577020 := sumNat_add indexRowS hv136 mom_chunk_4.2.2
  rw [box_count_S, box_total_S, box_index_S]
  exact ⟨hc170, hq170, hv170⟩

def small7065 : i4.Source := ⟨838, 1141, 371, 169, small7065Core.E⟩

theorem small7065_shape : i4.Rz small7065 :=
  ⟨small7065Core_shape.multiplicity, small7065Core_shape.top_pos, small7065Core_shape.index_top,
   small7065Core_shape.total_index, small7065Core_shape.characteristic, small7065Core_shape.support,
   small7065Core_shape.lower⟩

/-- Order-2 `small7065 = (838, 1141, 371, 169)` interpolant at `A = 178,808`. -/
theorem small_equation_7065 (w : i4.Node → i4.K) :
    ∃ Q : P5_8.Equation, i4.ato small7065 Q ∧
      ∀ f ∈ i4.close A7065 w, PolynomialDifferential.differentialSpecialization Q f = 0 := by
  have hs : i4.Rz small7065 := small7065_shape
  have hw : small7065.m ≤ small7065.m * A7065 - i4.N * small7065.B := by decide
  have silent : i4.axY small7065 1142 := by
    intro x hx hq
    have hb : x.q ≤ 1141 := (small7065Core_shape.support x hx).1
    omega
  have pre : i4.aWw small7065 1142 ≤ 7971748597 := prefix_bound_small7065
  have hrank := (a9M.proof A7065 small7065 1142 hs hw le_rfl silent).trans pre
  have hr := (cw9.proof A7065 small7065 hs hw w).trans (Nat.mul_le_mul_left i4.n hrank)
  have hdim := i4.cqa A7065 small7065 hs hw
  have hc : small7065.E.card = 33008815 := moments_small7065.1
  have hq : (∑ j ∈ small7065.E, j.q) = 21792288525 := moments_small7065.2.1
  have hv : (∑ j ∈ small7065.E, j.v) = 7927577020 := moments_small7065.2.2
  have hm : small7065.m = 838 := rfl
  have surplus : i4.n * 7971748597 + i4.N * (∑ j ∈ small7065.E, j.q) <
      small7065.m * A7065 * small7065.E.card + ∑ j ∈ small7065.E, j.v := by
    rw [hc, hq, hv, hm]
    decide +kernel
  rw [← hdim] at surplus
  have hlt : i4.Vv A7065 small7065 w < Fintype.card (i4.apU A7065 small7065) :=
    hr.trans_lt (Nat.lt_of_add_lt_add_right surplus)
  obtain ⟨Q, hQ, hwt, hlocal⟩ := i4.interpolant hs hw w hlt
  exact ⟨Q, hQ, i4.specializes (A := A7065) (s := small7065) (w := w) hwt hlocal⟩

end Small7065Core

/-! ### Part 2: Order-3 `donor7065 = (89, 120, 50, 25, 16)` at `A = 178,808` -/

section Order3Donor7065
open CJ1 (total total_eq_sum)
open Finset Koala7065.QuadNodeRank
open scoped BigOperators Polynomial

abbrev donor3W7065 : ℕ := 15913911

private lemma wedge_sub_eq (q n s1 s2 : ℕ) (hn : n ≤ q + 1) (hle : s2 ≤ s1) :
    wedge q n s1 - wedge q n s2 =
      ∑ i ∈ range n, (min (q + 1 - i) (s1 - 2 * i) - min (q + 1 - i) (s2 - 2 * i)) := by
  rw [wedge_eq q n s1 hn, wedge_eq q n s2 hn]
  symm
  apply Finset.sum_tsub_distrib
  intro i _
  omega

private def col3Wedge (q u : ℕ) : ℕ :=
  ∑ d ∈ range (min 16 (min q (50 / 3)) + 1),
    let qp := q - d
    let Jp := 50 - 3 * d
    let n := min 25 (min qp (Jp / 2)) + 1
    wedge qp n (Jp + 1) - wedge qp n (Jp - u)

private def row3Wedge (q u : ℕ) : ℕ :=
  ∑ r ∈ range (min 22 q + 1),
    let qp := q - r
    wedge qp (qp + 1) (139 - q - 3 * r - u) - wedge qp (qp + 1) (50 + r - q - u)

private lemma col3Wedge_eq (q u : ℕ) (hq : q ≤ 120) :
    col3Wedge q u = quadColCount 120 50 25 16 q ((u : ℤ) - 50) := by
  unfold col3Wedge quadColCount
  simp only [hq, ↓reduceIte]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_lt := Finset.mem_range.mp hd
  have hn : min 25 (min (q - d) ((50 - 3 * d) / 2)) + 1 ≤ q - d + 1 := by omega
  rw [wedge_sub_eq (q - d) _ (50 - 3 * d + 1) (50 - 3 * d - u) hn (by omega)]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc_lt := Finset.mem_range.mp hc
  have hlo : (-( (u : ℤ) - (50 : ℤ)) - 2 * (c : ℤ) - 3 * (d : ℤ)).toNat =
      50 - (u + 2 * c + 3 * d) := by omega
  rw [hlo]
  omega

private lemma row3Wedge_eq (q u : ℕ) (hu : u < 139 - q) :
    row3Wedge q u = quadRowCount 89 q ((u : ℤ) - 50) := by
  unfold row3Wedge quadRowCount
  have hM : (((89 : ℕ) : ℤ) - ((u : ℤ) - (50 : ℤ)) - (q : ℤ)).toNat = 139 - (u + q) := by omega
  dsimp only
  rw [hM]
  have hMpos : 139 - (u + q) ≠ 0 := by omega
  simp only [hMpos, ↓reduceIte]
  set M := 139 - (u + q)
  have hterm (r : ℕ) (hr : r ≤ min q ((M - 1) / 3)) :
      (∑ w ∈ range (min (q - r) ((M - 1 - 3 * r) / 2) + 1),
        (min (q - r - w) (M - 1 - 3 * r - 2 * w) + 1 -
          ((r : ℤ) - 2 * (w : ℤ) - ((u : ℤ) - (50 : ℤ)) - (q : ℤ)).toNat)) =
      if r ≤ 22 then
        wedge (q - r) (q - r + 1) (139 - q - 3 * r - u) -
          wedge (q - r) (q - r + 1) (50 + r - q - u)
      else 0 := by
    let Mp := M - 1 - 3 * r
    have hn : min (q - r) (Mp / 2) + 1 ≤ q - r + 1 := by omega
    have hle : min (Mp + 1) (50 + r - (u + q)) ≤ Mp + 1 := min_le_left _ _
    have hsum : (∑ w ∈ range (min (q - r) (Mp / 2) + 1),
        (min (q - r - w) (Mp - 2 * w) + 1 -
          ((r : ℤ) - 2 * (w : ℤ) - ((u : ℤ) - (50 : ℤ)) - (q : ℤ)).toNat)) =
        wedge (q - r) (min (q - r) (Mp / 2) + 1) (Mp + 1) -
        wedge (q - r) (min (q - r) (Mp / 2) + 1) (min (Mp + 1) (50 + r - (u + q))) := by
      rw [wedge_sub_eq (q - r) _ (Mp + 1) (min (Mp + 1) (50 + r - (u + q))) hn hle]
      refine Finset.sum_congr rfl fun w hw => ?_
      have hw_lt := Finset.mem_range.mp hw
      have hlo : ((r : ℤ) - 2 * (w : ℤ) - ((u : ℤ) - (50 : ℤ)) - (q : ℤ)).toNat =
          (50 + r) - (u + q + 2 * w) := by omega
      rw [hlo]
      omega
    rw [hsum]
    split_ifs with hr22
    · have hMp : Mp + 1 = 139 - q - 3 * r - u := by omega
      have hL : min (Mp + 1) (50 + r - (u + q)) = 50 + r - q - u := by omega
      rw [hL, hMp]
      by_cases hmin : q - r ≤ Mp / 2
      · have hne : min (q - r) (Mp / 2) + 1 = q - r + 1 := by omega
        rw [hne]
      · have hs1 : 139 - q - 3 * r - u ≤ 2 * (min (q - r) (Mp / 2) + 1) := by omega
        have hs2 : 50 + r - q - u ≤ 2 * (min (q - r) (Mp / 2) + 1) := by omega
        rw [wedge_extend (q - r) _ _ hn hs1, wedge_extend (q - r) _ _ hn hs2]
    · have hL : min (Mp + 1) (50 + r - (u + q)) = Mp + 1 := by omega
      rw [hL, Nat.sub_self]
  symm
  rw [Finset.sum_congr rfl fun r hr => hterm r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]
  rw [← Finset.sum_filter]
  have hfilt : (range (min q ((M - 1) / 3) + 1)).filter (fun r => r ≤ 22) =
      range (min (min 22 q) ((M - 1) / 3) + 1) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hfilt]
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro r hr hnr
  rw [Finset.mem_range] at hr hnr
  have hs1 : 139 - q - 3 * r - u = 0 := by omega
  have hs2 : 50 + r - q - u = 0 := by omega
  rw [hs1, hs2, wedge_zero _ _ le_rfl, Nat.sub_self]

private def sumCol3Pref (q u : ℕ) : ℕ :=
  sumNat (fun d =>
    let qp := q - d
    let Jp := 50 - 3 * d
    let n := low 25 (low qp (Jp / 2)) + 1
    u * wedge qp n (Jp + 1) - (sumWedge qp n (Jp + 1) - sumWedge qp n (Jp + 1 - u)))
    (low 16 (low q (50 / 3)) + 1)

private def sumRow3Tail (q u : ℕ) : ℕ :=
  sumNat (fun r =>
    let qp := q - r
    sumWedge qp (qp + 1) (139 - q - 3 * r - u + 1) -
      sumWedge qp (qp + 1) (50 + r - q - u + 1))
    (low 22 q + 1)

private lemma sumCol3Pref_eq (q u : ℕ) :
    sumCol3Pref q u = ∑ v ∈ range u, col3Wedge q v := by
  unfold sumCol3Pref col3Wedge
  rw [sumNat_eq_sum]
  simp only [low_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_lt := Finset.mem_range.mp hd
  have hn : min 25 (min (q - d) ((50 - 3 * d) / 2)) + 1 ≤ q - d + 1 := by omega
  rw [← sum_wedge_sub_range (q - d) _ (50 - 3 * d) u hn]
  have hconst : u * wedge (q - d) (min 25 (min (q - d) ((50 - 3 * d) / 2)) + 1) (50 - 3 * d + 1) =
      ∑ _v ∈ range u, wedge (q - d) (min 25 (min (q - d) ((50 - 3 * d) / 2)) + 1) (50 - 3 * d + 1) := by
    simp [Finset.sum_const, smul_eq_mul]
  rw [hconst]
  symm
  apply Finset.sum_tsub_distrib
  intro v _
  rw [wedge_eq _ _ _ hn, wedge_eq _ _ _ hn]
  exact Finset.sum_le_sum fun i _ => by omega

private lemma sumRow3Tail_eq (q u : ℕ) (hu : u ≤ 139 - q) :
    sumRow3Tail q u = ∑ v ∈ Ico u (139 - q), row3Wedge q v := by
  unfold sumRow3Tail row3Wedge
  rw [sumNat_eq_sum]
  simp only [low_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr_lt := Finset.mem_range.mp hr
  rw [← sum_wedge_Ico (q - r) (q - r + 1) (139 - q - 3 * r) u (139 - q) le_rfl hu (by omega),
      ← sum_wedge_Ico (q - r) (q - r + 1) (50 + r - q) u (139 - q) le_rfl hu (by omega)]
  symm
  apply Finset.sum_tsub_distrib
  intro v _
  rw [wedge_eq _ _ _ le_rfl, wedge_eq _ _ _ le_rfl]
  exact Finset.sum_le_sum fun i _ => by omega

private def u1Tab3 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u2Tab3 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 33, 32, 31, 30, 29, 28, 27, 27, 26, 25, 24, 24, 23, 22, 21, 21, 20, 19, 19, 18, 17, 17, 16, 16, 15, 14, 14, 13, 13, 12, 12, 11, 11, 10, 10, 9, 9, 8, 8, 7, 7, 7, 6, 6, 5, 5, 5, 4, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]

private def gradeUpper3 (q : ℕ) : ℕ :=
  let u1 := low (u1Tab3.getD q 0) (139 - q)
  let u2 := max u1 (low (u2Tab3.getD q 0) (139 - q))
  (sumRow3Tail q 0 - sumRow3Tail q u1) + (sumCol3Pref q u2 - sumCol3Pref q u1) + sumRow3Tail q u2

private lemma gradeUpper3_ge (q : ℕ) (hq : q ≤ 120) :
    (∑ u ∈ range 139, quadBlockNom 89 120 50 25 16 q ((u : ℤ) - 50)) ≤
      gradeUpper3 q := by
  have hcut : (∑ u ∈ range 139, quadBlockNom 89 120 50 25 16 q ((u : ℤ) - 50)) =
      ∑ u ∈ range (139 - q), min (row3Wedge q u) (col3Wedge q u) := by
    symm
    refine (Finset.sum_subset (Finset.range_mono (Nat.sub_le 139 q)) ?_).symm.trans ?_ |>.symm
    · intro u hu hnu
      rw [Finset.mem_range] at hu hnu
      unfold quadBlockNom quadRowCount
      have hM : ((89 : ℤ) - ((u : ℤ) - (50 : ℤ)) - (q : ℤ)).toNat = 0 := by omega
      simp [hM]
    · refine Finset.sum_congr rfl fun u hu => ?_
      unfold quadBlockNom
      rw [row3Wedge_eq q u (Finset.mem_range.mp hu), col3Wedge_eq q u hq]
  rw [hcut]
  unfold gradeUpper3
  dsimp only
  set u1 := low (u1Tab3.getD q 0) (139 - q)
  set u2 := max u1 (low (u2Tab3.getD q 0) (139 - q))
  have h12 : u1 ≤ u2 := le_max_left _ _
  have h2N : u2 ≤ 139 - q := by
    have h1N : u1 ≤ 139 - q := by unfold u1; rw [low_eq]; exact min_le_right _ _
    have h2' : low (u2Tab3.getD q 0) (139 - q) ≤ 139 - q := by rw [low_eq]; exact min_le_right _ _
    exact max_le h1N h2'
  rw [sumRow3Tail_eq q 0 (Nat.zero_le _), sumRow3Tail_eq q u1 (h12.trans h2N),
      sumRow3Tail_eq q u2 h2N, sumCol3Pref_eq q u2, sumCol3Pref_eq q u1]
  have h0 : Ico 0 (139 - q) = range (139 - q) := Nat.Ico_zero_eq_range _
  rw [h0]
  exact sum_min_split (row3Wedge q) (col3Wedge q) h12 h2N

private lemma pref3_0 : sumNat gradeUpper3 0 = 0 := rfl
private lemma pref3_11 : sumNat gradeUpper3 11 = 81081 :=
  sumNat_add gradeUpper3 (b := 11) (y := 81081) pref3_0 (by decide +kernel)
private lemma pref3_22 : sumNat gradeUpper3 22 = 900558 :=
  sumNat_add gradeUpper3 (b := 11) (y := 819477) pref3_11 (by decide +kernel)
private lemma pref3_33 : sumNat gradeUpper3 33 = 2906979 :=
  sumNat_add gradeUpper3 (b := 11) (y := 2006421) pref3_22 (by decide +kernel)
private lemma pref3_44 : sumNat gradeUpper3 44 = 5152118 :=
  sumNat_add gradeUpper3 (b := 11) (y := 2245139) pref3_33 (by decide +kernel)
private lemma pref3_55 : sumNat gradeUpper3 55 = 7020585 :=
  sumNat_add gradeUpper3 (b := 11) (y := 1868467) pref3_44 (by decide +kernel)
private lemma pref3_66 : sumNat gradeUpper3 66 = 8401496 :=
  sumNat_add gradeUpper3 (b := 11) (y := 1380911) pref3_55 (by decide +kernel)
private lemma pref3_77 : sumNat gradeUpper3 77 = 9340195 :=
  sumNat_add gradeUpper3 (b := 11) (y := 938699) pref3_66 (by decide +kernel)
private lemma pref3_88 : sumNat gradeUpper3 88 = 9913861 :=
  sumNat_add gradeUpper3 (b := 11) (y := 573666) pref3_77 (by decide +kernel)
private lemma pref3_99 : sumNat gradeUpper3 99 = 10217086 :=
  sumNat_add gradeUpper3 (b := 11) (y := 303225) pref3_88 (by decide +kernel)
private lemma pref3_110 : sumNat gradeUpper3 110 = 10346657 :=
  sumNat_add gradeUpper3 (b := 11) (y := 129571) pref3_99 (by decide +kernel)
private lemma pref3_121 : sumNat gradeUpper3 121 = 10385869 :=
  sumNat_add gradeUpper3 (b := 11) (y := 39212) pref3_110 (by decide +kernel)

theorem rank3_donor7065 : rank3 89 120 50 25 16 ≤ 10385869 := by
  unfold rank3
  calc
    _ ≤ ∑ q ∈ range 121, gradeUpper3 q :=
      Finset.sum_le_sum fun q hq => gradeUpper3_ge q (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq))
    _ = sumNat gradeUpper3 121 := (sumNat_eq_sum gradeUpper3 121).symm
    _ = 10385869 := pref3_121

private def quadCardFast3 : ℕ :=
  sumNat (fun d =>
    sumNat (fun c =>
      sumNat (fun b => 120 - (b + c + d) + 1)
        (low (120 - d - c) (50 - 3 * d - 2 * c) + 1))
      (low 25 (low (120 - d) ((50 - 3 * d) / 2)) + 1))
    (low 16 (low 120 (50 / 3)) + 1)

private def quadSumQFast3 : ℕ :=
  sumNat (fun d =>
    sumNat (fun c =>
      sumNat (fun b =>
        let len := 120 - (b + c + d) + 1
        len * (len - 1) / 2 + len * (b + c + d))
        (low (120 - d - c) (50 - 3 * d - 2 * c) + 1))
      (low 25 (low (120 - d) ((50 - 3 * d) / 2)) + 1))
    (low 16 (low 120 (50 / 3)) + 1)

private def quadSumVFast3 : ℕ :=
  sumNat (fun d =>
    sumNat (fun c =>
      sumNat (fun b => (120 - (b + c + d) + 1) * (b + 2 * c + 3 * d))
        (low (120 - d - c) (50 - 3 * d - 2 * c) + 1))
      (low 25 (low (120 - d) ((50 - 3 * d) / 2)) + 1))
    (low 16 (low 120 (50 / 3)) + 1)

private theorem quadCardFast3_eq : quadCardFast3 = quadCard 120 50 25 16 := by
  unfold quadCardFast3 quadCard; simp only [sumNat_eq_sum, low_eq]

private theorem quadSumQFast3_eq : quadSumQFast3 = quadSumQ 120 50 25 16 := by
  unfold quadSumQFast3 quadSumQ; simp only [sumNat_eq_sum, low_eq]

private theorem quadSumVFast3_eq : quadSumVFast3 = quadSumV 120 50 25 16 := by
  unfold quadSumVFast3 quadSumV; simp only [sumNat_eq_sum, low_eq]

theorem moments_donor7065 :
    quadCard 120 50 25 16 = 416232 ∧
    quadSumQ 120 50 25 16 = 29606397 ∧
    quadSumV 120 50 25 16 = 15180186 := by
  rw [← quadCardFast3_eq, ← quadSumQFast3_eq, ← quadSumVFast3_eq]
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

noncomputable section

/-- Joint Order-3 local contact kernel for `donor7065` at `A = 178,808`. -/
def donor3Kernel (w : i4.Node → i4.K) : Submodule i4.K (JetPolys3 i4.K) :=
  quadSpace (F := i4.K) 131071 donor3W7065 120 50 25 16 ⊓
    ⨅ i : i4.Node,
      LinearMap.ker ((quadTrunc (F := i4.K) 89).comp (quadShift (i4.node i) (w i)).toLinearMap)

/-- Polymorphic linear-algebra codimension bound for a finite family of linear maps. -/
private theorem finrank_iInf_ker_add_le {F : Type*} [Field F] {M : Type*} [AddCommGroup M]
    [Module F M] {ι : Type*} [Fintype ι] (V : Submodule F M) [Module.Finite F V]
    (g : ι → M →ₗ[F] M) :
    Module.finrank F V ≤
      Module.finrank F (V ⊓ ⨅ i : ι, LinearMap.ker (g i) : Submodule F M) +
      ∑ i : ι, Module.finrank F (LinearMap.range ((g i).domRestrict V)) := by
  classical
  let kerAt (i : ι) : Submodule F M := V ⊓ LinearMap.ker (g i)
  have hker_rn (i : ι) :
      Module.finrank F (LinearMap.range ((g i).domRestrict V)) +
        Module.finrank F (kerAt i) = Module.finrank F V := by
    have hrn := LinearMap.finrank_range_add_finrank_ker ((g i).domRestrict V)
    have hker_eq : Module.finrank F (LinearMap.ker ((g i).domRestrict V)) =
        Module.finrank F (kerAt i) := by
      let e : LinearMap.ker ((g i).domRestrict V) ≃ₗ[F] kerAt i :=
        {
          toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
        }
      exact e.finrank_eq
    rw [hker_eq] at hrn
    exact hrn
  have hcodim : ∀ s : Finset ι,
      Module.finrank F V ≤
        Module.finrank F (V ⊓ ⨅ i ∈ s, kerAt i : Submodule F M) +
        ∑ i ∈ s, Module.finrank F (LinearMap.range ((g i).domRestrict V)) := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      have htop : (V ⊓ ⨅ i ∈ (∅ : Finset ι), kerAt i : Submodule F M) = V := by simp
      rw [htop, Finset.sum_empty, add_zero]
    | cons a s ha ih =>
      rw [Finset.sum_cons]
      have hinf : (V ⊓ ⨅ i ∈ Finset.cons a s ha, kerAt i : Submodule F M) =
          kerAt a ⊓ (V ⊓ ⨅ i ∈ s, kerAt i : Submodule F M) := by
        rw [Finset.cons_eq_insert, Finset.iInf_insert]
        ext x; simp only [Submodule.mem_inf, kerAt]; tauto
      rw [hinf]
      let A₀ : Submodule F M := kerAt a
      let B₀ : Submodule F M := V ⊓ ⨅ i ∈ s, kerAt i
      have : Module.Finite F A₀ :=
        Module.Finite.of_injective (Submodule.inclusion (inf_le_left : A₀ ≤ V))
          (Submodule.inclusion_injective _)
      have : Module.Finite F B₀ :=
        Module.Finite.of_injective (Submodule.inclusion (inf_le_left : B₀ ≤ V))
          (Submodule.inclusion_injective _)
      have hsup_le : Module.finrank F (A₀ ⊔ B₀ : Submodule F M) ≤ Module.finrank F V :=
        Submodule.finrank_mono (sup_le inf_le_left inf_le_left)
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq A₀ B₀
      have hA : Module.finrank F (LinearMap.range ((g a).domRestrict V)) +
          Module.finrank F A₀ = Module.finrank F V := hker_rn a
      have ih' : Module.finrank F V ≤ Module.finrank F B₀ +
          ∑ i ∈ s, Module.finrank F (LinearMap.range ((g i).domRestrict V)) := ih
      change Module.finrank F V ≤ Module.finrank F (A₀ ⊓ B₀ : Submodule F M) +
        (Module.finrank F (LinearMap.range ((g a).domRestrict V)) +
          ∑ i ∈ s, Module.finrank F (LinearMap.range ((g i).domRestrict V)))
      omega
  have hK_eq : (V ⊓ ⨅ i ∈ (Finset.univ : Finset ι), kerAt i : Submodule F M) =
      (V ⊓ ⨅ i : ι, LinearMap.ker (g i) : Submodule F M) := by
    ext P
    simp only [Submodule.mem_inf, Submodule.mem_iInf, Finset.mem_univ, forall_true_left, kerAt]
    exact ⟨fun ⟨hV, h⟩ => ⟨hV, fun i => (h i).2⟩, fun ⟨hV, h⟩ => ⟨hV, fun i => ⟨hV, h i⟩⟩⟩
  have h := hcodim Finset.univ
  rw [hK_eq] at h
  exact h

/-- Certified Order-3 donor kernel dimension `>= 20,761,295,447` at `A = 178,808`. -/
theorem donor3_kernel_finrank_7065 (w : i4.Node → i4.K) :
    donorMargin3_7065 ≤ Module.finrank i4.K (donor3Kernel w) := by
  classical
  set V : Submodule i4.K (JetPolys3 i4.K) :=
    quadSpace (F := i4.K) 131071 donor3W7065 120 50 25 16
  have hWB : 131071 * 120 ≤ donor3W7065 := by decide
  obtain ⟨hfinV, hdimV⟩ := finrank_quadSpace_closed (F := i4.K) (k := 131071)
    (W := donor3W7065) (B := 120) (J := 50) (C := 25) (D := 16) hWB
  let g (i : i4.Node) : JetPolys3 i4.K →ₗ[i4.K] JetPolys3 i4.K :=
    (quadTrunc (F := i4.K) 89).comp (quadShift (i4.node i) (w i)).toLinearMap
  have h1 : Module.finrank i4.K V ≤
      Module.finrank i4.K (donor3Kernel w) +
      ∑ i : i4.Node, Module.finrank i4.K (LinearMap.range ((g i).domRestrict V)) :=
    @finrank_iInf_ker_add_le i4.K _ (JetPolys3 i4.K) _ _ i4.Node _ V hfinV g
  have hloc (i : i4.Node) : Module.finrank i4.K (LinearMap.range ((g i).domRestrict V)) ≤ 10385869 := by
    exact (quadLocalRank_le (i4.node i) (w i) V (quadSpace_le_quadBoxSubmodule _ _ _ _ _ _)).trans rank3_donor7065
  have hsum : (∑ i : i4.Node, Module.finrank i4.K (LinearMap.range ((g i).domRestrict V))) ≤
      262144 * 10385869 := by
    calc _ ≤ ∑ _i : i4.Node, 10385869 := Finset.sum_le_sum fun i _ => hloc i
      _ = Fintype.card i4.Node * 10385869 := by simp
      _ = 262144 * 10385869 := by rw [ProximityPrize.Benchmark.IRSProfile.card_index]
  obtain ⟨hcard, hsumQ, hsumV⟩ := moments_donor7065
  rw [hcard, hsumQ, hsumV] at hdimV
  have hdim_exact : Module.finrank i4.K V = 2743354538583 := by
    change Module.finrank i4.K V + 131071 * 29606397 = (15913911 + 1) * 416232 + 15180186 at hdimV
    omega
  change 20761295447 ≤ Module.finrank i4.K (donor3Kernel w)
  omega

private theorem evalAt3_natDegree_le_of_mem_quadSpace {k W B J C D : ℕ} (hk : 3 ≤ k)
    {P : JetPolys3 i4.K} (hP : P ∈ quadSpace (F := i4.K) k W B J C D)
    {f : Polynomial i4.K} (hf : f.natDegree ≤ k) :
    (evalAt3 P f).natDegree ≤ W := by
  have hev_sum : evalAt3 P f = ∑ ea ∈ supp3 P, evalAt3 (mono3 ea.1 ea.2 (coeff3 P ea.1 ea.2)) f := by
    conv_lhs => rw [jetPolys3_as_sum P]
    unfold evalAt3
    exact map_sum _ _ _
  rw [hev_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun ea hea => ?_)
  have hnz : coeff3 P ea.1 ea.2 ≠ 0 := mem_supp3_iff.mp hea
  have hwt := hP.2 ea.1 ea.2 hnz
  have hmono : evalAt3 (mono3 ea.1 ea.2 (coeff3 P ea.1 ea.2)) f =
      Polynomial.monomial ea.2 (coeff3 P ea.1 ea.2) *
        (f ^ ea.1 0 * f.derivative ^ ea.1 1 * Koala6971.Order2.hasse2 f ^ ea.1 2 * hasse3 f ^ ea.1 3) := by
    rw [mono3_decomp]
    unfold evalAt3
    simp
  dsimp only [Function.comp_apply]
  rw [hmono]
  have hd_c : (Polynomial.monomial ea.2 (coeff3 P ea.1 ea.2)).natDegree ≤ ea.2 := Polynomial.natDegree_monomial_le _
  have hd_0 : (f ^ ea.1 0).natDegree ≤ ea.1 0 * k :=
    Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ hf)
  have hd_1 : (f.derivative ^ ea.1 1).natDegree ≤ ea.1 1 * (k - 1) := by
    have h1 : f.derivative.natDegree ≤ k - 1 := by
      rw [← Polynomial.hasseDeriv_one]
      exact (Polynomial.natDegree_hasseDeriv_le f 1).trans (Nat.sub_le_sub_right hf 1)
    exact Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ h1)
  have hd_2 : (Koala6971.Order2.hasse2 f ^ ea.1 2).natDegree ≤ ea.1 2 * (k - 2) :=
    Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ ((Polynomial.natDegree_hasseDeriv_le f 2).trans (Nat.sub_le_sub_right hf 2)))
  have hd_3 : (hasse3 f ^ ea.1 3).natDegree ≤ ea.1 3 * (k - 3) :=
    Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ ((hasse3_natDegree_le f).trans (Nat.sub_le_sub_right hf 3)))
  have hprod :
      (Polynomial.monomial ea.2 (coeff3 P ea.1 ea.2) *
        (f ^ ea.1 0 * f.derivative ^ ea.1 1 * Koala6971.Order2.hasse2 f ^ ea.1 2 * hasse3 f ^ ea.1 3)).natDegree ≤
      ea.2 + (ea.1 0 * k + ea.1 1 * (k - 1) + ea.1 2 * (k - 2) + ea.1 3 * (k - 3)) := by
    calc _ ≤ (Polynomial.monomial ea.2 (coeff3 P ea.1 ea.2)).natDegree +
              (f ^ ea.1 0 * f.derivative ^ ea.1 1 * Koala6971.Order2.hasse2 f ^ ea.1 2 * hasse3 f ^ ea.1 3).natDegree :=
            Polynomial.natDegree_mul_le
      _ ≤ ea.2 + ((f ^ ea.1 0 * f.derivative ^ ea.1 1 * Koala6971.Order2.hasse2 f ^ ea.1 2).natDegree +
            (hasse3 f ^ ea.1 3).natDegree) := Nat.add_le_add hd_c Polynomial.natDegree_mul_le
      _ ≤ ea.2 + (((f ^ ea.1 0 * f.derivative ^ ea.1 1).natDegree +
            (Koala6971.Order2.hasse2 f ^ ea.1 2).natDegree) + ea.1 3 * (k - 3)) :=
            Nat.add_le_add_left (Nat.add_le_add Polynomial.natDegree_mul_le hd_3) _
      _ ≤ ea.2 + (((f ^ ea.1 0).natDegree + (f.derivative ^ ea.1 1).natDegree +
            ea.1 2 * (k - 2)) + ea.1 3 * (k - 3)) :=
            Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add Polynomial.natDegree_mul_le hd_2) _) _
      _ ≤ _ := by omega
  refine hprod.trans ?_
  unfold quadGrade quadJetOrder at hwt
  have hmul : ea.1 0 * k + ea.1 1 * (k - 1) + ea.1 2 * (k - 2) + ea.1 3 * (k - 3) +
      (ea.1 1 + 2 * ea.1 2 + 3 * ea.1 3) =
      k * (ea.1 0 + ea.1 1 + ea.1 2 + ea.1 3) := by
    zify [hk, show 1 ≤ k by omega, show 2 ≤ k by omega]; ring
  omega

/-- Certified Order-3 `donor7065 = (89, 120, 50, 25, 16)` interpolant at `A = 178,808`. -/
theorem donor3_interpolant_7065 (w : i4.Node → i4.K) :
    ∃ P ∈ quadSpace (F := i4.K) 131071 donor3W7065 120 50 25 16,
      P ≠ 0 ∧ ∀ f ∈ i4.close A7065 w, evalAt3 P f = 0 := by
  classical
  have hpos : 0 < Module.finrank i4.K (donor3Kernel w) :=
    (by decide : 0 < donorMargin3_7065).trans_le (donor3_kernel_finrank_7065 w)
  have hne_bot : donor3Kernel w ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hpos; omega
  obtain ⟨P, hPK, hP0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  refine ⟨P, hPK.1, hP0, fun f hf => ?_⟩
  have hf_deg : f.natDegree ≤ 131071 := by
    by_cases h0 : f = 0
    · simp [h0]
    · exact Nat.le_of_lt_succ ((Polynomial.natDegree_lt_iff_degree_lt h0).2 hf.1)
  have hev_deg : (evalAt3 P f).natDegree ≤ donor3W7065 :=
    evalAt3_natDegree_le_of_mem_quadSpace (by decide) hPK.1 hf_deg
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hf.2
  have hdvd (i : i4.Node) (hi : i ∈ S) : (Polynomial.X - Polynomial.C (i4.node i)) ^ 89 ∣ evalAt3 P f := by
    have hki : P ∈ LinearMap.ker ((quadTrunc (F := i4.K) 89).comp (quadShift (i4.node i) (w i)).toLinearMap) :=
      (Submodule.mem_iInf _).mp hPK.2 i
    have hmem : quadShift (i4.node i) (w i) P ∈ contactIdeal 89 := by
      have h0 : quadTrunc (F := i4.K) 89 (quadShift (i4.node i) (w i) P) = 0 := hki
      have hker := (ker_quadTrunc (F := i4.K) 89)
      have : quadShift (i4.node i) (w i) P ∈ LinearMap.ker (quadTrunc (F := i4.K) 89) := h0
      rw [hker] at this; exact this
    exact evalAt3_contact hmem f (Finset.mem_filter.mp (hSsub hi)).2
  have hcop : Pairwise fun i j : i4.Node =>
      IsCoprime ((Polynomial.X - Polynomial.C (i4.node i)) ^ 89)
        ((Polynomial.X - Polynomial.C (i4.node j)) ^ 89) := by
    intro i j hij
    exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun h => hij (i4.node.injective h))))).pow
  have hprod_dvd : (∏ i ∈ S, (Polynomial.X - Polynomial.C (i4.node i)) ^ 89) ∣ evalAt3 P f :=
    Finset.prod_dvd_of_coprime (fun i _ j _ hij => hcop hij) hdvd
  by_contra hne
  have hprod_monic : (∏ i ∈ S, (Polynomial.X - Polynomial.C (i4.node i)) ^ 89).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ => (Polynomial.monic_X_sub_C _).pow _
  have hprod_deg : (∏ i ∈ S, (Polynomial.X - Polynomial.C (i4.node i)) ^ 89).natDegree = 89 * S.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => (Polynomial.monic_X_sub_C _).pow _)]
    simp [mul_comm]
  have hle := Polynomial.natDegree_le_of_dvd hprod_dvd hne
  rw [hprod_deg, hScard] at hle
  change 89 * 178808 ≤ (evalAt3 P f).natDegree at hle
  change (evalAt3 P f).natDegree ≤ 15913911 at hev_deg
  omega

end
end Order3Donor7065

/-! ### Part 3: `ProperCharts7065` & Derivative-Ladder Nonregular Theorem (`89.32 T`) -/

section NonregularLadder7065
noncomputable section
open i4 P5_8 P5_8_5 MvPolynomial PolynomialDifferential Finset Filter UniqueFactorizationMonoid
open aFz (GS aIz bJy)
open scoped BigOperators Polynomial

def smallCaps7065 : Jn := ⟨1141, 371, 169⟩
def chartCaps7065 : Jn := ⟨a₀ small7065, D small7065, e small7065⟩
def properDegree7065 (a : Jn) : ℕ :=
  tW (smallCaps7065.wD a).repair (donorCaps.wD a).repair chartCaps7065
def componentCap7065 (a : Jn) : ℕ := (1141 - a.B) * (6251 - a.B)

theorem agreement_ok_7065 : aRk A7065 := ⟨by decide, by decide, by decide, by decide⟩
theorem donor_width_7065 : bo8.m ≤ bo8.m * A7065 - N * bo8.B := by decide

theorem exact_chart_7065 : chartCaps7065 = ⟨298836181, 96859624, 44170086⟩ := by
  have ha : a₀ small7065 = 298836181 := rfl
  have hd : D small7065 = 96859624 := rfl
  have he : e small7065 = 44170086 := by
    have hx : t * (small7065.C - 1) + k - 2 = 44170086 := rfl
    have hy : D small7065 / 2 = 48429812 := by rw [hd]
    rw [e, hx, hy]
    exact min_eq_left (by decide)
  unfold chartCaps7065
  rw [ha, hd, he]

theorem A9_7065 :
    0 < chartCaps7065.C ∧ 2 * chartCaps7065.C < chartCaps7065.J ∧ chartCaps7065.J < chartCaps7065.B := by
  rw [exact_chart_7065]; decide

theorem bct_7065 : chartCaps7065.C ≤ chartCaps7065.B ∧ 2 * chartCaps7065.C ≤ chartCaps7065.J ∧
    chartCaps7065.J ≤ chartCaps7065.B + chartCaps7065.C := by
  obtain ⟨_, hCJ, hJB⟩ := A9_7065
  refine ⟨?_, hCJ.le, ?_⟩ <;> omega

structure ProperCharts7065 (L R : BL 2) where
  count : ℕ
  component : Fin count → Ideal (BL 2)
  distinct : Function.Injective component
  minimal : ∀ i, component i ∈ (ke L R).minimalPrimes
  bY : Fin count → Chart 2
  den_reg : ∀ i, (bY i).denominator ∉ component i
  bands : ∀ i, bHP small7065 (bY i).denominator ∧
    ∀ j, bHP small7065 ((bY i).numerator j)
  recover : ∀ i x, x ∈ chartOpen (component i) (bY i) →
    ∀ j : Fin 3, awb ((bY i).output x) j.val = x j

def ProperCharts7065.image {L R : BL 2} (F : ProperCharts7065 L R) (i : Fin F.count) :=
  (F.bY i).output '' chartOpen (F.component i) (F.bY i)

def ProperCharts7065.ideal {L R : BL 2} (F : ProperCharts7065 L R) (i : Fin F.count) :
    Ideal jo := vanishingIdeal nU (F.image i)

structure FactorCharts7065 (L R : BL 2) where
  count : ℕ
  factor : Fin count → Equation
  bKQ : (∏ i, apQ.initial (factor i)) ∣ L
  charts : ∀ i, ProperCharts7065 (apQ.initial (factor i)) R

private theorem ab6_7065 (L R : BL 2) : ke L R = Ideal.span {L} ⊔ Ideal.span {R} := by
  simp only [ke, ← Ideal.span_union, Set.singleton_union]

private theorem cancel_cut_7065 {L R x : BL 2} (h : IsRelPrime L R)
    (hx : R * x ∈ Ideal.span {L}) : x ∈ Ideal.span {L} :=
  Ideal.mem_span_singleton.mpr (h.dvd_of_dvd_mul_left (Ideal.mem_span_singleton.mp hx))

private theorem bDL_7065 {L R : BL 2} (hrel : IsRelPrime L R) :
    Function.Injective (LinearMap.mulLeft nU (Ideal.Quotient.mk (Ideal.span {L}) R)) := by
  intro x y h
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  change Ideal.Quotient.mk (Ideal.span {L}) R * Ideal.Quotient.mk (Ideal.span {L}) a =
    Ideal.Quotient.mk (Ideal.span {L}) R * Ideal.Quotient.mk (Ideal.span {L}) b at h
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq, ← mul_sub] at h
  exact Ideal.Quotient.eq.mpr (cancel_cut_7065 hrel h)

private theorem sum_affineDegree_ke_le {L R : BL 2} (hL : L ≠ 0) (hrel : IsRelPrime L R) :
    (∑ P ∈ (ke L R).minimalPrimesFinset, affineDegree P) ≤ (L.totalDegree : ℚ) * R.totalDegree := by
  classical
  by_cases hemp : (ke L R).minimalPrimesFinset = ∅
  · rw [hemp, Finset.sum_empty]; positivity
  obtain ⟨P₀, hP₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
  let I : Ideal (BL 2) := Ideal.span {L}
  have hI : I ≠ ⊤ := by
    have hmin := Ideal.mem_minimalPrimesFinset.mp hP₀
    rw [ab6_7065] at hmin
    intro ht
    exact hmin.isPrime.ne_top (top_le_iff.mp (ht ▸ le_sup_left.trans hmin.le))
  have hd := natDegree_affineHilbertPolynomial_span_singleton_add_one hL hI
  rw [Nat.card_fin] at hd
  change (affineHilbertPolynomial I).natDegree + 1 = 3 at hd
  have hdI : (affineHilbertPolynomial I).natDegree = 2 := by omega
  have hpure (P : Ideal (BL 2)) (hP : P ∈ (ke L R).minimalPrimesFinset) :
      (affineHilbertPolynomial P).natDegree = 1 :=
    dOy hL hrel (Ideal.mem_minimalPrimesFinset.mp hP)
  have hsum := principalCut_sum_factorial_mul_leadingCoeff_minimalPrimes_le (bDL_7065 hrel)
    (le_rfl : R.totalDegree ≤ R.totalDegree) (fun P hP => by
      change _ = (affineHilbertPolynomial I).natDegree - 1
      rw [hpure P (by rwa [ab6_7065]), hdI])
  rw [← ab6_7065, mul_assoc] at hsum
  change _ ≤ (R.totalDegree : ℚ) * affineDegree I at hsum
  rw [affineDegree_span_singleton hL, mul_comm] at hsum
  refine le_of_eq_of_le (Finset.sum_congr rfl fun P hP => ?_) hsum
  rw [affineDegree, hpure P hP, hdI]

theorem component_count_7065 {L R : BL 2} (hL : L ≠ 0)
    (hrel : IsRelPrime L R) (F : ProperCharts7065 L R) :
    F.count ≤ L.totalDegree * R.totalDegree := by
  classical
  have hunit (i : Fin F.count) : (1 : ℚ) ≤ affineDegree (F.component i) := by
    obtain ⟨z, hz⟩ := linear_degree_integral _ (dOy hL hrel (F.minimal i))
    have hpos := affineDegree_pos (F.minimal i).isPrime.ne_top
    rw [hz] at hpos ⊢
    exact_mod_cast (Int.add_one_le_of_lt (show 0 < z by exact_mod_cast hpos))
  have hb : (F.count : ℚ) ≤ (L.totalDegree : ℚ) * R.totalDegree := calc
    _ = ∑ _ : Fin F.count, (1 : ℚ) := by simp
    _ ≤ ∑ i, affineDegree (F.component i) := Finset.sum_le_sum fun i _ => hunit i
    _ = ∑ P ∈ Finset.univ.image F.component, affineDegree P :=
      (Finset.sum_image F.distinct.injOn).symm
    _ ≤ ∑ P ∈ (ke L R).minimalPrimesFinset, affineDegree P :=
      Finset.sum_le_sum_of_subset_of_nonneg (by
        intro P hP; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hP
        exact Ideal.mem_minimalPrimesFinset.mpr (F.minimal i)) (fun P _ _ => affineDegree_nonneg P)
    _ ≤ _ := sum_affineDegree_ke_le hL hrel
  exact_mod_cast hb

private def Bt_7065 {P : Ideal (BL 2)} {T : Chart 2} {y : Fin 3 → nU} (hy : y ∈ chartOpen P T) :
    (BL 2 ⧸ P) →ₐ[nU] nU :=
  Ideal.Quotient.liftₐ P (aeval y) fun q hq => hy.1 q hq

private def amk_7065 {P : Ideal (BL 2)} {T : Chart 2} {y : Fin 3 → nU} (hy : y ∈ chartOpen P T) :
    VF P T →ₐ[nU] nU :=
  IsLocalization.Away.liftAlgHom (f := Bt_7065 hy)
    (Ideal.Quotient.mk P T.denominator) (isUnit_iff_ne_zero.mpr hy.2)

private theorem aII_7065 {P : Ideal (BL 2)} {T : Chart 2} {y : Fin 3 → nU} (hy : y ∈ chartOpen P T)
    (q : BL 2) : amk_7065 hy (localize P T q) = eval y q :=
  IsLocalization.Away.lift_eq (g := (Bt_7065 hy).toRingHom)
    (Ideal.Quotient.mk P T.denominator) (isUnit_iff_ne_zero.mpr hy.2) (Ideal.Quotient.mk P q)

private theorem bfV_7065 {P : Ideal (BL 2)} {T : Chart 2} {y : Fin 3 → nU} (hy : y ∈ chartOpen P T)
    (q : jo) : amk_7065 hy (qR P T q) = eval (T.output y) q := by
  have hu := congrArg (amk_7065 hy) (cKm P T)
  rw [map_mul, aII_7065, map_one] at hu
  have hi : amk_7065 hy (aOc P T) = (eval y T.denominator)⁻¹ := by
    rw [← one_div]; exact (eq_div_iff hy.2).mpr ((mul_comm _ _).trans hu)
  have h : (amk_7065 hy).comp (qR P T) = aeval (T.output y) := by
    apply MvPolynomial.algHom_ext; intro i
    change amk_7065 hy (qR P T (MvPolynomial.X i)) = aeval (T.output y) (MvPolynomial.X i)
    rw [qR, aeval_X, map_mul, aII_7065, hi, aeval_X, Chart.output, div_eq_mul_inv]
  exact DFunLike.congr_fun h q

private theorem cMz_7065 {P : Ideal (BL 2)} {T : Chart 2} [P.IsPrime]
    (hD : T.denominator ∉ P) {z : VF P T}
    (hz : ∀ y (hy : y ∈ chartOpen P T), amk_7065 hy z = 0) : z = 0 := by
  obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj (Ideal.Quotient.mk P T.denominator) z
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
  change z * localize P T T.denominator ^ m = localize P T q at ha
  have hq : q ∈ P := by
    have hmul : T.denominator * q ∈ P := by
      rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := nU) P]
      intro y hy; change eval y (T.denominator * q) = 0
      by_cases hyD : eval y T.denominator = 0
      · rw [map_mul, hyD, zero_mul]
      · have hy' : y ∈ chartOpen P T := ⟨hy, hyD⟩
        have he := congrArg (amk_7065 hy') ha
        rw [map_mul, map_pow, aII_7065, aII_7065, hz y hy', zero_mul] at he
        rw [map_mul, ← he, mul_zero]
    exact (‹P.IsPrime›.mem_or_mem hmul).resolve_left hD
  have hq0 : localize P T q = 0 := by
    change algebraMap (BL 2 ⧸ P) (VF P T) (Ideal.Quotient.mk P q) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hq, map_zero]
  rw [hq0] at ha
  exact ((IsLocalization.Away.algebraMap_isUnit (S := VF P T)
    (Ideal.Quotient.mk P T.denominator)).pow m).mul_right_cancel (ha.trans (zero_mul _).symm)

private def KT_7065 (j : ℕ) : jo :=
  ∑ i : Fin k, C ((i.val.choose j : nU) * center ^ (i.val - j)) * MvPolynomial.X i

private theorem dH7_7065 {P : Ideal (BL 2)} {T : Chart 2}
    (hT : ∀ y ∈ chartOpen P T, ∀ j : Fin 3, awb (T.output y) j.val = y j) [P.IsPrime]
    (hD : T.denominator ∉ P) :
    (qR P T).comp (aeval fun j : Fin 3 => KT_7065 j.val) = localize P T := by
  apply MvPolynomial.algHom_ext; intro j
  change qR P T (aeval (fun j : Fin 3 => KT_7065 j.val) (MvPolynomial.X j)) = localize P T (MvPolynomial.X j)
  rw [aeval_X, ← sub_eq_zero]
  apply cMz_7065 hD; intro y hy
  rw [map_sub, bfV_7065 hy, aII_7065 hy]
  have hd2w : eval (T.output y) (KT_7065 j.val) = awb (T.output y) j.val := by simp [KT_7065, awb]
  rw [hd2w, eval_X, hT y hy j, sub_self]

theorem enK_7065 {L R : BL 2} (F : ProperCharts7065 L R) (i : Fin F.count) :
    (F.ideal i).IsPrime ∧
      (affineHilbertPolynomial (F.ideal i)).natDegree =
        (affineHilbertPolynomial (F.component i)).natDegree := by
  let P := F.component i
  let T := F.bY i
  let : P.IsPrime := (F.minimal i).isPrime
  have hD : T.denominator ∉ P := F.den_reg i
  have hne : Ideal.Quotient.mk P T.denominator ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hD
  let : IsDomain (VF P T) := Localization.Away.isDomain hne
  have hreg := (IsRegular.of_ne_zero hne).1
  change (vanishingIdeal nU (T.output '' chartOpen P T)).IsPrime ∧
    (affineHilbertPolynomial (vanishingIdeal nU (T.output '' chartOpen P T))).natDegree =
      (affineHilbertPolynomial P).natDegree
  rw [bHO hD]
  refine ⟨RingHom.ker_isPrime _, le_antisymm ?_ ?_⟩
  · let E := awayPresentationEquiv P T.denominator
    exact (natDegree_affineHilbertPolynomial_le_of_injective
      (E.symm.toAlgHom.comp (Ideal.kerLiftAlg (qR P T)))
      (E.symm.injective.comp (Ideal.kerLiftAlg_injective (qR P T)))).trans
      (natDegree_affineHilbertPolynomial_awayPresentationIdeal_le P T.denominator)
  · exact natDegree_affineHilbertPolynomial_le_of_away_range P T.denominator hreg (qR P T)
      (fun q => ⟨_, DFunLike.congr_fun (dH7_7065 (F.recover i) hD) q⟩) le_rfl

private abbrev kA7065 (m : ℕ) :=
  GS (m * chartCaps7065.B) (m * chartCaps7065.J) (m * chartCaps7065.C)

private theorem band_mul_7065 {m n : ℕ} {p q : BL 2}
    (hp : p ∈ kA7065 m) (hq : q ∈ kA7065 n) : p * q ∈ kA7065 (m + n) := by
  simpa only [kA7065, Nat.add_mul] using bJy hp hq

private theorem one_band_zero_7065 : (1 : BL 2) ∈ kA7065 0 := by
  have hw : weightedTotalDegree Fin.val (1 : BL 2) = 0 := by
    rw [← C_1, weightedTotalDegree_C]
  exact aIz.mpr ⟨totalDegree_one.le, hw.le, (degreeOf_one _).le⟩

private theorem chart_rank_7065 {L R : BL 2} (F : ProperCharts7065 L R)
    (i : Fin F.count) (m : ℕ) :
    affineHilbertFunction (F.ideal i) m ≤ Module.finrank nU (aEl (F.component i) chartCaps7065 m) := by
  let P := F.component i
  let T := F.bY i
  let : P.IsPrime := (F.minimal i).isPrime
  change affineHilbertFunction (vanishingIdeal nU (T.output '' chartOpen P T)) m ≤ _
  rw [bHO (F.den_reg i)]
  let j := IsScalarTower.toAlgHom nU (BL 2 ⧸ P) (VF P T)
  let δ := localize P T T.denominator
  have hδ : IsUnit δ :=
    IsLocalization.Away.algebraMap_isUnit (S := VF P T) (Ideal.Quotient.mk P T.denominator)
  let y (a : Fin k) := localize P T (T.numerator a) * aOc P T
  have hy (a : Fin k) : δ * y a = localize P T (T.numerator a) := by
    change localize P T T.denominator * (localize P T (T.numerator a) * aOc P T) = _
    rw [mul_left_comm _ (localize P T (T.numerator a)), cKm, mul_one]
  let V (n : ℕ) := (aEl P chartCaps7065 n).map j.toLinearMap
  let W (n : ℕ) := (V n).comap (LinearMap.mulLeft nU (δ ^ n))
  have hW (n : ℕ) (z : VF P T) : z ∈ W n ↔ ∃ p ∈ kA7065 n, localize P T p = δ ^ n * z := by
    change δ ^ n * z ∈ V n ↔ _
    simp only [V, aEl, ← Submodule.map_comp, ← AlgHom.comp_toLinearMap,
      Submodule.mem_map, AlgHom.toLinearMap_apply, localize, j]
  have hD : T.denominator ∈ kA7065 1 := by
    rw [kA7065, Nat.one_mul, Nat.one_mul, Nat.one_mul]; exact aIz.mpr (F.bands i).1
  have hN (a : Fin k) : T.numerator a ∈ kA7065 1 := by
    rw [kA7065, Nat.one_mul, Nat.one_mul, Nat.one_mul]; exact aIz.mpr ((F.bands i).2 a)
  have hpow (n : ℕ) : T.denominator ^ n ∈ kA7065 n := by
    induction n with
    | zero => simpa only [pow_zero] using one_band_zero_7065
    | succ n ih => rw [pow_succ]; exact band_mul_7065 ih hD
  have hmono : Monotone W := by
    intro n l hnl z hz
    obtain ⟨p, hp, he⟩ := (hW _ _).mp hz
    refine (hW _ _).mpr ⟨T.denominator ^ (l - n) * p, ?_, ?_⟩
    · simpa only [Nat.sub_add_cancel hnl] using band_mul_7065 (hpow (l - n)) hp
    · rw [map_mul, map_pow, he, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hnl]
  have hmul (a : Fin k) (n : ℕ) (z : VF P T) (hz : z ∈ W n) : y a * z ∈ W (n + 1) := by
    obtain ⟨p, hp, he⟩ := (hW _ _).mp hz
    refine (hW _ _).mpr ⟨p * T.numerator a, band_mul_7065 hp (hN a), ?_⟩
    rw [map_mul, he, ← hy a, pow_succ]; ac_rfl
  have h0 : (1 : VF P T) ∈ W 0 := (hW _ _).mpr ⟨1, one_band_zero_7065, by simp⟩
  let Q := RingHom.ker (qR P T).toRingHom
  let ι : (jo ⧸ Q) →ₐ[nU] VF P T := Ideal.kerLiftAlg (qR P T)
  have hmem (x : quotientDegreeLE Q m) : δ ^ m * ι x.val ∈ V m := by
    obtain ⟨p, hp, he⟩ := mem_quotientDegreeLE.mp x.property
    change ι x.val ∈ W m; rw [← he]; change aeval y p ∈ W m
    simpa only [Nat.one_mul] using aeval_mem_of_forall_mul_mem y hmono h0 hmul hp
  let f : quotientDegreeLE Q m →ₗ[nU] V m :=
    (((LinearMap.mulLeft nU (δ ^ m)).comp ι.toLinearMap).domRestrict
      (quotientDegreeLE Q m)).codRestrict (V m) hmem
  have hf : Function.Injective f := by
    intro x z hxz
    exact Subtype.ext (Ideal.kerLiftAlg_injective (qR P T)
      ((hδ.pow m).mul_left_cancel (congrArg Subtype.val hxz)))
  exact (LinearMap.finrank_le_finrank_of_injective hf).trans (Submodule.finrank_map_le _ _)

private theorem qIWmIFe_7065 {L R : BL 2} (F : ProperCharts7065 L R) :
    ∃ shift : ℕ, ∀ m : ℕ,
      (∑ i, affineHilbertFunction (F.ideal i) m) ≤
        Module.finrank nU (aEl (ke L R) chartCaps7065 (m + shift)) := by
  classical
  obtain ⟨s, hs⟩ := Ideal.exists_separators_of_pairwise_not_le
    (fun i => (F.minimal i).isPrime) (fun i j hij =>
      Ideal.not_le_of_mem_minimalPrimes (F.minimal i) (F.minimal j) (fun h => hij (F.distinct h)))
  let cost (i : Fin F.count) :=
    (s i).totalDegree + (s i).weightedTotalDegree Fin.val + (s i).degreeOf (Fin.last 2)
  let shift := ∑ i, cost i
  obtain ⟨hc, hj, hb⟩ := A9_7065
  have hJ : 0 < chartCaps7065.J := by omega
  have hB : 0 < chartCaps7065.B := by omega
  have hsBand (i : Fin F.count) : s i ∈ kA7065 shift := by
    have hcost : cost i ≤ shift := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    change (s i).totalDegree + (s i).weightedTotalDegree Fin.val +
      (s i).degreeOf (Fin.last 2) ≤ shift at hcost
    exact aIz.mpr
      ⟨(show (s i).totalDegree ≤ shift by omega).trans (Nat.le_mul_of_pos_right _ hB),
       (show (s i).weightedTotalDegree Fin.val ≤ shift by omega).trans (Nat.le_mul_of_pos_right _ hJ),
       (show (s i).degreeOf (Fin.last 2) ≤ shift by omega).trans (Nat.le_mul_of_pos_right _ hc)⟩
  refine ⟨shift, fun m => (Finset.sum_le_sum fun i _ => chart_rank_7065 F i m).trans ?_⟩
  let U (i : Fin F.count) := aEl (F.component i) chartCaps7065 m
  let V := aEl (ke L R) chartCaps7065 (m + shift)
  let q := LinearMap.pi fun i => (Ideal.Quotient.factorₐ nU (F.minimal i).le).toLinearMap
  let f : ((i : Fin F.count) → U i) →ₗ[nU] ((i : Fin F.count) → BL 2 ⧸ F.component i) :=
    LinearMap.pi fun i =>
      (LinearMap.mulLeft nU (Ideal.Quotient.mk (F.component i) (s i))).comp
        ((U i).subtype.comp (LinearMap.proj i))
  have hf : Function.Injective f := by
    intro x y he; funext i
    let : (F.component i).IsPrime := (F.minimal i).isPrime
    have hne : Ideal.Quotient.mk (F.component i) (s i) ≠ 0 :=
      mt Ideal.Quotient.eq_zero_iff_mem.mp (fun h => (hs i i).mp h rfl)
    exact Subtype.ext (mul_left_cancel₀ hne (congrFun he i))
  have hmem (x : (i : Fin F.count) → U i) : f x ∈ V.map q := by
    have hr (i : Fin F.count) : ∃ p ∈ kA7065 m, Ideal.Quotient.mk (F.component i) p = (x i).val :=
      Submodule.mem_map.mp (x i).property
    choose p hp he using hr
    refine Submodule.mem_map.mpr
      ⟨Ideal.Quotient.mk (ke L R) (∑ j, p j * s j),
       Submodule.mem_map.mpr ⟨_, Submodule.sum_mem _ fun j _ => band_mul_7065 (hp j) (hsBand j), rfl⟩, ?_⟩
    funext i
    change Ideal.Quotient.mk (F.component i) (∑ j, p j * s j) =
      Ideal.Quotient.mk (F.component i) (s i) * (x i).val
    rw [map_sum, Finset.sum_eq_single i]
    · rw [map_mul, he, mul_comm]
    · intro j _ hji
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ((F.component i).mul_mem_left _ ((hs j i).mpr hji))
    · simp
  have (i : Fin F.count) : Module.Free nU (U i) := Module.Free.of_divisionRing nU _
  change (∑ i, Module.finrank nU (U i)) ≤ Module.finrank nU V
  rw [← Module.finrank_pi_fintype]
  exact (LinearMap.finrank_le_finrank_of_injective (f := f.codRestrict _ hmem)
    (fun _ _ he => hf (congrArg Subtype.val he))).trans (Submodule.finrank_map_le q V)

theorem image_slope_7065 {L R : BL 2} (hL : L ≠ 0) (hR : R ≠ 0)
    (hrel : IsRelPrime L R) (F : ProperCharts7065 L R)
    (hd : ∀ i, (affineHilbertPolynomial (F.ideal i)).natDegree = 1) :
    (∑ i, affineDegree (F.ideal i)) ≤ mix (jetCaps L) (jetCaps R) chartCaps7065 := by
  obtain ⟨shift, hshift⟩ := qIWmIFe_7065 F
  obtain ⟨hu₁, hu₂, hu₃⟩ := A9_7065
  have hu := (tendsto_add_atTop_nat shift).eventually
    (qTS2oyd.proof L R hL hR hrel chartCaps7065 hu₁ hu₂ hu₃)
  have he : ∀ᶠ m : ℕ in atTop, ∀ i : Fin F.count,
      (affineHilbertPolynomial (F.ideal i)).eval (m : ℚ) =
        (affineHilbertFunction (F.ideal i) m : ℚ) :=
    eventually_all.mpr fun i => eventually_eval_affineHilbertPolynomial (F.ideal i)
  let s := ∑ i, affineDegree (F.ideal i)
  let t := ∑ i, (affineHilbertPolynomial (F.ideal i)).coeff 0
  let M := mix (jetCaps L) (jetCaps R) chartCaps7065
  let B := boxDifference chartCaps7065 (jetCaps L) (jetCaps R) 0
  have hle : ∀ᶠ m : ℕ in atTop, s * (m : ℚ) + t ≤ M * (m : ℚ) + (M * shift + B) := by
    filter_upwards [he, hu] with m hm hq
    have hs : s * (m : ℚ) + t = (∑ i, affineHilbertFunction (F.ideal i) m : ℕ) := by
      rw [Nat.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (linear_eval _ (hd i) _).symm.trans (hm i)
    rw [hs]
    refine ((Nat.cast_le (α := ℚ)).mpr (hshift m)).trans ?_
    rw [boxDifference_linear, Nat.cast_add, mul_add, add_assoc] at hq
    exact hq
  exact cp0 hle

private def sumCaps {ι : Type*} (s : Finset ι) (a : ι → Jn) : Jn :=
  ⟨∑ i ∈ s, (a i).B, ∑ i ∈ s, (a i).J, ∑ i ∈ s, (a i).C⟩

private theorem eOT_7065 {ι : Type*} (s : Finset ι) (p : ι → BL 2)
    (h : (∏ i ∈ s, p i) ≠ 0) : jetCaps (∏ i ∈ s, p i) = sumCaps s (jetCaps ∘ p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [jetCaps, sumCaps]
    rw [← MvPolynomial.C_1, weightedTotalDegree_C]
  | insert i s hi ih =>
    rw [prod_insert hi] at h ⊢
    rw [qTS2oyd.jetCaps_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h),
      ih (right_ne_zero_of_mul h)]
    simp [sumCaps, qTS2oyd.addCaps, hi]

private theorem sum_mix_7065 {ι : Type*} (s : Finset ι) (a : ι → Jn) (b u : Jn) :
    (∑ i ∈ s, mix (a i) b u) = mix (sumCaps s a) b u := by
  simp only [mix, sumCaps, Nat.cast_sum, Finset.sum_mul, Finset.sum_add_distrib]

private theorem caps_mono_7065 {L R : BL 2} (h : L ∣ R) (hR : R ≠ 0) :
    within (jetCaps L) (jetCaps R) := by
  obtain ⟨V, rfl⟩ := h
  rw [qTS2oyd.jetCaps_mul (left_ne_zero_of_mul hR) (right_ne_zero_of_mul hR)]
  exact ⟨Nat.le_add_right .., Nat.le_add_right .., Nat.le_add_right ..⟩

private theorem separant_not_dvd_7065 {F : Equation} {i : Fin 3}
    (hF : F ≠ 0) (hi : 0 < jetDegree F i) (hc : jetDegree F i < ringChar K) :
    ¬ F ∣ separant F i := by
  have hn := separant_ne_zero F i
    (jetDegreeCastsNeZero_of_ringChar (Or.inr hc) _ hi le_rfl)
  have hd := jetDegree_separant_le_sub_one F i
  rintro ⟨S, he⟩
  have hS : S ≠ 0 := fun h => hn (by rw [he, h, mul_zero])
  unfold jetDegree at hd hi
  rw [he, degreeOf_mul_eq hF hS] at hd
  omega

private theorem ahT_injective : Function.Injective apQ.ahT := by
  intro f g h
  have h0 : apQ.ahT f 0 = apQ.ahT g 0 := congrFun h 0
  have hval (q : Polynomial K) : apQ.ahT q 0 = apQ.RG q := by
    have hq := apQ.bHS (MvPolynomial.X (some (0 : Fin 3))) q
    have hi : apQ.initial (MvPolynomial.X (some (0 : Fin 3))) = MvPolynomial.X (0 : Fin 3) := by
      simp [apQ.initial, apQ.dR, initialJetEquation]
    have hs : differentialSpecialization (MvPolynomial.X (some (0 : Fin 3))) q = q := by
      rw [differentialSpecialization, differentialSpecializationHom, MvPolynomial.aeval_X]
      simp [Polynomial.hasseDeriv_zero]
    rw [hi, hs, MvPolynomial.eval_X] at hq
    exact hq
  rw [hval, hval] at h0
  exact apQ.bch h0

def lowFee7065 (s : Source) : ℕ := errors A7065 * R₁ s + gap A7065 * H s ^ 2
def regularFee7065 (s : Source) : ℕ := errors A7065 * (2 * R₂ s) + gap A7065 * s.B
def commonFee7065 (a : Jn) : ℕ :=
  lowFee7065 (tariffShape a) + if a.C = 0 then 0 else regularFee7065 (tariffShape a)
def offCommonFee7065 (a : Jn) : ℕ :=
  errors A7065 * properDegree7065 a + gap A7065 * componentCap7065 a

def topShape7065 : Source := tariffShape ⟨1141, 371, 0⟩
def nonregularLadderFee7065 : ℕ :=
  lowFee7065 topShape7065 +
    errors A7065 * tW smallCaps7065 ⟨1140, 369, 168⟩ chartCaps7065 +
    gap A7065 * (1141 * 1140) +
    gap A7065 * (1141 * 1140 * 1140)

theorem nonregularLadderFee7065_eq : nonregularLadderFee7065 = 4263885177757456805 := by
  unfold nonregularLadderFee7065 lowFee7065 topShape7065
  rw [exact_chart_7065]
  decide +kernel

private theorem add_tail_7065 (h : ℕ) : h + h * (h - 1) = h ^ 2 := by
  cases h with
  | zero => rfl
  | succ h => rw [Nat.succ_sub_one]; ring

private theorem first_order_7065 {s : Source} (hs : Rz s) {w : Node → K} {T : Finset (Polynomial K)}
    (ht : (T : Set (Polynomial K)) ⊆ close A7065 w) {Q : DifferentialPolynomial K 1}
    (hq : bRZ s Q) (hroot : ∀ f ∈ T, differentialSpecialization Q f = 0) :
    gap A7065 * T.card ≤ lowFee7065 s := by
  classical
  let U := T.filter (ae8 Q)
  let V := T.filter fun f => ¬ ae8 Q f
  obtain ⟨F, hF, hcov⟩ := byX.proof s hs Q hq
  have hcap := cOg (T := U) (fun _ hf => ht (mem_filter.mp hf).1) agreement_ok_7065 (Or.inl rfl)
    F (cxe.proof s hs F hF) (fun f hf => hcov f (ht (mem_filter.mp hf).1).1 (mem_filter.mp hf).2)
  have hU : gap A7065 * U.card ≤ errors A7065 * R₁ s + gap A7065 * F.count := by
    have hcast : gap A7065 * U.card ≤ errors A7065 * (1 * R₁ s) + gap A7065 * F.count := by
      exact_mod_cast hcap
    simpa only [one_mul] using hcast
  obtain ⟨G, hG, hd, htail⟩ := cxf.proof s hs Q hq
  have hV : V.card ≤ H s * (H s - 1) := by
    apply (Polynomial.card_le_degree_of_subset_roots (p := G) ?_).trans hd
    intro f hf
    obtain ⟨hfT, hsing⟩ := mem_filter.mp (show f ∈ V from hf)
    exact (Polynomial.mem_roots hG).mpr (htail f (ht hfT).1 (hroot f hfT) hsing)
  have hsizes : U.card + V.card = T.card := card_filter_add_card_filter_not ..
  calc
    gap A7065 * T.card = gap A7065 * U.card + gap A7065 * V.card := by rw [← Nat.mul_add, hsizes]
    _ ≤ (errors A7065 * R₁ s + gap A7065 * H s) + gap A7065 * (H s * (H s - 1)) :=
      Nat.add_le_add (hU.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hF.count) _))
        (Nat.mul_le_mul_left _ hV)
    _ = lowFee7065 s := by rw [lowFee7065, add_assoc, ← Nat.mul_add, add_tail_7065]

theorem nonregular_count_7065 {s : Source} (hs : Rz s) {w : Node → K} {T : Finset (Polynomial K)}
    (ht : (T : Set (Polynomial K)) ⊆ close A7065 w) {Q : Equation}
    (hq : ato s Q) (hroot : ∀ f ∈ T, differentialSpecialization Q f = 0 ∧ ¬ ae8 Q f) :
    gap A7065 * T.card ≤ lowFee7065 s := by
  obtain ⟨Q₁, hQ₁, hᵣ⟩ := a9N.proof s hs Q hq
  exact first_order_7065 hs ht hQ₁ (fun f hf => hᵣ f (ht hf).1 (hroot f hf).1 (hroot f hf).2)

theorem no_regular_of_zero_top_7065 {Q : Equation} (hQ : Q ≠ 0) (hz : (caps Q).C = 0)
    (f : Polynomial K) : ¬ ae8 Q f := by
  rintro ⟨G, _, hd, _, hs⟩
  have htop := weightedTotalDegree_le_of_dvd (Pi.single (some (Fin.last 2)) 1) hd hQ
  rw [weightedTotalDegree_piSingle, weightedTotalDegree_piSingle] at htop
  change Q.degreeOf (some (Fin.last 2)) = 0 at hz
  rw [hz] at htop
  change differentialSpecialization (pderiv (some (Fin.last 2)) G) f ≠ 0 at hs
  rw [pderiv_eq_zero_of_degreeOf_eq_zero (Nat.eq_zero_of_le_zero htop)] at hs
  exact hs (map_zero (differentialSpecializationHom f))

private theorem totalDegree_eq_weightedTotalDegree_one {σ R : Type*} [CommSemiring R]
    (p : MvPolynomial σ R) : p.totalDegree = p.weightedTotalDegree (1 : σ → ℕ) := by
  unfold MvPolynomial.totalDegree MvPolynomial.weightedTotalDegree
  simp [Finsupp.weight_apply, Finsupp.sum]

private theorem ato_jetDerivative_small {G : Equation} (hG : ato small7065 G) {r : ℕ}
    (hr : r ≤ jetDegree G (Fin.last 2)) : ato small7065 (jetDerivative G (Fin.last 2) r) := by
  have hchar : ringChar K = p := ringChar.eq K p
  have hlt : jetDegree G (Fin.last 2) < ringChar K := by
    rw [hchar]
    exact hG.2.2.2.trans_lt (by decide)
  have hne : jetDerivative G (Fin.last 2) r ≠ 0 := by
    by_cases hr0 : r = 0
    · subst hr0; simpa using hG.1
    · exact jetDerivative_ne_zero hG.1 (Fin.last 2) hr
        (fun m hm hle => jetDegreeCastsNeZero_of_ringChar (Or.inr hlt) m hm hle)
  have hband := P5_8_3.derivative_band (s := smallCaps7065) (P5_8_3.mem_nativeBand.mpr hG.2) (Fin.last 2) r
  exact ⟨hne, P5_8_3.mem_nativeBand.mp hband⟩

private theorem T4_eq_initial_separant (G : Equation) :
    apQ.T4 G = apQ.initial (separant G (Fin.last 2)) := by
  rw [apQ.T4, initialJetSeparant, apQ.initial, apQ.dR, apQ.dR, map_separant]; rfl

private theorem T4_jetCaps_le {G : Equation} (hG : ato small7065 G) :
    within (jetCaps (apQ.T4 G)) ⟨1140, 369, 168⟩ := by
  have hB : (apQ.T4 G).totalDegree ≤ 1140 := by
    rw [T4_eq_initial_separant, totalDegree_eq_weightedTotalDegree_one]
    have h1 := apQ.b6k (1 : Fin 3 → ℕ) (separant G (Fin.last 2))
    have hg : (fun j : Option (Fin 3) => j.elim 0 (1 : Fin 3 → ℕ)) = jetDegreeWeight := by
      funext j; cases j <;> rfl
    rw [hg] at h1
    rw [h1]
    exact (separant_total_le G (Fin.last 2)).trans (Nat.sub_le_sub_right hG.2.1 1)
  have hJ : (apQ.T4 G).weightedTotalDegree Fin.val ≤ 369 := by
    have hsep : (apQ.T4 G).weightedTotalDegree Fin.val ≤ small7065.J - 2 := by
      rw [apQ.T4]
      have h1 := amZ.b6g 0 1 center (apQ.dR G)
      have hf3 : amZ.U6 0 1 (2 + 1) = Fin.val := by funext i; simp [amZ.U6]
      have hbd : amZ.kO 0 1 3 = i4.indexWeight := by funext i; cases i <;> simp [amZ.kO, i4.indexWeight]
      have hdR : (apQ.dR G).weightedTotalDegree i4.indexWeight = G.weightedTotalDegree i4.indexWeight := by
        unfold apQ.dR; unfold weightedTotalDegree
        rw [MvPolynomial.support_map_of_injective G embed.injective]
      rw [hf3, hbd, hdR] at h1
      exact h1.trans (Nat.sub_le_sub_right hG.2.2.1 2)
    exact hsep
  have hC : (apQ.T4 G).degreeOf (Fin.last 2) ≤ 168 := by
    rw [T4_eq_initial_separant]
    have h1 := apQ.b6k (Pi.single (Fin.last 2) 1) (separant G (Fin.last 2))
    have hg : (fun j : Option (Fin 3) => j.elim 0 (Pi.single (Fin.last 2) (1 : ℕ))) =
        Pi.single (some (Fin.last 2)) (1 : ℕ) := by
      funext j; cases j <;> simp [Pi.single_apply]
    rw [hg, weightedTotalDegree_piSingle, weightedTotalDegree_piSingle] at h1
    rw [h1]
    exact (jetDegree_separant_le_sub_one G (Fin.last 2)).trans (Nat.sub_le_sub_right hG.2.2.2 1)
  exact ⟨hB, hJ, hC⟩

private theorem dvd_prod_mul_left {R : Type*} [CommRing R] {S₀ S₁ : Finset R} {g : R → R} {G : R}
    (h : G ∈ S₀) : G ∣ (∏ x ∈ S₀, x) * (∏ x ∈ S₁, g x) :=
  dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun x => x) h) _

private theorem dvd_prod_mul_right {R : Type*} [CommRing R] {S₀ S₁ : Finset R} {g : R → R} {G : R}
    (h : G ∈ S₁) : g G ∣ (∏ x ∈ S₀, x) * (∏ x ∈ S₁, g x) :=
  dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem g h) _

/-- **Breakthrough Derivative-Ladder Nonregular Theorem (`nonregular_ladder_7065`)**:
Bounds ALL nonregular roots `f ∈ close 178808 w` of any `Q` with `ato small7065 Q` by
`nonregularLadderFee7065 = 4263885177757456805` (`89.32 T`, cutting `20,012.5 T` by `224x`)! -/
theorem nonregular_ladder_7065 {w : Node → K} {T : Finset (Polynomial K)}
    (ht : (T : Set (Polynomial K)) ⊆ close A7065 w)
    {Q : Equation} (hQ : ato small7065 Q)
    (hroot : ∀ f ∈ T, differentialSpecialization Q f = 0 ∧ ¬ ae8 Q f) :
    gap A7065 * T.card ≤ nonregularLadderFee7065 := by
  classical
  let _ : StrongNormalizationMonoid Equation := UniqueFactorizationMonoid.strongNormalizationMonoid
  let S := (normalizedFactors Q).toFinset
  let S₀ := S.filter fun G => jetDegree G (Fin.last 2) = 0
  let S₁ := S.filter fun G => 0 < jetDegree G (Fin.last 2)
  have hG_dvd (G : Equation) (hG : G ∈ S) : G ∣ Q :=
    dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hG)
  have hG_irred (G : Equation) (hG : G ∈ S) : Irreducible G :=
    irreducible_of_normalized_factor G (Multiset.mem_toFinset.mp hG)
  have hG_ato (G : Equation) (hG : G ∈ S) : ato small7065 G := apQ.eHq hQ (hG_dvd G hG)
  have hprodS_dvd : (∏ G ∈ S, G) ∣ Q :=
    (Multiset.toFinset_prod_dvd_prod _).trans (prod_normalizedFactors hQ.1).dvd
  have hS_disj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_filter]; intro _ _ h0 h1; omega
  have hS_union : S₀ ∪ S₁ = S := by
    ext G; simp only [S₀, S₁, mem_union, mem_filter]; constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; by_cases hz : jetDegree G (Fin.last 2) = 0
      · exact Or.inl ⟨h, hz⟩
      · exact Or.inr ⟨h, Nat.pos_of_ne_zero hz⟩
  -- Piece A: `Q_top = (∏ G ∈ S₀, G) * (∏ G ∈ S₁, derivativeDescent G 2)` has `C = 0`
  let Qtop : Equation := (∏ G ∈ S₀, G) * (∏ G ∈ S₁, derivativeDescent G (Fin.last 2))
  have hdesc_ato (G : Equation) (hG : G ∈ S₁) : ato small7065 (derivativeDescent G (Fin.last 2)) :=
    ato_jetDerivative_small (hG_ato G (mem_filter.mp hG).1) le_rfl
  have hQtop_ne : Qtop ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun G hG => (hG_ato G (mem_filter.mp hG).1).1)
      (Finset.prod_ne_zero_iff.mpr fun G hG => (hdesc_ato G hG).1)
  have hQtop_C0 : (caps Qtop).C = 0 := by
    have hd_prod : ∀ {U : Finset Equation} (g : Equation → Equation),
        (∀ G ∈ U, (g G).degreeOf (some (Fin.last 2)) = 0) →
        (∏ G ∈ U, g G).degreeOf (some (Fin.last 2)) = 0 := by
      intro U g hg
      induction U using Finset.induction_on with
      | empty => simp
      | insert a U ha ih =>
        rw [Finset.prod_insert ha]
        have hle := MvPolynomial.degreeOf_mul_le (some (Fin.last 2)) (g a) (∏ G ∈ U, g G)
        rw [hg a (mem_insert_self _ _), ih (fun x hx => hg x (mem_insert_of_mem hx))] at hle
        omega
    have h0 : (∏ G ∈ S₀, G).degreeOf (some (Fin.last 2)) = 0 :=
      hd_prod (U := S₀) id fun G hG => (mem_filter.mp hG).2
    have h1 : (∏ G ∈ S₁, derivativeDescent G (Fin.last 2)).degreeOf (some (Fin.last 2)) = 0 :=
      hd_prod (U := S₁) (fun G => derivativeDescent G (Fin.last 2)) fun G _ =>
        jetDegree_derivativeDescent_eq_zero G (Fin.last 2)
    have hmul := MvPolynomial.degreeOf_mul_le (some (Fin.last 2)) (∏ G ∈ S₀, G)
      (∏ G ∈ S₁, derivativeDescent G (Fin.last 2))
    rw [h0, h1, add_zero] at hmul
    change Qtop.degreeOf (some (Fin.last 2)) = 0
    unfold Qtop; omega
  have hQtop_wt (v : JetVariable 2 → ℕ)
      (hdec : ∀ G ∈ S₁, (derivativeDescent G (Fin.last 2)).weightedTotalDegree v ≤ G.weightedTotalDegree v) :
      Qtop.weightedTotalDegree v ≤ Q.weightedTotalDegree v := by
    have wt_prod_le : ∀ (U : Finset Equation) (g : Equation → Equation),
        (∏ G ∈ U, g G).weightedTotalDegree v ≤ ∑ G ∈ U, (g G).weightedTotalDegree v := by
      intro U g
      induction U using Finset.induction_on with
      | empty =>
        rw [Finset.prod_empty, Finset.sum_empty, ← MvPolynomial.C_1, MvPolynomial.weightedTotalDegree_C]
      | insert a U ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        exact (weightedTotalDegree_mul_le v (g a) _).trans (Nat.add_le_add_left ih _)
    have h1 := weightedTotalDegree_mul_le v (∏ G ∈ S₀, G) (∏ G ∈ S₁, derivativeDescent G (Fin.last 2))
    have h2 : (∏ G ∈ S₀, G).weightedTotalDegree v ≤ ∑ G ∈ S₀, G.weightedTotalDegree v :=
      wt_prod_le S₀ id
    have h3 : (∏ G ∈ S₁, derivativeDescent G (Fin.last 2)).weightedTotalDegree v ≤
        ∑ G ∈ S₁, G.weightedTotalDegree v :=
      (wt_prod_le S₁ _).trans (Finset.sum_le_sum hdec)
    have h4 : (∑ G ∈ S₀, G.weightedTotalDegree v) + (∑ G ∈ S₁, G.weightedTotalDegree v) =
        ∑ G ∈ S, G.weightedTotalDegree v := by
      rw [← Finset.sum_union hS_disj, hS_union]
    have h5 := sum_weightedTotalDegree_le_of_prod_dvd v S id hQ.1 hprodS_dvd
    dsimp only [id] at h5
    change ((∏ G ∈ S₀, G) * ∏ G ∈ S₁, derivativeDescent G (Fin.last 2)).weightedTotalDegree v ≤
      Q.weightedTotalDegree v
    omega
  have hQtop_ato : ato topShape7065 Qtop := by
    refine ⟨hQtop_ne, ?_, ?_, ?_⟩
    · exact (hQtop_wt jetDegreeWeight fun G _ =>
        (jetTotalDegree_jetDerivative_le_sub G (Fin.last 2) _).trans (Nat.sub_le _ _)).trans
        (hQ.2.1.trans (by decide))
    · exact (hQtop_wt indexWeight fun G hG => by
        have hb := P5_8_3.derivative_band (s := caps G) (P5_8_3.mem_nativeBand.mpr ⟨le_rfl, le_rfl, le_rfl⟩)
          (Fin.last 2) (jetDegree G (Fin.last 2))
        exact (P5_8_3.mem_nativeBand.mp hb).2.1).trans (hQ.2.2.1.trans (by decide))
    · change (caps Qtop).C ≤ topShape7065.C; rw [hQtop_C0]; decide
  have htop_shape : Rz topShape7065 := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
    · intro j hj; simp [topShape7065, tariffShape] at hj
    · intro j hj _; simp [topShape7065, tariffShape] at hj
  let T_top := T.filter fun f => differentialSpecialization Qtop f = 0
  let T_rest := T.filter fun f => differentialSpecialization Qtop f ≠ 0
  have hT_top : gap A7065 * T_top.card ≤ lowFee7065 topShape7065 :=
    nonregular_count_7065 htop_shape (fun _ hf => ht (mem_filter.mp hf).1) hQtop_ato
      (fun f hf => ⟨(mem_filter.mp hf).2, no_regular_of_zero_top_7065 hQtop_ne hQtop_C0 f⟩)
  -- Piece B + Piece C: for every `G ∈ S₁`, construct `ProperCharts7065 (initial G) (T4 G)` via derivative ladder
  have hG_rel (G : Equation) (hG : G ∈ S₁) : IsRelPrime (apQ.initial G) (apQ.T4 G) := by
    rw [T4_eq_initial_separant]
    have hGmem := (mem_filter.mp hG).1
    have hpos := (mem_filter.mp hG).2
    have hchar : ringChar K = p := ringChar.eq K p
    have hlt : jetDegree G (Fin.last 2) < ringChar K := by
      rw [hchar]; exact (hG_ato G hGmem).2.2.2.trans_lt (by decide)
    exact q0KdFsb.proof G (separant G (Fin.last 2))
      ((hG_irred G hGmem).isRelPrime_iff_not_dvd.mpr
        (separant_not_dvd_7065 (hG_ato G hGmem).1 hpos hlt))
  -- For each `G ∈ S₁` and each minimal prime `P ∈ (ke (initial G) (T4 G)).minimalPrimesFinset`,
  -- pick the maximum ladder step `r_P ∈ [1, jetDegree G 2]` with `initial (jetDerivative G 2 r_P) ∈ P`.
  let ladderSet (G : Equation) (P : Ideal (BL 2)) : Finset ℕ :=
    (Finset.Icc 1 (jetDegree G (Fin.last 2))).filter fun r =>
      apQ.initial (jetDerivative G (Fin.last 2) r) ∈ P
  have hladder_one (G : Equation) (hG : G ∈ S₁) (P : Ideal (BL 2))
      (hP : P ∈ (ke (apQ.initial G) (apQ.T4 G)).minimalPrimes) : 1 ∈ ladderSet G P := by
    refine mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, (mem_filter.mp hG).2⟩, ?_⟩
    rw [jetDerivative_one, ← T4_eq_initial_separant]
    exact hP.le (Ideal.subset_span (by simp))
  let ladderStep (G : Equation) (P : Ideal (BL 2)) : ℕ :=
    if h : (ladderSet G P).Nonempty then (ladderSet G P).max' h else 1
  let H_of (G : Equation) (P : Ideal (BL 2)) : Equation :=
    jetDerivative G (Fin.last 2) (ladderStep G P)
  have hstep_prop (G : Equation) (hG : G ∈ S₁) (P : Ideal (BL 2))
      (hP : P ∈ (ke (apQ.initial G) (apQ.T4 G)).minimalPrimes) :
      1 ≤ ladderStep G P ∧ ladderStep G P ≤ jetDegree G (Fin.last 2) ∧
      apQ.initial (H_of G P) ∈ P ∧
      (ladderStep G P < jetDegree G (Fin.last 2) → apQ.T4 (H_of G P) ∉ P) := by
    have hne : (ladderSet G P).Nonempty := ⟨1, hladder_one G hG P hP⟩
    have hmem := Finset.max'_mem (ladderSet G P) hne
    have heq : ladderStep G P = (ladderSet G P).max' hne := by
      simp only [ladderStep, hne, ↓reduceDIte]
    rw [heq]
    obtain ⟨hIcc, hin⟩ := mem_filter.mp hmem
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hIcc
    refine ⟨h1, h2, by simpa only [H_of, heq] using hin, fun hlt hT4 => ?_⟩
    have hsucc : (ladderSet G P).max' hne + 1 ∈ ladderSet G P := by
      refine mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [jetDerivative_succ, ← T4_eq_initial_separant]
      simpa only [H_of, heq] using hT4
    have hle := Finset.le_max' (ladderSet G P) _ hsucc
    omega
  -- Build ProperCharts7065 for each `G ∈ S₁`
  let activePrimes (G : Equation) : Finset (Ideal (BL 2)) :=
    (ke (apQ.initial G) (apQ.T4 G)).minimalPrimesFinset.filter fun P =>
      ladderStep G P < jetDegree G (Fin.last 2)
  let eG (G : Equation) : Fin (activePrimes G).card ≃ ↥(activePrimes G) :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (activePrimes G))).symm
  let buildF (G : Equation) (hG : G ∈ S₁) : ProperCharts7065 (apQ.initial G) (apQ.T4 G) :=
    {
      count := (activePrimes G).card
      component := fun i => (eG G i).val
      distinct := Subtype.val_injective.comp (eG G).injective
      minimal := fun i => Ideal.mem_minimalPrimesFinset.mp (mem_filter.mp (eG G i).property).1
      bY := fun i => apQ.bY (H_of G (eG G i).val) (apQ.initial (H_of G (eG G i).val))
      den_reg := fun i h => by
        have hmin := Ideal.mem_minimalPrimesFinset.mp (mem_filter.mp (eG G i).property).1
        have hlt := (mem_filter.mp (eG G i).property).2
        have hnot := (hstep_prop G hG (eG G i).val hmin).2.2.2 hlt
        exact hnot (hmin.isPrime.mem_of_pow_mem t h)
      bands := fun i => by
        simp only [apQ.bY]
        have hmin := Ideal.mem_minimalPrimesFinset.mp (mem_filter.mp (eG G i).property).1
        have hle := (hstep_prop G hG (eG G i).val hmin).2.1
        have hH : ato small7065 (H_of G (eG G i).val) :=
          ato_jetDerivative_small (hG_ato G (mem_filter.mp hG).1) hle
        exact ⟨apQ.b0p hH, fun j => apQ.eFC (G := H_of G (eG G i).val) small7065_shape hH
          (cxb.proof small7065 small7065_shape (H_of G (eG G i).val) hH) j⟩
      recover := fun i x hx j => apQ.a2o _ _ x (fun hz => hx.2 (by
        change MvPolynomial.eval x (apQ.T4 (H_of G (eG G i).val) ^ t) = 0
        rw [map_pow, hz, zero_pow (by decide : t ≠ 0)])) j
    }
  -- Partition `T_rest` into smooth (`T_sm`) and singular (`T_sg`)
  let isSmooth (f : Polynomial K) : Prop :=
    ∃ (G : Equation) (hG : G ∈ S₁) (i : Fin (buildF G hG).count), Gp f ∈ (buildF G hG).image i
  let T_sm := T_rest.filter isSmooth
  let T_sg := T_rest.filter fun f => ¬ isSmooth f
  -- Every `f ∈ T_sg` hits a 0D singular cut `P ⊔ ⟨T4 (H_of G P)⟩` for some `G ∈ S₁`, `P ∈ activePrimes G`
  have hsg_cover (f : Polynomial K) (hf : f ∈ T_sg) :
      ∃ (G : Equation) (_ : G ∈ S₁) (P : Ideal (BL 2)),
        P ∈ activePrimes G ∧ apQ.ahT f ∈ zeroLocus nU (P ⊔ Ideal.span {apQ.T4 (H_of G P)}) := by
    obtain ⟨hfR, hnsm⟩ := mem_filter.mp hf
    obtain ⟨hfT, hQtop_nz⟩ := mem_filter.mp hfR
    obtain ⟨hQroot, hQnonreg⟩ := hroot f hfT
    -- Find irreducible factor `G ∈ S` with `oZ G f = 0`
    have hfac : ∃ G ∈ S, differentialSpecialization G f = 0 := by
      obtain ⟨u, hu⟩ := prod_normalizedFactors hQ.1
      have hmap := congrArg (differentialSpecializationHom f) hu
      rw [map_mul, show differentialSpecializationHom f Q = 0 from hQroot] at hmap
      have hu_ne : differentialSpecializationHom f (u : Equation) ≠ 0 :=
        (u.isUnit.map (differentialSpecializationHom f)).ne_zero
      have hprod0 : differentialSpecializationHom f (normalizedFactors Q).prod = 0 :=
        (mul_eq_zero.mp hmap).resolve_right hu_ne
      rw [map_multiset_prod, Multiset.prod_eq_zero_iff] at hprod0
      obtain ⟨G, hGmem, hG0⟩ := Multiset.mem_map.mp hprod0
      exact ⟨G, Multiset.mem_toFinset.mpr hGmem, hG0⟩
    obtain ⟨G, hGS, hGroot⟩ := hfac
    have hGsep : differentialSpecialization (separant G (Fin.last 2)) f = 0 := by
      by_contra hsep
      exact hQnonreg ⟨G, hG_irred G hGS, hG_dvd G hGS, hGroot, hsep⟩
    have hGS1 : G ∈ S₁ := by
      refine mem_filter.mpr ⟨hGS, ?_⟩
      by_contra h0
      have hGS0 : G ∈ S₀ := mem_filter.mpr ⟨hGS, by omega⟩
      have hdvd_top : G ∣ Qtop := dvd_prod_mul_left hGS0
      have h0' := map_dvd (differentialSpecializationHom f) hdvd_top
      rw [show differentialSpecializationHom f G = 0 from hGroot, zero_dvd_iff] at h0'
      exact hQtop_nz h0'
    let ev := MvPolynomial.eval (apQ.ahT f)
    have hcut : ke (apQ.initial G) (apQ.T4 G) ≤ RingHom.ker ev := by
      simp only [ke, Ideal.span_insert, sup_le_iff, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      exact ⟨by rw [apQ.bHS, hGroot, map_zero], by rw [apQ.eom, hGsep, map_zero]⟩
    let : (RingHom.ker ev).IsPrime := RingHom.ker_isPrime ev
    obtain ⟨P, hPmin, hPker⟩ := Ideal.exists_minimalPrimes_le hcut
    obtain ⟨h1, h2, hHinP, _⟩ := hstep_prop G hGS1 P hPmin
    have hlt : ladderStep G P < jetDegree G (Fin.last 2) := by
      by_contra hge
      have heq : ladderStep G P = jetDegree G (Fin.last 2) := by omega
      have hdesc_in : apQ.initial (derivativeDescent G (Fin.last 2)) ∈ P := by
        simpa only [H_of, heq, derivativeDescent] using hHinP
      have hdesc0 : differentialSpecialization (derivativeDescent G (Fin.last 2)) f = 0 := by
        have h0 : ev (apQ.initial (derivativeDescent G (Fin.last 2))) = 0 := hPker hdesc_in
        rw [apQ.bHS] at h0
        exact apQ.bch (h0.trans (map_zero _).symm)
      have hdvd_top : derivativeDescent G (Fin.last 2) ∣ Qtop :=
        dvd_prod_mul_right (g := fun x => derivativeDescent x (Fin.last 2)) hGS1
      have h0' := map_dvd (differentialSpecializationHom f) hdvd_top
      rw [show differentialSpecializationHom f (derivativeDescent G (Fin.last 2)) = 0 from hdesc0,
        zero_dvd_iff] at h0'
      exact hQtop_nz h0'
    have hPact : P ∈ activePrimes G :=
      mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hPmin, hlt⟩
    refine ⟨G, hGS1, P, hPact, ?_⟩
    rw [mem_zeroLocus_sup_span_singleton_iff]
    refine ⟨fun q hq => hPker hq, ?_⟩
    by_contra hT4_nz
    -- Otherwise `f` is smooth, contradicting `hnsm`!
    let i : Fin (activePrimes G).card := (eG G).symm ⟨P, hPact⟩
    have hiP : (eG G i).val = P := congrArg Subtype.val ((eG G).apply_symm_apply ⟨P, hPact⟩)
    have hHroot : differentialSpecialization (H_of G P) f = 0 := by
      have h0 : ev (apQ.initial (H_of G P)) = 0 := hPker hHinP
      rw [apQ.bHS] at h0
      exact apQ.bch (h0.trans (map_zero _).symm)
    apply hnsm
    refine ⟨G, hGS1, i, apQ.ahT f, ?_, ?_⟩
    · change apQ.ahT f ∈ chartOpen (eG G i).val (apQ.bY (H_of G (eG G i).val) (apQ.initial (H_of G (eG G i).val)))
      rw [hiP]
      exact ⟨fun q hq => hPker hq, by change ev (apQ.T4 (H_of G P) ^ t) ≠ 0; rw [map_pow]; exact pow_ne_zero _ hT4_nz⟩
    · change (apQ.bY (H_of G (eG G i).val) (apQ.initial (H_of G (eG G i).val))).output (apQ.ahT f) = Gp f
      rw [hiP]
      exact apQ.dIj (H_of G P) (apQ.initial (H_of G P)) f (ht hfT).1 hHroot hT4_nz
  -- Bound Piece B (`T_sm`) via `image_slope_7065` + `component_count_7065`
  have hS1_dvd : (∏ G ∈ S₁, apQ.initial G) ∣ apQ.initial Q := by
    have h1 : (∏ G ∈ S₁, G) ∣ Q :=
      (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)).trans hprodS_dvd
    have h2 := map_dvd cxa.cVd h1
    rw [map_prod] at h2
    exact h2
  have hsum_init : within (sumCaps S₁ (jetCaps ∘ apQ.initial)) smallCaps7065 := by
    have hprod_ne : (∏ G ∈ S₁, apQ.initial G) ≠ 0 :=
      ne_zero_of_dvd_ne_zero (apQ.b6j hQ.1) hS1_dvd
    rw [← eOT_7065 S₁ apQ.initial hprod_ne]
    have hm := caps_mono_7065 hS1_dvd (apQ.b6j hQ.1)
    have hQcaps : within (jetCaps (apQ.initial Q)) smallCaps7065 := by
      have hB := apQ.b6k (1 : Fin 3 → ℕ) Q
      have hg : (fun j : Option (Fin 3) => j.elim 0 (1 : Fin 3 → ℕ)) = jetDegreeWeight := by
        funext j; cases j <;> rfl
      have hJ := apQ.b6k Fin.val Q
      have hC := apQ.b6k (Pi.single (Fin.last 2) 1) Q
      have hgC : (fun j : Option (Fin 3) => j.elim 0 (Pi.single (Fin.last 2) (1 : ℕ))) =
          Pi.single (some (Fin.last 2)) (1 : ℕ) := by
        funext j; cases j <;> simp [Pi.single_apply]
      rw [hg] at hB; rw [hgC, weightedTotalDegree_piSingle, weightedTotalDegree_piSingle] at hC
      refine ⟨?_, ?_, ?_⟩
      · rw [jetCaps, totalDegree_eq_weightedTotalDegree_one, hB]; exact hQ.2.1
      · change (apQ.initial Q).weightedTotalDegree Fin.val ≤ _; rw [hJ]; exact hQ.2.2.1
      · change (apQ.initial Q).degreeOf (Fin.last 2) ≤ _; rw [hC]; exact hQ.2.2.2
    exact ⟨hm.1.trans hQcaps.1, hm.2.1.trans hQcaps.2.1, hm.2.2.trans hQcaps.2.2⟩
  let I_sm := Σ G : ↥S₁, Fin (buildF G.1 G.2).count
  let C_sm (idx : I_sm) := (buildF idx.1.1 idx.1.2).ideal idx.2
  have hdim_sm (idx : I_sm) : (affineHilbertPolynomial (C_sm idx)).natDegree = 1 :=
    (enK_7065 (buildF idx.1.1 idx.1.2) idx.2).2.trans
      (dOy (apQ.b6j (hG_ato idx.1.1 (mem_filter.mp idx.1.2).1).1) (hG_rel idx.1.1 idx.1.2)
        ((buildF idx.1.1 idx.1.2).minimal idx.2))
  have hcount_sm : Fintype.card I_sm ≤ 1141 * 1140 := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    calc _ ≤ ∑ G : ↥S₁, (apQ.initial G.1).totalDegree * (apQ.T4 G.1).totalDegree :=
          Finset.sum_le_sum fun G _ => component_count_7065
            (apQ.b6j (hG_ato G.1 (mem_filter.mp G.2).1).1) (hG_rel G.1 G.2) (buildF G.1 G.2)
      _ ≤ ∑ G : ↥S₁, (apQ.initial G.1).totalDegree * 1140 :=
          Finset.sum_le_sum fun G _ => Nat.mul_le_mul_left _
            (T4_jetCaps_le (hG_ato G.1 (mem_filter.mp G.2).1)).1
      _ = (∑ G ∈ S₁, (apQ.initial G).totalDegree) * 1140 := by
          rw [← Finset.sum_mul, Finset.sum_coe_sort S₁ (fun G => (apQ.initial G).totalDegree)]
      _ ≤ 1141 * 1140 := Nat.mul_le_mul_right _ hsum_init.1
  have hT_sm : gap A7065 * T_sm.card ≤
      errors A7065 * tW smallCaps7065 ⟨1140, 369, 168⟩ chartCaps7065 +
      gap A7065 * (1141 * 1140) := by
    have hdeg_sm : (∑ idx : I_sm, affineDegree (C_sm idx)) ≤
        (tW smallCaps7065 ⟨1140, 369, 168⟩ chartCaps7065 : ℚ) := by
      obtain ⟨_, hc, hj⟩ := A9_7065
      have hcap2_ok : (168 : ℕ) ≤ 1140 ∧ 2 * (168 : ℕ) ≤ 369 ∧
          (369 : ℕ) ≤ 1140 + 168 := by decide
      have hcap1_ok : smallCaps7065.C ≤ smallCaps7065.B ∧ 2 * smallCaps7065.C ≤ smallCaps7065.J ∧
          smallCaps7065.J ≤ smallCaps7065.B + smallCaps7065.C := by decide
      have hsum : (∑ idx : I_sm, affineDegree (C_sm idx)) ≤
          mix smallCaps7065 ⟨1140, 369, 168⟩ chartCaps7065 := calc
        _ = ∑ G : ↥S₁, ∑ j : Fin (buildF G.1 G.2).count, affineDegree (C_sm ⟨G, j⟩) := Fintype.sum_sigma _
        _ ≤ ∑ G : ↥S₁, mix (jetCaps (apQ.initial G.1)) (jetCaps (apQ.T4 G.1)) chartCaps7065 :=
          Finset.sum_le_sum fun G _ => image_slope_7065
            (apQ.b6j (hG_ato G.1 (mem_filter.mp G.2).1).1)
            (by rw [T4_eq_initial_separant]; exact apQ.b6j (by
              have hGmem := (mem_filter.mp G.2).1
              have hchar : ringChar K = p := ringChar.eq K p
              have hlt : jetDegree G.1 (Fin.last 2) < ringChar K := by
                rw [hchar]; exact (hG_ato G.1 hGmem).2.2.2.trans_lt (by decide)
              exact separant_ne_zero G.1 (Fin.last 2)
                (jetDegreeCastsNeZero_of_ringChar (Or.inr hlt) _ (mem_filter.mp G.2).2 le_rfl)))
            (hG_rel G.1 G.2) (buildF G.1 G.2) (fun j => hdim_sm ⟨G, j⟩)
        _ ≤ ∑ G : ↥S₁, mix (jetCaps (apQ.initial G.1)) ⟨1140, 369, 168⟩ chartCaps7065 :=
          Finset.sum_le_sum fun G _ => by
            rw [mix_symm (jetCaps (apQ.initial G.1)), mix_symm (jetCaps (apQ.initial G.1))]
            exact mix_mono (T4_jetCaps_le (hG_ato G.1 (mem_filter.mp G.2).1))
              (jetCaps_ok _) hc.le hj.le
        _ = ∑ G ∈ S₁, mix (jetCaps (apQ.initial G)) ⟨1140, 369, 168⟩ chartCaps7065 :=
          Finset.sum_coe_sort S₁ (fun G => mix (jetCaps (apQ.initial G)) ⟨1140, 369, 168⟩ chartCaps7065)
        _ = mix (sumCaps S₁ (jetCaps ∘ apQ.initial)) ⟨1140, 369, 168⟩ chartCaps7065 :=
          sum_mix_7065 S₁ (jetCaps ∘ apQ.initial) _ _
        _ ≤ mix smallCaps7065 ⟨1140, 369, 168⟩ chartCaps7065 :=
          mix_mono hsum_init hcap2_ok hc.le hj.le
      choose z hz using fun idx : I_sm => linear_degree_integral (C_sm idx) (hdim_sm idx)
      have hint : (∑ idx, affineDegree (C_sm idx)) = ((∑ idx, z idx : ℤ) : ℚ) := by simp [hz, Int.cast_sum]
      have hfloor := (Int.floor_mono hsum).trans_eq (floor_mix smallCaps7065 _ chartCaps7065 hcap1_ok hcap2_ok bct_7065)
      rw [hint, Int.floor_intCast] at hfloor
      rw [hint]; exact_mod_cast hfloor
    let part (idx : I_sm) := T_sm.filter fun f => Gp f ∈ (buildF idx.1.1 idx.1.2).image idx.2
    have hcov : T_sm.card ≤ ∑ idx : I_sm, (part idx).card := by
      apply (card_le_card (t := univ.biUnion part) ?_).trans card_biUnion_le
      intro f hf
      obtain ⟨G, hG, i, hi⟩ := (mem_filter.mp hf).2
      exact mem_biUnion.mpr ⟨⟨⟨G, hG⟩, i⟩, mem_univ _, mem_filter.mpr ⟨hf, hi⟩⟩
    have hp (idx : I_sm) : (gap A7065 : ℚ) * (part idx).card ≤ (errors A7065 : ℚ) * affineDegree (C_sm idx) + gap A7065 :=
      (i4.aTZ (T := part idx) (fun _ hf => ht (mem_filter.mp (mem_filter.mp (mem_filter.mp hf).1).1).1)
        agreement_ok_7065 (enK_7065 (buildF idx.1.1 idx.1.2) idx.2).1 (hdim_sm idx)
        (fun _ hf => zeroLocus_vanishingIdeal_le _ (mem_filter.mp hf).2)).1
    have hq : (T_sm.card : ℚ) ≤ ∑ idx : I_sm, ((part idx).card : ℚ) := by exact_mod_cast hcov
    have hbill : (gap A7065 : ℚ) * T_sm.card ≤
        (errors A7065 : ℚ) * tW smallCaps7065 ⟨1140, 369, 168⟩ chartCaps7065 +
        gap A7065 * (1141 * 1140 : ℕ) := calc
      _ ≤ (gap A7065 : ℚ) * ∑ idx : I_sm, ((part idx).card : ℚ) :=
        mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)
      _ = ∑ idx : I_sm, (gap A7065 : ℚ) * (part idx).card := mul_sum ..
      _ ≤ ∑ idx : I_sm, ((errors A7065 : ℚ) * affineDegree (C_sm idx) + gap A7065) :=
        Finset.sum_le_sum fun idx _ => hp idx
      _ = (errors A7065 : ℚ) * (∑ idx, affineDegree (C_sm idx)) + gap A7065 * Fintype.card I_sm := by
        rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_univ, mul_comm (Fintype.card I_sm : ℚ)]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hdeg_sm (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hcount_sm) (Nat.cast_nonneg _))
    exact_mod_cast hbill
  -- Bound Piece C (`T_sg`) via 0D principal cut `P ⊔ ⟨T4 (H_of G P)⟩` + `ahT_injective`!
  have hT_sg : T_sg.card ≤ 1141 * 1140 * 1140 := by
    let partG (G : ↥S₁) := T_sg.filter fun f =>
      ∃ P ∈ activePrimes G.1, apQ.ahT f ∈ zeroLocus nU (P ⊔ Ideal.span {apQ.T4 (H_of G.1 P)})
    have hcovG : T_sg.card ≤ ∑ G : ↥S₁, (partG G).card := by
      apply (card_le_card (t := univ.biUnion partG) ?_).trans card_biUnion_le
      intro f hf
      obtain ⟨G, hG, P, hP, hmem⟩ := hsg_cover f hf
      exact mem_biUnion.mpr ⟨⟨G, hG⟩, mem_univ _, mem_filter.mpr ⟨hf, P, hP, hmem⟩⟩
    have hG_bound (G : ↥S₁) : ((partG G).card : ℚ) ≤
        ((apQ.initial G.1).totalDegree : ℚ) * (apQ.T4 G.1).totalDegree * (1140 : ℚ) := by
      let partP (P : Ideal (BL 2)) := (partG G).filter fun f =>
        apQ.ahT f ∈ zeroLocus nU (P ⊔ Ideal.span {apQ.T4 (H_of G.1 P)})
      have hcovP : (partG G).card ≤ ∑ P ∈ activePrimes G.1, (partP P).card := by
        apply (card_le_card (t := (activePrimes G.1).biUnion partP) ?_).trans card_biUnion_le
        intro f hf
        obtain ⟨P, hP, hmem⟩ := (mem_filter.mp hf).2
        exact mem_biUnion.mpr ⟨P, hP, mem_filter.mpr ⟨hf, hmem⟩⟩
      have hP_bound (P : Ideal (BL 2)) (hP : P ∈ activePrimes G.1) :
          ((partP P).card : ℚ) ≤ (1140 : ℚ) * affineDegree P := by
        have hPmin := Ideal.mem_minimalPrimesFinset.mp (mem_filter.mp hP).1
        have hPlt := (mem_filter.mp hP).2
        have : P.IsPrime := hPmin.isPrime
        have hPdim : (affineHilbertPolynomial P).natDegree = 1 :=
          dOy (apQ.b6j (hG_ato G.1 (mem_filter.mp G.2).1).1) (hG_rel G.1 G.2) hPmin
        have hstep := hstep_prop G.1 G.2 P hPmin
        have hnotP : apQ.T4 (H_of G.1 P) ∉ P := hstep.2.2.2 hPlt
        have hHato : ato small7065 (H_of G.1 P) :=
          ato_jetDerivative_small (hG_ato G.1 (mem_filter.mp G.2).1) hstep.2.1
        have hdeg_T4 : (apQ.T4 (H_of G.1 P)).totalDegree ≤ 1140 := (T4_jetCaps_le hHato).1
        let Ps := (P ⊔ Ideal.span {apQ.T4 (H_of G.1 P)}).minimalPrimesFinset
        let partM (M : Ideal (BL 2)) := (partP P).filter fun f => apQ.ahT f ∈ zeroLocus nU M
        have hcovM : (partP P).card ≤ ∑ M ∈ Ps, (partM M).card := by
          apply (card_le_card (t := Ps.biUnion partM) ?_).trans card_biUnion_le
          intro f hf
          have hmem := (mem_filter.mp hf).2
          obtain ⟨M, hM, hfM⟩ := exists_retainedMinimalPrime_of_mem_zeroLocus _ 1 _ hmem (by simp)
          exact mem_biUnion.mpr ⟨M, Ideal.mem_minimalPrimesFinset.mpr (Ideal.mem_retainedMinimalPrimes.mp hM).1,
            mem_filter.mpr ⟨hf, hfM⟩⟩
        have hM_bound (M : Ideal (BL 2)) (hM : M ∈ Ps) : ((partM M).card : ℚ) ≤ affineDegree M := by
          have hMmin := Ideal.mem_minimalPrimesFinset.mp hM
          have hMdim : (affineHilbertPolynomial M).natDegree = 0 := by
            have := principalCut_natDegree_affineHilbertPolynomial_add_one hnotP hMmin; omega
          obtain ⟨hfinM, hdegM⟩ := finite_zeroLocus_and_ncard_le_affineDegree (K := nU) M hMdim
          let img := (partM M).image apQ.ahT
          have himg_card : img.card = (partM M).card := Finset.card_image_of_injective _ ahT_injective
          have himg_sub : (img : Set _) ⊆ zeroLocus nU M := by
            intro y hy; obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hy; exact (mem_filter.mp hf).2
          have hnc := Set.ncard_le_ncard himg_sub hfinM
          rw [Set.ncard_coe_finset, himg_card] at hnc
          exact (Nat.cast_le.mpr hnc).trans hdegM
        calc ((partP P).card : ℚ)
            ≤ ∑ M ∈ Ps, ((partM M).card : ℚ) := by exact_mod_cast hcovM
          _ ≤ ∑ M ∈ Ps, affineDegree M := Finset.sum_le_sum hM_bound
          _ ≤ (1140 : ℚ) * affineDegree P :=
            principalCut_sum_affineDegree_minimalPrimes_le hnotP hdeg_T4
      calc ((partG G).card : ℚ)
          ≤ ∑ P ∈ activePrimes G.1, ((partP P).card : ℚ) := by exact_mod_cast hcovP
        _ ≤ ∑ P ∈ activePrimes G.1, (1140 : ℚ) * affineDegree P := Finset.sum_le_sum hP_bound
        _ = (1140 : ℚ) * ∑ P ∈ activePrimes G.1, affineDegree P := (Finset.mul_sum ..).symm
        _ ≤ (1140 : ℚ) * ∑ P ∈ (ke (apQ.initial G.1) (apQ.T4 G.1)).minimalPrimesFinset, affineDegree P :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) (fun _ _ _ => affineDegree_nonneg _)) (Nat.cast_nonneg _)
        _ ≤ (1140 : ℚ) * (((apQ.initial G.1).totalDegree : ℚ) * (apQ.T4 G.1).totalDegree) :=
          mul_le_mul_of_nonneg_left (sum_affineDegree_ke_le
            (apQ.b6j (hG_ato G.1 (mem_filter.mp G.2).1).1) (hG_rel G.1 G.2)) (Nat.cast_nonneg _)
        _ = ((apQ.initial G.1).totalDegree : ℚ) * (apQ.T4 G.1).totalDegree * (1140 : ℚ) := by ring
    have hsg_q : (T_sg.card : ℚ) ≤ ((1141 * 1140 * 1140 : ℕ) : ℚ) := calc
      (T_sg.card : ℚ) ≤ ∑ G : ↥S₁, ((partG G).card : ℚ) := by exact_mod_cast hcovG
      _ ≤ ∑ G : ↥S₁, ((apQ.initial G.1).totalDegree : ℚ) * (apQ.T4 G.1).totalDegree * (1140 : ℚ) :=
        Finset.sum_le_sum fun G _ => hG_bound G
      _ ≤ ∑ G : ↥S₁, ((apQ.initial G.1).totalDegree : ℚ) * (1140 : ℚ) * (1140 : ℚ) :=
        Finset.sum_le_sum fun G _ => mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast (T4_jetCaps_le (hG_ato G.1 (mem_filter.mp G.2).1)).1)
            (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      _ = ((∑ G ∈ S₁, (apQ.initial G).totalDegree : ℕ) : ℚ) * (1140 : ℚ) * (1140 : ℚ) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum,
          Finset.sum_coe_sort S₁ (fun G => (apQ.initial G).totalDegree)]
      _ ≤ (1141 : ℚ) * (1140 : ℚ) * (1140 : ℚ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hsum_init.1)
          (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      _ = _ := by push_cast; ring
    exact_mod_cast hsg_q
  -- Combine Piece A + Piece B + Piece C
  have hsplit1 : T_top.card + T_rest.card = T.card := card_filter_add_card_filter_not ..
  have hsplit2 : T_sm.card + T_sg.card = T_rest.card := card_filter_add_card_filter_not ..
  have hsg_mul : gap A7065 * T_sg.card ≤ gap A7065 * (1141 * 1140 * 1140) :=
    Nat.mul_le_mul_left _ hT_sg
  unfold nonregularLadderFee7065
  rw [← hsplit1, ← hsplit2, Nat.mul_add, Nat.mul_add]
  omega

end
end NonregularLadder7065

/-! ### Part 4: `bo8` Companion & Complete `ScalarList` Theorems at `A = 178,808` -/

section CompanionAndScalarList7065
noncomputable section
open i4 PolynomialDifferential MvPolynomial Finset Filter UniqueFactorizationMonoid
open P5_8 (Jn Equation bo8 donorCaps donor_shape ke chartOpen tW caps Gq tariffShape)
open P5_8_3 (rows nativeBand dM powerCaps layerBound layerCost mem_nativeBand actual_caps
  initial_caps repair_band c54 mem_rows derivative_band initial_mul cofactor_eq group_cutoffs)
open P5_8_5 (within mix mix_mono mix_symm jetCaps_ok repair_ok floor_mix dOy jetCaps linear_degree_integral)
open P5_8_6 (dNb cofactor_zero cofactor_index capRow)
open qmRQvQa (matrix_dimension S6 telescope caps_pow)
open Polynomial ReedSolomon.HiddenDerivative gR
open aR (ao extend af jet Z8 wU)
open anj (line bdm bfX)
open bzr (cX8)
open qC8CERb (coeffForm specialize Yw shift_jetDerivative coeff_iterate_zero atJet_eq_const)
open scoped Polynomial BigOperators

private theorem stack_le_7065 {a : ℕ} {s : Source} {r : ℕ} (hs : Rz s)
    (hw : s.m ≤ s.m * a - N * s.B) (hr : aWw s (s.B + 1) ≤ r) (w : Node → K) :
    Vv a s w ≤ n * r := by
  have ht : axY s (s.B + 1) := by
    intro j hj hj'; have := (hs.support j hj).1; omega
  exact (cw9.proof a s hs hw w).trans
    (Nat.mul_le_mul_left _ ((a9M.proof a s (s.B + 1) hs hw le_rfl ht).trans hr))

theorem donor_surplus_7065 (w : Node → K) :
    Vv A7065 bo8 w + donorMargin7065 ≤ Fintype.card (apU A7065 bo8) := by
  obtain ⟨hr, hm⟩ := P5_8_2.of_children qHvCGFa.proof qNtJgmd.proof qZtSHva.proof P6_8_1.proof
  have hR := stack_le_7065 donor_shape donor_width_7065 hr w
  have hdim := cqa A7065 bo8 donor_shape donor_width_7065
  rcases hm with ⟨hT, hS, hV⟩
  rw [hT, hS, hV] at hdim
  have hnum : n * 0x62703852f02 + donorMargin7065 + N * 0x1098bf757c00 =
      bo8.m * A7065 * 0x12e20e912 + 0x5e143ee4d6c := by decide
  omega

structure Allocation7065 (a : Jn) : Prop where
  total : a.B ≤ 1141
  index : a.J ≤ 371
  top : a.C ≤ 169
  top_total : a.C ≤ a.B
  top_index : 2 * a.C ≤ a.J
  index_total : a.J ≤ a.B + a.C
  capacity : 0 < a.B → donorMargin7065 ≤ (gap A7065 + 2) * Gq a

structure Companion7065 (Q : Equation) (w : Node → K) where
  common : Equation
  common_ne : common ≠ 0
  common_dvd : common ∣ Q
  allocation : Allocation7065 (caps common)
  jO : Equation
  leftNative : Equation
  azo : Q = jO * leftNative
  removed_support : ∃ l : ℕ, apQ.initial jO ∣ apQ.initial common ^ l
  right : BL 2
  right_ne : right ≠ 0
  coprime : IsRelPrime (apQ.initial leftNative) right
  left_band : let s := (smallCaps7065.wD (caps common)).repair
              apQ.initial leftNative ∈ aFz.GS s.B s.J s.C
  right_band : let s := (donorCaps.wD (caps common)).repair
               right ∈ aFz.GS s.B s.J s.C
  roots : ∀ f ∈ close A7065 w, differentialSpecialization common f ≠ 0 →
    MvPolynomial.eval (apQ.ahT f) (apQ.initial leftNative) = 0 ∧
    MvPolynomial.eval (apQ.ahT f) right = 0

def Companion7065.left {Q : Equation} {w : Node → K} (d : Companion7065 Q w) :=
  apQ.initial d.leftNative

private def lastCut7065 : ℕ := bo8.m * A7065 - 1
private def step7065 : ℕ := gap A7065 + 2

private def Bounded7065 (F : Polynomial (Polynomial ao)) (b : ℕ) : Prop :=
  ∀ j, (F.coeff j).natDegree ≤ b + step7065 * j

private theorem bounded7065_mul {F G : Polynomial (Polynomial ao)} {a b : ℕ}
    (hF : Bounded7065 F a) (hG : Bounded7065 G b) : Bounded7065 (F * G) (a + b) := by
  intro j; rw [Polynomial.coeff_mul]
  apply natDegree_sum_le_of_forall_le; intro ij hij
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  refine natDegree_mul_le.trans ((Nat.add_le_add (hF ij.1) (hG ij.2)).trans ?_)
  rw [← hsum, Nat.mul_add]; omega

private theorem bounded7065_C (f : Polynomial ao) {a : ℕ} (hf : f.natDegree ≤ a) :
    Bounded7065 (Polynomial.C f) a := by
  intro j; by_cases h : j = 0 <;> simp [Polynomial.coeff_C, h, hf]

private theorem bounded7065_prod {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial (Polynomial ao)) (b : ι → ℕ) (hf : ∀ i ∈ s, Bounded7065 (f i) (b i)) :
    Bounded7065 (∏ i ∈ s, f i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bounded7065_C (1 : Polynomial ao) (a := 0) (by simp)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact bounded7065_mul (hf i (Finset.mem_insert_self _ _))
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private theorem bounded7065_pow {f : Polynomial (Polynomial ao)} {b : ℕ}
    (hf : Bounded7065 f b) (n : ℕ) : Bounded7065 (f ^ n) (b * n) := by
  induction n with
  | zero => simpa using bounded7065_C (1 : Polynomial ao) (a := 0) (by simp)
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact bounded7065_mul ih hf

private abbrev weight7065 (i : Fin 3) : ℕ := N - i.val

private theorem avr_7065 (P : af 3) (S U : Polynomial ao) (T : ℕ)
    (hP : ∀ e ∈ P.support, (P.coeff e).natDegree + e.sum (fun i k => weight7065 i * k) ≤ T)
    (hS : S.natDegree ≤ N) (hU : U.natDegree ≤ A7065 + 2) (j : ℕ) :
    ((line P S U).coeff j).natDegree ≤ T + step7065 * j := by
  let F (i : Fin 3) : Polynomial (Polynomial ao) :=
    Polynomial.C (jet S i) + Polynomial.C (jet U i) * Polynomial.X
  have hF (i : Fin 3) : Bounded7065 (F i) (weight7065 i) := by
    intro k
    have hs : (jet S i).natDegree ≤ weight7065 i :=
      (natDegree_hasseDeriv_le S i.val).trans (Nat.sub_le_sub_right hS _)
    have hu : (jet U i).natDegree ≤ weight7065 i + step7065 := by
      refine (natDegree_hasseDeriv_le U i.val).trans ((Nat.sub_le_sub_right hU _).trans ?_)
      have hi := i.isLt
      change 178810 - i.val ≤ (131071 - i.val) + 47739
      omega
    change ((Polynomial.C (jet S i) + Polynomial.C (jet U i) * Polynomial.X).coeff k).natDegree ≤
      weight7065 i + step7065 * k
    rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
    by_cases h0 : k = 0
    · simpa [h0] using hs
    · by_cases h1 : k = 1
      · simpa [h1] using hu
      · simp [h0, h1]
  unfold line
  rw [MvPolynomial.eval₂_eq, Polynomial.finsetSum_coeff]
  apply natDegree_sum_le_of_forall_le; intro m hm
  have hterm := bounded7065_mul (bounded7065_C (P.coeff m) le_rfl)
    (bounded7065_prod m.support (fun i => F i ^ m i) (fun i => weight7065 i * m i)
      (fun i _ => bounded7065_pow (hF i) (m i))) j
  exact hterm.trans (Nat.add_le_add_right (hP m hm) _)

private theorem paid_root_7065 {w : Node → K} {T : ℕ} {R : Equation} {i : Fin 3} {r : ℕ}
    (hR : R ∈ rows w T) (hcut : T + r * step7065 ≤ lastCut7065) {f : Polynomial K}
    (hf : f ∈ close A7065 w) : differentialSpecialization (jetDerivative R i r) f = 0 := by
  classical
  let P := coeffForm (MvPolynomial.map aR.embed R)
  let S := extend f
  have hS : S.natDegree ≤ N := by
    apply Polynomial.natDegree_map_le.trans
    by_cases h : f = 0
    · simp [h]
    · exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt h).2 hf.1)
  obtain ⟨s, hsub, hs⟩ := Finset.exists_subset_card_eq hf.2
  let x (k : Node) : ao := aR.embed (node k)
  let L := mL x s
  have horder : wU P S (r + 1) := by
    apply bfX P S L (S8 x s).ne_zero
    intro V hV j hj
    have hU : (L * V).natDegree ≤ A7065 + 2 :=
      natDegree_mul_le.trans (by
        change (mL x s).natDegree + V.natDegree ≤ A7065 + 2
        rw [ZQ, hs]; exact Nat.add_le_add_left hV _)
    have hd : ((line P S (L * V)).coeff j).natDegree < bo8.m * s.card := by
      have hle : T + step7065 * j ≤ lastCut7065 := by
        rw [Nat.mul_comm r step7065] at hcut
        exact (Nat.add_le_add_left (Nat.mul_le_mul_left step7065 (Nat.lt_succ_iff.mp hj)) T).trans hcut
      rw [hs]
      exact ((avr_7065 P S _ T (Yw hR) hS hU j).trans hle).trans_lt
        (Nat.sub_lt (Nat.mul_pos (by decide : 0 < bo8.m) (by decide : 0 < A7065)) Nat.one_pos)
    have hx : Function.Injective x := (RingHom.injective aR.embed).comp node.injective
    apply cX8 _ s x hx bo8.m _ j hd
    intro k hk c
    have hhit := (Finset.mem_filter.mp (hsub hk)).2
    have hag : (S + c • (L * V)).eval (x k) = aR.embed (w k) := by
      have hL : L.eval (x k) = 0 := arK x s k hk
      rw [Polynomial.eval_add, Polynomial.eval_smul, Polynomial.eval_mul, hL, zero_mul, smul_zero, add_zero]
      change (f.map aR.embed).eval (aR.embed (node k)) = _
      rw [Polynomial.eval_map, Polynomial.eval₂_hom, hhit]
    have hr : R ∈ ⨅ k : Node, (localConstraintAt (d := 2) bo8.m (node k) (w k)).ker := hR.2
    have hc : SatisfiesLocalConstraints bo8.m (node k) (w k) R := ((Submodule.mem_iInf _).mp hr k)
    rw [bdm, specialize]
    exact X_sub_C_pow_dvd_differentialSpecialization_of_contact _ _ _ _ hag (hc.map aR.embed _ _ _ _)
  apply (Polynomial.map_injective aR.embed (RingHom.injective aR.embed))
  rw [map_differentialSpecialization, Polynomial.map_zero, ← specialize, atJet_eq_const, shift_jetDerivative]
  apply coeff_iterate_zero i (Z8 P S) (D := r + 1) _ r 0 (by simp)
  intro e he; by_contra hne
  exact (not_le_of_gt he) (horder e (MvPolynomial.mem_support_iff.mpr hne))

private theorem cNr_7065 (i : Fin 3) {F : Equation} (hF : Prime F)
    (hsep : ¬ F ∣ separant F i) (a : ℕ) (ha : a < ringChar K)
    {S : Equation} (hS : ¬ F ∣ S) : ¬ F ∣ jetDerivative (F ^ a * S) i a := by
  induction a generalizing S with
  | zero => simpa only [pow_zero, one_mul, jetDerivative_zero] using hS
  | succ a ih =>
    let V := ((a + 1 : ℕ) : Equation) * (separant F i * S) + F * separant S i
    have hstep : separant (F ^ (a + 1) * S) i = F ^ a * V := by
      rw [separant, pderiv_mul, pderiv_pow, Nat.add_sub_cancel, pow_succ F a]
      dsimp only [V, separant]; ring
    have hu : IsUnit ((a + 1 : ℕ) : Equation) := by
      rw [← map_natCast (MvPolynomial.C : K →+* Equation)]
      exact (isUnit_iff_ne_zero.mpr
        (natCast_ne_zero_of_ringChar_eq_zero_or_lt (Or.inr ha) (Nat.succ_pos _) le_rfl)).map MvPolynomial.C
    have hV : ¬ F ∣ V := by
      intro hd
      have h := (dvd_add_left (dvd_mul_right F (separant S i))).mp hd
      exact (hF.dvd_or_dvd (hu.dvd_mul_left.mp h)).elim hsep hS
    rw [jetDerivative_eq_iterate, Function.iterate_succ_apply]
    change ¬ F ∣ jetDerivative (separant (F ^ (a + 1) * S) i) i a
    rw [hstep]
    exact ih (Nat.lt_of_succ_lt ha) hV

private theorem exact_power_7065 {F R : Equation} {l : ℕ}
    (h : ¬ F ^ l ∣ R) : ∃ a < l, F ^ a ∣ R ∧ ¬ F ^ (a + 1) ∣ R := by
  induction l with
  | zero => exact (h (by rw [pow_zero]; exact one_dvd _)).elim
  | succ a ih =>
    by_cases hd : F ^ a ∣ R
    · exact ⟨a, Nat.lt_succ_self a, hd, h⟩
    · obtain ⟨b, hb, hdiv, hnext⟩ := ih hd
      exact ⟨b, hb.trans (Nat.lt_succ_self a), hdiv, hnext⟩

private theorem c3_7065 (F R : Equation) (l : ℕ) (hF : Irreducible F) (hpos : 0 < jetTotalDegree F)
    (hsmall : jetTotalDegree F ≤ smallCaps7065.B) (hband : R ∈ nativeBand donorCaps)
    (hderiv : ∀ (i : Fin 3) (r : ℕ), r < l → F ∣ jetDerivative R i r) : F ^ l ∣ R := by
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, 0 < jetDegree F i := by
    by_contra! hn
    have hw := jetTotalDegree_le_mul F hn
    simp only [Nat.mul_zero] at hw
    exact (Nat.not_lt_of_ge hw) hpos
  have hchar : ringChar K = p := ringChar.eq K p
  have hf : jetDegree F i < ringChar K := by
    rw [hchar]; exact (jetDegree_le_total F i).trans_lt (hsmall.trans_lt (by decide))
  have hr : jetDegree R i < ringChar K := by
    rw [hchar]; exact (jetDegree_le_total R i).trans_lt ((mem_nativeBand.mp hband).1.trans_lt (by decide))
  by_contra hnot
  obtain ⟨a, hal, ⟨S, hRS⟩, hnext⟩ := exact_power_7065 hnot
  have hR : R ≠ 0 := by rintro rfl; exact hnot (dvd_zero _)
  have hS : S ≠ 0 := fun h => hR (by rw [hRS, h, mul_zero])
  have hquot : ¬ F ∣ S := by rintro ⟨U, rfl⟩; exact hnext ⟨U, hRS.trans (by rw [pow_succ F a, mul_assoc])⟩
  have hdeg : jetDegree R i = a * jetDegree F i + jetDegree S i := by
    rw [hRS]; simp only [jetDegree, degreeOf_mul_eq (pow_ne_zero _ hF.ne_zero) hS,
      degreeOf_pow_eq _ _ _ hF.ne_zero]
  have ha : a ≤ jetDegree R i := by
    rw [hdeg]
    calc a = a * 1 := (Nat.mul_one a).symm
      _ ≤ a * jetDegree F i := Nat.mul_le_mul_left a hi
      _ ≤ _ := Nat.le_add_right _ _
  exact cNr_7065 i hF.prime (separant_not_dvd_7065 hF.ne_zero hi hf)
    a (ha.trans_lt hr) hquot (hRS ▸ hderiv i a hal)

private def necessary7065 (w : Node → K) : Set Equation :=
  {P | ∃ (T : ℕ) (R : Equation) (i : Fin 3) (r : ℕ),
    R ∈ rows w T ∧ T + r * step7065 ≤ lastCut7065 ∧ P = jetDerivative R i r}

private def necessarySpace7065 (w : Node → K) : Submodule K Equation :=
  Submodule.span K (necessary7065 w)

private def powerAt7065 (T : ℕ) : ℕ := (lastCut7065 - T) / step7065 + 1

theorem companion_exists_7065 (w : Node → K) (Q : Equation) (hQ : ato small7065 Q)
    (hroot : ∀ f ∈ close A7065 w, differentialSpecialization Q f = 0) :
    Nonempty (Companion7065 Q w) := by
  classical
  have hs := donor_surplus_7065 w
  have hnonzero : ∃ P ∈ necessarySpace7065 w, P ≠ 0 := by
    have hr : Vv A7065 bo8 w < Fintype.card (apU A7065 bo8) :=
      (Nat.lt_add_of_pos_right (by decide : 0 < donorMargin7065)).trans_le hs
    obtain ⟨P, hP, hT, hloc⟩ := interpolant donor_shape donor_width_7065 w hr
    refine ⟨P, Submodule.subset_span ⟨lastCut7065, P, 0, 0, ?_, ?_, (jetDerivative_zero ..).symm⟩, hP.1⟩
    · exact mem_rows.mpr ⟨mem_nativeBand.mpr hP.2, Nat.le_sub_one_of_lt hT, hloc⟩
    · simp
  let S := necessarySpace7065 w
  let _ : StrongNormalizationMonoid Equation := UniqueFactorizationMonoid.strongNormalizationMonoid
  let factors := normalizedFactors Q
  let bad := factors.toFinset.filter fun F => 0 < jetTotalDegree F ∧ ∃ R ∈ S, ¬ F ∣ R
  have hprod : (∏ F ∈ bad, F) ∣ Q :=
    ((Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)).trans
      (Multiset.toFinset_prod_dvd_prod factors)).trans (prod_normalizedFactors hQ.1).dvd
  have hcard : bad.card ≤ small7065.B := calc
    bad.card = ∑ _F ∈ bad, (1 : ℕ) := by simp
    _ ≤ ∑ F ∈ bad, jetTotalDegree F := Finset.sum_le_sum fun F hF => (Finset.mem_filter.mp hF).2.1
    _ ≤ jetTotalDegree Q := sum_weightedTotalDegree_le_of_prod_dvd jetDegreeWeight bad id hQ.1 hprod
    _ ≤ small7065.B := hQ.2.1
  have hfield : small7065.B ≤ Nat.card K := by
    rw [Nat.card_eq_fintype_card]
    exact (show small7065.B ≤ Fintype.card Node by rw [ProximityPrize.Benchmark.IRSProfile.card_index]; decide).trans
      (Fintype.card_le_of_injective node node.injective)
  let blocked (F : Equation) : Submodule K S :=
    ((Ideal.span ({F} : Set Equation)).restrictScalars K).comap S.subtype
  have hpick : ∃ P : S, (P : Equation) ≠ 0 ∧ ∀ F ∈ bad, ¬ F ∣ (P : Equation) := by
    rcases bad.eq_empty_or_nonempty with hbad | ⟨F, hF⟩
    · obtain ⟨P, hP, hP0⟩ := hnonzero; exact ⟨⟨P, hP⟩, hP0, by simp [hbad]⟩
    · have hproper (G : Equation) (hG : G ∈ bad) : blocked G ≠ ⊤ := by
        obtain ⟨R, hR, hnd⟩ := (Finset.mem_filter.mp hG).2.2
        intro he; exact hnd (Ideal.mem_span_singleton.mp (he ▸ Submodule.mem_top : (⟨R, hR⟩ : S) ∈ blocked G))
      obtain ⟨P, hP⟩ := Submodule.exists_forall_notMem_of_card_le bad blocked hproper (hcard.trans hfield)
      have hav (G : Equation) (hG : G ∈ bad) : ¬ G ∣ (P : Equation) :=
        fun hd => hP G hG (Ideal.mem_span_singleton.mpr hd)
      exact ⟨P, fun hz => hav F hF (hz ▸ dvd_zero F), hav⟩
  obtain ⟨⟨P, hP⟩, hPn, hPavoid⟩ := hpick
  have havoid : ∀ F : Equation, Irreducible F → F ∣ Q → 0 < jetTotalDegree F → F ∣ P →
      ∀ R ∈ necessarySpace7065 w, F ∣ R := by
    intro F hF hdQ hdeg hdP R hR; by_contra hn
    obtain ⟨G, hG, ha⟩ := exists_mem_normalizedFactors_of_dvd hQ.1 hF hdQ
    have hdegG : 0 < jetTotalDegree G :=
      hdeg.trans_le (weightedTotalDegree_le_of_dvd jetDegreeWeight ha.dvd (ne_zero_of_mem_normalizedFactors hG))
    exact hPavoid G (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hG, hdegG, R, hR, fun hd => hn (ha.dvd.trans hd)⟩)
      (ha.dvd_iff_dvd_left.mp hdP)
  have hPband : P ∈ nativeBand donorCaps := by
    have hle : necessarySpace7065 w ≤ nativeBand donorCaps :=
      Submodule.span_le.mpr (by rintro _ ⟨T, R, i, r, hR, _, rfl⟩; exact derivative_band (mem_rows.mp hR).1 i r)
    exact hle hP
  have hProot : ∀ f ∈ close A7065 w, differentialSpecialization P f = 0 := by
    intro f hf
    have hle : necessarySpace7065 w ≤ (differentialSpecializationHom (d := 2) f).toLinearMap.ker :=
      Submodule.span_le.mpr (by rintro _ ⟨T, R, i, r, hR, hp, rfl⟩; exact paid_root_7065 hR hp hf)
    exact hle hP
  obtain ⟨d⟩ := qVHZuid.proof Q P hQ.1 hPn
  have hn : d.divisor ≠ 0 := fun hz => hQ.1 (d.azo.trans (by rw [hz, zero_mul]))
  have hR : d.right ≠ 0 := fun hz => hPn (d.az7.trans (by rw [hz, mul_zero]))
  have hG := ne_zero_of_dvd_ne_zero hn d.common_dvd
  have hGQ : d.common ∣ Q := d.common_dvd.trans ⟨d.left, d.azo⟩
  have hCaps : dM (caps d.common) smallCaps7065 := (apQ.eHq hQ hGQ).2
  obtain ⟨hcB, hcJ, hJC⟩ := actual_caps (apQ.initial d.common)
  rw [initial_caps] at hcB hcJ hJC
  have hpower (T : ℕ) (ht : T ≤ lastCut7065) (R : Equation) (hR : R ∈ rows w T) :
      d.common ^ powerAt7065 T ∣ R := by
    apply d.combine
    intro F hF hFQ hFP hpos
    apply c3_7065 F R (powerAt7065 T) hF hpos (apQ.eHq hQ hFQ).2.1 (mem_rows.mp hR).1
    intro i r hr
    have hmul := (Nat.le_div_iff_mul_le (show 0 < step7065 by decide)).mp
      (Nat.le_of_lt_succ (show r < (lastCut7065 - T) / step7065 + 1 from hr))
    exact havoid F hF hFQ hpos hFP _ (Submodule.subset_span ⟨T, R, i, r, hR, by omega, rfl⟩)
  have halloc : Allocation7065 (caps d.common) := by
    refine ⟨hCaps.1, hCaps.2.1, hCaps.2.2, hcB, hcJ, hJC, fun hb => ?_⟩
    have hrank : donorMargin7065 ≤ ∑ T ∈ range (lastCut7065 + 1), layerBound (caps d.common) (powerAt7065 T) := by
      have h := matrix_dimension A7065 bo8 donor_shape (by decide) (by decide) w (rows w lastCut7065)
        (fun _ hc hw hl => mem_rows.mpr ⟨hc, Nat.le_sub_one_of_lt hw, hl⟩)
      have hdim := Nat.le_of_add_le_add_left (hs.trans h)
      refine hdim.trans (telescope w lastCut7065 (fun T => layerBound (caps d.common) (powerAt7065 T)) ?_)
      intro T hT; rw [layerBound, ← caps_pow d.common hG]
      exact S6 w T _ (pow_ne_zero _ hG) (hpower T hT)
    have hbc (l : ℕ) : layerBound (caps d.common) l ≤ layerCost (caps d.common) l := by
      by_cases hf : dM (powerCaps (caps d.common) l) donorCaps
      · simpa only [layerBound, layerCost, ite_eq_left hf] using qfaXGOd.proof (donorCaps.wD (powerCaps (caps d.common) l))
      · simp only [layerBound, layerCost, ite_eq_right hf, le_refl]
    have hcc : (∑ T ∈ range (lastCut7065 + 1), layerCost (caps d.common) (powerAt7065 T)) ≤ step7065 * Gq (caps d.common) := by
      rw [cofactor_eq (caps d.common) hb]
      refine group_cutoffs lastCut7065 step7065 (donorCaps.B / (caps d.common).B) (by decide)
        (fun i => layerCost (caps d.common) (i + 1)) ?_
      intro i hi
      exact ite_eq_right (fun h => (Nat.not_succ_le_self i)
        (((Nat.le_div_iff_mul_le hb).mpr h.1).trans hi))
    exact hrank.trans ((sum_le_sum fun T _ => hbc (powerAt7065 T)).trans hcc)
  have hl := (congrArg apQ.initial d.azo).trans (initial_mul _ _)
  have hr := (congrArg apQ.initial d.az7).trans (initial_mul _ _)
  refine ⟨⟨d.common, hG, hGQ, halloc, d.divisor, d.left, d.azo, d.support,
    apQ.initial d.right, apQ.b6j hR, q0KdFsb.proof _ _ d.coprime, ?_, ?_, ?_⟩⟩
  · apply repair_band; rw [initial_caps]; exact c54 hQ.1 d.common_dvd d.azo hQ.2
  · apply repair_band; rw [initial_caps]; exact c54 hPn d.common_dvd d.az7 (mem_nativeBand.mp hPband)
  · intro f hf hgf
    have hg : MvPolynomial.eval (apQ.ahT f) (apQ.initial d.common) ≠ 0 := by
      rw [apQ.bHS]; exact (map_ne_zero_iff _ apQ.bch).mpr hgf
    obtain ⟨l, hd⟩ := d.support
    have hd' := map_dvd (MvPolynomial.eval (apQ.ahT f)) hd
    rw [map_pow] at hd'
    have hdn := ne_zero_of_dvd_ne_zero (pow_ne_zero l hg) hd'
    have hzL := congrArg (MvPolynomial.eval (apQ.ahT f)) hl
    have hzR := congrArg (MvPolynomial.eval (apQ.ahT f)) hr
    rw [apQ.bHS, hroot f hf, map_zero, map_mul] at hzL
    rw [apQ.bHS, hProot f hf, map_zero, map_mul] at hzR
    exact ⟨(mul_eq_zero.mp hzL.symm).resolve_left hdn, (mul_eq_zero.mp hzR.symm).resolve_left hdn⟩

-- Factor charts and off-common count for `small7065`
private theorem charts_7065 (G : Equation) (R : BL 2) (hG : ato small7065 G) :
    ∃ F : ProperCharts7065 (apQ.initial G) R, ∀ f : Polynomial K, f.degree < k →
      differentialSpecialization G f = 0 →
      differentialSpecialization (separant G (Fin.last 2)) f ≠ 0 →
      MvPolynomial.eval (apQ.ahT f) R = 0 → ∃ j, Gp f ∈ F.image j := by
  classical
  let S := (ke (apQ.initial G) R).minimalPrimesFinset.filter fun J => apQ.T4 G ∉ J
  let e : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  have he (i : Fin S.card) := Finset.mem_filter.mp (e i).property
  have hm (i : Fin S.card) : (e i).val ∈ (ke (apQ.initial G) R).minimalPrimes :=
    Ideal.mem_minimalPrimesFinset.mp (he i).1
  let F : ProperCharts7065 (apQ.initial G) R :=
    {
      count := S.card
      component := fun i => (e i).val
      distinct := Subtype.val_injective.comp e.injective
      minimal := hm
      bY := fun _ => apQ.bY G (apQ.initial G)
      den_reg := fun i h => (he i).2 ((hm i).isPrime.mem_of_pow_mem t h)
      bands := fun _ => by
        simp only [apQ.bY]
        exact ⟨apQ.b0p hG, fun j => apQ.eFC (G := G) small7065_shape hG
          (cxb.proof small7065 small7065_shape G hG) j⟩
      recover := fun _ x hx j => apQ.a2o G (apQ.initial G) x (fun hz => hx.2 (by
        change MvPolynomial.eval x (apQ.T4 G ^ t) = 0
        rw [map_pow, hz, zero_pow (by decide : t ≠ 0)])) j
    }
  refine ⟨F, fun f hf hroot hsep hR => ?_⟩
  let ev := MvPolynomial.eval (apQ.ahT f)
  have hL : ev (apQ.initial G) = 0 := by rw [apQ.bHS, hroot, map_zero]
  have hS : ev (apQ.T4 G) ≠ 0 := by rw [apQ.eom]; exact (map_ne_zero_iff apQ.RG apQ.bch).mpr hsep
  have hcut : ke (apQ.initial G) R ≤ RingHom.ker ev := by
    simp only [ke, Ideal.span_insert, sup_le_iff, Ideal.span_singleton_le_iff_mem]
    exact ⟨hL, hR⟩
  let : (RingHom.ker ev).IsPrime := RingHom.ker_isPrime ev
  obtain ⟨J, hJ, hpoint⟩ := Ideal.exists_minimalPrimes_le hcut
  let v : ↥S := ⟨J, Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hJ, fun h => hS (hpoint h)⟩⟩
  let i := e.symm v
  refine ⟨i, apQ.ahT f, ?_, apQ.dIj G (apQ.initial G) f hf hroot hS⟩
  change apQ.ahT f ∈ chartOpen (e i).val (apQ.bY G (apQ.initial G))
  rw [e.apply_symm_apply v]
  exact ⟨fun _ h => hpoint h, by change ev (apQ.T4 G ^ t) ≠ 0; rw [map_pow]; exact pow_ne_zero _ hS⟩

theorem factor_charts_7065 {w : Node → K} {Q : Equation} (hQ : ato small7065 Q)
    (d : Companion7065 Q w) :
    ∃ F : FactorCharts7065 d.left d.right,
      ∀ f ∈ close A7065 w, ae8 Q f → differentialSpecialization d.common f ≠ 0 →
        ∃ i j, Gp f ∈ (F.charts i).image j := by
  classical
  let _ : StrongNormalizationMonoid Equation := UniqueFactorizationMonoid.strongNormalizationMonoid
  have hLn : d.leftNative ≠ 0 := fun h => hQ.1 (d.azo.trans (by rw [h, mul_zero]))
  have hLQ : d.leftNative ∣ Q := ⟨d.jO, d.azo.trans (mul_comm _ _)⟩
  let S := (normalizedFactors d.leftNative).toFinset
  let e : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let G (i : Fin S.card) := (e i).val
  have hG (i : Fin S.card) : ato small7065 (G i) :=
    apQ.eHq hQ ((dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp (e i).property)).trans hLQ)
  choose C hC using fun i => charts_7065 (G i) d.right (hG i)
  have hprod : (∏ i, apQ.initial (G i)) ∣ d.left := by
    have hs : (∏ g ∈ S, g) ∣ d.leftNative :=
      (Multiset.toFinset_prod_dvd_prod _).trans (prod_normalizedFactors hLn).dvd
    have hm := map_dvd cxa.cVd hs
    rw [map_prod] at hm
    change (∏ g ∈ S, apQ.initial g) ∣ d.left at hm
    have he : (∏ i, apQ.initial (G i)) = ∏ g ∈ S, apQ.initial g :=
      (e.prod_comp (fun g : ↥S => apQ.initial g.val)).trans (Finset.prod_coe_sort S apQ.initial)
    rwa [he]
  refine ⟨⟨S.card, G, hprod, C⟩, fun f hf hr ho => ?_⟩
  obtain ⟨g, hgi, hgd, hgr, hgs⟩ := hr
  have hgL : g ∣ d.leftNative := by
    rw [d.azo] at hgd
    rcases hgi.prime.dvd_mul.mp hgd with h | h
    · obtain ⟨l, hl⟩ := d.removed_support
      have hz := map_dvd (MvPolynomial.eval (apQ.ahT f)) ((map_dvd cxa.cVd h).trans hl)
      change MvPolynomial.eval (apQ.ahT f) (apQ.initial g) ∣
        MvPolynomial.eval (apQ.ahT f) (apQ.initial d.common ^ l) at hz
      rw [apQ.bHS, hgr, map_zero, zero_dvd_iff, map_pow, apQ.bHS] at hz
      exact (pow_ne_zero l ((map_ne_zero_iff apQ.RG apQ.bch).mpr ho) hz).elim
    · exact h
  obtain ⟨g', hmem, hassoc⟩ := exists_mem_normalizedFactors_of_dvd hLn hgi hgL
  obtain ⟨hroot, hsep⟩ := cxa.cfE hassoc hgr hgs
  let v : ↥S := ⟨g', Multiset.mem_toFinset.mpr hmem⟩
  let i := e.symm v
  have hi : G i = g' := congrArg Subtype.val (e.apply_symm_apply v)
  obtain ⟨j, hj⟩ := hC i f hf.1 (by rwa [hi]) (by rwa [hi]) (d.roots f hf ho).2
  exact ⟨i, j, hj⟩

theorem off_common_count_7065 {Q : Equation} {w : Node → K} (hQ : Q ≠ 0)
    (d : Companion7065 Q w) {F : FactorCharts7065 d.left d.right} {T : Finset (Polynomial K)}
    (ht : (T : Set (Polynomial K)) ⊆ close A7065 w)
    (hcover : ∀ f ∈ T, ∃ i j, Gp f ∈ (F.charts i).image j) :
    gap A7065 * T.card ≤ offCommonFee7065 (caps d.common) := by
  classical
  let p (i : Fin F.count) := apQ.initial (F.factor i)
  have hL : d.left ≠ 0 := apQ.b6j (by rw [d.azo] at hQ; exact right_ne_zero_of_mul hQ)
  have hdvd (i : Fin F.count) : p i ∣ d.left := (dvd_prod_of_mem p (mem_univ i)).trans F.bKQ
  have hn (i : Fin F.count) : p i ≠ 0 := ne_zero_of_dvd_ne_zero hL (hdvd i)
  have hrel (i : Fin F.count) : IsRelPrime (p i) d.right := d.coprime.of_dvd_left (hdvd i)
  let I := Σ i : Fin F.count, Fin (F.charts i).count
  let C (i : I) := (F.charts i.1).ideal i.2
  have dim (i : I) : (affineHilbertPolynomial (C i)).natDegree = 1 :=
    (enK_7065 (F.charts i.1) i.2).2.trans (dOy (hn i.1) (hrel i.1) ((F.charts i.1).minimal i.2))
  let a := (smallCaps7065.wD (caps d.common)).repair
  let b := (donorCaps.wD (caps d.common)).repair
  have hs : jetCaps (∏ i, p i) = sumCaps univ (jetCaps ∘ p) :=
    eOT_7065 _ _ (ne_zero_of_dvd_ne_zero hL F.bKQ)
  have ha : within (sumCaps univ (jetCaps ∘ p)) a := by
    rw [← hs]
    exact ⟨(caps_mono_7065 F.bKQ hL).1.trans (aFz.aIz.mp d.left_band).1,
      (caps_mono_7065 F.bKQ hL).2.1.trans (aFz.aIz.mp d.left_band).2.1,
      (caps_mono_7065 F.bKQ hL).2.2.trans (aFz.aIz.mp d.left_band).2.2⟩
  have hb : within (jetCaps d.right) b := aFz.aIz.mp d.right_band
  have hcount : Fintype.card I ≤ componentCap7065 (caps d.common) := by
    rw [Fintype.card_sigma]; simp only [Fintype.card_fin]
    calc _ ≤ ∑ i, (p i).totalDegree * d.right.totalDegree :=
          sum_le_sum fun i _ => component_count_7065 (hn i) (hrel i) (F.charts i)
      _ = (sumCaps univ (jetCaps ∘ p)).B * (jetCaps d.right).B := (Finset.sum_mul ..).symm
      _ ≤ _ := Nat.mul_le_mul (ha.1.trans (by rfl)) (hb.1.trans (by rfl))
  have hdeg : (∑ i, affineDegree (C i)) ≤ (properDegree7065 (caps d.common) : ℚ) := by
    have hsum : (∑ i, affineDegree (C i)) ≤ mix a b chartCaps7065 := by
      obtain ⟨_, hc, hj⟩ := A9_7065
      have h₁ := mix_mono ha (jetCaps_ok d.right) hc.le hj.le
      have h₂ : mix (jetCaps d.right) a chartCaps7065 ≤ mix b a chartCaps7065 :=
        mix_mono hb (repair_ok (smallCaps7065.wD (caps d.common))) hc.le hj.le
      rw [mix_symm (jetCaps d.right) a, mix_symm b a] at h₂
      calc _ = ∑ i, ∑ j, affineDegree (C ⟨i, j⟩) := Fintype.sum_sigma _
        _ ≤ ∑ i, mix (jetCaps (p i)) (jetCaps d.right) chartCaps7065 :=
          sum_le_sum fun i _ => image_slope_7065 (hn i) d.right_ne (hrel i) (F.charts i) (fun j => dim ⟨i, j⟩)
        _ = mix (sumCaps univ (jetCaps ∘ p)) (jetCaps d.right) chartCaps7065 := sum_mix_7065 _ (jetCaps ∘ p) _ _
        _ ≤ _ := h₁.trans h₂
    choose z hz using fun i : I => linear_degree_integral (C i) (dim i)
    have hint : (∑ i, affineDegree (C i)) = ((∑ i, z i : ℤ) : ℚ) := by simp [hz, Int.cast_sum]
    have hfloor := (Int.floor_mono hsum).trans_eq (floor_mix a b chartCaps7065 (repair_ok _) (repair_ok _) bct_7065)
    rw [hint, Int.floor_intCast] at hfloor
    rw [hint]; exact_mod_cast hfloor
  let part (i : I) := T.filter fun f => Gp f ∈ (F.charts i.1).image i.2
  have hc : T.card ≤ ∑ i, (part i).card := by
    apply (card_le_card (t := univ.biUnion part) ?_).trans card_biUnion_le
    intro f hf; obtain ⟨i, j, hij⟩ := hcover f hf
    exact mem_biUnion.mpr ⟨⟨i, j⟩, mem_univ _, mem_filter.mpr ⟨hf, hij⟩⟩
  have hp (i : I) : (gap A7065 : ℚ) * (part i).card ≤ (errors A7065 : ℚ) * affineDegree (C i) + gap A7065 :=
    (i4.aTZ (T := part i) (fun _ hf => ht (mem_filter.mp hf).1) agreement_ok_7065
      (enK_7065 (F.charts i.1) i.2).1 (dim i)
      (fun _ hf => zeroLocus_vanishingIdeal_le _ (mem_filter.mp hf).2)).1
  have hq : (T.card : ℚ) ≤ ∑ i, ((part i).card : ℚ) := by exact_mod_cast hc
  have hbill : (gap A7065 : ℚ) * T.card ≤ (errors A7065 : ℚ) * properDegree7065 (caps d.common) +
      gap A7065 * componentCap7065 (caps d.common) := calc
    _ ≤ (gap A7065 : ℚ) * ∑ i, ((part i).card : ℚ) := mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)
    _ = ∑ i, (gap A7065 : ℚ) * (part i).card := mul_sum ..
    _ ≤ _ := sum_le_sum fun i _ => hp i
    _ = (errors A7065 : ℚ) * (∑ i, affineDegree (C i)) + gap A7065 * Fintype.card I := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_univ, mul_comm (Fintype.card I : ℚ)]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hdeg (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hcount) (Nat.cast_nonneg _))
  unfold offCommonFee7065
  exact_mod_cast hbill

private theorem ceY_7065 {s : Source} (hs : Rz s) {w : Node → K} {T : Finset (Polynomial K)}
    (ht : (T : Set (Polynomial K)) ⊆ close A7065 w) {Q : Equation}
    (hq : ato s Q) (hreg : ∀ f ∈ T, ae8 Q f) : gap A7065 * T.card ≤ regularFee7065 s := by
  obtain ⟨F, hF, hcov⟩ := apQ.of_children cxa.proof cxb.proof s hs Q hq
  have hcap := cOg ht agreement_ok_7065 (Or.inr rfl) F
    (aFz.of_children cxc.proof cxd.proof s hs F hF) (fun f hf => hcov f (ht hf).1 (hreg f hf))
  have hcast : gap A7065 * T.card ≤ errors A7065 * (2 * R₂ s) + gap A7065 * F.count := by exact_mod_cast hcap
  exact hcast.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hF.count) _)

theorem tariff_shape_7065 {a : Jn} (ha : Allocation7065 a) : Rz (tariffShape a) := by
  obtain ⟨hB, hJ, _, _, hc, _, _⟩ := ha
  have hbound : max 2 (max a.B a.J) ≤ 1141 := by omega
  have hchar : max N (1141 * (1141 - 1)) < p := by decide
  refine ⟨Nat.zero_lt_one, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 0 < max 1 a.C; omega
  · change 2 * max 1 a.C ≤ max 2 a.J; omega
  · change max 2 a.J ≤ max 2 (max a.B a.J); omega
  · exact (max_le_max le_rfl (Nat.mul_le_mul hbound (Nat.sub_le_sub_right hbound 1))).trans_lt hchar
  · intro j hj; simp [tariffShape] at hj
  · intro j hj _; simp [tariffShape] at hj

private theorem common_count_7065 {w : Node → K} {T : Finset (Polynomial K)}
    (ht : (T : Set (Polynomial K)) ⊆ close A7065 w) {Q : Equation} (hq : Q ≠ 0)
    (halloc : Allocation7065 (caps Q)) (hroot : ∀ f ∈ T, differentialSpecialization Q f = 0) :
    gap A7065 * T.card ≤ commonFee7065 (caps Q) := by
  classical
  let a := caps Q
  let s := tariffShape a
  have hshape : Rz s := tariff_shape_7065 halloc
  have horder : ato s Q := by
    refine ⟨hq, ?_, le_max_right 2 a.J, le_max_right 1 a.C⟩
    change a.B ≤ max 2 (max a.B a.J); omega
  by_cases hz : a.C = 0
  · rw [commonFee7065, ite_eq_left hz, add_zero]
    exact nonregular_count_7065 hshape ht horder (fun f hf => ⟨hroot f hf, no_regular_of_zero_top_7065 hq hz f⟩)
  · let U := T.filter (ae8 Q)
    let V := T.filter fun f => ¬ ae8 Q f
    have hU := ceY_7065 (T := U) hshape (fun _ hf => ht (mem_filter.mp hf).1) horder (fun _ hf => (mem_filter.mp hf).2)
    have hV := nonregular_count_7065 (T := V) hshape (fun _ hf => ht (mem_filter.mp hf).1) horder
      (fun f hf => ⟨hroot f (mem_filter.mp hf).1, (mem_filter.mp hf).2⟩)
    have hsizes : U.card + V.card = T.card := card_filter_add_card_filter_not ..
    rw [← hsizes, Nat.mul_add, commonFee7065, ite_eq_right hz, add_comm (lowFee7065 s)]
    exact Nat.add_le_add hU hV

-- Exact bo8 cutoff proofs at A = 178,808 (j = 0..38)
private theorem excluded7065 {b j n v : ℕ}
    (h : Gq ⟨b, j, 0⟩ = ∑ i ∈ range n, capRow b j i)
    (hs : CJ1.total (capRow b j) n = v)
    (hv : 47739 * v < donorMargin7065) : (gap A7065 + 2) * Gq ⟨b, j, 0⟩ < donorMargin7065 := by
  rw [h, ← CJ1.total_eq_sum, hs]; exact hv

private theorem cutoff7065_0 : (gap A7065 + 2) * Gq ⟨152, 0, 0⟩ < donorMargin7065 := by
  refine excluded7065 (n := 41) (v := 85897781144) (cofactor_zero 152) ?_ (by decide)
  decide +kernel
private theorem cutoff7065_1 : (gap A7065 + 2) * Gq ⟨150, 1, 0⟩ < donorMargin7065 := by
  refine excluded7065 (n := 41) (v := 86273686696) (cofactor_index 150 1 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff7065_2 : (gap A7065 + 2) * Gq ⟨149, 2, 0⟩ < donorMargin7065 := by
  refine excluded7065 (n := 41) (v := 86049313699) (cofactor_index 149 2 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff7065_3 : (gap A7065 + 2) * Gq ⟨148, 3, 0⟩ < donorMargin7065 := by
  refine excluded7065 (n := 42) (v := 85809657511) (cofactor_index 148 3 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff7065_4 : (gap A7065 + 2) * Gq ⟨146, 4, 0⟩ < donorMargin7065 := by
  refine excluded7065 (n := 42) (v := 86134256097) (cofactor_index 146 4 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff7065_5 : (gap A7065 + 2) * Gq ⟨145, 5, 0⟩ < donorMargin7065 := by
  refine excluded7065 (n := 43) (v := 85858429412) (cofactor_index 145 5 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff7065_6 : (gap A7065 + 2) * Gq ⟨143, 6, 0⟩ < donorMargin7065 := by
  refine excluded7065 (n := 43) (v := 86144306281) (cofactor_index 143 6 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff7065_7 : (gap A7065 + 2) * Gq ⟨142, 7, 0⟩ < donorMargin7065 := by
  refine excluded7065 (n := 44) (v := 85828695962) (cofactor_index 142 7 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff7065_8 : (gap A7065 + 2) * Gq ⟨140, 8, 0⟩ < donorMargin7065 := by
  refine excluded7065 (n := 44) (v := 86070310604) (cofactor_index 140 8 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff7065_9 : (gap A7065 + 2) * Gq ⟨138, 9, 0⟩ < donorMargin7065 := by
  refine excluded7065 (n := 45) (v := 86288301114) (cofactor_index 138 9 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff7065_10 : (gap A7065 + 2) * Gq ⟨137, 10, 0⟩ < donorMargin7065 := by
  refine excluded7065 (n := 45) (v := 85902229989) (cofactor_index 137 10 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff7065_11 : (gap A7065 + 2) * Gq ⟨135, 11, 0⟩ < donorMargin7065 := by
  refine excluded7065 (n := 46) (v := 86065922728) (cofactor_index 135 11 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff7065_12 : (gap A7065 + 2) * Gq ⟨133, 12, 0⟩ < donorMargin7065 := by
  refine excluded7065 (n := 47) (v := 86199517816) (cofactor_index 133 12 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff7065_13 : (gap A7065 + 2) * Gq ⟨131, 13, 0⟩ < donorMargin7065 := by
  refine excluded7065 (n := 47) (v := 86300392374) (cofactor_index 131 13 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff7065_14 : (gap A7065 + 2) * Gq ⟨130, 14, 0⟩ < donorMargin7065 := by
  refine excluded7065 (n := 48) (v := 85798964456) (cofactor_index 130 14 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff7065_15 : (gap A7065 + 2) * Gq ⟨128, 15, 0⟩ < donorMargin7065 := by
  refine excluded7065 (n := 48) (v := 85828964633) (cofactor_index 128 15 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff7065_16 : (gap A7065 + 2) * Gq ⟨126, 16, 0⟩ < donorMargin7065 := by
  refine excluded7065 (n := 49) (v := 85818221180) (cofactor_index 126 16 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff7065_17 : (gap A7065 + 2) * Gq ⟨124, 17, 0⟩ < donorMargin7065 := by
  refine excluded7065 (n := 50) (v := 85763516862) (cofactor_index 124 17 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff7065_18 : (gap A7065 + 2) * Gq ⟨121, 18, 0⟩ < donorMargin7065 := by
  refine excluded7065 (n := 51) (v := 86207888677) (cofactor_index 121 18 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff7065_19 : (gap A7065 + 2) * Gq ⟨119, 19, 0⟩ < donorMargin7065 := by
  refine excluded7065 (n := 52) (v := 86046444409) (cofactor_index 119 19 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff7065_20 : (gap A7065 + 2) * Gq ⟨117, 20, 0⟩ < donorMargin7065 := by
  refine excluded7065 (n := 53) (v := 85828746085) (cofactor_index 117 20 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff7065_21 : (gap A7065 + 2) * Gq ⟨114, 21, 0⟩ < donorMargin7065 := by
  refine excluded7065 (n := 54) (v := 86072970421) (cofactor_index 114 21 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff7065_22 : (gap A7065 + 2) * Gq ⟨111, 22, 0⟩ < donorMargin7065 := by
  refine excluded7065 (n := 56) (v := 86230464670) (cofactor_index 111 22 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff7065_23 : (gap A7065 + 2) * Gq ⟨108, 23, 0⟩ < donorMargin7065 := by
  refine excluded7065 (n := 57) (v := 86290376117) (cofactor_index 108 23 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff7065_24 : (gap A7065 + 2) * Gq ⟨105, 24, 0⟩ < donorMargin7065 := by
  refine excluded7065 (n := 59) (v := 86241461526) (cofactor_index 105 24 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff7065_25 : (gap A7065 + 2) * Gq ⟨102, 25, 0⟩ < donorMargin7065 := by
  refine excluded7065 (n := 61) (v := 86072990027) (cofactor_index 102 25 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff7065_26 : (gap A7065 + 2) * Gq ⟨98, 26, 0⟩ < donorMargin7065 := by
  refine excluded7065 (n := 63) (v := 86221379585) (cofactor_index 98 26 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff7065_27 : (gap A7065 + 2) * Gq ⟨94, 27, 0⟩ < donorMargin7065 := by
  refine excluded7065 (n := 66) (v := 86183524216) (cofactor_index 94 27 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff7065_28 : (gap A7065 + 2) * Gq ⟨90, 28, 0⟩ < donorMargin7065 := by
  refine excluded7065 (n := 69) (v := 85952531455) (cofactor_index 90 28 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff7065_29 : (gap A7065 + 2) * Gq ⟨84, 29, 0⟩ < donorMargin7065 := by
  refine excluded7065 (n := 67) (v := 86277287360) (cofactor_index 84 29 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff7065_30 : (gap A7065 + 2) * Gq ⟨79, 30, 0⟩ < donorMargin7065 := by
  refine excluded7065 (n := 65) (v := 86020569375) (cofactor_index 79 30 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff7065_31 : (gap A7065 + 2) * Gq ⟨72, 31, 0⟩ < donorMargin7065 := by
  refine excluded7065 (n := 63) (v := 86252707838) (cofactor_index 72 31 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff7065_32 : (gap A7065 + 2) * Gq ⟨65, 32, 0⟩ < donorMargin7065 := by
  refine excluded7065 (n := 61) (v := 86283286710) (cofactor_index 65 32 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff7065_33 : (gap A7065 + 2) * Gq ⟨58, 33, 0⟩ < donorMargin7065 := by
  refine excluded7065 (n := 59) (v := 86147226510) (cofactor_index 58 33 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff7065_34 : (gap A7065 + 2) * Gq ⟨50, 34, 0⟩ < donorMargin7065 := by
  refine excluded7065 (n := 57) (v := 86139670302) (cofactor_index 50 34 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff7065_35 : (gap A7065 + 2) * Gq ⟨41, 35, 0⟩ < donorMargin7065 := by
  refine excluded7065 (n := 55) (v := 86239621314) (cofactor_index 41 35 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff7065_36 : (gap A7065 + 2) * Gq ⟨32, 36, 0⟩ < donorMargin7065 := by
  refine excluded7065 (n := 54) (v := 86191726185) (cofactor_index 32 36 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff7065_37 : (gap A7065 + 2) * Gq ⟨22, 37, 0⟩ < donorMargin7065 := by
  refine excluded7065 (n := 52) (v := 86244263937) (cofactor_index 22 37 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff7065_38 : (gap A7065 + 2) * Gq ⟨19, 38, 0⟩ < donorMargin7065 := by
  refine excluded7065 (n := 51) (v := 84675464220) (cofactor_index 19 38 (by decide)) ?_ (by decide)
  decide +kernel

def cutoff7065 : ℕ → ℕ
  | 0 => 152
  | 1 => 150
  | 2 => 149
  | 3 => 148
  | 4 => 146
  | 5 => 145
  | 6 => 143
  | 7 => 142
  | 8 => 140
  | 9 => 138
  | 10 => 137
  | 11 => 135
  | 12 => 133
  | 13 => 131
  | 14 => 130
  | 15 => 128
  | 16 => 126
  | 17 => 124
  | 18 => 121
  | 19 => 119
  | 20 => 117
  | 21 => 114
  | 22 => 111
  | 23 => 108
  | 24 => 105
  | 25 => 102
  | 26 => 98
  | 27 => 94
  | 28 => 90
  | 29 => 84
  | 30 => 79
  | 31 => 72
  | 32 => 65
  | 33 => 58
  | 34 => 50
  | 35 => 41
  | 36 => 32
  | _ => 22

private theorem reject7065 {a : Jn}
    (capacity : 0 < a.B → donorMargin7065 ≤ (gap A7065 + 2) * Gq a) {b j : ℕ}
    (hp : 0 < b) (hB : b ≤ a.B) (hJ : j ≤ a.J)
    (hr : (gap A7065 + 2) * Gq ⟨b, j, 0⟩ < donorMargin7065) : False :=
  (not_le_of_gt hr) ((capacity (hp.trans_le hB)).trans
    (Nat.mul_le_mul_left _ (dNb hp hB hJ (Nat.zero_le a.C))))

theorem limits7065 {b j c : ℕ}
    (capacity : 0 < b → donorMargin7065 ≤ (gap A7065 + 2) * Gq ⟨b, j, c⟩)
    (top : c ≤ b) (index : j ≤ b + c) : j ≤ 37 ∧ b < cutoff7065 j := by
  have hj : j ≤ 37 := by
    by_contra! h
    exact reject7065 (a := ⟨b, j, c⟩) capacity (by decide : 0 < 19)
      (show 19 ≤ b by omega) (show 38 ≤ j by omega) cutoff7065_38
  have hc : (gap A7065 + 2) * Gq ⟨cutoff7065 j, j, 0⟩ < donorMargin7065 := by
    interval_cases j
    all_goals simp only [cutoff7065]
    · exact cutoff7065_0
    · exact cutoff7065_1
    · exact cutoff7065_2
    · exact cutoff7065_3
    · exact cutoff7065_4
    · exact cutoff7065_5
    · exact cutoff7065_6
    · exact cutoff7065_7
    · exact cutoff7065_8
    · exact cutoff7065_9
    · exact cutoff7065_10
    · exact cutoff7065_11
    · exact cutoff7065_12
    · exact cutoff7065_13
    · exact cutoff7065_14
    · exact cutoff7065_15
    · exact cutoff7065_16
    · exact cutoff7065_17
    · exact cutoff7065_18
    · exact cutoff7065_19
    · exact cutoff7065_20
    · exact cutoff7065_21
    · exact cutoff7065_22
    · exact cutoff7065_23
    · exact cutoff7065_24
    · exact cutoff7065_25
    · exact cutoff7065_26
    · exact cutoff7065_27
    · exact cutoff7065_28
    · exact cutoff7065_29
    · exact cutoff7065_30
    · exact cutoff7065_31
    · exact cutoff7065_32
    · exact cutoff7065_33
    · exact cutoff7065_34
    · exact cutoff7065_35
    · exact cutoff7065_36
    · exact cutoff7065_37
  have hp : 0 < cutoff7065 j := by interval_cases j <;> decide
  exact ⟨hj, Nat.lt_of_not_ge fun hb => reject7065 (a := ⟨b, j, c⟩) capacity hp hb le_rfl hc⟩

-- Exact decidable tariff verifier for ALL admissible (b, j, c)
private def fee7065 (r cnt : ℕ) : ℕ := 83336 * r + 47737 * cnt

private def total7065 (a : Jn) : ℕ :=
  let s := tariffShape a
  fee7065 (R₁ s) (H s ^ 2) + (if a.C = 0 then 0 else fee7065 (2 * R₂ s) s.B) +
    fee7065 (tW (smallCaps7065.wD a).repair (donorCaps.wD a).repair ⟨298836181, 96859624, 44170086⟩)
      (componentCap7065 a) + 4263885177757456805

private theorem total7065_eq (a : Jn) :
    commonFee7065 a + offCommonFee7065 a + nonregularLadderFee7065 = total7065 a := by
  have herr : errors A7065 = 83336 := rfl
  have hgap : gap A7065 = 47737 := rfl
  rw [nonregularLadderFee7065_eq]
  simp only [total7065, commonFee7065, offCommonFee7065, properDegree7065, exact_chart_7065,
    lowFee7065, regularFee7065, herr, hgap, fee7065]

def allLt (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => allLt f n && f n

theorem allLt_sound {f : ℕ → Bool} {n : ℕ} (h : allLt f n = true) :
    ∀ i < n, f i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    simp only [allLt, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact ih h.1 i hlt
    · exact h.2

private def checkB (bLo stop j c cap : ℕ) : Bool :=
  allLt (fun i => Nat.ble (total7065 ⟨bLo + i, j, c⟩) cap) (stop - bLo)

private def checkJ (j : ℕ) : Bool :=
  allLt (fun c =>
    checkB (max c (j - c)) (cutoff7065 j) j c 962044068722619133767) (j / 2 + 1)

private def checkJRange (start len : ℕ) : Bool :=
  allLt (fun i => checkJ (start + i)) len

private theorem checkJRange_sound (start len : ℕ) (h : checkJRange start len = true)
    (j : ℕ) (hlo : start ≤ j) (hhi : j < start + len) :
    ∀ c b, 2 * c ≤ j → c ≤ b → j ≤ b + c → b < cutoff7065 j →
      total7065 ⟨b, j, c⟩ ≤ 962044068722619133767 := by
  have hj_ok : checkJ j = true := by
    have hall := allLt_sound h (j - start) (by omega)
    simpa only [Nat.add_sub_of_le hlo] using hall
  intro c b h2c hcb hjbc hblt
  have hc_ok : checkB (max c (j - c)) (cutoff7065 j) j c 962044068722619133767 = true :=
    allLt_sound hj_ok c (by omega)
  have hb_lo : max c (j - c) ≤ b := max_le hcb (by omega)
  have hble := allLt_sound hc_ok (b - max c (j - c)) (by omega)
  have heq : max c (j - c) + (b - max c (j - c)) = b := Nat.add_sub_of_le hb_lo
  rw [heq] at hble
  exact Nat.le_of_ble_eq_true hble

private theorem tariff_chunk_0 : checkJRange 0 2 = true := by decide +kernel
private theorem tariff_chunk_2 : checkJRange 2 2 = true := by decide +kernel
private theorem tariff_chunk_4 : checkJRange 4 2 = true := by decide +kernel
private theorem tariff_chunk_6 : checkJRange 6 2 = true := by decide +kernel
private theorem tariff_chunk_8 : checkJRange 8 2 = true := by decide +kernel
private theorem tariff_chunk_10 : checkJRange 10 2 = true := by decide +kernel
private theorem tariff_chunk_12 : checkJRange 12 2 = true := by decide +kernel
private theorem tariff_chunk_14 : checkJRange 14 2 = true := by decide +kernel
private theorem tariff_chunk_16 : checkJRange 16 2 = true := by decide +kernel
private theorem tariff_chunk_18 : checkJRange 18 2 = true := by decide +kernel
private theorem tariff_chunk_20 : checkJRange 20 2 = true := by decide +kernel
private theorem tariff_chunk_22 : checkJRange 22 2 = true := by decide +kernel
private theorem tariff_chunk_24 : checkJRange 24 2 = true := by decide +kernel
private theorem tariff_chunk_26 : checkJRange 26 2 = true := by decide +kernel
private theorem tariff_chunk_28 : checkJRange 28 2 = true := by decide +kernel
private theorem tariff_chunk_30 : checkJRange 30 2 = true := by decide +kernel
private theorem tariff_chunk_32 : checkJRange 32 2 = true := by decide +kernel
private theorem tariff_chunk_34 : checkJRange 34 2 = true := by decide +kernel
private theorem tariff_chunk_36 : checkJRange 36 2 = true := by decide +kernel

theorem list_tariff_7065 (a : Jn)
    (capacity : 0 < a.B → donorMargin7065 ≤ (gap A7065 + 2) * Gq a)
    (top_index : 2 * a.C ≤ a.J) (top_total : a.C ≤ a.B) (index_total : a.J ≤ a.B + a.C) :
    commonFee7065 a + offCommonFee7065 a + nonregularLadderFee7065 < gap A7065 * (uncondListCap7065 + 1) := by
  rcases a with ⟨b, j, c⟩
  obtain ⟨hj, hb⟩ := limits7065 capacity top_total index_total
  rw [total7065_eq]
  have hle : total7065 ⟨b, j, c⟩ ≤ 962044068722619133767 := by
    have hspec : ∀ j ≤ 37, ∀ c b, 2 * c ≤ j → c ≤ b → j ≤ b + c → b < cutoff7065 j →
        total7065 ⟨b, j, c⟩ ≤ 962044068722619133767 := by
      intro j hj
      match j with
      | 0 => exact checkJRange_sound 0 2 tariff_chunk_0 0 (by omega) (by omega)
      | 1 => exact checkJRange_sound 0 2 tariff_chunk_0 1 (by omega) (by omega)
      | 2 => exact checkJRange_sound 2 2 tariff_chunk_2 2 (by omega) (by omega)
      | 3 => exact checkJRange_sound 2 2 tariff_chunk_2 3 (by omega) (by omega)
      | 4 => exact checkJRange_sound 4 2 tariff_chunk_4 4 (by omega) (by omega)
      | 5 => exact checkJRange_sound 4 2 tariff_chunk_4 5 (by omega) (by omega)
      | 6 => exact checkJRange_sound 6 2 tariff_chunk_6 6 (by omega) (by omega)
      | 7 => exact checkJRange_sound 6 2 tariff_chunk_6 7 (by omega) (by omega)
      | 8 => exact checkJRange_sound 8 2 tariff_chunk_8 8 (by omega) (by omega)
      | 9 => exact checkJRange_sound 8 2 tariff_chunk_8 9 (by omega) (by omega)
      | 10 => exact checkJRange_sound 10 2 tariff_chunk_10 10 (by omega) (by omega)
      | 11 => exact checkJRange_sound 10 2 tariff_chunk_10 11 (by omega) (by omega)
      | 12 => exact checkJRange_sound 12 2 tariff_chunk_12 12 (by omega) (by omega)
      | 13 => exact checkJRange_sound 12 2 tariff_chunk_12 13 (by omega) (by omega)
      | 14 => exact checkJRange_sound 14 2 tariff_chunk_14 14 (by omega) (by omega)
      | 15 => exact checkJRange_sound 14 2 tariff_chunk_14 15 (by omega) (by omega)
      | 16 => exact checkJRange_sound 16 2 tariff_chunk_16 16 (by omega) (by omega)
      | 17 => exact checkJRange_sound 16 2 tariff_chunk_16 17 (by omega) (by omega)
      | 18 => exact checkJRange_sound 18 2 tariff_chunk_18 18 (by omega) (by omega)
      | 19 => exact checkJRange_sound 18 2 tariff_chunk_18 19 (by omega) (by omega)
      | 20 => exact checkJRange_sound 20 2 tariff_chunk_20 20 (by omega) (by omega)
      | 21 => exact checkJRange_sound 20 2 tariff_chunk_20 21 (by omega) (by omega)
      | 22 => exact checkJRange_sound 22 2 tariff_chunk_22 22 (by omega) (by omega)
      | 23 => exact checkJRange_sound 22 2 tariff_chunk_22 23 (by omega) (by omega)
      | 24 => exact checkJRange_sound 24 2 tariff_chunk_24 24 (by omega) (by omega)
      | 25 => exact checkJRange_sound 24 2 tariff_chunk_24 25 (by omega) (by omega)
      | 26 => exact checkJRange_sound 26 2 tariff_chunk_26 26 (by omega) (by omega)
      | 27 => exact checkJRange_sound 26 2 tariff_chunk_26 27 (by omega) (by omega)
      | 28 => exact checkJRange_sound 28 2 tariff_chunk_28 28 (by omega) (by omega)
      | 29 => exact checkJRange_sound 28 2 tariff_chunk_28 29 (by omega) (by omega)
      | 30 => exact checkJRange_sound 30 2 tariff_chunk_30 30 (by omega) (by omega)
      | 31 => exact checkJRange_sound 30 2 tariff_chunk_30 31 (by omega) (by omega)
      | 32 => exact checkJRange_sound 32 2 tariff_chunk_32 32 (by omega) (by omega)
      | 33 => exact checkJRange_sound 32 2 tariff_chunk_32 33 (by omega) (by omega)
      | 34 => exact checkJRange_sound 34 2 tariff_chunk_34 34 (by omega) (by omega)
      | 35 => exact checkJRange_sound 34 2 tariff_chunk_34 35 (by omega) (by omega)
      | 36 => exact checkJRange_sound 36 2 tariff_chunk_36 36 (by omega) (by omega)
      | 37 => exact checkJRange_sound 36 2 tariff_chunk_36 37 (by omega) (by omega)
      | _ + 38 => omega
    exact hspec j hj c b top_index top_total index_total hb
  exact hle.trans_lt (by decide)

/-- **Unconditional Zero-Gap `ScalarList` Theorem at `70.65` (`A = 178,808`)**:
`CJ0.ScalarList 178808 20153006446207745` (`<= 20154 T`),
powered by Order-2 `small7065`, `P5_8.bo8`, and `nonregular_ladder_7065`. -/
theorem scalar_list_7065_unconditional : CJ0.ScalarList A7065 uncondListCap7065 := by
  change i4.axW A7065 uncondListCap7065
  classical
  intro w
  have hfin : (close A7065 w).Finite :=
    ReedSolomon.closePolynomialSet_finite node w (show k ≤ A7065 from agreement_ok_7065.gt_degree)
  obtain ⟨Q, hQ, hroot⟩ := small_equation_7065 w
  obtain ⟨d⟩ := companion_exists_7065 w Q hQ hroot
  obtain ⟨F, hF⟩ := factor_charts_7065 hQ d
  let T := hfin.toFinset
  let commonMarks := T.filter fun f => differentialSpecialization d.common f = 0
  let offCommon := T.filter fun f => differentialSpecialization d.common f ≠ 0
  let U := offCommon.filter (ae8 Q)
  let V := offCommon.filter fun f => ¬ ae8 Q f
  have ht (f : Polynomial K) (hf : f ∈ T) : f ∈ close A7065 w := hfin.mem_toFinset.mp hf
  have hs (f : Polynomial K) (hf : f ∈ offCommon) : f ∈ close A7065 w := ht f (mem_filter.mp hf).1
  have hz := common_count_7065 (T := commonMarks) (fun f hf => ht f (mem_filter.mp hf).1)
    d.common_ne d.allocation (fun _ hf => (mem_filter.mp hf).2)
  have hu := off_common_count_7065 hQ.1 d (F := F) (T := U) (fun f hf => hs f (mem_filter.mp hf).1)
    (fun f hf => hF f (hs f (mem_filter.mp hf).1) (mem_filter.mp hf).2
      (mem_filter.mp (mem_filter.mp hf).1).2)
  have hv := nonregular_ladder_7065 (T := V) (fun f hf => hs f (mem_filter.mp hf).1)
    hQ (fun f hf => ⟨hroot f (hs f (mem_filter.mp hf).1), (mem_filter.mp hf).2⟩)
  have hzs : commonMarks.card + offCommon.card = T.card := card_filter_add_card_filter_not ..
  have huv : U.card + V.card = offCommon.card := card_filter_add_card_filter_not ..
  have hcard : gap A7065 * T.card < gap A7065 * (uncondListCap7065 + 1) := by
    rw [← hzs, ← huv, ← add_assoc, Nat.mul_add, Nat.mul_add]
    exact (Nat.add_le_add (Nat.add_le_add hz hu) hv).trans_lt
      (list_tariff_7065 _ d.allocation.capacity d.allocation.top_index
        d.allocation.top_total d.allocation.index_total)
  exact ⟨hfin, by
    rw [Set.ncard_eq_toFinset_card _ hfin]
    by_contra! h
    exact (Nat.not_lt_of_ge (Nat.mul_le_mul_left (gap A7065) (Nat.succ_le_of_lt h))) hcard⟩

/-- Clean common-factor cutoff hypothesis (`b <= 10, j <= 20`) representing a future
height-2 symbolic-power bound for Order-3 `donor7065`. -/
def CommonCutoff7065 : Prop :=
  ∀ (w : Node → K) (Q : Equation), ato small7065 Q →
    (∀ f ∈ close A7065 w, differentialSpecialization Q f = 0) →
    ∃ d : Companion7065 Q w, (caps d.common).B ≤ 10 ∧ (caps d.common).J ≤ 20

private def checkCond : Bool :=
  allLt (fun j =>
    allLt (fun c =>
      checkB (max c (j - c)) 11 j c 87164999028150615916) (j / 2 + 1)) 21

private theorem checkCond_true : checkCond = true := by decide +kernel

/-- **Conditional `<= 2,150 T` `ScalarList` Theorem at `70.65` (`A = 178,808`)**:
Under `CommonCutoff7065`, certifies `CJ0.ScalarList 178808 2150000000000000`
(exact max `1825942120957551` <= `2,150,000,000,000,000`), matching
`Koala7065.Switch.nominalListCap7065` directly! -/
theorem scalar_list_7065_of_common_cap (hCut : CommonCutoff7065) :
    CJ0.ScalarList A7065 nominalListCap7065 := by
  change i4.axW A7065 nominalListCap7065
  classical
  intro w
  have hfin : (close A7065 w).Finite :=
    ReedSolomon.closePolynomialSet_finite node w (show k ≤ A7065 from agreement_ok_7065.gt_degree)
  obtain ⟨Q, hQ, hroot⟩ := small_equation_7065 w
  obtain ⟨d, hB10, hJ20⟩ := hCut w Q hQ hroot
  obtain ⟨F, hF⟩ := factor_charts_7065 hQ d
  let T := hfin.toFinset
  let commonMarks := T.filter fun f => differentialSpecialization d.common f = 0
  let offCommon := T.filter fun f => differentialSpecialization d.common f ≠ 0
  let U := offCommon.filter (ae8 Q)
  let V := offCommon.filter fun f => ¬ ae8 Q f
  have ht (f : Polynomial K) (hf : f ∈ T) : f ∈ close A7065 w := hfin.mem_toFinset.mp hf
  have hs (f : Polynomial K) (hf : f ∈ offCommon) : f ∈ close A7065 w := ht f (mem_filter.mp hf).1
  have hz := common_count_7065 (T := commonMarks) (fun f hf => ht f (mem_filter.mp hf).1)
    d.common_ne d.allocation (fun _ hf => (mem_filter.mp hf).2)
  have hu := off_common_count_7065 hQ.1 d (F := F) (T := U) (fun f hf => hs f (mem_filter.mp hf).1)
    (fun f hf => hF f (hs f (mem_filter.mp hf).1) (mem_filter.mp hf).2
      (mem_filter.mp (mem_filter.mp hf).1).2)
  have hv := nonregular_ladder_7065 (T := V) (fun f hf => hs f (mem_filter.mp hf).1)
    hQ (fun f hf => ⟨hroot f (hs f (mem_filter.mp hf).1), (mem_filter.mp hf).2⟩)
  have hzs : commonMarks.card + offCommon.card = T.card := card_filter_add_card_filter_not ..
  have huv : U.card + V.card = offCommon.card := card_filter_add_card_filter_not ..
  have htot : commonFee7065 (caps d.common) + offCommonFee7065 (caps d.common) + nonregularLadderFee7065 ≤
      87164999028150615916 := by
    rw [total7065_eq]
    have hj_ok := allLt_sound checkCond_true (caps d.common).J (by omega)
    have hc_ok := allLt_sound hj_ok (caps d.common).C (by have := d.allocation.top_index; omega)
    have hblo : max (caps d.common).C ((caps d.common).J - (caps d.common).C) ≤ (caps d.common).B :=
      max_le d.allocation.top_total (by have := d.allocation.index_total; omega)
    have hble := allLt_sound hc_ok
      ((caps d.common).B - max (caps d.common).C ((caps d.common).J - (caps d.common).C))
      (by omega)
    have heq : max (caps d.common).C ((caps d.common).J - (caps d.common).C) +
        ((caps d.common).B - max (caps d.common).C ((caps d.common).J - (caps d.common).C)) =
        (caps d.common).B := Nat.add_sub_of_le hblo
    rw [heq] at hble
    exact Nat.le_of_ble_eq_true hble
  have hcard : gap A7065 * T.card < gap A7065 * (nominalListCap7065 + 1) := by
    rw [← hzs, ← huv, ← add_assoc, Nat.mul_add, Nat.mul_add]
    exact (Nat.add_le_add (Nat.add_le_add hz hu) hv).trans_lt (htot.trans_lt (by decide))
  exact ⟨hfin, by
    rw [Set.ncard_eq_toFinset_card _ hfin]
    by_contra! h
    exact (Nat.not_lt_of_ge (Nat.mul_le_mul_left (gap A7065) (Nat.succ_le_of_lt h))) hcard⟩

end
end CompanionAndScalarList7065

end Koala7065.HybridScalar

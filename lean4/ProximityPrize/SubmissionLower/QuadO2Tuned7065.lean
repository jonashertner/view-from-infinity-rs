import ProximityPrize.SubmissionLower.QuadO2Escape7065

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

/-!
# Parametric `O(1)` Order-2 2-Pole `Tuned` Donor & Escape Engine (`QuadO2Tuned7065.lean`)

Provides a 100% parametric (in `H_fam`, `A_fam`, `h`, `e_use`) Order-2 2-pole `Tuned` donor
and `ClearAxes` / `Lock` escape engine for KoalaBear `70.65` (`H_fam = 35599`, `A_fam = 178808`)
and beyond:
1. `Band`: Exact Plucker window gain `Band.Earn` and `Band.ticket` -> `Koala7054.Contact.Budget`.
2. `Fast`: `O(1)` closed-form fourth-difference stencil evaluators `Fast.card`, `Fast.nodes`,
   and `Fast.bonus`, enabling `< 5 ms` `decide +kernel` certification of `d2 = 4,500..9,000`
   low-`w2` (`28%..30% d2`) 2-pole `Tuned_O2` boxes.
3. `dense5` / `rounded_window5` / `Tuned5.away` / `O2BandCert`:
   - Parametric `mark5`, `dense5`, `spend5` (supporting direct step `e_use in {e3 - 1, e3}`),
   - Convexity-based interval certification `O2BandCert.valid` checking ONLY endpoints `(lo, hi)`
     to produce `Tuned (dense5 M F Γ (cutBox p.D p.w p.A) p.B p.e p.m) p.D p.w p.A p.B p.g p.g`
     and unconditional escape `¬ baseOf (dense5 ...) W` on every 3-fold prime `W` with
     `Axes (liftIdeal W) x y`, `movingAt (liftIdeal W) 2`, and `OpenThree (liftIdeal W)`.
-/

namespace Koala7065.QuadO2Tuned

noncomputable section

open Finset
open Koala7000.TriNodeRank Koala7000.Plucker
open Koala7054.Columns
open Koala7065.QuadO2Escape.Cols
open scoped BigOperators

/-! ### Section 1: Exact Plucker Window Band Gain (`Band`) -/

namespace Band

variable {D w q k s b r a τ x M u : ℕ}
variable {g f i z A B t n h j l y v : ℕ} {θ : ℤ}

def block (θ x : ℤ) : ℤ := let y : ℤ := x.toNat; y * (2 * θ + y - 1)
def cube (θ x : ℤ) : ℤ := let y : ℤ := x.toNat; y * (y + 1) * (3 * θ + y - 1)

lemma diff (θ x : ℤ) :
    cube θ x - cube θ (x - 1) = 3 * block θ x := by
  unfold cube block
  dsimp
  by_cases hx : 0 < x
  · rw [Int.toNat_of_nonneg (show 0 ≤ x by omega),
      Int.toNat_of_nonneg (show 0 ≤ x - 1 by omega)]
    ring
  simp [show x.toNat = 0 by omega, show (x - 1).toNat = 0 by omega]

lemma slice (θ x : ℤ) (n : ℕ) :
    3 * (∑ i ∈ range n, block θ (x - i)) = cube θ x - cube θ (x - n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, ← diff]
    push_cast
    rw [← sub_sub]
    ring

def term (θ : ℤ) (n t a b k : ℕ) : ℤ :=
  if t ≤ k ∧ k + a < n + b then θ + k - t else 0

lemma term_sum (θ : ℤ) (n t a b : ℕ) (hs : b ≤ a) :
    2 * (∑ k ∈ range n, term θ n t a b k) = block θ (n + b - a - t : ℤ) := by
  have he : ((range n).filter fun k => t ≤ k ∧ k + a < n + b) = Ico t (n + b - a) := by
    ext k; simp only [mem_filter, mem_range, mem_Ico]; omega
  unfold term block
  rw [← Finset.sum_filter, he, Finset.sum_Ico_eq_sum_range]
  rw [show ((n : ℤ) + b - a - t).toNat = n + b - a - t by omega]
  have h (x : ℕ) : θ + ↑(t + x) - t = θ + 1 * x := by push_cast; ring
  simp only [h]
  rw [affine_sum]
  ring

def cutoff (D w q s : ℕ) : ℕ := w + (D + w) - q - s
def start (D w A q s l : ℕ) : ℤ := A + 1 + (cutoff D w q s : ℤ) - q - w - l
def localGain (D w g A s l q k : ℕ) : ℤ :=
  (if cutoff D w q s ≤ k then
    (start D w A q s l + k - cutoff D w q s) *
      ((cCount w w (w / 2) (D + w) q k : ℤ) - rCount w (D + w) g q k) else 0)
  - (↑(k - (w + l) - q : ℕ) : ℤ) * cCount w w (w / 2) (D + w) q k

lemma local_le (hq : q ≤ D) (hh : D + s + l ≤ A + 1 + w) (hA : D ≤ A + 1) :
    localGain D w g A s l q k ≤
      (A + 1 + (↑(k - (w + l) : ℕ) : ℤ) - q) * uCount w w (w / 2) (D + w) g q k
      - (↑(k - (w + l) - q : ℕ) : ℤ) * cCount w w (w / 2) (D + w) q k := by
  have hp : 0 ≤ (A : ℤ) + 1 + ↑(k - (w + l) : ℕ) - q := by
    by_cases h : cutoff D w q s ≤ k
    · unfold cutoff at h; omega
    omega
  unfold localGain
  refine sub_le_sub ?_ le_rfl
  split
  next hk =>
    have hl : 0 ≤ start D w A q s l + k - cutoff D w q s := by
      unfold start cutoff at *; omega
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hl)
      (mul_le_mul_of_nonneg_right (show (start D w A q s l + k - cutoff D w q s) ≤
        (A : ℤ) + 1 + ↑(k - (w + l) : ℕ) - q by unfold start; omega) (Int.ofNat_nonneg _))
    unfold uCount; omega
  exact mul_nonneg hp (Int.ofNat_nonneg _)

lemma at_grade (hh : D + s + l ≤ A + 1 + w) (hA : D ≤ A + 1) :
    (∑ q ∈ range (D + 1), localGain D w g A s l q k) ≤
      ((A : ℤ) + 1) * gradeU D w w (w / 2) (D + w) g k - gradeG D w w (w / 2) (D + w) g k := by
  have h := Int.ofNat_le.mpr (grade_dual D w w (w / 2) (D + w) g k (k - (w + l)))
  rw [gradeNum] at h
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum] at h
  rw [le_sub_iff_add_le]
  apply le_of_add_le_add_right (a := (↑(k - (w + l) : ℕ) : ℤ) * gradeU D w w (w / 2) (D + w) g k)
  rw [add_assoc]
  refine (add_le_add le_rfl h).trans ?_
  unfold gradeU
  rw [Nat.cast_sum, ← sum_add_distrib, ← sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
    ← sum_add_distrib]
  apply sum_le_sum
  intro q hq
  refine (add_le_add (local_le (Nat.le_of_lt_succ (mem_range.mp hq)) hh hA) le_rfl).trans_eq ?_
  ring

def zone (q : ℕ) : Finset (ℕ × ℕ) :=
  ((range (q + 1)) ×ˢ (range (q + 1))).filter fun yz => yz.1 + yz.2 ≤ q

lemma zone_mem {p : ℕ × ℕ} : p ∈ zone q ↔ p.1 + p.2 ≤ q := by
  simp only [zone, mem_filter, mem_product, mem_range]; omega

lemma row_eq :
    rCount w (D + w) g q k =
    ∑ p ∈ zone q, if p.1 + q + k + 2 * p.2 < w + (D + w) + 3 * min p.2 g then 1 else 0 := by
  rw [← sum_filter]
  simp [rCount, zone, filter_filter]

lemma col_sum (θ : ℤ) (ht : w ≤ t) :
    (if t ≤ k then (θ + k - t) * (cCount w w (w / 2) (D + w) q k : ℤ) else 0) =
    ∑ p ∈ layer q w, term θ (w + (D + w)) t (depth p) 0 k := by
  rw [cols, Nat.cast_sum, Finset.mul_sum]
  split
  next h =>
    apply Finset.sum_congr rfl
    intro p _
    simp [term, h, activeCol, le_trans (ht.trans h) (Nat.le_add_right k (depth p)), mul_ite]
  next h => simp [term, h]

lemma row_sum (θ : ℤ) (t : ℕ) :
    (if t ≤ k then (θ + k - t) * (rCount w (D + w) g q k : ℤ) else 0) =
    ∑ p ∈ zone q, term θ (w + (D + w)) t (p.1 + q + 2 * p.2) (3 * min p.2 g) k := by
  rw [row_eq, Nat.cast_sum, Finset.mul_sum]
  split
  next h =>
    apply Finset.sum_congr rfl
    intro p _
    rw [show p.1 + q + k + 2 * p.2 = k + (p.1 + q + 2 * p.2) by omega]
    simp [term, h, mul_ite]
  next h => simp [term, h]

lemma pen_sum (ht : w ≤ t) :
    (↑(k - t : ℕ) : ℤ) * cCount w w (w / 2) (D + w) q k =
    ∑ p ∈ layer q w, term 0 (w + (D + w)) t (depth p) 0 k := by
  rw [← col_sum _ ht]
  split
  next h => rw [Nat.cast_sub h, zero_add]
  next h => simp [Nat.sub_eq_zero_of_le (le_of_not_ge h)]

lemma expand (hs : s ≤ w) (hq : q ≤ D) :
    localGain D w g A s l q k =
    (∑ p ∈ layer q w, term (start D w A q s l) (w + (D + w)) (cutoff D w q s) (depth p) 0 k)
    - (∑ p ∈ zone q, term (start D w A q s l) (w + (D + w)) (cutoff D w q s)
      (p.1 + q + 2 * p.2) (3 * min p.2 g) k)
    - (∑ p ∈ layer q w, term 0 (w + (D + w)) (w + l + q) (depth p) 0 k) := by
  have ht : w ≤ cutoff D w q s := by unfold cutoff; omega
  rw [← col_sum _ ht, ← row_sum, ← pen_sum (by omega : w ≤ w + l + q)]
  unfold localGain
  rw [Nat.sub_sub]
  split <;> ring

def stack (θ ξ : ℤ) (q w : ℕ) : ℤ := ∑ p ∈ layer q w, block θ (ξ - p.1 - p.2)
def bank (θ : ℤ) (q s g : ℕ) : ℤ := ∑ p ∈ zone q, block θ ((s : ℤ) - 2 * p.2 + 3 * min p.2 g - p.1)

lemma col_stack (θ : ℤ) (n t w q : ℕ) :
    2 * (∑ k ∈ range n, ∑ p ∈ layer q w, term θ n t (depth p) 0 k) =
      stack θ ((n : ℤ) - t) q w := by
  rw [sum_comm, Finset.mul_sum]
  apply sum_congr rfl
  intro p _
  rw [term_sum θ _ _ _ _ (Nat.zero_le _)]
  congr 1
  unfold depth
  push_cast
  ring

lemma row_stack (θ : ℤ) (hs : s ≤ w) (hq : q ≤ D) :
    2 * (∑ k ∈ range (w + (D + w)), ∑ p ∈ zone q,
      term θ (w + (D + w)) (cutoff D w q s) (p.1 + q + 2 * p.2) (3 * min p.2 g) k) =
      bank θ q s g := by
  rw [sum_comm, Finset.mul_sum]
  apply sum_congr rfl
  intro p hp
  rw [zone_mem] at hp
  rw [term_sum θ _ _ _ _ (by omega)]
  congr 1
  unfold cutoff
  omega

lemma local_stack (hs : s ≤ w) (hq : q ≤ D) :
    2 * (∑ k ∈ range (w + (D + w)), localGain D w g A s l q k) =
      stack (start D w A q s l) ((q : ℤ) + s) q w -
      bank (start D w A q s l) q s g - stack 0 ((D : ℤ) + w - q - l) q w := by
  simp only [expand hs hq, Finset.sum_sub_distrib, mul_sub]
  rw [col_stack, row_stack _ hs hq, col_stack]
  rw [show (↑(w + (D + w)) : ℤ) - cutoff D w q s = (q : ℤ) + s by unfold cutoff; omega,
    show (↑(w + (D + w)) : ℤ) - (w + l + q : ℕ) = (D : ℤ) + w - q - l by omega]

def poly (θ x : ℤ) : ℤ := x * (x + 1) * (3 * θ + x - 1)
def series (θ x y : ℤ) (n : ℕ) : ℤ :=
  let a : ℤ := n
  let c := a * (a - 1)
  12 * a * poly θ x + 6 * y * c * (3 * x * x + 6 * θ * x + 3 * θ - 1)
    + 6 * y * y * (x + θ) * c * (2 * a - 1) + 3 * y * y * y * c * c

lemma series_sum (θ x y : ℤ) (n : ℕ) :
    12 * (∑ i ∈ range n, poly θ (x + y * i)) = series θ x y n := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    unfold series poly
    push_cast
    ring

def rampDown (θ x : ℤ) (r n : ℕ) : ℤ :=
  series θ x (-↑r) (min n ((x + (r : ℤ) - 1).toNat / r))
def rampUp (θ x : ℤ) (r n : ℕ) : ℤ :=
  rampDown θ (x + r * ((n : ℤ) - 1)) r n

lemma down (θ x : ℤ) (hr : r = 1 ∨ r = 2) (n : ℕ) :
    12 * (∑ i ∈ range n, cube θ (x - r * i)) = rampDown θ x r n := by
  let k := min n ((x + (r : ℤ) - 1).toNat / r)
  have hk : k ≤ n := min_le_left _ _
  rw [← sum_subset (range_mono hk) (f := fun i : ℕ => cube θ (x - r * i)) ?_]
  · rw [rampDown, ← series_sum]
    apply congrArg (fun z : ℤ => 12 * z)
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    have ha : 0 ≤ x - r * i := by unfold k at hi; rcases hr with rfl | rfl <;> norm_num at * <;> omega
    unfold cube poly
    dsimp
    rw [Int.toNat_of_nonneg ha]
    ring
  intro i hi hb
  rw [mem_range] at hi hb
  have ha : (x - r * i).toNat = 0 := by unfold k at hb; rcases hr with rfl | rfl <;> norm_num at * <;> omega
  simp [cube, ha]

lemma up (θ x : ℤ) (hr : r = 1 ∨ r = 2) (n : ℕ) :
    12 * (∑ i ∈ range n, cube θ (x + r * i)) = rampUp θ x r n := by
  rw [rampUp, ← down _ _ hr, ← Finset.sum_range_reflect (f := fun i => cube θ (x + r * i))]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  congr 1
  rw [Nat.cast_sub (by omega : i ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n)]
  push_cast
  ring

lemma level {R : Type} [AddCommMonoid R] (q w : ℕ) (f : ℕ × ℕ → R) :
    ∑ p ∈ layer q w, f p =
    ∑ i ∈ range (min q (w / 2) + 1), ∑ j ∈ range (min q (w - i) + 1 - i), f (i + j, i) := by
  rw [Finset.sum_sigma']
  refine sum_bij (fun p _ => ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    rw [layer_mem] at hp
    simp only [mem_sigma, mem_range]; omega
  · rintro ⟨i, j⟩ hi ⟨a, b⟩ ha he
    rw [layer_mem] at hi ha
    have h1 : j = b := congrArg Sigma.fst he
    have h2 : i - j = a - b := congrArg (fun t => t.2) he
    simp only [Prod.mk.injEq]; simp only at hi ha; omega
  · rintro ⟨i, j⟩ hp
    simp only [mem_sigma, mem_range] at hp
    exact ⟨(i + j, i), by rw [layer_mem]; simp only; omega, by simp⟩
  intro p hp
  rw [layer_mem] at hp
  simp [Nat.add_sub_of_le hp.1]

lemma zone_by {R : Type} [AddCommMonoid R] (q : ℕ) (f : ℕ × ℕ → R) :
    ∑ p ∈ zone q, f p = ∑ i ∈ range (q + 1), ∑ j ∈ range (q + 1 - i), f (j, i) := by
  rw [Finset.sum_sigma']
  refine sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · intro p hp
    rw [zone_mem] at hp
    simp only [mem_sigma, mem_range]; omega
  · rintro ⟨i, j⟩ _ ⟨a, b⟩ _ he
    have h1 : j = b := congrArg Sigma.fst he
    have h2 : i = a := congrArg (fun t => t.2) he
    rw [h1, h2]
  · rintro ⟨i, j⟩ hp
    simp only [mem_sigma, mem_range] at hp
    exact ⟨(j, i), by rw [zone_mem]; simp only; omega, rfl⟩
  intros; rfl

lemma compressed (θ ξ : ℤ) (q w : ℕ) :
    3 * stack θ ξ q w =
    ∑ i ∈ range (min q (w / 2) + 1),
      (cube θ (ξ - 2 * i) - cube θ (ξ - i - 1 - min q (w - i))) := by
  rw [stack, level, Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  have he (j : ℕ) : ξ - ↑(i + j) - i = ξ - 2 * i - j := by push_cast; ring
  simp only [he]
  rw [slice]
  congr 2
  omega

lemma deposits (θ : ℤ) (q s g : ℕ) :
    3 * bank θ q s g =
    ∑ i ∈ range (q + 1),
      (cube θ ((s : ℤ) - 2 * i + 3 * min i g) - cube θ ((s : ℤ) - q - 1 - i + 3 * min i g)) := by
  rw [bank, zone_by, Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  dsimp
  rw [slice]
  congr 2
  omega

lemma portions {m : ℕ} (hm : m ≤ n) {F G H : ℕ → ℤ}
    (hg : ∀ i < m, F i = G i) (hh : ∀ i < n - m, F (m + i) = H i) :
    (∑ i ∈ range n, F i) = (∑ i ∈ range m, G i) + ∑ i ∈ range (n - m), H i := by
  calc
    _ = ∑ i ∈ range (m + (n - m)), F i := by rw [Nat.add_sub_of_le hm]
    _ = _ := by
      rw [sum_range_add]
      exact congrArg₂ (· + ·) (sum_congr rfl (fun i hi => hg i (mem_range.mp hi)))
        (sum_congr rfl (fun i hi => hh i (mem_range.mp hi)))

def shelf (θ ξ : ℤ) (q w : ℕ) : ℤ :=
  let n := min q (w / 2) + 1
  let j := min n (w + 1 - q)
  rampDown θ ξ 2 n - (rampDown θ (ξ - q - 1) 1 j + (12 : ℤ) * (n - j : ℕ) * cube θ (ξ - w - 1))

lemma shelf_sum (θ ξ : ℤ) (q w : ℕ) :
    36 * stack θ ξ q w = shelf θ ξ q w := by
  let n := min q (w / 2) + 1
  let j := min n (w + 1 - q)
  have hx :
      (∑ i ∈ range n, cube θ (ξ - i - 1 - min q (w - i))) =
        (∑ i ∈ range j, cube θ (ξ - q - 1 - (1 : ℕ) * i)) +
          ∑ _i ∈ range (n - j), cube θ (ξ - w - 1) := by
    refine portions (min_le_left _ _) ?_ ?_
    · intro i hi
      unfold j n at hi
      congr 1
      norm_num; omega
    intro i hi
    unfold j n at hi
    congr 1
    unfold n
    omega
  rw [show (36 : ℤ) = 12 * 3 by decide, mul_assoc, compressed, sum_sub_distrib, hx, mul_sub, mul_add]
  have hr := down θ ξ (by decide : (2 : ℕ) = 1 ∨ (2 : ℕ) = 2) n
  norm_num only [Nat.cast_ofNat] at hr
  rw [hr, down θ _ (by decide : (1 : ℕ) = 1 ∨ (1 : ℕ) = 2), sum_const, card_range, nsmul_eq_mul,
    ← mul_assoc]
  rfl

def vault (θ : ℤ) (q s g : ℕ) : ℤ :=
  let j := min (q + 1) (g + 1)
  let k := q + 1 - j
  rampUp θ s 1 j - rampUp θ ((s : ℤ) - q - 1) 2 j +
    (rampDown θ ((s : ℤ) - 2 * j + 3 * g) 2 k - rampDown θ ((s : ℤ) - q - 1 - j + 3 * g) 1 k)

lemma vault_sum (θ : ℤ) (q s g : ℕ) :
    36 * bank θ q s g = vault θ q s g := by
  let j := min (q + 1) (g + 1)
  let k := q + 1 - j
  have hx :
      (∑ i ∈ range (q + 1),
      (cube θ ((s : ℤ) - 2 * i + 3 * min i g) - cube θ ((s : ℤ) - q - 1 - i + 3 * min i g))) =
      (∑ i ∈ range j, (cube θ ((s : ℤ) + ↑(1 : ℕ) * i) - cube θ ((s : ℤ) - q - 1 + ↑(2 : ℕ) * i))) +
      ∑ i ∈ range k, (cube θ ((s : ℤ) - 2 * j + 3 * g - ↑(2 : ℕ) * i) -
        cube θ ((s : ℤ) - q - 1 - j + 3 * g - ↑(1 : ℕ) * i)) := by
    refine portions (min_le_left _ _) ?_ ?_
    · intro i hi
      rw [min_eq_left (by omega : i ≤ g)]
      norm_num
      congr 2 <;> ring
    intro i hi
    rw [min_eq_right (by omega : g ≤ min (q + 1) (g + 1) + i)]
    unfold j
    push_cast
    congr 2 <;> ring
  rw [show (36 : ℤ) = 12 * 3 by decide, mul_assoc, deposits, hx, mul_add,
    sum_sub_distrib, sum_sub_distrib, mul_sub, mul_sub, up _ _ (by decide), up _ _ (by decide),
    down _ _ (by decide), down _ _ (by decide)]
  rfl

def line (D w g A s l q : ℕ) : ℤ :=
  let θ := start D w A q s l
  shelf θ ((q : ℤ) + s) q w - vault θ q s g - shelf 0 ((D : ℤ) + w - q - l) q w

def amount (D w g A s l : ℕ) : ℤ := tally (line D w g A s l) (D + 1)

lemma line_eq (hs : s ≤ w) (hq : q ≤ D) :
    line D w g A s l q = 72 * ∑ k ∈ range (w + (D + w)), localGain D w g A s l q k := by
  rw [show (72 : ℤ) = 36 * 2 by decide, mul_assoc, local_stack hs hq, mul_sub, mul_sub,
    shelf_sum, vault_sum, shelf_sum]
  rfl

def Earn (D w g A : ℕ) (a : ℤ) : Prop :=
  a ≤ 72 * (((A : ℤ) + 1) * pluckerU D w w (w / 2) (D + w) g - pluckerG D w w (w / 2) (D + w) g)

lemma earn (hs : s ≤ w) (hh : D + s + l ≤ A + 1 + w) (hA : D ≤ A + 1) :
    Earn D w g A (amount D w g A s l) := by
  rw [Earn, amount, tally_eq, pluckerU, pluckerG, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  have he : ∀ q ∈ range (D + 1), line D w g A s l q =
      72 * ∑ k ∈ range (w + (D + w)), localGain D w g A s l q k :=
    fun _ hq => line_eq hs (Nat.le_of_lt_succ (mem_range.mp hq))
  rw [sum_congr rfl he, ← Finset.mul_sum, sum_comm]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => at_grade hh hA) (by decide)

def ticket (C : Table) (F : ℤ) (N S T v k h A B : ℕ) (a b : ℤ) : ℤ :=
  3 * ((A : ℤ) + 1) * (B + 1) * net C F N S T v k + (B + 1 : ℤ) * h * a + (A + 1 : ℤ) * h * b

lemma budget {S T : ℕ} {ρ σ : ℤ}
    (hw : w ≤ D) (hs : 2 * w ≤ S) (ha : Earn D w g A ρ) (hb : Earn D w f B σ)
    (hp : 0 < ticket (table D w) (nodeFee D w S) 262144 S T v k h A B ρ σ) :
    Budget5 h S T k D w w (w / 2) g f A B v := by
  unfold Budget5
  rw [ProximityPrize.Benchmark.IRSProfile.card_index]
  unfold ticket net at hp
  rw [table_count, table_degree hw, table_income, table_rank hw hs] at hp
  have ha' := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (B + 1 : ℤ) * h)
  have hb' := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (A + 1 : ℤ) * h)
  push_cast at hp ⊢
  linarith only [hp, ha', hb']

end Band

/-! ### Section 2: `O(1)` Fourth-Difference Stencil Evaluators (`Fast`) -/

namespace Fast

variable {D w q k s b r a τ x M u : ℕ}
variable {F G U V R : ℕ → ℤ} {m j i l y n h z p v c t g ξ : ℕ} {d e H W : ℤ}

def Fourth (F : ℕ → ℤ) : Prop := ∀ i, F (i + 5) =
  5 * F (i + 4) - 10 * F (i + 3) + 10 * F (i + 2) - 5 * F (i + 1) + F i

def stencil (F : ℕ → ℤ) (n : ℕ) : ℤ :=
  let a : ℤ := n
  let b := F 0
  let c := F 1 - b
  let d := F 2 - F 1 - c
  let e := F 3 - 2 * F 2 + F 1 - d
  let f := F 4 - 3 * F 3 + 3 * F 2 - F 1 - e
  a * (120 * b + (a - 1) * (60 * c + (a - 2) * (20 * d + (a - 3) * (5 * e + (a - 4) * f))))

lemma Fourth.recur (h : Fourth F) (n : ℕ) :
    stencil F (n + 1) = 120 * F 0 + stencil (fun i => F (i + 1)) n := by
  have h5 : F 5 = 5 * F 4 - 10 * F 3 + 10 * F 2 - 5 * F 1 + F 0 := h 0
  norm_num [stencil, h5]
  ring

lemma Fourth.eval (h : Fourth F) (n : ℕ) :
    stencil F n = 120 * ∑ i ∈ range n, F i := by
  induction n generalizing F with
  | zero => simp [stencil]
  | succ n ih =>
    have hh : Fourth (fun i => F (i + 1)) := fun i => h (i + 1)
    rw [h.recur, ih hh, sum_range_succ', mul_add, add_comm]

def integrate (F : ℕ → ℤ) (n : ℕ) : ℤ := stencil F n / 120

lemma integral (h : Fourth F) (n : ℕ) : (∑ i ∈ range n, F i) = integrate F n := by
  rw [integrate, h.eval, Int.mul_ediv_cancel_left _ (by decide)]

def EvenFourth (F : ℕ → ℤ) : Prop := ∀ a : ℕ, Fourth (fun j => F (a + 2 * j))

def splitSum (F : ℕ → ℤ) (n : ℕ) : ℤ :=
  integrate (fun j => F (2 * j)) ((n + 1) / 2) + integrate (fun j => F (1 + 2 * j)) (n / 2)

lemma split_nat (F : ℕ → ℤ) (n : ℕ) :
    (∑ j ∈ range n, F j) = (∑ j ∈ range ((n + 1) / 2), F (2 * j)) +
        ∑ j ∈ range (n / 2), F (1 + 2 * j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    by_cases hn : n % 2 = 0
    · rw [show (n + 1 + 1) / 2 = (n + 1) / 2 + 1 by omega, show (n + 1) / 2 = n / 2 by omega,
        sum_range_succ (f := fun j => F (2 * j)), show 2 * (n / 2) = n by omega]
      abel
    rw [show (n + 1 + 1) / 2 = (n + 1) / 2 by omega, show (n + 1) / 2 = n / 2 + 1 by omega,
      sum_range_succ (f := fun j => F (1 + 2 * j)), show 1 + 2 * (n / 2) = n by omega]
    abel

lemma split_sum (h : EvenFourth F) (n : ℕ) :
    (∑ i ∈ range n, F i) = splitSum F n := by
  have h₀ : Fourth (fun i => F (2 * i)) := by simpa only [zero_add] using h 0
  rw [split_nat, integral h₀, integral (h 1)]
  rfl

def delta (F : ℕ → ℤ) (i : ℕ) : ℤ := F (i + 1) - F i

def Deg (F : ℕ → ℤ) : ℕ → Prop
  | 0 => ∀ i, F (i + 1) = F i
  | k + 1 => Deg (delta F) k

lemma Deg.of_const (x : ℤ) (k : ℕ) : Deg (fun _ => x) k := by
  induction k generalizing x with
  | zero => exact fun _ => rfl
  | succ k ih => exact ih (x - x)

lemma Deg.shift (hf : Deg F k) : Deg (fun i => F (i + 1)) k := by
  induction k generalizing F with
  | zero => exact fun i => hf (i + 1)
  | succ k ih => exact ih (F := delta F) hf

lemma Deg.add (hf : Deg F n) (hg : Deg G n) : Deg (fun i => F i + G i) n := by
  induction n generalizing F G with
  | zero => exact fun i => congrArg₂ (· + ·) (hf i) (hg i)
  | succ n ih =>
    have he : delta (fun i => F i + G i) = fun i => delta F i + delta G i := by
      ext i; unfold delta; ring
    rw [Deg, he]
    exact ih hf hg

lemma Deg.sub (hf : Deg F n) (hg : Deg G n) : Deg (fun i => F i - G i) n := by
  induction n generalizing F G with
  | zero => exact fun i => congrArg₂ (· - ·) (hf i) (hg i)
  | succ n ih =>
    have he : delta (fun i => F i - G i) = fun i => delta F i - delta G i := by
      ext i; unfold delta; ring
    rw [Deg, he]
    exact ih hf hg

lemma Deg.scalar (hf : Deg F n) (x : ℤ) : Deg (fun i => x * F i) n := by
  induction n generalizing F with
  | zero => exact fun i => congrArg (x * ·) (hf i)
  | succ n ih =>
    have he : delta (fun i => x * F i) = fun i => x * delta F i := by
      ext i; unfold delta; ring
    rw [Deg, he]
    exact ih hf

lemma Deg.same (hf : Deg F n) (he : ∀ i, F i = G i) : Deg G n := (funext he) ▸ hf

lemma Deg.mul (hf : Deg F n) (hg : Deg G m) :
    Deg (fun i => F i * G i) (n + m) := by
  induction n generalizing F m G with
  | zero =>
    have he : ∀ i, F 0 = F i := by
      intro i; induction i with
      | zero => rfl
      | succ i ih => exact ih.trans (hf i).symm
    rw [Nat.zero_add]
    exact (hg.scalar (F 0)).same fun i => by rw [he i]
  | succ n ih =>
    induction m generalizing G with
    | zero =>
      have he : ∀ i, G 0 = G i := by
        intro i; induction i with
        | zero => rfl
        | succ i ih => exact ih.trans (hg i).symm
      exact (hf.scalar (G 0)).same fun i => by rw [he i, mul_comm]
    | succ m jh =>
      rw [Nat.add_succ, Deg]
      have h₁ := ih (F := delta F) hf hg.shift
      rw [Nat.add_succ, ← Nat.succ_add] at h₁
      exact (h₁.add (jh (G := delta G) hg)).same fun i => by unfold delta; ring

lemma Deg.integrable (h : Deg F 4) : Fourth F := by
  intro i
  have hh := (show Deg (delta (delta (delta (delta F)))) 0 from h) i
  simp only [delta, Nat.add_assoc] at hh
  linear_combination hh

lemma Deg.linear (a b : ℤ) : Deg (fun i : ℕ => a + b * i) 1 := by
  change ∀ i, (a + b * ((↑(i + 1 + 1 : ℕ)) : ℤ)) - (a + b * (↑(i + 1 : ℕ))) =
    (a + b * ↑(i + 1 : ℕ)) - (a + b * i)
  intro i
  push_cast
  ring

lemma Deg.more (hf : Deg F n) : Deg F (n + 1) := by
  induction n generalizing F with
  | zero =>
    have he : delta F = fun _ => 0 := funext fun i => sub_eq_zero.mpr (hf i)
    rw [Deg, he]
    exact of_const _ _
  | succ n ih => exact ih (F := delta F) hf

lemma Deg.affine (hf : Deg F 1) (i : ℕ) : F i = F 0 + (F 1 - F 0) * i := by
  have hh (j : ℕ) : delta F j = delta F 0 := by
    induction j with
    | zero => rfl
    | succ j ih => exact (hf j).trans ih
  induction i with
  | zero => simp
  | succ i ih =>
    have he := hh i
    change F (i + 1) - F i = F 1 - F 0 at he
    push_cast
    linear_combination he + ih

lemma Deg.id : Deg (fun i : ℕ => (i : ℤ)) 1 := by simpa using linear 0 1

lemma Deg.stride (hf : Deg F 1) (a b : ℕ) :
    Deg (fun i => F (a + b * i)) 1 := by
  apply Deg.same (Deg.linear (F 0 + (F 1 - F 0) * a) ((F 1 - F 0) * b))
  intro i
  rw [hf.affine (a + b * i)]
  push_cast
  ring

lemma Deg.move (hf : Deg F n) (a : ℕ) : Deg (fun i => F (a + i)) n := by
  induction a with
  | zero => simpa
  | succ a ih =>
    exact ih.shift.same fun i => by rw [show a + (i + 1) = a + 1 + i by omega]

lemma Deg.halve (hf : Deg F 1) (a : ℕ) :
    Deg (fun i => F (a + 2 * i) / 2) 1 := by
  let v := F 1 - F 0
  apply (Deg.linear (F a / 2) v).same
  intro i
  have he : F (a + 2 * i) = F a + v * i * 2 := by
    rw [hf.affine (a + 2 * i), hf.affine a]
    unfold v
    push_cast
    ring
  rw [he, Int.add_mul_ediv_right _ _ (by decide : (2 : ℤ) ≠ 0)]

lemma EvenFourth.move (hf : EvenFourth F) (a : ℕ) :
    EvenFourth (fun i => F (a + i)) := by
  intro b
  simp only [← Nat.add_assoc]
  exact hf (a + b)

def hop (a b : ℤ) : ℕ := (a / b + 1).toNat

lemma hop_low (hb : 0 < e) (i : ℕ) : i < hop d e ↔ e * i ≤ d := by
  have he : i < hop d e ↔ (i : ℤ) ≤ d / e := by unfold hop; omega
  rw [he, Int.le_ediv_iff_mul_le hb, mul_comm]

def sectionSum (F : ℕ → ℤ) (k n : ℕ) : ℤ :=
  if n = 0 then 0 else splitSum (fun i => F (k + i)) n

lemma inside (hf : EvenFourth F) (k n : ℕ) :
    (∑ i ∈ range n, F (k + i)) = sectionSum F k n := by
  rw [sectionSum]
  split
  · subst n; simp
  exact split_sum (hf.move k) _

def clip (U F : ℕ → ℤ) (n : ℕ) : ℤ :=
  let a := U 0
  let b := U 1 - a
  if 0 < b then
    let t := min n (hop (-a) b)
    sectionSum F t (n - t)
  else if b < 0 then sectionSum F 0 (min n (hop (a - 1) (-b)))
  else if 0 < a then sectionSum F 0 n else 0

lemma at_zero (hf : EvenFourth F) (n : ℕ) :
    (∑ i ∈ range n, F i) = sectionSum F 0 n := by simpa using inside hf 0 n

lemma clipping {U : ℕ → ℤ} (hx : Deg U 1) (hf : EvenFourth F) (n : ℕ) :
    (∑ i ∈ range n, if 0 < U i then F i else 0) = clip U F n := by
  simp only [clip]
  split
  next hb =>
    let t := min n (hop (-(U 0)) (U 1 - U 0))
    have ht : t ≤ n := min_le_left _ _
    rw [Band.portions (G := fun _ => 0) (H := fun i => F (t + i)) ht, sum_const_zero,
      zero_add, inside hf]
    · intro i hi
      have hu := (hop_low (d := -U 0) hb i).mp (lt_of_lt_of_le hi (min_le_right _ _))
      rw [if_neg (by rw [hx.affine i]; omega)]
    intro i _
    have h1 : hop (-U 0) (U 1 - U 0) ≤ t + i := by unfold t at *; omega
    have hu := mt (hop_low (d := -U 0) hb (t + i)).mpr (not_lt_of_ge h1)
    exact if_pos (by rw [hx.affine (t + i)]; omega)
  split
  next hb =>
    let t := min n (hop (U 0 - 1) (-(U 1 - U 0)))
    have ht : t ≤ n := min_le_left _ _
    have hp : 0 < -(U 1 - U 0) := by omega
    rw [Band.portions (G := F) (H := fun _ => 0) ht, sum_const_zero, add_zero, at_zero hf]
    · intro i hi
      have hu := (hop_low (d := U 0 - 1) hp i).mp (lt_of_lt_of_le hi (min_le_right _ _))
      rw [neg_mul] at hu
      exact if_pos (by rw [hx.affine i]; omega)
    intro i _
    have h1 : hop (U 0 - 1) (-(U 1 - U 0)) ≤ t + i := by unfold t at *; omega
    have hu := mt (hop_low (d := U 0 - 1) hp (t + i)).mpr (not_lt_of_ge h1)
    rw [neg_mul] at hu
    exact if_neg (by rw [hx.affine (t + i)]; omega)
  have h0 : U 1 - U 0 = 0 := by omega
  have he (i : ℕ) : U i = U 0 := by rw [hx.affine i, h0, zero_mul, add_zero]
  split
  next hp => simp only [he, if_pos hp, at_zero hf]
  next hp => simp [he, hp]

def tower (θ x y a : ℤ) : ℤ :=
  let c := a * (a - 1)
  12 * a * Band.poly θ x + 6 * y * c * (3 * x * x + 6 * θ * x + 3 * θ - 1)
    + 6 * y * y * (x + θ) * c * (2 * a - 1) + 3 * y * y * y * c * c

def full (θ x : ℤ) (r : ℕ) : ℤ :=
  if 0 < x then tower θ x (-↑r) ((x + r - 1) / r) else 0

lemma ample (θ x : ℤ) (hr : r = 1 ∨ r = 2) (hn : (x + r - 1).toNat / r ≤ n) :
    Band.rampDown θ x r n = full θ x r := by
  rw [Band.rampDown, min_eq_right hn, full]
  split
  next h =>
    change tower _ _ _ ↑((x + ↑r - 1).toNat / r) = _
    congr 1
    rcases hr with rfl | rfl <;> norm_num <;> omega
  next h =>
    have he : (x + r - 1).toNat / r = 0 := by rcases hr with rfl | rfl <;> norm_num <;> omega
    rw [he]
    simp [Band.series]

lemma fill (θ x : ℤ) (hr : r = 1 ∨ r = 2) (n : ℕ) :
    Band.rampDown θ x r n = full θ x r - full θ (x - r * n) r := by
  let m := (x + r - 1).toNat / r
  have hh := Band.down θ x hr (n + m)
  rw [sum_range_add, mul_add, Band.down θ x hr, ample _ _ hr (Nat.le_add_left _ _)] at hh
  have he : (fun i : ℕ => x - r * (↑(n + i : ℕ))) =
      (fun i : ℕ => x - r * n - r * i) := by
    ext i
    push_cast
    ring
  have hs : 12 * (∑ i ∈ range m, Band.cube θ (x - r * ↑(n + i : ℕ))) =
      full θ (x - r * n) r := by
    simp_rw [show ∀ i : ℕ, x - r * ↑(n + i : ℕ) = x - r * n - r * i from congrFun he]
    rw [Band.down _ _ hr, ample _ _ hr]
    unfold m
    rcases hr with rfl | rfl <;> norm_num <;> omega
  rw [hs] at hh
  exact eq_sub_of_add_eq hh

lemma Deg.poly (hf : Deg F 1) (hx : Deg U 1) :
    Deg (fun i => Band.poly (F i) (U i)) 3 :=
  (hx.mul (hx.add (of_const _ 1))).mul (((hf.scalar 3).add hx).sub (of_const _ 1))

lemma Deg.tower (hf : Deg F 1) (hx : Deg U 1) (ha : Deg V 1) (y : ℤ) :
    Deg (fun i => Fast.tower (F i) (U i) y (V i)) 4 := by
  have hc := ha.mul (ha.sub (of_const 1 1))
  have h₁ := (ha.scalar 12).mul (hf.poly hx)
  have h₂ := (hc.scalar (6 * y)).mul
    (((((hx.scalar 3).mul hx).add ((hf.scalar 6).mul hx)).add
      (hf.scalar 3).more).sub (of_const 1 2))
  have h₃ := (((hx.add hf).scalar (6 * y * y)).mul hc).mul
    ((ha.scalar 2).sub (of_const 1 1))
  have h₄ := (hc.scalar (3 * y * y * y)).mul hc
  exact ((h₁.add h₂).add h₃).add h₄

lemma Deg.slope (hx : Deg U 1) (a : ℕ) (hr : r = 1 ∨ r = 2) :
    Deg (fun i => (U (a + 2 * i) + r - 1) / r) 1 := by
  have h₁ := (hx.add (of_const (↑r) 1)).sub (of_const 1 1)
  rcases hr with rfl | rfl
  · simpa using h₁.stride a 2
  · exact h₁.halve a

def pile (F U : ℕ → ℤ) (r n : ℕ) : ℤ :=
  clip U (fun i => tower (F i) (U i) (-↑r) ((U i + r - 1) / r)) n

lemma pile_eq (hf : Deg F 1) (hx : Deg U 1) (hr : r = 1 ∨ r = 2) (n : ℕ) :
    (∑ i ∈ range n, full (F i) (U i) r) = pile F U r n := by
  apply clipping hx
  intro a
  exact ((hf.stride a 2).tower (hx.stride a 2) (hx.slope a hr) _).integrable

def rise (F U V : ℕ → ℤ) (r n : ℕ) : ℤ :=
  pile F U r n - pile F (fun i => U i - r * V i) r n

def lift (F U V : ℕ → ℤ) (r n : ℕ) : ℤ :=
  rise F (fun i => U i + r * (V i - 1)) V r n

lemma rise_eq {N : ℕ → ℕ} (hf : Deg F 1) (hx : Deg U 1) (hv : Deg V 1)
    (he : ∀ i < n, (N i : ℤ) = V i) (hr : r = 1 ∨ r = 2) :
    (∑ i ∈ range n, Band.rampDown (F i) (U i) r (N i)) = rise F U V r n := by
  rw [rise, ← pile_eq hf hx hr, ← pile_eq hf (hx.sub (hv.scalar (r : ℤ))) hr, ← sum_sub_distrib]
  exact sum_congr rfl fun i hi => by rw [fill _ _ hr, he i (mem_range.mp hi)]

lemma lift_eq {N : ℕ → ℕ} (hf : Deg F 1) (hx : Deg U 1) (hv : Deg V 1)
    (he : ∀ i < n, (N i : ℤ) = V i) (hr : r = 1 ∨ r = 2) :
    (∑ i ∈ range n, Band.rampUp (F i) (U i) r (N i)) = lift F U V r n := by
  rw [lift, ← rise_eq hf (hx.add ((hv.sub (Deg.of_const 1 1)).scalar ↑r)) hv he hr]
  exact sum_congr rfl fun i hi => by rw [Band.rampUp, he i (mem_range.mp hi)]

def stripe (F U V : ℕ → ℤ) (n : ℕ) : ℤ :=
  clip U (fun i => V i * Band.poly (F i) (U i)) n

lemma stripe_eq (hf : Deg F 1) (hx : Deg U 1) (hv : Deg V 1) (n : ℕ) :
    (∑ i ∈ range n, V i * Band.cube (F i) (U i)) = stripe F U V n := by
  have h : EvenFourth (fun i => V i * Band.poly (F i) (U i)) :=
    fun a => ((hv.stride a 2).mul ((hf.stride a 2).poly (hx.stride a 2))).integrable
  rw [stripe, ← clipping hx h]
  refine sum_congr rfl fun i _ => ?_
  split
  next hi => simp only [Band.cube, Band.poly, Int.toNat_of_nonneg hi.le]
  next hi => simp [Band.cube, Int.toNat_of_nonpos (le_of_not_gt hi)]

def loc (l i : ℕ) : ℤ := ↑(l + i : ℕ)

lemma loc_deg (l : ℕ) : Deg (loc l) 1 := Deg.id.move l

def sheet (F U V R : ℕ → ℤ) (l w n : ℕ) : ℤ :=
  rise F U V 2 n -
    (rise F (fun i => U i - loc l i - 1) R 1 n +
     stripe F (fun i => U i - w - 1) (fun i => 12 * (V i - R i)) n)

def shelfN (q w : ℕ) : ℕ := min q (w / 2) + 1
def shelfJ (q w : ℕ) : ℕ := min (shelfN q w) (w + 1 - q)

lemma sheet_eval (hf : Deg F 1) (hx : Deg U 1) (hv : Deg V 1) (hr : Deg R 1)
    (hn : ∀ i < n, (shelfN (l + i) w : ℤ) = V i)
    (hj : ∀ i < n, (shelfJ (l + i) w : ℤ) = R i) :
    (∑ i ∈ range n, Band.shelf (F i) (U i) (l + i) w) = sheet F U V R l w n := by
  rw [sheet, ← rise_eq hf hx hv hn (Or.inr rfl),
    ← rise_eq hf ((hx.sub (loc_deg l)).sub (Deg.of_const 1 1)) hr hj (Or.inl rfl),
    ← stripe_eq hf ((hx.sub (Deg.of_const ↑w 1)).sub (Deg.of_const 1 1)) ((hv.sub hr).scalar 12),
    ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [← hj i (mem_range.mp hi), ← hn i (mem_range.mp hi),
    ← Nat.cast_sub (show shelfJ (l + i) w ≤ shelfN (l + i) w from min_le_left _ _)]
  rfl

def pull (F : ℕ → ℤ) (l i : ℕ) : ℤ := F (l + i)
def once (i : ℕ) : ℤ := (i : ℤ) + 1

def shelved (F U : ℕ → ℤ) (D w : ℕ) : ℤ :=
  let u := w / 2 + 1
  sheet F U once once 0 w u +
  sheet (pull F u) (pull U u) (fun _ => (u : ℤ)) (fun i => (w : ℤ) + 1 - loc u i) u w (w + 1 - u) +
  sheet (pull F (w + 1)) (pull U (w + 1)) (fun _ => (u : ℤ)) (fun _ => 0) (w + 1) w (D - w)

lemma split_at {α : Type} [AddCommMonoid α] (f : ℕ → α) (hi : i ≤ j) (hj : j ≤ n) :
    (∑ k ∈ range n, f k) = (∑ k ∈ range i, f k) + (∑ k ∈ range (j - i), f (i + k)) +
      ∑ k ∈ range (n - j), f (j + k) := by
  have eq1 : ∀ x y : ℕ, x ≤ y → (∑ k ∈ range y, f k) =
      (∑ k ∈ range x, f k) + ∑ k ∈ range (y - x), f (x + k) := by
    intro x y h
    exact (congrArg (fun b => ∑ k ∈ range b, f k) (Nat.add_sub_of_le h).symm).trans
      (sum_range_add f x (y - x))
  rw [eq1 j n hj, eq1 i j hi]

lemma shelved_eq (hf : Deg F 1) (hx : Deg U 1) (hw : w ≤ D) :
    (∑ i ∈ range (D + 1), Band.shelf (F i) (U i) i w) = shelved F U D w := by
  let u := w / 2 + 1
  have hu : u ≤ w + 1 := by unfold u; omega
  have he : Deg once 1 := Deg.id.add (Deg.of_const 1 1)
  rw [split_at _ hu (Nat.succ_le_succ hw), show D.succ - (w + 1) = D - w by omega]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · have h₀ (i) (hi : i < u) : (shelfN (0 + i) w : ℤ) = once i := by
      simp only [shelfN, once, u] at *; omega
    have h₁ (i) (hi : i < u) : (shelfJ (0 + i) w : ℤ) = once i := by
      simp only [shelfJ, shelfN, once, u] at *; omega
    simpa only [zero_add] using sheet_eval hf hx he he h₀ h₁
  · refine sheet_eval (l := u) (w := w) (n := w + 1 - u) (hf.move u) (hx.move u)
      (Deg.of_const (↑u) 1) ((Deg.of_const ((w : ℤ) + 1) 1).sub (loc_deg u)) ?_ ?_
    · intro i hi; simp only [shelfN, u] at *; omega
    intro i hi; simp only [shelfJ, shelfN, loc, u] at *; omega
  · refine sheet_eval (l := w + 1) (w := w) (n := D - w) (hf.move (w + 1)) (hx.move (w + 1))
      (Deg.of_const (↑u) 1) (Deg.of_const 0 1) ?_ ?_
    · intro i hi; simp only [shelfN, u] at *; omega
    intro i hi; unfold shelfJ shelfN; omega

def hold (F V R : ℕ → ℤ) (l s g n : ℕ) : ℤ :=
  lift F (fun _ => ↑s) V 1 n -
  lift F (fun i => (s : ℤ) - loc l i - 1) V 2 n +
  (rise F (fun i => (s : ℤ) - 2 * V i + 3 * g) R 2 n -
    rise F (fun i => (s : ℤ) - loc l i - 1 - V i + 3 * g) R 1 n)

def vaultJ (q g : ℕ) : ℕ := min (q + 1) (g + 1)
def vaultK (q g : ℕ) : ℕ := q + 1 - vaultJ q g

lemma hold_eval (hf : Deg F 1) (hv : Deg V 1) (hr : Deg R 1)
    (hj : ∀ i < n, (vaultJ (l + i) g : ℤ) = V i)
    (hk : ∀ i < n, (vaultK (l + i) g : ℤ) = R i) (s : ℕ) :
    (∑ i ∈ range n, Band.vault (F i) (l + i) s g) = hold F V R l s g n := by
  have hh := ((Deg.of_const (↑s) 1).sub (loc_deg l)).sub (Deg.of_const 1 1)
  rw [hold, ← lift_eq hf (Deg.of_const (↑s) 1) hv hj (Or.inl rfl),
    ← lift_eq hf hh hv hj (Or.inr rfl),
    ← rise_eq hf (((Deg.of_const (↑s) 1).sub (hv.scalar 2)).add (Deg.of_const (3 * g : ℤ) 1)) hr hk
      (Or.inr rfl),
    ← rise_eq hf ((hh.sub hv).add (Deg.of_const (3 * g : ℤ) 1)) hr hk (Or.inl rfl),
    ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [← hj i (mem_range.mp hi)]
  rfl

def stored (F : ℕ → ℤ) (D s g : ℕ) : ℤ :=
  hold F once (fun _ => 0) 0 s g (g + 1) +
  hold (pull F (g + 1)) (fun _ => (↑(g + 1 : ℕ) : ℤ)) once (g + 1) s g (D - g)

lemma stored_eq (hf : Deg F 1) (hg : g ≤ D) (s : ℕ) :
    (∑ i ∈ range (D + 1), Band.vault (F i) i s g) = stored F D s g := by
  have he : Deg once 1 := Deg.id.add (Deg.of_const 1 1)
  rw [Band.portions (G := fun i => Band.vault (F i) i s g)
    (H := fun i => Band.vault (F (g + 1 + i)) (g + 1 + i) s g) (Nat.succ_le_succ hg)
    (fun _ _ => rfl) (fun _ _ => rfl), Nat.succ_sub_succ_eq_sub]
  refine congrArg₂ (· + ·) ?_ ?_
  · have h₁ (i) (hi : i < g + 1) : (vaultJ (0 + i) g : ℤ) = once i := by
      unfold vaultJ once; omega
    have h₂ (i) (hi : i < g + 1) : (vaultK (0 + i) g : ℤ) = 0 := by
      unfold vaultK vaultJ; omega
    simpa only [zero_add] using hold_eval hf he (Deg.of_const 0 1) h₁ h₂ s
  refine hold_eval (l := g + 1) (n := D - g) (g := g) (hf.move (g + 1)) (Deg.of_const _ 1) he ?_ ?_ s
  · intro i _; unfold vaultJ; omega
  intro i _; unfold vaultK vaultJ once; omega

def head (D w A s l i : ℕ) : ℤ := (A : ℤ) + 1 + D + w - s - l - 2 * i

def bonus (D w g A s l : ℕ) : ℤ :=
  let F := head D w A s l
  shelved F (fun i => (i : ℤ) + s) D w - stored F D s g -
    shelved (fun _ => 0) (fun i => (D : ℤ) + w - i - l) D w

lemma bonus_eq (hw : w ≤ D) (hg : g ≤ D) (hs : s ≤ w) (A l : ℕ) :
    Band.amount D w g A s l = bonus D w g A s l := by
  have hf : Deg (head D w A s l) 1 := (Deg.of_const _ 1).sub (Deg.id.scalar 2)
  have hx : Deg (fun i : ℕ => (i : ℤ) + s) 1 := Deg.id.add (Deg.of_const _ 1)
  have hy : Deg (fun i : ℕ => (D : ℤ) + w - i - l) 1 :=
    ((Deg.of_const _ 1).sub Deg.id).sub (Deg.of_const _ 1)
  simp only [Band.amount, tally_eq, bonus]
  rw [← shelved_eq hf hx hw, ← stored_eq hf hg, ← shelved_eq (Deg.of_const _ 1) hy hw,
    ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have he : Band.start D w A i s l = head D w A s l i := by
    rw [mem_range] at hi
    unfold Band.start Band.cutoff head
    omega
  simp only [Band.line, he]

theorem earn {A l : ℕ} (hw : w ≤ D) (hg : g ≤ D) (hs : s ≤ w)
    (hh : D + s + l ≤ A + 1 + w) (hA : D ≤ A + 1) :
    Band.Earn D w g A (bonus D w g A s l) := by
  rw [← bonus_eq hw hg hs]
  exact Band.earn hs hh hA

def right (w i : ℕ) : ℤ := (w : ℤ) - i
def fan (f : ℤ → ℤ → ℤ) (w : ℕ) : ℤ :=
  integrate (fun i => f i i) (w / 2 + 1) +
  integrate (fun i => f (right w i) i) (w - w / 2)

lemma fan_sum {f : ℤ → ℤ → ℤ}
    (he : ∀ i ≤ w, F i = f i (radius w i)) :
    tally F (w + 1) = (∑ i ∈ range (w / 2 + 1), f i i) +
      ∑ i ∈ range (w - w / 2), f (right w i) i := by
  rw [tally_eq, show w + 1 = w / 2 + 1 + (w - w / 2) by omega, sum_range_add,
    ← sum_range_reflect (f := fun i => F (w / 2 + 1 + i)) (w - w / 2)]
  refine congrArg₂ (· + ·) (sum_congr rfl ?_) (sum_congr rfl ?_)
  · intro i hi
    rw [mem_range] at hi
    rw [he i (by omega), show radius w i = i by unfold radius; omega]
  intro i hi
  rw [mem_range] at hi
  rw [show w / 2 + 1 + (w - w / 2 - 1 - i) = w - i by omega, he _ (by omega),
    show radius w (w - i) = i by unfold radius; omega, Nat.cast_sub (by omega : i ≤ w)]
  rfl

def Form (f : ℤ → ℤ → ℤ) : Prop := ∀ {U V : ℕ → ℤ}, Deg U 1 → Deg V 1 →
  Deg (fun i => f (U i) (V i)) 4

lemma fan_eq {f : ℤ → ℤ → ℤ} (hf : Form f) (he : ∀ i ≤ w, F i = f i (radius w i)) :
    tally F (w + 1) = fan f w := by
  have hr : Deg (right w) 1 := (Deg.of_const _ 1).sub Deg.id
  rw [fan_sum he, integral (hf Deg.id Deg.id).integrable, integral (hf hr Deg.id).integrable]
  rfl

def cells (D : ℕ) (a r : ℤ) : ℤ := (r + 1) * (D + 1 - a)
def height (D : ℕ) (a r : ℤ) : ℤ := cells D a r * (D + a)
def wealth (D : ℕ) (a r : ℤ) : ℤ := cells D a r * (2 * a + r)
def swing (D w : ℕ) (a r : ℤ) : ℤ :=
  let d : ℤ := D - a
  let z := 4 * a + r - 2 * w
  cells D a r * (4 * d * (d + 2) + r * (r + 2) + 3 * z * (z + 2))

lemma cells_eq (ha : a ≤ w) (hw : w ≤ D) :
    (atoms D w a : ℤ) = cells D a (radius w a) := by
  simp only [atoms, cells, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Nat.cast_sub (by omega : a ≤ D + 1)]

lemma Deg.cells (hf : Deg F 1) (hv : Deg V 1) (D : ℕ) :
    Deg (fun i => Fast.cells D (F i) (V i)) 2 :=
  (hv.add (of_const 1 1)).mul ((of_const (D + 1 : ℤ) 1).sub hf)

lemma swing_form (D w : ℕ) : Form (swing D w) := by
  intro U V hx hv
  have hd := (Deg.of_const (↑D) 1).sub hx
  have hz := ((hx.scalar 4).add hv).sub (Deg.of_const (2 * w : ℤ) 1)
  exact (hx.cells hv D).mul ((((hd.scalar 4).mul (hd.add (Deg.of_const 2 1))).add
    (hv.mul (hv.add (Deg.of_const 2 1)))).add ((hz.scalar 3).mul (hz.add (Deg.of_const 2 1))))

def card (D w : ℕ) : Table :=
  ⟨fan (cells D) w, fan (height D) w, fan (wealth D) w, fan (swing D w) w⟩

lemma card_eq (hw : w ≤ D) : table D w = card D w := by
  have h1 : Form (cells D) := fun h g => (h.cells g D).more.more
  have h2 : Form (height D) :=
    fun h g => ((h.cells g D).mul ((Deg.of_const (↑D) 1).add h)).more
  have h3 : Form (wealth D) :=
    fun h g => ((h.cells g D).mul ((h.scalar 2).add g)).more
  simp only [table, card, Table.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fan_eq h1 (fun i hi => cells_eq hi hw)
  · apply fan_eq h2
    intro i hi
    rw [height, cells_eq hi hw]
  · apply fan_eq h3
    intro i hi
    rw [wealth, cells_eq hi hw]
  apply fan_eq (swing_form D w)
  intro i hi
  simp only [swing, spread, cells_eq hi hw]

def quad (x y k : ℤ) : ℤ :=
  k * (6 * x * (x + 1) + 3 * y * (2 * x + 1) * (k - 1) + y ^ 2 * (k - 1) * (2 * k - 1))

def endQ (x : ℤ) : ℤ := if 0 < x then quad x (-2) ((x + 1) / 2) else 0

lemma endQ_eq (x : ℤ) : endQ x = quadratic x (-2) ((x + 1).toNat / 2) := by
  unfold endQ
  split
  next h =>
    change _ = quad x (-2) ↑((x + 1).toNat / 2)
    congr 1
    omega
  next h =>
    rw [show (x + 1).toNat / 2 = 0 by omega]
    simp [quadratic]

lemma short_quad (x : ℤ) (n : ℕ) :
    quadratic x (-2) (min n ((x + 1).toNat / 2)) = endQ x - endQ (x - 2 * n) := by
  rw [endQ_eq, endQ_eq]
  have hh : min n ((x + 1).toNat / 2) + (x - 2 * n + 1).toNat / 2 = (x + 1).toNat / 2 := by omega
  by_cases hn : n ≤ (x + 1).toNat / 2
  · rw [min_eq_left hn] at hh ⊢
    conv_rhs => lhs; rw [← hh]
    unfold quadratic
    push_cast
    ring
  rw [min_eq_right (by omega), show (x - 2 * n + 1).toNat / 2 = 0 by omega]
  simp [quadratic]

lemma Deg.quad (hf : Deg F 1) (hv : Deg V 1) (y : ℤ) :
    Deg (fun i => Fast.quad (F i) y (V i)) 3 := by
  have h₁ := (hf.scalar 6).mul (hf.add (of_const 1 1))
  have h₂ := (((hf.scalar 2).add (of_const 1 1)).scalar (3 * y)).mul (hv.sub (of_const 1 1))
  have h₃ := ((hv.sub (of_const 1 1)).scalar (y ^ 2)).mul ((hv.scalar 2).sub (of_const 1 1))
  exact hv.mul ((h₁.add h₂).add h₃)

def trimQ (F : ℕ → ℤ) (n : ℕ) : ℤ :=
  clip F (fun i => quad (F i) (-2) ((F i + 1) / 2)) n

lemma trimQ_eq (hf : Deg F 1) (n : ℕ) :
    (∑ i ∈ range n, endQ (F i)) = trimQ F n := by
  apply clipping hf
  intro a
  exact (((hf.stride a 2).quad ((hf.add (Deg.of_const 1 1)).halve a) (-2)).more).integrable

def cellRank (S D w : ℕ) (a b : ℤ) : ℤ :=
  let x := (S : ℤ) + w - 3 * a + b
  let y := (S : ℤ) + w - D - 2 * a + b - 1
  let z := (w : ℤ) - a - b
  quad x (-2) (b + 1) - (endQ y - endQ (y - 2 * (b + 1))) - quad z 1 (b + 1)

def site (S D w : ℕ) (F V : ℕ → ℤ) (n : ℕ) : ℤ :=
  let x := fun i => (S : ℤ) + w - 3 * F i + V i
  let y := fun i => (S : ℤ) + w - D - 2 * F i + V i - 1
  let z := fun i => (w : ℤ) - F i - V i
  integrate (fun i => quad (x i) (-2) (V i + 1)) n -
    (trimQ y n - trimQ (fun i => y i - 2 * (V i + 1)) n) -
    integrate (fun i => quad (z i) 1 (V i + 1)) n

def nodes (D w S : ℕ) : ℤ :=
  site S D w (fun i => i) (fun i => i) (w / 2 + 1) +
  site S D w (right w) (fun i => i) (w - w / 2)

lemma sum_site (hf : Deg F 1) (hv : Deg V 1) (S D w n : ℕ) :
    (∑ i ∈ range n, cellRank S D w (F i) (V i)) = site S D w F V n := by
  have hx := ((Deg.of_const ((S : ℤ) + w) 1).sub (hf.scalar 3)).add hv
  have hy := (((Deg.of_const ((S : ℤ) + w - D) 1).sub (hf.scalar 2)).add hv).sub (Deg.of_const 1 1)
  have hz := ((Deg.of_const (↑w) 1).sub hf).sub hv
  have hb := hv.add (Deg.of_const 1 1)
  unfold site
  dsimp only
  rw [← integral (hx.quad hb (-2)).more.integrable, ← integral (hz.quad hb 1).more.integrable,
    ← trimQ_eq hy, ← trimQ_eq (hy.sub (hb.scalar 2)), ← sum_sub_distrib, ← sum_sub_distrib,
    ← sum_sub_distrib]
  rfl

lemma nodes_eq (D w S : ℕ) : nodeFee D w S = nodes D w S := by
  have he (i : ℕ) (_hi : i ≤ w) : columnRank S D w i = cellRank S D w i (radius w i) := by
    unfold columnRank cellRank
    dsimp only
    rw [short_quad]
    simp only [quadratic, quad, Nat.cast_add, Nat.cast_one]
  rw [nodeFee, fan_sum he, nodes, ← sum_site Deg.id Deg.id,
    ← sum_site (F := right w) ((Deg.of_const (↑w) 1).sub Deg.id) Deg.id]

end Fast

/-! ### Section 3: Parametric Order-2 `dense5`, `rounded_window5`, `Tuned5.away`, & `O2BandCert` -/

open K1 (I K node)
open K1_14 (L liftPoly)
open K1_14_1 (nodeL)
open Koala6971.Order2 (Source2)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (sourceToPoly5 sourceToPoly5_ne_zero sourceToPoly5_caps
  specFrob aeval_jetPoint_specFrob)
open Koala7000.StaticDiff (b7000 dX dX_polyJetPoint_0 dX_polyJetPoint_1 dX_pow dX_C dX_zero)
open Koala7014.Bezout4Cap (Class4 cap4OfRow hasCap4_zero)
open Koala7044.Five Koala7044.Seed Koala7049.Lift
open Koala7054.Contact (mixed mixed_amb two_donor two_order)
open Koala7054.Rect (System baseOf sum_size smul_size Axes movingAt liftIdeal lifted parameter)
open Koala7065.QuadO2Escape.Contact (entry entry_steps Propagates zero_at)
open Koala7065.QuadO2Escape.Jets (ClearAxes OpenThree wordWt iterateD iterateD_zero iterateD_add
  iterateD_smul cutBox Window5 Tuned5 high high.pow high.mul high.cancel ride dX_eval
  agrees5 agrees5.atBase gridOf5 sizeTrade in_mark)
open Koala7065.QuadO2Escape.Jets.Screen (Lock flip extend extended gen_static gen_live
  ride_out iter_fixed fork allThrough)
open MvPolynomial

local instance : CommRing Poly5 := inferInstance

/-- Direct-step order budget `spend5 s t e m = t * m + (s - t * e) * (m / e)`. -/
def spend5 (s t e m : ℕ) : ℕ := t * m + (s - t * e) * (m / e)

lemma spend5_fits (s t : ℕ) {e d i j m : ℕ} (he : 0 < e) (h : e * d + i + j ≤ m) :
    s * d + t * (i + j) ≤ spend5 s t e m := by
  have h1 : d ≤ m / e := (Nat.le_div_iff_mul_le he).mpr (by rw [mul_comm]; omega)
  have h2 := Nat.mul_le_mul_right d (show s ≤ t * e + (s - t * e) by omega)
  have h3 := Nat.mul_le_mul_left t (show e * d + (i + j) ≤ m by omega)
  rw [add_mul, mul_assoc] at h2
  rw [mul_add] at h3
  unfold spend5
  have h4 := Nat.mul_le_mul_left (s - t * e) h1
  omega

/-- Parametric Order-2 evaluation ideal `mark5 M F γ` for any `(H_fam, A_fam)`. -/
def mark5 {H_fam A_fam : ℕ} {u del} (M : P1.ModelAt H_fam u del) {Γ : Finset K}
    (F : P1.FamilyAt A_fam M Γ) (γ : K) : Ideal Poly5 :=
  point parameter (jetPoint M F γ)

/-- Parametric Order-2 dense system `dense5 M F A C b e m` for any `(H_fam, A_fam)`. -/
def dense5 {H_fam A_fam : ℕ} {u del} (M : P1.ModelAt H_fam u del) {Γ : Finset K}
    (F : P1.FamilyAt A_fam M Γ) (A : Finset K) (C : Class4) (b e m : ℕ) : System where
  carrier := {f | Size f C b ∧ ∀ γ ∈ A, ∀ w, wordWt e w ≤ m →
    iterateD w (pack BaseField f) ∈ liftIdeal (mark5 M F γ)}
  zero_mem' := by
    refine ⟨⟨by simp, by intro i; simpa using hasCap4_zero C⟩, ?_⟩
    intro γ _ w _
    rw [map_zero, iterateD_zero]
    exact Ideal.zero_mem _
  add_mem' := by
    intro f r hf hr
    refine ⟨sum_size hf.1 hr.1, ?_⟩
    intro γ hγ w hw
    rw [map_add, iterateD_add]
    exact Ideal.add_mem _ (hf.2 γ hγ w hw) (hr.2 γ hγ w hw)
  smul_mem' := by
    intro k f hf
    refine ⟨smul_size hf.1 k, ?_⟩
    intro γ hγ w hw
    rw [map_smul, iterateD_smul, MvPolynomial.smul_eq_C_mul]
    exact Ideal.mul_mem_left _ _ (hf.2 γ hγ w hw)

lemma propagates_here5 {H_fam A_fam : ℕ} {u del} {M : P1.ModelAt H_fam u del} {Γ : Finset K}
    {F : P1.FamilyAt A_fam M Γ} {γ : K} {e m : ℕ} {q : Jets5}
    (hP : Propagates (M.label γ) (F.scalar γ) e m q) :
    q ∈ liftIdeal (mark5 M F γ) := by
  obtain ⟨P, he, hord⟩ := hP 0 0 0 (by simp)
  change q = entry P at he
  rw [he, entry, mem_pack, mark5, point, mem_locus]
  apply RingHom.mem_ker.mpr
  change MvPolynomial.aeval (jetPoint M F γ) (specFrob (sourceToPoly5 P)) = 0
  rw [aeval_jetPoint_specFrob, zero_at _ _ _ hord, map_zero]

theorem dense5_of_order {H_fam A_fam : ℕ} {u del} {M : P1.ModelAt H_fam u del} {Γ : Finset K}
    {F : P1.FamilyAt A_fam M Γ} {A : Finset K} {P : Source2} {C : Class4} {b e m : ℕ}
    (hs : Size (sourceToPoly5 P) C b)
    (hc : ∀ γ ∈ A, ∀ i j d : ℕ, e * d + i + j ≤ m →
      K1_13.OrderAt (Koala7054.Contact.specialize (mixed i j P) (M.label γ))
        (liftPoly (F.scalar γ)) (d + 1)) :
    sourceToPoly5 P ∈ dense5 M F A C b e m := by
  refine ⟨hs, ?_⟩
  intro γ hγ w hw
  have hp : Propagates (M.label γ) (F.scalar γ) e m (entry P) :=
    fun i j d h => ⟨_, (entry_steps P i j).symm, hc γ hγ i j d h⟩
  exact propagates_here5 (hp.word w (n := 0) hw)

/-- Parametric 2-pole Order-2 `Window` constructor using direct step `e` and `spend5`. -/
theorem rounded_window5 {H_fam A_fam : ℕ} {u del} (M : P1.ModelAt H_fam u del) {Γ : Finset K}
    (F : P1.FamilyAt A_fam M Γ)
    (hA : b7000 ≤ A_fam) (hlo : 0 < M.overhead.toNat) (hhi : M.overhead.toNat < K1.p)
    {D w S A B g f e m v : ℕ}
    (he : 0 < e)
    (hm : spend5 (A_fam - b7000 + 2 + M.overhead.toNat) (3 * M.overhead.toNat) e m ≤ v)
    (hv : v < S * A_fam + 2 * M.overhead.toNat * (D + w))
    (hp : Budget5 M.overhead.toNat S A_fam (b7000 + M.overhead.toNat)
      D w w (w / 2) g f A B v) :
    Window5 (dense5 M F Γ (cap4OfRow D w w (w / 2), A) B e m) g f := by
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
  obtain ⟨P, hpne, hamb, hphys, h0, h1⟩ := two_donor hlo hhi Dpole Crt wordL S A_fam
    (b7000 + h) D w w (w / 2) g f A B v hp
  have hall (a : ℕ) (ha : a ≤ g) (b : ℕ) (hb : b ≤ f) :
      sourceToPoly5 (mixed a b P) ∈ dense5 M F Γ (cap4OfRow D w w (w / 2), A) B e m := by
    obtain ⟨hdeg, hcap⟩ := sourceToPoly5_caps
      (triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ (mixed_amb hamb a b))
    apply dense5_of_order ⟨hdeg, hcap⟩
    intro γ hγ i j d hd
    have hk : b7000 = 131071 := rfl
    apply two_order (τ := A_fam - b7000 + 2 + h) (v := v) hamb (by omega) (by omega) hphys
      (hdeg_mark γ hγ) (F.mark γ hγ).bad.support (F.mark γ hγ).bad.agreement
      (hhits_mark γ hγ) (hres γ hγ) hnode h0 h1 ha hb
    · omega
    · exact le_of_eq (Nat.sub_add_cancel hv.le)
    · exact (spend5_fits _ _ he (by omega)).trans hm
  refine ⟨_, sourceToPoly5_ne_zero hpne, hall 0 (Nat.zero_le _) 0 (Nat.zero_le _), ?_⟩
  intro a ha b hb
  exact ⟨_, hall a ha b hb, entry_steps P a b⟩

lemma tuned5_of {H_fam A_fam : ℕ} {u del} {M : P1.ModelAt H_fam u del} {Γ : Finset K}
    {F : P1.FamilyAt A_fam M Γ} {A_sub : Finset K} {d₀ w a₀ b₀ e m g l : ℕ}
    (ha : Window5 (dense5 M F A_sub (cap4OfRow d₀ w w (w / 2), a₀) b₀ e m) g l) :
    Tuned5 (dense5 M F A_sub (cutBox d₀ w a₀) b₀ e m) d₀ w a₀ b₀ g l := by
  rw [cap4OfRow, min_eq_left (Nat.le_add_right _ _)] at ha
  exact ⟨fun _ hh => hh.1, ha⟩

lemma drive5 {H_fam A_fam : ℕ} {u del} {M : P1.ModelAt H_fam u del} {Γ : Finset K}
    {F : P1.FamilyAt A_fam M Γ} {γ : K} {q : Jets5}
    (hq : q ∈ liftIdeal (mark5 M F γ)) (he : pderiv 2 q = 0) :
    ride q ∈ liftIdeal (mark5 M F γ) := by
  let u := lifted parameter (jetPoint M F γ)
  rw [mark5, in_mark] at hq ⊢
  have ht := dX_eval u q
  have hi (i : Fin 4) : u i.castSucc = jetPoint M F γ i := by simp [u]
  have h₀ : dX (u 0) = u 1 := by
    erw [hi 0, hi 1]
    exact dX_polyJetPoint_0 (K1_14.liftPoly (F.scalar γ))
  have h₁ : dX (u 1) = 2 * u 2 := by
    erw [hi 1, hi 2]
    exact dX_polyJetPoint_1 (K1_14.liftPoly (F.scalar γ))
  have h₃ : dX (u 3) = 0 := by
    erw [hi 3]
    exact dX_C _
  have h₄ : dX (u 4) = 0 := by
    have ht' : u 4 = u 3 ^ p7000 := by
      have hu4 : u 4 = MvPolynomial.eval (jetPoint M F γ) parameter := by
        change u (Fin.last 4) = _
        unfold u
        rw [lifted, Fin.lastCases_last]
      have hu3 : u 3 = jetPoint M F γ 3 := hi 3
      rw [hu4, hu3, parameter, map_pow, MvPolynomial.eval_X]
    rw [ht', dX_pow, h₃, mul_zero]
  change MvPolynomial.eval u q = 0 at hq
  rw [hq, dX_zero, Fin.sum_univ_five, h₀, h₁, h₃, h₄, he, map_zero] at ht
  change MvPolynomial.eval u (ride q) = 0
  rw [ride, map_add, map_add, map_mul, MvPolynomial.eval_X, map_mul, map_ofNat, map_mul,
    MvPolynomial.eval_X, ht]
  ring

lemma high_swap_ride5 {H_fam A_fam : ℕ} {u del} {M : P1.ModelAt H_fam u del} {Γ : Finset K}
    {F : P1.FamilyAt A_fam M Γ} {γ : K} {e m n : ℕ} {q z : Jets5}
    (he : 0 < e) (hq : pderiv 2 q = 0)
    (h : high (liftIdeal (mark5 M F γ)) e (m + 1) (q ^ n * z)) :
    high (liftIdeal (mark5 M F γ)) e (m + 1) ((ride q) ^ (m + 1) * z) := by
  have ht : (mark5 M F γ).IsPrime := point_prime _ _
  have hp : (liftIdeal (mark5 M F γ)).IsPrime := Ideal.map_isPrime_of_equiv _
  by_cases hh : q ∈ liftIdeal (mark5 M F γ)
  · rw [mul_comm]
    exact (high.pow he (drive5 hh hq) _).mul he _
  exact (h.cancel he hp (fun h => hh (hp.mem_of_pow_mem _ h))).mul he _

lemma agrees_peel5 {H_fam A_fam : ℕ} {u del} {M : P1.ModelAt H_fam u del} {Γ : Finset K}
    {F : P1.FamilyAt A_fam M Γ} {A_sub : Finset K} {d₀ w a₀ b₀ e m n : ℕ}
    {W : Ideal Poly5} {q z : Jets5}
    (h : agrees5 (dense5 M F A_sub (cutBox d₀ w a₀) b₀ e m) (q ^ n * z))
    (hb : baseOf (dense5 M F A_sub (cutBox d₀ w a₀) b₀ e m) W) (hp : W.IsPrime)
    (he : 0 < e) (hn : 2 * (m + 1) ≤ n) (hq : q ≠ 0)
    (h₂ : pderiv 2 q = 0) (h₁ : pderiv 1 q ∉ liftIdeal W)
    (hc : ride q ∉ liftIdeal W) : z ∈ liftIdeal W := by
  have hP : (liftIdeal W).IsPrime := Ideal.map_isPrime_of_equiv _
  obtain ⟨f, hf, hf'⟩ := h
  by_cases hz : z = 0
  · exact hz.symm ▸ Ideal.zero_mem _
  have hh := sizeTrade hf.1 hf' hq hz (fun h => hc (h.symm ▸ Ideal.zero_mem _))
    (fun h => h₁ (h.symm ▸ Ideal.zero_mem _)) hn
  have ha : agrees5 (dense5 M F A_sub (cutBox d₀ w a₀) b₀ e m) ((ride q) ^ (m + 1) * z) := by
    refine ⟨_, ⟨hh, ?_⟩, AlgEquiv.apply_symm_apply _ _⟩
    intro γ hγ l hl
    rw [AlgEquiv.apply_symm_apply]
    have ht : high (liftIdeal (mark5 M F γ)) e (m + 1) (q ^ n * z) := by
      rw [← hf']
      exact fun a ht => hf.2 γ hγ _ (Nat.le_of_lt_succ ht)
    exact high_swap_ride5 he h₂ ht l (Nat.lt_succ_of_le hl)
  exact (hP.mem_or_mem (ha.atBase hb)).resolve_left (fun h => hc (hP.mem_of_pow_mem _ h))

lemma agrees_peelAll5 {H_fam A_fam : ℕ} {u del} {M : P1.ModelAt H_fam u del} {Γ : Finset K}
    {F : P1.FamilyAt A_fam M Γ} {A_sub : Finset K} {d₀ w a₀ b₀ e m n g : ℕ}
    {W : Ideal Poly5} {t v : Fin 5} {q z : Jets5}
    (h : ∀ i ≤ g, agrees5 (dense5 M F A_sub (cutBox d₀ w a₀) b₀ e m)
      ((pderiv v)^[i] (q ^ n * z)))
    (hb : baseOf (dense5 M F A_sub (cutBox d₀ w a₀) b₀ e m) W) (hp : W.IsPrime)
    (he : 0 < e) (hn : 2 * (m + 1) ≤ n)
    (hu : flip t v) (hl : Lock (liftIdeal W) v) (hm : OpenThree (liftIdeal W))
    (hW : extend (liftIdeal W) v = Ideal.span {q}) (hq : q ≠ 0) (hd : q.totalDegree < p7000) :
    allThrough (liftIdeal W) v g z := by
  have hP : (liftIdeal W).IsPrime := Ideal.map_isPrime_of_equiv _
  obtain ⟨h₂, hv⟩ := gen_static hP hl hW hd
  have hpow : pderiv v (q ^ n) = 0 := by rw [pderiv_pow, hv]; simp
  intro i hi
  have ht := h i hi
  rw [iter_fixed hpow] at ht
  exact agrees_peel5 ht hb hp he hn hq h₂ (gen_live hP hl hW hd hq hm) (ride_out hP hl hu hW hd hq hm)

lemma tuned5_avoid_lock {H_fam A_fam : ℕ} {u del} {M : P1.ModelAt H_fam u del} {Γ : Finset K}
    {F : P1.FamilyAt A_fam M Γ} {A_sub : Finset K} {d₀ w a₀ b₀ e m g : ℕ}
    {W : Ideal Poly5} {x y : Jets5} {t v : Fin 5}
    (h : Tuned5 (dense5 M F A_sub (cutBox d₀ w a₀) b₀ e m) d₀ w a₀ b₀ g g)
    (hp : W.IsPrime) (ha : Axes (liftIdeal W) x y) (h₃ : d5 W = 3)
    (hu : flip t v) (hl : Lock (liftIdeal W) v) (hm : OpenThree (liftIdeal W))
    (he : 0 < e) (hn : 2 * (m + 1) ≤ g + 1) (hg : g < p7000) (hw : w / 2 ≤ g)
    (hd : d₀ + a₀ + b₀ < p7000) :
    ¬ baseOf (dense5 M F A_sub (cutBox d₀ w a₀) b₀ e m) W := by
  intro hb
  obtain ⟨f, hf, hf0, hgrid, hj⟩ := gridOf5 h hu hb
  have hs := (box_total (h.size _ hf)).trans_lt hd
  have hE : (pack BaseField f).degreeOf 2 ≤ g := by
    rw [degreeOf_eq_sup]
    exact Finset.sup_le fun _ h₀ => (box5 (h.size _ hf) h₀).2.1.trans hw
  have hNe : pack BaseField f ≠ 0 := (pack BaseField).injective.ne (by simpa using hf0)
  obtain ⟨q, hq, hq0, hqsmall, hdv⟩ := hgrid.power ha h₃ hl hu hm hg hs hE hNe
  have hpr := extended ha.prime v
  have hprime : Prime q := (Ideal.span_singleton_prime hq0).mp (hq ▸ hpr)
  obtain ⟨a, ha'⟩ := hdv
  have ha₀ : a ≠ 0 := right_ne_zero_of_mul (ha' ▸ hNe)
  obtain ⟨s, hs', hsn⟩ :=
    (hprime.finiteMultiplicity_iff_ne_zero.mpr ha₀).exists_eq_pow_mul_and_not_dvd
  have hs0 : s ≠ 0 := right_ne_zero_of_mul (hs' ▸ ha₀)
  have hh : pack BaseField f = q ^ (g + 1 + multiplicity q a) * s := by
    rw [ha', pow_add q (g + 1), mul_assoc, ← hs']
  rw [hh] at hj hE hs
  have ht := agrees_peelAll5 hj hb hp he (hn.trans (Nat.le_add_right _ _)) hu hl hm hq hq0 hqsmall
  rw [totalDegree_mul_of_isDomain (pow_ne_zero _ hq0) hs0] at hs
  rw [degreeOf_mul_eq (pow_ne_zero _ hq0) hs0] at hE
  have hout := hl.project ha.prime (by omega : s.totalDegree < p7000) (by omega : s.degreeOf 2 ≤ g) ht
  exact hsn (Ideal.mem_span_singleton.mp (hq ▸ hout))

/-- **Parametric `Tuned5.away`:** Unconditional Order-2 `Tuned` escape (covering BOTH
`ClearAxes.escape` and `Lock`) for any `(H_fam, A_fam)`. -/
theorem tuned5_away {H_fam A_fam : ℕ} {u del} {M : P1.ModelAt H_fam u del} {Γ : Finset K}
    {F : P1.FamilyAt A_fam M Γ} {A_sub : Finset K} {d₀ w a₀ b₀ e m g : ℕ}
    {W : Ideal Poly5} {x y : Jets5}
    (h : Tuned5 (dense5 M F A_sub (cutBox d₀ w a₀) b₀ e m) d₀ w a₀ b₀ g g)
    (hp : W.IsPrime) (ha : Axes (liftIdeal W) x y) (h₃ : d5 W = 3)
    (ht : movingAt (liftIdeal W) 2) (hm : OpenThree (liftIdeal W))
    (he : 0 < e) (hn : 2 * (m + 1) ≤ g + 1) (hg : g < p7000) (hw : w ≤ g + g)
    (hd : d₀ + a₀ + b₀ < p7000) :
    ¬ baseOf (dense5 M F A_sub (cutBox d₀ w a₀) b₀ e m) W := by
  have hw' : w / 2 ≤ g := by omega
  rcases fork ha h₃ ht with hs | ⟨u, v, hu, hl⟩
  · exact h.clear hd hw hw' hw' hs hm
  · exact tuned5_avoid_lock h hp ha h₃ hu hl hm he hn hg hw' hd

/-! ### Section 4: `O(1)` Convex Endpoint Certificate `O2BandCert` -/

/-- Convexity of `spend5 (c + h) (3 * h) e m` in `h` over `[lo, hi]`. -/
lemma spend5_convex (c e m lo hi h : ℕ) (hl : lo ≤ h) (hr : h ≤ hi) :
    ((hi - lo : ℕ) : ℤ) * (spend5 (c + h) (3 * h) e m : ℤ) ≤
      ((hi - h : ℕ) : ℤ) * (spend5 (c + lo) (3 * lo) e m : ℤ) +
      ((h - lo : ℕ) : ℤ) * (spend5 (c + hi) (3 * hi) e m : ℤ) := by
  unfold spend5
  have hlin : ((hi - lo : ℕ) : ℤ) * (h : ℤ) =
      ((hi - h : ℕ) : ℤ) * (lo : ℤ) + ((h - lo : ℕ) : ℤ) * (hi : ℤ) := by
    zify [hl, hr, hl.trans hr]; ring
  have hsub : ((hi - lo : ℕ) : ℤ) * ((c + h - 3 * h * e : ℕ) : ℤ) ≤
      ((hi - h : ℕ) : ℤ) * ((c + lo - 3 * lo * e : ℕ) : ℤ) +
      ((h - lo : ℕ) : ℤ) * ((c + hi - 3 * hi * e : ℕ) : ℤ) := by
    by_cases hpos : 3 * h * e ≤ c + h
    · have h1 : ((c + h - 3 * h * e : ℕ) : ℤ) = (c : ℤ) + h - 3 * h * e := by
        zify [hpos]
      have h2 : (c : ℤ) + lo - 3 * lo * e ≤ ((c + lo - 3 * lo * e : ℕ) : ℤ) := by
        by_cases h2p : 3 * lo * e ≤ c + lo
        · zify [h2p]; linarith
        · have : c + lo - 3 * lo * e = 0 := by omega
          rw [this, Nat.cast_zero]
          have : (c : ℤ) + lo < 3 * lo * e := by exact_mod_cast (show c + lo < 3 * lo * e by omega)
          linarith
      have h3 : (c : ℤ) + hi - 3 * hi * e ≤ ((c + hi - 3 * hi * e : ℕ) : ℤ) := by
        by_cases h3p : 3 * hi * e ≤ c + hi
        · zify [h3p]; linarith
        · have : c + hi - 3 * hi * e = 0 := by omega
          rw [this, Nat.cast_zero]
          have : (c : ℤ) + hi < 3 * hi * e := by exact_mod_cast (show c + hi < 3 * hi * e by omega)
          linarith
      have h2' := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (hi - h))
      have h3' := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (h - lo))
      have hsum : ((hi - lo : ℕ) : ℤ) = ((hi - h : ℕ) : ℤ) + ((h - lo : ℕ) : ℤ) := by
        zify [hl, hr, hl.trans hr]; ring
      rw [h1]
      linear_combination h2' + h3' + (1 - 3 * (e : ℤ)) * hlin + (c : ℤ) * hsum
    · have hz : c + h - 3 * h * e = 0 := by omega
      rw [hz, Nat.cast_zero, mul_zero]
      positivity
  have hsub' := mul_le_mul_of_nonneg_right hsub (Nat.cast_nonneg (m / e))
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  linear_combination 3 * (m : ℤ) * hlin + hsub'

/-- Compact certificate for an Order-2 2-pole `Tuned_O2` donor valid across all `h ∈ [lo, hi]`. -/
structure O2BandCert where
  D : ℕ
  w : ℕ
  S : ℕ
  A : ℕ
  B : ℕ
  g : ℕ
  s_a : ℕ
  l_a : ℕ
  s_b : ℕ
  l_b : ℕ
  e : ℕ
  m : ℕ
deriving DecidableEq

/-- `O(1)` decidable endpoint check for `O2BandCert` at `(T, lo, hi)`. -/
def O2BandCert.valid (p : O2BandCert) (T lo hi : ℕ) : Prop :=
  let C := Fast.card p.D p.w
  let F := Fast.nodes p.D p.w p.S
  let ρ := Fast.bonus p.D p.w p.g p.A p.s_a p.l_a
  let σ := Fast.bonus p.D p.w p.g p.B p.s_b p.l_b
  let gap := T - 131071 + 2
  let vLo := spend5 (gap + lo) (3 * lo) p.e p.m
  let vHi := spend5 (gap + hi) (3 * hi) p.e p.m
  131071 ≤ T ∧ 0 < lo ∧ lo ≤ hi ∧ hi < 2130706433 ∧
  p.w ≤ p.D ∧ 2 * p.w ≤ p.S ∧ p.g ≤ p.D ∧
  p.s_a ≤ p.w ∧ p.D + p.s_a + p.l_a ≤ p.A + 1 + p.w ∧ p.D ≤ p.A + 1 ∧
  p.s_b ≤ p.w ∧ p.D + p.s_b + p.l_b ≤ p.B + 1 + p.w ∧ p.D ≤ p.B + 1 ∧
  0 < p.e ∧
  vLo < p.S * T + 2 * lo * (p.D + p.w) ∧
  vHi < p.S * T + 2 * hi * (p.D + p.w) ∧
  0 < Band.ticket C F 262144 p.S T vLo (131071 + lo) lo p.A p.B ρ σ ∧
  0 < Band.ticket C F 262144 p.S T vHi (131071 + hi) hi p.A p.B ρ σ ∧
  2 * (p.m + 1) ≤ p.g + 1 ∧ p.g < p7000 ∧ p.w ≤ p.g + p.g ∧ p.D + p.A + p.B < p7000

instance (p : O2BandCert) (T lo hi : ℕ) : Decidable (p.valid T lo hi) := by
  unfold O2BandCert.valid; infer_instance

/-- From `p.valid A_fam lo hi`, produce the certified Order-2 `Tuned` donor at any `h ∈ [lo, hi]`. -/
theorem O2BandCert.tuned {p : O2BandCert} {H_fam A_fam lo hi : ℕ}
    (hv : p.valid A_fam lo hi)
    {u del} (M : P1.ModelAt H_fam u del) {Γ : Finset K} (F : P1.FamilyAt A_fam M Γ)
    (hl : lo ≤ M.overhead.toNat) (hr : M.overhead.toNat ≤ hi) :
    Tuned5 (dense5 M F Γ (cutBox p.D p.w p.A) p.B p.e p.m) p.D p.w p.A p.B p.g p.g := by
  unfold O2BandCert.valid at hv
  dsimp only at hv
  obtain ⟨hT, hlo0, hlohi, hhi_lt, hwD, h2wS, hgD, hsa, hha, hDa, hsb, hhb, hDb,
    he0, hvLo, hvHi, htLo, htHi, _, _, _, _⟩ := hv
  set h := M.overhead.toNat
  set gap := A_fam - 131071 + 2
  set vH := spend5 (gap + h) (3 * h) p.e p.m
  set vLo := spend5 (gap + lo) (3 * lo) p.e p.m
  set vHi := spend5 (gap + hi) (3 * hi) p.e p.m
  set C := Fast.card p.D p.w
  set Fn := Fast.nodes p.D p.w p.S
  set ρ := Fast.bonus p.D p.w p.g p.A p.s_a p.l_a
  set σ := Fast.bonus p.D p.w p.g p.B p.s_b p.l_b
  have hC_eq : table p.D p.w = C := Fast.card_eq hwD
  have hF_eq : nodeFee p.D p.w p.S = Fn := Fast.nodes_eq p.D p.w p.S
  have hC_nn : 0 ≤ C.count := by rw [← hC_eq, table_count]; exact Nat.cast_nonneg _
  have hconv := spend5_convex gap p.e p.m lo hi h hl hr
  have hvH : vH < p.S * A_fam + 2 * h * (p.D + p.w) := by
    by_cases heq : lo = hi
    · have : h = lo := by omega
      subst this; exact hvLo
    have hpos : (0 : ℤ) < ((hi - lo : ℕ) : ℤ) := by omega
    have hlin : ((hi - lo : ℕ) : ℤ) * (h : ℤ) =
        ((hi - h : ℕ) : ℤ) * (lo : ℤ) + ((h - lo : ℕ) : ℤ) * (hi : ℤ) := by
      zify [hl, hr, hlohi]; ring
    have hsum : ((hi - lo : ℕ) : ℤ) = ((hi - h : ℕ) : ℤ) + ((h - lo : ℕ) : ℤ) := by
      zify [hl, hr, hlohi]; ring
    have h1 : (vLo : ℤ) + 1 ≤ (p.S : ℤ) * A_fam + 2 * (lo : ℤ) * (p.D + p.w) := by exact_mod_cast hvLo
    have h2 : (vHi : ℤ) + 1 ≤ (p.S : ℤ) * A_fam + 2 * (hi : ℤ) * (p.D + p.w) := by exact_mod_cast hvHi
    have h1' := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (hi - h))
    have h2' := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (h - lo))
    have hcomb : ((hi - lo : ℕ) : ℤ) * ((vH : ℤ) + 1) ≤
        ((hi - lo : ℕ) : ℤ) * ((p.S : ℤ) * A_fam + 2 * (h : ℤ) * (p.D + p.w)) := by
      linear_combination hconv + h1' + h2' - 2 * ((p.D : ℤ) + p.w) * hlin - ((p.S : ℤ) * A_fam - 1) * hsum
    have hlt := le_of_mul_le_mul_left hcomb hpos
    exact_mod_cast (show (vH : ℤ) < (p.S : ℤ) * A_fam + 2 * (h : ℤ) * (p.D + p.w) by omega)
  have htH : 0 < Band.ticket C Fn 262144 p.S A_fam vH (131071 + h) h p.A p.B ρ σ := by
    by_cases heq : lo = hi
    · have : h = lo := by omega
      subst this; exact htLo
    have hpos : (0 : ℤ) < ((hi - lo : ℕ) : ℤ) := by omega
    have hlin : ((hi - lo : ℕ) : ℤ) * (h : ℤ) =
        ((hi - h : ℕ) : ℤ) * (lo : ℤ) + ((h - lo : ℕ) : ℤ) * (hi : ℤ) := by
      zify [hl, hr, hlohi]; ring
    have hsum : ((hi - lo : ℕ) : ℤ) = ((hi - h : ℕ) : ℤ) + ((h - lo : ℕ) : ℤ) := by
      zify [hl, hr, hlohi]; ring
    have hcv_mul : 72 * ((p.A : ℤ) + 1) * (p.B + 1) * C.count *
        (((hi - lo : ℕ) : ℤ) * (vH : ℤ)) ≤
        72 * ((p.A : ℤ) + 1) * (p.B + 1) * C.count *
        (((hi - h : ℕ) : ℤ) * (vLo : ℤ) + ((h - lo : ℕ) : ℤ) * (vHi : ℤ)) :=
      mul_le_mul_of_nonneg_left hconv (by positivity)
    have h1' : ((hi - h : ℕ) : ℤ) ≤
        ((hi - h : ℕ) : ℤ) * Band.ticket C Fn 262144 p.S A_fam vLo (131071 + lo) lo p.A p.B ρ σ :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) (by omega)
    have h2' : ((h - lo : ℕ) : ℤ) ≤
        ((h - lo : ℕ) : ℤ) * Band.ticket C Fn 262144 p.S A_fam vHi (131071 + hi) hi p.A p.B ρ σ :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) (by omega)
    have hid : ((hi - lo : ℕ) : ℤ) *
        Band.ticket C Fn 262144 p.S A_fam vH (131071 + h) h p.A p.B ρ σ ≥
        ((hi - h : ℕ) : ℤ) * Band.ticket C Fn 262144 p.S A_fam vLo (131071 + lo) lo p.A p.B ρ σ +
        ((h - lo : ℕ) : ℤ) * Band.ticket C Fn 262144 p.S A_fam vHi (131071 + hi) hi p.A p.B ρ σ := by
      unfold Band.ticket net
      push_cast
      have hsub := sub_nonneg.mpr hcv_mul
      have hdiff : ((hi - lo : ℕ) : ℤ) *
          (3 * ((p.A : ℤ) + 1) * (p.B + 1) * (24 * ((p.S : ℤ) * A_fam - vH) * C.count -
            12 * (131071 + (h : ℤ)) * C.degree + 12 * C.income - 2 * 262144 * Fn) +
            (p.B + 1 : ℤ) * h * ρ + (p.A + 1 : ℤ) * h * σ) -
          (((hi - h : ℕ) : ℤ) * (3 * ((p.A : ℤ) + 1) * (p.B + 1) * (24 * ((p.S : ℤ) * A_fam - vLo) * C.count -
            12 * (131071 + (lo : ℤ)) * C.degree + 12 * C.income - 2 * 262144 * Fn) +
            (p.B + 1 : ℤ) * lo * ρ + (p.A + 1 : ℤ) * lo * σ) +
          ((h - lo : ℕ) : ℤ) * (3 * ((p.A : ℤ) + 1) * (p.B + 1) * (24 * ((p.S : ℤ) * A_fam - vHi) * C.count -
            12 * (131071 + (hi : ℤ)) * C.degree + 12 * C.income - 2 * 262144 * Fn) +
            (p.B + 1 : ℤ) * hi * ρ + (p.A + 1 : ℤ) * hi * σ)) =
          72 * ((p.A : ℤ) + 1) * (p.B + 1) * C.count *
            (((hi - h : ℕ) : ℤ) * (vLo : ℤ) + ((h - lo : ℕ) : ℤ) * (vHi : ℤ)) -
          72 * ((p.A : ℤ) + 1) * (p.B + 1) * C.count * (((hi - lo : ℕ) : ℤ) * (vH : ℤ)) := by
        linear_combination
          (3 * ((p.A : ℤ) + 1) * (p.B + 1) * (24 * ((p.S : ℤ) * A_fam) * C.count -
            12 * 131071 * C.degree + 12 * C.income - 2 * 262144 * Fn)) * hsum +
          (-36 * ((p.A : ℤ) + 1) * (p.B + 1) * C.degree + (p.B + 1 : ℤ) * ρ + (p.A + 1 : ℤ) * σ) * hlin
      linarith only [hsub, hdiff]
    have hmul_pos : 0 < ((hi - lo : ℕ) : ℤ) *
        Band.ticket C Fn 262144 p.S A_fam vH (131071 + h) h p.A p.B ρ σ := by
      linarith only [hpos, h1', h2', hid, hsum]
    exact pos_of_mul_pos_right hmul_pos hpos.le
  have hbud : Budget5 h p.S A_fam (b7000 + h) p.D p.w p.w (p.w / 2)
      p.g p.g p.A p.B vH := by
    refine Band.budget hwD h2wS (Fast.earn hwD hgD hsa hha hDa)
      (Fast.earn hwD hgD hsb hhb hDb) ?_
    rw [hC_eq, hF_eq]
    exact htH
  exact tuned5_of (rounded_window5 M F hT (by omega) (by change h < 2130706433; omega)
    he0 le_rfl hvH hbud)

/-- Direct escape corollary from `O2BandCert.valid`: every 3-fold prime `W : Ideal Poly5` with
`Axes`, `movingAt 2`, and `OpenThree` admits a nonzero cut `f ∈ dense5` outside `W`! -/
theorem O2BandCert.escape {p : O2BandCert} {H_fam A_fam lo hi : ℕ}
    (hv : p.valid A_fam lo hi)
    {u del} (M : P1.ModelAt H_fam u del) {Γ : Finset K} (F : P1.FamilyAt A_fam M Γ)
    (hl : lo ≤ M.overhead.toNat) (hr : M.overhead.toNat ≤ hi)
    {W : Ideal Poly5} {x y : Jets5}
    (hp : W.IsPrime) (ha : Axes (liftIdeal W) x y) (h₃ : d5 W = 3)
    (ht : movingAt (liftIdeal W) 2) (hm : OpenThree (liftIdeal W)) :
    ∃ f ∈ dense5 M F Γ (cutBox p.D p.w p.A) p.B p.e p.m, f ∉ W := by
  have htun := p.tuned hv M F hl hr
  unfold O2BandCert.valid at hv
  dsimp only at hv
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, he0, _, _, _, _, hn, hg, hw, hd⟩ := hv
  have hnot := tuned5_away htun hp ha h₃ ht hm he0 hn hg hw hd
  unfold baseOf at hnot
  push Not at hnot
  exact hnot

end

end Koala7065.QuadO2Tuned

import ProximityPrize.SubmissionLower.ProofFullColumns7054
import ProximityPrize.SubmissionLower.ProofFullCapacity7054
import ProximityPrize.SubmissionLower.ProofRectSelection7054
import ProximityPrize.SubmissionLower.ProofRectTriangle7054
import ProximityPrize.SubmissionLower.LiftPack7049

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

/-!
# Self-Contained Pure Order-2 Columns, Contact, and `Jets5` Escape Engine (`QuadO2Escape7065.lean`)

Provides parameter-free (no `35387`/`178914` legacy dependence) Order-2 infrastructure built
exclusively on already-compiled clean `.olean`s:
1. `Cols`: `Table`, `tally`, `table`, `columnRank`, `nodeFee`, `net`, and `Budget5`.
2. `Jets`: `ClearAxes`, `OpenThree`, `ClearAxes.escape`, `hyper_pow`, `stepWt`/`wordWt`/`iterateD`,
   `high`, `pderivX`/`dX_eval`/`ride`/`ride_e`/`sizeTrade`, `Screen.{coord, linemap, extend, Lock,
   allThrough, flip, principal, gen_static, gen_live, gen_across, ride_out, grid5, grid5.power, fork}`,
   `cutBox`, `Window5`, `Tuned5`, `agrees5`, `gridOf5`.
3. `Contact`: `orderAt_vanishes`, `step_vanish`, `row_partial`, `zero_at`, `entry`, `entry_steps`,
   `Propagates`, `Propagates.down`, `Propagates.word`.
-/

namespace Koala7065.QuadO2Escape

noncomputable section

/-! ### Section 1: Pure Columns `Table`, `nodeFee`, `net`, and `Budget5` -/

namespace Cols

open Finset Koala7000.TriNodeRank Koala7000.Plucker Koala7054.Columns
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}

lemma sqPlus_eq {x : ℤ} (h : 0 ≤ x) : sqPlus x = x * (x + 1) := by
  simp only [sqPlus, Int.toNat_of_nonneg h]

lemma sqPlus_zero {x : ℤ} (h : x ≤ 0) : sqPlus x = 0 := by
  simp [sqPlus, show x.toNat = 0 by omega]

lemma row_sum {i S : ℕ} (hi : i ≤ radius w a) (ha : a ≤ w) (hw : w ≤ D)
    (hs : 2 * w ≤ S) :
    2 * (∑ q ∈ Ico a (D + 1), rowRank S w q a i) =
      (rowTop S w a i - a) * (rowTop S w a i - a + 1) -
      sqPlus (rowTop S w a i - D - 1) -
      (rowLow w a i - a) * (rowLow w a i - a + 1) := by
  have h : a ≤ D + 1 := by omega
  unfold rowRank
  rw [Finset.sum_sub_distrib, mul_sub, sqPlus_sum _ h, sqPlus_sum _ h]
  unfold rowLow rowTop radius
  unfold radius at hi
  rw [sqPlus_eq (x := (S : ℤ) + w - 2 * a + min a (w - a) - 2 * i - a) (by omega),
      sqPlus_eq (x := (w : ℤ) - min a (w - a) + i - a) (by omega),
      sqPlus_zero (x := (w : ℤ) - min a (w - a) + i - D - 1) (by omega), sub_zero]

lemma clip_sum (x : ℤ) (m : ℕ) :
    6 * (∑ i ∈ range m, sqPlus (x - 2 * i)) =
      quadratic x (-2) (min m ((x + 1).toNat / 2)) := by
  let n := min m ((x + 1).toNat / 2)
  have h : range n ⊆ range m := range_mono (min_le_left _ _)
  have he : ∑ i ∈ range n, sqPlus (x - 2 * i) = ∑ i ∈ range m, sqPlus (x - 2 * i) := by
    apply Finset.sum_subset h
    intro i hi hi'
    simp only [mem_range, n] at hi hi'
    exact sqPlus_zero (by omega)
  rw [← he, ← quadratic_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simp only [n, mem_range] at hi
  rw [sqPlus_eq (by omega)]
  ring

/-- Twelve times the ordinary rank attributed to a single column. -/
def columnRank (S D w a : ℕ) : ℤ :=
  let r := radius w a
  let x : ℤ := (S : ℤ) + w - 3 * a + r
  let y : ℤ := (S : ℤ) + w - D - 2 * a + r - 1
  let z : ℤ := (w : ℤ) - a - r
  quadratic x (-2) (r + 1) - quadratic y (-2) (min (r + 1) ((y + 1).toNat / 2)) -
    quadratic z 1 (r + 1)

lemma rank_column {S : ℕ} (ha : a ≤ w) (hw : w ≤ D) (hs : 2 * w ≤ S) :
    12 * (∑ i ∈ range (radius w a + 1), ∑ q ∈ Ico a (D + 1), rowRank S w q a i) =
      columnRank S D w a := by
  let r := radius w a
  let x : ℤ := (S : ℤ) + w - 3 * a + r
  let y : ℤ := (S : ℤ) + w - D - 2 * a + r - 1
  let z : ℤ := (w : ℤ) - a - r
  have h (i : ℕ) (hi : i ∈ range (r + 1)) :
      2 * (∑ q ∈ Ico a (D + 1), rowRank S w q a i) =
        (x + -2 * i) * (x + -2 * i + 1) - sqPlus (y - 2 * i) - (z + 1 * i) * (z + 1 * i + 1) := by
    have ht : rowTop S w a i - a = x + -2 * i := by unfold rowTop x r; ring
    have hp : rowTop S w a i - D - 1 = y - 2 * i := by unfold rowTop y r; ring
    have hb : rowLow w a i - a = z + 1 * i := by unfold rowLow z r; ring
    rw [row_sum (Nat.le_of_lt_succ (mem_range.mp hi)) ha hw hs, ht, hp, hb]
  rw [show (12 : ℤ) = 6 * 2 by decide, mul_assoc, Finset.mul_sum, Finset.sum_congr rfl h,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib, mul_sub, mul_sub, quadratic_sum, clip_sum,
      quadratic_sum]
  rfl

lemma rank_formula {S : ℕ} (hw : w ≤ D) (hs : 2 * w ≤ S) :
    12 * (triRank S D w w (w / 2) : ℤ) =
      ∑ a ∈ range (w + 1), columnRank S D w a := by
  rw [rank_columns hs, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a ha => rank_column (Nat.le_of_lt_succ (mem_range.mp ha)) hw hs

def tally (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => tally f n + f n

lemma tally_eq (f : ℕ → ℤ) (n : ℕ) :
    tally f n = ∑ a ∈ range n, f a := by
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [tally, ih, sum_range_succ]

structure Table where
  count : ℤ
  degree : ℤ
  income : ℤ
  loss : ℤ
deriving DecidableEq

def table (D w : ℕ) : Table :=
  let n := w + 1
  { count := tally (fun a => atoms D w a) n
    degree := tally (fun a => (atoms D w a : ℤ) * (D + a)) n
    income := tally (fun a => (atoms D w a : ℤ) * (2 * a + radius w a)) n
    loss := tally (spread D w) n }

def nodeFee (D w S : ℕ) := tally (columnRank S D w) (w + 1)

lemma table_count (D w : ℕ) :
    (table D w).count = (triCount D w w (w / 2) : ℤ) := by
  simp [table, support_count, tally_eq]

lemma table_degree (hw : w ≤ D) :
    (table D w).degree = 2 * (triDegreeSum D w w (w / 2) : ℤ) := by
  simp only [table, tally_eq, support_degree hw]

lemma table_income (D w : ℕ) :
    (table D w).income = 2 * (triIndexSum D w w (w / 2) : ℤ) := by
  simp only [table, tally_eq, support_index]

lemma table_loss (hw : w ≤ D) :
    24 * (pluckerG D w w (w / 2) (D + w) 0 : ℤ) ≤ (table D w).loss := by
  simp only [table, tally_eq]
  exact price_bound hw

lemma table_rank {S : ℕ} (hw : w ≤ D) (hs : 2 * w ≤ S) :
    nodeFee D w S = 12 * (triRank S D w w (w / 2) : ℤ) := by
  simp only [nodeFee, tally_eq, rank_formula hw hs]

def net (C : Table) (F : ℤ) (N S T v : ℕ) (k : ℤ) : ℤ :=
  24 * ((S : ℤ) * T - v) * C.count - 12 * k * C.degree + 12 * C.income - 2 * N * F

def Budget5 (h S T k D w t u g f A B v : ℕ) : Prop :=
  0 < ((A + 1 : ℤ) * (B + 1 : ℤ) *
        (((S : ℤ) * T - (v : ℤ)) * triCount D w t u - (k : ℤ) * triDegreeSum D w t u +
        triIndexSum D w t u - (Fintype.card K1.I : ℤ) * triRank S D w t u) +
      (B + 1 : ℤ) * (h : ℤ) * ((A + 1 : ℤ) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g) +
      (A + 1 : ℤ) * (h : ℤ) * ((B + 1 : ℤ) * pluckerU D w t u (D + w) f - pluckerG D w t u (D + w) f))

end Cols

/-! ### Section 2: Pure `Jets5` `ClearAxes`, `OpenThree`, `ride`, `sizeTrade`, `Screen`, and `Tuned5` -/

namespace Jets

open Finset MvPolynomial
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasCap4_hasseZ4)
open Koala7000.StaticDiff (dX dX_add dX_zero dX_mul dX_one dX_sub dX_neg dX_C)
open Koala7000.Bezout3Cap (emb45Exp emb45Exp_apply_castSucc emb45Exp_apply_last)
open Koala7000.StaticSurface (sup_weight_mul_field)
open Koala7014.Bezout4Cap (Class4 hasCap4_zero)
open Koala7044.Five Koala7044.Seed Koala7049.Lift
open Koala7054.Rect (System baseOf sum_size smul_size small_cast5 Axes dim height_jet
  movingAt first_order liftIdeal lifted packed_evaluation)
open scoped Classical BigOperators ENat

local instance : CommRing Poly5 := inferInstance

variable {W : Ideal Jets5} {x y : Jets5} {i j : ℕ}
variable {t : Fin 5} {a b c n l k m g w : ℕ} {f q : Jets5}

structure ClearAxes (W : Ideal Jets5) (x y : Jets5) extends Axes W x y where
  dim3 : dim W = 3
  xe : pderiv 2 x ∉ W
  ye : pderiv 2 y ∉ W

lemma ClearAxes.step (b : ClearAxes W x y)
    (i : Fin 5) (hf : f ∈ W) (hz : pderiv 3 f ∈ W) (hv : pderiv 4 f ∈ W) :
    pderiv i f ∈ W := b.toAxes.singular b.dim3 hf hz hv i

lemma ClearAxes.extend (b : ClearAxes W x y) (hf : f ∈ W)
    (he : pderiv 2 f = 0) (hv : pderiv 4 f ∈ W) : pderiv 3 f ∈ W := by
  have h := b.step (f := pderiv 3 f * x - pderiv 3 x * f) 2
    (W.sub_mem (W.mul_mem_left _ b.xmem) (W.mul_mem_left _ hf))
    (by
      simp only [map_sub, Derivation.leibniz, smul_eq_mul]
      rw [mul_comm (pderiv 3 f) (pderiv 3 x), add_sub_add_left_eq_sub]
      exact W.sub_mem (W.mul_mem_right _ b.xmem) (W.mul_mem_right _ hf))
    (by
      simp only [map_sub, Derivation.leibniz, smul_eq_mul]
      exact W.sub_mem (W.add_mem (W.mul_mem_left _ b.vx) (W.mul_mem_right _ b.xmem))
        (W.add_mem (W.mul_mem_left _ hv) (W.mul_mem_right _ hf)))
  simp only [map_sub, Derivation.leibniz, smul_eq_mul, he, mul_zero, zero_add] at h
  exact (b.prime.mem_or_mem ((W.add_mem_iff_left (W.mul_mem_right _ b.xmem)).mp
    ((W.sub_mem_iff_left (W.mul_mem_right _ hf)).mp h))).resolve_right b.xe

lemma ClearAxes.extendV (b : ClearAxes W x y) (hf : f ∈ W)
    (he : pderiv 2 f = 0) (hz : pderiv 3 f ∈ W) : pderiv 4 f ∈ W := by
  have h := b.step (f := pderiv 4 f * y - pderiv 4 y * f) 2
    (W.sub_mem (W.mul_mem_left _ b.ymem) (W.mul_mem_left _ hf))
    (by
      simp only [map_sub, Derivation.leibniz, smul_eq_mul]
      exact W.sub_mem (W.add_mem (W.mul_mem_left _ b.zy) (W.mul_mem_right _ b.ymem))
        (W.add_mem (W.mul_mem_left _ hz) (W.mul_mem_right _ hf)))
    (by
      simp only [map_sub, Derivation.leibniz, smul_eq_mul]
      rw [mul_comm (pderiv 4 f) (pderiv 4 y), add_sub_add_left_eq_sub]
      exact W.sub_mem (W.mul_mem_right _ b.ymem) (W.mul_mem_right _ hf))
  simp only [map_sub, Derivation.leibniz, smul_eq_mul, he, mul_zero, zero_add] at h
  exact (b.prime.mem_or_mem ((W.add_mem_iff_left (W.mul_mem_right _ b.ymem)).mp
    ((W.sub_mem_iff_left (W.mul_mem_right _ hf)).mp h))).resolve_right b.ye

/-- Remaining coordinates have no low-degree relation after removing `Z` and `E`. -/
def OpenThree (W : Ideal Jets5) : Prop :=
  ∀ p : Jets5, p ≠ 0 → p.totalDegree < p7000 → pderiv 1 p = 0 → pderiv 2 p = 0 → p ∉ W

lemma ClearAxes.takeE (b : ClearAxes W x y) (h : FullRect W f (m + 1) (g + 1)) :
    FullRect W (pderiv 2 f) m g := by
  intro i hi j hj
  rw [← dmix]
  exact b.step 2 (h i (by omega) j (by omega))
    (by rw [z_mix]; exact h _ (by omega) _ (by omega))
    (by rw [v_mix]; exact h _ (by omega) _ (by omega))

lemma ClearAxes.takeZ₁ (b : ClearAxes W x y) (he : pderiv 2 f = 0) (h : FullRect W f (m + 1) g) :
    FullRect W (pderiv 1 f) m g := by
  intro i hi j hj
  rw [← dmix]
  have h0 := h i (by omega) j hj
  have h1 : pderiv 3 (mix i j f) ∈ W := by rw [z_mix]; exact h _ (by omega) _ hj
  exact b.step 1 h0 h1 (b.extendV h0 (emix he i j) h1)

lemma ClearAxes.takeZ₂ (b : ClearAxes W x y) (he : pderiv 2 f = 0) (h : FullRect W f m (g + 1)) :
    FullRect W (pderiv 1 f) m g := by
  intro i hi j hj
  rw [← dmix]
  have h0 := h i hi j (by omega)
  have h1 : pderiv 4 (mix i j f) ∈ W := by rw [v_mix]; exact h _ hi _ (by omega)
  exact b.step 1 h0 (b.extend h0 (emix he i j) h1) h1

lemma ClearAxes.escape (b : ClearAxes W x y) (hf : OpenThree W)
    (hs : f.totalDegree < p7000) (hn : f ≠ 0)
    (hc : Band f m g w) (hw : w ≤ m + g) : ¬ FullRect W f m g := by
  induction w using Nat.strong_induction_on generalizing f m g with
  | ind w ih =>
    intro hh
    by_cases he : pderiv 2 f = 0
    · by_cases hz : pderiv 1 f = 0
      · exact hf f hn hs hz he (hh 0 (Nat.zero_le _) 0 (Nat.zero_le _))
      obtain ⟨a, ha, _⟩ := nonempty_d hz
      have h1 := (hc a ha).2.2
      have hs' := (dsmall 1 f).trans_lt hs
      cases m with
      | succ m => exact ih (w - 1) (by omega) hs' hz (hc.dZ he hs m g) (by omega) (b.takeZ₁ he hh)
      | zero =>
        cases g with
        | zero => omega
        | succ g => exact ih (w - 1) (by omega) hs' hz (hc.dZ he hs 0 g) (by omega) (b.takeZ₂ he hh)
    · obtain ⟨a, ha, _⟩ := nonempty_d he
      obtain ⟨hm, hg, h1⟩ := hc a ha
      cases m with
      | zero => omega
      | succ m =>
        cases g with
        | zero => omega
        | succ g =>
          exact ih (w - 2) (by omega) ((dsmall 2 f).trans_lt hs) he hc.dE (by omega) (b.takeE hh)

lemma movingAt_generator {z : Fin 5} (h : movingAt W z) (he : W = Ideal.span {q}) :
    pderiv z q ∉ W := by
  obtain ⟨p, hp, hz⟩ := h
  obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp (show p ∈ Ideal.span {q} by rwa [← he])
  intro hv
  have hq : q ∈ W := he.symm ▸ Ideal.mem_span_singleton_self q
  apply hz
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  exact W.add_mem (W.mul_mem_right _ hq) (W.mul_mem_left _ hv)

lemma hyper_pow (hp : W.IsPrime) (he : W = Ideal.span {q}) (ha : movingAt W t)
    (hn : n ≤ p7000) (hf : ∀ k < n, ((pderiv t)^[k]) f ∈ W) : q ^ n ∣ f := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have hh := hf 0 (by omega)
    rw [Function.iterate_zero_apply, he] at hh
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hh
    rw [hu, mul_comm q] at hf ⊢
    rw [pow_succ]
    refine mul_dvd_mul (ih (by omega) ?_) dvd_rfl
    intro k hk
    induction k using Nat.strong_induction_on with
    | ind k hi =>
      have hlo : ∀ j < k, ((pderiv t)^[j]) u ∈ W := fun j hj => hi j hj (by omega)
      have hq : q ∈ W := he.symm ▸ Ideal.mem_span_singleton_self q
      have hz := first_order (pderiv t) k hlo hq
      have hv := (W.sub_mem_iff_right (hf (k + 1) (by omega))).mp hz
      have hc : ((k : Jets5) + 1) ∉ W := by
        rw [← Nat.cast_succ]
        exact small_cast5 W (by omega) (by omega)
      exact (hp.mem_or_mem ((hp.mem_or_mem hv).resolve_right (movingAt_generator ha he))).resolve_left hc

lemma derivative_nonmember {q : Jets5} (hq : pderiv t q ≠ 0) :
    pderiv t q ∉ Ideal.span {q} := by
  intro hm
  obtain ⟨p, he⟩ := Ideal.mem_span_singleton.mp hm
  have hq0 : q ≠ 0 := by intro h; exact hq (by rw [h, map_zero])
  have hp : p ≠ 0 := by intro h; exact hq (by rw [he, h, mul_zero])
  have hd : q.degreeOf t ≠ 0 := fun e => hq (pderiv_eq_zero_of_degreeOf_eq_zero e)
  have hl := degreeOf_pderiv_le_sub_one t q
  rw [he, degreeOf_mul_eq hq0 hp] at hl
  omega

/-- Weighted derivative steps on `Jets5`. -/
def stepWt (e : ℕ) (t : Fin 5) : ℕ := if t.val < 3 then e else 1

def wordWt (e : ℕ) (w : List (Fin 5)) : ℕ := (w.map (stepWt e)).sum

def iterateD : List (Fin 5) → Jets5 → Jets5
  | [], p => p
  | t :: w, p => pderiv t (iterateD w p)

lemma wordWt_append (e : ℕ) (w w' : List (Fin 5)) :
    wordWt e (w ++ w') = wordWt e w + wordWt e w' := by simp [wordWt]

lemma iterateD_append (w w' : List (Fin 5)) (p : Jets5) :
    iterateD (w ++ w') p = iterateD w (iterateD w' p) := by
  induction w <;> simp [iterateD, *]

lemma iterateD_zero (w : List (Fin 5)) : iterateD w 0 = 0 := by
  induction w <;> simp [iterateD, *]

lemma iterateD_add (w : List (Fin 5)) (p q : Jets5) :
    iterateD w (p + q) = iterateD w p + iterateD w q := by
  induction w <;> simp [iterateD, *]

lemma iterateD_smul (w : List (Fin 5)) (k : BaseField) (p : Jets5) :
    iterateD w (k • p) = k • iterateD w p := by
  induction w <;> simp only [iterateD, *]
  simp [MvPolynomial.smul_eq_C_mul, Derivation.leibniz]

def high (J : Ideal Jets5) (e m : ℕ) (p : Jets5) : Prop :=
  ∀ w, wordWt e w < m → iterateD w p ∈ J

lemma step_pos {e : ℕ} (he : 0 < e) (i : Fin 5) : 0 < stepWt e i := by
  unfold stepWt; split <;> omega

lemma high.step {J : Ideal Jets5} {e m : ℕ} {x : Jets5}
    (h : high J e m x) (i : Fin 5) : high J e (m - stepWt e i) (pderiv i x) := by
  intro w hw
  have hc := h (w ++ [i]) (by rw [wordWt_append]; simp [wordWt] at hw ⊢; omega)
  rwa [iterateD_append, iterateD, iterateD] at hc

lemma high.here {J : Ideal Jets5} {e m : ℕ} {x : Jets5}
    (h : high J e m x) (hm : 0 < m) : x ∈ J := h [] hm

lemma high.diff {J : Ideal Jets5} {e : ℕ} (he : 0 < e) (w : List (Fin 5))
    {x : Jets5} (hx : high J e (wordWt e w) x) (y : Jets5) :
    iterateD w (y * x) - y * iterateD w x ∈ J := by
  induction w using List.reverseRecOn generalizing x y with
  | nil => simp [iterateD]
  | append_singleton w i ih =>
    have hi := step_pos he i
    have ht : wordWt e (w ++ [i]) = wordWt e w + stepWt e i := by
      rw [wordWt_append]; simp [wordWt]
    have hw : high J e (wordWt e w) x := fun v hv => hx v (by omega)
    have ha := hx.step i
    rw [ht, Nat.add_sub_cancel] at ha
    have hh := ih hw (pderiv i y)
    have h0 := J.add_mem hh (J.mul_mem_left (pderiv i y) (hx w (by omega)))
    rw [sub_add_cancel] at h0
    rw [iterateD_append, iterateD_append, iterateD, iterateD, iterateD, iterateD, pderiv_mul,
      iterateD_add, add_sub_assoc]
    exact J.add_mem h0 (ih ha y)

lemma high.mul {J : Ideal Jets5} {e m : ℕ} {x : Jets5}
    (h : high J e m x) (he : 0 < e) (y : Jets5) : high J e m (y * x) := by
  intro w hw
  exact (J.sub_mem_iff_left (J.mul_mem_left y (h w hw))).mp
    (high.diff he w (fun u hu => h u (hu.trans hw)) y)

lemma high.cancel {J : Ideal Jets5} {e m : ℕ} {x y : Jets5}
    (h : high J e m (y * x)) (he : 0 < e) (hp : J.IsPrime)
    (hy : y ∉ J) : high J e m x := by
  suffices ∀ n ≤ m, high J e n x from this m le_rfl
  intro n
  induction n with
  | zero => intro _ _ h; omega
  | succ n ih =>
    intro hn w hw
    have h1 := high.diff (x := x) he w (fun u hu => ih (by omega) u (by omega)) y
    have h2 := (J.sub_mem_iff_right (h w (by omega))).mp h1
    exact (hp.mem_or_mem h2).resolve_left hy

lemma high.pow {J : Ideal Jets5} {e : ℕ} (he : 0 < e) {x : Jets5} (hx : x ∈ J) (n : ℕ) :
    high J e n (x ^ n) := by
  induction n with
  | zero => intro _ h; omega
  | succ n ih =>
    intro w hw
    have h1 := high.diff (x := x ^ n) he w (fun u hu => ih u (by omega)) x
    rw [pow_succ']
    exact (J.sub_mem_iff_left (J.mul_mem_right _ hx)).mp h1

/-- Coefficient-wise `dX` derivation on `Jets5`. -/
def pderivX (f : Jets5) : Jets5 :=
  ∑ m ∈ f.support, MvPolynomial.monomial m (dX (f.coeff m))

lemma coeff_pderivX (f : Jets5) (m : Fin 5 →₀ ℕ) :
    (pderivX f).coeff m = dX (f.coeff m) := by
  classical
  unfold pderivX
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases hm : m ∈ f.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hbm; simp [hbm]
    · intro h; exact (h hm).elim
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.mp hm, dX_zero]
    · intro b hb; simp [show b ≠ m from fun h => hm (h ▸ hb)]

lemma support_pderivX_subset (f : Jets5) : (pderivX f).support ⊆ f.support := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, coeff_pderivX] at hm
  rw [MvPolynomial.mem_support_iff]
  intro h0; exact hm (by rw [h0, dX_zero])

lemma pderivX_zero : pderivX 0 = 0 := by ext m; simp [coeff_pderivX, dX_zero]
lemma pderivX_C (c : BaseField) : pderivX (MvPolynomial.C c) = MvPolynomial.C (dX c) := by
  ext m; rw [coeff_pderivX, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
  split_ifs <;> simp [dX_zero]
lemma pderivX_X (i : Fin 5) : pderivX (MvPolynomial.X i) = 0 := by
  ext m; rw [coeff_pderivX, MvPolynomial.coeff_X, AddMonoidAlgebra.coeff_zero]
  split_ifs <;> simp [dX_one, dX_zero]
lemma pderivX_add (f g : Jets5) : pderivX (f + g) = pderivX f + pderivX g := by
  ext m; simp [coeff_pderivX, dX_add]
lemma pderivX_mul (f g : Jets5) : pderivX (f * g) = pderivX f * g + f * pderivX g := by
  ext m
  rw [coeff_pderivX]
  change dX ((f * g).coeff m) = (pderivX f * g).coeff m + (f * pderivX g).coeff m
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  have hdSum : ∀ (s : Finset ((Fin 5 →₀ ℕ) × (Fin 5 →₀ ℕ))) (h : (Fin 5 →₀ ℕ) × (Fin 5 →₀ ℕ) → BaseField),
      dX (∑ x ∈ s, h x) = ∑ x ∈ s, dX (h x) := by
    intro s h
    induction s using Finset.induction_on with
    | empty => simp [dX_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, dX_add, ih, Finset.sum_insert ha]
  rw [hdSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [dX_mul, coeff_pderivX, coeff_pderivX]

lemma dX_eval (x : Fin 5 → BaseField) (f : Jets5) :
    dX (MvPolynomial.eval x f) =
      MvPolynomial.eval x (pderivX f) +
        ∑ i : Fin 5, MvPolynomial.eval x (MvPolynomial.pderiv i f) * dX (x i) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [pderivX_C]
  | add p q hp hq =>
    rw [map_add, dX_add, hp, hq, pderivX_add, map_add]
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    ring
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.eval_X, dX_mul, hp, pderivX_mul, pderivX_X, mul_zero, add_zero,
      map_mul, MvPolynomial.eval_X]
    have hpi : ∑ j : Fin 5, MvPolynomial.eval x (MvPolynomial.pderiv j (p * MvPolynomial.X i)) * dX (x j) =
        MvPolynomial.eval x p * dX (x i) +
        (∑ j : Fin 5, MvPolynomial.eval x (MvPolynomial.pderiv j p) * dX (x j)) * x i := by
      rw [Finset.sum_mul]
      have hsplit : ∀ j : Fin 5,
          MvPolynomial.eval x (MvPolynomial.pderiv j (p * MvPolynomial.X i)) * dX (x j) =
          MvPolynomial.eval x p * MvPolynomial.eval x (MvPolynomial.pderiv j (MvPolynomial.X i)) * dX (x j) +
            MvPolynomial.eval x (MvPolynomial.pderiv j p) * dX (x j) * x i := fun j => by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, MvPolynomial.eval_X]; ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp [MvPolynomial.pderiv_X]
      · intro j _ hji
        rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hji), map_zero, mul_zero, zero_mul]
      · simp
    rw [hpi]; ring

abbrev Op := Derivation ℤ Jets5 Jets5

def xAdd : Jets5 →+ Jets5 := ⟨⟨pderivX, pderivX_zero⟩, pderivX_add⟩

def derive (D : Jets5 →+ Jets5) (hd : ∀ f g, D (f * g) = f * D g + g * D f) : Op where
  toFun := D
  map_add' := D.map_add
  map_smul' := by
    intro r f
    simpa only [RingHom.id_apply, Algebra.smul_def, eq_intCast (algebraMap ℤ Jets5), zsmul_eq_mul] using
      D.map_zsmul r f
  leibniz' := hd
  map_one_eq_zero' := by simpa using (hd 1 1).symm

def changeX : Op :=
  derive xAdd (by
    intro f g
    change pderivX (f * g) = f * pderivX g + g * pderivX f
    rw [pderivX_mul, add_comm, mul_comm g])

lemma changeX_apply (f : Jets5) : changeX f = pderivX f := rfl

lemma commuteX (t : Fin 5) : Function.Commute (pderiv t : Jets5 → Jets5) (changeX : Jets5 → Jets5) := by
  intro f
  induction f using MvPolynomial.induction_on with
  | C c => simp only [changeX_apply, pderivX_C, pderiv_C, pderivX_zero]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | mul_X f i hf =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add]
    rw [hf, changeX_apply (MvPolynomial.X i), pderivX_X, pderiv_X]
    by_cases h : i = t <;> simp [h]
    exact add_comm _ _

lemma in_mark (q : Jets5) (z : Poly4) (p : Fin 4 → BaseField) :
    q ∈ liftIdeal (point z p) ↔ MvPolynomial.eval (lifted z p) q = 0 := by
  obtain ⟨f, rfl⟩ := (pack BaseField).surjective q
  rw [mem_pack, packed_evaluation]
  rfl

def ride (q : Jets5) : Jets5 :=
  pderivX q + MvPolynomial.X 1 * pderiv 0 q + 2 * (MvPolynomial.X 2 * pderiv 1 q)

lemma ride_e (he : pderiv 2 q = 0) : pderiv 2 (ride q) = 2 * pderiv 1 q := by
  rw [ride, map_add, map_add, ← changeX_apply, commuteX 2 q, he, map_zero]
  rw [pderiv_mul, pderiv_mul, pderiv_mul, commute5 2 0 q, commute5 2 1 q, he]
  have h2 : (pderiv 2) (2 : Jets5) = 0 := by rw [← one_add_one_eq_two, map_add]; simp
  simp [pderiv_X, h2]

abbrev Index5 := Fin 5 →₀ ℕ
abbrev Index4 := Fin 4 →₀ ℕ

abbrev cutBox (d₀ w a₀ : ℕ) : Class4 := ((d₀, w, w / 2, w), a₀)

def slab4 (z : Index5) : Index4 :=
  Finsupp.equivFunOnFinite.symm (fun i : Fin 4 => z i.castSucc)

lemma slab4_eq (z : Index5) :
    emb45Exp (slab4 z) + Finsupp.single 4 (z 4) = z := by
  ext i
  induction i using Fin.lastCases with
  | last =>
    rw [show Fin.last 4 = 4 by rfl, Finsupp.add_apply, emb45Exp_apply_last,
      Finsupp.single_eq_same, zero_add]
  | cast j =>
    rw [Finsupp.add_apply, emb45Exp_apply_castSucc,
      Finsupp.single_eq_of_ne (show j.castSucc ≠ (4 : Fin 5) from Fin.castSucc_ne_last j), add_zero]
    simp [slab4]

lemma split5 (z : Index5) (c : BaseField) :
    (pack BaseField).symm (MvPolynomial.monomial z c) =
      Polynomial.C (MvPolynomial.monomial (slab4 z) c) * Polynomial.X ^ (z 4) := by
  apply (pack BaseField).injective
  rw [AlgEquiv.apply_symm_apply, map_mul, map_pow, pack_C, pack_X,
    MvPolynomial.rename_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul,
    mul_one]
  exact congrArg (fun r => MvPolynomial.monomial r c) (slab4_eq z).symm

def inBounds (d₀ w a₀ b₀ : ℕ) (z : Index5) : Prop :=
  z 0 + z 1 + z 2 ≤ d₀ ∧ z 1 + 2 * z 2 ≤ w ∧ z 3 ≤ a₀ ∧ z 4 ≤ b₀

lemma single5 {d₀ w a₀ b₀ : ℕ} {z : Index5} (h : inBounds d₀ w a₀ b₀ z) (c : BaseField) :
    Size ((pack BaseField).symm (MvPolynomial.monomial z c)) (cutBox d₀ w a₀) b₀ := by
  rw [split5]
  constructor
  · exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_X_pow _).le.trans h.2.2.2)
  intro j
  rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
  simp only [Finsupp.single_apply]
  split
  · intro t ht
    have htz : t = slab4 z := by
      by_contra he
      exact MvPolynomial.mem_support_iff.mp ht (by simp [he, Ne.symm he])
    subst t
    have hs (i : Fin 4) : slab4 z i = z i.castSucc := by simp [slab4]
    change slab4 z 3 ≤ a₀ ∧ slab4 z 2 ≤ w / 2 ∧
      slab4 z 1 + slab4 z 2 ≤ w ∧ slab4 z 1 + 2 * slab4 z 2 ≤ w ∧
      slab4 z 0 + slab4 z 1 + slab4 z 2 ≤ d₀
    simp only [hs]
    change z 3 ≤ a₀ ∧ z 2 ≤ w / 2 ∧ z 1 + z 2 ≤ w ∧ z 1 + 2 * z 2 ≤ w ∧ z 0 + z 1 + z 2 ≤ d₀
    unfold inBounds at h
    omega
  · exact hasCap4_zero _

lemma unbox {d₀ w a₀ b₀ : ℕ} {y : Jets5} (h : ∀ t ∈ y.support, inBounds d₀ w a₀ b₀ t) :
    Size ((pack BaseField).symm y) (cutBox d₀ w a₀) b₀ := by
  rw [y.as_sum, map_sum]
  suffices ∀ S : Finset Index5, S ⊆ y.support →
      Size (∑ z ∈ S, (pack BaseField).symm (MvPolynomial.monomial z (y.coeff z)))
        (cutBox d₀ w a₀) b₀ from this _ (Finset.Subset.refl _)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.sum_empty]
    exact ⟨by simp, by intro j; simpa using hasCap4_zero (cutBox d₀ w a₀)⟩
  | @insert z S hz ih =>
    intro hh
    rw [Finset.sum_insert hz]
    exact sum_size (single5 (h _ (hh (mem_insert_self _ _))) _) (ih ((subset_insert _ _).trans hh))

def additive5 (φ : Index5 → ℕ) : Prop := ∀ a b, φ (a + b) = φ a + φ b
def peak5 (φ : Index5 → ℕ) (x : Jets5) : ℕ := x.support.sup φ

lemma peak5.pow {φ : Index5 → ℕ} (ha : additive5 φ) (hx : x ≠ 0) (j : ℕ) :
    peak5 φ (x ^ j) = j * peak5 φ x := by
  induction j with
  | zero =>
    have hh : φ 0 = 0 := by have h := ha 0 0; rw [zero_add] at h; omega
    simp [peak5, hh]
  | succ j ih =>
    rw [pow_succ, Nat.succ_mul, ← ih]
    exact sup_weight_mul_field φ ha (pow_ne_zero j hx) hx

lemma peak5.prod {φ : Index5 → ℕ} (ha : additive5 φ) (hx : x ≠ 0) (hy : y ≠ 0) :
    peak5 φ (x * y) = peak5 φ x + peak5 φ y :=
  sup_weight_mul_field φ ha hx hy

lemma peak5.self {φ : Index5 → ℕ} {r : Index5} (hr : r ∈ x.support) : φ r ≤ peak5 φ x :=
  Finset.le_sup (f := φ) hr

lemma peak5.step {φ : Index5 → ℕ} (ha : additive5 φ) (v : ℕ) (i j : Fin 5)
    (hs : φ (Finsupp.single i 1) ≤ φ (Finsupp.single j 1) + v)
    {r : Index5} (hr : r ∈ (MvPolynomial.X i * pderiv j x).support) :
    φ r ≤ peak5 φ x + v := by
  obtain ⟨a, ha', b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hr)
  have hp : a = Finsupp.single i 1 := by simpa [MvPolynomial.X, MvPolynomial.support_monomial] using ha'
  rw [mem_support_iff, coeff_pderiv] at hb
  have hk := peak5.self (φ := φ) (mem_support_iff.mpr (left_ne_zero_of_mul hb))
  rw [ha] at hk
  rw [ha, hp]
  omega

lemma peak5.ride {φ : Index5 → ℕ} (ha : additive5 φ) (v : ℕ)
    (h1 : φ (Finsupp.single 1 1) ≤ φ (Finsupp.single 0 1) + v)
    (h2 : φ (Finsupp.single 2 1) ≤ φ (Finsupp.single 1 1) + v) :
    peak5 φ (Jets.ride x) ≤ peak5 φ x + v := by
  apply Finset.sup_le
  intro r hr
  rw [Jets.ride, two_mul] at hr
  rcases mem_union.mp (support_add hr) with h | h
  · rcases mem_union.mp (support_add h) with h | h
    · exact (peak5.self (support_pderivX_subset _ h)).trans (Nat.le_add_right _ _)
    · exact peak5.step ha v _ _ h1 h
  · rcases mem_union.mp (support_add h) with h | h <;> exact peak5.step ha v _ _ h2 h

lemma peak5.trade {φ : Index5 → ℕ} {v : ℕ} {z : Jets5} (ha : additive5 φ)
    (h1 : φ (Finsupp.single 1 1) ≤ φ (Finsupp.single 0 1) + v)
    (h2 : φ (Finsupp.single 2 1) ≤ φ (Finsupp.single 1 1) + v)
    (hx : x ≠ 0) (hr : Jets.ride x ≠ 0) (hz : z ≠ 0)
    (hv : v ≤ peak5 φ x) (hm : 2 * m ≤ n) :
    peak5 φ (Jets.ride x ^ m * z) ≤ peak5 φ (x ^ n * z) := by
  rw [peak5.prod ha (pow_ne_zero _ hr) hz, peak5.prod ha (pow_ne_zero _ hx) hz,
    peak5.pow ha hr, peak5.pow ha hx]
  apply Nat.add_le_add_right
  calc
    _ ≤ m * (peak5 φ x + peak5 φ x) := Nat.mul_le_mul_left _ ((peak5.ride ha _ h1 h2).trans
      (Nat.add_le_add_left hv _))
    _ = (2 * m) * peak5 φ x := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hm

lemma sizeTrade {d₀ w a₀ b₀ m n : ℕ} {f : Poly5} {x z : Jets5}
    (hf : Size f (cutBox d₀ w a₀) b₀)
    (hh : pack BaseField f = x ^ n * z) (hx : x ≠ 0) (hz : z ≠ 0)
    (hr : ride x ≠ 0) (hd : pderiv 1 x ≠ 0) (hm : 2 * m ≤ n) :
    Size ((pack BaseField).symm ((ride x) ^ m * z)) (cutBox d₀ w a₀) b₀ := by
  have ht (φ : Index5 → ℕ) (v r : ℕ) (ha : additive5 φ)
      (h1 : φ (Finsupp.single 1 1) ≤ φ (Finsupp.single 0 1) + v)
      (h2 : φ (Finsupp.single 2 1) ≤ φ (Finsupp.single 1 1) + v)
      (hv : v ≤ peak5 φ x) (hc : ∀ l ∈ (pack BaseField f).support, φ l ≤ r) :
      ∀ l ∈ ((ride x) ^ m * z).support, φ l ≤ r := by
    intro l hl
    have hf' : peak5 φ (x ^ n * z) ≤ r := by rw [← hh]; exact Finset.sup_le hc
    exact (peak5.self hl).trans ((peak5.trade ha h1 h2 hx hr hz hv hm).trans hf')
  apply unbox
  intro l hl
  constructor
  · exact ht (fun i => i 0 + i 1 + i 2) 0 d₀
      (by intro u v; simp only [Finsupp.add_apply]; omega)
      (by simp [Finsupp.single_apply]) (by simp [Finsupp.single_apply]) (Nat.zero_le _)
      (fun _ h => (box5 hf h).1) l hl
  refine ⟨?_, ?_, ?_⟩
  · apply ht (fun i => i 1 + 2 * i 2) 1 w
      (by intro u v; simp only [Finsupp.add_apply]; omega)
      (by simp [Finsupp.single_apply]) (by simp [Finsupp.single_apply]) _
      (fun _ h => (box5 hf h).2.2.1) l hl
    obtain ⟨i, hi, hp⟩ := nonempty_d hd
    exact (Nat.succ_le_of_lt hp).trans
      ((Nat.le_add_right _ _).trans (peak5.self (φ := fun i => i 1 + 2 * i 2) hi))
  · exact ht (fun i => i 3) 0 a₀ (by intro u v; simp only [Finsupp.add_apply])
      (by simp [Finsupp.single_apply]) (by simp [Finsupp.single_apply]) (Nat.zero_le _)
      (fun _ h => (box5 hf h).2.2.2.1) l hl
  · exact ht (fun i => i 4) 0 b₀ (by intro u v; simp only [Finsupp.add_apply])
      (by simp [Finsupp.single_apply]) (by simp [Finsupp.single_apply]) (Nat.zero_le _)
      (fun _ h => (box5 hf h).2.2.2.2) l hl

/-! #### `Screen` Lock & Fork Engine -/

namespace Screen

set_option maxSynthPendingDepth 22
set_option synthInstance.maxSize 215

variable {r s u v : Fin 5} {d D : ℕ} {z : Jets5}
open Polynomial (constantCoeff natDegree derivative)

def coord (W : Ideal Jets5) (t i : Fin 5) : Polynomial (Jets5 ⧸ W) :=
  Polynomial.C (Ideal.Quotient.mk W (MvPolynomial.X i)) + if i = t then Polynomial.X else 0

def linemap (W : Ideal Jets5) (t : Fin 5) : Jets5 →ₐ[BaseField] Polynomial (Jets5 ⧸ W) :=
  aeval (coord W t)

lemma line_deg (W : Ideal Jets5) [W.IsPrime] (t : Fin 5) (f : Jets5) :
    natDegree (linemap W t f) ≤ f.totalDegree := by
  let ι := algebraMap BaseField (Jets5 ⧸ W)
  have ht : linemap W t f = aeval (coord W t) (MvPolynomial.map ι f) := by
    induction f using MvPolynomial.induction_on with
    | C a => simp [linemap, ι, Polynomial.algebraMap_eq]
    | add f g hf hg => rw [map_add, hf, hg, map_add, map_add]
    | mul_X f i hf => rw [map_mul, hf, map_mul, map_mul, map_X]; simp [linemap]
  rw [ht]
  have hv (i : Fin 5) : natDegree (coord W t i) ≤ 1 := by
    unfold coord
    split <;> exact Polynomial.natDegree_add_le _ _ |>.trans (by simp)
  simpa using MvPolynomial.aeval_natDegree_le (MvPolynomial.map ι f)
    (show (MvPolynomial.map ι f).totalDegree ≤ f.totalDegree from
      Finset.sup_mono (MvPolynomial.support_map_subset ι f)) (coord W t) hv

lemma line_zero (W : Ideal Jets5) (t : Fin 5) (f : Jets5) :
    constantCoeff (linemap W t f) = Ideal.Quotient.mk W f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [linemap, aeval_C, ← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap]
    simp [Polynomial.algebraMap_eq]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, map_mul, hf, map_mul, linemap, aeval_X, coord]
    split <;> simp

lemma line_step (W : Ideal Jets5) (t : Fin 5) (f : Jets5) :
    linemap W t (pderiv t f) = derivative (linemap W t f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [linemap, Polynomial.algebraMap_eq]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf =>
    rw [pderiv_mul, map_add, map_mul, map_mul, hf, map_mul, Polynomial.derivative_mul,
      pderiv_X, linemap, aeval_X, coord]
    by_cases hi : i = t <;> simp [hi, Pi.single_apply]

def extend (W : Ideal Jets5) (t : Fin 5) : Ideal Jets5 := RingHom.ker (linemap W t)

lemma under (W : Ideal Jets5) (t : Fin 5) : extend W t ≤ W := by
  intro f hf
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [← line_zero W t, RingHom.mem_ker.mp hf, map_zero]

lemma stable (h : f ∈ extend W t) : pderiv t f ∈ extend W t := by
  apply RingHom.mem_ker.mpr
  rw [line_step, RingHom.mem_ker.mp h, map_zero]

lemma below (h : movingAt W t) : extend W t < W := by
  obtain ⟨p, hp, hp'⟩ := h
  exact lt_of_le_not_ge (under _ _) (fun hh => hp' (under W t (stable (hh hp))))

lemma extended (hp : W.IsPrime) (t : Fin 5) : (extend W t).IsPrime :=
  RingHom.ker_isPrime _

lemma descend (hp : W.IsPrime) (hf : f ∈ W) (ht : f.totalDegree < p7000)
    (hd : pderiv t f ∈ extend W t) : f ∈ extend W t := by
  apply RingHom.mem_ker.mpr
  have h1 : derivative (linemap W t f) = 0 := by rw [← line_step]; exact RingHom.mem_ker.mp hd
  have h2 := (line_deg W t f).trans_lt ht
  ext i
  rw [Polynomial.coeff_zero]
  cases i with
  | zero =>
    exact (line_zero W t f).trans (Ideal.Quotient.eq_zero_iff_mem.mpr hf)
  | succ i =>
    by_cases hi : i + 1 ≤ natDegree (linemap W t f)
    · have hn : ((i + 1 : ℕ) : Jets5 ⧸ W) ≠ 0 := by
        rw [← map_natCast (Ideal.Quotient.mk W)]
        exact fun h => small_cast5 W (Nat.succ_pos i) (hi.trans_lt h2)
          (Ideal.Quotient.eq_zero_iff_mem.mp h)
      have hz := congrArg (fun z : Polynomial (Jets5 ⧸ W) => z.coeff i) h1
      simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero, ← Nat.cast_succ] at hz
      exact (mul_eq_zero.mp hz).resolve_right hn
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hi)

def allThrough (W : Ideal Jets5) (t : Fin 5) (n : ℕ) (f : Jets5) : Prop :=
  ∀ i ≤ n, (pderiv t)^[i] f ∈ W

lemma allThrough.tail (h : allThrough W t (n + 1) f) : allThrough W t n (pderiv t f) :=
  fun i hi => h (i + 1) (by omega)

lemma allThrough.here (h : allThrough W t n f) : f ∈ W := h 0 (Nat.zero_le _)

lemma allThrough.project (h : allThrough W t n f) (hp : W.IsPrime)
    (ht : f.totalDegree < p7000) (hd : f.degreeOf t ≤ n) : f ∈ extend W t := by
  induction n generalizing f with
  | zero =>
    apply descend hp h.here ht
    rw [pderiv_eq_zero_of_degreeOf_eq_zero (Nat.eq_zero_of_le_zero hd)]
    exact Ideal.zero_mem _
  | succ n ih =>
    exact descend hp h.here ht (ih h.tail ((dsmall t f).trans_lt ht)
      ((degreeOf_pderiv_le_sub_one _ _).trans (by omega)))

lemma stable_all (hf : f ∈ extend W t) (i : ℕ) :
    (pderiv t)^[i] f ∈ extend W t := by
  induction i with
  | zero => exact hf
  | succ i ih => rw [Function.iterate_succ_apply']; exact stable ih

def Lock (W : Ideal Jets5) (t : Fin 5) : Prop :=
  ∀ f ∈ W, (pderiv t f ∈ W ↔ pderiv 2 f ∈ W)

lemma Lock.passes (h : Lock W t)
    (hf : allThrough W t (n + 1) f) : allThrough W t n (pderiv 2 f) := by
  intro i hi
  rw [← (commute5 2 t).iterate_right]
  apply (h _ (hf _ (by omega))).mp
  rw [← Function.iterate_succ_apply' (pderiv t) i f]
  exact hf (i + 1) (by omega)

lemma Lock.lift (h : Lock W t) (hf : f ∈ W) (he : pderiv 2 f ∈ extend W t) :
    ∀ i : ℕ, (pderiv t)^[i] f ∈ W := by
  intro i
  induction i with
  | zero => exact hf
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    apply (h _ ih).mpr
    rw [(commute5 2 t).iterate_right]
    exact under W t (stable_all he i)

lemma Lock.project (h : Lock W t) (hp : W.IsPrime) (ht : f.totalDegree < p7000)
    (hd : f.degreeOf 2 ≤ n) (hf : allThrough W t n f) : f ∈ extend W t := by
  suffices pderiv 2 f ∈ extend W t from
    allThrough.project (fun i _ => h.lift hf.here this i) hp ht (le_refl _)
  induction n generalizing f with
  | zero =>
    rw [pderiv_eq_zero_of_degreeOf_eq_zero (Nat.eq_zero_of_le_zero hd)]
    exact Ideal.zero_mem _
  | succ n ih =>
    have h1 := h.passes hf
    have h2 := (dsmall 2 f).trans_lt ht
    have h3 := ih h2 ((degreeOf_pderiv_le_sub_one 2 f).trans (by omega)) h1
    exact allThrough.project (fun i _ => h.lift h1.here h3 i) hp h2 (le_refl _)

lemma Lock.invar (h : Lock W t) (hp : W.IsPrime) (ht : f.totalDegree < p7000)
    (hf : f ∈ extend W t) : pderiv 2 f ∈ extend W t := by
  refine allThrough.project ?_ hp ((dsmall 2 f).trans_lt ht) (le_refl _)
  exact h.passes (fun i _ => under W t (stable_all hf i))

lemma static_mem (hp : W.IsPrime) (ht : f.totalDegree < p7000)
    (hf : f ∈ W) (hd : pderiv t f = 0) : f ∈ extend W t :=
  descend hp hf ht (hd.symm ▸ Ideal.zero_mem _)

def flip (u v : Fin 5) : Prop := u = 3 ∧ v = 4 ∨ u = 4 ∧ v = 3

lemma principal (hp : W.IsPrime) (hd : dim W = 3) (ht : movingAt W t)
    (hf : f ∈ extend W t) (hn : f ≠ 0) :
    ∃ q : Jets5, extend W t = Ideal.span {q} := by
  have hj := extended hp t
  have hlo : ⊥ < extend W t := bot_lt_iff_ne_bot.mpr fun he =>
    hn (Ideal.mem_bot.mp (he ▸ hf))
  have ha := Ideal.height_add_one_le_of_lt_of_isPrime hlo
  have hb := Ideal.height_add_one_le_of_lt_of_isPrime (below ht)
  rw [height_jet hp hd] at hb
  have hw : (extend W t).height = 1 := by
    have h1 : (1 : ℕ∞) ≤ (extend W t).height := le_trans (by simp) ha
    apply le_antisymm _ h1
    exact (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp hb
  exact (UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hw).principal

lemma gen_static (hp : W.IsPrime) (hl : Lock W v)
    (hq : extend W v = Ideal.span {q}) (hd : q.totalDegree < p7000) :
    pderiv 2 q = 0 ∧ pderiv v q = 0 := by
  have hm : q ∈ extend W v := hq.symm ▸ Ideal.mem_span_singleton_self q
  constructor
  · by_contra he
    exact derivative_nonmember he (hq ▸ hl.invar hp hd hm)
  · by_contra he
    exact derivative_nonmember he (hq ▸ stable hm)

lemma gen_live (hp : W.IsPrime) (hl : Lock W v)
    (hq : extend W v = Ideal.span {q}) (hd : q.totalDegree < p7000)
    (hs : q ≠ 0) (hm : OpenThree W) : pderiv 1 q ∉ W := by
  obtain ⟨he, hv⟩ := gen_static hp hl hq hd
  have hz : pderiv 1 q ≠ 0 :=
    fun hh => hm q hs hd hh he (under W v (hq.symm ▸ Ideal.mem_span_singleton_self q))
  intro hw
  have hz' : pderiv v (pderiv 1 q) = 0 := by rw [commute5 v 1 q, hv, map_zero]
  exact derivative_nonmember hz (hq ▸ static_mem hp ((dsmall 1 q).trans_lt hd) hw hz')

lemma gen_across (ha : Axes W x y) (h₃ : dim W = 3) (hl : Lock W v) (hu : flip u v)
    (hq : extend W v = Ideal.span {q}) (hd : q.totalDegree < p7000)
    (hs : q ≠ 0) (hm : OpenThree W) : movingAt (extend W v) u := by
  have hmem : q ∈ extend W v := hq.symm ▸ Ideal.mem_span_singleton_self q
  have hp := ha.prime
  have hv := (gen_static hp hl hq hd).2
  refine ⟨_, hmem, fun h => gen_live hp hl hq hd hs hm ?_⟩
  have hf := under W v h
  have hw := under W v hmem
  have hh : pderiv v q ∈ W := hv.symm ▸ Ideal.zero_mem W
  rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ha.singular h₃ hw hf hh 1
  · exact ha.singular h₃ hw hh hf 1

lemma ride_const (hv : pderiv v q = 0) (hu : flip u v) : pderiv v (ride q) = 0 := by
  have h1 : (1 : Fin 5) ≠ v := by rcases hu with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  have h2 : (2 : Fin 5) ≠ v := by rcases hu with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  have ht : (pderiv v) (2 : Jets5) = 0 := by rw [← one_add_one_eq_two, map_add]; simp
  rw [ride, map_add, map_add, ← changeX_apply, commuteX v q, hv, map_zero]
  rw [pderiv_mul, pderiv_mul, pderiv_mul, commute5 v 0 q, commute5 v 1 q, hv]
  simp [pderiv_X_of_ne h1, pderiv_X_of_ne h2, ht]

lemma ride_out (hp : W.IsPrime) (hl : Lock W v) (hu : flip u v)
    (hq : extend W v = Ideal.span {q}) (hd : q.totalDegree < p7000)
    (hs : q ≠ 0) (hm : OpenThree W) : ride q ∉ W := by
  obtain ⟨he, hv⟩ := gen_static hp hl hq hd
  intro hh
  have h1 := (hl _ hh).mp ((ride_const hv hu).symm ▸ Ideal.zero_mem W)
  rw [ride_e he] at h1
  have hc : (2 : Jets5) ∉ W := by simpa using (small_cast5 W (n := 2) (by decide) (by decide))
  exact (hp.mem_or_mem h1).elim hc (gen_live hp hl hq hd hs hm)

lemma iter_fixed (ht : pderiv t q = 0) (i : ℕ) (x : Jets5) :
    (pderiv t)^[i] (q * x) = q * (pderiv t)^[i] x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, pderiv_mul, ht, zero_mul, zero_add]

lemma iter_size (t r : Fin 5) (i : ℕ) (x : Jets5) :
    ((pderiv t)^[i] x).degreeOf r ≤ x.degreeOf r := by
  induction i generalizing x with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    apply (ih _).trans
    rw [degreeOf_eq_sup, degreeOf_eq_sup]
    refine Finset.sup_le fun a ha => ?_
    rw [mem_support_iff, coeff_pderiv] at ha
    have ht := mem_support_iff.mpr (left_ne_zero_of_mul ha)
    exact (show a r ≤ (a + Finsupp.single t 1 : Index5) r by rw [Finsupp.add_apply]; omega).trans
      (Finset.le_sup (f := fun m : Index5 => m r) ht)

lemma iter_total (t : Fin 5) (i : ℕ) (x : Jets5) :
    ((pderiv t)^[i] x).totalDegree ≤ x.totalDegree := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [Function.iterate_succ_apply']; exact (dsmall _ _).trans ih

def grid5 (W : Ideal Jets5) (u v : Fin 5) (m : ℕ) (f : Jets5) : Prop :=
  ∀ i ≤ m, allThrough W v m ((pderiv u)^[i] f)

lemma grid5.lift (h : grid5 W u v m f) (hp : W.IsPrime) (hl : Lock W v)
    (ht : f.totalDegree < p7000) (hd : f.degreeOf 2 ≤ m) :
    allThrough (extend W v) u m f :=
  fun i hi => hl.project hp ((iter_total u i f).trans_lt ht) ((iter_size u 2 i f).trans hd) (h i hi)

lemma grid5.power (h : grid5 W u v m f) (ha : Axes W x y) (h₃ : dim W = 3)
    (hl : Lock W v) (hu : flip u v) (hm : OpenThree W) (hn : m < p7000)
    (ht : f.totalDegree < p7000) (hd : f.degreeOf 2 ≤ m) (hf : f ≠ 0) :
    ∃ q : Jets5, extend W v = Ideal.span {q} ∧ q ≠ 0 ∧ q.totalDegree < p7000 ∧ q ^ (m + 1) ∣ f := by
  have hp := ha.prime
  have hc := h.lift hp hl ht hd
  have hv : movingAt W v := by
    rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, ha.ymem, ha.vy⟩
    · exact ⟨_, ha.xmem, ha.zx⟩
  obtain ⟨q, hq⟩ := principal hp h₃ hv hc.here hf
  have hdv : q ∣ f := Ideal.mem_span_singleton.mp (hq ▸ hc.here)
  have hq0 := ne_zero_of_dvd_ne_zero hf hdv
  have hsmall : q.totalDegree < p7000 := by
    obtain ⟨p, rfl⟩ := hdv
    rw [totalDegree_mul_of_isDomain hq0 (right_ne_zero_of_mul hf)] at ht
    omega
  have hmu := gen_across ha h₃ hl hu hq hsmall hq0 hm
  exact ⟨q, hq, hq0, hsmall, hyper_pow (extended hp _) hq hmu hn (fun i hi => hc i (by omega))⟩

lemma pivot (ha : Axes W x y) (hd : dim W = 3) (hu : flip u v)
    (hf : f ∈ W) (hz : z ∈ W)
    (hv : pderiv v f ∈ W) (hw : pderiv v z ∈ W) :
    pderiv u f * pderiv 2 z - pderiv u z * pderiv 2 f ∈ W := by
  let g := pderiv u f * z - pderiv u z * f
  have hm : g ∈ W := W.sub_mem (W.mul_mem_left _ hz) (W.mul_mem_left _ hf)
  have hr (i : Fin 5) :
      pderiv i g ∈ W ↔ pderiv u f * pderiv i z - pderiv u z * pderiv i f ∈ W := by
    dsimp only [g]
    rw [map_sub, pderiv_mul, pderiv_mul, add_sub_add_comm]
    exact W.add_mem_iff_right (W.sub_mem (W.mul_mem_left _ hz) (W.mul_mem_left _ hf))
  have h1 : pderiv u g ∈ W := (hr u).mpr (by rw [mul_comm, sub_self]; exact W.zero_mem)
  have h2 : pderiv v g ∈ W := (hr v).mpr (W.sub_mem (W.mul_mem_left _ hw) (W.mul_mem_left _ hv))
  apply (hr 2).mp
  rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ha.singular hd hm h1 h2 2
  · exact ha.singular hd hm h2 h1 2

lemma first_zero (ha : Axes W x y) (hd : dim W = 3) (hu : flip u v)
    (hz : z ∈ W) (hu' : pderiv u z ∉ W) (hv : pderiv v z ∈ W) (he : pderiv 2 z ∈ W)
    {p : Jets5} (hp : p ∈ W) (hpv : pderiv v p ∈ W) : pderiv 2 p ∈ W :=
  (ha.prime.mem_or_mem ((W.sub_mem_iff_left (W.mul_mem_left _ he)).mp
    (pivot ha hd hu hz hp hv hpv))).resolve_left hu'

lemma beside (ha : Axes W x y) (hd : dim W = 3) (hu : flip u v)
    (hz : z ∈ W) (hu' : pderiv u z ∉ W) (hv : pderiv v z ∈ W) (he : pderiv 2 z ∈ W)
    (hq : q ∈ W) :
    ∀ f ∈ W, pderiv v q * pderiv 2 f - pderiv v f * pderiv 2 q ∈ W := by
  intro f hf
  let a := pderiv v q * f - pderiv v f * q
  have h₀ : a ∈ W := W.sub_mem (W.mul_mem_left _ hf) (W.mul_mem_left _ hq)
  have hr (i : Fin 5) :
      pderiv i a ∈ W ↔ pderiv v q * pderiv i f - pderiv v f * pderiv i q ∈ W := by
    dsimp only [a]
    rw [map_sub, pderiv_mul, pderiv_mul, add_sub_add_comm]
    exact W.add_mem_iff_right (W.sub_mem (W.mul_mem_left _ hf) (W.mul_mem_left _ hq))
  exact (hr 2).mp (first_zero ha hd hu hz hu' hv he h₀ ((hr v).mpr
    (by rw [mul_comm, sub_self]; exact W.zero_mem)))

lemma choose_lock (ha : Axes W x y) (hd : dim W = 3) (hu : flip u v)
    (hz : z ∈ W) (hu' : pderiv u z ∉ W) (hv : pderiv v z ∈ W) (he : pderiv 2 z ∈ W)
    (hq : q ∈ W) (hqv : pderiv v q ∉ W) (hl : movingAt W 2) : Lock W v := by
  have hp := beside ha hd hu hz hu' hv he hq
  have hq' : pderiv 2 q ∉ W := by
    intro hh
    obtain ⟨r, hr, hr'⟩ := hl
    exact hr' ((ha.prime.mem_or_mem ((W.sub_mem_iff_left (W.mul_mem_left _ hh)).mp
      (hp r hr))).resolve_left hqv)
  intro f hf
  refine ⟨first_zero ha hd hu hz hu' hv he hf, fun h => ?_⟩
  exact (ha.prime.mem_or_mem ((W.sub_mem_iff_right (W.mul_mem_left _ h)).mp
    (hp f hf))).resolve_right hq'

lemma fork (ha : Axes W x y) (hd : dim W = 3) (hl : movingAt W 2) :
    ClearAxes W x y ∨ (∃ u v, flip u v ∧ Lock W v) := by
  by_cases hz : pderiv 2 x ∈ W
  · have hu : flip 3 4 := .inl ⟨rfl, rfl⟩
    exact .inr ⟨3, 4, hu, choose_lock ha hd hu ha.xmem ha.zx ha.vx hz ha.ymem ha.vy hl⟩
  by_cases hv : pderiv 2 y ∈ W
  · have hu : flip 4 3 := .inr ⟨rfl, rfl⟩
    exact .inr ⟨4, 3, hu, choose_lock ha hd hu ha.ymem ha.vy ha.zy hv ha.xmem ha.zx hl⟩
  exact .inl ⟨ha, hd, hz, hv⟩

end Screen

/-! #### `Window5`, `Tuned5`, `agrees5`, and `gridOf5` -/

def Window5 (S : System) (g f : ℕ) : Prop :=
  ∃ Q : Poly5, Q ≠ 0 ∧ Q ∈ S ∧
    ∀ i ≤ g, ∀ j ≤ f, ∃ r ∈ S, pack BaseField r = mix i j (pack BaseField Q)

structure Tuned5 (U : System) (d₀ w a₀ b₀ g l : ℕ) : Prop where
  size : ∀ f ∈ U, Size f (cutBox d₀ w a₀) b₀
  sample : Window5 U g l

theorem Tuned5.obtain {U : System} {W : Ideal Poly5} {d₀ w a₀ b₀ g l : ℕ}
    (h : Tuned5 U d₀ w a₀ b₀ g l) (hh : baseOf U W) :
    ∃ f : Poly5, f ≠ 0 ∧ Size f (cutBox d₀ w a₀) b₀ ∧
      FullRect (liftIdeal W) (pack BaseField f) g l := by
  obtain ⟨f, hn, hf, he⟩ := h.sample
  refine ⟨f, hn, h.size f hf, ?_⟩
  intro i hi j hj
  obtain ⟨r, hr, hrf⟩ := he i hi j hj
  rw [← hrf]
  exact mem_pack.mpr (hh r hr)

theorem Tuned5.clear {U : System} {W : Ideal Poly5} {d₀ w a₀ b₀ g l : ℕ} {x y : Jets5}
    (h : Tuned5 U d₀ w a₀ b₀ g l)
    (hn : d₀ + a₀ + b₀ < p7000) (hw : w ≤ g + l) (hg : w / 2 ≤ g) (hl : w / 2 ≤ l)
    (hh : ClearAxes (liftIdeal W) x y) (hf : OpenThree (liftIdeal W)) :
    ¬ baseOf U W := by
  intro hv
  obtain ⟨f, hf0, hsize, hr⟩ := h.obtain hv
  exact hh.escape hf ((box_total hsize).trans_lt hn)
    ((pack BaseField).injective.ne (by simpa using hf0)) (box_band hsize hg hl) hw hr

def agrees5 (U : System) (y : Jets5) : Prop := ∃ f ∈ U, pack BaseField f = y

lemma agrees5.atBase {U : System} {W : Ideal Poly5} {y : Jets5}
    (h : agrees5 U y) (hb : baseOf U W) : y ∈ liftIdeal W := by
  obtain ⟨f, hf, rfl⟩ := h
  exact mem_pack.mpr (hb f hf)

lemma gridOf5 {U : System} {W : Ideal Poly5} {d₀ w a₀ b₀ g : ℕ} {t v : Fin 5}
    (h : Tuned5 U d₀ w a₀ b₀ g g) (hu : Screen.flip t v) (hb : baseOf U W) :
    ∃ f ∈ U, f ≠ 0 ∧ Screen.grid5 (liftIdeal W) t v g (pack BaseField f) ∧
      ∀ j ≤ g, agrees5 U ((pderiv v)^[j] (pack BaseField f)) := by
  obtain ⟨f, hn, hf, hh⟩ := h.sample
  have ha (i j : ℕ) (hi : i ≤ g) (hj : j ≤ g) :
      agrees5 U ((pderiv v)^[j] ((pderiv t)^[i] (pack BaseField f))) := by
    rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [(commute5 4 3).iterate_iterate]
      exact hh i hi j hj
    · exact hh j hj i hi
  exact ⟨f, hf, hn, fun i hi j hj => (ha i j hi hj).atBase hb,
    fun j hj => ha 0 j (Nat.zero_le _) hj⟩

end Jets

/-! ### Section 3: Pure Order-2 Contact Transport (`entry`, `entry_steps`, `Propagates`) -/

namespace Contact

open MvPolynomial Polynomial Finset
open K1 (K)
open K1_13 (Geom Row jet OrderAt atJet shiftJet)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly)
open Koala6971.Order2 (Source2 evalAt2)
open Koala7000.IsolatedJet22J (BaseField)
open Koala7000.FloorBeforeFrob (sourceToPoly5 sourceToPoly5_hasseZ sourceToPoly5_hasseV
  seedToPoly5 polySeedToPoly5)
open Koala7044.Five Koala7044.Seed Koala7049.Lift
open Koala7054.Contact (mixed specialize src hasse_seed atJet_eq)
open Jets (stepWt wordWt iterateD)
open scoped Classical BigOperators

private def shiftMap (S : Polynomial Geom) : Row 3 →+* Row 3 :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i => MvPolynomial.X i + MvPolynomial.C (jet S i))

private theorem shift_partial (S : Polynomial Geom) (i : Fin 3) (P : Row 3) :
    shiftJet (MvPolynomial.pderiv i P) S = MvPolynomial.pderiv i (shiftJet P S) := by
  classical
  change shiftMap S (MvPolynomial.pderiv i P) = MvPolynomial.pderiv i (shiftMap S P)
  induction P using MvPolynomial.induction_on with
  | C c => simp [shiftMap]
  | add P Q hP hQ => simp [map_add, hP, hQ]
  | mul_X P j ih =>
    rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, ih, map_mul,
      MvPolynomial.pderiv_mul]
    by_cases hj : j = i
    · subst j
      simp [shiftMap, map_add]
    · simp [shiftMap, map_add, MvPolynomial.pderiv_X_of_ne hj]

private theorem atJet_eq_shift_constant (P : Row 3) (S : Polynomial Geom) :
    atJet P S = (shiftJet P S).coeff 0 := by
  let f := MvPolynomial.C (σ := Fin 3) (R := Polynomial Geom)
  let g : Fin 3 → Row 3 := fun i => MvPolynomial.X i + MvPolynomial.C (jet S i)
  change (MvPolynomial.eval (jet S)) P =
    (MvPolynomial.constantCoeff.comp (MvPolynomial.eval₂Hom f g)) P
  congr 1
  ext <;> simp [f, g]

theorem orderAt_vanishes {P : Row 3} {S : Polynomial Geom} {l : ℕ}
    (hl : 0 < l) (h : OrderAt P S l) : atJet P S = 0 := by
  rw [atJet_eq_shift_constant]
  by_contra he
  have h0 := h 0 (MvPolynomial.mem_support_iff.mpr he)
  simp at h0
  omega

lemma step_vanish (i : Fin 3) {T : Row 3} {S : Polynomial Geom} {m : ℕ}
    (h : OrderAt T S (m + 1)) : OrderAt (MvPolynomial.pderiv i T) S m := by
  intro t ht
  rw [shift_partial, MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at ht
  have ht' : (shiftJet T S).coeff (t + Finsupp.single i 1) ≠ 0 :=
    fun hz => ht (by simp [hz])
  have hl := h _ (MvPolynomial.mem_support_iff.mpr ht')
  rw [Finsupp.sum_add_index' (by simp) (by simp), Finsupp.sum_single_index (by simp)] at hl
  omega

lemma row_partial (P : Source2) (i : Fin 3) (z : K) :
    Koala7054.Contact.specialize (MvPolynomial.pderiv i P) z =
      MvPolynomial.pderiv i (Koala7054.Contact.specialize P z) := by
  unfold Koala7054.Contact.specialize
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
  | mul_X f j ih =>
    rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, ih, map_mul, MvPolynomial.pderiv_mul]
    by_cases hj : j = i
    · subst j; simp
    · simp [MvPolynomial.pderiv_X_of_ne hj]

lemma zero_at (P : Source2) (z : K) (σ : Polynomial K)
    (h : OrderAt (specialize P z) (liftPoly σ) 1) : evalAt2 P z σ = 0 := by
  have h0 := orderAt_vanishes (by decide) h
  rwa [atJet_eq] at h0

abbrev entry (P : Source2) : Jets5 := pack BaseField (sourceToPoly5 P)

lemma label_z (P : Source2) :
    MvPolynomial.pderiv 3 (entry P) = entry (src 0 P) := by
  have h := pack_z_iter 1 (sourceToPoly5 P)
  rw [← sourceToPoly5_hasseZ, hasse_seed] at h
  simpa [entry] using h

lemma label_v (P : Source2) :
    MvPolynomial.pderiv 4 (entry P) = entry (src 1 P) := by
  have h := pack_v_iter 1 (sourceToPoly5 P)
  rw [← sourceToPoly5_hasseV, hasse_seed] at h
  simpa [entry] using h

def head3 (i : Fin 3) : Fin 5 := i.castSucc.castSucc

lemma on_seed (i : Fin 3) (u : SeedPoly) :
    MvPolynomial.pderiv (head3 i) (pack BaseField (seedToPoly5 u)) = 0 := by
  induction u using MvPolynomial.induction_on with
  | C c => simp [seedToPoly5, pack_C]
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg, add_zero]
  | mul_X f j hf =>
    have he : MvPolynomial.pderiv (head3 i) (pack BaseField (seedToPoly5 (MvPolynomial.X j))) = 0 := by
      fin_cases j <;> fin_cases i <;>
        simp [seedToPoly5, pack_X, pack_C, head3, MvPolynomial.pderiv_X]
    rw [map_mul, map_mul, MvPolynomial.pderiv_mul, hf, he]
    simp

lemma on_coefficient (i : Fin 3) (v : Polynomial SeedPoly) :
    MvPolynomial.pderiv (head3 i) (pack BaseField (polySeedToPoly5 v)) = 0 := by
  induction v using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg, add_zero]
  | monomial m r =>
    have hc : polySeedToPoly5 (Polynomial.C r) = seedToPoly5 r := by simp [polySeedToPoly5]
    have hx : polySeedToPoly5 Polynomial.X =
        Polynomial.C (MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X)) :=
      by simp [polySeedToPoly5]
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, hc, hx, map_mul, map_pow,
      MvPolynomial.pderiv_mul, on_seed, pack_C]
    simp [MvPolynomial.pderiv_pow]

lemma head_entry (j : Fin 3) : entry (MvPolynomial.X j) = MvPolynomial.X (head3 j) := by
  fin_cases j <;> simp [entry, head3, sourceToPoly5, pack_C]

lemma head_partial (i : Fin 3) (P : Source2) :
    MvPolynomial.pderiv (head3 i) (entry P) = entry (MvPolynomial.pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simpa [entry, sourceToPoly5] using on_coefficient i r
  | add f g hf hg =>
    unfold entry at *
    rw [map_add, map_add, map_add, map_add, map_add, map_add, hf, hg]
  | mul_X f j hf =>
    have he : MvPolynomial.pderiv (head3 i) (entry (MvPolynomial.X j)) =
        entry (MvPolynomial.pderiv i (MvPolynomial.X j)) := by
      rw [head_entry]
      by_cases h : j = i
      · subst j; simp [entry]
      have hj : head3 j ≠ head3 i := fun eq => h (Fin.castSucc_injective 3 (Fin.castSucc_injective 4 eq))
      rw [MvPolynomial.pderiv_X_of_ne h, MvPolynomial.pderiv_X_of_ne hj]
      simp [entry]
    unfold entry at *
    rw [map_mul, map_mul, MvPolynomial.pderiv_mul, hf, he, MvPolynomial.pderiv_mul, map_add,
      map_add, map_mul, map_mul, map_mul, map_mul]

lemma entry_steps (P : Source2) (a b : ℕ) :
    entry (mixed a b P) = mix a b (entry P) := by
  induction b with
  | zero =>
    simp only [mixed, mix, Function.iterate_zero_apply]
    induction a with
    | zero => rfl
    | succ a ha => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ha, label_z]
  | succ b hb =>
    rw [← v_mix, ← hb, label_v]
    simp [mixed, Function.iterate_succ_apply']

def Propagates (z : K) (σ : Polynomial K) (e m : ℕ) (q : Jets5) : Prop :=
  ∀ a b d : ℕ, e * d + a + b ≤ m → ∃ P : Source2, mix a b q = entry P ∧
    OrderAt (specialize P z) (liftPoly σ) (d + 1)

lemma Propagates.down {z : K} {σ : Polynomial K} {e m n : ℕ} {q : Jets5}
    (hP : Propagates z σ e m q) (i : Fin 5) (hn : stepWt e i + n ≤ m) :
    Propagates z σ e n (MvPolynomial.pderiv i q) := by
  intro a b d h
  rw [← dmix]
  by_cases hi : i.val < 3
  · let j : Fin 3 := ⟨i.val, hi⟩
    have he : i = head3 j := Fin.ext rfl
    rw [stepWt, ite_eq_left hi] at hn
    obtain ⟨P, heq, hord⟩ := hP a b (d + 1) (by rw [Nat.mul_succ]; omega)
    refine ⟨MvPolynomial.pderiv j P, by rw [heq, he, head_partial], ?_⟩
    rw [row_partial]
    exact step_vanish _ hord
  rw [stepWt, ite_eq_right hi] at hn
  have he : i = 3 ∨ i = 4 := by omega
  rcases he with rfl | rfl
  · rw [z_mix]
    exact hP _ _ _ (by omega)
  · rw [v_mix]
    exact hP _ _ _ (by omega)

lemma Propagates.word {z : K} {σ : Polynomial K} {e m n : ℕ} {q : Jets5}
    (hP : Propagates z σ e m q) (w : List (Fin 5)) (hn : wordWt e w + n ≤ m) :
    Propagates z σ e n (iterateD w q) := by
  induction w generalizing n with
  | nil => exact fun a b d h => hP a b d (by omega)
  | cons i w hw =>
    rw [iterateD]
    have he : wordWt e (i :: w) = stepWt e i + wordWt e w := by simp [wordWt]
    exact (hw (n := stepWt e i + n) (by omega)).down i le_rfl

end Contact

end

end Koala7065.QuadO2Escape

import ProximityPrize.SubmissionLower.QuadSource7065
import ProximityPrize.SubmissionLower.Plucker25PLocal

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-!
# Order-3 Simple-Pole Graded Plucker Kernel Lower Bound (`QuadPluckerLocal7065.lean`)

Proves the characteristic-free Order-3 (4D jet box `QuadBox B J C D`) simple-pole
graded Plucker kernel lower bound over ANY field `F`:

1. Exact 4D Plucker combinatorial counts `cCount3`, `rCount3`, `uCount3`, `gradeU3`,
   `gradeNum3`, `gradeG3`, `pluckerU3`, `pluckerG3`, together with pure-`Nat` Finset-free
   evaluators (`cCount3Nat`, `rCount3Nat`, `pluckerU3Nat`, `pluckerG3Nat`) proved identical
   for fast `decide +kernel`.
2. Order-3 local shear `localShear3`, Hasse-`Y` derivative `hasseY3`, universal Hasse-Taylor
   identity `eval₂_add_hasseY3`, exact `r`-independent shear matrix `shearCoeff3`, and
   block-centered kernel `exists_block_centered_kernel3`.
3. `SingleSeedSlice3`, `SimplePoleKer3`, exact bridge `shearToFwd3 ∘ localShear3`,
   finite-`ε` Taylor membership `mobius_centered_mem_ker3`, and main theorem
   `simple_pole_kernel_finrank_ge3`:
   `(A + 1) * pluckerU3 B J C D L g - pluckerG3 B J C D L g ≤
      Module.finrank F (SimplePoleKer3 F i A L B J C D g a b c')`.
-/

namespace Koala7065.QuadPlucker

open Polynomial MvPolynomial Finset
open K1_14_1 (otherBlock)
open K1_14_1_7 (Seed SeedFrac Exponent residue)
open Koala6971.Order2 (hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul)
open Koala7000.Plucker (greedyFill greedyFill_le_inj triSum colDeg natDegree_le_colDeg
  poly_column_reduction reduced_shifts_linearIndependent mobiusHomog mobiusHomog_add
  mobiusHomog_smul mobiusHomog_natDegree_le mobiusHomog_injective
  exists_det_ne_zero_of_linearIndependent nat_sub_sum_ge
  embedUnivarSeed embedUnivarSeed_coeff embedUnivarSeed_injective)
open Koala7065.QuadNodeRank (JetPolys3 quadGrade quadJetOrder QuadBox quadCard
  quadBoxFinset mem_quadBoxFinset_iff quadBoxFinset_moments)
open Koala7065.QuadJetBase (hasse3)
open Koala7065.QuadSource (TrueSource3 jetMon4 jetMon4_zero jetMon4_one jetMon4_two jetMon4_three
  sourceCoeff3 seedHasse coeff_seedHasse sourceHasse3Ring sourceCoeff3_sourceHasse3Ring
  hasse3_mul forward3Gen)
open scoped Polynomial BigOperators

lemma hasse3_C' {R : Type*} [CommRing R] (a : R) : hasse3 (Polynomial.C a) = 0 :=
  Koala7065.QuadNodeRank.hasse3_C a

lemma hasse3_X' {R : Type*} [CommRing R] : hasse3 (Polynomial.X (R := R)) = 0 :=
  Koala7065.QuadNodeRank.hasse3_X

lemma hasse3_add' {R : Type*} [CommRing R] (f g : Polynomial R) :
    hasse3 (f + g) = hasse3 f + hasse3 g :=
  Koala7065.QuadNodeRank.hasse3_add f g

/-! ### 1. Exact 4D Plucker Counts and Fast Pure-`Nat` Evaluators -/

/-- Exact column index set in block `(q, ν)` (`ν = k - J`, `0 ≤ k < J + L`). -/
def colsFinset3 (J C D L q k : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range (q + 1)) ×ˢ ((Finset.range (C + 1)) ×ˢ (Finset.range (D + 1)))).filter
    (fun e =>
      e.1 + e.2.1 + e.2.2 ≤ q ∧
      e.1 + 2 * e.2.1 + 3 * e.2.2 ≤ J ∧
      J ≤ k + (e.1 + 2 * e.2.1 + 3 * e.2.2) ∧
      k + (e.1 + 2 * e.2.1 + 3 * e.2.2) < J + L)

/-- Exact active row index set `(f₂, f₃, h)` in block `(q, ν)` through Hasse order `g`. -/
def rowsFinset3 (J L g q k : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range (q + 1)) ×ˢ ((Finset.range (q + 1)) ×ˢ (Finset.range (q + 1)))).filter
    (fun p =>
      p.1 + p.2.1 + p.2.2 ≤ q ∧
      p.1 + 2 * p.2.1 + q + k + 3 * p.2.2 < J + L + 4 * min p.2.2 g)

def cCount3 (J C D L q k : ℕ) : ℕ := (colsFinset3 J C D L q k).card
def rCount3 (J L g q k : ℕ) : ℕ := (rowsFinset3 J L g q k).card
def uCount3 (J C D L g q k : ℕ) : ℕ := cCount3 J C D L q k - rCount3 J L g q k

def gradeU3 (B J C D L g k : ℕ) : ℕ :=
  ∑ q ∈ Finset.range (B + 1), uCount3 J C D L g q k

def gradeNum3 (B J C D L g k : ℕ) : ℕ :=
  ∑ q ∈ Finset.range (B + 1), q * uCount3 J C D L g q k

def gradeG3 (B J C D L g k : ℕ) : ℕ :=
  gradeNum3 B J C D L g k - greedyFill (fun q => cCount3 J C D L q k) B (gradeU3 B J C D L g k)

def pluckerU3 (B J C D L g : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (J + L), gradeU3 B J C D L g k

def pluckerG3 (B J C D L g : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (J + L), gradeG3 B J C D L g k

/-- Pure-`Nat` Finset-free range sum `∑_{x < n} f x` for fast kernel reduction. -/
def sumRangeNat (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumRangeNat f n + f n

lemma sumRangeNat_eq (f : ℕ → ℕ) (n : ℕ) :
    sumRangeNat f n = ∑ x ∈ Finset.range n, f x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumRangeNat, Finset.sum_range_succ, ih]

/-- O(1) pure-`Nat` count of `(f₂, f₃)` with `f₂ + f₃ ≤ rem` and `f₂ + 2 * f₃ ≤ M`. -/
def tri2D (rem M : ℕ) : ℕ :=
  if rem ≤ M then
    let c1 := min rem (M - rem)
    let c2 := min rem (M / 2)
    ((c1 + 1) * (rem + 1) - triSum 0 c1) +
      (if c1 + 1 ≤ c2 then (c2 - c1) * (M + 1) - 2 * triSum (c1 + 1) c2 else 0)
  else
    let c2 := M / 2
    (c2 + 1) * (M + 1) - 2 * triSum 0 c2

/-- Pure-`Nat` evaluator for `cCount3`. -/
def cCount3Nat (J C D L q k : ℕ) : ℕ :=
  if k ≥ J + L then 0
  else
    let lo := J - k
    let hi := min J (J + L - 1 - k)
    if lo > hi then 0
    else
      sumRangeNat (fun e3 =>
        let lo3 := lo - 3 * e3
        let hi3 := hi - 3 * e3
        let q3 := q - e3
        sumRangeNat (fun e2 =>
          let lo2 := lo3 - 2 * e2
          let hi2 := min (q3 - e2) (hi3 - 2 * e2)
          if lo2 ≤ hi2 then hi2 - lo2 + 1 else 0)
          (min q3 (min C (hi3 / 2)) + 1))
        (min q (min D (hi / 3)) + 1)

/-- Pure-`Nat` evaluator for `rCount3`. -/
def rCount3Nat (J L g q k : ℕ) : ℕ :=
  sumRangeNat (fun h =>
    let cap := J + L + 4 * min h g
    let base := q + k + 3 * h
    if base < cap then tri2D (q - h) (cap - base - 1) else 0) (q + 1)

def uCount3Nat (J C D L g q k : ℕ) : ℕ := cCount3Nat J C D L q k - rCount3Nat J L g q k

def gradeU3Nat (B J C D L g k : ℕ) : ℕ :=
  sumRangeNat (fun q => uCount3Nat J C D L g q k) (B + 1)

def gradeNum3Nat (B J C D L g k : ℕ) : ℕ :=
  sumRangeNat (fun q => q * uCount3Nat J C D L g q k) (B + 1)

def gradeG3Nat (B J C D L g k : ℕ) : ℕ :=
  gradeNum3Nat B J C D L g k -
    greedyFill (fun q => cCount3Nat J C D L q k) B (gradeU3Nat B J C D L g k)

def pluckerU3Nat (B J C D L g : ℕ) : ℕ :=
  sumRangeNat (fun k => gradeU3Nat B J C D L g k) (J + L)

def pluckerG3Nat (B J C D L g : ℕ) : ℕ :=
  sumRangeNat (fun k => gradeG3Nat B J C D L g k) (J + L)

private lemma sum_Icc_id_loc (a b : ℕ) : ∑ x ∈ Finset.Icc a b, x = triSum a b := by
  unfold triSum
  by_cases h : a ≤ b
  · rw [if_pos h]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    clear h
    induction d with
    | zero => simp; omega
    | succ d ih =>
      rw [← Nat.add_assoc, Finset.sum_Icc_succ_top (by omega), ih]
      have h1 : a + d - a = d := by omega
      have h2 : a + d + 1 - a = d + 1 := by omega
      rw [h1, h2]
      have hmul : 2 * ((d + 1) * (a + (a + d)) / 2) = (d + 1) * (a + (a + d)) := by
        apply Nat.mul_div_cancel'
        rcases Nat.even_or_odd d with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨(m + m + 1) * (a + m), by ring⟩
        · exact ⟨(m + 1) * (a + (a + (2 * m + 1))), by ring⟩
      have hmul2 : 2 * ((d + 1 + 1) * (a + (a + d + 1)) / 2) = (d + 1 + 1) * (a + (a + d + 1)) := by
        apply Nat.mul_div_cancel'
        rcases Nat.even_or_odd d with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨(m + 1) * (a + (a + (m + m) + 1)), by ring⟩
        · exact ⟨(2 * m + 3) * (a + m + 1), by ring⟩
      have h2eq : 2 * ((d + 1) * (a + (a + d)) / 2 + (a + d + 1)) =
          2 * ((d + 1 + 1) * (a + (a + d + 1)) / 2) := by
        rw [Nat.mul_add, hmul, hmul2]; ring
      omega
  · rw [if_neg h, Finset.Icc_eq_empty h, Finset.sum_empty]

private lemma sum_Icc_sub_id_loc (a b K : ℕ) (hK : ∀ x ∈ Finset.Icc a b, x ≤ K) :
    ∑ x ∈ Finset.Icc a b, (K - x) =
      if a ≤ b then (b - a + 1) * K - triSum a b else 0 := by
  by_cases h : a ≤ b
  · rw [if_pos h]
    have hadd : (∑ x ∈ Finset.Icc a b, (K - x)) + (∑ x ∈ Finset.Icc a b, x) =
        ∑ _x ∈ Finset.Icc a b, K := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x hx => Nat.sub_add_cancel (hK x hx)
    rw [sum_Icc_id_loc, Finset.sum_const, Nat.card_Icc, smul_eq_mul] at hadd
    have hcard : b + 1 - a = b - a + 1 := by omega
    rw [hcard] at hadd
    omega
  · rw [if_neg h, Finset.Icc_eq_empty h, Finset.sum_empty]

private lemma sum_Icc_sub_two_id_loc (a b K : ℕ) (hK : ∀ x ∈ Finset.Icc a b, 2 * x ≤ K) :
    ∑ x ∈ Finset.Icc a b, (K - 2 * x) =
      if a ≤ b then (b - a + 1) * K - 2 * triSum a b else 0 := by
  by_cases h : a ≤ b
  · rw [if_pos h]
    have hadd : (∑ x ∈ Finset.Icc a b, (K - 2 * x)) + 2 * (∑ x ∈ Finset.Icc a b, x) =
        ∑ _x ∈ Finset.Icc a b, K := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x hx => Nat.sub_add_cancel (hK x hx)
    rw [sum_Icc_id_loc, Finset.sum_const, Nat.card_Icc, smul_eq_mul] at hadd
    have hcard : b + 1 - a = b - a + 1 := by omega
    rw [hcard] at hadd
    omega
  · rw [if_neg h, Finset.Icc_eq_empty h, Finset.sum_empty]

private lemma tri2D_eq_card (rem M : ℕ) :
    (((Finset.range (rem + 1)) ×ˢ (Finset.range (rem + 1))).filter
      (fun p => p.1 + p.2 ≤ rem ∧ p.1 + 2 * p.2 ≤ M)).card = tri2D rem M := by
  set S := ((Finset.range (rem + 1)) ×ˢ (Finset.range (rem + 1))).filter
    (fun p => p.1 + p.2 ≤ rem ∧ p.1 + 2 * p.2 ≤ M)
  have hS_eq : S = (Finset.Icc 0 (min rem (M / 2))).biUnion fun f3 =>
      (Finset.range (min (rem - f3) (M - 2 * f3) + 1)).image fun f2 => (f2, f3) := by
    ext ⟨f2, f3⟩
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨_, _⟩, h1, h2⟩
      exact ⟨f3, ⟨Nat.zero_le _, by omega⟩, f2, by omega, rfl, rfl⟩
    · rintro ⟨f3', hf3', f2', hf2', rfl, rfl⟩
      exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  rw [hS_eq, Finset.card_biUnion]
  · have hinner (f3 : ℕ) :
        ((Finset.range (min (rem - f3) (M - 2 * f3) + 1)).image fun f2 => (f2, f3)).card =
        min (rem - f3) (M - 2 * f3) + 1 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_range]
    simp_rw [hinner]
    unfold tri2D
    split_ifs with hrm
    · set c1 := min rem (M - rem)
      set c2 := min rem (M / 2)
      have hsplit : Finset.Icc 0 c2 = Finset.Icc 0 c1 ∪ Finset.Icc (c1 + 1) c2 := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 0 c1) (Finset.Icc (c1 + 1) c2) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have h1 : ∑ f3 ∈ Finset.Icc 0 c1, (min (rem - f3) (M - 2 * f3) + 1) =
          (c1 + 1) * (rem + 1) - triSum 0 c1 := by
        have hcongr : ∑ f3 ∈ Finset.Icc 0 c1, (min (rem - f3) (M - 2 * f3) + 1) =
            ∑ f3 ∈ Finset.Icc 0 c1, (rem + 1 - f3) := by
          apply Finset.sum_congr rfl; intro f3 hf3
          simp only [Finset.mem_Icc] at hf3; omega
        rw [hcongr, sum_Icc_sub_id_loc 0 c1 (rem + 1) (fun x hx => by simp only [Finset.mem_Icc] at hx; omega),
          if_pos (Nat.zero_le c1)]
        simp
      have h2 : ∑ f3 ∈ Finset.Icc (c1 + 1) c2, (min (rem - f3) (M - 2 * f3) + 1) =
          if c1 + 1 ≤ c2 then (c2 - c1) * (M + 1) - 2 * triSum (c1 + 1) c2 else 0 := by
        have hcongr : ∑ f3 ∈ Finset.Icc (c1 + 1) c2, (min (rem - f3) (M - 2 * f3) + 1) =
            ∑ f3 ∈ Finset.Icc (c1 + 1) c2, (M + 1 - 2 * f3) := by
          apply Finset.sum_congr rfl; intro f3 hf3
          simp only [Finset.mem_Icc] at hf3; omega
        rw [hcongr, sum_Icc_sub_two_id_loc (c1 + 1) c2 (M + 1) (fun x hx => by simp only [Finset.mem_Icc] at hx; omega)]
        split_ifs with hc
        · congr 2; omega
        · rfl
      rw [h1, h2]
    · set c2 := M / 2
      have hmin_eq : min rem (M / 2) = c2 := by omega
      rw [hmin_eq]
      have hcongr : ∑ f3 ∈ Finset.Icc 0 c2, (min (rem - f3) (M - 2 * f3) + 1) =
          ∑ f3 ∈ Finset.Icc 0 c2, (M + 1 - 2 * f3) := by
        apply Finset.sum_congr rfl; intro f3 hf3
        simp only [Finset.mem_Icc] at hf3; omega
      rw [hcongr, sum_Icc_sub_two_id_loc 0 c2 (M + 1) (fun x hx => by simp only [Finset.mem_Icc] at hx; omega),
        if_pos (Nat.zero_le c2)]
      simp
  · intro a _ b _ hne
    change Disjoint _ _; rw [Finset.disjoint_left]
    intro p h1 h2; simp only [Finset.mem_image] at h1 h2
    obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, heq⟩ := h2
    exact hne (Prod.mk.inj heq).2.symm

theorem cCount3_eq_nat (J C D L q k : ℕ) : cCount3 J C D L q k = cCount3Nat J C D L q k := by
  unfold cCount3 cCount3Nat colsFinset3
  by_cases hge : k ≥ J + L
  · rw [if_pos hge, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e _; omega
  · rw [if_neg hge]
    dsimp only
    by_cases hgt : J - k > min J (J + L - 1 - k)
    · rw [if_pos hgt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e _; omega
    · rw [if_neg hgt]
      set lo := J - k
      set hi := min J (J + L - 1 - k)
      have hS :
          (((Finset.range (q + 1)) ×ˢ ((Finset.range (C + 1)) ×ˢ (Finset.range (D + 1)))).filter
            (fun e =>
              e.1 + e.2.1 + e.2.2 ≤ q ∧
              e.1 + 2 * e.2.1 + 3 * e.2.2 ≤ J ∧
              J ≤ k + (e.1 + 2 * e.2.1 + 3 * e.2.2) ∧
              k + (e.1 + 2 * e.2.1 + 3 * e.2.2) < J + L)) =
          (Finset.range (min q (min D (hi / 3)) + 1)).biUnion fun e3 =>
            (Finset.range (min (q - e3) (min C ((hi - 3 * e3) / 2)) + 1)).biUnion fun e2 =>
              (Finset.Icc (lo - 3 * e3 - 2 * e2) (min (q - e3 - e2) (hi - 3 * e3 - 2 * e2))).image
                fun e1 => (e1, e2, e3) := by
        ext ⟨e1, e2, e3⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_biUnion,
          Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨_, _, _⟩, h1, h2, h3, h4⟩
          exact ⟨e3, by omega, e2, by omega, e1, ⟨by omega, by omega⟩, rfl, rfl, rfl⟩
        · rintro ⟨e3', he3', e2', he2', e1', ⟨hlo1, hhi1⟩, rfl, rfl, rfl⟩
          exact ⟨⟨by omega, by omega, by omega⟩, by omega, by omega, by omega, by omega⟩
      rw [hS, Finset.card_biUnion]
      · rw [sumRangeNat_eq]
        apply Finset.sum_congr rfl; intro e3 _
        rw [Finset.card_biUnion]
        · rw [sumRangeNat_eq]
          apply Finset.sum_congr rfl; intro e2 _
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Nat.card_Icc]
          split_ifs <;> omega
        · intro a _ b _ hne
          change Disjoint _ _; rw [Finset.disjoint_left]
          intro p h1 h2; simp only [Finset.mem_image] at h1 h2
          obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, heq⟩ := h2
          exact hne (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
      · intro a _ b _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]
        intro p h1 h2; simp only [Finset.mem_biUnion, Finset.mem_image] at h1 h2
        obtain ⟨_, _, _, _, rfl⟩ := h1; obtain ⟨_, _, _, _, heq⟩ := h2
        exact hne (Prod.mk.inj (Prod.mk.inj heq).2).2.symm

theorem rCount3_eq_nat (J L g q k : ℕ) : rCount3 J L g q k = rCount3Nat J L g q k := by
  unfold rCount3 rCount3Nat rowsFinset3
  have hS :
      (((Finset.range (q + 1)) ×ˢ ((Finset.range (q + 1)) ×ˢ (Finset.range (q + 1)))).filter
        (fun p =>
          p.1 + p.2.1 + p.2.2 ≤ q ∧
          p.1 + 2 * p.2.1 + q + k + 3 * p.2.2 < J + L + 4 * min p.2.2 g)) =
      (Finset.range (q + 1)).biUnion fun h =>
        ((((Finset.range (q - h + 1)) ×ˢ (Finset.range (q - h + 1))).filter
          (fun f => f.1 + f.2 ≤ q - h ∧
            f.1 + 2 * f.2 + q + k + 3 * h < J + L + 4 * min h g)).image
          fun f => (f.1, f.2, h)) := by
    ext ⟨f2, f3, h⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_biUnion,
      Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨_, _, _⟩, h1, h2⟩
      exact ⟨h, by omega, (f2, f3), ⟨⟨by omega, by omega⟩, by omega, h2⟩, rfl, rfl, rfl⟩
    · rintro ⟨h', hh', ⟨f2', f3'⟩, ⟨⟨_, _⟩, h1, h2⟩, rfl, rfl, rfl⟩
      exact ⟨⟨by omega, by omega, by omega⟩, by omega, h2⟩
  rw [hS, Finset.card_biUnion]
  · rw [sumRangeNat_eq]
    apply Finset.sum_congr rfl; intro h hh
    rw [Finset.mem_range] at hh
    rw [Finset.card_image_of_injective _ (fun x y heq => Prod.ext (Prod.mk.inj heq).1
      (Prod.mk.inj (Prod.mk.inj heq).2).1)]
    dsimp only
    split_ifs with hlt
    · rw [← tri2D_eq_card (q - h) (J + L + 4 * min h g - (q + k + 3 * h) - 1)]
      congr 1; ext ⟨f2, f3⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      constructor <;> (rintro ⟨⟨_, _⟩, _, _⟩; exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩)
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro f _; omega
  · intro a _ b _ hne
    change Disjoint _ _; rw [Finset.disjoint_left]
    intro p h1 h2; simp only [Finset.mem_image] at h1 h2
    obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, heq⟩ := h2
    exact hne (Prod.mk.inj (Prod.mk.inj heq).2).2.symm

theorem uCount3_eq_nat (J C D L g q k : ℕ) :
    uCount3 J C D L g q k = uCount3Nat J C D L g q k := by
  simp [uCount3, uCount3Nat, cCount3_eq_nat, rCount3_eq_nat]

theorem gradeU3_eq_nat (B J C D L g k : ℕ) :
    gradeU3 B J C D L g k = gradeU3Nat B J C D L g k := by
  simp [gradeU3, gradeU3Nat, sumRangeNat_eq, uCount3_eq_nat]

theorem gradeNum3_eq_nat (B J C D L g k : ℕ) :
    gradeNum3 B J C D L g k = gradeNum3Nat B J C D L g k := by
  simp [gradeNum3, gradeNum3Nat, sumRangeNat_eq, uCount3_eq_nat]

theorem gradeG3_eq_nat (B J C D L g k : ℕ) :
    gradeG3 B J C D L g k = gradeG3Nat B J C D L g k := by
  unfold gradeG3 gradeG3Nat
  rw [gradeNum3_eq_nat, gradeU3_eq_nat]
  congr 1
  have hc : (fun q => cCount3 J C D L q k) = (fun q => cCount3Nat J C D L q k) := by
    funext q; exact cCount3_eq_nat J C D L q k
  rw [hc]

theorem pluckerU3_eq_nat (B J C D L g : ℕ) :
    pluckerU3 B J C D L g = pluckerU3Nat B J C D L g := by
  simp [pluckerU3, pluckerU3Nat, sumRangeNat_eq, gradeU3_eq_nat]

theorem pluckerG3_eq_nat (B J C D L g : ℕ) :
    pluckerG3 B J C D L g = pluckerG3Nat B J C D L g := by
  simp [pluckerG3, pluckerG3Nat, sumRangeNat_eq, gradeG3_eq_nat]

/-! ### 2. Local Order-3 Shear, `hasseY3`, `shearCoeff3`, and Centered Kernel -/

noncomputable section

section LocalHasseY3

variable {F : Type} [Field F]

/-- Local truncation modulo `X^L` on `JetPolys3 F`. -/
def localTrunc3 (F : Type) [Field F] (L : ℕ) : JetPolys3 F →ₗ[F] JetPolys3 F where
  toFun P := ∑ e ∈ P.support, MvPolynomial.monomial e
    (∑ a ∈ (P.coeff e).support.filter (· < L), Polynomial.monomial a ((P.coeff e).coeff a))
  map_add' P Q := by
    classical
    apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a
    have hraw (X0 : JetPolys3 F) :
        ((∑ d ∈ X0.support, MvPolynomial.monomial d
          (∑ b ∈ (X0.coeff d).support.filter (· < L),
            Polynomial.monomial b ((X0.coeff d).coeff b))).coeff e).coeff a =
        if a < L then (X0.coeff e).coeff a else 0 := by
      rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
      by_cases he : e ∈ X0.support
      · rw [Finset.sum_eq_single e]
        · rw [MvPolynomial.coeff_monomial, if_pos rfl, Polynomial.finsetSum_coeff]
          by_cases ha : a ∈ (X0.coeff e).support.filter (· < L)
          · rw [Finset.sum_eq_single a]
            · simp [(Finset.mem_filter.mp ha).2]
            · intro b _ hba; simp [Polynomial.coeff_monomial, Finsupp.single_apply, hba]
            · intro h'; exact (h' ha).elim
          · rw [Finset.sum_eq_zero]
            · simp only [Finset.mem_filter, Polynomial.mem_support_iff, not_and] at ha
              split_ifs with hlt
              · by_contra hnz; exact ha (Ne.symm hnz) hlt
              · rfl
            · intro b hb
              have hba : b ≠ a := fun h => ha (h ▸ hb)
              simp [Polynomial.coeff_monomial, Finsupp.single_apply, hba]
        · intro d _ hde; simp [MvPolynomial.coeff_monomial, hde]
        · intro h'; exact (h' he).elim
      · rw [Finset.sum_eq_zero, MvPolynomial.notMem_support_iff.mp he, Polynomial.coeff_zero, ite_self]
        intro d hd; simp [MvPolynomial.coeff_monomial, show d ≠ e from fun h => he (h ▸ hd)]
    rw [MvPolynomial.coeff_add, Polynomial.coeff_add, hraw, hraw, hraw, MvPolynomial.coeff_add,
      Polynomial.coeff_add]
    split_ifs <;> simp
  map_smul' c P := by
    classical
    apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a
    have hraw (X0 : JetPolys3 F) :
        ((∑ d ∈ X0.support, MvPolynomial.monomial d
          (∑ b ∈ (X0.coeff d).support.filter (· < L),
            Polynomial.monomial b ((X0.coeff d).coeff b))).coeff e).coeff a =
        if a < L then (X0.coeff e).coeff a else 0 := by
      rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
      by_cases he : e ∈ X0.support
      · rw [Finset.sum_eq_single e]
        · rw [MvPolynomial.coeff_monomial, if_pos rfl, Polynomial.finsetSum_coeff]
          by_cases ha : a ∈ (X0.coeff e).support.filter (· < L)
          · rw [Finset.sum_eq_single a]
            · simp [(Finset.mem_filter.mp ha).2]
            · intro b _ hba; simp [Polynomial.coeff_monomial, Finsupp.single_apply, hba]
            · intro h'; exact (h' ha).elim
          · rw [Finset.sum_eq_zero]
            · simp only [Finset.mem_filter, Polynomial.mem_support_iff, not_and] at ha
              split_ifs with hlt
              · by_contra hnz; exact ha (Ne.symm hnz) hlt
              · rfl
            · intro b hb
              have hba : b ≠ a := fun h => ha (h ▸ hb)
              simp [Polynomial.coeff_monomial, Finsupp.single_apply, hba]
        · intro d _ hde; simp [MvPolynomial.coeff_monomial, hde]
        · intro h'; exact (h' he).elim
      · rw [Finset.sum_eq_zero, MvPolynomial.notMem_support_iff.mp he, Polynomial.coeff_zero, ite_self]
        intro d hd; simp [MvPolynomial.coeff_monomial, show d ≠ e from fun h => he (h ▸ hd)]
    change ((∑ d ∈ (c • P).support, MvPolynomial.monomial d
        (∑ b ∈ ((c • P).coeff d).support.filter (· < L),
          Polynomial.monomial b (((c • P).coeff d).coeff b))).coeff e).coeff a =
      ((c • ∑ d ∈ P.support, MvPolynomial.monomial d
        (∑ b ∈ (P.coeff d).support.filter (· < L),
          Polynomial.monomial b ((P.coeff d).coeff b))).coeff e).coeff a
    rw [hraw (c • P), MvPolynomial.coeff_smul, Polynomial.coeff_smul, MvPolynomial.coeff_smul,
      Polynomial.coeff_smul, hraw P]
    split_ifs <;> simp

lemma coeff_localTrunc3 (L : ℕ) (P : JetPolys3 F) (e : Fin 4 →₀ ℕ) (a : ℕ) :
    ((localTrunc3 F L P).coeff e).coeff a = if a < L then (P.coeff e).coeff a else 0 := by
  classical
  change ((∑ d ∈ P.support, MvPolynomial.monomial d
    (∑ b ∈ (P.coeff d).support.filter (· < L),
      Polynomial.monomial b ((P.coeff d).coeff b))).coeff e).coeff a = _
  rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
  by_cases he : e ∈ P.support
  · rw [Finset.sum_eq_single e]
    · rw [MvPolynomial.coeff_monomial, if_pos rfl, Polynomial.finsetSum_coeff]
      by_cases ha : a ∈ (P.coeff e).support.filter (· < L)
      · rw [Finset.sum_eq_single a]
        · simp [(Finset.mem_filter.mp ha).2]
        · intro b _ hba; simp [Polynomial.coeff_monomial, Finsupp.single_apply, hba]
        · intro h'; exact (h' ha).elim
      · rw [Finset.sum_eq_zero]
        · simp only [Finset.mem_filter, Polynomial.mem_support_iff, not_and] at ha
          split_ifs with hlt
          · by_contra hnz; exact ha (Ne.symm hnz) hlt
          · rfl
        · intro b hb
          have hba : b ≠ a := fun h => ha (h ▸ hb)
          simp [Polynomial.coeff_monomial, Finsupp.single_apply, hba]
    · intro d _ hde; simp [MvPolynomial.coeff_monomial, hde]
    · intro h'; exact (h' he).elim
  · rw [Finset.sum_eq_zero, MvPolynomial.notMem_support_iff.mp he, Polynomial.coeff_zero, ite_self]
    intro d hd; simp [MvPolynomial.coeff_monomial, show d ≠ e from fun h => he (h ▸ hd)]

/-- Order-3 local shear sending `Y ↦ X Z - X² E + X³ W + X⁴ Y`, fixing `Z, E, W`. -/
def localShear3 (F : Type) [Field F] : JetPolys3 F →ₐ[Polynomial F] JetPolys3 F :=
  MvPolynomial.aeval
    ![MvPolynomial.C Polynomial.X * MvPolynomial.X 1 -
      MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 2 +
      MvPolynomial.C (Polynomial.X ^ 3) * MvPolynomial.X 3 +
      MvPolynomial.C (Polynomial.X ^ 4) * MvPolynomial.X 0,
      MvPolynomial.X 1,
      MvPolynomial.X 2,
      MvPolynomial.X 3]

/-- Hasse derivative of order `r` in variable `0` (`Y`) on `JetPolys3 F`. -/
def hasseY3 (r : ℕ) : JetPolys3 F →ₗ[F] JetPolys3 F where
  toFun P := ∑ e ∈ P.support,
    if r ≤ e 0 then
      ((e 0).choose r : F) • MvPolynomial.monomial (e - Finsupp.single 0 r) (P.coeff e)
    else 0
  map_add' P Q := by
    classical
    let f (X0 : JetPolys3 F) (e : Fin 4 →₀ ℕ) : JetPolys3 F :=
      if r ≤ e 0 then ((e 0).choose r : F) • MvPolynomial.monomial (e - Finsupp.single 0 r) (X0.coeff e) else 0
    have h0 (X0 : JetPolys3 F) (e : Fin 4 →₀ ℕ) (he : e ∉ X0.support) : f X0 e = 0 := by
      simp [f, MvPolynomial.notMem_support_iff.mp he]
    change ∑ e ∈ (P + Q).support, f (P + Q) e = (∑ e ∈ P.support, f P e) + ∑ e ∈ Q.support, f Q e
    rw [Finset.sum_subset MvPolynomial.support_add (fun e _ hnot => h0 _ e hnot),
      Finset.sum_subset Finset.subset_union_left (fun e _ hnot => h0 _ e hnot),
      Finset.sum_subset Finset.subset_union_right (fun e _ hnot => h0 _ e hnot),
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro e _
    simp only [f]
    split_ifs <;> simp [MvPolynomial.coeff_add, map_add, smul_add]
  map_smul' c P := by
    classical
    let f (X0 : JetPolys3 F) (e : Fin 4 →₀ ℕ) : JetPolys3 F :=
      if r ≤ e 0 then ((e 0).choose r : F) • MvPolynomial.monomial (e - Finsupp.single 0 r) (X0.coeff e) else 0
    change ∑ e ∈ (c • P).support, f (c • P) e = c • ∑ e ∈ P.support, f P e
    rw [Finset.sum_subset MvPolynomial.support_smul (fun e _ hnot => by
          have h0 : (c • P).coeff e = 0 := MvPolynomial.notMem_support_iff.mp hnot
          simp only [f, h0, map_zero, smul_zero, ite_self]),
      Finset.smul_sum]
    apply Finset.sum_congr rfl; intro e _
    simp only [f]
    split_ifs
    · rw [MvPolynomial.coeff_smul, ← MvPolynomial.smul_monomial, smul_comm]
    · simp

lemma hasseY3_monomial (r : ℕ) (e : Fin 4 →₀ ℕ) (p : Polynomial F) :
    hasseY3 r (MvPolynomial.monomial e p) =
      if r ≤ e 0 then ((e 0).choose r : F) • MvPolynomial.monomial (e - Finsupp.single 0 r) p else 0 := by
  classical
  by_cases hp : p = 0
  · subst hp; simp [hasseY3]
  · change ∑ d ∈ (MvPolynomial.monomial e p).support, _ = _
    rw [MvPolynomial.support_monomial, if_neg hp, Finset.sum_singleton, MvPolynomial.coeff_monomial,
      if_pos rfl]

/-- Universal Hasse-Taylor expansion in `Y = X 0` for any 4-variable evaluation `![y + Δ, z, v, w]`. -/
theorem eval₂_add_hasseY3 {R : Type*} [CommRing R] [Algebra F R]
    (base : Polynomial F →+* R) (hbase : ∀ c : F, base (Polynomial.C c) = algebraMap F R c)
    (y Δ z v w : R) (B : ℕ) (P : JetPolys3 F) (hP : ∀ e ∈ P.support, e 0 ≤ B) :
    MvPolynomial.eval₂Hom base ![y + Δ, z, v, w] P =
      ∑ r ∈ Finset.range (B + 1),
        Δ ^ r * MvPolynomial.eval₂Hom base ![y, z, v, w] (hasseY3 r P) := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  have hterm (e : Fin 4 →₀ ℕ) (he : e ∈ P.support) :
      MvPolynomial.eval₂Hom base ![y + Δ, z, v, w] (MvPolynomial.monomial e (P.coeff e)) =
        ∑ r ∈ Finset.range (B + 1),
          Δ ^ r * MvPolynomial.eval₂Hom base ![y, z, v, w] (hasseY3 r (MvPolynomial.monomial e (P.coeff e))) := by
    have heB : e 0 ≤ B := hP e he
    have heval (y' : R) (d : Fin 4 →₀ ℕ) (p : Polynomial F) :
        MvPolynomial.eval₂Hom base ![y', z, v, w] (MvPolynomial.monomial d p) =
          base p * y' ^ d 0 * z ^ d 1 * v ^ d 2 * w ^ d 3 := by
      rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by intro j; simp),
        Fin.prod_univ_four]
      simp only [map_mul, map_pow, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [heval (y + Δ) e (P.coeff e), add_comm y Δ, add_pow, Finset.mul_sum, Finset.sum_mul,
      Finset.sum_mul, Finset.sum_mul]
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ heB))]
    · apply Finset.sum_congr rfl; intro r hr
      rw [Finset.mem_range] at hr
      have hre : r ≤ e 0 := by omega
      rw [hasseY3_monomial, if_pos hre]
      have hsmul : ((e 0).choose r : F) • MvPolynomial.monomial (e - Finsupp.single 0 r) (P.coeff e) =
          MvPolynomial.monomial (e - Finsupp.single 0 r) (Polynomial.C ((e 0).choose r : F) * P.coeff e) := by
        rw [MvPolynomial.smul_monomial, Polynomial.smul_eq_C_mul]
      rw [hsmul, heval y (e - Finsupp.single 0 r), map_mul, hbase]
      have h0 : (e - Finsupp.single (0 : Fin 4) r) 0 = e 0 - r := by simp
      have h1 : (e - Finsupp.single (0 : Fin 4) r) 1 = e 1 := by simp
      have h2 : (e - Finsupp.single (0 : Fin 4) r) 2 = e 2 := by simp
      have h3 : (e - Finsupp.single (0 : Fin 4) r) 3 = e 3 := by simp
      rw [h0, h1, h2, h3, map_natCast]
      ring
    · intro r _ hnot
      rw [Finset.mem_range] at hnot
      rw [hasseY3_monomial, if_neg (by omega), map_zero, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro r _
  rw [← Finset.mul_sum, ← map_sum, ← map_sum, ← P.as_sum]

/-- `r`-independent Order-3 shear matrix entry
`(-1)^{f₂ - e₂} * C(q - (e₁+e₂+e₃), h) * C(q - (e₁+e₂+e₃) - h, f₂ - e₂) * C(q - (e₁+e₂+e₃) - h - (f₂ - e₂), f₃ - e₃)`. -/
def shearCoeff3 (q e1 e2 e3 f2 f3 h : ℕ) : F :=
  if e2 ≤ f2 ∧ e3 ≤ f3 then
    (-1 : F) ^ (f2 - e2) *
      ((q - (e1 + e2 + e3)).choose h : F) *
      ((q - (e1 + e2 + e3) - h).choose (f2 - e2) : F) *
      ((q - (e1 + e2 + e3) - h - (f2 - e2)).choose (f3 - e3) : F)
  else 0

/-- Exact coefficient of `localShear3 F (hasseY3 r (X^a Y^{q-e1-e2-e3} Z^{e1} E^{e2} W^{e3}))` at `(f, d)`. -/
theorem coeff_localShear3_hasseY3_monomial (q e1 e2 e3 a r : ℕ) (hsum : e1 + e2 + e3 ≤ q)
    (f : Fin 4 →₀ ℕ) (d : ℕ) :
    ((localShear3 F (hasseY3 r (MvPolynomial.monomial (jetMon4 (q - (e1 + e2 + e3)) e1 e2 e3)
        (Polynomial.monomial a (1 : F))))).coeff f).coeff d =
      if f 0 + f 1 + f 2 + f 3 + r = q ∧
          d = a + (q - (e1 + e2 + e3) - r) + 3 * f 0 + (f 2 - e2) + 2 * (f 3 - e3) ∧
          e2 ≤ f 2 ∧ e3 ≤ f 3 then
        ((f 0 + r).choose r : F) * shearCoeff3 (F := F) q e1 e2 e3 (f 2) (f 3) (f 0 + r)
      else 0 := by
  classical
  set s := e1 + e2 + e3
  by_cases hr : r ≤ q - s
  · have hr' : r ≤ jetMon4 (q - s) e1 e2 e3 0 := hr
    rw [hasseY3_monomial, if_pos hr', jetMon4_zero]
    set n := q - s - r
    have hsub_eq : jetMon4 (q - s) e1 e2 e3 - Finsupp.single (0 : Fin 4) r = jetMon4 n e1 e2 e3 := by
      ext j; fin_cases j <;> simp [jetMon4, n]
    have hsmul_shear (c : F) (Q : JetPolys3 F) : localShear3 F (c • Q) = c • localShear3 F Q :=
      map_smul ((localShear3 F).restrictScalars F) c Q
    rw [hsub_eq, hsmul_shear, MvPolynomial.coeff_smul, Polynomial.coeff_smul, smul_eq_mul]
    -- Multinomial expansion of `localShear3 F (monomial (jetMon4 n e1 e2 e3) (X^a))`
    have hexp : localShear3 F (MvPolynomial.monomial (jetMon4 n e1 e2 e3) (Polynomial.monomial a (1 : F))) =
        ∑ m ∈ Finset.range (n + 1),
          ∑ k2 ∈ Finset.range (n - m + 1),
            ∑ k3 ∈ Finset.range (n - m - k2 + 1),
              ((-1 : F) ^ k2 * (n.choose m : F) * ((n - m).choose k2 : F) * ((n - m - k2).choose k3 : F)) •
                MvPolynomial.monomial (jetMon4 m (n - m - k2 - k3 + e1) (k2 + e2) (k3 + e3))
                  (Polynomial.monomial (a + n + 3 * m + k2 + 2 * k3) (1 : F)) := by
      have hX0 : localShear3 F (MvPolynomial.X 0) =
          MvPolynomial.C Polynomial.X * MvPolynomial.X 1 -
          MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 2 +
          MvPolynomial.C (Polynomial.X ^ 3) * MvPolynomial.X 3 +
          MvPolynomial.C (Polynomial.X ^ 4) * MvPolynomial.X 0 := by
        simp [localShear3]
      have hX1 : localShear3 F (MvPolynomial.X 1) = MvPolynomial.X 1 := by simp [localShear3]
      have hX2 : localShear3 F (MvPolynomial.X 2) = MvPolynomial.X 2 := by simp [localShear3]
      have hX3 : localShear3 F (MvPolynomial.X 3) = MvPolynomial.X 3 := by simp [localShear3]
      have hC : localShear3 F (MvPolynomial.C (Polynomial.monomial a (1 : F))) =
          MvPolynomial.C (Polynomial.monomial a (1 : F)) := by simp [localShear3]
      rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by intro j; simp),
        Fin.prod_univ_four]
      simp only [jetMon4_zero, jetMon4_one, jetMon4_two, jetMon4_three, map_mul, map_pow]
      rw [hC, hX0, hX1, hX2, hX3]
      -- Step 1: peel `X^4 * X 0`
      have hbin1 : (MvPolynomial.C Polynomial.X * MvPolynomial.X 1 -
            MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 2 +
            MvPolynomial.C (Polynomial.X ^ 3) * MvPolynomial.X 3 +
            MvPolynomial.C (Polynomial.X ^ 4) * MvPolynomial.X 0) ^ n =
          ∑ m ∈ Finset.range (n + 1),
            ((MvPolynomial.C (Polynomial.X ^ 4) * MvPolynomial.X 0) ^ m *
              ((MvPolynomial.C Polynomial.X * MvPolynomial.X 1 +
                MvPolynomial.C (Polynomial.X ^ 3) * MvPolynomial.X 3) -
                MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 2) ^ (n - m) *
                (n.choose m : JetPolys3 F)) := by
        have hre : (MvPolynomial.C Polynomial.X * MvPolynomial.X 1 -
            MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 2 +
            MvPolynomial.C (Polynomial.X ^ 3) * MvPolynomial.X 3 +
            MvPolynomial.C (Polynomial.X ^ 4) * MvPolynomial.X 0 : JetPolys3 F) =
            MvPolynomial.C (Polynomial.X ^ 4) * MvPolynomial.X 0 +
            ((MvPolynomial.C Polynomial.X * MvPolynomial.X 1 +
              MvPolynomial.C (Polynomial.X ^ 3) * MvPolynomial.X 3) -
              MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 2) := by ring
        rw [hre, add_pow]
      rw [hbin1, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro m hm
      rw [Finset.mem_range] at hm
      -- Step 2: peel `-X^2 * X 2`
      have hbin2 : ((MvPolynomial.C Polynomial.X * MvPolynomial.X 1 +
            MvPolynomial.C (Polynomial.X ^ 3) * MvPolynomial.X 3) -
            MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 2) ^ (n - m) =
          ∑ k2 ∈ Finset.range (n - m + 1),
            ((-MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 2) ^ k2 *
              (MvPolynomial.C (Polynomial.X ^ 3) * MvPolynomial.X 3 +
                MvPolynomial.C Polynomial.X * MvPolynomial.X 1) ^ (n - m - k2) *
                ((n - m).choose k2 : JetPolys3 F)) := by
        have hre2 : ((MvPolynomial.C Polynomial.X * MvPolynomial.X 1 +
            MvPolynomial.C (Polynomial.X ^ 3) * MvPolynomial.X 3) -
            MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 2 : JetPolys3 F) =
            (-MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 2) +
            (MvPolynomial.C (Polynomial.X ^ 3) * MvPolynomial.X 3 +
              MvPolynomial.C Polynomial.X * MvPolynomial.X 1) := by ring
        rw [hre2, add_pow]
      rw [hbin2]
      simp only [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro k2 hk2
      rw [Finset.mem_range] at hk2
      -- Step 3: peel `X^3 * X 3`
      have hbin3 : (MvPolynomial.C (Polynomial.X ^ 3) * MvPolynomial.X 3 +
            MvPolynomial.C Polynomial.X * MvPolynomial.X 1) ^ (n - m - k2) =
          ∑ k3 ∈ Finset.range (n - m - k2 + 1),
            ((MvPolynomial.C (Polynomial.X ^ 3) * MvPolynomial.X 3) ^ k3 *
              (MvPolynomial.C Polynomial.X * MvPolynomial.X 1) ^ (n - m - k2 - k3) *
                ((n - m - k2).choose k3 : JetPolys3 F)) := add_pow _ _ _
      rw [hbin3]
      simp only [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro k3 hk3
      rw [Finset.mem_range] at hk3
      rw [MvPolynomial.smul_monomial, Polynomial.smul_monomial, smul_eq_mul, mul_one,
        MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_four]
      simp only [jetMon4_zero, jetMon4_one, jetMon4_two, jetMon4_three]
      have hneg : (-MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 2 : JetPolys3 F) ^ k2 =
          MvPolynomial.C (Polynomial.C ((-1 : F) ^ k2)) * MvPolynomial.C (Polynomial.X ^ (2 * k2)) *
            MvPolynomial.X 2 ^ k2 := by
        have hbase : (-MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 2 : JetPolys3 F) =
            MvPolynomial.C (Polynomial.C (-1 : F)) * MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 2 := by
          rw [Polynomial.C_neg, Polynomial.C_1, map_neg, map_one]; ring
        rw [hbase, mul_pow, mul_pow, ← map_pow MvPolynomial.C, ← map_pow Polynomial.C,
          ← map_pow MvPolynomial.C, ← pow_mul]
      have hX4 : (MvPolynomial.C (Polynomial.X ^ 4) * MvPolynomial.X 0 : JetPolys3 F) ^ m =
          MvPolynomial.C (Polynomial.X ^ (4 * m)) * MvPolynomial.X 0 ^ m := by
        rw [mul_pow, ← map_pow MvPolynomial.C, ← pow_mul]
      have hX3p : (MvPolynomial.C (Polynomial.X ^ 3) * MvPolynomial.X 3 : JetPolys3 F) ^ k3 =
          MvPolynomial.C (Polynomial.X ^ (3 * k3)) * MvPolynomial.X 3 ^ k3 := by
        rw [mul_pow, ← map_pow MvPolynomial.C, ← pow_mul]
      have hX1p : (MvPolynomial.C Polynomial.X * MvPolynomial.X 1 : JetPolys3 F) ^ (n - m - k2 - k3) =
          MvPolynomial.C (Polynomial.X ^ (n - m - k2 - k3)) * MvPolynomial.X 1 ^ (n - m - k2 - k3) := by
        rw [mul_pow, ← map_pow MvPolynomial.C]
      have hnat1 : (n.choose m : JetPolys3 F) = MvPolynomial.C (Polynomial.C (n.choose m : F)) := by simp
      have hnat2 : ((n - m).choose k2 : JetPolys3 F) = MvPolynomial.C (Polynomial.C ((n - m).choose k2 : F)) := by simp
      have hnat3 : ((n - m - k2).choose k3 : JetPolys3 F) = MvPolynomial.C (Polynomial.C ((n - m - k2).choose k3 : F)) := by simp
      rw [hneg, hX4, hX3p, hX1p, hnat1, hnat2, hnat3]
      have hCprod :
          (MvPolynomial.C (Polynomial.monomial a (1 : F)) : JetPolys3 F) *
            MvPolynomial.C (Polynomial.X ^ (4 * m)) *
            MvPolynomial.C (Polynomial.C ((-1 : F) ^ k2)) *
            MvPolynomial.C (Polynomial.X ^ (2 * k2)) *
            MvPolynomial.C (Polynomial.X ^ (3 * k3)) *
            MvPolynomial.C (Polynomial.X ^ (n - m - k2 - k3)) *
            MvPolynomial.C (Polynomial.C ((n - m - k2).choose k3 : F)) *
            MvPolynomial.C (Polynomial.C ((n - m).choose k2 : F)) *
            MvPolynomial.C (Polynomial.C (n.choose m : F)) =
          (MvPolynomial.C (Polynomial.monomial (a + n + 3 * m + k2 + 2 * k3)
            ((-1 : F) ^ k2 * (n.choose m : F) * ((n - m).choose k2 : F) * ((n - m - k2).choose k3 : F))) :
            JetPolys3 F) := by
        simp only [← map_mul MvPolynomial.C]
        apply congrArg MvPolynomial.C
        rw [Polynomial.monomial_one_right_eq_X_pow, ← Polynomial.C_mul_X_pow_eq_monomial]
        have hpowX : (Polynomial.X : Polynomial F) ^ a * Polynomial.X ^ (4 * m) *
            Polynomial.X ^ (2 * k2) * Polynomial.X ^ (3 * k3) * Polynomial.X ^ (n - m - k2 - k3) =
            Polynomial.X ^ (a + n + 3 * m + k2 + 2 * k3) := by
          simp only [← pow_add]; congr 1; omega
        rw [← hpowX, map_mul, map_mul, map_mul]; ring
      have hZpow : (MvPolynomial.X 1 : JetPolys3 F) ^ (n - m - k2 - k3) * MvPolynomial.X 1 ^ e1 =
          (MvPolynomial.X 1 : JetPolys3 F) ^ (n - m - k2 - k3 + e1) := (pow_add _ _ _).symm
      have hEpow : (MvPolynomial.X 2 : JetPolys3 F) ^ k2 * MvPolynomial.X 2 ^ e2 =
          (MvPolynomial.X 2 : JetPolys3 F) ^ (k2 + e2) := (pow_add _ _ _).symm
      have hWpow : (MvPolynomial.X 3 : JetPolys3 F) ^ k3 * MvPolynomial.X 3 ^ e3 =
          (MvPolynomial.X 3 : JetPolys3 F) ^ (k3 + e3) := (pow_add _ _ _).symm
      rw [← hCprod, ← hZpow, ← hEpow, ← hWpow]; ring
    rw [hexp, MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
    by_cases hcond : f 0 + f 1 + f 2 + f 3 + r = q ∧
        d = a + (q - s - r) + 3 * f 0 + (f 2 - e2) + 2 * (f 3 - e3) ∧
        e2 ≤ f 2 ∧ e3 ≤ f 3
    · rw [if_pos hcond]
      by_cases hbound : f 0 ≤ n ∧ f 2 - e2 ≤ n - f 0 ∧ f 3 - e3 ≤ n - f 0 - (f 2 - e2)
      · rw [Finset.sum_eq_single (f 0)]
        · rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff, Finset.sum_eq_single (f 2 - e2)]
          · rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff, Finset.sum_eq_single (f 3 - e3)]
            · have hje : jetMon4 (f 0) (n - f 0 - (f 2 - e2) - (f 3 - e3) + e1)
                  ((f 2 - e2) + e2) ((f 3 - e3) + e3) = f := by
                ext j; fin_cases j <;> simp [jetMon4] <;> omega
              rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, if_pos hje,
                Polynomial.coeff_smul, Polynomial.coeff_monomial, Finsupp.single_apply,
                if_pos (by omega), smul_eq_mul, mul_one]
              unfold shearCoeff3
              rw [if_pos ⟨hcond.2.2.1, hcond.2.2.2⟩]
              have hchoose_nat : (q - s).choose r * (q - s - r).choose (f 0) =
                  (q - s).choose (f 0 + r) * (f 0 + r).choose r := by
                have h1 := Nat.choose_mul (n := q - s) (k := f 0 + r) (s := r) (by omega)
                have h2 : f 0 + r - r = f 0 := by omega
                rw [h2] at h1; exact h1.symm
              have hchooseF : ((q - s).choose r : F) * ((q - s - r).choose (f 0) : F) =
                  ((q - s).choose (f 0 + r) : F) * ((f 0 + r).choose r : F) := by
                have h := congrArg (Nat.cast (R := F)) hchoose_nat
                push_cast at h; exact h
              have hsub2 : n - f 0 = q - s - (f 0 + r) := by omega
              rw [hsub2]
              linear_combination
                (-1 : F) ^ (f 2 - e2) * ((q - s - (f 0 + r)).choose (f 2 - e2) : F) *
                  ((q - s - (f 0 + r) - (f 2 - e2)).choose (f 3 - e3) : F) * hchooseF
            · intro k3 _ hk3ne
              have hne : jetMon4 (f 0) (n - f 0 - (f 2 - e2) - k3 + e1) ((f 2 - e2) + e2) (k3 + e3) ≠ f := by
                intro h; have := congrArg (fun g : Fin 4 →₀ ℕ => g 3) h
                simp only [jetMon4_three] at this; omega
              simp [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, hne]
            · intro h'; exact (h' (Finset.mem_range.mpr (by omega))).elim
          · intro k2 _ hk2ne
            rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
            apply Finset.sum_eq_zero; intro k3 _
            have hne : jetMon4 (f 0) (n - f 0 - k2 - k3 + e1) (k2 + e2) (k3 + e3) ≠ f := by
              intro h; have := congrArg (fun g : Fin 4 →₀ ℕ => g 2) h
              simp only [jetMon4_two] at this; omega
            simp [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, hne]
          · intro h'; exact (h' (Finset.mem_range.mpr (by omega))).elim
        · intro m _ hmne
          rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
          apply Finset.sum_eq_zero; intro k2 _
          rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
          apply Finset.sum_eq_zero; intro k3 _
          have hne : jetMon4 m (n - m - k2 - k3 + e1) (k2 + e2) (k3 + e3) ≠ f := by
            intro h; have := congrArg (fun g : Fin 4 →₀ ℕ => g 0) h
            simp only [jetMon4_zero] at this; exact hmne this
          simp [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, hne]
        · intro h'; exact (h' (Finset.mem_range.mpr (by omega))).elim
      · -- Out of binomial range: both sides vanish
        have hLHS0 : ∑ m ∈ Finset.range (n + 1),
            ((∑ k2 ∈ Finset.range (n - m + 1),
              ∑ k3 ∈ Finset.range (n - m - k2 + 1),
                ((-1 : F) ^ k2 * (n.choose m : F) * ((n - m).choose k2 : F) * ((n - m - k2).choose k3 : F)) •
                  MvPolynomial.monomial (jetMon4 m (n - m - k2 - k3 + e1) (k2 + e2) (k3 + e3))
                    (Polynomial.monomial (a + n + 3 * m + k2 + 2 * k3) (1 : F))).coeff f).coeff d = 0 := by
          apply Finset.sum_eq_zero; intro m hm; rw [Finset.mem_range] at hm
          rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
          apply Finset.sum_eq_zero; intro k2 hk2; rw [Finset.mem_range] at hk2
          rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
          apply Finset.sum_eq_zero; intro k3 hk3; rw [Finset.mem_range] at hk3
          have hne : jetMon4 m (n - m - k2 - k3 + e1) (k2 + e2) (k3 + e3) ≠ f := by
            intro h
            have h0 := congrArg (fun g : Fin 4 →₀ ℕ => g 0) h
            have h2 := congrArg (fun g : Fin 4 →₀ ℕ => g 2) h
            have h3 := congrArg (fun g : Fin 4 →₀ ℕ => g 3) h
            simp only [jetMon4_zero, jetMon4_two, jetMon4_three] at h0 h2 h3
            omega
          simp [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, hne]
        rw [hLHS0, mul_zero]
        unfold shearCoeff3
        rw [if_pos ⟨hcond.2.2.1, hcond.2.2.2⟩]
        by_cases h1 : f 0 ≤ n
        · by_cases h2 : f 2 - e2 ≤ n - f 0
          · have h3 : q - s - (f 0 + r) - (f 2 - e2) < f 3 - e3 := by omega
            rw [Nat.choose_eq_zero_of_lt h3]; simp
          · have h2' : q - s - (f 0 + r) < f 2 - e2 := by omega
            rw [Nat.choose_eq_zero_of_lt h2']; simp
        · have h1' : q - s < f 0 + r := by omega
          rw [Nat.choose_eq_zero_of_lt h1']; simp
    · rw [if_neg hcond]
      have hLHS0 : ∑ m ∈ Finset.range (n + 1),
          ((∑ k2 ∈ Finset.range (n - m + 1),
            ∑ k3 ∈ Finset.range (n - m - k2 + 1),
              ((-1 : F) ^ k2 * (n.choose m : F) * ((n - m).choose k2 : F) * ((n - m - k2).choose k3 : F)) •
                MvPolynomial.monomial (jetMon4 m (n - m - k2 - k3 + e1) (k2 + e2) (k3 + e3))
                  (Polynomial.monomial (a + n + 3 * m + k2 + 2 * k3) (1 : F))).coeff f).coeff d = 0 := by
        apply Finset.sum_eq_zero; intro m hm; rw [Finset.mem_range] at hm
        rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
        apply Finset.sum_eq_zero; intro k2 hk2; rw [Finset.mem_range] at hk2
        rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
        apply Finset.sum_eq_zero; intro k3 hk3; rw [Finset.mem_range] at hk3
        by_cases hje : jetMon4 m (n - m - k2 - k3 + e1) (k2 + e2) (k3 + e3) = f
        · have h0 := congrArg (fun g : Fin 4 →₀ ℕ => g 0) hje
          have h1 := congrArg (fun g : Fin 4 →₀ ℕ => g 1) hje
          have h2 := congrArg (fun g : Fin 4 →₀ ℕ => g 2) hje
          have h3 := congrArg (fun g : Fin 4 →₀ ℕ => g 3) hje
          simp only [jetMon4_zero, jetMon4_one, jetMon4_two, jetMon4_three] at h0 h1 h2 h3
          have hdne : a + n + 3 * m + k2 + 2 * k3 ≠ d := by
            intro hd; apply hcond; exact ⟨by omega, by omega, by omega, by omega⟩
          simp [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, hje, Polynomial.coeff_smul,
            Polynomial.coeff_monomial, Finsupp.single_apply, hdne]
        · simp [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, hje]
      rw [hLHS0, mul_zero]
  · have hr' : ¬ r ≤ jetMon4 (q - s) e1 e2 e3 0 := hr
    rw [hasseY3_monomial, if_neg hr', map_zero]
    simp only [MvPolynomial.coeff_zero, Pi.zero_apply, Polynomial.coeff_zero]
    split_ifs with hcond
    · unfold shearCoeff3
      rw [if_pos ⟨hcond.2.2.1, hcond.2.2.2⟩]
      rw [Nat.choose_eq_zero_of_lt (by omega : q - s < f 0 + r)]; simp
    · rfl

/-- In Order-3 block `(q, k)` (`k < J + L`), there exist `uCount3 J C D L g q k` linearly independent
centered `JetPolys3 F` vectors supported on `(jetMon4 (q - e1 - e2 - e3) e1 e2 e3, k + v - J)`
whose sheared Hasse-`Y` partials vanish modulo `X^L` through order `g`. -/
theorem exists_block_centered_kernel3 (J C D L g q k : ℕ) :
    let cols := colsFinset3 J C D L q k
    ∃ v : Fin (uCount3 J C D L g q k) → (cols → F),
      LinearIndependent F v ∧
      ∀ idx : Fin (uCount3 J C D L g q k), ∀ r ≤ g,
        localTrunc3 F L (localShear3 F (hasseY3 r
          (∑ e : cols, v idx e •
            MvPolynomial.monomial (jetMon4 (q - (e.1.1 + e.1.2.1 + e.1.2.2)) e.1.1 e.1.2.1 e.1.2.2)
              (Polynomial.monomial (k + (e.1.1 + 2 * e.1.2.1 + 3 * e.1.2.2) - J) (1 : F))))) = 0 := by
  classical
  set cols := colsFinset3 J C D L q k
  set rows := rowsFinset3 J L g q k
  let Φ : (cols → F) →ₗ[F] (rows → F) :=
    { toFun := fun c p =>
        ∑ e : cols, c e * shearCoeff3 (F := F) q e.1.1 e.1.2.1 e.1.2.2 p.1.1 p.1.2.1 p.1.2.2
      map_add' := fun c1 c2 => by funext p; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun s c => by funext p; simp [mul_assoc, Finset.mul_sum] }
  have hker_dim : uCount3 J C D L g q k ≤ Module.finrank F (LinearMap.ker Φ) := by
    have hnull := Φ.finrank_range_add_finrank_ker
    rw [Module.finrank_pi, Fintype.card_coe] at hnull
    have hrg : Module.finrank F (LinearMap.range Φ) ≤ rows.card := by
      refine (LinearMap.range Φ).finrank_le.trans ?_
      rw [Module.finrank_pi, Fintype.card_coe]
    change cols.card - rows.card ≤ Module.finrank F (LinearMap.ker Φ)
    omega
  let b := Module.finBasis F (LinearMap.ker Φ)
  let emb : Fin (uCount3 J C D L g q k) → Fin (Module.finrank F (LinearMap.ker Φ)) :=
    Fin.castLE hker_dim
  let v : Fin (uCount3 J C D L g q k) → (cols → F) := fun idx => (b (emb idx)).1
  refine ⟨v, ?_, ?_⟩
  · have hli1 : LinearIndependent F (fun idx : Fin (uCount3 J C D L g q k) => b (emb idx)) :=
      b.linearIndependent.comp emb (Fin.castLE_injective hker_dim)
    exact hli1.map' (LinearMap.ker Φ).subtype (Submodule.ker_subtype _)
  · intro idx r hrg
    have hmem : v idx ∈ LinearMap.ker Φ := (b (emb idx)).2
    have hΦ0 : ∀ p : rows,
        ∑ e : cols, v idx e * shearCoeff3 (F := F) q e.1.1 e.1.2.1 e.1.2.2 p.1.1 p.1.2.1 p.1.2.2 = 0 :=
      fun p => congrFun (LinearMap.mem_ker.mp hmem) p
    apply MvPolynomial.ext; intro f; apply Polynomial.ext; intro d
    rw [coeff_localTrunc3]
    simp only [MvPolynomial.coeff_zero, Pi.zero_apply, Polynomial.coeff_zero]
    split_ifs with hdL
    · let shearL : JetPolys3 F →ₗ[F] JetPolys3 F := ((localShear3 F).restrictScalars F).toLinearMap
      change ((shearL (hasseY3 r (∑ e : cols, _))).coeff f).coeff d = 0
      rw [map_sum, map_sum, MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
      by_cases hact : f 0 + f 1 + f 2 + f 3 + r = q ∧
          d + J + 4 * r = q + k + f 2 + 2 * f 3 + 3 * (f 0 + r)
      · have hrow : (f 2, f 3, f 0 + r) ∈ rows := by
          simp only [rows, rowsFinset3, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          refine ⟨⟨by omega, by omega, by omega⟩, by omega, by omega⟩
        have hterm (e : cols) :
            ((shearL (hasseY3 r (v idx e •
              MvPolynomial.monomial (jetMon4 (q - (e.1.1 + e.1.2.1 + e.1.2.2)) e.1.1 e.1.2.1 e.1.2.2)
                (Polynomial.monomial (k + (e.1.1 + 2 * e.1.2.1 + 3 * e.1.2.2) - J) (1 : F))))).coeff f).coeff d =
            ((f 0 + r).choose r : F) *
              (v idx e * shearCoeff3 (F := F) q e.1.1 e.1.2.1 e.1.2.2 (f 2) (f 3) (f 0 + r)) := by
          have he := e.2
          simp only [cols, colsFinset3, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at he
          rw [map_smul, map_smul, MvPolynomial.coeff_smul, Polynomial.coeff_smul, smul_eq_mul]
          change v idx e * ((localShear3 F (hasseY3 r _)).coeff f).coeff d = _
          rw [coeff_localShear3_hasseY3_monomial q e.1.1 e.1.2.1 e.1.2.2
            (k + (e.1.1 + 2 * e.1.2.1 + 3 * e.1.2.2) - J) r he.2.1 f d]
          by_cases hrj : r ≤ q - (e.1.1 + e.1.2.1 + e.1.2.2)
          · by_cases h23 : e.1.2.1 ≤ f 2 ∧ e.1.2.2 ≤ f 3
            · rw [if_pos ⟨hact.1, by omega, h23.1, h23.2⟩]; ring
            · rw [if_neg (fun h => h23 ⟨h.2.2.1, h.2.2.2⟩), mul_zero]
              simp only [shearCoeff3, if_neg h23, mul_zero]
          · have hsc0 : shearCoeff3 (F := F) q e.1.1 e.1.2.1 e.1.2.2 (f 2) (f 3) (f 0 + r) = 0 := by
              simp only [shearCoeff3]
              split_ifs
              · rw [Nat.choose_eq_zero_of_lt (by omega : q - (e.1.1 + e.1.2.1 + e.1.2.2) < f 0 + r)]; simp
              · rfl
            rw [hsc0, mul_zero, mul_zero, mul_zero, ite_self, mul_zero]
        simp_rw [hterm, ← Finset.mul_sum]
        rw [hΦ0 ⟨(f 2, f 3, f 0 + r), hrow⟩, mul_zero]
      · apply Finset.sum_eq_zero; intro e _
        have he := e.2
        simp only [cols, colsFinset3, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at he
        rw [map_smul, map_smul, MvPolynomial.coeff_smul, Polynomial.coeff_smul, smul_eq_mul]
        change v idx e * ((localShear3 F (hasseY3 r _)).coeff f).coeff d = 0
        rw [coeff_localShear3_hasseY3_monomial q e.1.1 e.1.2.1 e.1.2.2
          (k + (e.1.1 + 2 * e.1.2.1 + 3 * e.1.2.2) - J) r he.2.1 f d]
        by_cases hrj : r ≤ q - (e.1.1 + e.1.2.1 + e.1.2.2)
        · rw [if_neg (fun hc => hact ⟨hc.1, by omega⟩), mul_zero]
        · have hsc0 : shearCoeff3 (F := F) q e.1.1 e.1.2.1 e.1.2.2 (f 2) (f 3) (f 0 + r) = 0 := by
            simp only [shearCoeff3]
            split_ifs
            · rw [Nat.choose_eq_zero_of_lt (by omega : q - (e.1.1 + e.1.2.1 + e.1.2.2) < f 0 + r)]; simp
            · rfl
          rw [hsc0, mul_zero, ite_self, mul_zero]
    · rfl

end LocalHasseY3

/-! ### 3. `SingleSeedSlice3`, `SimplePoleKer3`, and `shearToFwd3` Bridge -/

section SimplePoleKer3Sec

variable {F : Type} [Field F]

lemma coeff_sourceHasse3Ring {R : Type} [CommRing R] (i : Fin 2) (r : ℕ) (P : TrueSource3 R)
    (e : Fin 4 →₀ ℕ) (a : ℕ) :
    ((sourceHasse3Ring i r P).coeff e).coeff a = seedHasse i r ((P.coeff e).coeff a) := by
  apply MvPolynomial.ext; intro u
  change sourceCoeff3 (sourceHasse3Ring i r P) e a u = (seedHasse i r ((P.coeff e).coeff a)).coeff u
  rw [sourceCoeff3_sourceHasse3Ring, coeff_seedHasse]; rfl

lemma seedHasse_X_pow {R : Type} [CommRing R] (i : Fin 2) (r p : ℕ) :
    seedHasse (R := R) i r (MvPolynomial.X i ^ p) =
      if r ≤ p then (p.choose r : R) • (MvPolynomial.X i ^ (p - r) : Seed R) else 0 := by
  apply MvPolynomial.ext; intro v
  rw [coeff_seedHasse, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
  by_cases hrp : r ≤ p
  · rw [if_pos hrp, MvPolynomial.coeff_smul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, smul_eq_mul]
    by_cases h : Finsupp.single i p = v + Finsupp.single i r
    · have h' : Finsupp.single i (p - r) = v := by
        ext j; have hj := congrArg (fun f : Exponent => f j) h
        simp only [Finsupp.single_apply, Finsupp.add_apply] at hj ⊢
        split_ifs at hj ⊢ <;> omega
      have hvi : v i + r = p := by
        have := congrArg (fun f : Exponent => f i) h
        simpa using this.symm
      rw [if_pos h, if_pos h', hvi]
    · have h' : Finsupp.single i (p - r) ≠ v := by
        intro heq; apply h
        ext j; have hj := congrArg (fun f : Exponent => f j) heq
        simp only [Finsupp.single_apply, Finsupp.add_apply] at hj ⊢
        split_ifs at hj ⊢ <;> omega
      rw [if_neg h, if_neg h', mul_zero, mul_zero]
  · rw [if_neg hrp]
    have hne : Finsupp.single i p ≠ v + Finsupp.single i r := by
      intro h
      have := congrArg (fun f : Exponent => f i) h
      simp at this; omega
    rw [if_neg hne, mul_zero, MvPolynomial.coeff_zero]; rfl

/-- Local single-variable slice of `TrueSource3 F` with `QuadBox Bcap J C D`, `X`-degree `< L`,
`z_i`-degree `≤ A`, and `z_{other}`-degree `= 0`. -/
def SingleSeedSlice3 (F : Type) [Field F] (i : Fin 2) (A L Bcap J C D : ℕ) :
    Submodule F (TrueSource3 F) where
  carrier := {P | ∀ e a s, sourceCoeff3 P e a s ≠ 0 →
    QuadBox Bcap J C D e ∧ a < L ∧ s i ≤ A ∧ s (otherBlock i) = 0}
  zero_mem' := by intro _ _ _ h; exact (h (by simp [sourceCoeff3])).elim
  add_mem' := fun {P Q} hP hQ e a s hne => by
    by_contra hnot; apply hne
    have h1 : sourceCoeff3 P e a s = 0 := by by_contra h; exact hnot (hP e a s h)
    have h2 : sourceCoeff3 Q e a s = 0 := by by_contra h; exact hnot (hQ e a s h)
    simp only [sourceCoeff3, MvPolynomial.coeff_add, Polynomial.coeff_add] at h1 h2 ⊢
    rw [h1, h2, add_zero]
  smul_mem' := fun c {P} hP e a s hne => by
    by_contra hnot; apply hne
    have h1 : sourceCoeff3 P e a s = 0 := by by_contra h; exact hnot (hP e a s h)
    simp only [sourceCoeff3, MvPolynomial.coeff_smul, Polynomial.coeff_smul, smul_eq_mul] at h1 ⊢
    rw [h1, mul_zero]

set_option maxSynthPendingDepth 16 in
theorem singleSeedSlice3_finite_and_finrank (F : Type) [Field F] (i : Fin 2) (A L Bcap J C D : ℕ) :
    Module.Finite F (SingleSeedSlice3 F i A L Bcap J C D) ∧
      Module.finrank F (SingleSeedSlice3 F i A L Bcap J C D) =
        (A + 1) * L * quadCard Bcap J C D := by
  classical
  have hoth_ne : otherBlock i ≠ i := by fin_cases i <;> decide
  have hfin2_cases : ∀ j : Fin 2, j ≠ i → j = otherBlock i := by
    intro j hj; fin_cases i <;> fin_cases j <;> simp_all [otherBlock]
  let idx := (quadBoxFinset Bcap J C D) ×ˢ ((Finset.range L) ×ˢ (Finset.range (A + 1)))
  let basisFun : idx → SingleSeedSlice3 F i A L Bcap J C D := fun x =>
    ⟨MvPolynomial.monomial x.1.1 (Polynomial.monomial x.1.2.1 (MvPolynomial.monomial (Finsupp.single i x.1.2.2) (1 : F))),
      fun e a s hne => by
        have hx := x.2
        simp only [idx, Finset.mem_product, mem_quadBoxFinset_iff, Finset.mem_range] at hx
        simp only [sourceCoeff3, MvPolynomial.coeff_monomial] at hne
        split_ifs at hne with h1
        · subst h1
          rw [Polynomial.coeff_monomial, Finsupp.single_apply] at hne
          split_ifs at hne with h2
          · subst h2
            rw [MvPolynomial.coeff_monomial] at hne
            split_ifs at hne with h3
            · subst h3
              refine ⟨hx.1, hx.2.1, by simp; omega, Finsupp.single_eq_of_ne hoth_ne⟩
            · exact (hne rfl).elim
          · simp at hne
        · simp at hne⟩
  have hli : LinearIndependent F basisFun := by
    rw [Fintype.linearIndependent_iff]
    intro c hc x
    have hval := congrArg (fun P : SingleSeedSlice3 F i A L Bcap J C D =>
      sourceCoeff3 P.1 x.1.1 x.1.2.1 (Finsupp.single i x.1.2.2)) hc
    simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero, sourceCoeff3,
      MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, Polynomial.finsetSum_coeff,
      Polynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_zero, Polynomial.coeff_zero] at hval
    rw [Finset.sum_eq_single x] at hval
    · simpa [basisFun] using hval
    · intro y _ hyx
      by_cases h1 : y.1.1 = x.1.1
      · by_cases h2 : y.1.2.1 = x.1.2.1
        · have h3 : Finsupp.single i y.1.2.2 ≠ Finsupp.single i x.1.2.2 := by
            intro h
            have h3' := congrArg (fun f : Exponent => f i) h
            simp only [Finsupp.single_eq_same] at h3'
            exact hyx (Subtype.ext (Prod.ext h1 (Prod.ext h2 h3')))
          simp [basisFun, h1, h2, h3]
        · simp [basisFun, h1, h2]
      · simp [basisFun, h1]
    · intro h'; exact (h' (Finset.mem_univ _)).elim
  have hsp : Submodule.span F (Set.range basisFun) = ⊤ := by
    rw [eq_top_iff]; intro P _
    have hPsum : P = ∑ e ∈ P.1.support, ∑ a ∈ (P.1.coeff e).support, ∑ s ∈ ((P.1.coeff e).coeff a).support,
        if h : (e, a, s i) ∈ idx then (sourceCoeff3 P.1 e a s) • basisFun ⟨(e, a, s i), h⟩ else 0 := by
      apply Subtype.ext
      apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a; apply MvPolynomial.ext; intro s
      change sourceCoeff3 P.1 e a s = _
      simp only [Submodule.coe_sum]
      rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
      by_cases hnz : sourceCoeff3 P.1 e a s ≠ 0
      · have hcond := P.2 e a s hnz
        have he : e ∈ P.1.support := MvPolynomial.mem_support_iff.mpr fun h => hnz (by simp [sourceCoeff3, h])
        have ha : a ∈ (P.1.coeff e).support := Polynomial.mem_support_iff.mpr fun h => hnz (by simp [sourceCoeff3, h])
        have hs : s ∈ ((P.1.coeff e).coeff a).support := MvPolynomial.mem_support_iff.mpr hnz
        have hs_eq : Finsupp.single i (s i) = s := by
          ext j; by_cases hji : j = i
          · rw [hji, Finsupp.single_eq_same]
          · rw [hfin2_cases j hji, Finsupp.single_eq_of_ne hoth_ne, hcond.2.2.2]
        have hmem : (e, a, s i) ∈ idx := by
          simp only [idx, Finset.mem_product, mem_quadBoxFinset_iff, Finset.mem_range]
          exact ⟨hcond.1, hcond.2.1, by omega⟩
        rw [Finset.sum_eq_single e]
        · rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum,
            Finset.sum_eq_single a]
          · rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum,
              Finset.sum_eq_single s]
            · rw [dif_pos hmem]; simp [basisFun, hs_eq, sourceCoeff3]
            · intro s' hs' hsne
              split_ifs with hm
              · have hs'c := P.2 e a s' (MvPolynomial.mem_support_iff.mp hs')
                have hs'ne : Finsupp.single i (s' i) ≠ s := by
                  intro h; apply hsne
                  ext j; by_cases hji : j = i
                  · rw [hji]; simpa using congrArg (fun f : Exponent => f i) h
                  · rw [hfin2_cases j hji, hs'c.2.2.2, hcond.2.2.2]
                simp [basisFun, hs'ne]
              · simp
            · intro h'; exact (h' hs).elim
          · intro a' _ hane
            rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
            apply Finset.sum_eq_zero; intro s' _
            split_ifs <;> simp [basisFun, hane]
          · intro h'; exact (h' ha).elim
        · intro e' _ hene
          rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
          apply Finset.sum_eq_zero; intro a' _
          rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
          apply Finset.sum_eq_zero; intro s' _
          split_ifs <;> simp [basisFun, hene]
        · intro h'; exact (h' he).elim
      · push_neg at hnz; rw [hnz]
        symm; apply Finset.sum_eq_zero; intro e' _
        rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
        apply Finset.sum_eq_zero; intro a' _
        rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
        apply Finset.sum_eq_zero; intro s' hs'
        split_ifs with hm
        · by_cases he' : e' = e
          · subst he'
            by_cases ha' : a' = a
            · subst ha'
              have hs'c := P.2 e' a' s' (MvPolynomial.mem_support_iff.mp hs')
              have hs'eq : Finsupp.single i (s' i) = s' := by
                ext j; by_cases hji : j = i
                · rw [hji, Finsupp.single_eq_same]
                · rw [hfin2_cases j hji, Finsupp.single_eq_of_ne hoth_ne, hs'c.2.2.2]
              by_cases hss : s' = s
              · subst hss; simp [basisFun, hs'eq, hnz]
              · simp [basisFun, hs'eq, hss]
            · simp [basisFun, ha']
          · simp [basisFun, he']
        · simp
    rw [hPsum]
    refine Submodule.sum_mem _ fun e _ => Submodule.sum_mem _ fun a _ =>
      Submodule.sum_mem _ fun s _ => ?_
    split_ifs with hm
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨(e, a, s i), hm⟩, rfl⟩)
    · exact Submodule.zero_mem _
  refine ⟨Module.Finite.of_basis (Module.Basis.mk hli hsp.ge), ?_⟩
  have hfr := finrank_span_eq_card hli
  rw [hsp, finrank_top, Fintype.card_coe] at hfr
  rw [hfr]
  have hcard : (quadBoxFinset Bcap J C D).card = quadCard Bcap J C D :=
    (quadBoxFinset_moments Bcap J C D).1
  simp only [idx, Finset.card_product, Finset.card_range, hcard]
  ring

theorem finite_singleSeedSlice3 (F : Type) [Field F] (i : Fin 2) (A L Bcap J C D : ℕ) :
    Module.Finite F (SingleSeedSlice3 F i A L Bcap J C D) :=
  (singleSeedSlice3_finite_and_finrank F i A L Bcap J C D).1

theorem finrank_singleSeedSlice3 (F : Type) [Field F] (i : Fin 2) (A L Bcap J C D : ℕ) :
    Module.finrank F (SingleSeedSlice3 F i A L Bcap J C D) =
      (A + 1) * L * quadCard Bcap J C D :=
  (singleSeedSlice3_finite_and_finrank F i A L Bcap J C D).2

/-- The Order-3 simple-pole Hasse kernel inside `SingleSeedSlice3 F i A L Bcap J C D`. -/
def SimplePoleKer3 (F : Type) [Field F] (i : Fin 2) (A L Bcap J C D g : ℕ) (a b c' : F) :
    Submodule F (SingleSeedSlice3 F i A L Bcap J C D) where
  carrier := {P | ∀ r ≤ g,
    (MvPolynomial.C (Polynomial.X ^ L) : JetPolys3 (SeedFrac F)) ∣
      forward3Gen Polynomial.X (Polynomial.C (residue i a b c')) (sourceHasse3Ring i r P.1)}
  zero_mem' := fun r _ => by simp
  add_mem' := fun {P Q} hP hQ r hr => by
    change _ ∣ forward3Gen _ _ (sourceHasse3Ring i r (P.1 + Q.1))
    rw [map_add, map_add]
    exact dvd_add (hP r hr) (hQ r hr)
  smul_mem' := fun s {P} hP r hr => by
    change _ ∣ forward3Gen _ _ (sourceHasse3Ring i r (s • P.1))
    rw [map_smul, map_smul, Algebra.smul_def]
    exact dvd_mul_of_dvd_right (hP r hr) _

/-- Exact Order-3 change of jet variables sending
`(R, Z, E, W) ↦ (-Y₃, Y₀ + X Y₁, Y₁ + X Y₂, Y₂ + X Y₃)`. -/
def shearToFwd3 (R : Type*) [CommRing R] :
    MvPolynomial (Fin 4) (Polynomial R) →ₐ[Polynomial R] MvPolynomial (Fin 4) (Polynomial R) :=
  MvPolynomial.aeval
    ![-MvPolynomial.X 3,
      MvPolynomial.X 0 + MvPolynomial.C Polynomial.X * MvPolynomial.X 1,
      MvPolynomial.X 1 + MvPolynomial.C Polynomial.X * MvPolynomial.X 2,
      MvPolynomial.X 2 + MvPolynomial.C Polynomial.X * MvPolynomial.X 3]

lemma fwdX3_C_dvd_of_localTrunc3_zero {R : Type*} [CommRing R] (φ : F →+* R) (L : ℕ)
    (Q : JetPolys3 F) (hQ : localTrunc3 F L (localShear3 F Q) = 0) :
    (MvPolynomial.C (Polynomial.X ^ L) : MvPolynomial (Fin 4) (Polynomial R)) ∣
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Polynomial.mapRingHom φ))
        ![MvPolynomial.C Polynomial.X * MvPolynomial.X 0,
          MvPolynomial.X 0 + MvPolynomial.C Polynomial.X * MvPolynomial.X 1,
          MvPolynomial.X 1 + MvPolynomial.C Polynomial.X * MvPolynomial.X 2,
          MvPolynomial.X 2 + MvPolynomial.C Polynomial.X * MvPolynomial.X 3] Q := by
  have hdvd_loc : (MvPolynomial.C (Polynomial.X ^ L) : JetPolys3 F) ∣ localShear3 F Q := by
    rw [MvPolynomial.C_dvd_iff_dvd_coeff]
    intro e
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    have hc := congrArg (fun H : JetPolys3 F => (H.coeff e).coeff d) hQ
    rw [coeff_localTrunc3, if_pos hd] at hc
    simpa using hc
  let mapφ : JetPolys3 F →+* MvPolynomial (Fin 4) (Polynomial R) :=
    MvPolynomial.map (Polynomial.mapRingHom φ)
  have hdvd_map : (MvPolynomial.C (Polynomial.X ^ L) : MvPolynomial (Fin 4) (Polynomial R)) ∣
      shearToFwd3 R (mapφ (localShear3 F Q)) := by
    obtain ⟨U, hU⟩ := hdvd_loc
    refine ⟨shearToFwd3 R (mapφ U), ?_⟩
    rw [hU, map_mul, map_mul]
    congr 1
    simp [mapφ, shearToFwd3]
  have hcomp : (shearToFwd3 R).toRingHom.comp (mapφ.comp (localShear3 F).toRingHom) =
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Polynomial.mapRingHom φ))
        ![MvPolynomial.C Polynomial.X * MvPolynomial.X 0,
          MvPolynomial.X 0 + MvPolynomial.C Polynomial.X * MvPolynomial.X 1,
          MvPolynomial.X 1 + MvPolynomial.C Polynomial.X * MvPolynomial.X 2,
          MvPolynomial.X 2 + MvPolynomial.C Polynomial.X * MvPolynomial.X 3] := by
    apply MvPolynomial.ringHom_ext
    · intro p
      simp [shearToFwd3, mapφ, localShear3]
    · intro j
      fin_cases j
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          MvPolynomial.eval₂Hom_X', Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
          localShear3, mapφ, shearToFwd3, MvPolynomial.aeval_X,
          map_add, map_sub, map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X,
          Polynomial.coe_mapRingHom, Polynomial.map_X, Polynomial.map_pow,
          MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Matrix.cons_val_one,
          Matrix.cons_val]
        ring
      · simp [localShear3, mapφ, shearToFwd3]
      · simp [localShear3, mapφ, shearToFwd3]
      · simp [localShear3, mapφ, shearToFwd3]
  rw [← RingHom.congr_fun hcomp Q]
  exact hdvd_map

/-- Order-3 Taylor membership lemma via Mobius homogenization and `ε`-expansion. -/
private theorem mobius_centered_mem_ker3 (i : Fin 2) (A L Bcap g : ℕ) (a b c' : F) (hb : b ≠ 0)
    {ι : Type*} [Fintype ι] (V : ι → JetPolys3 F)
    (hVB : ∀ m, ∀ e ∈ (V m).support, e 0 ≤ Bcap)
    (hVker : ∀ m, ∀ r ≤ g, localTrunc3 F L (localShear3 F (hasseY3 r (V m))) = 0)
    (q : ι → Polynomial F)
    (polyEntry : (Fin 4 →₀ ℕ) → ℕ → Polynomial F)
    (hdeg : ∀ e aX, (polyEntry e aX).natDegree ≤ A)
    (Q : TrueSource3 F)
    (hQ_coeff : ∀ e aX, ((Q.coeff e).coeff aX) = embedUnivarSeed i (mobiusHomog A a b c' (polyEntry e aX)))
    (hQ_eval : ∀ (R : Type) [CommRing R] [Algebra F R] (u : R) (y z v w : R) (base : Polynomial F →+* R),
      (∀ s : F, base (Polynomial.C s) = algebraMap F R s) →
      (∑ e ∈ Q.support, ∑ k ∈ (Q.coeff e).support,
        Polynomial.aeval u (polyEntry e k) * base (Polynomial.monomial k 1) *
          y ^ e 0 * z ^ e 1 * v ^ e 2 * w ^ e 3) =
      ∑ m : ι, Polynomial.aeval u (q m) * MvPolynomial.eval₂Hom base ![y - u, z, v, w] (V m)) :
    ∀ r ≤ g,
      (MvPolynomial.C (Polynomial.X ^ L) : JetPolys3 (SeedFrac F)) ∣
        forward3Gen Polynomial.X (Polynomial.C (residue i a b c')) (sourceHasse3Ring i r Q) := by
  classical
  let SF := SeedFrac F
  letI : Field SF := inferInstanceAs (Field (SeedFrac F))
  let JR := JetPolys3 SF
  letI : CommRing JR := inferInstanceAs (CommRing (JetPolys3 (SeedFrac F)))
  let inc : F →+* SF := algebraMap F SF
  let zi : SF := algebraMap (Seed F) SF (MvPolynomial.X i)
  let u0 : SF := inc b + inc c' * zi
  have hu0 : u0 ≠ 0 := by
    have hpoly : (MvPolynomial.C b + MvPolynomial.C c' * MvPolynomial.X i : Seed F) ≠ 0 := by
      intro h
      have hv := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : F))) h
      simp at hv; exact hb hv
    intro hz
    apply hpoly
    apply IsFractionRing.injective (Seed F) SF
    rw [map_zero]; convert hz using 1
    simp only [u0, inc, zi, map_add, map_mul, IsScalarTower.algebraMap_apply F (Seed F) SF,
      MvPolynomial.algebraMap_eq]
  let ratio : SF := -(inc c') * u0⁻¹
  let invPoly : Polynomial SF :=
    ∑ k ∈ Finset.range (g + 1), Polynomial.C (u0⁻¹ * ratio ^ k) * Polynomial.X ^ k
  have hinv_mod :
      (Polynomial.C u0 + Polynomial.C (inc c') * Polynomial.X) * invPoly =
        1 - Polynomial.C (ratio ^ (g + 1)) * Polynomial.X ^ (g + 1) := by
    have h1 : Polynomial.C u0 + Polynomial.C (inc c') * Polynomial.X =
        Polynomial.C u0 * (1 - Polynomial.C ratio * Polynomial.X) := by
      have hmul_u0 : Polynomial.C u0 * Polynomial.C ratio = -Polynomial.C (inc c') := by
        rw [← map_mul, show u0 * ratio = -(inc c') from by
          dsimp only [ratio]; rw [mul_left_comm, mul_inv_cancel₀ hu0, mul_one], map_neg]
      calc Polynomial.C u0 + Polynomial.C (inc c') * Polynomial.X
          = Polynomial.C u0 - (-Polynomial.C (inc c')) * Polynomial.X := by ring
        _ = Polynomial.C u0 - (Polynomial.C u0 * Polynomial.C ratio) * Polynomial.X := by rw [hmul_u0]
        _ = Polynomial.C u0 * (1 - Polynomial.C ratio * Polynomial.X) := by ring
    have h2 : invPoly = Polynomial.C u0⁻¹ * ∑ k ∈ Finset.range (g + 1), (Polynomial.C ratio * Polynomial.X) ^ k := by
      unfold invPoly; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _; rw [map_mul, map_pow, mul_pow]; ring
    rw [h1, h2]
    have hgeom : (1 - Polynomial.C ratio * Polynomial.X) *
        (∑ k ∈ Finset.range (g + 1), (Polynomial.C ratio * Polynomial.X) ^ k) =
        1 - (Polynomial.C ratio * Polynomial.X) ^ (g + 1) := by
      rw [mul_comm]; exact geom_sum_mul_neg _ _
    calc Polynomial.C u0 * (1 - Polynomial.C ratio * Polynomial.X) *
            (Polynomial.C u0⁻¹ * ∑ k ∈ Finset.range (g + 1), (Polynomial.C ratio * Polynomial.X) ^ k)
        = (Polynomial.C u0 * Polynomial.C u0⁻¹) *
            ((1 - Polynomial.C ratio * Polynomial.X) * ∑ k ∈ Finset.range (g + 1), (Polynomial.C ratio * Polynomial.X) ^ k) := by ring
      _ = 1 * (1 - (Polynomial.C ratio * Polynomial.X) ^ (g + 1)) := by
          rw [← map_mul, mul_inv_cancel₀ hu0, map_one, hgeom]
      _ = 1 - Polynomial.C (ratio ^ (g + 1)) * Polynomial.X ^ (g + 1) := by
          rw [one_mul, mul_pow, ← map_pow]
  let c0 : SF := residue i a b c'
  have hc0_eq : c0 = inc a * zi * u0⁻¹ := by
    unfold c0 residue; simp only [inc, zi, u0, div_eq_mul_inv]; rfl
  let cEps : Polynomial SF :=
    (Polynomial.C (inc a * zi) + Polynomial.C (inc a) * Polynomial.X) * invPoly
  have hcEps0 : cEps.coeff 0 = c0 := by
    simp only [cEps, invPoly, Polynomial.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_X_zero,
      mul_zero, add_zero, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single 0]
    · simp [hc0_eq, mul_assoc]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h'; exact (h' (Finset.mem_range.mpr (Nat.zero_lt_succ _))).elim
  let Δ : Polynomial SF := Polynomial.C c0 - cEps
  have hX_dvd_Δ : Polynomial.X ∣ Δ := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, Polynomial.coeff_C_zero, hcEps0, sub_self]
  let sfToJR : SF →+* JR := (MvPolynomial.C (R := Polynomial SF)).comp Polynomial.C
  let liftJR : Polynomial SF →+* Polynomial JR := Polynomial.mapRingHom sfToJR
  let Y0 : JR := MvPolynomial.C Polynomial.X * MvPolynomial.X 0 + MvPolynomial.C (Polynomial.C c0)
  let Y1 : JR := MvPolynomial.C Polynomial.X * MvPolynomial.X 1 + MvPolynomial.X 0
  let Y2 : JR := MvPolynomial.C Polynomial.X * MvPolynomial.X 2 + MvPolynomial.X 1
  let Y3 : JR := MvPolynomial.C Polynomial.X * MvPolynomial.X 3 + MvPolynomial.X 2
  let seedShift : Seed F →+* Polynomial SF :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp inc)
      (fun j => if j = i then Polynomial.C zi + Polynomial.X else Polynomial.C (algebraMap (Seed F) SF (MvPolynomial.X j)))
  have hseedShift_coeff (s : Seed F) (r : ℕ) :
      (seedShift s).coeff r = algebraMap (Seed F) SF (seedHasse i r s) := by
    -- Verify by induction on `s` using `MvPolynomial.induction_on'`!
    induction s using MvPolynomial.induction_on' with
    | add s1 s2 h1 h2 =>
      rw [map_add, Polynomial.coeff_add, map_add, map_add, h1, h2]
    | monomial u c =>
      have hoth_ne : otherBlock i ≠ i := by fin_cases i <;> decide
      have hfin2_cases : ∀ j : Fin 2, j ≠ i → j = otherBlock i := by
        intro j hj; fin_cases i <;> fin_cases j <;> simp_all [otherBlock]
      have hmon_shift : seedShift (MvPolynomial.monomial u c) =
          Polynomial.C (algebraMap (Seed F) SF (MvPolynomial.C c * MvPolynomial.X (otherBlock i) ^ u (otherBlock i))) *
            (Polynomial.C zi + Polynomial.X) ^ u i := by
        rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by intro j; simp)]
        have hprod : (∏ j : Fin 2, (if j = i then Polynomial.C zi + Polynomial.X
              else Polynomial.C (algebraMap (Seed F) SF (MvPolynomial.X j))) ^ u j) =
            (Polynomial.C zi + Polynomial.X) ^ u i *
              Polynomial.C (algebraMap (Seed F) SF (MvPolynomial.X (otherBlock i) ^ u (otherBlock i))) := by
          fin_cases i
          · rw [Fin.prod_univ_two]; simp [otherBlock, map_pow]
          · rw [Fin.prod_univ_two]; simp [otherBlock, map_pow]; ring
        simp only [seedShift, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', RingHom.comp_apply,
          map_prod, map_pow]
        rw [hprod, map_mul, map_mul,
          show inc c = algebraMap (Seed F) SF (MvPolynomial.C c) from by
            simp [inc, IsScalarTower.algebraMap_apply F (Seed F) SF, MvPolynomial.algebraMap_eq]]
        ring
      rw [hmon_shift, Polynomial.coeff_C_mul, add_comm (Polynomial.C zi), add_pow, Polynomial.finsetSum_coeff]
      by_cases hr : r ≤ u i
      · rw [Finset.sum_eq_single r]
        · rw [← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
            Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, Polynomial.coeff_C_zero]
          dsimp only [zi]
          rw [← map_pow (algebraMap (Seed F) SF), ← map_natCast (algebraMap (Seed F) SF),
            ← map_mul (algebraMap (Seed F) SF), ← map_mul (algebraMap (Seed F) SF)]
          congr 1
          apply MvPolynomial.ext; intro v
          rw [coeff_seedHasse, MvPolynomial.coeff_monomial]
          have hLHS : (MvPolynomial.C c * MvPolynomial.X (otherBlock i) ^ u (otherBlock i) *
              (MvPolynomial.X i ^ (u i - r) * ((u i).choose r : Seed F)) : Seed F) =
              MvPolynomial.monomial (u - Finsupp.single i r) (((u i).choose r : F) * c) := by
            rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp)]
            have hu : ∏ j : Fin 2, (MvPolynomial.X j : Seed F) ^ (u - Finsupp.single i r) j =
                MvPolynomial.X i ^ (u i - r) * MvPolynomial.X (otherBlock i) ^ u (otherBlock i) := by
              fin_cases i <;> rw [Fin.prod_univ_two] <;> simp [otherBlock] <;> ring
            rw [hu, map_mul, map_natCast]; ring
          rw [hLHS, MvPolynomial.coeff_monomial]
          by_cases hv : u - Finsupp.single i r = v
          · have hv' : u = v + Finsupp.single i r := by
              ext j; have := congrArg (fun f : Exponent => f j) hv
              simp only [Finsupp.tsub_apply, Finsupp.single_apply, Finsupp.add_apply] at this ⊢
              split_ifs at this ⊢ with hji
              · subst hji; omega
              · omega
            have hvi : v i + r = u i := by
              have := congrArg (fun f : Exponent => f i) hv'; simpa using this.symm
            rw [if_pos hv, if_pos hv', hvi]
          · have hv' : u ≠ v + Finsupp.single i r := by
              intro h; apply hv
              ext j; have := congrArg (fun f : Exponent => f j) h
              simp only [Finsupp.tsub_apply, Finsupp.single_apply, Finsupp.add_apply] at this ⊢
              split_ifs at this ⊢ with hji
              · subst hji; omega
              · omega
            rw [if_neg hv, if_neg hv', mul_zero]
        · intro k _ hkr
          rw [← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
            Polynomial.coeff_X_pow_mul']
          split_ifs
          · rw [Polynomial.coeff_C, if_neg (by omega)]
          · rfl
        · intro h'; exact (h' (Finset.mem_range.mpr (by omega))).elim
      · have hzero_lhs : ∑ x ∈ Finset.range (u i + 1),
            ((Polynomial.X : Polynomial SF) ^ x * Polynomial.C zi ^ (u i - x) *
              ((u i).choose x : Polynomial SF)).coeff r = 0 := by
          apply Finset.sum_eq_zero; intro k hk; rw [Finset.mem_range] at hk
          rw [← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
            Polynomial.coeff_X_pow_mul', if_pos (by omega), Polynomial.coeff_C, if_neg (by omega)]
        rw [hzero_lhs, mul_zero]
        symm
        have hsh0 : seedHasse i r (MvPolynomial.monomial u c) = 0 := by
          apply MvPolynomial.ext; intro v
          rw [coeff_seedHasse, MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero]
          have hne : u ≠ v + Finsupp.single i r := by
            intro h; have := congrArg (fun f : Exponent => f i) h; simp at this; omega
          rw [if_neg hne, mul_zero]; rfl
        rw [hsh0, map_zero]
  let FQ : Polynomial JR :=
    ∑ e ∈ Q.support, ∑ k ∈ (Q.coeff e).support,
      liftJR (seedShift ((Q.coeff e).coeff k)) *
        Polynomial.C (MvPolynomial.C (Polynomial.monomial k (1 : SF)) *
          Y0 ^ e 0 * Y1 ^ e 1 * Y2 ^ e 2 * Y3 ^ e 3)
  have hFQ_coeff (r : ℕ) :
      FQ.coeff r = forward3Gen Polynomial.X (Polynomial.C c0) (sourceHasse3Ring i r Q) := by
    have hfwd_mon (e : Fin 4 →₀ ℕ) (p : Polynomial (Seed F)) :
        forward3Gen Polynomial.X (Polynomial.C c0) (MvPolynomial.monomial e p) =
          MvPolynomial.C (p.map (algebraMap (Seed F) SF)) *
            Y0 ^ e 0 * Y1 ^ e 1 * Y2 ^ e 2 * Y3 ^ e 3 := by
      rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by intro j; simp),
        Fin.prod_univ_four]
      simp only [map_mul, map_pow]
      have hC : forward3Gen Polynomial.X (Polynomial.C c0) (MvPolynomial.C p) =
          MvPolynomial.C (p.map (algebraMap (Seed F) SF)) := by
        simp [forward3Gen]; rfl
      have hX0 : forward3Gen Polynomial.X (Polynomial.C c0) (MvPolynomial.X 0) = Y0 := by
        simp [forward3Gen, Y0]
      have hX1 : forward3Gen Polynomial.X (Polynomial.C c0) (MvPolynomial.X 1) = Y1 := by
        simp [forward3Gen, Y1]
      have hX2 : forward3Gen Polynomial.X (Polynomial.C c0) (MvPolynomial.X 2) = Y2 := by
        simp [forward3Gen, Y2, hasse2_X, hasse2_C]
      have hX3 : forward3Gen Polynomial.X (Polynomial.C c0) (MvPolynomial.X 3) = Y3 := by
        simp [forward3Gen, Y3, hasse2_X, hasse3_X', hasse3_C']
      rw [hC, hX0, hX1, hX2, hX3]; ring
    rw [show FQ.coeff r = ∑ e ∈ Q.support, ∑ k ∈ (Q.coeff e).support,
        sfToJR ((seedShift ((Q.coeff e).coeff k)).coeff r) *
          (MvPolynomial.C (Polynomial.monomial k (1 : SF)) *
            Y0 ^ e 0 * Y1 ^ e 1 * Y2 ^ e 2 * Y3 ^ e 3) from by
      simp only [FQ, Polynomial.finsetSum_coeff, liftJR, Polynomial.coe_mapRingHom]
      apply Finset.sum_congr rfl; intro e _
      apply Finset.sum_congr rfl; intro k _
      rw [Polynomial.coeff_mul_C, Polynomial.coeff_map]]
    have hhasse_eq : sourceHasse3Ring i r Q =
        ∑ e ∈ Q.support, MvPolynomial.monomial e
          (∑ k ∈ (Q.coeff e).support, Polynomial.monomial k (seedHasse i r ((Q.coeff e).coeff k))) := by
      apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a
      rw [coeff_sourceHasse3Ring, MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
      by_cases he : e ∈ Q.support
      · rw [Finset.sum_eq_single e]
        · rw [MvPolynomial.coeff_monomial, if_pos rfl, Polynomial.finsetSum_coeff]
          by_cases ha : a ∈ (Q.coeff e).support
          · rw [Finset.sum_eq_single a]
            · simp
            · intro k _ hka; simp [Polynomial.coeff_monomial, Finsupp.single_apply, hka]
            · intro h'; exact (h' ha).elim
          · rw [Finset.sum_eq_zero, Polynomial.notMem_support_iff.mp ha, map_zero]
            intro k hk
            have hka : k ≠ a := fun h => ha (h ▸ hk)
            simp [Polynomial.coeff_monomial, Finsupp.single_apply, hka]
        · intro d _ hde; simp [MvPolynomial.coeff_monomial, hde]
        · intro h'; exact (h' he).elim
      · rw [Finset.sum_eq_zero, MvPolynomial.notMem_support_iff.mp he, Polynomial.coeff_zero, map_zero]
        intro d hd; simp [MvPolynomial.coeff_monomial, show d ≠ e from fun h => he (h ▸ hd)]
    conv_rhs => rw [hhasse_eq, map_sum]
    apply Finset.sum_congr rfl; intro e _
    rw [hfwd_mon, Polynomial.map_sum, map_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
      Finset.sum_mul]
    apply Finset.sum_congr rfl; intro k _
    rw [hseedShift_coeff, Polynomial.map_monomial]
    change MvPolynomial.C (Polynomial.C ((algebraMap (Seed F) SF) (seedHasse i r ((Q.coeff e).coeff k)))) *
        (MvPolynomial.C (Polynomial.monomial k (1 : SF)) * Y0 ^ e 0 * Y1 ^ e 1 * Y2 ^ e 2 * Y3 ^ e 3) = _
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← map_mul MvPolynomial.C,
      Polynomial.C_mul_monomial, mul_one]
  let linDen : Polynomial SF := Polynomial.C u0 + Polynomial.C (inc c') * Polynomial.X
  have hmod_entry (p : Polynomial F) (hp : p.natDegree ≤ A) :
      Polynomial.X ^ (g + 1) ∣
        seedShift (embedUnivarSeed i (mobiusHomog A a b c' p)) -
          linDen ^ A * Polynomial.aeval cEps (p.map (Polynomial.C.comp inc)) := by
    have hshift_eval (q0 : Polynomial F) :
        seedShift (embedUnivarSeed i q0) =
          Polynomial.aeval (Polynomial.C zi + Polynomial.X) (q0.map (Polynomial.C.comp inc)) := by
      induction q0 using Polynomial.induction_on' with
      | add q1 q2 h1 h2 =>
        rw [show embedUnivarSeed i (q1 + q2) = embedUnivarSeed i q1 + embedUnivarSeed i q2 from map_add _ _ _,
          map_add, Polynomial.map_add, map_add, h1, h2]
      | monomial k s =>
        simp [embedUnivarSeed, seedShift, Polynomial.aeval_monomial, Polynomial.map_monomial]
    rw [hshift_eval, mobiusHomog]
    have hlin_cEps : Polynomial.X ^ (g + 1) ∣
        (Polynomial.C (inc a) * (Polynomial.C zi + Polynomial.X)) - linDen * cEps := by
      have heq : (Polynomial.C (inc a) * (Polynomial.C zi + Polynomial.X)) - linDen * cEps =
          (Polynomial.C (inc a * zi) + Polynomial.C (inc a) * Polynomial.X) *
            (Polynomial.C (ratio ^ (g + 1)) * Polynomial.X ^ (g + 1)) := by
        have hmul : linDen * cEps = (Polynomial.C (inc a * zi) + Polynomial.C (inc a) * Polynomial.X) *
            (linDen * invPoly) := by dsimp only [cEps]; ring
        rw [hmul, hinv_mod]; simp only [map_mul]; ring
      rw [heq]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    have hpow_dvd (k : ℕ) :
        Polynomial.X ^ (g + 1) ∣
          (Polynomial.C (inc a) * (Polynomial.C zi + Polynomial.X)) ^ k - (linDen * cEps) ^ k :=
      dvd_trans hlin_cEps (sub_dvd_pow_sub_pow _ _ k)
    have hidSF (x : Polynomial SF) : algebraMap (Polynomial SF) (Polynomial SF) x = x := rfl
    have hL : Polynomial.aeval (Polynomial.C zi + Polynomial.X) ((mobiusHomog A a b c' p).map (Polynomial.C.comp inc)) =
        ∑ k ∈ Finset.range (A + 1),
          Polynomial.C (inc (p.coeff k)) * (Polynomial.C (inc a) * (Polynomial.C zi + Polynomial.X)) ^ k *
            linDen ^ (A - k) := by
      unfold mobiusHomog; rw [Polynomial.map_sum, map_sum]
      apply Finset.sum_congr rfl; intro k _
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_C,
        Polynomial.map_X, map_mul, map_pow, map_add, Polynomial.aeval_C, Polynomial.aeval_X,
        RingHom.comp_apply, hidSF]
      have hlin_eq : Polynomial.C (inc b) + Polynomial.C (inc c') * (Polynomial.C zi + Polynomial.X) = linDen := by
        simp only [linDen, u0, map_add, map_mul]; ring
      rw [hlin_eq]
    have hR : linDen ^ A * Polynomial.aeval cEps (p.map (Polynomial.C.comp inc)) =
        ∑ k ∈ Finset.range (A + 1),
          Polynomial.C (inc (p.coeff k)) * (linDen * cEps) ^ k * linDen ^ (A - k) := by
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)]
      rw [Polynomial.map_sum, map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k hk; rw [Finset.mem_range] at hk
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
        map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, RingHom.comp_apply, hidSF]
      have hAk : linDen ^ k * linDen ^ (A - k) = linDen ^ A := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      have hcEps_pow : cEps ^ k =
          (Polynomial.C (inc a * zi) + Polynomial.C (inc a) * Polynomial.X) ^ k * invPoly ^ k := mul_pow _ _ k
      rw [← hAk, mul_pow linDen cEps, hcEps_pow]; ring
    rw [← mobiusHomog, hL, hR, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun k _ => ?_
    have : Polynomial.C (inc (p.coeff k)) * (Polynomial.C (inc a) * (Polynomial.C zi + Polynomial.X)) ^ k * linDen ^ (A - k) -
        Polynomial.C (inc (p.coeff k)) * (linDen * cEps) ^ k * linDen ^ (A - k) =
        Polynomial.C (inc (p.coeff k)) * linDen ^ (A - k) *
          ((Polynomial.C (inc a) * (Polynomial.C zi + Polynomial.X)) ^ k - (linDen * cEps) ^ k) := by ring
    rw [this]; exact dvd_mul_of_dvd_right (hpow_dvd k) _
  let baseJR : Polynomial F →+* Polynomial JR :=
    Polynomial.C.comp (MvPolynomial.C.comp (Polynomial.mapRingHom inc))
  let F_model : Polynomial JR :=
    liftJR (linDen ^ A) *
      ∑ m : ι, Polynomial.aeval (liftJR cEps) ((q m).map (Polynomial.C.comp (sfToJR.comp inc))) *
        MvPolynomial.eval₂Hom baseJR
          ![Polynomial.C Y0 - liftJR cEps, Polynomial.C Y1, Polynomial.C Y2, Polynomial.C Y3] (V m)
  have hFQ_mod : Polynomial.X ^ (g + 1) ∣ FQ - F_model := by
    let algJR : Algebra F (Polynomial JR) := (Polynomial.C.comp (sfToJR.comp inc)).toAlgebra
    letI : Algebra F (Polynomial JR) := algJR
    have hidJR (x : Polynomial JR) : algebraMap (Polynomial JR) (Polynomial JR) x = x := rfl
    have hbaseF : ∀ s : F, baseJR (Polynomial.C s) = algebraMap F (Polynomial JR) s := fun s => by
      change Polynomial.C (MvPolynomial.C (Polynomial.map inc (Polynomial.C s))) =
        Polynomial.C (MvPolynomial.C (Polynomial.C (inc s)))
      rw [Polynomial.map_C]
    have heval := hQ_eval (Polynomial JR) (liftJR cEps) (Polynomial.C Y0) (Polynomial.C Y1)
      (Polynomial.C Y2) (Polynomial.C Y3) baseJR hbaseF
    have hFmodel_eq : F_model =
        ∑ e ∈ Q.support, ∑ k ∈ (Q.coeff e).support,
          liftJR (linDen ^ A * Polynomial.aeval cEps ((polyEntry e k).map (Polynomial.C.comp inc))) *
            Polynomial.C (MvPolynomial.C (Polynomial.monomial k (1 : SF)) *
              Y0 ^ e 0 * Y1 ^ e 1 * Y2 ^ e 2 * Y3 ^ e 3) := by
      have hidSF (x : Polynomial SF) : algebraMap (Polynomial SF) (Polynomial SF) x = x := rfl
      have haeval_lift (p : Polynomial F) :
          Polynomial.aeval (liftJR cEps) p = liftJR (Polynomial.aeval cEps (p.map (Polynomial.C.comp inc))) := by
        induction p using Polynomial.induction_on' with
        | add p1 p2 h1 h2 => simp [h1, h2]
        | monomial k s =>
          simp only [Polynomial.aeval_monomial, Polynomial.map_monomial, map_mul, map_pow,
            Polynomial.aeval_C, Polynomial.aeval_X, RingHom.comp_apply, hidSF]
          have : algebraMap F (Polynomial JR) s = liftJR (Polynomial.C (inc s)) := by
            change Polynomial.C (MvPolynomial.C (Polynomial.C (inc s))) = Polynomial.map sfToJR (Polynomial.C (inc s))
            rw [Polynomial.map_C]; rfl
          rw [this]
      have haeval_q (m : ι) :
          Polynomial.aeval (liftJR cEps) ((q m).map (Polynomial.C.comp (sfToJR.comp inc))) =
            Polynomial.aeval (liftJR cEps) (q m) := by
        induction q m using Polynomial.induction_on' with
        | add p1 p2 h1 h2 => rw [Polynomial.map_add, map_add, map_add, h1, h2]
        | monomial k s =>
          simp only [Polynomial.map_monomial, Polynomial.aeval_monomial, map_mul, map_pow,
            Polynomial.aeval_C, Polynomial.aeval_X, RingHom.comp_apply, hidJR]; rfl
      dsimp only [F_model]
      simp_rw [haeval_q, ← heval, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro e _
      apply Finset.sum_congr rfl; intro k _
      rw [haeval_lift, map_mul]
      have hmonk : baseJR (Polynomial.monomial k (1 : F)) =
          Polynomial.C (MvPolynomial.C (Polynomial.monomial k (1 : SF))) := by
        change Polynomial.C (MvPolynomial.C (Polynomial.map inc (Polynomial.monomial k (1 : F)))) = _
        rw [Polynomial.map_monomial, map_one]
      rw [hmonk]; simp only [← map_pow Polynomial.C, map_mul Polynomial.C]; ring
    rw [hFmodel_eq]; dsimp only [FQ]; rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun e _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun k _ => ?_
    rw [← sub_mul, ← map_sub, hQ_coeff e k]
    have hdvd1 := map_dvd liftJR (hmod_entry (polyEntry e k) (hdeg e k))
    have hXmap : liftJR (Polynomial.X ^ (g + 1)) = Polynomial.X ^ (g + 1) := by simp [liftJR]
    rw [hXmap] at hdvd1
    exact dvd_mul_of_dvd_left hdvd1 _
  have hY0_sub : Polynomial.C Y0 - liftJR cEps =
      Polynomial.C (MvPolynomial.C Polynomial.X * MvPolynomial.X 0) + liftJR Δ := by
    have hC0 : liftJR (Polynomial.C c0) = Polynomial.C (MvPolynomial.C (Polynomial.C c0)) := by
      change Polynomial.map sfToJR (Polynomial.C c0) = _; rw [Polynomial.map_C]; rfl
    have hΔ : liftJR Δ = Polynomial.C (MvPolynomial.C (Polynomial.C c0)) - liftJR cEps := by
      dsimp only [Δ]; rw [map_sub, hC0]
    rw [hΔ]; dsimp only [Y0]; rw [map_add]; ring
  have hFmodel_coeff (r : ℕ) (hr : r ≤ g) :
      (MvPolynomial.C (Polynomial.X ^ L) : JR) ∣ F_model.coeff r := by
    have hdvd_mul (d0 : JR) (A0 P : Polynomial JR) (hP : ∀ t ≤ g, d0 ∣ P.coeff t) :
        ∀ t ≤ g, d0 ∣ (A0 * P).coeff t := by
      intro t ht; rw [Polynomial.coeff_mul]
      refine Finset.dvd_sum fun x hx => ?_
      rw [Finset.mem_antidiagonal] at hx
      exact dvd_mul_of_dvd_right (hP x.2 (by omega)) _
    dsimp only [F_model]
    refine hdvd_mul _ _ _ (fun t ht => ?_) r hr
    rw [Polynomial.finsetSum_coeff]
    refine Finset.dvd_sum fun m _ => ?_
    refine hdvd_mul _ _ _ (fun s hs => ?_) t ht
    let algJR : Algebra F (Polynomial JR) := (Polynomial.C.comp (sfToJR.comp inc)).toAlgebra
    letI : Algebra F (Polynomial JR) := algJR
    have hbaseF2 : ∀ x : F, baseJR (Polynomial.C x) = algebraMap F (Polynomial JR) x := fun x => by
      change Polynomial.C (MvPolynomial.C (Polynomial.map inc (Polynomial.C x))) =
        Polynomial.C (MvPolynomial.C (Polynomial.C (inc x)))
      rw [Polynomial.map_C]
    rw [hY0_sub, eval₂_add_hasseY3 baseJR hbaseF2
      (Polynomial.C (MvPolynomial.C Polynomial.X * MvPolynomial.X 0)) (liftJR Δ)
      (Polynomial.C Y1) (Polynomial.C Y2) (Polynomial.C Y3) Bcap (V m) (hVB m)]
    rw [Polynomial.finsetSum_coeff]
    refine Finset.dvd_sum fun j _ => ?_
    by_cases hj : j ≤ g
    · have hevalC :
          MvPolynomial.eval₂Hom baseJR
            ![Polynomial.C (MvPolynomial.C Polynomial.X * MvPolynomial.X 0),
              Polynomial.C Y1, Polynomial.C Y2, Polynomial.C Y3] (hasseY3 j (V m)) =
          Polynomial.C (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Polynomial.mapRingHom inc))
            ![MvPolynomial.C Polynomial.X * MvPolynomial.X 0, Y1, Y2, Y3] (hasseY3 j (V m))) := by
        have hcomp : MvPolynomial.eval₂Hom baseJR
            ![Polynomial.C (MvPolynomial.C Polynomial.X * MvPolynomial.X 0),
              Polynomial.C Y1, Polynomial.C Y2, Polynomial.C Y3] =
            Polynomial.C.comp (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Polynomial.mapRingHom inc))
              ![MvPolynomial.C Polynomial.X * MvPolynomial.X 0, Y1, Y2, Y3]) := by
          apply MvPolynomial.ringHom_ext
          · intro p
            rw [MvPolynomial.eval₂Hom_C]
            change Polynomial.C _ = Polynomial.C (MvPolynomial.eval₂Hom _ _ (MvPolynomial.C p))
            rw [MvPolynomial.eval₂Hom_C]
          · intro k
            fin_cases k
            · rw [MvPolynomial.eval₂Hom_X']
              change Polynomial.C _ = Polynomial.C (MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0))
              rw [MvPolynomial.eval₂Hom_X']; rfl
            · rw [MvPolynomial.eval₂Hom_X']
              change Polynomial.C _ = Polynomial.C (MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1))
              rw [MvPolynomial.eval₂Hom_X']; rfl
            · rw [MvPolynomial.eval₂Hom_X']
              change Polynomial.C _ = Polynomial.C (MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 2))
              rw [MvPolynomial.eval₂Hom_X']; rfl
            · rw [MvPolynomial.eval₂Hom_X']
              change Polynomial.C _ = Polynomial.C (MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 3))
              rw [MvPolynomial.eval₂Hom_X']; rfl
        exact RingHom.congr_fun hcomp (hasseY3 j (V m))
      have hY1 : Y1 = MvPolynomial.X 0 + MvPolynomial.C Polynomial.X * MvPolynomial.X 1 := add_comm _ _
      have hY2 : Y2 = MvPolynomial.X 1 + MvPolynomial.C Polynomial.X * MvPolynomial.X 2 := add_comm _ _
      have hY3 : Y3 = MvPolynomial.X 2 + MvPolynomial.C Polynomial.X * MvPolynomial.X 3 := add_comm _ _
      rw [hevalC, hY1, hY2, hY3, Polynomial.coeff_mul_C]
      exact dvd_mul_of_dvd_right (fwdX3_C_dvd_of_localTrunc3_zero inc L (hasseY3 j (V m)) (hVker m j hj)) _
    · have hdvd_X : Polynomial.X ^ (g + 1) ∣ (liftJR Δ) ^ j := by
        have h1 : Polynomial.X ∣ liftJR Δ := by simpa [liftJR] using map_dvd liftJR hX_dvd_Δ
        exact dvd_trans (pow_dvd_pow Polynomial.X (by omega : g + 1 ≤ j)) (pow_dvd_pow_of_dvd h1 j)
      obtain ⟨U, hU⟩ := dvd_mul_of_dvd_left hdvd_X
        (MvPolynomial.eval₂Hom baseJR
          ![Polynomial.C (MvPolynomial.C Polynomial.X * MvPolynomial.X 0),
            Polynomial.C Y1, Polynomial.C Y2, Polynomial.C Y3] (hasseY3 j (V m)))
      rw [hU, Polynomial.coeff_X_pow_mul', if_neg (by omega)]
      exact dvd_zero _
  intro r hr
  rw [← hFQ_coeff r]
  have hdiff0 : (FQ - F_model).coeff r = 0 := by
    obtain ⟨U, hU⟩ := hFQ_mod
    rw [hU, Polynomial.coeff_X_pow_mul', if_neg (by omega)]
  have heq : FQ.coeff r = F_model.coeff r := sub_eq_zero.mp (by rwa [← Polynomial.coeff_sub])
  rw [heq]; exact hFmodel_coeff r hr

/-! ### 4. Main Local Theorem: `simple_pole_kernel_finrank_ge3` -/

private def translateYNegCoeff3 (V : JetPolys3 F) (e : Fin 4 →₀ ℕ) (a : ℕ) : Polynomial F :=
  ∑ d ∈ V.support,
    if d 1 = e 1 ∧ d 2 = e 2 ∧ d 3 = e 3 ∧ e 0 ≤ d 0 then
      Polynomial.C (((V.coeff d).coeff a) * (-1 : F) ^ (d 0 - e 0) * ((d 0).choose (e 0) : F)) *
        Polynomial.X ^ (d 0 - e 0)
    else 0

private lemma translateYNegCoeff3_eval_zero (V : JetPolys3 F) (e : Fin 4 →₀ ℕ) (a : ℕ) :
    (translateYNegCoeff3 V e a).eval 0 = (V.coeff e).coeff a := by
  classical
  unfold translateYNegCoeff3
  change (Polynomial.evalRingHom 0) (∑ d ∈ V.support, _) = _
  rw [map_sum]
  by_cases he : e ∈ V.support
  · rw [Finset.sum_eq_single e]
    · simp
    · intro d _ hde
      split_ifs with h
      · have hpos : 0 < d 0 - e 0 := by
          by_contra h0; apply hde; ext s; fin_cases s <;> simp_all <;> omega
        simp [zero_pow (Nat.ne_of_gt hpos)]
      · simp
    · intro h'; exact (h' he).elim
  · rw [MvPolynomial.notMem_support_iff.mp he, Polynomial.coeff_zero]
    apply Finset.sum_eq_zero; intro d hd
    have hde : d ≠ e := fun h => he (h ▸ hd)
    split_ifs with h
    · have hpos : 0 < d 0 - e 0 := by
        by_contra h0; apply hde; ext s; fin_cases s <;> simp_all <;> omega
      simp [zero_pow (Nat.ne_of_gt hpos)]
    · simp

private lemma translateYNegCoeff3_eval_identity {R : Type*} [CommRing R] [Algebra F R]
    (V : JetPolys3 F) (S : Finset ((Fin 4 →₀ ℕ) × ℕ))
    (hS : ∀ d ∈ V.support, ∀ a ∈ (V.coeff d).support, ∀ m ≤ d 0,
      (jetMon4 m (d 1) (d 2) (d 3), a) ∈ S)
    (u y z v w : R) (base : Polynomial F →+* R)
    (hbase : ∀ s : F, base (Polynomial.C s) = algebraMap F R s) :
    ∑ ea ∈ S,
      Polynomial.aeval u (translateYNegCoeff3 V ea.1 ea.2) *
        base (Polynomial.monomial ea.2 1) * y ^ ea.1 0 * z ^ ea.1 1 * v ^ ea.1 2 * w ^ ea.1 3 =
      MvPolynomial.eval₂Hom base ![y - u, z, v, w] V := by
  classical
  conv_rhs => rw [V.as_sum, map_sum]
  have hRHS (d : Fin 4 →₀ ℕ) (_ : d ∈ V.support) :
      MvPolynomial.eval₂Hom base ![y - u, z, v, w] (MvPolynomial.monomial d (V.coeff d)) =
        ∑ a ∈ (V.coeff d).support, ∑ m ∈ Finset.range (d 0 + 1),
          algebraMap F R (((V.coeff d).coeff a) * (-1 : F) ^ (d 0 - m) * ((d 0).choose m : F)) *
            u ^ (d 0 - m) * base (Polynomial.monomial a 1) *
              y ^ m * z ^ d 1 * v ^ d 2 * w ^ d 3 := by
    rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by intro j; simp),
      Fin.prod_univ_four]
    simp only [map_mul, map_pow, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    conv_lhs => rw [(V.coeff d).as_sum_support, map_sum]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro a _
    have hmon : Polynomial.monomial a ((V.coeff d).coeff a) =
        Polynomial.C ((V.coeff d).coeff a) * Polynomial.monomial a 1 := by
      rw [Polynomial.C_mul_monomial, mul_one]
    rw [hmon, map_mul, hbase, sub_eq_add_neg, add_pow]
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro m _
    rw [show (-u : R) = algebraMap F R (-1 : F) * u from by simp,
      mul_pow, ← map_pow (algebraMap F R), map_natCast]
    ring
  rw [Finset.sum_congr rfl hRHS]
  have hLHS :
      ∑ ea ∈ S,
        Polynomial.aeval u (translateYNegCoeff3 V ea.1 ea.2) *
          base (Polynomial.monomial ea.2 1) * y ^ ea.1 0 * z ^ ea.1 1 * v ^ ea.1 2 * w ^ ea.1 3 =
      ∑ d ∈ V.support, ∑ ea ∈ S,
        if d 1 = ea.1 1 ∧ d 2 = ea.1 2 ∧ d 3 = ea.1 3 ∧ ea.1 0 ≤ d 0 then
          algebraMap F R (((V.coeff d).coeff ea.2) * (-1 : F) ^ (d 0 - ea.1 0) * ((d 0).choose (ea.1 0) : F)) *
            u ^ (d 0 - ea.1 0) * base (Polynomial.monomial ea.2 1) *
              y ^ ea.1 0 * z ^ ea.1 1 * v ^ ea.1 2 * w ^ ea.1 3
        else 0 := by
    simp_rw [translateYNegCoeff3, map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro d _
    apply Finset.sum_congr rfl; intro ea _
    split_ifs <;> simp [Polynomial.aeval_C, Polynomial.aeval_X]
  rw [hLHS]
  apply Finset.sum_congr rfl; intro d hd
  let T := ((V.coeff d).support) ×ˢ (Finset.range (d 0 + 1))
  let emb : (ℕ × ℕ) ↪ ((Fin 4 →₀ ℕ) × ℕ) :=
    ⟨fun am => (jetMon4 am.2 (d 1) (d 2) (d 3), am.1), by
      intro x1 x2 h
      have h1 := congrArg (fun p : (Fin 4 →₀ ℕ) × ℕ => p.1 0) h
      have h2 := congrArg Prod.snd h
      dsimp only at h1 h2
      simp only [jetMon4_zero] at h1
      exact Prod.ext h2 h1⟩
  have hsub : T.map emb ⊆ S := by
    intro ea hea; rw [Finset.mem_map] at hea
    obtain ⟨⟨a, m⟩, ham, rfl⟩ := hea
    simp only [T, Finset.mem_product, Finset.mem_range] at ham
    exact hS d hd a ham.1 m (by omega)
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_map, Finset.sum_product]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro m hm; rw [Finset.mem_range] at hm
    have hemb : emb (a, m) = (jetMon4 m (d 1) (d 2) (d 3), a) := rfl
    rw [hemb]
    simp only [jetMon4_zero, jetMon4_one, jetMon4_two, jetMon4_three, true_and]
    rw [if_pos (by omega)]
  · intro ea _ hnot
    split_ifs with h
    · by_cases ha : ea.2 ∈ (V.coeff d).support
      · exfalso; apply hnot
        rw [Finset.mem_map]
        refine ⟨(ea.2, ea.1 0), by simp [T, ha]; omega, ?_⟩
        apply Prod.ext
        · ext s; fin_cases s <;> simp [emb, jetMon4] <;> omega
        · rfl
      · rw [Polynomial.notMem_support_iff.mp ha]; simp
    · rfl

private lemma forward3Gen_zero_map_localJet (V : JetPolys3 F) :
    forward3Gen Polynomial.X (0 : Polynomial (SeedFrac F))
        (MvPolynomial.map (Polynomial.mapRingHom (MvPolynomial.C (R := F))) V) =
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Polynomial.mapRingHom (algebraMap F (SeedFrac F))))
        ![MvPolynomial.C Polynomial.X * MvPolynomial.X 0,
          MvPolynomial.X 0 + MvPolynomial.C Polynomial.X * MvPolynomial.X 1,
          MvPolynomial.X 1 + MvPolynomial.C Polynomial.X * MvPolynomial.X 2,
          MvPolynomial.X 2 + MvPolynomial.C Polynomial.X * MvPolynomial.X 3] V := by
  have hcomp : (forward3Gen Polynomial.X (0 : Polynomial (SeedFrac F))).toRingHom.comp
      (MvPolynomial.map (Polynomial.mapRingHom (MvPolynomial.C (R := F)))) =
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Polynomial.mapRingHom (algebraMap F (SeedFrac F))))
        ![MvPolynomial.C Polynomial.X * MvPolynomial.X 0,
          MvPolynomial.X 0 + MvPolynomial.C Polynomial.X * MvPolynomial.X 1,
          MvPolynomial.X 1 + MvPolynomial.C Polynomial.X * MvPolynomial.X 2,
          MvPolynomial.X 2 + MvPolynomial.C Polynomial.X * MvPolynomial.X 3] := by
    apply MvPolynomial.ringHom_ext
    · intro q
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        MvPolynomial.map_C, Polynomial.coe_mapRingHom, MvPolynomial.eval₂Hom_C]
      change MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Polynomial.mapRingHom (algebraMap (Seed F) (SeedFrac F)))) _
        (MvPolynomial.C (q.map MvPolynomial.C)) = _
      rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_map]
      congr 1
    · intro j
      fin_cases j
      · simp [forward3Gen]
      · simp [forward3Gen]; ring
      · have hz : hasse2 (0 : Polynomial (SeedFrac F)) = 0 := by simpa using hasse2_C (0 : SeedFrac F)
        simp [forward3Gen, hasse2_X, hz]; exact add_comm _ _
      · have hz : hasse3 (0 : Polynomial (SeedFrac F)) = 0 := by simpa using hasse3_C' (0 : SeedFrac F)
        simp [forward3Gen, hasse2_X, hasse3_X', hz]; exact add_comm _ _
  exact RingHom.congr_fun hcomp V

set_option maxSynthPendingDepth 16 in
private lemma linearIndependent_simplePoleKer3_iff {F : Type} [Field F] {i : Fin 2}
    {A L Bcap J C D g : ℕ} {a b c' : F} {ι : Type*} [Fintype ι]
    (v : ι → SimplePoleKer3 F i A L Bcap J C D g a b c') :
    LinearIndependent F v ↔ ∀ f : ι → F, ∑ x : ι, f x • v x = 0 → ∀ x, f x = 0 :=
  Fintype.linearIndependent_iff

set_option maxSynthPendingDepth 16 in
theorem simple_pole_grade_kernel_ge3 (F : Type) [Field F] (i : Fin 2)
    (A L Bcap J C D g : ℕ) (a b c' : F) (hb : b ≠ 0) (k : Fin (J + L)) :
    ∃ (m : ℕ) (vecs : Fin m → SimplePoleKer3 F i A L Bcap J C D g a b c'),
      (A + 1) * gradeU3 Bcap J C D L g k.1 - gradeG3 Bcap J C D L g k.1 ≤ m ∧
      LinearIndependent F vecs ∧
      ∀ idx e aX s, sourceCoeff3 (vecs idx).1.1 e aX s ≠ 0 →
        aX + J = k.1 + quadJetOrder e := by
  classical
  have hblk (q : Fin (Bcap + 1)) := exists_block_centered_kernel3 (F := F) J C D L g q.1 k.1
  choose vblk hvblk_li hvblk_ker using hblk
  let SigIdx := Σ q : Fin (Bcap + 1), Fin (uCount3 J C D L g q.1 k.1)
  let s := gradeU3 Bcap J C D L g k.1
  have hcardSig : Fintype.card SigIdx = s := by
    simp only [SigIdx, s, gradeU3, Fintype.card_sigma, Fintype.card_fin]
    exact Fin.sum_univ_eq_sum_range (fun q => uCount3 J C D L g q k.1) (Bcap + 1)
  let eqvSig : Fin s ≃ SigIdx := (Fintype.equivFinOfCardEq hcardSig).symm
  let V (idx : Fin s) : JetPolys3 F :=
    let q := (eqvSig idx).1
    let jx := (eqvSig idx).2
    ∑ e : colsFinset3 J C D L q.1 k.1, vblk q jx e •
      MvPolynomial.monomial (jetMon4 (q.1 - (e.1.1 + e.1.2.1 + e.1.2.2)) e.1.1 e.1.2.1 e.1.2.2)
        (Polynomial.monomial (k.1 + (e.1.1 + 2 * e.1.2.1 + 3 * e.1.2.2) - J) (1 : F))
  let degV (idx : Fin s) : ℕ := (eqvSig idx).1.1
  have hV_supp (idx : Fin s) (e : Fin 4 →₀ ℕ) (aX : ℕ) (hnz : ((V idx).coeff e).coeff aX ≠ 0) :
      QuadBox Bcap J C D e ∧ quadGrade e = degV idx ∧ aX < L ∧ aX + J = k.1 + quadJetOrder e := by
    set q := (eqvSig idx).1
    set jx := (eqvSig idx).2
    change ((∑ c : colsFinset3 J C D L q.1 k.1, vblk q jx c •
      (MvPolynomial.monomial (jetMon4 (q.1 - (c.1.1 + c.1.2.1 + c.1.2.2)) c.1.1 c.1.2.1 c.1.2.2)
        (Polynomial.monomial (k.1 + (c.1.1 + 2 * c.1.2.1 + 3 * c.1.2.2) - J) (1 : F)) : JetPolys3 F)).coeff e).coeff aX ≠ 0 at hnz
    rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff] at hnz
    obtain ⟨c, _, hc_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
    have hc := c.2
    simp only [colsFinset3, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hc
    rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial] at hc_nz
    split_ifs at hc_nz with heq
    · subst heq
      rw [Polynomial.coeff_smul, Polynomial.coeff_monomial, Finsupp.single_apply] at hc_nz
      split_ifs at hc_nz with haeq
      · subst haeq
        refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
          (try simp only [QuadBox, quadGrade, quadJetOrder, jetMon4_zero, jetMon4_one, jetMon4_two,
            jetMon4_three, degV]) <;> omega
      · simp at hc_nz
    · simp at hc_nz
  have hV_li : LinearIndependent F V := by
    rw [Fintype.linearIndependent_iff]
    intro c hc idx
    set q := (eqvSig idx).1
    have hq_sum : ∑ jx : Fin (uCount3 J C D L g q.1 k.1), c (eqvSig.symm ⟨q, jx⟩) • vblk q jx = 0 := by
      ext col
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hcol := col.2
      simp only [colsFinset3, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hcol
      let e0 := jetMon4 (q.1 - (col.1.1 + col.1.2.1 + col.1.2.2)) col.1.1 col.1.2.1 col.1.2.2
      let a0 := k.1 + (col.1.1 + 2 * col.1.2.1 + 3 * col.1.2.2) - J
      have hval := congrArg (fun H : JetPolys3 F => (H.coeff e0).coeff a0) hc
      rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff,
        show ((0 : JetPolys3 F).coeff e0).coeff a0 = 0 from by simp] at hval
      rw [← hval, ← Equiv.sum_comp eqvSig.symm, Fintype.sum_sigma, Finset.sum_eq_single q]
      · apply Finset.sum_congr rfl; intro jx _
        rw [MvPolynomial.coeff_smul, Polynomial.coeff_smul, smul_eq_mul]
        congr 1
        dsimp only [V]
        rw [Equiv.apply_symm_apply, MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff,
          Finset.sum_eq_single col]
        · simp [e0, a0]
        · intro col' _ hne
          have hene : jetMon4 (q.1 - (col'.1.1 + col'.1.2.1 + col'.1.2.2)) col'.1.1 col'.1.2.1 col'.1.2.2 ≠ e0 := by
            intro h; apply hne; apply Subtype.ext
            have h1 := congrArg (fun g : Fin 4 →₀ ℕ => g 1) h
            have h2 := congrArg (fun g : Fin 4 →₀ ℕ => g 2) h
            have h3 := congrArg (fun g : Fin 4 →₀ ℕ => g 3) h
            simp only [e0, jetMon4_one, jetMon4_two, jetMon4_three] at h1 h2 h3
            exact Prod.ext h1 (Prod.ext h2 h3)
          simp [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, hene]
        · intro h'; exact (h' (Finset.mem_univ _)).elim
      · intro q' _ hqne
        apply Finset.sum_eq_zero; intro jx _
        rw [MvPolynomial.coeff_smul, Polynomial.coeff_smul, smul_eq_mul]
        have h0 : ((V (eqvSig.symm ⟨q', jx⟩)).coeff e0).coeff a0 = 0 := by
          by_contra hnz
          have hs := hV_supp (eqvSig.symm ⟨q', jx⟩) e0 a0 hnz
          have hdeg_e0 : quadGrade e0 = q.1 := by
            simp only [e0, quadGrade, jetMon4_zero, jetMon4_one, jetMon4_two, jetMon4_three]; omega
          have : q'.1 = q.1 := by simpa [degV, hdeg_e0] using hs.2.1.symm
          exact hqne (Fin.ext this)
        rw [h0, mul_zero]
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    have h0 := Fintype.linearIndependent_iff.mp (hvblk_li q) _ hq_sum (eqvSig idx).2
    rw [show (⟨q, (eqvSig idx).2⟩ : SigIdx) = eqvSig idx from Sigma.eta _, Equiv.symm_apply_apply] at h0
    exact h0
  by_cases ha0 : a = 0
  · let m := (A + 1) * s
    let eqvM : Fin m ≃ Fin (A + 1) × Fin s := (finProdFinEquiv).symm
    let toSrc (p : Fin (A + 1)) (idx : Fin s) : TrueSource3 F :=
      MvPolynomial.map (Polynomial.mapRingHom (MvPolynomial.C (R := F))) (V idx) *
        MvPolynomial.C (Polynomial.C (MvPolynomial.X i ^ p.1))
    have hcoeff_toSrc (p : Fin (A + 1)) (idx : Fin s) (e : Fin 4 →₀ ℕ) (aX : ℕ) (sv : Exponent) :
        sourceCoeff3 (toSrc p idx) e aX sv =
          if sv = Finsupp.single i p.1 then ((V idx).coeff e).coeff aX else 0 := by
      simp only [sourceCoeff3, toSrc, mul_comm _ (MvPolynomial.C _), MvPolynomial.coeff_C_mul,
        Polynomial.coeff_C_mul, MvPolynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul',
        MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul]
      by_cases h : Finsupp.single i p.1 = sv
      · rw [if_pos h, if_pos h.symm, mul_one]
      · rw [if_neg h, if_neg (Ne.symm h), mul_zero]
    let vecs : Fin m → SimplePoleKer3 F i A L Bcap J C D g a b c' := fun t_idx =>
      let p := (eqvM t_idx).1
      let idx := (eqvM t_idx).2
      ⟨⟨toSrc p idx, fun e aX sv hnz => by
          rw [hcoeff_toSrc] at hnz
          split_ifs at hnz with hsv
          · subst hsv
            have hs := hV_supp idx e aX hnz
            refine ⟨hs.1, hs.2.2.1, by simp; omega, ?_⟩
            fin_cases i <;> simp [otherBlock]
          · exact (hnz rfl).elim⟩,
        fun r hr => by
          have hhasse : sourceHasse3Ring i r (toSrc p idx) =
              if r ≤ p.1 then
                (p.1.choose r : F) • (MvPolynomial.map (Polynomial.mapRingHom (MvPolynomial.C (R := F))) (V idx) *
                  MvPolynomial.C (Polynomial.C (MvPolynomial.X i ^ (p.1 - r))))
              else 0 := by
            apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro aX; apply MvPolynomial.ext; intro sv
            change (((sourceHasse3Ring i r (toSrc p idx)).coeff e).coeff aX).coeff sv = _
            rw [coeff_sourceHasse3Ring]
            have hsc : (((toSrc p idx).coeff e).coeff aX) =
                (((V idx).coeff e).coeff aX) • (MvPolynomial.X i ^ p.1 : Seed F) := by
              apply MvPolynomial.ext; intro sv'
              change sourceCoeff3 (toSrc p idx) e aX sv' = _
              rw [hcoeff_toSrc, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_smul,
                MvPolynomial.coeff_monomial, smul_eq_mul]
              by_cases h : sv' = Finsupp.single i p.1
              · rw [if_pos h, if_pos h.symm, mul_one]
              · rw [if_neg h, if_neg (Ne.symm h), mul_zero]
            rw [hsc, map_smul, MvPolynomial.coeff_smul, seedHasse_X_pow]
            split_ifs with hrp
            · rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, Polynomial.coeff_smul,
                MvPolynomial.coeff_smul, mul_comm _ (MvPolynomial.C _), MvPolynomial.coeff_C_mul,
                Polynomial.coeff_C_mul, MvPolynomial.coeff_map, Polynomial.coe_mapRingHom,
                Polynomial.coeff_map, mul_comm (MvPolynomial.X i ^ (p.1 - r)) (MvPolynomial.C _),
                MvPolynomial.C_mul', MvPolynomial.coeff_smul, smul_eq_mul,
                smul_eq_mul, smul_eq_mul, smul_eq_mul]
              ring
            · simp
          rw [hhasse]
          split_ifs with hrp
          · rw [map_smul, map_mul, Algebra.smul_def]
            refine dvd_mul_of_dvd_right (dvd_mul_of_dvd_left ?_ _) _
            have hres0 : residue i a b c' = 0 := by simp [ha0, residue]
            rw [hres0, map_zero, forward3Gen_zero_map_localJet]
            have h0ker := hvblk_ker (eqvSig idx).1 (eqvSig idx).2 0 (Nat.zero_le g)
            have hhasse0 : hasseY3 0 (V idx) = V idx := by
              conv_lhs => rw [(V idx).as_sum, map_sum]
              conv_rhs => rw [(V idx).as_sum]
              apply Finset.sum_congr rfl; intro e _
              rw [hasseY3_monomial]; simp [Finsupp.single_zero]
            rw [hhasse0] at h0ker
            exact fwdX3_C_dvd_of_localTrunc3_zero (algebraMap F (SeedFrac F)) L (V idx) h0ker
          · simp⟩
    refine ⟨m, vecs, by dsimp only [m, s]; omega, ?_, ?_⟩
    · rw [linearIndependent_simplePoleKer3_iff]
      intro cf hc' t_idx
      set p := (eqvM t_idx).1
      have hV0 : ∑ idx : Fin s, cf (eqvM.symm (p, idx)) • V idx = 0 := by
        apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro aX
        rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff,
          show ((0 : JetPolys3 F).coeff e).coeff aX = 0 from by simp]
        have hval := congrArg (fun P : SimplePoleKer3 F i A L Bcap J C D g a b c' =>
          sourceCoeff3 P.1.1 e aX (Finsupp.single i p.1)) hc'
        simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero, sourceCoeff3,
          MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, Polynomial.finsetSum_coeff,
          Polynomial.coeff_smul, smul_eq_mul] at hval
        rw [show (((0 : TrueSource3 F).coeff e).coeff aX).coeff (Finsupp.single i p.1) = 0 from by simp] at hval
        rw [← hval, ← Equiv.sum_comp eqvM.symm, Fintype.sum_prod_type, Finset.sum_eq_single p]
        · apply Finset.sum_congr rfl; intro idx _
          rw [MvPolynomial.coeff_smul, Polynomial.coeff_smul, smul_eq_mul]
          congr 1
          change ((V idx).coeff e).coeff aX =
            sourceCoeff3 (toSrc (eqvM (eqvM.symm (p, idx))).1 (eqvM (eqvM.symm (p, idx))).2) e aX (Finsupp.single i p.1)
          rw [Equiv.apply_symm_apply, hcoeff_toSrc, if_pos rfl]
        · intro p' _ hpne
          apply Finset.sum_eq_zero; intro idx _
          change cf (eqvM.symm (p', idx)) *
            sourceCoeff3 (toSrc (eqvM (eqvM.symm (p', idx))).1 (eqvM (eqvM.symm (p', idx))).2) e aX (Finsupp.single i p.1) = 0
          rw [Equiv.apply_symm_apply, hcoeff_toSrc]
          have hne : Finsupp.single i p.1 ≠ Finsupp.single i p'.1 := fun h =>
            hpne (Fin.ext (by simpa using (congrArg (fun f : Exponent => f i) h).symm))
          rw [if_neg hne, mul_zero]
        · intro h'; exact (h' (Finset.mem_univ _)).elim
      have h0 := Fintype.linearIndependent_iff.mp hV_li _ hV0 (eqvM t_idx).2
      rw [show (p, (eqvM t_idx).2) = eqvM t_idx from Prod.eta _, Equiv.symm_apply_apply] at h0
      exact h0
    · intro t_idx e aX sv hnz
      change sourceCoeff3 (toSrc (eqvM t_idx).1 (eqvM t_idx).2) e aX sv ≠ 0 at hnz
      rw [hcoeff_toSrc] at hnz
      split_ifs at hnz with hsv
      · exact (hV_supp (eqvM t_idx).2 e aX hnz).2.2.2
      · exact (hnz rfl).elim
  · let GradeRows : Finset ((Fin 4 →₀ ℕ) × ℕ) :=
      ((quadBoxFinset Bcap J C D) ×ˢ (Finset.range L)).filter
        (fun ea => ea.2 + J = k.1 + quadJetOrder ea.1)
    let M : Fin s → GradeRows → Polynomial F := fun idx r =>
      translateYNegCoeff3 (V idx) r.1.1 r.1.2
    have hnzM : ∃ σ : Fin s ↪ GradeRows, (Matrix.of fun idx j => M idx (σ j)).det ≠ 0 := by
      have hli0 : LinearIndependent F (fun idx : Fin s => fun r : GradeRows => (M idx r).eval 0) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        apply Fintype.linearIndependent_iff.mp hV_li c
        apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro aX
        rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff,
          show ((0 : JetPolys3 F).coeff e).coeff aX = 0 from by simp]
        by_cases hmem : (e, aX) ∈ GradeRows
        · have h0 := congrFun hc ⟨(e, aX), hmem⟩
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, M,
            translateYNegCoeff3_eval_zero] at h0
          simpa [MvPolynomial.coeff_smul, Polynomial.coeff_smul] using h0
        · apply Finset.sum_eq_zero; intro idx _
          rw [MvPolynomial.coeff_smul, Polynomial.coeff_smul, smul_eq_mul]
          have h0 : ((V idx).coeff e).coeff aX = 0 := by
            by_contra hnz
            have hs := hV_supp idx e aX hnz
            exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨mem_quadBoxFinset_iff.mpr hs.1, Finset.mem_range.mpr hs.2.2.1⟩, hs.2.2.2⟩)
          rw [h0, mul_zero]
      obtain ⟨σ, hσ⟩ := exists_det_ne_zero_of_linearIndependent _ hli0
      refine ⟨σ, fun h0 => hσ ?_⟩
      have hmap := RingHom.map_det (Polynomial.evalRingHom (0 : F)) (Matrix.of fun idx j => M idx (σ j))
      rw [h0, map_zero] at hmap
      simpa [Matrix.map] using hmap.symm
    have hM_deg (idx : Fin s) (r : GradeRows) :
        (M idx r).natDegree ≤ degV idx - quadGrade r.1.1 ∧
        (degV idx < quadGrade r.1.1 → M idx r = 0) := by
      unfold M translateYNegCoeff3
      constructor
      · refine (Polynomial.natDegree_sum_le _ _).trans ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le _, fun d hd => ?_⟩
        dsimp only [Function.comp_apply]
        split_ifs with h
        · by_cases hnz : ((V idx).coeff d).coeff r.1.2 = 0
          · simp [hnz]
          · have hs := hV_supp idx d r.1.2 hnz
            have hsub : d 0 - r.1.1 0 = degV idx - quadGrade r.1.1 := by
              have hq := hs.2.1; unfold quadGrade at hq ⊢; omega
            rw [hsub]
            exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le _)
        · simp
      · intro hlt
        apply Finset.sum_eq_zero; intro d hd
        split_ifs with h
        · by_cases hnz : ((V idx).coeff d).coeff r.1.2 = 0
          · simp [hnz]
          · have hs := hV_supp idx d r.1.2 hnz
            have hq := hs.2.1; unfold quadGrade at hq hlt; omega
        · rfl
    have hdegM (σ : Fin s ↪ GradeRows) :
        (Matrix.of fun idx j => M idx (σ j)).det.natDegree ≤ gradeG3 Bcap J C D L g k.1 := by
      rw [Matrix.det_apply]
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun π _ => ?_⟩
      dsimp only [Function.comp_apply]
      rw [Units.smul_def, zsmul_eq_mul,
        show ((π.sign : ℤ) : Polynomial F) = Polynomial.C ((π.sign : ℤ) : F) from by simp]
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      by_cases hvalid : ∀ j : Fin s, quadGrade (σ j).1.1 ≤ degV (π j)
      · have hprod_le : (∏ j : Fin s, M (π j) (σ j)).natDegree ≤
            ∑ j : Fin s, (degV (π j) - quadGrade (σ j).1.1) :=
          (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun j _ => (hM_deg (π j) (σ j)).1)
        have hsum_degV : ∑ j : Fin s, degV (π j) = gradeNum3 Bcap J C D L g k.1 := by
          rw [Equiv.sum_comp π degV, ← Equiv.sum_comp eqvSig.symm]
          simp only [degV, Equiv.apply_symm_apply]
          rw [Fintype.sum_sigma]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
          exact Fin.sum_univ_eq_sum_range (fun q => q * uCount3 J C D L g q k.1) (Bcap + 1)
        have hsum_degR : greedyFill (fun q => cCount3 J C D L q k.1) Bcap s ≤
            ∑ j : Fin s, quadGrade (σ j).1.1 := by
          apply greedyFill_le_inj Bcap (fun r : GradeRows => quadGrade r.1.1)
          · intro r
            have hr := (Finset.mem_product.mp (Finset.mem_filter.mp r.2).1).1
            exact (mem_quadBoxFinset_iff.mp hr).1
          · intro q hqB
            let proj : GradeRows → ℕ × ℕ × ℕ := fun r => (r.1.1 1, r.1.1 2, r.1.1 3)
            refine Finset.card_le_card_of_injOn proj ?_ ?_
            · intro r hr
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr
              have hrf := Finset.mem_filter.mp r.2
              have hrp := Finset.mem_product.mp hrf.1
              have hbox := mem_quadBoxFinset_iff.mp hrp.1
              have haL := Finset.mem_range.mp hrp.2
              have hgr := hrf.2
              unfold QuadBox quadGrade quadJetOrder at hbox
              unfold quadJetOrder at hgr
              unfold quadGrade at hr
              simp only [Finset.mem_coe, colsFinset3, Finset.mem_filter, Finset.mem_product,
                Finset.mem_range, proj]
              exact ⟨⟨by omega, by omega, by omega⟩, by omega, by omega, by omega, by omega⟩
            · intro r1 hr1 r2 hr2 hproj
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
              have h1 := (Finset.mem_filter.mp r1.2).2
              have h2 := (Finset.mem_filter.mp r2.2).2
              have hp1 := congrArg Prod.fst hproj
              have hp2 := congrArg (fun x : ℕ × ℕ × ℕ => x.2.1) hproj
              have hp3 := congrArg (fun x : ℕ × ℕ × ℕ => x.2.2) hproj
              dsimp only [proj] at hp1 hp2 hp3
              unfold quadGrade at hr1 hr2
              unfold quadJetOrder at h1 h2
              apply Subtype.ext; apply Prod.ext
              · ext idx'; fin_cases idx'
                · change r1.1.1 0 = r2.1.1 0; omega
                · exact hp1
                · exact hp2
                · exact hp3
              · omega
        have hsub_sum : ∑ j : Fin s, (degV (π j) - quadGrade (σ j).1.1) +
            ∑ j : Fin s, quadGrade (σ j).1.1 = ∑ j : Fin s, degV (π j) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hvalid j)
        unfold gradeG3
        dsimp only [Matrix.of_apply, s] at hprod_le hsum_degV hsum_degR hsub_sum ⊢
        omega
      · push_neg at hvalid
        obtain ⟨j0, hj0⟩ := hvalid
        have h0 : ∏ j : Fin s, M (π j) (σ j) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j0) ((hM_deg (π j0) (σ j0)).2 hj0)
        simp [h0]
    obtain ⟨N, hNspan, hNli, hNdeg⟩ := poly_column_reduction M hnzM hdegM
    choose cN hcN using hNspan
    let ShiftIdx := Σ idx : Fin s, Fin (A + 1 - colDeg (N idx))
    let m := Fintype.card ShiftIdx
    let eqvM : Fin m ≃ ShiftIdx := (Fintype.equivFinOfCardEq rfl).symm
    have hm_ge : (A + 1) * s - gradeG3 Bcap J C D L g k.1 ≤ m := by
      have h1 := nat_sub_sum_ge A (fun idx : Fin s => colDeg (N idx))
      rw [mul_comm s (A + 1)] at h1
      have hcard : m = ∑ idx : Fin s, (A + 1 - colDeg (N idx)) := by
        simp [m, ShiftIdx, Fintype.card_sigma]
      omega
    let polyEntryOf (x : ShiftIdx) (e : Fin 4 →₀ ℕ) (aX : ℕ) : Polynomial F :=
      if h : (e, aX) ∈ GradeRows then Polynomial.X ^ (x.2 : ℕ) * N x.1 ⟨(e, aX), h⟩ else 0
    have hpoly_deg (x : ShiftIdx) (e : Fin 4 →₀ ℕ) (aX : ℕ) : (polyEntryOf x e aX).natDegree ≤ A := by
      dsimp only [polyEntryOf]
      split_ifs with h
      · have h1 := Polynomial.natDegree_mul_le (p := Polynomial.X ^ (x.2 : ℕ)) (q := N x.1 ⟨(e, aX), h⟩)
        have h2 := Polynomial.natDegree_X_pow_le (R := F) (x.2 : ℕ)
        have h3 := natDegree_le_colDeg (N x.1) ⟨(e, aX), h⟩
        have h4 : (x.2 : ℕ) < A + 1 - colDeg (N x.1) := x.2.2
        omega
      · simp
    let toSrc (x : ShiftIdx) : TrueSource3 F :=
      ∑ r ∈ GradeRows,
        MvPolynomial.monomial r.1 (Polynomial.monomial r.2
          (embedUnivarSeed i (mobiusHomog A a b c' (polyEntryOf x r.1 r.2))))
    have htoSrc_coeff (x : ShiftIdx) (e : Fin 4 →₀ ℕ) (aX : ℕ) :
        ((toSrc x).coeff e).coeff aX = embedUnivarSeed i (mobiusHomog A a b c' (polyEntryOf x e aX)) := by
      dsimp only [toSrc]
      rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
      by_cases h : (e, aX) ∈ GradeRows
      · rw [Finset.sum_eq_single (e, aX)]
        · simp
        · intro r _ hrne
          by_cases h1 : r.1 = e
          · have h2 : r.2 ≠ aX := fun h2 => hrne (Prod.ext h1 h2)
            simp [MvPolynomial.coeff_monomial, h1, Polynomial.coeff_monomial, Finsupp.single_apply, h2]
          · simp [MvPolynomial.coeff_monomial, h1]
        · intro h'; exact (h' h).elim
      · rw [Finset.sum_eq_zero]
        · simp [polyEntryOf, h, mobiusHomog, embedUnivarSeed]
        · intro r hr
          have hrne : r ≠ (e, aX) := fun heq => h (heq ▸ hr)
          by_cases h1 : r.1 = e
          · have h2 : r.2 ≠ aX := fun h2 => hrne (Prod.ext h1 h2)
            simp [MvPolynomial.coeff_monomial, h1, Polynomial.coeff_monomial, Finsupp.single_apply, h2]
          · simp [MvPolynomial.coeff_monomial, h1]
    have htoSrc_slice (x : ShiftIdx) : toSrc x ∈ SingleSeedSlice3 F i A L Bcap J C D := by
      intro e aX sv hnz
      change (((toSrc x).coeff e).coeff aX).coeff sv ≠ 0 at hnz
      rw [htoSrc_coeff, embedUnivarSeed_coeff] at hnz
      split_ifs at hnz with ho
      · have hmem : (e, aX) ∈ GradeRows := by
          by_contra hnot; simp [polyEntryOf, hnot, mobiusHomog] at hnz
        have hdeg_mob := mobiusHomog_natDegree_le A a b c' (polyEntryOf x e aX)
        have hsv : sv i ≤ A := by
          by_contra hgt; push_neg at hgt
          exact hnz (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_mob hgt))
        have hgr := Finset.mem_filter.mp hmem
        have hp := Finset.mem_product.mp hgr.1
        exact ⟨mem_quadBoxFinset_iff.mp hp.1, Finset.mem_range.mp hp.2, hsv, ho⟩
      · exact (hnz rfl).elim
    have htoSrc_ker (x : ShiftIdx) :
        (⟨toSrc x, htoSrc_slice x⟩ : SingleSeedSlice3 F i A L Bcap J C D) ∈
          SimplePoleKer3 F i A L Bcap J C D g a b c' := by
      apply mobius_centered_mem_ker3 i A L Bcap g a b c' hb V
        (fun idx e he => by
          obtain ⟨aX, haX⟩ : ∃ aX, ((V idx).coeff e).coeff aX ≠ 0 := by
            by_contra! hall; apply MvPolynomial.mem_support_iff.mp he
            apply Polynomial.ext; intro aX; simpa using hall aX
          have hs := hV_supp idx e aX haX
          have hB := (eqvSig idx).1.2; have hq := hs.2.1; unfold quadGrade at hq
          dsimp only [degV] at hq; omega)
        (fun idx r hr => hvblk_ker (eqvSig idx).1 (eqvSig idx).2 r hr)
        (fun idx => Polynomial.X ^ (x.2 : ℕ) * cN x.1 idx)
        (polyEntryOf x) (hpoly_deg x) (toSrc x) (htoSrc_coeff x)
      intro R _ _ u0 y z v w base hbase
      have hsum_GR :
          ∑ e ∈ (toSrc x).support, ∑ aX ∈ ((toSrc x).coeff e).support,
            Polynomial.aeval u0 (polyEntryOf x e aX) * base (Polynomial.monomial aX 1) *
              y ^ e 0 * z ^ e 1 * v ^ e 2 * w ^ e 3 =
          ∑ r ∈ GradeRows,
            Polynomial.aeval u0 (polyEntryOf x r.1 r.2) * base (Polynomial.monomial r.2 1) *
              y ^ r.1 0 * z ^ r.1 1 * v ^ r.1 2 * w ^ r.1 3 := by
        let S_sup := (toSrc x).support.biUnion fun e => ((toSrc x).coeff e).support.image fun aX => (e, aX)
        have hsub : S_sup ⊆ GradeRows := by
          intro r hr
          simp only [S_sup, Finset.mem_biUnion, Finset.mem_image] at hr
          obtain ⟨e, _, aX, haX, rfl⟩ := hr
          by_contra hnot
          apply Polynomial.mem_support_iff.mp haX
          rw [htoSrc_coeff]; simp [polyEntryOf, hnot, mobiusHomog, embedUnivarSeed]
        have hL : ∑ e ∈ (toSrc x).support, ∑ aX ∈ ((toSrc x).coeff e).support,
            Polynomial.aeval u0 (polyEntryOf x e aX) * base (Polynomial.monomial aX 1) *
              y ^ e 0 * z ^ e 1 * v ^ e 2 * w ^ e 3 =
            ∑ r ∈ S_sup,
              Polynomial.aeval u0 (polyEntryOf x r.1 r.2) * base (Polynomial.monomial r.2 1) *
                y ^ r.1 0 * z ^ r.1 1 * v ^ r.1 2 * w ^ r.1 3 := by
          unfold S_sup
          rw [Finset.sum_biUnion]
          · apply Finset.sum_congr rfl; intro e _
            rw [Finset.sum_image]
            intro a1 _ a2 _ h; exact congrArg Prod.snd h
          · intro e1 _ e2 _ hne
            change Disjoint _ _; rw [Finset.disjoint_left]
            intro r h1 h2; simp only [Finset.mem_image] at h1 h2
            obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, heq⟩ := h2
            exact hne (congrArg Prod.fst heq).symm
        rw [hL]
        refine Finset.sum_subset hsub fun r hr hnot => ?_
        have h0 : ((toSrc x).coeff r.1).coeff r.2 = 0 := by
          by_contra hnz; apply hnot
          simp only [S_sup, Finset.mem_biUnion, Finset.mem_image]
          exact ⟨r.1, MvPolynomial.mem_support_iff.mpr fun h => hnz (by simp [h]),
            r.2, Polynomial.mem_support_iff.mpr hnz, rfl⟩
        rw [htoSrc_coeff] at h0
        have hp0 : polyEntryOf x r.1 r.2 = 0 := by
          have hmob0 : mobiusHomog A a b c' (polyEntryOf x r.1 r.2) = mobiusHomog A a b c' 0 := by
            apply embedUnivarSeed_injective i
            rw [h0]; simp [mobiusHomog, embedUnivarSeed]
          exact mobiusHomog_injective A ha0 hb c' (hpoly_deg x r.1 r.2) (by simp) hmob0
        rw [hp0, map_zero, zero_mul, zero_mul, zero_mul, zero_mul, zero_mul]
      rw [hsum_GR]
      have hterm (r : (Fin 4 →₀ ℕ) × ℕ) (hr : r ∈ GradeRows) :
          Polynomial.aeval u0 (polyEntryOf x r.1 r.2) * base (Polynomial.monomial r.2 1) *
            y ^ r.1 0 * z ^ r.1 1 * v ^ r.1 2 * w ^ r.1 3 =
          ∑ idx : Fin s,
            Polynomial.aeval u0 (Polynomial.X ^ (x.2 : ℕ) * cN x.1 idx) *
              (Polynomial.aeval u0 (translateYNegCoeff3 (V idx) r.1 r.2) *
                base (Polynomial.monomial r.2 1) *
                  y ^ r.1 0 * z ^ r.1 1 * v ^ r.1 2 * w ^ r.1 3) := by
        simp only [polyEntryOf, dif_pos hr, hcN x.1 ⟨r, hr⟩, Finset.mul_sum, map_sum,
          map_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro idx _; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro idx _
      rw [← Finset.mul_sum]
      congr 1
      apply translateYNegCoeff3_eval_identity (V idx) GradeRows _ u0 y z v w base hbase
      intro d hd aX haX m hm
      have hs := hV_supp idx d aX (Polynomial.mem_support_iff.mp haX)
      have hdQ := hs.1; unfold QuadBox quadGrade quadJetOrder at hdQ
      have hgr := hs.2.2.2; unfold quadJetOrder at hgr
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_quadBoxFinset_iff.mpr ?_,
        Finset.mem_range.mpr hs.2.2.1⟩, ?_⟩
      · unfold QuadBox quadGrade quadJetOrder
        simp only [jetMon4_zero, jetMon4_one, jetMon4_two, jetMon4_three]
        exact ⟨by omega, hdQ.2.1, hdQ.2.2.1, hdQ.2.2.2⟩
      · unfold quadJetOrder
        simp only [jetMon4_one, jetMon4_two, jetMon4_three]
        exact hgr
    let vecs : Fin m → SimplePoleKer3 F i A L Bcap J C D g a b c' := fun t_idx =>
      ⟨⟨toSrc (eqvM t_idx), htoSrc_slice (eqvM t_idx)⟩, htoSrc_ker (eqvM t_idx)⟩
    refine ⟨m, vecs, hm_ge, ?_, ?_⟩
    · have hli_shift := reduced_shifts_linearIndependent (B := A) N hNli
      rw [linearIndependent_simplePoleKer3_iff]
      intro cf hc' t_idx
      have hrel : ∑ x : ShiftIdx, cf (eqvM.symm x) • (fun r : GradeRows => Polynomial.X ^ (x.2 : ℕ) * N x.1 r) = 0 := by
        funext r
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply]
        have hdeg_sum : (∑ x : ShiftIdx, cf (eqvM.symm x) • (Polynomial.X ^ (x.2 : ℕ) * N x.1 r)).natDegree ≤ A := by
          refine (Polynomial.natDegree_sum_le _ _).trans ?_
          rw [Finset.fold_max_le]
          refine ⟨Nat.zero_le _, fun x _ => ?_⟩
          dsimp only [Function.comp_apply]
          have h1 := Polynomial.natDegree_smul_le (cf (eqvM.symm x)) (Polynomial.X ^ (x.2 : ℕ) * N x.1 r)
          have h2 := hpoly_deg x r.1.1 r.1.2
          simp only [polyEntryOf, dif_pos r.2] at h2
          exact h1.trans h2
        apply mobiusHomog_injective A ha0 hb c' hdeg_sum (by simp)
        apply embedUnivarSeed_injective i
        have hval := congrArg (fun P : SimplePoleKer3 F i A L Bcap J C D g a b c' =>
          ((P.1.1.coeff r.1.1).coeff r.1.2)) hc'
        simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero, MvPolynomial.coeff_sum,
          MvPolynomial.coeff_smul, Polynomial.finsetSum_coeff, Polynomial.coeff_smul] at hval
        rw [show ((0 : TrueSource3 F).coeff r.1.1).coeff r.1.2 = 0 from by simp] at hval
        have hmob_sum : mobiusHomog A a b c' (∑ x : ShiftIdx, cf (eqvM.symm x) • (Polynomial.X ^ (x.2 : ℕ) * N x.1 r)) =
            ∑ x : ShiftIdx, cf (eqvM.symm x) • mobiusHomog A a b c' (polyEntryOf x r.1.1 r.1.2) := by
          have hadd : ∀ s0 : Finset ShiftIdx,
              mobiusHomog A a b c' (∑ x ∈ s0, cf (eqvM.symm x) • (Polynomial.X ^ (x.2 : ℕ) * N x.1 r)) =
                ∑ x ∈ s0, cf (eqvM.symm x) • mobiusHomog A a b c' (Polynomial.X ^ (x.2 : ℕ) * N x.1 r) := by
            intro s0; induction s0 using Finset.induction_on with
            | empty => simp [mobiusHomog]
            | insert x s0 hx ih =>
              rw [Finset.sum_insert hx, mobiusHomog_add, mobiusHomog_smul, ih, Finset.sum_insert hx]
          rw [hadd]
          apply Finset.sum_congr rfl; intro x _; simp [polyEntryOf, dif_pos r.2]
        rw [hmob_sum, show mobiusHomog A a b c' 0 = 0 from by simp [mobiusHomog],
          show embedUnivarSeed i (0 : Polynomial F) = 0 from by simp [embedUnivarSeed],
          show embedUnivarSeed i (∑ x : ShiftIdx, cf (eqvM.symm x) • mobiusHomog A a b c' (polyEntryOf x r.1.1 r.1.2)) =
            ∑ x : ShiftIdx, cf (eqvM.symm x) • embedUnivarSeed i (mobiusHomog A a b c' (polyEntryOf x r.1.1 r.1.2)) from by
            simp only [embedUnivarSeed, map_sum, map_smul]]
        rw [← hval, ← Equiv.sum_comp eqvM.symm]
        apply Finset.sum_congr rfl; intro x _
        congr 1
        change embedUnivarSeed i (mobiusHomog A a b c' (polyEntryOf x r.1.1 r.1.2)) =
          ((toSrc (eqvM (eqvM.symm x))).coeff r.1.1).coeff r.1.2
        rw [Equiv.apply_symm_apply, htoSrc_coeff]
      have h0 := Fintype.linearIndependent_iff.mp hli_shift _ hrel (eqvM t_idx)
      rw [Equiv.symm_apply_apply] at h0
      exact h0
    · intro t_idx e aX sv hnz
      change (((toSrc (eqvM t_idx)).coeff e).coeff aX).coeff sv ≠ 0 at hnz
      rw [htoSrc_coeff] at hnz
      have hmem : (e, aX) ∈ GradeRows := by
        by_contra hnot; simp [polyEntryOf, hnot, mobiusHomog, embedUnivarSeed] at hnz
      exact (Finset.mem_filter.mp hmem).2

set_option maxSynthPendingDepth 16 in
/-- **Order-3 Local Simple-Pole Kernel Dimension Lower Bound (`simple_pole_kernel_finrank_ge3`):**
Over ANY field `F`, for ANY `a, b, c' : F` with `b ≠ 0`, the simple-pole Hasse kernel
`SimplePoleKer3 F i A L Bcap J C D g a b c'` inside `SingleSeedSlice3 F i A L Bcap J C D`
has `F`-dimension at least `(A + 1) * pluckerU3 Bcap J C D L g - pluckerG3 Bcap J C D L g`. -/
theorem simple_pole_kernel_finrank_ge3 (F : Type) [Field F] (i : Fin 2)
    (A L Bcap J C D g : ℕ) (a b c' : F) (hb : b ≠ 0) :
    (A + 1) * pluckerU3 Bcap J C D L g - pluckerG3 Bcap J C D L g ≤
      Module.finrank F (SimplePoleKer3 F i A L Bcap J C D g a b c') := by
  classical
  choose mG vecsG hmG hliG hsuppG using fun k : Fin (J + L) =>
    simple_pole_grade_kernel_ge3 F i A L Bcap J C D g a b c' hb k
  let AllIdx := Σ k : Fin (J + L), Fin (mG k)
  let allVecs : AllIdx → SimplePoleKer3 F i A L Bcap J C D g a b c' := fun p => vecsG p.1 p.2
  let toAmb : SimplePoleKer3 F i A L Bcap J C D g a b c' →ₗ[F] TrueSource3 F :=
    (SingleSeedSlice3 F i A L Bcap J C D).subtype.comp
      (SimplePoleKer3 F i A L Bcap J C D g a b c').subtype
  have hli_amb : LinearIndependent F (toAmb ∘ allVecs) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p
    have hk0 : ∑ j : Fin (mG p.1), c ⟨p.1, j⟩ • toAmb (vecsG p.1 j) = 0 := by
      apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro aX; apply MvPolynomial.ext; intro sv
      rw [show (((∑ j : Fin (mG p.1), c ⟨p.1, j⟩ • toAmb (vecsG p.1 j)).coeff e).coeff aX).coeff sv =
          ∑ j : Fin (mG p.1), c ⟨p.1, j⟩ * sourceCoeff3 (vecsG p.1 j).1.1 e aX sv from by
        simp only [toAmb, LinearMap.comp_apply, Submodule.coe_subtype, sourceCoeff3, MvPolynomial.coeff_sum,
          MvPolynomial.coeff_smul, Polynomial.finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul]]
      rw [show (((0 : TrueSource3 F).coeff e).coeff aX).coeff sv = 0 from by simp]
      by_cases hgr : aX + J = p.1.1 + quadJetOrder e
      · have hval := congrArg (fun P : TrueSource3 F => sourceCoeff3 P e aX sv) hc
        rw [show sourceCoeff3 (∑ q : AllIdx, c q • (toAmb ∘ allVecs) q) e aX sv =
            ∑ q : AllIdx, c q * sourceCoeff3 (vecsG q.1 q.2).1.1 e aX sv from by
          simp only [sourceCoeff3, Function.comp_apply, toAmb, LinearMap.comp_apply,
            Submodule.coe_subtype, allVecs, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
            Polynomial.finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul]] at hval
        rw [show sourceCoeff3 (0 : TrueSource3 F) e aX sv = 0 from by simp [sourceCoeff3]] at hval
        rw [Fintype.sum_sigma, Finset.sum_eq_single p.1] at hval
        · exact hval
        · intro k' _ hkne
          apply Finset.sum_eq_zero; intro j _
          have h0 : sourceCoeff3 (vecsG k' j).1.1 e aX sv = 0 := by
            by_contra hnz
            exact hkne (Fin.ext (by have := hsuppG k' j e aX sv hnz; omega))
          rw [h0, mul_zero]
        · intro h'; exact (h' (Finset.mem_univ _)).elim
      · apply Finset.sum_eq_zero; intro j _
        have h0 : sourceCoeff3 (vecsG p.1 j).1.1 e aX sv = 0 := by
          by_contra hnz; exact hgr (hsuppG p.1 j e aX sv hnz)
        rw [h0, mul_zero]
    have hker_toAmb : LinearMap.ker toAmb = ⊥ := by
      rw [LinearMap.ker_eq_bot]
      intro x y h; exact Subtype.ext (Subtype.ext h)
    have hliG_amb : LinearIndependent F (fun j => toAmb (vecsG p.1 j)) :=
      (hliG p.1).map' toAmb hker_toAmb
    exact Fintype.linearIndependent_iff.mp hliG_amb (fun j => c ⟨p.1, j⟩) hk0 p.2
  have hli_all : LinearIndependent F allVecs := hli_amb.of_comp toAmb
  haveI : Module.Finite F (SingleSeedSlice3 F i A L Bcap J C D) :=
    finite_singleSeedSlice3 F i A L Bcap J C D
  haveI : IsNoetherian F (SingleSeedSlice3 F i A L Bcap J C D) :=
    isNoetherian_of_isNoetherianRing_of_finite F _
  haveI : Module.Finite F (SimplePoleKer3 F i A L Bcap J C D g a b c') :=
    Module.Finite.of_injective (SimplePoleKer3 F i A L Bcap J C D g a b c').subtype Subtype.val_injective
  have hcard_le : Fintype.card AllIdx ≤ Module.finrank F (SimplePoleKer3 F i A L Bcap J C D g a b c') :=
    hli_all.fintype_card_le_finrank
  have hsum_ge : (A + 1) * pluckerU3 Bcap J C D L g - pluckerG3 Bcap J C D L g ≤ Fintype.card AllIdx := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    have h1 : ∑ k : Fin (J + L), ((A + 1) * gradeU3 Bcap J C D L g k.1 - gradeG3 Bcap J C D L g k.1) ≤
        ∑ k : Fin (J + L), mG k :=
      Finset.sum_le_sum fun k _ => hmG k
    have h2 : ∑ k : Fin (J + L), ((A + 1) * gradeU3 Bcap J C D L g k.1) ≤
        (∑ k : Fin (J + L), ((A + 1) * gradeU3 Bcap J C D L g k.1 - gradeG3 Bcap J C D L g k.1)) +
        ∑ k : Fin (J + L), gradeG3 Bcap J C D L g k.1 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ => by omega
    have hU : ∑ k : Fin (J + L), ((A + 1) * gradeU3 Bcap J C D L g k.1) =
        (A + 1) * pluckerU3 Bcap J C D L g := by
      rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range]; rfl
    have hG : ∑ k : Fin (J + L), gradeG3 Bcap J C D L g k.1 = pluckerG3 Bcap J C D L g := by
      rw [Fin.sum_univ_eq_sum_range]; rfl
    omega
  exact hsum_ge.trans hcard_le

end SimplePoleKer3Sec

end

end Koala7065.QuadPlucker

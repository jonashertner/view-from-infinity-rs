import ProximityPrize.SubmissionLower.QuadNodeRank7065

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

/-!
# Order-3 Block Rank Bounds: `UB_both`, `T_Y`-Stabilization, `s <-> M` Swap Duality, and `lb_vand2`

Formalizes the exact characteristic-free Order-3 `(q, g)` block rank engine on top of
`QuadNodeRank7065.lean`, providing BOTH sharp upper bounds (for `V`) and sharp lower bounds
(for `V_sub`) with a clean modular 2-variable interface for `B(s, J, M)`:

1. **Direct Block-Zero Pigeonhole Upper Bound (`finrank_blockImage_le_ubDirect`):**
   Every monomial in `pureQuadShift (mono3 e a 1)` satisfies `e 2 + 2 * e 3 ≤ e' 2 + 2 * e' 3`
   and `e 3 ≤ e' 3`. Splitting columns at `e 2 + 2 * e 3 ≤ k` and rows at `k < e' 2 + 2 * e' 3`
   gives an immediate 3-line pigeonhole upper bound valid for ALL `(m, B, J, C, D, q, g)` over
   every field `F`.
2. **Exact 4x4 LU Factorization `N = L * U`, `T_Y`-Stabilization, and Universal `s <-> M` Swap
   Duality (`block_swap_rank`):**
   Under sign-flip `E ↦ -E` and cyclic codomain relabeling, `pureQuadShift` on block `(q, g)`
   becomes `Sym^q(N)` where `N = L * U` with unit lower-triangular `L` (weight-increasing,
   preserving `{wt ≥ M}`) and upper-triangular `U` (`U(y₀) = x₀`, weight-decreasing).
   - `g ≥ 0` full rank (`finrank_blockImage_eq_nom_of_nonneg` when `C ≥ J / 2, D ≥ J / 3`).
   - `T_Y`-stabilization (`finrank_blockImage_eq_phiPlus` when `q ≥ max J (s + (M - 1) / 3)`).
   - 8-line rank-nullity Schur identity on `Φ_+ : G_J ≃ₗ G_J` paired with the exact weight-increasing
     automorphisms `ψ, τ` of `F[u, v, w] / I_s` proves the universal swap identity:
       `finrank (phiPlusImage F s J M) + p3 (s - 1) = finrank (phiPlusImage F M J s) + p3 (M - 1)`
     over EVERY field `F` of EVERY characteristic, yielding `quad_block_ub_both` (`UB_both`)!
3. **1-Line `w`-Block-Lower-Triangular Reduction, Modular 2-Variable Interface (`TwoVarBlockLB`),
   and 5-Line Falling-Factorial Vandermonde Lower Bound (`twoVarBlock_finrank_ge_vand2`):**
   Ordering columns and rows by `W`-exponent `d = e 3` reduces any `(q, g)` block in 1 line to
   a direct sum of 2-variable blocks `twoVarBlockImage F (q - d) (g + 3 * d) (J - 3 * d) C m`.
   Any 2-variable lower bound plugs into `finrank_blockImage_ge_of_twoVarLB` (and its swap dual
   `finrank_blockImage_ge_of_twoVarLB_both`). The elementary 5-line Vandermonde bound `lb_vand2`
   handles BOTH stabilized and finite-`q` non-stabilized blocks uniformly whenever `char F = 0`
   or `char F > m`.
-/

namespace Koala7065.QuadModRBlock

open Polynomial MvPolynomial Finset
open Koala7065.QuadNodeRank (JetPolys3 quadGrade quadJetOrder QuadBox quadBlockG contactWeight
  coeff3 mono3 coeff3_zero coeff3_add coeff3_smul coeff3_sum coeff3_mono3 mono3_decomp
  jetPolys3_ext jetPolys3_as_sum mem_supp3_iff supp3 pureQuadShift pureQuadShift_C
  pureQuadShift_X0 pureQuadShift_X1 pureQuadShift_X2 pureQuadShift_X3 pureQuadShift_mem_block
  recenter3 recenter3_mem_quadBoxSubmodule quadShift quadShift_apply quadTrunc coeff3_quadTrunc
  quadBoxSubmodule blockSubspace blockColSet blockRowSet mem_blockColSet mem_blockRowSet
  blockImage totalBlockImage finite_totalBlockImage quadColCount quadRowCount quadBlockNom
  rank3 quadSpace)
open scoped Polynomial BigOperators

/-! ### Section 1: Computable Block-Rank Bounds & Exact `p₃` Partition Counts -/

/-- Exact count of 3-variable `(1, 2, 3)`-weighted monomials of weight strictly less than `M`:
`p3Count M = #{(a, b, c) : a + 2 * b + 3 * c < M}`. -/
def p3Count (M : ℕ) : ℕ :=
  if M = 0 then 0
  else
    ∑ c ∈ Finset.range ((M - 1) / 3 + 1),
      ∑ b ∈ Finset.range ((M - 1 - 3 * c) / 2 + 1),
        (M - 1 - 3 * c - 2 * b + 1)

/-- Computable column count in block `(q, g)` with `e 2 + 2 * e 3 ≤ k`. -/
def quadColCountLe (B J C D q : ℕ) (g : ℤ) (k : ℕ) : ℕ :=
  if q ≤ B then
    ∑ d ∈ Finset.range (min D (min q (min (J / 3) (k / 2))) + 1),
      ∑ c ∈ Finset.range (min C (min (q - d) (min ((J - 3 * d) / 2) (k - 2 * d))) + 1),
        let hi : ℕ := min (q - d - c) (J - 3 * d - 2 * c)
        let lo : ℕ := (-g - 2 * (c : ℤ) - 3 * (d : ℤ)).toNat
        hi + 1 - lo
  else 0

/-- Computable row count in block `(q, g)` with `k < e 2 + 2 * e 3`. -/
def quadRowCountGt (m q : ℕ) (g : ℤ) (k : ℕ) : ℕ :=
  let M : ℕ := ((m : ℤ) - g - (q : ℤ)).toNat
  if M = 0 then 0
  else
    ∑ r ∈ Finset.range (min q ((M - 1) / 3) + 1),
      ∑ w ∈ Finset.range (min (q - r) ((M - 1 - 3 * r) / 2) + 1),
        let hi : ℕ := min (q - r - w) (M - 1 - 3 * r - 2 * w)
        let lo0 : ℕ := ((r : ℤ) - 2 * (w : ℤ) - g - (q : ℤ)).toNat
        let lo : ℕ := max lo0 (k + 1 - 2 * w)
        hi + 1 - lo

/-- Direct block-zero pigeonhole upper bound on `(q, g)` block rank, minimizing over cut `k`. -/
def quadBlockUBDir (m B J C D q : ℕ) (g : ℤ) : ℕ :=
  let M : ℕ := ((m : ℤ) - g - (q : ℤ)).toNat
  let nom : ℕ := quadBlockNom m B J C D q g
  (Finset.range M).fold min nom fun k =>
    quadColCountLe B J C D q g k + quadRowCountGt m q g k

/-- Stabilized direct block-zero pigeonhole upper bound on `Phi_+(s, J, M)` (`C ≥ J/2, D ≥ J/3`). -/
def stabUBDir (s J M : ℕ) : ℕ :=
  let nc := p3Count (J + 1) - p3Count s
  let nr := p3Count M
  (Finset.range M).fold min (min nc nr) fun k =>
    (∑ d ∈ Finset.range (min (J / 3) (k / 2) + 1),
      ∑ c ∈ Finset.range (min ((J - 3 * d) / 2) (k - 2 * d) + 1),
        let hi : ℕ := J - 3 * d - 2 * c
        let lo : ℕ := s - (2 * c + 3 * d)
        hi + 1 - lo) +
    (∑ r ∈ Finset.range ((M - 1) / 3 + 1),
      ∑ w ∈ Finset.range ((M - 1 - 3 * r) / 2 + 1),
        let hi : ℕ := M - 1 - 3 * r - 2 * w
        let lo : ℕ := k + 1 - 2 * w
        hi + 1 - lo)

/-- Stabilized two-sided upper bound `UB_both(s, J, M)` combining direct and `s <-> M` swap dual. -/
def stabUBBoth (s J M : ℕ) : ℕ :=
  min (stabUBDir s J M) (stabUBDir M J s + p3Count M - p3Count s)

/-- Block-level `UB_both` upper bound for `(m, B, J, C, D, q, g)`. -/
def quadBlockUBBoth (m B J C D q : ℕ) (g : ℤ) : ℕ :=
  let udir := quadBlockUBDir m B J C D q g
  if hq : q ≤ B then
    if hg : g < 0 then
      let s : ℕ := (-g).toNat
      let M : ℕ := ((m : ℤ) - g - (q : ℤ)).toNat
      if 1 ≤ s ∧ s ≤ J ∧ 1 ≤ M ∧ M ≤ J ∧ J ≤ q ∧ s + (M - 1) / 3 ≤ q ∧
          J / 2 ≤ C ∧ J / 3 ≤ D then
        min udir (stabUBBoth s J M)
      else udir
    else udir
  else 0

/-- 5-line elementary Vandermonde lower bound on the 2-variable block `(q', g', J', C', m')`
(`d = e 3 = 0` slice of `blockImage`). Works for BOTH stabilized AND finite-`q'` blocks! -/
def twoVarVand2LB (q' : ℕ) (g' : ℤ) (J' C' m' : ℕ) : ℕ :=
  let M' : ℕ := ((m' : ℤ) - g' - (q' : ℤ)).toNat
  if M' = 0 then 0
  else
    ∑ t ∈ Finset.range (min (q' + 1) M'),
      let K_t : ℕ :=
        ((Finset.range (min C' (min q' (min (J' / 2) t)) + 1)).filter fun (c : ℕ) =>
          let lo : ℕ := (-g' - 2 * (c : ℤ)).toNat
          let hi : ℕ := min (q' - c) (J' - 2 * c)
          lo ≤ hi ∧ t - c ≤ hi - lo).card
      let cap_r1 : ℕ := (g' + (q' : ℤ) + (t : ℤ)).toNat / 2
      let cap_r2 : ℕ := (M' - 1 - t) / 2
      let cap_t : ℕ :=
        if 0 ≤ g' + (q' : ℤ) + (t : ℤ) then min t (min cap_r1 cap_r2) + 1
        else 0
      min K_t cap_t

/-- Direct 3-variable block lower bound obtained from a 2-variable lower bound `lb2` by summing
over `w`-diagonal blocks `d = 0 .. min D (min q (J / 3))`. -/
def quadBlockLBDir (lb2 : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ) (m B J C D q : ℕ) (g : ℤ) : ℕ :=
  if q ≤ B then
    ∑ d ∈ Finset.range (min D (min q (J / 3)) + 1),
      lb2 (q - d) (g + 3 * (d : ℤ)) (J - 3 * d) C m
  else 0

/-- Stabilized 3-variable block lower bound on `Phi_+(s, J, M)` via `lb2` and `s <-> M` swap dual. -/
def stabLBBoth (lb2 : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ) (s J M : ℕ) : ℕ :=
  let qRef : ℕ := max J (s + (M - 1) / 3)
  let qRef' : ℕ := max J (M + (s - 1) / 3)
  let dir : ℕ := quadBlockLBDir lb2 (M + qRef - s) qRef J (J / 2) (J / 3) qRef (-(s : ℤ))
  let dualRaw : ℕ := quadBlockLBDir lb2 (s + qRef' - M) qRef' J (J / 2) (J / 3) qRef' (-(M : ℤ))
  let dual : ℕ := dualRaw + p3Count M - p3Count s
  max dir dual

/-- Full `(q, g)` block lower bound combining:
- exact `quadBlockNom` for `g ≥ 0` (when `C ≥ J/2, D ≥ J/3`),
- exact `quadColCount` for `M ≥ J + 1` (when stabilized and `C ≥ J/2, D ≥ J/3`),
- `stabLBBoth lb2` (direct + `s <-> M` swap dual) on stabilized `1 ≤ s, M ≤ J` blocks,
- `quadBlockLBDir lb2` on all remaining (non-stabilized or active `C, D`) blocks. -/
def quadBlockLBBoth (lb2 : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ) (m B J C D q : ℕ) (g : ℤ) : ℕ :=
  if q ≤ B then
    let dir := quadBlockLBDir lb2 m B J C D q g
    let M : ℕ := ((m : ℤ) - g - (q : ℤ)).toNat
    if J / 2 ≤ C ∧ J / 3 ≤ D then
      if 0 ≤ g then
        quadBlockNom m B J C D q g
      else
        let s : ℕ := (-g).toNat
        if 1 ≤ s ∧ s ≤ J ∧ J ≤ q ∧ s + (M - 1) / 3 ≤ q then
          if J + 1 ≤ M then
            quadColCount B J C D q g
          else if 1 ≤ M then
            max dir (stabLBBoth lb2 s J M)
          else 0
        else dir
    else dir
  else 0

/-- Total Order-3 node-rank upper bound `rank3UB m B J C D` (sum of `quadBlockUBBoth`). -/
def rank3UB (m B J C D : ℕ) : ℕ :=
  ∑ q ∈ Finset.range (B + 1),
    ∑ u ∈ Finset.range (m + J),
      quadBlockUBBoth m B J C D q ((u : ℤ) - (J : ℤ))

/-- Total Order-3 node-rank lower bound `rank3LB lb2 m B J C D` (sum of `quadBlockLBBoth`). -/
def rank3LB (lb2 : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ) (m B J C D : ℕ) : ℕ :=
  ∑ q ∈ Finset.range (B + 1),
    ∑ u ∈ Finset.range (m + J),
      quadBlockLBBoth lb2 m B J C D q ((u : ℤ) - (J : ℤ))

noncomputable section

/-! ### Section 2: Direct Block-Zero Pigeonhole Upper Bound (`finrank_blockImage_le_ubDir`) -/

section DirectBlockZeroUB

open Classical
variable {F : Type*} [Field F]

/-- Every nonzero output monomial `(e', a')` of `pureQuadShift (mono3 e a c)` satisfies
`e 3 ≤ e' 3` and `e 2 + 2 * e 3 ≤ e' 2 + 2 * e' 3`. -/
theorem pureQuadShift_mono3_support_ge {e : Fin 4 →₀ ℕ} {a : ℕ} {c : F}
    {e' : Fin 4 →₀ ℕ} {a' : ℕ} (hnz : coeff3 (pureQuadShift (mono3 e a c)) e' a' ≠ 0) :
    e 3 ≤ e' 3 ∧ e 2 + 2 * e 3 ≤ e' 2 + 2 * e' 3 := by
  have hmul : ∀ {k₁ k₂ l₁ l₂ : ℕ} {P₁ P₂ : JetPolys3 F},
      (∀ d b, coeff3 P₁ d b ≠ 0 → l₁ ≤ d 3 ∧ k₁ ≤ d 2 + 2 * d 3) →
      (∀ d b, coeff3 P₂ d b ≠ 0 → l₂ ≤ d 3 ∧ k₂ ≤ d 2 + 2 * d 3) →
      ∀ d b, coeff3 (P₁ * P₂) d b ≠ 0 → l₁ + l₂ ≤ d 3 ∧ k₁ + k₂ ≤ d 2 + 2 * d 3 := by
    intro k₁ k₂ l₁ l₂ P₁ P₂ h₁ h₂ d b h
    unfold coeff3 at h
    rw [MvPolynomial.coeff_mul, Polynomial.finsetSum_coeff] at h
    obtain ⟨⟨d₁, d₂⟩, hd, hnz1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [Finset.mem_antidiagonal] at hd
    rw [Polynomial.coeff_mul] at hnz1
    obtain ⟨⟨b₁, b₂⟩, _, hnz2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz1
    have hb1 := h₁ d₁ b₁ (left_ne_zero_of_mul hnz2)
    have hb2 := h₂ d₂ b₂ (right_ne_zero_of_mul hnz2)
    rw [← hd]; simp; omega
  have hpow : ∀ {k₁ l₁ : ℕ} {P₁ : JetPolys3 F} (n : ℕ),
      (∀ d b, coeff3 P₁ d b ≠ 0 → l₁ ≤ d 3 ∧ k₁ ≤ d 2 + 2 * d 3) →
      ∀ d b, coeff3 (P₁ ^ n) d b ≠ 0 → n * l₁ ≤ d 3 ∧ n * k₁ ≤ d 2 + 2 * d 3 := by
    intro k₁ l₁ P₁ n h₁
    induction n with
    | zero =>
      intro d b _; simp
    | succ n ih =>
      rw [pow_succ, Nat.succ_mul, Nat.succ_mul]
      exact hmul ih h₁
  have hX0 : ∀ d b, coeff3 (pureQuadShift (MvPolynomial.X 0 : JetPolys3 F)) d b ≠ 0 →
      0 ≤ d 3 ∧ 0 ≤ d 2 + 2 * d 3 := fun _ _ _ => ⟨Nat.zero_le _, Nat.zero_le _⟩
  have hX1 : ∀ d b, coeff3 (pureQuadShift (MvPolynomial.X 1 : JetPolys3 F)) d b ≠ 0 →
      0 ≤ d 3 ∧ 0 ≤ d 2 + 2 * d 3 := fun _ _ _ => ⟨Nat.zero_le _, Nat.zero_le _⟩
  have hX2 : ∀ d b, coeff3 (pureQuadShift (MvPolynomial.X 2 : JetPolys3 F)) d b ≠ 0 →
      0 ≤ d 3 ∧ 1 ≤ d 2 + 2 * d 3 := by
    intro d b h
    rw [pureQuadShift_X2] at h
    have hmon : (MvPolynomial.X 2 : JetPolys3 F) = mono3 (Finsupp.single 2 1) 0 1 := by
      simp [mono3, MvPolynomial.X]
    rw [hmon, coeff3_mono3] at h
    split_ifs at h with heq
    · rw [← heq.1]; simp
    · exact (h rfl).elim
  have hX3 : ∀ d b, coeff3 (pureQuadShift (MvPolynomial.X 3 : JetPolys3 F)) d b ≠ 0 →
      1 ≤ d 3 ∧ 2 ≤ d 2 + 2 * d 3 := by
    intro d b h
    rw [pureQuadShift_X3] at h
    have hmon : (MvPolynomial.X 3 : JetPolys3 F) = mono3 (Finsupp.single 3 1) 0 1 := by
      simp [mono3, MvPolynomial.X]
    rw [hmon, coeff3_mono3] at h
    split_ifs at h with heq
    · rw [← heq.1]; simp
    · exact (h rfl).elim
  have hC : ∀ d b, coeff3 (pureQuadShift (MvPolynomial.C (Polynomial.monomial a c) : JetPolys3 F)) d b ≠ 0 →
      0 ≤ d 3 ∧ 0 ≤ d 2 + 2 * d 3 := fun _ _ _ => ⟨Nat.zero_le _, Nat.zero_le _⟩
  rw [mono3_decomp, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow] at hnz
  have hres := hmul hC (hmul (hmul (hmul (hpow (e 0) hX0) (hpow (e 1) hX1))
    (hpow (e 2) hX2)) (hpow (e 3) hX3)) e' a' hnz
  omega

private lemma card_blockColSet_filter_le (B J C D q : ℕ) (g : ℤ) (k : ℕ) :
    ((blockColSet B J C D q g).filter fun ea => ea.1 2 + 2 * ea.1 3 ≤ k).card ≤
      quadColCountLe B J C D q g k := by
  unfold blockColSet quadColCountLe
  split_ifs with hq
  · let S : Finset ((Fin 4 →₀ ℕ) × ℕ) :=
      (Finset.range (min D (min q (min (J / 3) (k / 2))) + 1)).biUnion fun d =>
        (Finset.range (min C (min (q - d) (min ((J - 3 * d) / 2) (k - 2 * d))) + 1)).biUnion fun c =>
          let hi : ℕ := min (q - d - c) (J - 3 * d - 2 * c)
          let lo : ℕ := (-g - 2 * (c : ℤ) - 3 * (d : ℤ)).toNat
          (Finset.Icc lo hi).image fun b =>
            (Finsupp.equivFunOnFinite.symm ![q - b - c - d, b, c, d],
              (g + (b : ℤ) + 2 * (c : ℤ) + 3 * (d : ℤ)).toNat)
    have hsub : ((Finset.range (min D (min q (J / 3)) + 1)).biUnion fun d =>
        (Finset.range (min C (min (q - d) ((J - 3 * d) / 2)) + 1)).biUnion fun c =>
          let hi : ℕ := min (q - d - c) (J - 3 * d - 2 * c)
          let lo : ℕ := (-g - 2 * (c : ℤ) - 3 * (d : ℤ)).toNat
          (Finset.Icc lo hi).image fun b =>
            (Finsupp.equivFunOnFinite.symm ![q - b - c - d, b, c, d],
              (g + (b : ℤ) + 2 * (c : ℤ) + 3 * (d : ℤ)).toNat)).filter
        (fun ea => ea.1 2 + 2 * ea.1 3 ≤ k) ⊆ S := by
      intro ea hea
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
        Finset.mem_Icc] at hea
      obtain ⟨⟨d, hd, c, hc, b, hbc, rfl⟩, hk⟩ := hea
      have hk' : c + 2 * d ≤ k := by simpa [Finsupp.equivFunOnFinite] using hk
      simp only [S, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_Icc]
      exact ⟨d, by omega, c, by omega, b, hbc, rfl⟩
    refine (Finset.card_le_card hsub).trans ?_
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun d _ => ?_)
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun c _ => ?_)
    refine Finset.card_image_le.trans ?_
    rw [Nat.card_Icc]
  · simp

private lemma card_blockRowSet_filter_gt (m q : ℕ) (g : ℤ) (k : ℕ) :
    ((blockRowSet m q g).filter fun ea => k < ea.1 2 + 2 * ea.1 3).card ≤
      quadRowCountGt m q g k := by
  unfold blockRowSet quadRowCountGt
  dsimp only
  split_ifs with hM
  · simp
  · set M : ℕ := ((m : ℤ) - g - (q : ℤ)).toNat
    let S : Finset ((Fin 4 →₀ ℕ) × ℕ) :=
      (Finset.range (min q ((M - 1) / 3) + 1)).biUnion fun r =>
        (Finset.range (min (q - r) ((M - 1 - 3 * r) / 2) + 1)).biUnion fun w =>
          let hi : ℕ := min (q - r - w) (M - 1 - 3 * r - 2 * w)
          let lo0 : ℕ := ((r : ℤ) - 2 * (w : ℤ) - g - (q : ℤ)).toNat
          let lo : ℕ := max lo0 (k + 1 - 2 * w)
          (Finset.Icc lo hi).image fun e2 =>
            (Finsupp.equivFunOnFinite.symm ![r, q - r - e2 - w, e2, w],
              (g + (q : ℤ) + (e2 : ℤ) + 2 * (w : ℤ) - (r : ℤ)).toNat)
    have hsub : ((Finset.range (min q ((M - 1) / 3) + 1)).biUnion fun r =>
        (Finset.range (min (q - r) ((M - 1 - 3 * r) / 2) + 1)).biUnion fun w =>
          let hi : ℕ := min (q - r - w) (M - 1 - 3 * r - 2 * w)
          let lo : ℕ := ((r : ℤ) - 2 * (w : ℤ) - g - (q : ℤ)).toNat
          (Finset.Icc lo hi).image fun e2 =>
            (Finsupp.equivFunOnFinite.symm ![r, q - r - e2 - w, e2, w],
              (g + (q : ℤ) + (e2 : ℤ) + 2 * (w : ℤ) - (r : ℤ)).toNat)).filter
        (fun ea => k < ea.1 2 + 2 * ea.1 3) ⊆ S := by
      intro ea hea
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
        Finset.mem_Icc] at hea
      obtain ⟨⟨r, hr, w, hw, e2, ⟨hlo, hhi⟩, rfl⟩, hk⟩ := hea
      have hk' : k < e2 + 2 * w := by simpa [Finsupp.equivFunOnFinite] using hk
      simp only [S, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_Icc]
      exact ⟨r, hr, w, hw, e2, ⟨by omega, hhi⟩, rfl⟩
    refine (Finset.card_le_card hsub).trans ?_
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun r _ => ?_)
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun w _ => ?_)
    refine Finset.card_image_le.trans ?_
    rw [Nat.card_Icc]

/-- **3-Line Direct Block-Zero Pigeonhole Upper Bound (`finrank_blockImage_le_ubDirAt`):**
For ANY cut `k`, `finrank F (blockImage m B J C D q g) ≤ colLe(k) + rowGt(k)`. -/
theorem finrank_blockImage_le_ubDirAt (m B J C D q : ℕ) (g : ℤ) (k : ℕ) :
    Module.finrank F (blockImage (F := F) m B J C D q g) ≤
      quadColCountLe B J C D q g k + quadRowCountGt m q g k := by
  let colLo := (blockColSet B J C D q g).filter fun ea => ea.1 2 + 2 * ea.1 3 ≤ k
  let rowHi := (blockRowSet m q g).filter fun ea => k < ea.1 2 + 2 * ea.1 3
  let S1 : Submodule F (JetPolys3 F) :=
    Submodule.span F (colLo.image fun ea => quadTrunc m (pureQuadShift (mono3 ea.1 ea.2 (1 : F))))
  let S2 : Submodule F (JetPolys3 F) :=
    Submodule.span F (rowHi.image fun ea => mono3 ea.1 ea.2 (1 : F))
  have hle : blockImage (F := F) m B J C D q g ≤ S1 ⊔ S2 := by
    rw [blockImage, Submodule.span_le]
    intro P hP
    rw [Finset.mem_coe, Finset.mem_image] at hP
    obtain ⟨ea, hea, rfl⟩ := hP
    by_cases hck : ea.1 2 + 2 * ea.1 3 ≤ k
    · exact Submodule.mem_sup_left
        (Submodule.subset_span (Finset.mem_image.mpr ⟨ea, Finset.mem_filter.mpr ⟨hea, hck⟩, rfl⟩))
    · apply Submodule.mem_sup_right
      have hblk : pureQuadShift (mono3 ea.1 ea.2 (1 : F)) ∈ blockSubspace q g := by
        have hq_g : quadGrade ea.1 = q ∧ quadBlockG ea.1 ea.2 = g := by
          unfold blockColSet at hea
          split_ifs at hea with hq
          · simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_Icc] at hea
            obtain ⟨d, _, c, _, b, _, hEq⟩ := hea
            cases hEq
            refine ⟨by unfold quadGrade; simp; omega, by unfold quadBlockG quadJetOrder; simp; omega⟩
          · simp at hea
        rw [← hq_g.1, ← hq_g.2]; exact pureQuadShift_mem_block
      set Q := quadTrunc m (pureQuadShift (mono3 ea.1 ea.2 (1 : F)))
      rw [jetPolys3_as_sum Q]
      apply Submodule.sum_mem
      intro xy hxy
      have hnz : coeff3 Q xy.1 xy.2 ≠ 0 := mem_supp3_iff.mp hxy
      rw [coeff3_quadTrunc] at hnz
      split_ifs at hnz with hlt
      · have hbg := hblk xy.1 xy.2 hnz
        have hge := (pureQuadShift_mono3_support_ge hnz).2
        have hmem : xy ∈ rowHi :=
          Finset.mem_filter.mpr ⟨mem_blockRowSet hlt hbg.1 hbg.2, by omega⟩
        have hsmul : mono3 xy.1 xy.2 (coeff3 Q xy.1 xy.2) =
            coeff3 Q xy.1 xy.2 • mono3 xy.1 xy.2 (1 : F) := by
          apply jetPolys3_ext; intro e' a'
          rw [coeff3_smul, coeff3_mono3, coeff3_mono3]; split_ifs <;> simp
        rw [hsmul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image.mpr ⟨xy, hmem, rfl⟩))
      · exact (hnz rfl).elim
  haveI : Module.Finite F S1 := Module.Finite.span_of_finite F (Finset.finite_toSet _)
  haveI : Module.Finite F S2 := Module.Finite.span_of_finite F (Finset.finite_toSet _)
  haveI : Module.Finite F (S1 ⊔ S2 : Submodule F (JetPolys3 F)) := inferInstance
  have h1 : Module.finrank F (blockImage (F := F) m B J C D q g) ≤
      Module.finrank F (S1 ⊔ S2 : Submodule F (JetPolys3 F)) := Submodule.finrank_mono hle
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq S1 S2
  have hS1 : Module.finrank F S1 ≤ quadColCountLe B J C D q g k :=
    ((finrank_span_le_card _).trans (by simpa using Finset.card_image_le)).trans
      (card_blockColSet_filter_le B J C D q g k)
  have hS2 : Module.finrank F S2 ≤ quadRowCountGt m q g k :=
    ((finrank_span_le_card _).trans (by simpa using Finset.card_image_le)).trans
      (card_blockRowSet_filter_gt m q g k)
  omega

private lemma le_fold_min {α : Type*} [DecidableEq α] {s : Finset α} {b a : ℕ} {f : α → ℕ}
    (hb : a ≤ b) (hf : ∀ x ∈ s, a ≤ f x) : a ≤ s.fold min b f := by
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | insert x s hx ih =>
    rw [Finset.fold_insert hx]
    exact le_min (hf x (Finset.mem_insert_self _ _)) (ih fun y hy => hf y (Finset.mem_insert_of_mem hy))

/-- Minimizing over all cuts `k < M` proves `finrank (blockImage ...) ≤ quadBlockUBDir ...`. -/
theorem finrank_blockImage_le_ubDir (m B J C D q : ℕ) (g : ℤ) :
    Module.finrank F (blockImage (F := F) m B J C D q g) ≤ quadBlockUBDir m B J C D q g := by
  unfold quadBlockUBDir
  dsimp only
  refine le_fold_min (Koala7065.QuadNodeRank.finrank_blockImage_le m B J C D q g) ?_
  intro k _
  exact finrank_blockImage_le_ubDirAt m B J C D q g k

end DirectBlockZeroUB

/-! ### Section 3: Exact 4x4 LU Factorization `N = L * U`, `T_Y`-Stabilization, and `s <-> M` Swap Duality -/

section HomogeneousSwapDuality

open Classical
variable {F : Type*} [Field F]

/-- Four-variable homogeneous polynomial ring `F[x₀, x₁, x₂, x₃]` with weights `(0, 1, 2, 3)`. -/
abbrev Poly4F (F : Type*) [CommSemiring F] := MvPolynomial (Fin 4) F

/-- Three-variable dehomogenized polynomial ring `F[u, v, w]` with weights `(1, 2, 3)`. -/
abbrev Poly3F (F : Type*) [CommSemiring F] := MvPolynomial (Fin 3) F

/-- `(0, 1, 2, 3)`-weight of a 4-variable exponent. -/
def wt4 (e : Fin 4 →₀ ℕ) : ℕ := e 1 + 2 * e 2 + 3 * e 3

/-- Total degree of a 4-variable exponent. -/
def deg4 (e : Fin 4 →₀ ℕ) : ℕ := e 0 + e 1 + e 2 + e 3

/-- `(1, 2, 3)`-weight of a 3-variable exponent. -/
def wt3 (e : Fin 3 →₀ ℕ) : ℕ := e 0 + 2 * e 1 + 3 * e 2

/-- Construct a `Fin 3 →₀ ℕ` exponent `(b, c, d)`. -/
def exp3 (b c d : ℕ) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![b, c, d]

/-- Construct a `Fin 4 →₀ ℕ` exponent `(a, b, c, d)`. -/
def exp4 (a b c d : ℕ) : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![a, b, c, d]

@[simp] lemma exp3_0 (b c d : ℕ) : exp3 b c d 0 = b := rfl
@[simp] lemma exp3_1 (b c d : ℕ) : exp3 b c d 1 = c := rfl
@[simp] lemma exp3_2 (b c d : ℕ) : exp3 b c d 2 = d := rfl

@[simp] lemma exp4_0 (a b c d : ℕ) : exp4 a b c d 0 = a := rfl
@[simp] lemma exp4_1 (a b c d : ℕ) : exp4 a b c d 1 = b := rfl
@[simp] lemma exp4_2 (a b c d : ℕ) : exp4 a b c d 2 = c := rfl
@[simp] lemma exp4_3 (a b c d : ℕ) : exp4 a b c d 3 = d := rfl

lemma wt4_add (e₁ e₂ : Fin 4 →₀ ℕ) : wt4 (e₁ + e₂) = wt4 e₁ + wt4 e₂ := by
  unfold wt4; simp; ring

lemma deg4_add (e₁ e₂ : Fin 4 →₀ ℕ) : deg4 (e₁ + e₂) = deg4 e₁ + deg4 e₂ := by
  unfold deg4; simp; ring

lemma wt3_add (e₁ e₂ : Fin 3 →₀ ℕ) : wt3 (e₁ + e₂) = wt3 e₁ + wt3 e₂ := by
  unfold wt3; simp; ring

/-- Weight filtration ideal `I4 M = ⟨x^e : wt4 e ≥ M⟩` in `Poly4F F`. -/
def ideal4 (M : ℕ) : Ideal (Poly4F F) where
  carrier := {P | ∀ e, wt4 e < M → P.coeff e = 0}
  add_mem' {P Q} hP hQ e he := by rw [MvPolynomial.coeff_add, hP e he, hQ e he, add_zero]
  zero_mem' e _ := by simp
  smul_mem' P {Q} hQ e he := by
    change (P * Q).coeff e = 0
    rw [MvPolynomial.coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨e₁, e₂⟩ hmem
    rw [Finset.mem_antidiagonal] at hmem
    have h2 : wt4 e₂ < M := by have := wt4_add e₁ e₂; rw [hmem] at this; omega
    rw [hQ e₂ h2, mul_zero]

/-- Weight filtration ideal `I3 M = ⟨u^a v^b w^c : wt3 e ≥ M⟩` in `Poly3F F`. -/
def ideal3 (M : ℕ) : Ideal (Poly3F F) where
  carrier := {P | ∀ e, wt3 e < M → P.coeff e = 0}
  add_mem' {P Q} hP hQ e he := by rw [MvPolynomial.coeff_add, hP e he, hQ e he, add_zero]
  zero_mem' e _ := by simp
  smul_mem' P {Q} hQ e he := by
    change (P * Q).coeff e = 0
    rw [MvPolynomial.coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨e₁, e₂⟩ hmem
    rw [Finset.mem_antidiagonal] at hmem
    have h2 : wt3 e₂ < M := by have := wt3_add e₁ e₂; rw [hmem] at this; omega
    rw [hQ e₂ h2, mul_zero]

/-- Exact finite set of 3-variable exponents with `wt3 e < M`. -/
def exps3Lt (M : ℕ) : Finset (Fin 3 →₀ ℕ) :=
  if M = 0 then ∅
  else
    (Finset.range ((M - 1) / 3 + 1)).biUnion fun c =>
      (Finset.range ((M - 1 - 3 * c) / 2 + 1)).biUnion fun b =>
        (Finset.range (M - 1 - 3 * c - 2 * b + 1)).image fun a => exp3 a b c

lemma mem_exps3Lt_iff {M : ℕ} {e : Fin 3 →₀ ℕ} : e ∈ exps3Lt M ↔ wt3 e < M := by
  unfold exps3Lt wt3
  split_ifs with hM
  · subst hM; simp
  · simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨c, hc, b, hb, a, ha, rfl⟩; simp; omega
    · intro hlt
      refine ⟨e 2, by omega, e 1, by omega, e 0, by omega, ?_⟩
      ext j; fin_cases j <;> simp

lemma card_exps3Lt (M : ℕ) : (exps3Lt M).card = p3Count M := by
  unfold exps3Lt p3Count
  split_ifs with hM
  · simp
  · rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl; intro c _
      rw [Finset.card_biUnion]
      · apply Finset.sum_congr rfl; intro b _
        rw [Finset.card_image_of_injective]
        · exact Finset.card_range _
        · intro a₁ a₂ h; simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 0) h
      · intro b₁ _ b₂ _ hne
        exact Finset.disjoint_left.mpr fun e h1 h2 => by
          rw [Finset.mem_image] at h1 h2
          obtain ⟨a₁, _, rfl⟩ := h1; obtain ⟨a₂, _, hEq⟩ := h2
          exact hne (by simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 1) hEq.symm)
    · intro c₁ _ c₂ _ hne
      exact Finset.disjoint_left.mpr fun e h1 h2 => by
        simp only [Finset.mem_biUnion, Finset.mem_image] at h1 h2
        obtain ⟨_, _, _, _, rfl⟩ := h1; obtain ⟨_, _, _, _, hEq⟩ := h2
        exact hne (by simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 2) hEq.symm)

lemma p3Count_mono {a b : ℕ} (h : a ≤ b) : p3Count a ≤ p3Count b := by
  rw [← card_exps3Lt, ← card_exps3Lt]
  exact Finset.card_le_card fun e he => mem_exps3Lt_iff.mpr ((mem_exps3Lt_iff.mp he).trans_le h)

/-- Lower-degree 3-variable space `G3 J = span {X^e : wt3 e ≤ J}`. -/
def G3 (F : Type*) [Field F] (J : ℕ) : Submodule F (Poly3F F) :=
  Submodule.span F ((exps3Lt (J + 1)).image fun e => MvPolynomial.monomial e (1 : F))

lemma mem_G3_iff {J : ℕ} {P : Poly3F F} :
    P ∈ G3 F J ↔ ∀ e, J < wt3 e → P.coeff e = 0 := by
  constructor
  · intro hP
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
    · intro _ hmem e he
      rw [Finset.mem_coe, Finset.mem_image] at hmem
      obtain ⟨e₀, he₀, rfl⟩ := hmem
      rw [mem_exps3Lt_iff] at he₀
      rw [MvPolynomial.coeff_monomial, ite_eq_right (by intro h; subst h; omega)]
    · intro e _; simp
    · intro x y _ _ hx hy e he; rw [MvPolynomial.coeff_add, hx e he, hy e he, add_zero]
    · intro a x _ hx e he; rw [MvPolynomial.coeff_smul, hx e he, smul_zero]
  · intro hP
    rw [P.as_sum]
    apply Submodule.sum_mem
    intro e he
    have hle : wt3 e < J + 1 := by
      by_contra hge; exact (MvPolynomial.mem_support_iff.mp he) (hP e (by omega))
    have hsm : MvPolynomial.monomial e (P.coeff e) = P.coeff e • MvPolynomial.monomial e (1 : F) := by
      simp [MvPolynomial.smul_monomial]
    rw [hsm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image.mpr ⟨e, mem_exps3Lt_iff.mpr hle, rfl⟩))

lemma finrank_G3 (J : ℕ) : Module.finrank F (G3 F J) = p3Count (J + 1) := by
  have hli : LinearIndependent F (fun e : exps3Lt (J + 1) => (MvPolynomial.monomial e.1 (1 : F) : Poly3F F)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc e
    have hv := congrArg (fun P : Poly3F F => P.coeff e.1) hc
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
      MvPolynomial.coeff_zero, smul_eq_mul, mul_ite, mul_one, mul_zero] at hv
    rw [Finset.sum_eq_single e] at hv
    · simpa using hv
    · intro e' _ hne; exact ite_eq_right (fun h => hne (Subtype.ext h))
    · intro h'; exact (h' (Finset.mem_univ _)).elim
  have hsp : G3 F J = Submodule.span F (Set.range fun e : exps3Lt (J + 1) => MvPolynomial.monomial e.1 (1 : F)) := by
    unfold G3; congr 1; ext P; simp
  rw [hsp, finrank_span_eq_card hli, Fintype.card_coe, card_exps3Lt]

lemma finite_G3 (J : ℕ) : Module.Finite F (G3 F J) :=
  Module.Finite.span_of_finite F (Finset.finite_toSet _)

private def trunc3Fun (M : ℕ) (P : Poly3F F) : Poly3F F :=
  ∑ e ∈ P.support.filter (fun e => wt3 e < M), MvPolynomial.monomial e (P.coeff e)

private lemma coeff_trunc3Fun (M : ℕ) (P : Poly3F F) (e : Fin 3 →₀ ℕ) :
    (trunc3Fun M P).coeff e = if wt3 e < M then P.coeff e else 0 := by
  unfold trunc3Fun
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
  by_cases hlt : wt3 e < M
  · by_cases hs : e ∈ P.support
    · simp [hlt, hs]
    · simp [hlt, hs, MvPolynomial.notMem_support_iff.mp hs]
  · simp [hlt]

/-- Truncation `trunc3 M : Poly3F F →ₗ[F] Poly3F F` killing monomials of `wt3 ≥ M`. -/
def trunc3 (M : ℕ) : Poly3F F →ₗ[F] Poly3F F where
  toFun := trunc3Fun M
  map_add' P Q := by
    ext e; rw [MvPolynomial.coeff_add, coeff_trunc3Fun, coeff_trunc3Fun, coeff_trunc3Fun,
      MvPolynomial.coeff_add]; split_ifs <;> simp
  map_smul' c P := by
    ext e; simp only [RingHom.id_apply, MvPolynomial.coeff_smul, smul_eq_mul]
    rw [coeff_trunc3Fun, coeff_trunc3Fun, MvPolynomial.coeff_smul, smul_eq_mul]; split_ifs <;> simp

lemma coeff_trunc3 (M : ℕ) (P : Poly3F F) (e : Fin 3 →₀ ℕ) :
    (trunc3 M P).coeff e = if wt3 e < M then P.coeff e else 0 :=
  coeff_trunc3Fun M P e

lemma ker_trunc3 (M : ℕ) :
    LinearMap.ker (trunc3 (F := F) M) = (ideal3 M).restrictScalars F := by
  ext P
  simp only [LinearMap.mem_ker, Submodule.restrictScalars_mem]
  constructor
  · intro h0 e he
    have := congrArg (fun Q : Poly3F F => Q.coeff e) h0
    simpa [coeff_trunc3, he] using this
  · intro hP; ext e; rw [coeff_trunc3, MvPolynomial.coeff_zero]
    split_ifs with he
    · exact hP e he
    · rfl

/-- Exact `LU` factorizations on `Poly4F F`:
- `symN`: `y₀ ↦ x₀+x₁+x₂+x₃`, `y₁ ↦ x₀`, `y₂ ↦ x₁`, `y₃ ↦ x₂`
- `symL`: `x₀ ↦ x₀+x₁+x₂+x₃`, `x₁ ↦ x₁+x₂+x₃`, `x₂ ↦ x₂+x₃`, `x₃ ↦ x₃` (weight-increasing!)
- `symLInv`: `x₀ ↦ x₀-x₁`, `x₁ ↦ x₁-x₂`, `x₂ ↦ x₂-x₃`, `x₃ ↦ x₃` (weight-increasing!)
- `symU`: `y₀ ↦ x₀`, `y₁ ↦ x₀-x₁`, `y₂ ↦ x₁-x₂`, `y₃ ↦ x₂-x₃` (weight-decreasing!)
- `symUInv`: `y₀ ↦ x₀`, `y₁ ↦ x₀-x₁`, `y₂ ↦ x₀-x₁-x₂`, `y₃ ↦ x₀-x₁-x₂-x₃` (weight-decreasing!) -/
def symN (F : Type*) [CommRing F] : Poly4F F →ₐ[F] Poly4F F :=
  MvPolynomial.aeval
    ![MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 + MvPolynomial.X 3,
      MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2]

def symL (F : Type*) [CommRing F] : Poly4F F →ₐ[F] Poly4F F :=
  MvPolynomial.aeval
    ![MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 + MvPolynomial.X 3,
      MvPolynomial.X 1 + MvPolynomial.X 2 + MvPolynomial.X 3,
      MvPolynomial.X 2 + MvPolynomial.X 3,
      MvPolynomial.X 3]

def symLInv (F : Type*) [CommRing F] : Poly4F F →ₐ[F] Poly4F F :=
  MvPolynomial.aeval
    ![MvPolynomial.X 0 - MvPolynomial.X 1,
      MvPolynomial.X 1 - MvPolynomial.X 2,
      MvPolynomial.X 2 - MvPolynomial.X 3,
      MvPolynomial.X 3]

def symU (F : Type*) [CommRing F] : Poly4F F →ₐ[F] Poly4F F :=
  MvPolynomial.aeval
    ![MvPolynomial.X 0,
      MvPolynomial.X 0 - MvPolynomial.X 1,
      MvPolynomial.X 1 - MvPolynomial.X 2,
      MvPolynomial.X 2 - MvPolynomial.X 3]

def symUInv (F : Type*) [CommRing F] : Poly4F F →ₐ[F] Poly4F F :=
  MvPolynomial.aeval
    ![MvPolynomial.X 0,
      MvPolynomial.X 0 - MvPolynomial.X 1,
      MvPolynomial.X 0 - MvPolynomial.X 1 - MvPolynomial.X 2,
      MvPolynomial.X 0 - MvPolynomial.X 1 - MvPolynomial.X 2 - MvPolynomial.X 3]

lemma symLInv_comp_symN : (symLInv F).comp (symN F) = symU F := by
  apply MvPolynomial.algHom_ext; intro i; fin_cases i <;>
    simp [symLInv, symN, symU] <;> ring

lemma symL_comp_symLInv : (symL F).comp (symLInv F) = AlgHom.id F (Poly4F F) := by
  apply MvPolynomial.algHom_ext; intro i; fin_cases i <;>
    simp [symL, symLInv] <;> ring

lemma symLInv_comp_symL : (symLInv F).comp (symL F) = AlgHom.id F (Poly4F F) := by
  apply MvPolynomial.algHom_ext; intro i; fin_cases i <;>
    simp [symL, symLInv] <;> ring

lemma symU_comp_symUInv : (symU F).comp (symUInv F) = AlgHom.id F (Poly4F F) := by
  apply MvPolynomial.algHom_ext; intro i; fin_cases i <;>
    simp [symU, symUInv] <;> ring

lemma symUInv_comp_symU : (symUInv F).comp (symU F) = AlgHom.id F (Poly4F F) := by
  apply MvPolynomial.algHom_ext; intro i; fin_cases i <;>
    simp [symU, symUInv] <;> ring

/-- Weight-increasing algebra endomorphisms preserve `ideal4 M` and homogeneous degree `deg4 = q`. -/
private lemma weight_increasing_preserves_ideal4 (φ : Poly4F F →ₐ[F] Poly4F F)
    (hX : ∀ i : Fin 4, ∀ e, (φ (MvPolynomial.X i)).coeff e ≠ 0 → i.1 ≤ wt4 e)
    {M : ℕ} {P : Poly4F F} (hP : P ∈ ideal4 M) : φ P ∈ ideal4 M := by
  have hmul : ∀ {k₁ k₂ : ℕ} {A B : Poly4F F},
      (∀ e, A.coeff e ≠ 0 → k₁ ≤ wt4 e) → (∀ e, B.coeff e ≠ 0 → k₂ ≤ wt4 e) →
      ∀ e, (A * B).coeff e ≠ 0 → k₁ + k₂ ≤ wt4 e := by
    intro k₁ k₂ A B hA hB e hnz
    rw [MvPolynomial.coeff_mul] at hnz
    obtain ⟨⟨e₁, e₂⟩, he, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
    rw [Finset.mem_antidiagonal] at he
    have := wt4_add e₁ e₂; rw [he] at this
    have := hA e₁ (left_ne_zero_of_mul hterm)
    have := hB e₂ (right_ne_zero_of_mul hterm)
    omega
  have hpow : ∀ {k₁ : ℕ} {A : Poly4F F} (n : ℕ),
      (∀ e, A.coeff e ≠ 0 → k₁ ≤ wt4 e) → ∀ e, (A ^ n).coeff e ≠ 0 → n * k₁ ≤ wt4 e := by
    intro k₁ A n hA
    induction n with
    | zero => intro e _; simp
    | succ n ih => rw [pow_succ, Nat.succ_mul]; exact hmul ih hA
  have hmono : ∀ e (c : F), M ≤ wt4 e → φ (MvPolynomial.monomial e c) ∈ ideal4 M := by
    intro e c hM d hd
    rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by intro j; simp),
      Fin.prod_univ_four, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
      MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq]
    by_contra hnz
    have hC : ∀ d', (MvPolynomial.C c : Poly4F F).coeff d' ≠ 0 → 0 ≤ wt4 d' := fun _ _ => Nat.zero_le _
    have hres := hmul hC (hmul (hmul (hmul (hpow (e 0) (hX 0)) (hpow (e 1) (hX 1)))
      (hpow (e 2) (hX 2))) (hpow (e 3) (hX 3))) d hnz
    unfold wt4 at hM; simp at hres; omega
  rw [P.as_sum, map_sum]
  apply Ideal.sum_mem
  intro e he
  have hge : M ≤ wt4 e := by
    by_contra hlt; exact (MvPolynomial.mem_support_iff.mp he) (hP e (by omega))
  exact hmono e (P.coeff e) hge

private lemma mv_coeff_X_ne {σ : Type*} {i : σ} {e : σ →₀ ℕ}
    (h : (MvPolynomial.X i : MvPolynomial σ F).coeff e ≠ 0) : e = Finsupp.single i 1 := by
  rw [MvPolynomial.coeff_X] at h
  by_contra hne; exact h (ite_eq_right (Ne.symm hne))

private lemma mv_coeff_one_ne {σ : Type*} {e : σ →₀ ℕ}
    (h : (1 : MvPolynomial σ F).coeff e ≠ 0) : e = 0 := by
  rw [MvPolynomial.coeff_one] at h
  by_contra hne; exact h (ite_eq_right (Ne.symm hne))

private lemma mv_coeff_add_ne {σ : Type*} {A B : MvPolynomial σ F} {e : σ →₀ ℕ}
    (h : (A + B).coeff e ≠ 0) : A.coeff e ≠ 0 ∨ B.coeff e ≠ 0 := by
  rw [MvPolynomial.coeff_add] at h
  by_contra hall; push Not at hall; exact h (by rw [hall.1, hall.2, add_zero])

private lemma mv_coeff_sub_ne {σ : Type*} {A B : MvPolynomial σ F} {e : σ →₀ ℕ}
    (h : (A - B).coeff e ≠ 0) : A.coeff e ≠ 0 ∨ B.coeff e ≠ 0 := by
  rw [MvPolynomial.coeff_sub] at h
  by_contra hall; push Not at hall; exact h (by rw [hall.1, hall.2, sub_zero])

private lemma symL_preserves_ideal4 {M : ℕ} {P : Poly4F F} (hP : P ∈ ideal4 M) :
    symL F P ∈ ideal4 M := by
  refine weight_increasing_preserves_ideal4 (symL F) (fun i e hnz => ?_) hP
  fin_cases i
  · exact Nat.zero_le _
  · have hv : symL F (MvPolynomial.X 1) = MvPolynomial.X 1 + MvPolynomial.X 2 + MvPolynomial.X 3 := by simp [symL]
    change (symL F (MvPolynomial.X 1)).coeff e ≠ 0 at hnz; rw [hv] at hnz
    rcases mv_coeff_add_ne hnz with h12 | h3
    · rcases mv_coeff_add_ne h12 with h1 | h2
      · rw [mv_coeff_X_ne h1]; simp [wt4]
      · rw [mv_coeff_X_ne h2]; simp [wt4]
    · rw [mv_coeff_X_ne h3]; simp [wt4]
  · have hv : symL F (MvPolynomial.X 2) = MvPolynomial.X 2 + MvPolynomial.X 3 := by simp [symL]
    change (symL F (MvPolynomial.X 2)).coeff e ≠ 0 at hnz; rw [hv] at hnz
    rcases mv_coeff_add_ne hnz with h2 | h3
    · rw [mv_coeff_X_ne h2]; simp [wt4]
    · rw [mv_coeff_X_ne h3]; simp [wt4]
  · have hv : symL F (MvPolynomial.X 3) = MvPolynomial.X 3 := by simp [symL]
    change (symL F (MvPolynomial.X 3)).coeff e ≠ 0 at hnz; rw [hv] at hnz
    rw [mv_coeff_X_ne hnz]; simp [wt4]

private lemma symLInv_preserves_ideal4 {M : ℕ} {P : Poly4F F} (hP : P ∈ ideal4 M) :
    symLInv F P ∈ ideal4 M := by
  refine weight_increasing_preserves_ideal4 (symLInv F) (fun i e hnz => ?_) hP
  fin_cases i
  · exact Nat.zero_le _
  · have hv : symLInv F (MvPolynomial.X 1) = MvPolynomial.X 1 - MvPolynomial.X 2 := by simp [symLInv]
    change (symLInv F (MvPolynomial.X 1)).coeff e ≠ 0 at hnz; rw [hv] at hnz
    rcases mv_coeff_sub_ne hnz with h1 | h2
    · rw [mv_coeff_X_ne h1]; simp [wt4]
    · rw [mv_coeff_X_ne h2]; simp [wt4]
  · have hv : symLInv F (MvPolynomial.X 2) = MvPolynomial.X 2 - MvPolynomial.X 3 := by simp [symLInv]
    change (symLInv F (MvPolynomial.X 2)).coeff e ≠ 0 at hnz; rw [hv] at hnz
    rcases mv_coeff_sub_ne hnz with h2 | h3
    · rw [mv_coeff_X_ne h2]; simp [wt4]
    · rw [mv_coeff_X_ne h3]; simp [wt4]
  · have hv : symLInv F (MvPolynomial.X 3) = MvPolynomial.X 3 := by simp [symLInv]
    change (symLInv F (MvPolynomial.X 3)).coeff e ≠ 0 at hnz; rw [hv] at hnz
    rw [mv_coeff_X_ne hnz]; simp [wt4]

/-- Degree-preserving algebra homomorphisms map homogeneous degree-`q` polynomials to degree `q`. -/
private lemma linear_preserves_deg4 (φ : Poly4F F →ₐ[F] Poly4F F)
    (hX : ∀ i : Fin 4, ∀ e, (φ (MvPolynomial.X i)).coeff e ≠ 0 → deg4 e = 1)
    {q : ℕ} {P : Poly4F F} (hP : ∀ e, P.coeff e ≠ 0 → deg4 e = q) :
    ∀ e, (φ P).coeff e ≠ 0 → deg4 e = q := by
  have hmul : ∀ {q₁ q₂ : ℕ} {A B : Poly4F F},
      (∀ e, A.coeff e ≠ 0 → deg4 e = q₁) → (∀ e, B.coeff e ≠ 0 → deg4 e = q₂) →
      ∀ e, (A * B).coeff e ≠ 0 → deg4 e = q₁ + q₂ := by
    intro q₁ q₂ A B hA hB e hnz
    rw [MvPolynomial.coeff_mul] at hnz
    obtain ⟨⟨e₁, e₂⟩, he, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
    rw [Finset.mem_antidiagonal] at he
    rw [← he, deg4_add, hA e₁ (left_ne_zero_of_mul hterm), hB e₂ (right_ne_zero_of_mul hterm)]
  have hpow : ∀ {q₁ : ℕ} {A : Poly4F F} (n : ℕ),
      (∀ e, A.coeff e ≠ 0 → deg4 e = q₁) → ∀ e, (A ^ n).coeff e ≠ 0 → deg4 e = n * q₁ := by
    intro q₁ A n hA
    induction n with
    | zero =>
      intro e hnz; simp only [pow_zero, MvPolynomial.coeff_one] at hnz
      split_ifs at hnz with h0
      · subst h0; simp [deg4]
      · exact (hnz rfl).elim
    | succ n ih => rw [pow_succ, Nat.succ_mul]; exact hmul ih hA
  intro e hnz
  rw [P.as_sum, map_sum, MvPolynomial.coeff_sum] at hnz
  obtain ⟨d, hd, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
  have hdq : deg4 d = q := hP d (MvPolynomial.mem_support_iff.mp hd)
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by intro j; simp),
    Fin.prod_univ_four, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
    MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq] at hterm
  have hC : ∀ d', (MvPolynomial.C (P.coeff d) : Poly4F F).coeff d' ≠ 0 → deg4 d' = 0 := by
    intro d' h; rw [MvPolynomial.coeff_C] at h
    split_ifs at h with h0
    · subst h0; simp [deg4]
    · exact (h rfl).elim
  have hres := hmul hC (hmul (hmul (hmul (hpow (d 0) (hX 0)) (hpow (d 1) (hX 1)))
    (hpow (d 2) (hX 2))) (hpow (d 3) (hX 3))) e hterm
  unfold deg4 at hdq; omega

/-- Weight-decreasing property of `symU` and `symUInv`. -/
private lemma weight_decreasing_preserves_le (φ : Poly4F F →ₐ[F] Poly4F F)
    (hX : ∀ i : Fin 4, ∀ e, (φ (MvPolynomial.X i)).coeff e ≠ 0 → wt4 e ≤ i.1)
    {J : ℕ} {P : Poly4F F} (hP : ∀ e, P.coeff e ≠ 0 → wt4 e ≤ J) :
    ∀ e, (φ P).coeff e ≠ 0 → wt4 e ≤ J := by
  have hmul : ∀ {k₁ k₂ : ℕ} {A B : Poly4F F},
      (∀ e, A.coeff e ≠ 0 → wt4 e ≤ k₁) → (∀ e, B.coeff e ≠ 0 → wt4 e ≤ k₂) →
      ∀ e, (A * B).coeff e ≠ 0 → wt4 e ≤ k₁ + k₂ := by
    intro k₁ k₂ A B hA hB e hnz
    rw [MvPolynomial.coeff_mul] at hnz
    obtain ⟨⟨e₁, e₂⟩, he, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
    rw [Finset.mem_antidiagonal] at he
    rw [← he, wt4_add]
    exact Nat.add_le_add (hA e₁ (left_ne_zero_of_mul hterm)) (hB e₂ (right_ne_zero_of_mul hterm))
  have hpow : ∀ {k₁ : ℕ} {A : Poly4F F} (n : ℕ),
      (∀ e, A.coeff e ≠ 0 → wt4 e ≤ k₁) → ∀ e, (A ^ n).coeff e ≠ 0 → wt4 e ≤ n * k₁ := by
    intro k₁ A n hA
    induction n with
    | zero =>
      intro e hnz; simp only [pow_zero, MvPolynomial.coeff_one] at hnz
      split_ifs at hnz with h0
      · subst h0; simp [wt4]
      · exact (hnz rfl).elim
    | succ n ih => rw [pow_succ, Nat.succ_mul]; exact hmul ih hA
  intro e hnz
  rw [P.as_sum, map_sum, MvPolynomial.coeff_sum] at hnz
  obtain ⟨d, hd, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
  have hdJ : wt4 d ≤ J := hP d (MvPolynomial.mem_support_iff.mp hd)
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by intro j; simp),
    Fin.prod_univ_four, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
    MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq] at hterm
  have hC : ∀ d', (MvPolynomial.C (P.coeff d) : Poly4F F).coeff d' ≠ 0 → wt4 d' ≤ 0 := by
    intro d' h; rw [MvPolynomial.coeff_C] at h
    split_ifs at h with h0
    · subst h0; simp [wt4]
    · exact (h rfl).elim
  have hres := hmul hC (hmul (hmul (hmul (hpow (d 0) (hX 0)) (hpow (d 1) (hX 1)))
    (hpow (d 2) (hX 2))) (hpow (d 3) (hX 3))) e hterm
  unfold wt4 at hdJ; omega

/-- Dehomogenization `x₀ ↦ 1, x₁ ↦ u, x₂ ↦ v, x₃ ↦ w` (`Poly4F F →ₐ[F] Poly3F F`). -/
def dehomog (F : Type*) [CommSemiring F] : Poly4F F →ₐ[F] Poly3F F :=
  MvPolynomial.aeval ![1, MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2]

lemma dehomog_monomial (e : Fin 4 →₀ ℕ) (c : F) :
    dehomog F (MvPolynomial.monomial e c) = MvPolynomial.monomial (exp3 (e 1) (e 2) (e 3)) c := by
  rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, map_mul,
    Finsupp.prod_fintype _ _ (by intro j; simp), Finsupp.prod_fintype _ _ (by intro j; simp),
    Fin.prod_univ_four, Fin.prod_univ_three]
  simp [dehomog]

/-- Dehomogenization preserves `wt4 e = wt3 (exp3 (e 1) (e 2) (e 3))` on every degree-`q`
homogeneous polynomial, and maps `ideal4 M` into `ideal3 M`. -/
lemma dehomog_coeff_of_homog {q : ℕ} {P : Poly4F F} (hP : ∀ e, P.coeff e ≠ 0 → deg4 e = q)
    (e3 : Fin 3 →₀ ℕ) :
    (dehomog F P).coeff e3 =
      if e3 0 + e3 1 + e3 2 ≤ q then P.coeff (exp4 (q - (e3 0 + e3 1 + e3 2)) (e3 0) (e3 1) (e3 2))
      else 0 := by
  conv_lhs => rw [P.as_sum, map_sum, MvPolynomial.coeff_sum]
  simp_rw [dehomog_monomial, MvPolynomial.coeff_monomial]
  split_ifs with hle
  · let e4 := exp4 (q - (e3 0 + e3 1 + e3 2)) (e3 0) (e3 1) (e3 2)
    by_cases hs : e4 ∈ P.support
    · rw [Finset.sum_eq_single e4]
      · have heq : exp3 (e4 1) (e4 2) (e4 3) = e3 := by ext j; fin_cases j <;> simp [e4]
        rw [ite_eq_left heq]
      · intro d hd hne
        rw [ite_eq_right]; intro heq; apply hne
        have hdq := hP d (MvPolynomial.mem_support_iff.mp hd)
        have h1 : d 1 = e3 0 := by simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 0) heq
        have h2 : d 2 = e3 1 := by simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 1) heq
        have h3 : d 3 = e3 2 := by simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 2) heq
        ext j; fin_cases j <;> simp [e4, h1, h2, h3]
        unfold deg4 at hdq; omega
      · intro h'; exact (h' hs).elim
    · rw [Finset.sum_eq_zero, MvPolynomial.notMem_support_iff.mp hs]
      intro d hd
      rw [ite_eq_right]; intro heq; apply hs
      have hdq := hP d (MvPolynomial.mem_support_iff.mp hd)
      have h1 : d 1 = e3 0 := by simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 0) heq
      have h2 : d 2 = e3 1 := by simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 1) heq
      have h3 : d 3 = e3 2 := by simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 2) heq
      have hde : d = e4 := by
        ext j; fin_cases j <;> simp [e4, h1, h2, h3]
        unfold deg4 at hdq; omega
      rwa [← hde]
  · apply Finset.sum_eq_zero; intro d hd
    rw [ite_eq_right]; intro heq; apply hle
    have hdq := hP d (MvPolynomial.mem_support_iff.mp hd)
    have h1 : d 1 = e3 0 := by simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 0) heq
    have h2 : d 2 = e3 1 := by simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 1) heq
    have h3 : d 3 = e3 2 := by simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 2) heq
    unfold deg4 at hdq; omega

/-- The dehomogenized `Φ_+` algebra endomorphism of `Poly3F F`:
`u ↦ 1 - u`, `v ↦ u - v`, `w ↦ v - w`! -/
def phiPlusAlg (F : Type*) [CommRing F] : Poly3F F →ₐ[F] Poly3F F :=
  MvPolynomial.aeval
    ![1 - MvPolynomial.X 0,
      MvPolynomial.X 0 - MvPolynomial.X 1,
      MvPolynomial.X 1 - MvPolynomial.X 2]

/-- The exact inverse `Φ_-` algebra endomorphism of `Poly3F F`:
`u ↦ 1 - u`, `v ↦ 1 - u - v`, `w ↦ 1 - u - v - w`! -/
def phiMinusAlg (F : Type*) [CommRing F] : Poly3F F →ₐ[F] Poly3F F :=
  MvPolynomial.aeval
    ![1 - MvPolynomial.X 0,
      1 - MvPolynomial.X 0 - MvPolynomial.X 1,
      1 - MvPolynomial.X 0 - MvPolynomial.X 1 - MvPolynomial.X 2]

lemma phiPlus_comp_phiMinus : (phiPlusAlg F).comp (phiMinusAlg F) = AlgHom.id F (Poly3F F) := by
  apply MvPolynomial.algHom_ext; intro i; fin_cases i <;>
    simp [phiPlusAlg, phiMinusAlg] <;> ring

lemma phiMinus_comp_phiPlus : (phiMinusAlg F).comp (phiPlusAlg F) = AlgHom.id F (Poly3F F) := by
  apply MvPolynomial.algHom_ext; intro i; fin_cases i <;>
    simp [phiPlusAlg, phiMinusAlg] <;> ring

lemma dehomog_comp_symU : (dehomog F).comp (symU F) = (phiPlusAlg F).comp (dehomog F) := by
  apply MvPolynomial.algHom_ext; intro i; fin_cases i <;>
    simp [dehomog, symU, phiPlusAlg]

/-- `phiPlusAlg` and `phiMinusAlg` preserve `G3 F J` (weight-decreasing). -/
private lemma phi_preserves_G3 (φ : Poly3F F →ₐ[F] Poly3F F)
    (hX : ∀ i : Fin 3, ∀ e, (φ (MvPolynomial.X i)).coeff e ≠ 0 → wt3 e ≤ i.1 + 1)
    {J : ℕ} {P : Poly3F F} (hP : P ∈ G3 F J) : φ P ∈ G3 F J := by
  have hmul : ∀ {k₁ k₂ : ℕ} {A B : Poly3F F},
      (∀ e, A.coeff e ≠ 0 → wt3 e ≤ k₁) → (∀ e, B.coeff e ≠ 0 → wt3 e ≤ k₂) →
      ∀ e, (A * B).coeff e ≠ 0 → wt3 e ≤ k₁ + k₂ := by
    intro k₁ k₂ A B hA hB e hnz
    rw [MvPolynomial.coeff_mul] at hnz
    obtain ⟨⟨e₁, e₂⟩, he, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
    rw [Finset.mem_antidiagonal] at he
    rw [← he, wt3_add]
    exact Nat.add_le_add (hA e₁ (left_ne_zero_of_mul hterm)) (hB e₂ (right_ne_zero_of_mul hterm))
  have hpow : ∀ {k₁ : ℕ} {A : Poly3F F} (n : ℕ),
      (∀ e, A.coeff e ≠ 0 → wt3 e ≤ k₁) → ∀ e, (A ^ n).coeff e ≠ 0 → wt3 e ≤ n * k₁ := by
    intro k₁ A n hA
    induction n with
    | zero =>
      intro e hnz; simp only [pow_zero, MvPolynomial.coeff_one] at hnz
      split_ifs at hnz with h0
      · subst h0; simp [wt3]
      · exact (hnz rfl).elim
    | succ n ih => rw [pow_succ, Nat.succ_mul]; exact hmul ih hA
  rw [mem_G3_iff] at hP ⊢
  intro e he
  by_contra hnz
  rw [P.as_sum, map_sum, MvPolynomial.coeff_sum] at hnz
  obtain ⟨d, hd, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
  have hdJ : wt3 d ≤ J := by
    by_contra hgt; exact (MvPolynomial.mem_support_iff.mp hd) (hP d (by omega))
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by intro j; simp),
    Fin.prod_univ_three, map_mul, map_mul, map_pow, map_pow, map_pow,
    MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq] at hterm
  have hC : ∀ d', (MvPolynomial.C (P.coeff d) : Poly3F F).coeff d' ≠ 0 → wt3 d' ≤ 0 := by
    intro d' h; rw [MvPolynomial.coeff_C] at h
    split_ifs at h with h0
    · subst h0; simp [wt3]
    · exact (h rfl).elim
  have hres := hmul hC (hmul (hmul (hpow (d 0) (hX 0)) (hpow (d 1) (hX 1))) (hpow (d 2) (hX 2))) e hterm
  unfold wt3 at hdJ; omega

lemma phiPlusAlg_mem_G3 {J : ℕ} {P : Poly3F F} (hP : P ∈ G3 F J) : phiPlusAlg F P ∈ G3 F J := by
  refine phi_preserves_G3 (phiPlusAlg F) (fun i e hnz => ?_) hP
  fin_cases i
  · have hv : phiPlusAlg F (MvPolynomial.X 0) = 1 - MvPolynomial.X 0 := by simp [phiPlusAlg]
    change (phiPlusAlg F (MvPolynomial.X 0)).coeff e ≠ 0 at hnz; rw [hv] at hnz
    rcases mv_coeff_sub_ne hnz with h1 | h2
    · rw [mv_coeff_one_ne h1]; simp [wt3]
    · rw [mv_coeff_X_ne h2]; simp [wt3]
  · have hv : phiPlusAlg F (MvPolynomial.X 1) = MvPolynomial.X 0 - MvPolynomial.X 1 := by simp [phiPlusAlg]
    change (phiPlusAlg F (MvPolynomial.X 1)).coeff e ≠ 0 at hnz; rw [hv] at hnz
    rcases mv_coeff_sub_ne hnz with h1 | h2
    · rw [mv_coeff_X_ne h1]; simp [wt3]
    · rw [mv_coeff_X_ne h2]; simp [wt3]
  · have hv : phiPlusAlg F (MvPolynomial.X 2) = MvPolynomial.X 1 - MvPolynomial.X 2 := by simp [phiPlusAlg]
    change (phiPlusAlg F (MvPolynomial.X 2)).coeff e ≠ 0 at hnz; rw [hv] at hnz
    rcases mv_coeff_sub_ne hnz with h1 | h2
    · rw [mv_coeff_X_ne h1]; simp [wt3]
    · rw [mv_coeff_X_ne h2]; simp [wt3]

lemma phiMinusAlg_mem_G3 {J : ℕ} {P : Poly3F F} (hP : P ∈ G3 F J) : phiMinusAlg F P ∈ G3 F J := by
  refine phi_preserves_G3 (phiMinusAlg F) (fun i e hnz => ?_) hP
  fin_cases i
  · have hv : phiMinusAlg F (MvPolynomial.X 0) = 1 - MvPolynomial.X 0 := by simp [phiMinusAlg]
    change (phiMinusAlg F (MvPolynomial.X 0)).coeff e ≠ 0 at hnz; rw [hv] at hnz
    rcases mv_coeff_sub_ne hnz with h1 | h2
    · rw [mv_coeff_one_ne h1]; simp [wt3]
    · rw [mv_coeff_X_ne h2]; simp [wt3]
  · have hv : phiMinusAlg F (MvPolynomial.X 1) = 1 - MvPolynomial.X 0 - MvPolynomial.X 1 := by simp [phiMinusAlg]
    change (phiMinusAlg F (MvPolynomial.X 1)).coeff e ≠ 0 at hnz; rw [hv] at hnz
    rcases mv_coeff_sub_ne hnz with h12 | h3
    · rcases mv_coeff_sub_ne h12 with h1 | h2
      · rw [mv_coeff_one_ne h1]; simp [wt3]
      · rw [mv_coeff_X_ne h2]; simp [wt3]
    · rw [mv_coeff_X_ne h3]; simp [wt3]
  · have hv : phiMinusAlg F (MvPolynomial.X 2) = 1 - MvPolynomial.X 0 - MvPolynomial.X 1 - MvPolynomial.X 2 := by simp [phiMinusAlg]
    change (phiMinusAlg F (MvPolynomial.X 2)).coeff e ≠ 0 at hnz; rw [hv] at hnz
    rcases mv_coeff_sub_ne hnz with h123 | h4
    · rcases mv_coeff_sub_ne h123 with h12 | h3
      · rcases mv_coeff_sub_ne h12 with h1 | h2
        · rw [mv_coeff_one_ne h1]; simp [wt3]
        · rw [mv_coeff_X_ne h2]; simp [wt3]
      · rw [mv_coeff_X_ne h3]; simp [wt3]
    · rw [mv_coeff_X_ne h4]; simp [wt3]

/-- Stabilized `Φ_+` image subspace `phiPlusImage F s J M`:
`span { trunc3 M (phiPlusAlg F (X^e)) : s ≤ wt3 e ≤ J }`. -/
def phiPlusImage (F : Type*) [Field F] (s J M : ℕ) : Submodule F (Poly3F F) :=
  Submodule.span F (((exps3Lt (J + 1)).filter (fun e => s ≤ wt3 e)).image fun e =>
    trunc3 M (phiPlusAlg F (MvPolynomial.monomial e (1 : F))))

/-- Stabilized `Φ_-` image subspace `phiMinusImage F s J M`:
`span { trunc3 M (phiMinusAlg F (X^e)) : s ≤ wt3 e ≤ J }`. -/
def phiMinusImage (F : Type*) [Field F] (s J M : ℕ) : Submodule F (Poly3F F) :=
  Submodule.span F (((exps3Lt (J + 1)).filter (fun e => s ≤ wt3 e)).image fun e =>
    trunc3 M (phiMinusAlg F (MvPolynomial.monomial e (1 : F))))

/-- **8-Line Rank-Nullity Schur Identity on `Φ_+ : G3 J ≃ₗ G3 J`:**
For any `1 ≤ s ≤ J` and `1 ≤ M ≤ J`,
`finrank (phiPlusImage F s J M) + p3Count s = finrank (phiMinusImage F M J s) + p3Count M`! -/
theorem finrank_phiPlus_add_eq_phiMinus {s J M : ℕ} (hs : s ≤ J + 1) (hM : M ≤ J + 1) :
    Module.finrank F (phiPlusImage F s J M) + p3Count s =
      Module.finrank F (phiMinusImage F M J s) + p3Count M := by
  let C2 : Submodule F (Poly3F F) :=
    Submodule.span F (((exps3Lt (J + 1)).filter (fun e => s ≤ wt3 e)).image fun e =>
      MvPolynomial.monomial e (1 : F))
  let R2 : Submodule F (Poly3F F) :=
    Submodule.span F (((exps3Lt (J + 1)).filter (fun e => M ≤ wt3 e)).image fun e =>
      MvPolynomial.monomial e (1 : F))
  have hC2_le : C2 ≤ G3 F J := by
    rw [Submodule.span_le]; intro _ hmem
    rw [Finset.mem_coe, Finset.mem_image] at hmem; obtain ⟨e, he, rfl⟩ := hmem
    exact Submodule.subset_span (Finset.mem_image.mpr ⟨e, (Finset.mem_filter.mp he).1, rfl⟩)
  have hR2_le : R2 ≤ G3 F J := by
    rw [Submodule.span_le]; intro _ hmem
    rw [Finset.mem_coe, Finset.mem_image] at hmem; obtain ⟨e, he, rfl⟩ := hmem
    exact Submodule.subset_span (Finset.mem_image.mpr ⟨e, (Finset.mem_filter.mp he).1, rfl⟩)
  have hC2_card : ((exps3Lt (J + 1)).filter (fun e => s ≤ wt3 e)).card = p3Count (J + 1) - p3Count s := by
    have hsplit : (exps3Lt (J + 1)).filter (fun e => s ≤ wt3 e) = exps3Lt (J + 1) \ exps3Lt s := by
      ext e; simp only [Finset.mem_filter, Finset.mem_sdiff, mem_exps3Lt_iff]; omega
    have hsub : exps3Lt s ⊆ exps3Lt (J + 1) := fun e he =>
      mem_exps3Lt_iff.mpr ((mem_exps3Lt_iff.mp he).trans_le hs)
    rw [hsplit, Finset.card_sdiff_of_subset hsub, card_exps3Lt, card_exps3Lt]
  have hR2_card : ((exps3Lt (J + 1)).filter (fun e => M ≤ wt3 e)).card = p3Count (J + 1) - p3Count M := by
    have hsplit : (exps3Lt (J + 1)).filter (fun e => M ≤ wt3 e) = exps3Lt (J + 1) \ exps3Lt M := by
      ext e; simp only [Finset.mem_filter, Finset.mem_sdiff, mem_exps3Lt_iff]; omega
    have hsub : exps3Lt M ⊆ exps3Lt (J + 1) := fun e he =>
      mem_exps3Lt_iff.mpr ((mem_exps3Lt_iff.mp he).trans_le hM)
    rw [hsplit, Finset.card_sdiff_of_subset hsub, card_exps3Lt, card_exps3Lt]
  have hfin_C2 : Module.finrank F C2 = p3Count (J + 1) - p3Count s := by
    have hli : LinearIndependent F (fun e : (exps3Lt (J + 1)).filter (fun e => s ≤ wt3 e) =>
        (MvPolynomial.monomial e.1 (1 : F) : Poly3F F)) := by
      rw [Fintype.linearIndependent_iff]; intro c hc e
      have hv := congrArg (fun P : Poly3F F => P.coeff e.1) hc
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
        MvPolynomial.coeff_zero, smul_eq_mul, mul_ite, mul_one, mul_zero] at hv
      rw [Finset.sum_eq_single e] at hv
      · simpa using hv
      · intro e' _ hne; exact ite_eq_right (fun h => hne (Subtype.ext h))
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    have hsp : C2 = Submodule.span F (Set.range fun e : (exps3Lt (J + 1)).filter (fun e => s ≤ wt3 e) =>
        MvPolynomial.monomial e.1 (1 : F)) := by unfold C2; congr 1; ext P; simp
    rw [hsp, finrank_span_eq_card hli, Fintype.card_coe, hC2_card]
  have hfin_R2 : Module.finrank F R2 = p3Count (J + 1) - p3Count M := by
    have hli : LinearIndependent F (fun e : (exps3Lt (J + 1)).filter (fun e => M ≤ wt3 e) =>
        (MvPolynomial.monomial e.1 (1 : F) : Poly3F F)) := by
      rw [Fintype.linearIndependent_iff]; intro c hc e
      have hv := congrArg (fun P : Poly3F F => P.coeff e.1) hc
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
        MvPolynomial.coeff_zero, smul_eq_mul, mul_ite, mul_one, mul_zero] at hv
      rw [Finset.sum_eq_single e] at hv
      · simpa using hv
      · intro e' _ hne; exact ite_eq_right (fun h => hne (Subtype.ext h))
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    have hsp : R2 = Submodule.span F (Set.range fun e : (exps3Lt (J + 1)).filter (fun e => M ≤ wt3 e) =>
        MvPolynomial.monomial e.1 (1 : F)) := by unfold R2; congr 1; ext P; simp
    rw [hsp, finrank_span_eq_card hli, Fintype.card_coe, hR2_card]
  haveI : Module.Finite F C2 := Module.Finite.span_of_finite F (Finset.finite_toSet _)
  haveI : Module.Finite F R2 := Module.Finite.span_of_finite F (Finset.finite_toSet _)
  let fPlus : C2 →ₗ[F] Poly3F F := ((trunc3 M).comp (phiPlusAlg F).toLinearMap).domRestrict C2
  let fMinus : R2 →ₗ[F] Poly3F F := ((trunc3 s).comp (phiMinusAlg F).toLinearMap).domRestrict R2
  have hrange_plus : LinearMap.range fPlus = phiPlusImage F s J M := by
    apply le_antisymm
    · rintro _ ⟨⟨P, hP⟩, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
      · intro _ hmem; rw [Finset.mem_coe, Finset.mem_image] at hmem; obtain ⟨e, he, rfl⟩ := hmem
        exact Submodule.subset_span (Finset.mem_image.mpr ⟨e, he, rfl⟩)
      · simp [fPlus]
      · intro x y _ _ hx hy; change trunc3 M (phiPlusAlg F (x + y)) ∈ _
        rw [map_add, map_add]; exact Submodule.add_mem _ hx hy
      · intro a x _ hx; change trunc3 M (phiPlusAlg F (a • x)) ∈ _
        rw [map_smul, map_smul]; exact Submodule.smul_mem _ _ hx
    · rw [phiPlusImage, Submodule.span_le]
      intro _ hmem; rw [Finset.mem_coe, Finset.mem_image] at hmem; obtain ⟨e, he, rfl⟩ := hmem
      exact ⟨⟨MvPolynomial.monomial e 1, Submodule.subset_span (Finset.mem_image.mpr ⟨e, he, rfl⟩)⟩, rfl⟩
  have hrange_minus : LinearMap.range fMinus = phiMinusImage F M J s := by
    apply le_antisymm
    · rintro _ ⟨⟨P, hP⟩, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
      · intro _ hmem; rw [Finset.mem_coe, Finset.mem_image] at hmem; obtain ⟨e, he, rfl⟩ := hmem
        exact Submodule.subset_span (Finset.mem_image.mpr ⟨e, he, rfl⟩)
      · simp [fMinus]
      · intro x y _ _ hx hy; change trunc3 s (phiMinusAlg F (x + y)) ∈ _
        rw [map_add, map_add]; exact Submodule.add_mem _ hx hy
      · intro a x _ hx; change trunc3 s (phiMinusAlg F (a • x)) ∈ _
        rw [map_smul, map_smul]; exact Submodule.smul_mem _ _ hx
    · rw [phiMinusImage, Submodule.span_le]
      intro _ hmem; rw [Finset.mem_coe, Finset.mem_image] at hmem; obtain ⟨e, he, rfl⟩ := hmem
      exact ⟨⟨MvPolynomial.monomial e 1, Submodule.subset_span (Finset.mem_image.mpr ⟨e, he, rfl⟩)⟩, rfl⟩
  have hmem_R2 : ∀ P ∈ G3 F J, trunc3 M P = 0 → P ∈ R2 := by
    intro P hPJ h0
    rw [P.as_sum]; apply Submodule.sum_mem; intro e he
    have hle : wt3 e < J + 1 := by
      by_contra hgt; exact (MvPolynomial.mem_support_iff.mp he) ((mem_G3_iff.mp hPJ) e (by omega))
    have hge : M ≤ wt3 e := by
      by_contra hlt
      have hc := congrArg (fun Q : Poly3F F => Q.coeff e) h0
      rw [coeff_trunc3, ite_eq_left (by omega), MvPolynomial.coeff_zero] at hc
      exact (MvPolynomial.mem_support_iff.mp he) hc
    have hsm : MvPolynomial.monomial e (P.coeff e) = P.coeff e • MvPolynomial.monomial e (1 : F) := by
      simp [MvPolynomial.smul_monomial]
    rw [hsm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨mem_exps3Lt_iff.mpr hle, hge⟩, rfl⟩))
  have hmem_C2 : ∀ P ∈ G3 F J, trunc3 s P = 0 → P ∈ C2 := by
    intro P hPJ h0
    rw [P.as_sum]; apply Submodule.sum_mem; intro e he
    have hle : wt3 e < J + 1 := by
      by_contra hgt; exact (MvPolynomial.mem_support_iff.mp he) ((mem_G3_iff.mp hPJ) e (by omega))
    have hge : s ≤ wt3 e := by
      by_contra hlt
      have hc := congrArg (fun Q : Poly3F F => Q.coeff e) h0
      rw [coeff_trunc3, ite_eq_left (by omega), MvPolynomial.coeff_zero] at hc
      exact (MvPolynomial.mem_support_iff.mp he) hc
    have hsm : MvPolynomial.monomial e (P.coeff e) = P.coeff e • MvPolynomial.monomial e (1 : F) := by
      simp [MvPolynomial.smul_monomial]
    rw [hsm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨mem_exps3Lt_iff.mpr hle, hge⟩, rfl⟩))
  have hker_C2_trunc : ∀ P ∈ C2, trunc3 s P = 0 := by
    intro P hP
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
    · intro _ hmem; rw [Finset.mem_coe, Finset.mem_image] at hmem; obtain ⟨e, he, rfl⟩ := hmem
      ext d
      rw [coeff_trunc3, MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero]
      have hge := (Finset.mem_filter.mp he).2
      split_ifs with h1 h2 <;> try rfl
      · subst h2; omega
    · simp
    · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
    · intro a x _ hx; rw [map_smul, hx, smul_zero]
  have hker_R2_trunc : ∀ P ∈ R2, trunc3 M P = 0 := by
    intro P hP
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
    · intro _ hmem; rw [Finset.mem_coe, Finset.mem_image] at hmem; obtain ⟨e, he, rfl⟩ := hmem
      ext d
      rw [coeff_trunc3, MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero]
      have hge := (Finset.mem_filter.mp he).2
      split_ifs with h1 h2 <;> try rfl
      · subst h2; omega
    · simp
    · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
    · intro a x _ hx; rw [map_smul, hx, smul_zero]
  -- Exact linear equivalence `ker fPlus ≃ₗ[F] ker fMinus` via `phiPlusAlg` / `phiMinusAlg`!
  let kerEquiv : LinearMap.ker fPlus ≃ₗ[F] LinearMap.ker fMinus :=
    { toFun := fun ⟨⟨P, hPC2⟩, hker⟩ =>
        have hP_G3 : P ∈ G3 F J := hC2_le hPC2
        have hQ_R2 : phiPlusAlg F P ∈ R2 := hmem_R2 _ (phiPlusAlg_mem_G3 hP_G3) hker
        ⟨⟨phiPlusAlg F P, hQ_R2⟩, by
          change trunc3 s (phiMinusAlg F (phiPlusAlg F P)) = 0
          have hinv := AlgHom.congr_fun (phiMinus_comp_phiPlus (F := F)) P
          simp only [AlgHom.comp_apply, AlgHom.id_apply] at hinv
          rw [hinv]; exact hker_C2_trunc P hPC2⟩
      invFun := fun ⟨⟨Q, hQR2⟩, hker⟩ =>
        have hQ_G3 : Q ∈ G3 F J := hR2_le hQR2
        have hP_C2 : phiMinusAlg F Q ∈ C2 := hmem_C2 _ (phiMinusAlg_mem_G3 hQ_G3) hker
        ⟨⟨phiMinusAlg F Q, hP_C2⟩, by
          change trunc3 M (phiPlusAlg F (phiMinusAlg F Q)) = 0
          have hinv := AlgHom.congr_fun (phiPlus_comp_phiMinus (F := F)) Q
          simp only [AlgHom.comp_apply, AlgHom.id_apply] at hinv
          rw [hinv]; exact hker_R2_trunc Q hQR2⟩
      left_inv := fun ⟨⟨P, _⟩, _⟩ => by
        apply Subtype.ext; apply Subtype.ext
        have hinv := AlgHom.congr_fun (phiMinus_comp_phiPlus (F := F)) P
        simpa using hinv
      right_inv := fun ⟨⟨Q, _⟩, _⟩ => by
        apply Subtype.ext; apply Subtype.ext
        have hinv := AlgHom.congr_fun (phiPlus_comp_phiMinus (F := F)) Q
        simpa using hinv
      map_add' := fun _ _ => by apply Subtype.ext; apply Subtype.ext; exact map_add _ _ _
      map_smul' := fun _ _ => by apply Subtype.ext; apply Subtype.ext; exact map_smul _ _ _ }
  have hrn1 := fPlus.finrank_range_add_finrank_ker
  have hrn2 := fMinus.finrank_range_add_finrank_ker
  rw [hrange_plus, hfin_C2] at hrn1
  rw [hrange_minus, hfin_R2] at hrn2
  have hker_eq : Module.finrank F (LinearMap.ker fPlus) = Module.finrank F (LinearMap.ker fMinus) :=
    kerEquiv.finrank_eq
  have hs_le : p3Count s ≤ p3Count (J + 1) := p3Count_mono hs
  have hM_le : p3Count M ≤ p3Count (J + 1) := p3Count_mono hM
  omega

/-- Exact weight-increasing 3-variable ring endomorphism `ψ(u, v, w) = (u, v(1-u), w(1-u)(1-v))`. -/
def psiAlg (F : Type*) [CommRing F] : Poly3F F →ₐ[F] Poly3F F :=
  MvPolynomial.aeval
    ![MvPolynomial.X 0,
      MvPolynomial.X 1 * (1 - MvPolynomial.X 0),
      MvPolynomial.X 2 * (1 - MvPolynomial.X 0) * (1 - MvPolynomial.X 1)]

/-- Exact weight-increasing 3-variable ring endomorphism
`τ(u, v, w) = (u, v + u^2 - uv, w + u^3 + 2uv - uw - vw - 2u^2v + uvw)`. -/
def tauAlg (F : Type*) [CommRing F] : Poly3F F →ₐ[F] Poly3F F :=
  let u : Poly3F F := MvPolynomial.X 0
  let v : Poly3F F := MvPolynomial.X 1
  let w : Poly3F F := MvPolynomial.X 2
  MvPolynomial.aeval
    ![u,
      v + u ^ 2 - u * v,
      w + u ^ 3 + 2 * u * v - u * w - v * w - 2 * u ^ 2 * v + u * v * w]

/-- Helper: any algebra endomorphism of `Poly3F F` whose images of `X i` have all terms of
`wt3 ≥ i + 1` preserves `ideal3 s` and commutes with `trunc3 s`. -/
private lemma wt3_increasing_preserves_ideal3 (φ : Poly3F F →ₐ[F] Poly3F F)
    (hX : ∀ i : Fin 3, ∀ e, (φ (MvPolynomial.X i)).coeff e ≠ 0 → i.1 + 1 ≤ wt3 e)
    {s : ℕ} {P : Poly3F F} (hP : P ∈ ideal3 s) : φ P ∈ ideal3 s := by
  have hmul : ∀ {k₁ k₂ : ℕ} {A B : Poly3F F},
      (∀ e, A.coeff e ≠ 0 → k₁ ≤ wt3 e) → (∀ e, B.coeff e ≠ 0 → k₂ ≤ wt3 e) →
      ∀ e, (A * B).coeff e ≠ 0 → k₁ + k₂ ≤ wt3 e := by
    intro k₁ k₂ A B hA hB e hnz
    rw [MvPolynomial.coeff_mul] at hnz
    obtain ⟨⟨e₁, e₂⟩, he, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
    rw [Finset.mem_antidiagonal] at he
    have := wt3_add e₁ e₂; rw [he] at this
    have := hA e₁ (left_ne_zero_of_mul hterm)
    have := hB e₂ (right_ne_zero_of_mul hterm)
    omega
  have hpow : ∀ {k₁ : ℕ} {A : Poly3F F} (n : ℕ),
      (∀ e, A.coeff e ≠ 0 → k₁ ≤ wt3 e) → ∀ e, (A ^ n).coeff e ≠ 0 → n * k₁ ≤ wt3 e := by
    intro k₁ A n hA
    induction n with
    | zero => intro e _; simp
    | succ n ih => rw [pow_succ, Nat.succ_mul]; exact hmul ih hA
  have hmono : ∀ e (c : F), s ≤ wt3 e → φ (MvPolynomial.monomial e c) ∈ ideal3 s := by
    intro e c hs d hd
    rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by intro j; simp),
      Fin.prod_univ_three, map_mul, map_mul, map_pow, map_pow, map_pow,
      MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq]
    by_contra hnz
    have hC : ∀ d', (MvPolynomial.C c : Poly3F F).coeff d' ≠ 0 → 0 ≤ wt3 d' := fun _ _ => Nat.zero_le _
    have hres := hmul hC (hmul (hmul (hpow (e 0) (hX 0)) (hpow (e 1) (hX 1))) (hpow (e 2) (hX 2))) d hnz
    unfold wt3 at hs; omega
  rw [P.as_sum, map_sum]
  apply Ideal.sum_mem
  intro e he
  have hge : s ≤ wt3 e := by
    by_contra hlt; exact (MvPolynomial.mem_support_iff.mp he) (hP e (by omega))
  exact hmono e (P.coeff e) hge

private lemma wt3_coeff_mul_ge {A B : Poly3F F} {k₁ k₂ : ℕ}
    (hA : ∀ e, A.coeff e ≠ 0 → k₁ ≤ wt3 e) (hB : ∀ e, B.coeff e ≠ 0 → k₂ ≤ wt3 e) :
    ∀ e, (A * B).coeff e ≠ 0 → k₁ + k₂ ≤ wt3 e := by
  intro e hnz
  rw [MvPolynomial.coeff_mul] at hnz
  obtain ⟨⟨e₁, e₂⟩, he, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
  rw [Finset.mem_antidiagonal] at he
  have := wt3_add e₁ e₂; rw [he] at this
  have := hA e₁ (left_ne_zero_of_mul hterm)
  have := hB e₂ (right_ne_zero_of_mul hterm)
  omega

private lemma psiAlg_X_wt3 :
    ∀ i : Fin 3, ∀ e, (psiAlg F (MvPolynomial.X i)).coeff e ≠ 0 → i.1 + 1 ≤ wt3 e := by
  intro i e hnz
  fin_cases i
  · have hv : psiAlg F (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [psiAlg]
    change (psiAlg F (MvPolynomial.X 0)).coeff e ≠ 0 at hnz; rw [hv] at hnz
    rw [mv_coeff_X_ne hnz]; simp [wt3]
  · have hv : psiAlg F (MvPolynomial.X 1) = MvPolynomial.X 1 * (1 - MvPolynomial.X 0) := by simp [psiAlg]
    change (psiAlg F (MvPolynomial.X 1)).coeff e ≠ 0 at hnz; rw [hv] at hnz
    have h1 : ∀ d, (MvPolynomial.X 1 : Poly3F F).coeff d ≠ 0 → 2 ≤ wt3 d := fun d h => by
      rw [mv_coeff_X_ne h]; simp [wt3]
    have h2 : ∀ d, (1 - MvPolynomial.X 0 : Poly3F F).coeff d ≠ 0 → 0 ≤ wt3 d := fun _ _ => Nat.zero_le _
    exact wt3_coeff_mul_ge h1 h2 e hnz
  · have hv : psiAlg F (MvPolynomial.X 2) = MvPolynomial.X 2 * (1 - MvPolynomial.X 0) * (1 - MvPolynomial.X 1) := by simp [psiAlg]
    change (psiAlg F (MvPolynomial.X 2)).coeff e ≠ 0 at hnz; rw [hv] at hnz
    have h1 : ∀ d, (MvPolynomial.X 2 : Poly3F F).coeff d ≠ 0 → 3 ≤ wt3 d := fun d h => by
      rw [mv_coeff_X_ne h]; simp [wt3]
    have h2 : ∀ d, (1 - MvPolynomial.X 0 : Poly3F F).coeff d ≠ 0 → 0 ≤ wt3 d := fun _ _ => Nat.zero_le _
    have h3 : ∀ d, (1 - MvPolynomial.X 1 : Poly3F F).coeff d ≠ 0 → 0 ≤ wt3 d := fun _ _ => Nat.zero_le _
    exact wt3_coeff_mul_ge (wt3_coeff_mul_ge h1 h2) h3 e hnz

private lemma tauAlg_X_wt3 :
    ∀ i : Fin 3, ∀ e, (tauAlg F (MvPolynomial.X i)).coeff e ≠ 0 → i.1 + 1 ≤ wt3 e := by
  have hX (j : Fin 3) : ∀ d, (MvPolynomial.X j : Poly3F F).coeff d ≠ 0 → j.1 + 1 ≤ wt3 d := fun d h => by
    rw [mv_coeff_X_ne h]; fin_cases j <;> simp [wt3]
  have hadd {k : ℕ} {A B : Poly3F F}
      (hA : ∀ d, A.coeff d ≠ 0 → k ≤ wt3 d) (hB : ∀ d, B.coeff d ≠ 0 → k ≤ wt3 d) :
      ∀ d, (A + B).coeff d ≠ 0 → k ≤ wt3 d := fun d h =>
    (mv_coeff_add_ne h).elim (hA d) (hB d)
  have hsub {k : ℕ} {A B : Poly3F F}
      (hA : ∀ d, A.coeff d ≠ 0 → k ≤ wt3 d) (hB : ∀ d, B.coeff d ≠ 0 → k ≤ wt3 d) :
      ∀ d, (A - B).coeff d ≠ 0 → k ≤ wt3 d := fun d h =>
    (mv_coeff_sub_ne h).elim (hA d) (hB d)
  have hmono_ge {k k' : ℕ} {A : Poly3F F} (hle : k ≤ k')
      (hA : ∀ d, A.coeff d ≠ 0 → k' ≤ wt3 d) : ∀ d, A.coeff d ≠ 0 → k ≤ wt3 d :=
    fun d h => hle.trans (hA d h)
  have h2 (A : Poly3F F) {k : ℕ} (hA : ∀ d, A.coeff d ≠ 0 → k ≤ wt3 d) :
      ∀ d, ((2 : Poly3F F) * A).coeff d ≠ 0 → k ≤ wt3 d := by
    intro d h
    have h2eq : (2 : Poly3F F) = MvPolynomial.C (2 : F) := (map_ofNat MvPolynomial.C 2).symm
    rw [h2eq, MvPolynomial.coeff_C_mul] at h
    exact hA d (right_ne_zero_of_mul h)
  intro i e hnz
  fin_cases i
  · have hv : tauAlg F (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [tauAlg]
    change (tauAlg F (MvPolynomial.X 0)).coeff e ≠ 0 at hnz; rw [hv] at hnz
    exact hX 0 e hnz
  · have hv : tauAlg F (MvPolynomial.X 1) = MvPolynomial.X 1 + (MvPolynomial.X 0) ^ 2 - MvPolynomial.X 0 * MvPolynomial.X 1 := by simp [tauAlg]
    change (tauAlg F (MvPolynomial.X 1)).coeff e ≠ 0 at hnz; rw [hv] at hnz
    have hu2 : ∀ d, ((MvPolynomial.X 0 : Poly3F F) ^ 2).coeff d ≠ 0 → 2 ≤ wt3 d := by
      rw [sq]; exact wt3_coeff_mul_ge (hX 0) (hX 0)
    have huv : ∀ d, ((MvPolynomial.X 0 : Poly3F F) * MvPolynomial.X 1).coeff d ≠ 0 → 2 ≤ wt3 d :=
      hmono_ge (by omega) (wt3_coeff_mul_ge (hX 0) (hX 1))
    exact hsub (hadd (hX 1) hu2) huv e hnz
  · have hv : tauAlg F (MvPolynomial.X 2) =
        MvPolynomial.X 2 + (MvPolynomial.X 0) ^ 3 + 2 * MvPolynomial.X 0 * MvPolynomial.X 1 -
        MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 * MvPolynomial.X 2 -
        2 * (MvPolynomial.X 0) ^ 2 * MvPolynomial.X 1 +
        MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 := by simp [tauAlg]
    change (tauAlg F (MvPolynomial.X 2)).coeff e ≠ 0 at hnz; rw [hv] at hnz
    have hu3 : ∀ d, ((MvPolynomial.X 0 : Poly3F F) ^ 3).coeff d ≠ 0 → 3 ≤ wt3 d := by
      rw [pow_succ, sq]; exact wt3_coeff_mul_ge (wt3_coeff_mul_ge (hX 0) (hX 0)) (hX 0)
    have h2uv : ∀ d, ((2 : Poly3F F) * MvPolynomial.X 0 * MvPolynomial.X 1).coeff d ≠ 0 → 3 ≤ wt3 d := by
      rw [mul_assoc]; exact h2 _ (wt3_coeff_mul_ge (hX 0) (hX 1))
    have huw : ∀ d, ((MvPolynomial.X 0 : Poly3F F) * MvPolynomial.X 2).coeff d ≠ 0 → 3 ≤ wt3 d :=
      hmono_ge (by omega) (wt3_coeff_mul_ge (hX 0) (hX 2))
    have hvw : ∀ d, ((MvPolynomial.X 1 : Poly3F F) * MvPolynomial.X 2).coeff d ≠ 0 → 3 ≤ wt3 d :=
      hmono_ge (by omega) (wt3_coeff_mul_ge (hX 1) (hX 2))
    have h2u2v : ∀ d, ((2 : Poly3F F) * (MvPolynomial.X 0) ^ 2 * MvPolynomial.X 1).coeff d ≠ 0 → 3 ≤ wt3 d := by
      rw [mul_assoc, sq]
      exact h2 _ (hmono_ge (by omega) (wt3_coeff_mul_ge (wt3_coeff_mul_ge (hX 0) (hX 0)) (hX 1)))
    have huvw : ∀ d, ((MvPolynomial.X 0 : Poly3F F) * MvPolynomial.X 1 * MvPolynomial.X 2).coeff d ≠ 0 → 3 ≤ wt3 d :=
      hmono_ge (by omega) (wt3_coeff_mul_ge (wt3_coeff_mul_ge (hX 0) (hX 1)) (hX 2))
    exact hadd (hsub (hsub (hsub (hadd (hadd (hX 2) hu3) h2uv) huw) hvw) h2u2v) huvw e hnz

/-- Generic criterion for a weight-increasing endomorphism `φ : Poly3F F →ₐ[F] Poly3F F`
to induce an `F`-linear automorphism of `G3_lt s := range (trunc3 s)`:
if every monomial `X^e` (`wt3 e < s`) satisfies `φ(X^e) - X^e ∈ span {X^d : rk d < rk e}` for
some rank function `rk : (Fin 3 →₀ ℕ) → ℕ` (with `wt3 d ≥ s` killed by `trunc3 s`), then
`trunc3 s ∘ φ` is bijective on `range (trunc3 s)`! -/
private lemma bijective_trunc3_comp_of_unitriang (s : ℕ) (φ : Poly3F F →ₐ[F] Poly3F F)
    (hIdeal : ∀ P ∈ ideal3 s, φ P ∈ ideal3 s)
    (rk : (Fin 3 →₀ ℕ) → ℕ)
    (hstep : ∀ e, wt3 e < s →
      ∀ d, wt3 d < s → (φ (MvPolynomial.monomial e (1 : F)) - MvPolynomial.monomial e (1 : F)).coeff d ≠ 0 →
        rk d < rk e) :
    Function.Bijective (fun P : LinearMap.range (trunc3 (F := F) s) =>
      (⟨trunc3 s (φ P.1), ⟨φ P.1, rfl⟩⟩ : LinearMap.range (trunc3 (F := F) s))) := by
  let V := LinearMap.range (trunc3 (F := F) s)
  let T : V →ₗ[F] V :=
    { toFun := fun P => ⟨trunc3 s (φ P.1), ⟨φ P.1, rfl⟩⟩
      map_add' := fun P Q => Subtype.ext (by simp [map_add])
      map_smul' := fun c P => Subtype.ext (by simp [map_smul]) }
  have hV_eq : V = Submodule.span F ((exps3Lt s).image fun e => MvPolynomial.monomial e (1 : F)) := by
    apply le_antisymm
    · rintro _ ⟨P, rfl⟩
      rw [(trunc3 s P).as_sum]; apply Submodule.sum_mem; intro e he
      have hlt : wt3 e < s := by
        by_contra hge
        have h0 := coeff_trunc3 s P e
        rw [ite_eq_right hge] at h0; exact (MvPolynomial.mem_support_iff.mp he) h0
      have hsm : MvPolynomial.monomial e ((trunc3 s P).coeff e) =
          (trunc3 s P).coeff e • MvPolynomial.monomial e (1 : F) := by simp [MvPolynomial.smul_monomial]
      rw [hsm]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image.mpr ⟨e, mem_exps3Lt_iff.mpr hlt, rfl⟩))
    · rw [Submodule.span_le]; intro _ hmem
      rw [Finset.mem_coe, Finset.mem_image] at hmem; obtain ⟨e, he, rfl⟩ := hmem
      refine ⟨MvPolynomial.monomial e 1, ?_⟩
      ext d; rw [coeff_trunc3, MvPolynomial.coeff_monomial]
      by_cases h1 : wt3 d < s <;> by_cases h2 : e = d
      · simp [h1, h2]
      · simp [h1, h2]
      · subst h2; exact (h1 (mem_exps3Lt_iff.mp he)).elim
      · simp [h1, h2]
  have hfinV : Module.Finite F V := by rw [hV_eq]; exact Module.Finite.span_of_finite F (Finset.finite_toSet _)
  have hmemV : ∀ e, wt3 e < s → MvPolynomial.monomial e (1 : F) ∈ V := fun e he => by
    rw [hV_eq]; exact Submodule.subset_span (Finset.mem_image.mpr ⟨e, mem_exps3Lt_iff.mpr he, rfl⟩)
  have hsurj : Function.Surjective T := by
    have hmon_mem : ∀ n : ℕ, ∀ e, (he : wt3 e < s) → rk e ≤ n →
        (⟨MvPolynomial.monomial e (1 : F), hmemV e he⟩ : V) ∈ LinearMap.range T := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro e he hle
        let xe : V := ⟨MvPolynomial.monomial e (1 : F), hmemV e he⟩
        have hdiff_mem : T xe - xe ∈ LinearMap.range T := by
          let D : Poly3F F := trunc3 s (φ (MvPolynomial.monomial e 1) - MvPolynomial.monomial e 1)
          have hDeq : (T xe - xe).1 = D := by
            change trunc3 s (φ (MvPolynomial.monomial e 1)) - MvPolynomial.monomial e 1 =
              trunc3 s (φ (MvPolynomial.monomial e 1) - MvPolynomial.monomial e 1)
            have htr : trunc3 s (MvPolynomial.monomial e (1 : F)) = MvPolynomial.monomial e 1 := by
              ext d; rw [coeff_trunc3, MvPolynomial.coeff_monomial]
              by_cases h1 : wt3 d < s <;> by_cases h2 : e = d
              · simp [h1, h2]
              · simp [h1, h2]
              · subst h2; exact (h1 he).elim
              · simp [h1, h2]
            rw [map_sub, htr]
          have hD_sum : D = ∑ d ∈ D.support, D.coeff d • MvPolynomial.monomial d (1 : F) := by
            conv_lhs => rw [D.as_sum]
            apply Finset.sum_congr rfl; intro d _; simp [MvPolynomial.smul_monomial]
          have hsub_mem : ∀ d ∈ D.support,
              ∃ (hd : wt3 d < s), (⟨MvPolynomial.monomial d 1, hmemV d hd⟩ : V) ∈ LinearMap.range T := by
            intro d hd
            have hnz := MvPolynomial.mem_support_iff.mp hd
            rw [coeff_trunc3] at hnz
            split_ifs at hnz with hdt
            · have hrk : rk d < rk e := hstep e he d hdt hnz
              exact ⟨hdt, ih (rk d) (by omega) d hdt le_rfl⟩
            · exact (hnz rfl).elim
          have heq_sub : T xe - xe =
              ∑ d ∈ D.support.attach,
                D.coeff d.1 • (⟨MvPolynomial.monomial d.1 1, hmemV d.1 (hsub_mem d.1 d.2).1⟩ : V) := by
            apply Subtype.ext
            rw [hDeq, Submodule.coe_sum]
            simp only [SetLike.val_smul]
            rw [Finset.sum_attach D.support (fun d => D.coeff d • MvPolynomial.monomial d (1 : F))]
            exact hD_sum
          rw [heq_sub]
          apply Submodule.sum_mem
          intro d _
          exact Submodule.smul_mem _ _ (hsub_mem d.1 d.2).2
        have hxe : xe = T xe - (T xe - xe) := by abel
        change xe ∈ LinearMap.range T
        rw [hxe]
        exact Submodule.sub_mem _ ⟨xe, rfl⟩ hdiff_mem
    intro y
    have hrange_top : LinearMap.range T = ⊤ := by
      rw [eq_top_iff]; intro v _
      have hv_lt : ∀ e ∈ (v.1).support, wt3 e < s := fun e he => by
        obtain ⟨P, hP⟩ := v.2
        have hnz : (trunc3 s P).coeff e ≠ 0 := by rw [hP]; exact MvPolynomial.mem_support_iff.mp he
        rw [coeff_trunc3] at hnz; split_ifs at hnz with hlt
        · exact hlt
        · exact (hnz rfl).elim
      have hv_eq : v = ∑ e ∈ (v.1).support.attach,
          (v.1).coeff e.1 • (⟨MvPolynomial.monomial e.1 1, hmemV e.1 (hv_lt e.1 e.2)⟩ : V) := by
        apply Subtype.ext
        rw [Submodule.coe_sum]
        simp only [SetLike.val_smul]
        rw [Finset.sum_attach (v.1).support (fun e => (v.1).coeff e • MvPolynomial.monomial e (1 : F))]
        conv_lhs => rw [(v.1).as_sum]
        apply Finset.sum_congr rfl; intro e _; simp [MvPolynomial.smul_monomial]
      rw [hv_eq]
      apply Submodule.sum_mem; intro e _
      exact Submodule.smul_mem _ _ (hmon_mem (rk e.1) e.1 (hv_lt e.1 e.2) le_rfl)
    exact LinearMap.mem_range.mp (hrange_top.symm ▸ Submodule.mem_top)
  exact ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩

/-- Bijectivity of `trunc3 s ∘ psiAlg` on `range (trunc3 s)` (rank `rk e = s - wt3 e`). -/
private lemma bijective_trunc3_psi (s : ℕ) :
    Function.Bijective (fun P : LinearMap.range (trunc3 (F := F) s) =>
      (⟨trunc3 s (psiAlg F P.1), ⟨psiAlg F P.1, rfl⟩⟩ : LinearMap.range (trunc3 (F := F) s))) := by
  refine bijective_trunc3_comp_of_unitriang s (psiAlg F)
    (fun _ hP => wt3_increasing_preserves_ideal3 (psiAlg F) psiAlg_X_wt3 hP)
    (fun e => s - wt3 e) ?_
  intro e he d hd hnz
  -- `psiAlg(X^e) = u^{e 0} v^{e 1} w^{e 2} * (1 - u)^{e 1 + e 2} * (1 - v)^{e 2}`
  have hexp : psiAlg F (MvPolynomial.monomial e (1 : F)) =
      MvPolynomial.monomial e (1 : F) * ((1 - MvPolynomial.X 0) ^ (e 1 + e 2) * (1 - MvPolynomial.X 1) ^ (e 2)) := by
    conv_lhs => rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul]
    rw [Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_three,
      map_mul, map_mul, map_pow, map_pow, map_pow]
    have h0 : psiAlg F (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [psiAlg]
    have h1 : psiAlg F (MvPolynomial.X 1) = MvPolynomial.X 1 * (1 - MvPolynomial.X 0) := by simp [psiAlg]
    have h2 : psiAlg F (MvPolynomial.X 2) = MvPolynomial.X 2 * (1 - MvPolynomial.X 0) * (1 - MvPolynomial.X 1) := by simp [psiAlg]
    rw [h0, h1, h2]
    conv_rhs => rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul]
    rw [Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_three]
    rw [pow_add, mul_pow, mul_pow, mul_pow]
    ring
  rw [hexp] at hnz
  have hfac : MvPolynomial.monomial e (1 : F) *
      ((1 - MvPolynomial.X 0) ^ (e 1 + e 2) * (1 - MvPolynomial.X 1) ^ (e 2)) -
      MvPolynomial.monomial e (1 : F) =
      MvPolynomial.monomial e (1 : F) *
        ((1 - MvPolynomial.X 0) ^ (e 1 + e 2) * (1 - MvPolynomial.X 1) ^ (e 2) - 1) := by ring
  rw [hfac, MvPolynomial.coeff_monomial_mul'] at hnz
  split_ifs at hnz with hle
  · have hne : d ≠ e := by
      intro hEq; rw [hEq] at hnz
      have h0 : ((1 - MvPolynomial.X 0 : Poly3F F) ^ (e 1 + e 2) * (1 - MvPolynomial.X 1) ^ (e 2) - 1).coeff 0 = 0 := by
        rw [← MvPolynomial.constantCoeff_eq, map_sub, map_mul, map_pow, map_pow, map_sub, map_sub,
          map_one, MvPolynomial.constantCoeff_X, MvPolynomial.constantCoeff_X]
        simp
      rw [tsub_self, one_mul, h0] at hnz; exact hnz rfl
    have hgt : wt3 e < wt3 d := by
      have h0 : e 0 ≤ d 0 := hle 0
      have h1 : e 1 ≤ d 1 := hle 1
      have h2 : e 2 ≤ d 2 := hle 2
      have hstrict : e 0 < d 0 ∨ e 1 < d 1 ∨ e 2 < d 2 := by
        by_contra hall; push Not at hall; apply hne
        ext j; fin_cases j
        · exact (le_antisymm h0 hall.1).symm
        · exact (le_antisymm h1 hall.2.1).symm
        · exact (le_antisymm h2 hall.2.2).symm
      unfold wt3; omega
    omega
  · exact (hnz rfl).elim

/-- Bijectivity of `trunc3 s ∘ tauAlg` on `range (trunc3 s)` (rank `rk e = (s - wt3 e) * (s + 1)^2 + e 2 * (s + 1) + e 1`). -/
private lemma bijective_trunc3_tau (s : ℕ) :
    Function.Bijective (fun P : LinearMap.range (trunc3 (F := F) s) =>
      (⟨trunc3 s (tauAlg F P.1), ⟨tauAlg F P.1, rfl⟩⟩ : LinearMap.range (trunc3 (F := F) s))) := by
  let B := s + 1
  let rk (e : Fin 3 →₀ ℕ) : ℕ := (s - wt3 e) * (B * B) + e 2 * B + e 1
  refine bijective_trunc3_comp_of_unitriang s (tauAlg F)
    (fun _ hP => wt3_increasing_preserves_ideal3 (tauAlg F) tauAlg_X_wt3 hP) rk ?_
  -- Key property on any polynomial `P` supported on `{d : wt3 d > k ∨ (wt3 d = k ∧ (d 2, d 1) ≤ (c, b))}`!
  -- Define `subord e d`: `wt3 e < wt3 d ∨ (wt3 e = wt3 d ∧ (d 2 < e 2 ∨ (d 2 = e 2 ∧ d 1 < e 1)))`!
  -- Notice `subord e d` implies `rk d < rk e` whenever `wt3 d < s` and `wt3 e < s`!
  let leOrd (e d : Fin 3 →₀ ℕ) : Prop :=
    wt3 e < wt3 d ∨ (wt3 e = wt3 d ∧ (d 2 < e 2 ∨ (d 2 = e 2 ∧ d 1 ≤ e 1)))
  have hleOrd_add : ∀ {e₁ d₁ e₂ d₂}, leOrd e₁ d₁ → leOrd e₂ d₂ → leOrd (e₁ + e₂) (d₁ + d₂) := by
    intro e₁ d₁ e₂ d₂ h1 h2
    simp only [leOrd, wt3_add, Finsupp.add_apply] at h1 h2 ⊢
    rcases h1 with h1 | ⟨hw1, h1⟩ <;> rcases h2 with h2 | ⟨hw2, h2⟩
    · left; omega
    · left; omega
    · left; omega
    · right; refine ⟨by omega, ?_⟩
      rcases h1 with h1 | ⟨hc1, hb1⟩ <;> rcases h2 with h2 | ⟨hc2, hb2⟩
      · left; omega
      · left; omega
      · left; omega
      · right; exact ⟨by omega, by omega⟩
  have hleOrd_eq : ∀ {e d}, leOrd e d → e ≠ d →
      wt3 e < wt3 d ∨ (wt3 e = wt3 d ∧ (d 2 < e 2 ∨ (d 2 = e 2 ∧ d 1 < e 1))) := by
    intro e d h hne
    rcases h with h | ⟨hw, h | ⟨hc, hb⟩⟩
    · left; exact h
    · right; exact ⟨hw, Or.inl h⟩
    · right; refine ⟨hw, Or.inr ⟨hc, ?_⟩⟩
      by_contra hge
      have h1 : d 1 = e 1 := by omega
      have h0 : d 0 = e 0 := by unfold wt3 at hw; omega
      exact hne (by ext j; fin_cases j <;> [exact h0.symm; exact h1.symm; exact hc.symm])
  have hmul : ∀ {e₁ e₂ : Fin 3 →₀ ℕ} {A B : Poly3F F},
      (∀ d, A.coeff d ≠ 0 → leOrd e₁ d) → (∀ d, B.coeff d ≠ 0 → leOrd e₂ d) →
      ∀ d, (A * B).coeff d ≠ 0 → leOrd (e₁ + e₂) d := by
    intro e₁ e₂ A B hA hB d hnz
    rw [MvPolynomial.coeff_mul] at hnz
    obtain ⟨⟨d₁, d₂⟩, hd, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
    rw [Finset.mem_antidiagonal] at hd; rw [← hd]
    exact hleOrd_add (hA d₁ (left_ne_zero_of_mul hterm)) (hB d₂ (right_ne_zero_of_mul hterm))
  have hmul_coeff_eq : ∀ {e₁ e₂ : Fin 3 →₀ ℕ} {A B : Poly3F F},
      (∀ d, A.coeff d ≠ 0 → leOrd e₁ d) → (∀ d, B.coeff d ≠ 0 → leOrd e₂ d) →
      (A * B).coeff (e₁ + e₂) = A.coeff e₁ * B.coeff e₂ := by
    intro e₁ e₂ A B hA hB
    rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (e₁, e₂)]
    · intro ⟨d₁, d₂⟩ hmem hne
      rw [Finset.mem_antidiagonal] at hmem
      by_contra hnz
      have h1 := hA d₁ (left_ne_zero_of_mul hnz)
      have h2 := hB d₂ (right_ne_zero_of_mul hnz)
      have hne1 : e₁ ≠ d₁ := by
        intro hEq; subst hEq; apply hne
        exact Prod.ext rfl (add_left_cancel hmem)
      have hs1 := hleOrd_eq h1 hne1
      have hsum := wt3_add d₁ d₂; rw [hmem, wt3_add] at hsum
      have h2sum : d₁ 2 + d₂ 2 = e₁ 2 + e₂ 2 := by
        have := congrArg (fun f : Fin 3 →₀ ℕ => f 2) hmem; simpa using this
      have h1sum : d₁ 1 + d₂ 1 = e₁ 1 + e₂ 1 := by
        have := congrArg (fun f : Fin 3 →₀ ℕ => f 1) hmem; simpa using this
      rcases hs1 with hs1 | ⟨hw1, hs1 | ⟨hc1, hb1⟩⟩ <;> rcases h2 with h2 | ⟨hw2, h2 | ⟨hc2, hb2⟩⟩ <;> omega
    · intro h'; exact (h' (Finset.mem_antidiagonal.mpr rfl)).elim
  have hpow : ∀ {e₁ : Fin 3 →₀ ℕ} {A : Poly3F F} (n : ℕ),
      (∀ d, A.coeff d ≠ 0 → leOrd e₁ d) → A.coeff e₁ = 1 →
      (∀ d, (A ^ n).coeff d ≠ 0 → leOrd (n • e₁) d) ∧ (A ^ n).coeff (n • e₁) = 1 := by
    intro e₁ A n hA h1
    induction n with
    | zero =>
      refine ⟨fun d hnz => ?_, by simp⟩
      simp only [pow_zero, MvPolynomial.coeff_one] at hnz
      split_ifs at hnz with h0
      · subst h0; simp [leOrd]
      · exact (hnz rfl).elim
    | succ n ih =>
      rw [pow_succ, add_smul, one_smul]
      refine ⟨hmul ih.1 hA, by rw [hmul_coeff_eq ih.1 hA, ih.2, h1, mul_one]⟩
  -- Check `tauAlg (X i)` satisfies `leOrd (single i 1)` and has coeff `1` at `single i 1`!
  have htau0 : (∀ d, (tauAlg F (MvPolynomial.X 0)).coeff d ≠ 0 → leOrd (Finsupp.single 0 1) d) ∧
      (tauAlg F (MvPolynomial.X 0)).coeff (Finsupp.single 0 1) = 1 := by
    have hv : tauAlg F (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [tauAlg]
    rw [hv]
    constructor
    · intro d hnz; rw [mv_coeff_X_ne hnz]; right; exact ⟨rfl, Or.inr ⟨rfl, le_rfl⟩⟩
    · rw [MvPolynomial.coeff_X, ite_eq_left rfl]
  have htau1 : (∀ d, (tauAlg F (MvPolynomial.X 1)).coeff d ≠ 0 → leOrd (Finsupp.single 1 1) d) ∧
      (tauAlg F (MvPolynomial.X 1)).coeff (Finsupp.single 1 1) = 1 := by
    have hv : tauAlg F (MvPolynomial.X 1) = MvPolynomial.X 1 + (MvPolynomial.X 0) ^ 2 - MvPolynomial.X 0 * MvPolynomial.X 1 := by simp [tauAlg]
    have hcoeff (d : Fin 3 →₀ ℕ) : (tauAlg F (MvPolynomial.X 1)).coeff d =
        (if d = exp3 0 1 0 then 1 else 0) + (if d = exp3 2 0 0 then 1 else 0) -
          (if d = exp3 1 1 0 then 1 else 0) := by
      have h1 : (MvPolynomial.X 1 : Poly3F F) = MvPolynomial.monomial (exp3 0 1 0) 1 := by
        rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by intro j; simp),
          Fin.prod_univ_three]; simp
      have h2 : (MvPolynomial.X 0 : Poly3F F) ^ 2 = MvPolynomial.monomial (exp3 2 0 0) 1 := by
        rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by intro j; simp),
          Fin.prod_univ_three]; simp
      have h3 : (MvPolynomial.X 0 : Poly3F F) * MvPolynomial.X 1 = MvPolynomial.monomial (exp3 1 1 0) 1 := by
        rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by intro j; simp),
          Fin.prod_univ_three]; simp
      rw [hv, h3, h1, h2, MvPolynomial.coeff_sub, MvPolynomial.coeff_add,
        MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      simp only [eq_comm]
    constructor
    · intro d hnz; rw [hcoeff] at hnz
      by_cases h1 : d = exp3 0 1 0
      · subst h1; right; simp [wt3]
      · by_cases h2 : d = exp3 2 0 0
        · subst h2; right; simp [wt3]
        · by_cases h3 : d = exp3 1 1 0
          · subst h3; left; simp [wt3]
          · exfalso; exact hnz (by simp [h1, h2, h3])
    · rw [hcoeff]
      have h1 : Finsupp.single (1 : Fin 3) 1 = exp3 0 1 0 := by ext j; fin_cases j <;> simp
      have h2 : Finsupp.single (1 : Fin 3) 1 ≠ exp3 2 0 0 := fun h => by simpa using congrArg (fun f => f 0) h
      have h3 : Finsupp.single (1 : Fin 3) 1 ≠ exp3 1 1 0 := fun h => by simpa using congrArg (fun f => f 0) h
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3]; ring
  have htau2 : (∀ d, (tauAlg F (MvPolynomial.X 2)).coeff d ≠ 0 → leOrd (Finsupp.single 2 1) d) ∧
      (tauAlg F (MvPolynomial.X 2)).coeff (Finsupp.single 2 1) = 1 := by
    have hm (a b c : ℕ) (r : F) :
        MvPolynomial.C r * (MvPolynomial.X 0 : Poly3F F) ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c =
          MvPolynomial.monomial (exp3 a b c) r := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_three]
      simp [mul_assoc]
    have hcoeff (d : Fin 3 →₀ ℕ) : (tauAlg F (MvPolynomial.X 2)).coeff d =
        (if d = exp3 0 0 1 then 1 else 0) + (if d = exp3 3 0 0 then 1 else 0) +
        (if d = exp3 1 1 0 then 2 else 0) - (if d = exp3 1 0 1 then 1 else 0) -
        (if d = exp3 0 1 1 then 1 else 0) - (if d = exp3 2 1 0 then 2 else 0) +
        (if d = exp3 1 1 1 then 1 else 0) := by
      have heq : tauAlg F (MvPolynomial.X 2) =
          MvPolynomial.monomial (exp3 0 0 1) 1 + MvPolynomial.monomial (exp3 3 0 0) 1 +
          MvPolynomial.monomial (exp3 1 1 0) 2 - MvPolynomial.monomial (exp3 1 0 1) 1 -
          MvPolynomial.monomial (exp3 0 1 1) 1 - MvPolynomial.monomial (exp3 2 1 0) 2 +
          MvPolynomial.monomial (exp3 1 1 1) 1 := by
        have hv : tauAlg F (MvPolynomial.X 2) =
            MvPolynomial.X 2 + (MvPolynomial.X 0) ^ 3 + 2 * MvPolynomial.X 0 * MvPolynomial.X 1 -
            MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 * MvPolynomial.X 2 -
            2 * (MvPolynomial.X 0) ^ 2 * MvPolynomial.X 1 +
            MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 := by simp [tauAlg]
        rw [hv]; simp only [← hm, map_one, map_ofNat, pow_zero, pow_one, one_mul, mul_one]
      rw [heq]
      simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial, eq_comm]
    constructor
    · intro d hnz; rw [hcoeff] at hnz
      by_cases h1 : d = exp3 0 0 1
      · subst h1; right; simp [wt3]
      · by_cases h2 : d = exp3 3 0 0
        · subst h2; right; simp [wt3]
        · by_cases h3 : d = exp3 1 1 0
          · subst h3; right; simp [wt3]
          · by_cases h4 : d = exp3 1 0 1
            · subst h4; left; simp [wt3]
            · by_cases h5 : d = exp3 0 1 1
              · subst h5; left; simp [wt3]
              · by_cases h6 : d = exp3 2 1 0
                · subst h6; left; simp [wt3]
                · by_cases h7 : d = exp3 1 1 1
                  · subst h7; left; simp [wt3]
                  · exfalso; exact hnz (by simp [h1, h2, h3, h4, h5, h6, h7])
    · rw [hcoeff]
      have h1 : Finsupp.single (2 : Fin 3) 1 = exp3 0 0 1 := by ext j; fin_cases j <;> simp
      have h2 : Finsupp.single (2 : Fin 3) 1 ≠ exp3 3 0 0 := fun h => by simpa using congrArg (fun f => f 0) h
      have h3 : Finsupp.single (2 : Fin 3) 1 ≠ exp3 1 1 0 := fun h => by simpa using congrArg (fun f => f 0) h
      have h4 : Finsupp.single (2 : Fin 3) 1 ≠ exp3 1 0 1 := fun h => by simpa using congrArg (fun f => f 0) h
      have h5 : Finsupp.single (2 : Fin 3) 1 ≠ exp3 0 1 1 := fun h => by simpa using congrArg (fun f => f 1) h
      have h6 : Finsupp.single (2 : Fin 3) 1 ≠ exp3 2 1 0 := fun h => by simpa using congrArg (fun f => f 0) h
      have h7 : Finsupp.single (2 : Fin 3) 1 ≠ exp3 1 1 1 := fun h => by simpa using congrArg (fun f => f 0) h
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
        ite_eq_right h6, ite_eq_right h7]; ring
  intro e he d hd hnz
  have hprod : tauAlg F (MvPolynomial.monomial e (1 : F)) =
      tauAlg F (MvPolynomial.X 0) ^ e 0 * tauAlg F (MvPolynomial.X 1) ^ e 1 * tauAlg F (MvPolynomial.X 2) ^ e 2 := by
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
      map_one, one_mul, Finsupp.prod_fintype _ _ (by intro j; simp),
      Fin.prod_univ_three, map_mul, map_mul, map_pow, map_pow, map_pow]
  have hp0 := hpow (e 0) htau0.1 htau0.2
  have hp1 := hpow (e 1) htau1.1 htau1.2
  have hp2 := hpow (e 2) htau2.1 htau2.2
  have he_sum : e 0 • Finsupp.single (0 : Fin 3) 1 + e 1 • Finsupp.single 1 1 + e 2 • Finsupp.single 2 1 = e := by
    ext j; fin_cases j <;> simp
  have hle_all : ∀ d', (tauAlg F (MvPolynomial.monomial e 1)).coeff d' ≠ 0 → leOrd e d' := by
    have h1 := hmul (hmul hp0.1 hp1.1) hp2.1
    rwa [← hprod, he_sum] at h1
  have hcoeff_e : (tauAlg F (MvPolynomial.monomial e 1)).coeff e = 1 := by
    have h1 := hmul_coeff_eq (hmul hp0.1 hp1.1) hp2.1
    rw [hmul_coeff_eq hp0.1 hp1.1, hp0.2, hp1.2, hp2.2, mul_one, mul_one, ← hprod, he_sum] at h1
    exact h1
  have hne : e ≠ d := by
    intro hEq; subst hEq
    rw [MvPolynomial.coeff_sub, hcoeff_e, MvPolynomial.coeff_monomial, ite_eq_left rfl, sub_self] at hnz
    exact hnz rfl
  have hnz' : (tauAlg F (MvPolynomial.monomial e 1)).coeff d ≠ 0 := by
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial, ite_eq_right hne, sub_zero] at hnz; exact hnz
  have hstr := hleOrd_eq (hle_all d hnz') hne
  have he1 : e 1 < B := by unfold wt3 B at *; omega
  have he2 : e 2 < B := by unfold wt3 B at *; omega
  have hd1 : d 1 < B := by unfold wt3 B at *; omega
  have hd2 : d 2 < B := by unfold wt3 B at *; omega
  dsimp only [rk]
  rcases hstr with hwt | ⟨hwt, h2 | ⟨h2, h1⟩⟩
  · have hsub_lt : s - wt3 d + 1 ≤ s - wt3 e := by omega
    have hmul_le : (s - wt3 d + 1) * (B * B) ≤ (s - wt3 e) * (B * B) := Nat.mul_le_mul_right _ hsub_lt
    have hrem : d 2 * B + d 1 < B * B := by nlinarith
    nlinarith
  · rw [hwt]
    have hmul_le : (d 2 + 1) * B ≤ e 2 * B := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  · rw [hwt, h2]; omega

/-- Exact polynomial identity on each fixed weight slice `S = b + 2 * c + 3 * d`:
`span { psiAlg (phiMinusAlg (X^e)) : wt3 e = S } = span { tauAlg (phiPlusAlg (X^e)) : wt3 e = S }`! -/
private lemma span_psi_phiMinus_eq_span_tau_phiPlus (S : ℕ) :
    Submodule.span F ((((exps3Lt (S + 1)).filter (fun e => wt3 e = S)).image fun e =>
      psiAlg F (phiMinusAlg F (MvPolynomial.monomial e (1 : F)))) : Set (Poly3F F)) =
    Submodule.span F ((((exps3Lt (S + 1)).filter (fun e => wt3 e = S)).image fun e =>
      tauAlg F (phiPlusAlg F (MvPolynomial.monomial e (1 : F)))) : Set (Poly3F F)) := by
  let u : Poly3F F := MvPolynomial.X 0
  let v : Poly3F F := MvPolynomial.X 1
  let w : Poly3F F := MvPolynomial.X 2
  let p : Poly3F F := 1 - u
  let q : Poly3F F := 1 - v
  let r : Poly3F F := (1 - v) * (1 - w)
  have hpsi_eq : ∀ e : Fin 3 →₀ ℕ,
      psiAlg F (phiMinusAlg F (MvPolynomial.monomial e (1 : F))) =
        p ^ e 0 * (p * q) ^ e 1 * (p * r) ^ e 2 := by
    intro e
    rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul, Finsupp.prod_fintype _ _ (by intro j; simp),
      Fin.prod_univ_three, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
      map_pow, map_pow, map_pow]
    have h0 : psiAlg F (phiMinusAlg F (MvPolynomial.X 0)) = p := by
      simp [psiAlg, phiMinusAlg, p, u]
    have h1 : psiAlg F (phiMinusAlg F (MvPolynomial.X 1)) = p * q := by
      simp [psiAlg, phiMinusAlg, p, q, u, v]; ring
    have h2 : psiAlg F (phiMinusAlg F (MvPolynomial.X 2)) = p * r := by
      simp [psiAlg, phiMinusAlg, p, r, u, v, w]; ring
    rw [h0, h1, h2]
  have htau_eq : ∀ e : Fin 3 →₀ ℕ,
      tauAlg F (phiPlusAlg F (MvPolynomial.monomial e (1 : F))) =
        p ^ e 0 * (p * q - p ^ 2) ^ e 1 * (p * r - 2 * p ^ 2 * q + p ^ 3) ^ e 2 := by
    intro e
    rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul, Finsupp.prod_fintype _ _ (by intro j; simp),
      Fin.prod_univ_three, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
      map_pow, map_pow, map_pow]
    have h0 : tauAlg F (phiPlusAlg F (MvPolynomial.X 0)) = p := by
      simp [tauAlg, phiPlusAlg, p, u]
    have h1 : tauAlg F (phiPlusAlg F (MvPolynomial.X 1)) = p * q - p ^ 2 := by
      simp [tauAlg, phiPlusAlg, p, q, u, v]; ring
    have h2 : tauAlg F (phiPlusAlg F (MvPolynomial.X 2)) = p * r - 2 * p ^ 2 * q + p ^ 3 := by
      simp [tauAlg, phiPlusAlg, p, q, r, u, v, w]; ring
    rw [h0, h1, h2]
  let W_minus := Submodule.span F ((((exps3Lt (S + 1)).filter (fun e => wt3 e = S)).image fun e =>
    psiAlg F (phiMinusAlg F (MvPolynomial.monomial e (1 : F)))) : Set (Poly3F F))
  let W_plus := Submodule.span F ((((exps3Lt (S + 1)).filter (fun e => wt3 e = S)).image fun e =>
    tauAlg F (phiPlusAlg F (MvPolynomial.monomial e (1 : F)))) : Set (Poly3F F))
  have hmem_minus (b c d : ℕ) (hw : b + 2 * c + 3 * d = S) :
      p ^ b * (p * q) ^ c * (p * r) ^ d ∈ W_minus := by
    have h := hpsi_eq (exp3 b c d)
    simp only [exp3_0, exp3_1, exp3_2] at h
    rw [← h]
    exact Submodule.subset_span (Finset.mem_image.mpr ⟨exp3 b c d,
      Finset.mem_filter.mpr ⟨mem_exps3Lt_iff.mpr (by unfold wt3; simp; omega), by unfold wt3; simp; omega⟩, rfl⟩)
  have hmem_plus (b c d : ℕ) (hw : b + 2 * c + 3 * d = S) :
      p ^ b * (p * q - p ^ 2) ^ c * (p * r - 2 * p ^ 2 * q + p ^ 3) ^ d ∈ W_plus := by
    have h := htau_eq (exp3 b c d)
    simp only [exp3_0, exp3_1, exp3_2] at h
    rw [← h]
    exact Submodule.subset_span (Finset.mem_image.mpr ⟨exp3 b c d,
      Finset.mem_filter.mpr ⟨mem_exps3Lt_iff.mpr (by unfold wt3; simp; omega), by unfold wt3; simp; omega⟩, rfl⟩)
  apply le_antisymm
  · -- Direction 1: `W_minus ≤ W_plus` by induction on `d` then `c`!
    rw [Submodule.span_le]; intro _ hmem
    rw [Finset.mem_coe, Finset.mem_image] at hmem; obtain ⟨e, he, rfl⟩ := hmem
    have hw : e 0 + 2 * e 1 + 3 * e 2 = S := (Finset.mem_filter.mp he).2
    rw [hpsi_eq]
    have hind : ∀ d c b, b + 2 * c + 3 * d = S → p ^ b * (p * q) ^ c * (p * r) ^ d ∈ W_plus := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ihd =>
        intro c
        induction c using Nat.strong_induction_on with
        | _ c ihc =>
          intro b hwt
          have hgen := hmem_plus b c d hwt
          let A : Poly3F F := p * q - p ^ 2
          let B : Poly3F F := p * r - 2 * p ^ 2 * q + p ^ 3
          have hexp_A : A ^ c = (p * q) ^ c + ∑ i ∈ Finset.range c,
              ((-1 : F) ^ (c - i) * (c.choose i : F)) • ((p * q) ^ i * p ^ (2 * (c - i))) := by
            have hsub_eq : A = p * q + (-p ^ 2) := by dsimp only [A]; ring
            rw [hsub_eq, add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero,
              Nat.cast_one, mul_one, mul_one, add_comm]
            congr 1; apply Finset.sum_congr rfl; intro i _
            rw [Algebra.smul_def, map_mul, map_pow, map_neg, map_one, map_natCast, neg_pow, ← pow_mul]
            ring
          have hexp_B : B ^ d = (p * r) ^ d + ∑ j ∈ Finset.range d,
              ∑ k ∈ Finset.range (d - j + 1),
                ((-2 : F) ^ k * ((d.choose j * (d - j).choose k : ℕ) : F)) •
                  ((p * r) ^ j * (p * q) ^ k * p ^ (k + 3 * (d - j - k))) := by
            have hsub_eq : B = p * r + ((-2 : Poly3F F) * (p * (p * q)) + p ^ 3) := by dsimp only [B]; ring
            rw [hsub_eq, add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero,
              Nat.cast_one, mul_one, mul_one, add_comm]
            congr 1; apply Finset.sum_congr rfl; intro j _
            rw [add_pow, Finset.mul_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro k _
            rw [Algebra.smul_def, map_mul, map_pow, map_neg, map_ofNat, map_natCast, Nat.cast_mul]
            simp only [mul_pow, ← pow_mul, pow_add]
            ring
          have hrew : p ^ b * (p * q) ^ c * (p * r) ^ d =
              p ^ b * A ^ c * B ^ d -
              (∑ i ∈ Finset.range c,
                ((-1 : F) ^ (c - i) * (c.choose i : F)) •
                  (p ^ (b + 2 * (c - i)) * (p * q) ^ i * (p * r) ^ d)) -
              (∑ j ∈ Finset.range d, ∑ k ∈ Finset.range (d - j + 1),
                ((-2 : F) ^ k * ((d.choose j * (d - j).choose k : ℕ) : F)) •
                  (p ^ (b + k + 3 * (d - j - k)) * (p * q) ^ (c + k) * (p * r) ^ j)) -
              (∑ i ∈ Finset.range c, ∑ j ∈ Finset.range d, ∑ k ∈ Finset.range (d - j + 1),
                ((-1 : F) ^ (c - i) * (c.choose i : F) * ((-2 : F) ^ k * ((d.choose j * (d - j).choose k : ℕ) : F))) •
                  (p ^ (b + 2 * (c - i) + k + 3 * (d - j - k)) * (p * q) ^ (i + k) * (p * r) ^ j)) := by
            have hexp_all : p ^ b * A ^ c * B ^ d =
                p ^ b * (p * q) ^ c * (p * r) ^ d +
                (∑ i ∈ Finset.range c,
                  ((-1 : F) ^ (c - i) * (c.choose i : F)) •
                    (p ^ (b + 2 * (c - i)) * (p * q) ^ i * (p * r) ^ d)) +
                (∑ j ∈ Finset.range d, ∑ k ∈ Finset.range (d - j + 1),
                  ((-2 : F) ^ k * ((d.choose j * (d - j).choose k : ℕ) : F)) •
                    (p ^ (b + k + 3 * (d - j - k)) * (p * q) ^ (c + k) * (p * r) ^ j)) +
                (∑ i ∈ Finset.range c, ∑ j ∈ Finset.range d, ∑ k ∈ Finset.range (d - j + 1),
                  ((-1 : F) ^ (c - i) * (c.choose i : F) * ((-2 : F) ^ k * ((d.choose j * (d - j).choose k : ℕ) : F))) •
                    (p ^ (b + 2 * (c - i) + k + 3 * (d - j - k)) * (p * q) ^ (i + k) * (p * r) ^ j)) := by
              rw [hexp_A, hexp_B]
              set S1 : Poly3F F := ∑ i ∈ Finset.range c,
                ((-1 : F) ^ (c - i) * (c.choose i : F)) • ((p * q) ^ i * p ^ (2 * (c - i)))
              set S2 : Poly3F F := ∑ j ∈ Finset.range d, ∑ k ∈ Finset.range (d - j + 1),
                ((-2 : F) ^ k * ((d.choose j * (d - j).choose k : ℕ) : F)) •
                  ((p * r) ^ j * (p * q) ^ k * p ^ (k + 3 * (d - j - k)))
              have hsplit : p ^ b * ((p * q) ^ c + S1) * ((p * r) ^ d + S2) =
                  p ^ b * (p * q) ^ c * (p * r) ^ d + p ^ b * S1 * (p * r) ^ d +
                  p ^ b * (p * q) ^ c * S2 + p ^ b * S1 * S2 := by ring
              rw [hsplit]
              have h1 : p ^ b * S1 * (p * r) ^ d = ∑ i ∈ Finset.range c,
                  ((-1 : F) ^ (c - i) * (c.choose i : F)) •
                    (p ^ (b + 2 * (c - i)) * (p * q) ^ i * (p * r) ^ d) := by
                dsimp only [S1]
                simp only [Finset.mul_sum, Finset.sum_mul, smul_mul_assoc, mul_smul_comm]
                apply Finset.sum_congr rfl; intro i _; congr 1; simp only [pow_add]; ring
              have h2 : p ^ b * (p * q) ^ c * S2 = ∑ j ∈ Finset.range d, ∑ k ∈ Finset.range (d - j + 1),
                  ((-2 : F) ^ k * ((d.choose j * (d - j).choose k : ℕ) : F)) •
                    (p ^ (b + k + 3 * (d - j - k)) * (p * q) ^ (c + k) * (p * r) ^ j) := by
                dsimp only [S2]
                simp only [Finset.mul_sum, mul_smul_comm]
                apply Finset.sum_congr rfl; intro j _
                apply Finset.sum_congr rfl; intro k _
                congr 1; simp only [pow_add]; ring
              have h3 : p ^ b * S1 * S2 = ∑ i ∈ Finset.range c, ∑ j ∈ Finset.range d,
                  ∑ k ∈ Finset.range (d - j + 1),
                  ((-1 : F) ^ (c - i) * (c.choose i : F) * ((-2 : F) ^ k * ((d.choose j * (d - j).choose k : ℕ) : F))) •
                    (p ^ (b + 2 * (c - i) + k + 3 * (d - j - k)) * (p * q) ^ (i + k) * (p * r) ^ j) := by
                dsimp only [S1, S2]
                rw [Finset.mul_sum (a := p ^ b), Finset.sum_mul]
                apply Finset.sum_congr rfl; intro i _
                simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
                apply Finset.sum_congr rfl; intro j _
                apply Finset.sum_congr rfl; intro k _
                congr 1
                · ring
                · simp only [pow_add]; ring
              rw [h1, h2, h3]
            rw [hexp_all]; abel
          rw [hrew]
          refine Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ hgen ?_) ?_) ?_
          · apply Submodule.sum_mem; intro i hi; rw [Finset.mem_range] at hi
            exact Submodule.smul_mem _ _ (ihc i hi _ (by omega))
          · apply Submodule.sum_mem; intro j hj; rw [Finset.mem_range] at hj
            apply Submodule.sum_mem; intro k hk; rw [Finset.mem_range] at hk
            exact Submodule.smul_mem _ _ (ihd j hj (c + k) _ (by omega))
          · apply Submodule.sum_mem; intro i hi; rw [Finset.mem_range] at hi
            apply Submodule.sum_mem; intro j hj; rw [Finset.mem_range] at hj
            apply Submodule.sum_mem; intro k hk; rw [Finset.mem_range] at hk
            exact Submodule.smul_mem _ _ (ihd j hj (i + k) _ (by omega))
    exact hind (e 2) (e 1) (e 0) hw
  · -- Direction 2: `W_plus ≤ W_minus` directly by expanding `A^c` and `B^d`!
    rw [Submodule.span_le]; intro _ hmem
    rw [Finset.mem_coe, Finset.mem_image] at hmem; obtain ⟨e, he, rfl⟩ := hmem
    have hw : e 0 + 2 * e 1 + 3 * e 2 = S := (Finset.mem_filter.mp he).2
    rw [htau_eq]
    have hA : (p * q - p ^ 2) ^ e 1 = ∑ i ∈ Finset.range (e 1 + 1),
        ((-1 : F) ^ (e 1 - i) * ((e 1).choose i : F)) • ((p * q) ^ i * p ^ (2 * (e 1 - i))) := by
      rw [sub_eq_add_neg, add_pow]
      apply Finset.sum_congr rfl; intro i _
      rw [Algebra.smul_def, map_mul, map_pow, map_neg, map_one (algebraMap F (Poly3F F)),
        map_natCast, neg_pow, ← pow_mul]; ring
    have hB : (p * r - 2 * p ^ 2 * q + p ^ 3) ^ e 2 =
        ∑ j ∈ Finset.range (e 2 + 1), ∑ k ∈ Finset.range (e 2 - j + 1),
          ((-2 : F) ^ k * (((e 2).choose j * (e 2 - j).choose k : ℕ) : F)) •
            ((p * r) ^ j * (p * q) ^ k * p ^ (k + 3 * (e 2 - j - k))) := by
      have hsub_eq : p * r - 2 * p ^ 2 * q + p ^ 3 = p * r + ((-2 : Poly3F F) * (p * (p * q)) + p ^ 3) := by ring
      rw [hsub_eq, add_pow]
      apply Finset.sum_congr rfl; intro j _
      rw [add_pow, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro k _
      rw [Algebra.smul_def, map_mul, map_pow, map_neg, map_ofNat, map_natCast, Nat.cast_mul]
      simp only [mul_pow, ← pow_mul, pow_add]; ring
    rw [hA, hB]
    rw [Finset.mul_sum (a := p ^ e 0), Finset.sum_mul]
    apply Submodule.sum_mem; intro i hi; rw [Finset.mem_range] at hi
    simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    apply Submodule.sum_mem; intro j hj; rw [Finset.mem_range] at hj
    apply Submodule.sum_mem; intro k hk; rw [Finset.mem_range] at hk
    apply Submodule.smul_mem
    apply Submodule.smul_mem
    have heq : p ^ e 0 * ((p * q) ^ i * p ^ (2 * (e 1 - i))) * ((p * r) ^ j * (p * q) ^ k * p ^ (k + 3 * (e 2 - j - k))) =
        p ^ (e 0 + 2 * (e 1 - i) + k + 3 * (e 2 - j - k)) * (p * q) ^ (i + k) * (p * r) ^ j := by
      simp only [pow_add]; ring
    rw [heq]
    exact hmem_minus _ _ _ (by omega)

/-- **Universal Characteristic-Free `Phi_- == Phi_+` Rank Equality (`finrank_phiMinus_eq_phiPlus`):**
Over EVERY field `F` of EVERY characteristic, `finrank (phiMinusImage F M J s) = finrank (phiPlusImage F M J s)`! -/
theorem finrank_phiMinus_eq_phiPlus (M J s : ℕ) :
    Module.finrank F (phiMinusImage F M J s) = Module.finrank F (phiPlusImage F M J s) := by
  let V := LinearMap.range (trunc3 (F := F) s)
  let psiV : V ≃ₗ[F] V := LinearEquiv.ofBijective
    { toFun := fun P => ⟨trunc3 s (psiAlg F P.1), ⟨psiAlg F P.1, rfl⟩⟩
      map_add' := fun _ _ => Subtype.ext (by simp [map_add])
      map_smul' := fun _ _ => Subtype.ext (by simp [map_smul]) }
    (bijective_trunc3_psi s)
  let tauV : V ≃ₗ[F] V := LinearEquiv.ofBijective
    { toFun := fun P => ⟨trunc3 s (tauAlg F P.1), ⟨tauAlg F P.1, rfl⟩⟩
      map_add' := fun _ _ => Subtype.ext (by simp [map_add])
      map_smul' := fun _ _ => Subtype.ext (by simp [map_smul]) }
    (bijective_trunc3_tau s)
  have hcomm_psi (P : Poly3F F) : trunc3 s (psiAlg F (trunc3 s P)) = trunc3 s (psiAlg F P) := by
    have hdiff : P - trunc3 s P ∈ ideal3 s := by
      intro e he; rw [MvPolynomial.coeff_sub, coeff_trunc3, ite_eq_left he, sub_self]
    have hmem := wt3_increasing_preserves_ideal3 (psiAlg F) psiAlg_X_wt3 hdiff
    have h0 : trunc3 s (psiAlg F (P - trunc3 s P)) = 0 := by
      rw [← LinearMap.mem_ker, ker_trunc3]; exact hmem
    rw [map_sub, map_sub, sub_eq_zero] at h0; exact h0.symm
  have hcomm_tau (P : Poly3F F) : trunc3 s (tauAlg F (trunc3 s P)) = trunc3 s (tauAlg F P) := by
    have hdiff : P - trunc3 s P ∈ ideal3 s := by
      intro e he; rw [MvPolynomial.coeff_sub, coeff_trunc3, ite_eq_left he, sub_self]
    have hmem := wt3_increasing_preserves_ideal3 (tauAlg F) tauAlg_X_wt3 hdiff
    have h0 : trunc3 s (tauAlg F (P - trunc3 s P)) = 0 := by
      rw [← LinearMap.mem_ker, ker_trunc3]; exact hmem
    rw [map_sub, map_sub, sub_eq_zero] at h0; exact h0.symm
  have hle_minus : phiMinusImage F M J s ≤ V := by
    rw [phiMinusImage, Submodule.span_le]; intro _ hmem
    rw [Finset.mem_coe, Finset.mem_image] at hmem; obtain ⟨e, _, rfl⟩ := hmem; exact ⟨_, rfl⟩
  have hle_plus : phiPlusImage F M J s ≤ V := by
    rw [phiPlusImage, Submodule.span_le]; intro _ hmem
    rw [Finset.mem_coe, Finset.mem_image] at hmem; obtain ⟨e, _, rfl⟩ := hmem; exact ⟨_, rfl⟩
  let A : Submodule F V := (phiMinusImage F M J s).comap V.subtype
  let B : Submodule F V := (phiPlusImage F M J s).comap V.subtype
  have hfinA : Module.finrank F A = Module.finrank F (phiMinusImage F M J s) :=
    (Submodule.comapSubtypeEquivOfLe hle_minus).finrank_eq
  have hfinB : Module.finrank F B = Module.finrank F (phiPlusImage F M J s) :=
    (Submodule.comapSubtypeEquivOfLe hle_plus).finrank_eq
  -- Prove `Submodule.map psiV A = Submodule.map tauV B`!
  have hmap_eq : Submodule.map psiV.toLinearMap A = Submodule.map tauV.toLinearMap B := by
    have hmap_val : ∀ (U : Submodule F (Poly3F F)) (hU : U ≤ V) (φV : V ≃ₗ[F] V)
        (hφ : ∀ P : V, (φV P).1 = trunc3 s (if φV = psiV then psiAlg F P.1 else tauAlg F P.1)),
        True := fun _ _ _ _ => trivial
    -- Compare images in `Poly3F F` via `V.subtype` injectivity:
    have hinj : Function.Injective V.subtype := Subtype.val_injective
    apply Submodule.map_injective_of_injective hinj
    -- Left side image in `Poly3F F` is `span { trunc3 s (psiAlg (phiMinusAlg (X^e))) : M ≤ wt3 e ≤ J }`!
    have hL : Submodule.map V.subtype (Submodule.map psiV.toLinearMap A) =
        Submodule.span F (((exps3Lt (J + 1)).filter (fun e => M ≤ wt3 e)).image fun e =>
          trunc3 s (psiAlg F (phiMinusAlg F (MvPolynomial.monomial e (1 : F))))) := by
      apply le_antisymm
      · rintro _ ⟨_, ⟨⟨P, hPV⟩, hPA, rfl⟩, rfl⟩
        change trunc3 s (psiAlg F P) ∈ _
        have hP : P ∈ phiMinusImage F M J s := hPA
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
        · intro _ hmem; rw [Finset.mem_coe, Finset.mem_image] at hmem; obtain ⟨e, he, rfl⟩ := hmem
          rw [hcomm_psi]
          exact Submodule.subset_span (Finset.mem_image.mpr ⟨e, he, rfl⟩)
        · simp
        · intro x y _ _ hx hy; rw [map_add, map_add]; exact Submodule.add_mem _ hx hy
        · intro a x _ hx; rw [map_smul, map_smul]; exact Submodule.smul_mem _ _ hx
      · rw [Submodule.span_le]; intro _ hmem
        rw [Finset.mem_coe, Finset.mem_image] at hmem; obtain ⟨e, he, rfl⟩ := hmem
        let x : V := ⟨trunc3 s (phiMinusAlg F (MvPolynomial.monomial e 1)), ⟨_, rfl⟩⟩
        refine ⟨psiV x, ⟨x, Submodule.subset_span (Finset.mem_image.mpr ⟨e, he, rfl⟩), rfl⟩, ?_⟩
        exact hcomm_psi _
    have hR : Submodule.map V.subtype (Submodule.map tauV.toLinearMap B) =
        Submodule.span F (((exps3Lt (J + 1)).filter (fun e => M ≤ wt3 e)).image fun e =>
          trunc3 s (tauAlg F (phiPlusAlg F (MvPolynomial.monomial e (1 : F))))) := by
      apply le_antisymm
      · rintro _ ⟨_, ⟨⟨P, hPV⟩, hPB, rfl⟩, rfl⟩
        change trunc3 s (tauAlg F P) ∈ _
        have hP : P ∈ phiPlusImage F M J s := hPB
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
        · intro _ hmem; rw [Finset.mem_coe, Finset.mem_image] at hmem; obtain ⟨e, he, rfl⟩ := hmem
          rw [hcomm_tau]
          exact Submodule.subset_span (Finset.mem_image.mpr ⟨e, he, rfl⟩)
        · simp
        · intro x y _ _ hx hy; rw [map_add, map_add]; exact Submodule.add_mem _ hx hy
        · intro a x _ hx; rw [map_smul, map_smul]; exact Submodule.smul_mem _ _ hx
      · rw [Submodule.span_le]; intro _ hmem
        rw [Finset.mem_coe, Finset.mem_image] at hmem; obtain ⟨e, he, rfl⟩ := hmem
        let x : V := ⟨trunc3 s (phiPlusAlg F (MvPolynomial.monomial e 1)), ⟨_, rfl⟩⟩
        refine ⟨tauV x, ⟨x, Submodule.subset_span (Finset.mem_image.mpr ⟨e, he, rfl⟩), rfl⟩, ?_⟩
        exact hcomm_tau _
    rw [hL, hR]
    -- Both sides equal `⨆ S ∈ Finset.Icc M J, Submodule.map (trunc3 s) (slice S)`!
    have hslice_eq : ∀ S,
        Submodule.map (trunc3 (F := F) s)
          (Submodule.span F ((((exps3Lt (S + 1)).filter (fun e => wt3 e = S)).image fun e =>
            psiAlg F (phiMinusAlg F (MvPolynomial.monomial e (1 : F)))) : Set (Poly3F F))) =
        Submodule.map (trunc3 (F := F) s)
          (Submodule.span F ((((exps3Lt (S + 1)).filter (fun e => wt3 e = S)).image fun e =>
            tauAlg F (phiPlusAlg F (MvPolynomial.monomial e (1 : F)))) : Set (Poly3F F))) := fun S =>
      congrArg (Submodule.map (trunc3 (F := F) s)) (span_psi_phiMinus_eq_span_tau_phiPlus S)
    apply le_antisymm
    · rw [Submodule.span_le]; intro _ hmem
      rw [Finset.mem_coe, Finset.mem_image] at hmem; obtain ⟨e, he, rfl⟩ := hmem
      have he_lt := mem_exps3Lt_iff.mp (Finset.mem_filter.mp he).1
      have he_ge := (Finset.mem_filter.mp he).2
      set S := wt3 e
      have hmemL : trunc3 s (psiAlg F (phiMinusAlg F (MvPolynomial.monomial e 1))) ∈
          Submodule.map (trunc3 (F := F) s)
            (Submodule.span F ((((exps3Lt (S + 1)).filter (fun d => wt3 d = S)).image fun d =>
              psiAlg F (phiMinusAlg F (MvPolynomial.monomial d (1 : F)))) : Set (Poly3F F))) :=
        ⟨_, Submodule.subset_span (Finset.mem_image.mpr ⟨e,
          Finset.mem_filter.mpr ⟨mem_exps3Lt_iff.mpr (Nat.lt_succ_self S), rfl⟩, rfl⟩), rfl⟩
      rw [hslice_eq S] at hmemL
      obtain ⟨P, hP, hPeq⟩ := hmemL
      rw [← hPeq]
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
      · intro _ hmem2; rw [Finset.mem_coe, Finset.mem_image] at hmem2; obtain ⟨d, hd, rfl⟩ := hmem2
        have hdS : wt3 d = S := (Finset.mem_filter.mp hd).2
        exact Submodule.subset_span (Finset.mem_image.mpr ⟨d,
          Finset.mem_filter.mpr ⟨mem_exps3Lt_iff.mpr (by omega), by omega⟩, rfl⟩)
      · simp
      · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
      · intro a x _ hx; rw [map_smul]; exact Submodule.smul_mem _ _ hx
    · rw [Submodule.span_le]; intro _ hmem
      rw [Finset.mem_coe, Finset.mem_image] at hmem; obtain ⟨e, he, rfl⟩ := hmem
      have he_lt := mem_exps3Lt_iff.mp (Finset.mem_filter.mp he).1
      have he_ge := (Finset.mem_filter.mp he).2
      set S := wt3 e
      have hmemR : trunc3 s (tauAlg F (phiPlusAlg F (MvPolynomial.monomial e 1))) ∈
          Submodule.map (trunc3 (F := F) s)
            (Submodule.span F ((((exps3Lt (S + 1)).filter (fun d => wt3 d = S)).image fun d =>
              tauAlg F (phiPlusAlg F (MvPolynomial.monomial d (1 : F)))) : Set (Poly3F F))) :=
        ⟨_, Submodule.subset_span (Finset.mem_image.mpr ⟨e,
          Finset.mem_filter.mpr ⟨mem_exps3Lt_iff.mpr (Nat.lt_succ_self S), rfl⟩, rfl⟩), rfl⟩
      rw [← hslice_eq S] at hmemR
      obtain ⟨P, hP, hPeq⟩ := hmemR
      rw [← hPeq]
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
      · intro _ hmem2; rw [Finset.mem_coe, Finset.mem_image] at hmem2; obtain ⟨d, hd, rfl⟩ := hmem2
        have hdS : wt3 d = S := (Finset.mem_filter.mp hd).2
        exact Submodule.subset_span (Finset.mem_image.mpr ⟨d,
          Finset.mem_filter.mpr ⟨mem_exps3Lt_iff.mpr (by omega), by omega⟩, rfl⟩)
      · simp
      · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
      · intro a x _ hx; rw [map_smul]; exact Submodule.smul_mem _ _ hx
  have h1 : Module.finrank F (Submodule.map psiV.toLinearMap A) = Module.finrank F A :=
    LinearEquiv.finrank_map_eq psiV A
  have h2 : Module.finrank F (Submodule.map tauV.toLinearMap B) = Module.finrank F B :=
    LinearEquiv.finrank_map_eq tauV B
  rw [← hfinA, ← hfinB, ← h1, ← h2, hmap_eq]

/-- **Universal Characteristic-Free `s <-> M` Swap Theorem (`finrank_phiPlus_swap`):**
For EVERY field `F` of EVERY characteristic and all `s ≤ J + 1, M ≤ J + 1`,
`finrank F (phiPlusImage F s J M) + p3Count s = finrank F (phiPlusImage F M J s) + p3Count M`! -/
theorem finrank_phiPlus_swap {s J M : ℕ} (hs : s ≤ J + 1) (hM : M ≤ J + 1) :
    Module.finrank F (phiPlusImage F s J M) + p3Count s =
      Module.finrank F (phiPlusImage F M J s) + p3Count M := by
  rw [finrank_phiPlus_add_eq_phiMinus hs hM, finrank_phiMinus_eq_phiPlus]

private def rowToPoly4Fun (q : ℕ) (g : ℤ) (P : JetPolys3 F) : Poly4F F :=
  ∑ ea ∈ (supp3 P).filter (fun ea => quadGrade ea.1 = q ∧ quadBlockG ea.1 ea.2 = g),
    MvPolynomial.monomial (exp4 (ea.1 1) (ea.1 2) (ea.1 3) (ea.1 0))
      ((-1 : F) ^ (ea.1 2) * coeff3 P ea.1 ea.2)

private lemma coeff_rowToPoly4Fun (q : ℕ) (g : ℤ) (P : JetPolys3 F) (d : Fin 4 →₀ ℕ) :
    (rowToPoly4Fun q g P).coeff d =
      if deg4 d = q ∧ 0 ≤ g + (q : ℤ) + (d 1 : ℤ) + 2 * (d 2 : ℤ) - (d 3 : ℤ) then
        (-1 : F) ^ (d 1) * coeff3 P (exp4 (d 3) (d 0) (d 1) (d 2))
          (g + (q : ℤ) + (d 1 : ℤ) + 2 * (d 2 : ℤ) - (d 3 : ℤ)).toNat
      else 0 := by
  unfold rowToPoly4Fun
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  split_ifs with hcond
  · let ea0 : (Fin 4 →₀ ℕ) × ℕ :=
      (exp4 (d 3) (d 0) (d 1) (d 2),
        (g + (q : ℤ) + (d 1 : ℤ) + 2 * (d 2 : ℤ) - (d 3 : ℤ)).toNat)
    have hea0_eq : exp4 (ea0.1 1) (ea0.1 2) (ea0.1 3) (ea0.1 0) = d := by
      ext j; fin_cases j <;> simp [ea0]
    by_cases hs : ea0 ∈ supp3 P
    · have hmem : ea0 ∈ (supp3 P).filter (fun ea => quadGrade ea.1 = q ∧ quadBlockG ea.1 ea.2 = g) :=
        Finset.mem_filter.mpr ⟨hs,
          by unfold quadGrade; simp [ea0]; unfold deg4 at hcond; omega,
          by unfold quadBlockG quadJetOrder; simp [ea0]; unfold deg4 at hcond; omega⟩
      rw [Finset.sum_eq_single ea0]
      · rw [ite_eq_left hea0_eq]; rfl
      · intro ea hea hne
        rw [ite_eq_right]; intro hEq; apply hne
        have hbg := (Finset.mem_filter.mp hea).2
        have h1 : ea.1 1 = d 0 := by simpa using congrArg (fun f : Fin 4 →₀ ℕ => f 0) hEq
        have h2 : ea.1 2 = d 1 := by simpa using congrArg (fun f : Fin 4 →₀ ℕ => f 1) hEq
        have h3 : ea.1 3 = d 2 := by simpa using congrArg (fun f : Fin 4 →₀ ℕ => f 2) hEq
        have h0 : ea.1 0 = d 3 := by simpa using congrArg (fun f : Fin 4 →₀ ℕ => f 3) hEq
        apply Prod.ext
        · ext j; fin_cases j <;> simp [ea0, h0, h1, h2, h3]
        · dsimp only [ea0]; unfold quadGrade quadBlockG quadJetOrder at hbg; unfold deg4 at hcond; omega
      · intro h'; exact (h' hmem).elim
    · rw [Finset.sum_eq_zero]
      · have h0 : coeff3 P ea0.1 ea0.2 = 0 := by
          by_contra hnz; exact hs (mem_supp3_iff.mpr hnz)
        change 0 = (-1 : F) ^ (d 1) * coeff3 P ea0.1 ea0.2
        rw [h0, mul_zero]
      · intro ea hea
        rw [ite_eq_right]; intro hEq; apply hs
        have hbg := (Finset.mem_filter.mp hea).2
        have h1 : ea.1 1 = d 0 := by simpa using congrArg (fun f : Fin 4 →₀ ℕ => f 0) hEq
        have h2 : ea.1 2 = d 1 := by simpa using congrArg (fun f : Fin 4 →₀ ℕ => f 1) hEq
        have h3 : ea.1 3 = d 2 := by simpa using congrArg (fun f : Fin 4 →₀ ℕ => f 2) hEq
        have h0 : ea.1 0 = d 3 := by simpa using congrArg (fun f : Fin 4 →₀ ℕ => f 3) hEq
        have heq_ea : ea = ea0 := by
          apply Prod.ext
          · ext j; fin_cases j <;> simp [ea0, h0, h1, h2, h3]
          · dsimp only [ea0]; unfold quadGrade quadBlockG quadJetOrder at hbg; unfold deg4 at hcond; omega
        rw [← heq_ea]; exact (Finset.mem_filter.mp hea).1
  · apply Finset.sum_eq_zero; intro ea hea
    rw [ite_eq_right]; intro hEq; apply hcond
    have hbg := (Finset.mem_filter.mp hea).2
    have h1 : ea.1 1 = d 0 := by simpa using congrArg (fun f : Fin 4 →₀ ℕ => f 0) hEq
    have h2 : ea.1 2 = d 1 := by simpa using congrArg (fun f : Fin 4 →₀ ℕ => f 1) hEq
    have h3 : ea.1 3 = d 2 := by simpa using congrArg (fun f : Fin 4 →₀ ℕ => f 2) hEq
    have h0 : ea.1 0 = d 3 := by simpa using congrArg (fun f : Fin 4 →₀ ℕ => f 3) hEq
    unfold quadGrade quadBlockG quadJetOrder at hbg
    refine ⟨by unfold deg4; omega, by omega⟩

/-- Exact bridge from `blockImage m B J C D q g` (in `JetPolys3 F`) to `symN` (in `Poly4F F`):
sign flip `X 2 ↦ -X 2` plus cyclic codomain relabeling `(X 1, X 2, X 3, X 0) ↦ (x₀, x₁, x₂, x₃)`! -/
private def rowToPoly4 (q : ℕ) (g : ℤ) : JetPolys3 F →ₗ[F] Poly4F F where
  toFun := rowToPoly4Fun q g
  map_add' P Q := by
    ext d; rw [MvPolynomial.coeff_add, coeff_rowToPoly4Fun, coeff_rowToPoly4Fun,
      coeff_rowToPoly4Fun, coeff3_add]; split_ifs <;> ring
  map_smul' c P := by
    ext d; simp only [RingHom.id_apply, MvPolynomial.coeff_smul, smul_eq_mul]
    rw [coeff_rowToPoly4Fun, coeff_rowToPoly4Fun, coeff3_smul]; split_ifs <;> ring

private lemma coeff_rowToPoly4 (q : ℕ) (g : ℤ) (P : JetPolys3 F) (d : Fin 4 →₀ ℕ) :
    (rowToPoly4 q g P).coeff d =
      if deg4 d = q ∧ 0 ≤ g + (q : ℤ) + (d 1 : ℤ) + 2 * (d 2 : ℤ) - (d 3 : ℤ) then
        (-1 : F) ^ (d 1) * coeff3 P (exp4 (d 3) (d 0) (d 1) (d 2))
          (g + (q : ℤ) + (d 1 : ℤ) + 2 * (d 2 : ℤ) - (d 3 : ℤ)).toNat
      else 0 :=
  coeff_rowToPoly4Fun q g P d

private lemma rowToPoly4_inj_on_block {q : ℕ} {g : ℤ} {P Q : JetPolys3 F}
    (hP : P ∈ blockSubspace q g) (hQ : Q ∈ blockSubspace q g)
    (heq : rowToPoly4 q g P = rowToPoly4 q g Q) : P = Q := by
  apply jetPolys3_ext; intro e a
  by_cases hbg : quadGrade e = q ∧ quadBlockG e a = g
  · let d := exp4 (e 1) (e 2) (e 3) (e 0)
    have hc := congrArg (fun R : Poly4F F => R.coeff d) heq
    rw [coeff_rowToPoly4, coeff_rowToPoly4] at hc
    have hcond : deg4 d = q ∧ 0 ≤ g + (q : ℤ) + (d 1 : ℤ) + 2 * (d 2 : ℤ) - (d 3 : ℤ) := by
      unfold quadGrade quadBlockG quadJetOrder at hbg
      refine ⟨by unfold deg4; simp [d]; omega, by simp [d]; omega⟩
    rw [ite_eq_left hcond, ite_eq_left hcond] at hc
    have he_eq : exp4 (d 3) (d 0) (d 1) (d 2) = e := by ext j; fin_cases j <;> simp [d]
    have ha_eq : (g + (q : ℤ) + (d 1 : ℤ) + 2 * (d 2 : ℤ) - (d 3 : ℤ)).toNat = a := by
      unfold quadGrade quadBlockG quadJetOrder at hbg; simp [d]; omega
    rw [he_eq, ha_eq] at hc
    exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hc
  · have hP0 : coeff3 P e a = 0 := by by_contra hnz; exact hbg (hP e a hnz)
    have hQ0 : coeff3 Q e a = 0 := by by_contra hnz; exact hbg (hQ e a hnz)
    rw [hP0, hQ0]

/-- Key algebraic identity: on any monomial `(e, a)` of block `(q, g)`,
`rowToPoly4 q g (pureQuadShift (mono3 e a 1)) = (-1)^(e 2) • symN F (monomial e 1)`! -/
private lemma rowToPoly4_pureQuadShift_mono3 {q : ℕ} {g : ℤ} {e : Fin 4 →₀ ℕ} {a : ℕ}
    (hq : quadGrade e = q) (hg : quadBlockG e a = g) :
    rowToPoly4 (F := F) q g (pureQuadShift (mono3 e a (1 : F))) =
      (-1 : F) ^ (e 2) • symN F (MvPolynomial.monomial e (1 : F)) := by
  let ev4 : JetPolys3 F →+* Poly4F F :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Polynomial.evalRingHom 1))
      ![MvPolynomial.X 3, MvPolynomial.X 0, -MvPolynomial.X 1, MvPolynomial.X 2]
  have hev4_mono : ∀ (e' : Fin 4 →₀ ℕ) (a' : ℕ) (c : F),
      ev4 (mono3 e' a' c) =
        MvPolynomial.monomial (exp4 (e' 1) (e' 2) (e' 3) (e' 0)) ((-1 : F) ^ (e' 2) * c) := by
    intro e' a' c
    rw [mono3_decomp, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]
    simp only [ev4, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', RingHom.comp_apply,
      Polynomial.coe_evalRingHom, Polynomial.eval_monomial, one_pow, mul_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_four,
      exp4_0, exp4_1, exp4_2, exp4_3, MvPolynomial.C_mul, MvPolynomial.C_pow, MvPolynomial.C_neg,
      MvPolynomial.C_1, neg_pow]
    ring
  have hev4_eq_row : ∀ R ∈ blockSubspace q g, rowToPoly4 q g R = ev4 R := by
    intro R hR
    conv_rhs => rw [jetPolys3_as_sum R, map_sum]
    ext d
    rw [MvPolynomial.coeff_sum]
    have hfilt : (supp3 R).filter (fun ea => quadGrade ea.1 = q ∧ quadBlockG ea.1 ea.2 = g) = supp3 R :=
      Finset.filter_true_of_mem fun ea hea => hR ea.1 ea.2 (mem_supp3_iff.mp hea)
    change (rowToPoly4Fun q g R).coeff d = _
    unfold rowToPoly4Fun
    rw [hfilt, MvPolynomial.coeff_sum]
    apply Finset.sum_congr rfl; intro ea _
    rw [hev4_mono]
  rw [hev4_eq_row _ (by rw [← hq, ← hg]; exact pureQuadShift_mem_block)]
  have hpq : pureQuadShift (mono3 e a (1 : F)) =
      MvPolynomial.C (Polynomial.monomial a (1 : F)) *
        (MvPolynomial.X 0 + MvPolynomial.C Polynomial.X * MvPolynomial.X 1 -
          MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 2 + MvPolynomial.C (Polynomial.X ^ 3) * MvPolynomial.X 3) ^ e 0 *
        (MvPolynomial.X 1 : JetPolys3 F) ^ e 1 * (MvPolynomial.X 2 : JetPolys3 F) ^ e 2 *
        (MvPolynomial.X 3 : JetPolys3 F) ^ e 3 := by
    rw [mono3_decomp, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
      pureQuadShift_C, pureQuadShift_X0, pureQuadShift_X1, pureQuadShift_X2, pureQuadShift_X3]
    ring
  rw [hpq, map_mul, map_mul, map_mul, map_mul, map_pow ev4, map_pow ev4, map_pow ev4, map_pow ev4]
  have hC : ev4 (MvPolynomial.C (Polynomial.monomial a (1 : F))) = 1 := by simp [ev4]
  have hX0 : ev4 (MvPolynomial.X 0 + MvPolynomial.C Polynomial.X * MvPolynomial.X 1 -
      MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 2 + MvPolynomial.C (Polynomial.X ^ 3) * MvPolynomial.X 3) =
      MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 + MvPolynomial.X 3 := by
    simp [ev4]; ring
  have hX1 : ev4 (MvPolynomial.X 1) = MvPolynomial.X 0 := by simp [ev4]
  have hX2 : ev4 (MvPolynomial.X 2) = -MvPolynomial.X 1 := by simp [ev4]
  have hX3 : ev4 (MvPolynomial.X 3) = MvPolynomial.X 2 := by simp [ev4]
  rw [hC, hX0, hX1, hX2, hX3, one_mul, neg_pow]
  rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul, Finsupp.prod_fintype _ _ (by intro j; simp),
    Fin.prod_univ_four, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]
  simp only [symN, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Algebra.smul_def, MvPolynomial.algebraMap_eq, map_pow, map_neg, map_one]
  ring

private def trunc4Fun (M : ℕ) (P : Poly4F F) : Poly4F F :=
  ∑ e ∈ P.support.filter (fun e => wt4 e < M), MvPolynomial.monomial e (P.coeff e)

private lemma coeff_trunc4Fun (M : ℕ) (P : Poly4F F) (e : Fin 4 →₀ ℕ) :
    (trunc4Fun M P).coeff e = if wt4 e < M then P.coeff e else 0 := by
  unfold trunc4Fun
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
  by_cases hlt : wt4 e < M
  · by_cases hs : e ∈ P.support
    · simp [hlt, hs]
    · simp [hlt, hs, MvPolynomial.notMem_support_iff.mp hs]
  · simp [hlt]

/-- Truncation `trunc4 M : Poly4F F →ₗ[F] Poly4F F` killing monomials of `wt4 ≥ M`. -/
def trunc4 (M : ℕ) : Poly4F F →ₗ[F] Poly4F F where
  toFun := trunc4Fun M
  map_add' P Q := by
    ext e; rw [MvPolynomial.coeff_add, coeff_trunc4Fun, coeff_trunc4Fun, coeff_trunc4Fun,
      MvPolynomial.coeff_add]; split_ifs <;> simp
  map_smul' c P := by
    ext e; simp only [RingHom.id_apply, MvPolynomial.coeff_smul, smul_eq_mul]
    rw [coeff_trunc4Fun, coeff_trunc4Fun, MvPolynomial.coeff_smul, smul_eq_mul]; split_ifs <;> simp

lemma coeff_trunc4 (M : ℕ) (P : Poly4F F) (e : Fin 4 →₀ ℕ) :
    (trunc4 M P).coeff e = if wt4 e < M then P.coeff e else 0 :=
  coeff_trunc4Fun M P e

lemma ker_trunc4 (M : ℕ) :
    LinearMap.ker (trunc4 (F := F) M) = (ideal4 M).restrictScalars F := by
  ext P; simp only [LinearMap.mem_ker, Submodule.restrictScalars_mem]
  constructor
  · intro h0 e he
    have := congrArg (fun Q : Poly4F F => Q.coeff e) h0
    simpa [coeff_trunc4, he] using this
  · intro hP; ext e; rw [coeff_trunc4, MvPolynomial.coeff_zero]
    split_ifs with he
    · exact hP e he
    · rfl

/-- When `g + q ≥ (M - 1) / 3` (true for all `g ≥ 0` and all stabilized `g = -s` with
`q ≥ s + (M - 1) / 3`), `rowToPoly4 q g` maps `quadTrunc m` to `trunc4 M`! -/
private lemma rowToPoly4_quadTrunc {m q : ℕ} {g : ℤ} {P : JetPolys3 F}
    (hP : P ∈ blockSubspace q g)
    (hauto : ∀ d : Fin 4 →₀ ℕ, deg4 d = q → wt4 d < ((m : ℤ) - g - (q : ℤ)).toNat →
      0 ≤ g + (q : ℤ) + (d 1 : ℤ) + 2 * (d 2 : ℤ) - (d 3 : ℤ)) :
    rowToPoly4 q g (quadTrunc m P) = trunc4 ((m : ℤ) - g - (q : ℤ)).toNat (rowToPoly4 q g P) := by
  ext d
  rw [coeff_rowToPoly4, coeff_trunc4, coeff_rowToPoly4]
  by_cases hdeg : deg4 d = q
  · by_cases hwt : wt4 d < ((m : ℤ) - g - (q : ℤ)).toNat
    · have ha_nn := hauto d hdeg hwt
      rw [ite_eq_left ⟨hdeg, ha_nn⟩, ite_eq_left hwt, ite_eq_left ⟨hdeg, ha_nn⟩, coeff3_quadTrunc]
      have hcw : contactWeight (exp4 (d 3) (d 0) (d 1) (d 2))
          (g + (q : ℤ) + (d 1 : ℤ) + 2 * (d 2 : ℤ) - (d 3 : ℤ)).toNat < m := by
        unfold contactWeight; unfold wt4 at hwt; simp; omega
      rw [ite_eq_left hcw]
    · rw [ite_eq_right hwt]
      by_cases hcond : deg4 d = q ∧ 0 ≤ g + (q : ℤ) + (d 1 : ℤ) + 2 * (d 2 : ℤ) - (d 3 : ℤ)
      · rw [ite_eq_left hcond, coeff3_quadTrunc]
        have hge : ¬ (contactWeight (exp4 (d 3) (d 0) (d 1) (d 2))
            (g + (q : ℤ) + (d 1 : ℤ) + 2 * (d 2 : ℤ) - (d 3 : ℤ)).toNat < m) := by
          unfold contactWeight; unfold wt4 at hwt; simp; omega
        rw [ite_eq_right hge, mul_zero]
      · rw [ite_eq_right hcond]
  · simp [hdeg]

/-- **Exact `T_Y`-Stabilization Theorem (`finrank_blockImage_eq_phiPlus`):**
Whenever `q ≤ B`, `g = -(s : ℤ)` with `s ≤ J`, `J ≤ q`, `s + (M - 1) / 3 ≤ q`, `J / 2 ≤ C`,
`J / 3 ≤ D` (where `M = ((m : ℤ) - g - q).toNat`), `blockImage` has the EXACT same dimension
as `phiPlusImage F s J M`! -/
theorem finrank_blockImage_eq_phiPlus {m B J C D q s : ℕ}
    (hqB : q ≤ B) (hJq : J ≤ q) (hC : J / 2 ≤ C) (hD : J / 3 ≤ D)
    (hstab : s + (((m : ℤ) + (s : ℤ) - (q : ℤ)).toNat - 1) / 3 ≤ q) :
    Module.finrank F (blockImage (F := F) m B J C D q (-(s : ℤ))) =
      Module.finrank F (phiPlusImage F s J ((m : ℤ) + (s : ℤ) - (q : ℤ)).toNat) := by
  set g : ℤ := -(s : ℤ)
  set M : ℕ := ((m : ℤ) - g - (q : ℤ)).toNat
  have hM_eq : ((m : ℤ) + (s : ℤ) - (q : ℤ)).toNat = M := by simp [M, g, sub_neg_eq_add]
  rw [hM_eq]
  have hauto : ∀ d : Fin 4 →₀ ℕ, deg4 d = q → wt4 d < M →
      0 ≤ g + (q : ℤ) + (d 1 : ℤ) + 2 * (d 2 : ℤ) - (d 3 : ℤ) := by
    intro d _ hwt; unfold wt4 at hwt; omega
  have hblk_le : blockImage (F := F) m B J C D q g ≤ blockSubspace q g := by
    rw [blockImage, Submodule.span_le]; intro _ hmem
    rw [Finset.mem_coe, Finset.mem_image] at hmem; obtain ⟨ea, hea, rfl⟩ := hmem
    intro e' a' hnz
    rw [coeff3_quadTrunc] at hnz; split_ifs at hnz with hlt
    · have hqg : quadGrade ea.1 = q ∧ quadBlockG ea.1 ea.2 = g := by
        unfold blockColSet at hea; rw [ite_eq_left hqB] at hea
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_Icc] at hea
        obtain ⟨d, _, c, _, b, _, hEq⟩ := hea; cases hEq
        exact ⟨by unfold quadGrade; simp [Finsupp.equivFunOnFinite]; omega,
          by unfold quadBlockG quadJetOrder; simp [Finsupp.equivFunOnFinite]; omega⟩
      exact (by rw [← hqg.1, ← hqg.2]; exact pureQuadShift_mem_block : pureQuadShift (mono3 ea.1 ea.2 (1 : F)) ∈ blockSubspace q g) e' a' hnz
    · exact (hnz rfl).elim
  -- Step 1: `rowToPoly4 q g` is injective on `blockImage`, mapping it onto `trunc4 M (symN (Dom))`.
  have hinj1 : Function.Injective ((rowToPoly4 (F := F) q g).domRestrict (blockImage m B J C D q g)) :=
    fun x y h => Subtype.ext (rowToPoly4_inj_on_block (hblk_le x.2) (hblk_le y.2) h)
  let NImg : Submodule F (Poly4F F) :=
    Submodule.span F (((exps3Lt (J + 1)).filter (fun e => s ≤ wt3 e)).image fun e =>
      trunc4 M (symN F (MvPolynomial.monomial (exp4 (q - (e 0 + e 1 + e 2)) (e 0) (e 1) (e 2)) (1 : F))))
  have hmap1 : LinearMap.range ((rowToPoly4 (F := F) q g).domRestrict (blockImage m B J C D q g)) = NImg := by
    apply le_antisymm
    · rintro _ ⟨⟨P, hP⟩, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
      · intro _ hmem; rw [Finset.mem_coe, Finset.mem_image] at hmem; obtain ⟨ea, hea, rfl⟩ := hmem
        have hqg : quadGrade ea.1 = q ∧ quadBlockG ea.1 ea.2 = g ∧ QuadBox B J C D ea.1 := by
          unfold blockColSet at hea; rw [ite_eq_left hqB] at hea
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_Icc] at hea
          obtain ⟨d, hd, c, hc, b, ⟨hlo, hhi⟩, hEq⟩ := hea; cases hEq
          refine ⟨by unfold quadGrade; simp [Finsupp.equivFunOnFinite]; omega,
            by unfold quadBlockG quadJetOrder; simp [Finsupp.equivFunOnFinite]; omega,
            ⟨by unfold quadGrade; simp [Finsupp.equivFunOnFinite]; omega,
             by unfold quadJetOrder; simp [Finsupp.equivFunOnFinite]; omega,
             by simp [Finsupp.equivFunOnFinite]; omega,
             by simp [Finsupp.equivFunOnFinite]; omega⟩⟩
        change rowToPoly4 q g (quadTrunc m (pureQuadShift (mono3 ea.1 ea.2 1))) ∈ NImg
        rw [rowToPoly4_quadTrunc (by rw [← hqg.1, ← hqg.2.1]; exact pureQuadShift_mem_block) hauto,
          rowToPoly4_pureQuadShift_mono3 hqg.1 hqg.2.1, map_smul]
        apply Submodule.smul_mem
        let e3 := exp3 (ea.1 1) (ea.1 2) (ea.1 3)
        have he4 : ea.1 = exp4 (q - (e3 0 + e3 1 + e3 2)) (e3 0) (e3 1) (e3 2) := by
          ext j; fin_cases j <;> simp [e3]
          have := hqg.1; unfold quadGrade at this; omega
        rw [he4]
        refine Submodule.subset_span (Finset.mem_image.mpr ⟨e3, Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩)
        · rw [mem_exps3Lt_iff]; have := hqg.2.2.2.1; unfold quadJetOrder at this; unfold wt3; simp [e3]; omega
        · have := hqg.2.1; unfold quadBlockG quadJetOrder at this; unfold wt3; simp [e3]; omega
      · simp
      · intro x y _ _ hx hy; change rowToPoly4 q g (x + y) ∈ NImg; rw [map_add]; exact Submodule.add_mem _ hx hy
      · intro a x _ hx; change rowToPoly4 q g (a • x) ∈ NImg; rw [map_smul]; exact Submodule.smul_mem _ _ hx
    · dsimp only [NImg]; rw [Submodule.span_le]; intro _ hmem
      rw [Finset.mem_coe, Finset.mem_image] at hmem; obtain ⟨e3, he3, rfl⟩ := hmem
      have hlt := mem_exps3Lt_iff.mp (Finset.mem_filter.mp he3).1
      have hge := (Finset.mem_filter.mp he3).2
      have hsum_le : e3 0 + e3 1 + e3 2 ≤ q := by unfold wt3 at hlt; omega
      let e4 := exp4 (q - (e3 0 + e3 1 + e3 2)) (e3 0) (e3 1) (e3 2)
      let a4 : ℕ := wt3 e3 - s
      have hbox : QuadBox B J C D e4 := by
        unfold QuadBox quadGrade quadJetOrder; simp [e4]; unfold wt3 at hlt; omega
      have hq4 : quadGrade e4 = q := by unfold quadGrade; simp [e4]; omega
      have hg4 : quadBlockG e4 a4 = g := by
        unfold quadBlockG quadJetOrder; simp [e4, a4]; unfold wt3 at hge ⊢; omega
      have hmem_col : (e4, a4) ∈ blockColSet B J C D q g := mem_blockColSet hbox hq4 hg4
      have hgen_mem : quadTrunc m (pureQuadShift (mono3 e4 a4 (1 : F))) ∈ blockImage m B J C D q g :=
        Submodule.subset_span (Finset.mem_image.mpr ⟨(e4, a4), hmem_col, rfl⟩)
      refine ⟨⟨(-1 : F) ^ (e4 2) • quadTrunc m (pureQuadShift (mono3 e4 a4 1)),
        Submodule.smul_mem _ _ hgen_mem⟩, ?_⟩
      rw [LinearMap.domRestrict_apply, map_smul,
        rowToPoly4_quadTrunc (by rw [← hq4, ← hg4]; exact pureQuadShift_mem_block) hauto,
        rowToPoly4_pureQuadShift_mono3 hq4 hg4, map_smul, smul_smul, ← pow_add, ← two_mul,
        pow_mul, neg_one_sq, one_pow, one_smul]
  have hrank1 : Module.finrank F (blockImage (F := F) m B J C D q g) = Module.finrank F NImg := by
    rw [← hmap1]; exact (LinearMap.finrank_range_of_inj hinj1).symm
  -- Step 2: `trunc4 M ∘ symLInv` is a bijection on `range (trunc4 M)`, mapping `NImg` onto `UImg`!
  let V4 := LinearMap.range (trunc4 (F := F) M)
  have hcomm_L (P : Poly4F F) : trunc4 M (symL F (trunc4 M P)) = trunc4 M (symL F P) := by
    have hdiff : P - trunc4 M P ∈ ideal4 M := fun e he => by
      rw [MvPolynomial.coeff_sub, coeff_trunc4, ite_eq_left he, sub_self]
    have h0 : trunc4 M (symL F (P - trunc4 M P)) = 0 := by
      rw [← LinearMap.mem_ker, ker_trunc4]; exact symL_preserves_ideal4 hdiff
    rw [map_sub, map_sub, sub_eq_zero] at h0; exact h0.symm
  have hcomm_Linv (P : Poly4F F) : trunc4 M (symLInv F (trunc4 M P)) = trunc4 M (symLInv F P) := by
    have hdiff : P - trunc4 M P ∈ ideal4 M := fun e he => by
      rw [MvPolynomial.coeff_sub, coeff_trunc4, ite_eq_left he, sub_self]
    have h0 : trunc4 M (symLInv F (P - trunc4 M P)) = 0 := by
      rw [← LinearMap.mem_ker, ker_trunc4]; exact symLInv_preserves_ideal4 hdiff
    rw [map_sub, map_sub, sub_eq_zero] at h0; exact h0.symm
  let LinvV4 : V4 ≃ₗ[F] V4 :=
    { toFun := fun P => ⟨trunc4 M (symLInv F P.1), ⟨_, rfl⟩⟩
      invFun := fun P => ⟨trunc4 M (symL F P.1), ⟨_, rfl⟩⟩
      left_inv := fun ⟨P, ⟨Q, hQ⟩⟩ => Subtype.ext (by
        dsimp only
        rw [hcomm_L, ← AlgHom.comp_apply, symL_comp_symLInv, AlgHom.id_apply, ← hQ]
        ext e; rw [coeff_trunc4, coeff_trunc4]; split_ifs <;> rfl)
      right_inv := fun ⟨P, ⟨Q, hQ⟩⟩ => Subtype.ext (by
        dsimp only
        rw [hcomm_Linv, ← AlgHom.comp_apply, symLInv_comp_symL, AlgHom.id_apply, ← hQ]
        ext e; rw [coeff_trunc4, coeff_trunc4]; split_ifs <;> rfl)
      map_add' := fun _ _ => Subtype.ext (by simp [map_add])
      map_smul' := fun _ _ => Subtype.ext (by simp [map_smul]) }
  let UImg : Submodule F (Poly4F F) :=
    Submodule.span F (((exps3Lt (J + 1)).filter (fun e => s ≤ wt3 e)).image fun e =>
      trunc4 M (symU F (MvPolynomial.monomial (exp4 (q - (e 0 + e 1 + e 2)) (e 0) (e 1) (e 2)) (1 : F))))
  have hN_le : NImg ≤ V4 := by
    dsimp only [NImg]; rw [Submodule.span_le]; intro _ hmem
    rw [Finset.mem_coe, Finset.mem_image] at hmem; obtain ⟨e, _, rfl⟩ := hmem; exact ⟨_, rfl⟩
  have hU_le : UImg ≤ V4 := by
    dsimp only [UImg]; rw [Submodule.span_le]; intro _ hmem
    rw [Finset.mem_coe, Finset.mem_image] at hmem; obtain ⟨e, _, rfl⟩ := hmem; exact ⟨_, rfl⟩
  have hmap2 : Submodule.map LinvV4.toLinearMap (NImg.comap V4.subtype) = UImg.comap V4.subtype := by
    apply Submodule.map_injective_of_injective V4.subtype_injective
    rw [Submodule.map_comap_eq_of_le (by rwa [Submodule.range_subtype])]
    apply le_antisymm
    · rintro _ ⟨_, ⟨⟨P, _⟩, hPN, rfl⟩, rfl⟩
      change trunc4 M (symLInv F P) ∈ UImg
      have hPN' : P ∈ NImg := hPN
      refine Submodule.span_induction (p := fun Q _ => trunc4 M (symLInv F Q) ∈ UImg) ?_ ?_ ?_ ?_ hPN'
      · intro _ hmem; rw [Finset.mem_coe, Finset.mem_image] at hmem; obtain ⟨e, he, rfl⟩ := hmem
        rw [hcomm_Linv, ← AlgHom.comp_apply, symLInv_comp_symN]
        exact Submodule.subset_span (Finset.mem_image.mpr ⟨e, he, rfl⟩)
      · simp
      · intro x y _ _ hx hy; rw [map_add, map_add]; exact Submodule.add_mem _ hx hy
      · intro a x _ hx; rw [map_smul, map_smul]; exact Submodule.smul_mem _ _ hx
    · dsimp only [UImg]; rw [Submodule.span_le]; intro _ hmem
      rw [Finset.mem_coe, Finset.mem_image] at hmem; obtain ⟨e, he, rfl⟩ := hmem
      let x : V4 := ⟨trunc4 M (symN F (MvPolynomial.monomial (exp4 (q - (e 0 + e 1 + e 2)) (e 0) (e 1) (e 2)) 1)),
        ⟨_, rfl⟩⟩
      refine ⟨LinvV4 x, ⟨x, Submodule.subset_span (Finset.mem_image.mpr ⟨e, he, rfl⟩), rfl⟩, ?_⟩
      change trunc4 M (symLInv F (trunc4 M (symN F _))) = _
      rw [hcomm_Linv, ← AlgHom.comp_apply, symLInv_comp_symN]
  have hrank2 : Module.finrank F NImg = Module.finrank F UImg := by
    rw [← (Submodule.comapSubtypeEquivOfLe hN_le).finrank_eq,
      ← (Submodule.comapSubtypeEquivOfLe hU_le).finrank_eq,
      ← LinearEquiv.finrank_map_eq LinvV4 (NImg.comap V4.subtype), hmap2]
  -- Step 3: `dehomog F` is injective on `UImg` (homogeneous of degree `q`!) and maps `UImg` onto `phiPlusImage`!
  have hsymU_deg : ∀ i : Fin 4, ∀ d, (symU F (MvPolynomial.X i)).coeff d ≠ 0 → deg4 d = 1 := by
    intro i d hnz; fin_cases i
    · have hv : symU F (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [symU]
      change (symU F (MvPolynomial.X 0)).coeff d ≠ 0 at hnz; rw [hv] at hnz
      rw [mv_coeff_X_ne hnz]; simp [deg4]
    · have hv : symU F (MvPolynomial.X 1) = MvPolynomial.X 0 - MvPolynomial.X 1 := by simp [symU]
      change (symU F (MvPolynomial.X 1)).coeff d ≠ 0 at hnz; rw [hv] at hnz
      rcases mv_coeff_sub_ne hnz with h1 | h2
      · rw [mv_coeff_X_ne h1]; simp [deg4]
      · rw [mv_coeff_X_ne h2]; simp [deg4]
    · have hv : symU F (MvPolynomial.X 2) = MvPolynomial.X 1 - MvPolynomial.X 2 := by simp [symU]
      change (symU F (MvPolynomial.X 2)).coeff d ≠ 0 at hnz; rw [hv] at hnz
      rcases mv_coeff_sub_ne hnz with h1 | h2
      · rw [mv_coeff_X_ne h1]; simp [deg4]
      · rw [mv_coeff_X_ne h2]; simp [deg4]
    · have hv : symU F (MvPolynomial.X 3) = MvPolynomial.X 2 - MvPolynomial.X 3 := by simp [symU]
      change (symU F (MvPolynomial.X 3)).coeff d ≠ 0 at hnz; rw [hv] at hnz
      rcases mv_coeff_sub_ne hnz with h1 | h2
      · rw [mv_coeff_X_ne h1]; simp [deg4]
      · rw [mv_coeff_X_ne h2]; simp [deg4]
  have hU_homog : ∀ P ∈ UImg, ∀ d, P.coeff d ≠ 0 → deg4 d = q := by
    intro P hP
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
    · intro _ hmem d hnz
      rw [Finset.mem_coe, Finset.mem_image] at hmem; obtain ⟨e, he, rfl⟩ := hmem
      rw [coeff_trunc4] at hnz; split_ifs at hnz with hlt
      · have hle : e 0 + e 1 + e 2 ≤ q := by
          have := mem_exps3Lt_iff.mp (Finset.mem_filter.mp he).1; unfold wt3 at this; omega
        exact linear_preserves_deg4 (symU F) hsymU_deg (fun d' hd' => by
          rw [MvPolynomial.coeff_monomial] at hd'; split_ifs at hd' with hEq
          · rw [← hEq]; unfold deg4; simp; omega
          · exact (hd' rfl).elim) d hnz
      · exact (hnz rfl).elim
    · intro d h; simp at h
    · intro x y _ _ hx hy d hnz
      rw [MvPolynomial.coeff_add] at hnz
      by_cases h1 : x.coeff d = 0
      · rw [h1, zero_add] at hnz; exact hy d hnz
      · exact hx d h1
    · intro a x _ hx d hnz; rw [MvPolynomial.coeff_smul] at hnz; exact hx d (right_ne_zero_of_mul hnz)
  have hinj3 : Function.Injective ((dehomog F).toLinearMap.domRestrict UImg) := by
    intro x y heq; apply Subtype.ext; ext d
    have hxy : x.1 - y.1 ∈ UImg := Submodule.sub_mem _ x.2 y.2
    by_cases hdq : deg4 d = q
    · have h0 : (dehomog F (x.1 - y.1)).coeff (exp3 (d 1) (d 2) (d 3)) = 0 := by
        have heq' : dehomog F x.1 = dehomog F y.1 := by simpa [LinearMap.domRestrict_apply] using heq
        rw [map_sub, sub_eq_zero.mpr heq', AddMonoidAlgebra.coeff_zero]; rfl
      rw [dehomog_coeff_of_homog (hU_homog _ hxy)] at h0
      have hle : (exp3 (d 1) (d 2) (d 3)) 0 + (exp3 (d 1) (d 2) (d 3)) 1 + (exp3 (d 1) (d 2) (d 3)) 2 ≤ q := by
        simp; unfold deg4 at hdq; omega
      rw [ite_eq_left hle] at h0
      have hd_eq : exp4 (q - (d 1 + d 2 + d 3)) (d 1) (d 2) (d 3) = d := by
        ext j; fin_cases j <;> simp; unfold deg4 at hdq; omega
      simpa [hd_eq, sub_eq_zero] using h0
    · have hx0 : x.1.coeff d = 0 := by by_contra h; exact hdq (hU_homog x.1 x.2 d h)
      have hy0 : y.1.coeff d = 0 := by by_contra h; exact hdq (hU_homog y.1 y.2 d h)
      rw [hx0, hy0]
  have hdehomog_trunc : ∀ {P : Poly4F F}, (∀ d, P.coeff d ≠ 0 → deg4 d = q) →
      dehomog F (trunc4 M P) = trunc3 M (dehomog F P) := by
    intro P hP; ext e3
    have htrP : ∀ d, (trunc4 M P).coeff d ≠ 0 → deg4 d = q := fun d h => by
      rw [coeff_trunc4] at h
      by_cases hlt : wt4 d < M
      · rw [ite_eq_left hlt] at h; exact hP d h
      · rw [ite_eq_right hlt] at h; exact (h rfl).elim
    rw [dehomog_coeff_of_homog htrP, coeff_trunc3, dehomog_coeff_of_homog hP]
    split_ifs with hle hlt
    · rw [coeff_trunc4, ite_eq_left (by unfold wt4; unfold wt3 at hlt; simp; omega)]
    · rw [coeff_trunc4, ite_eq_right (by unfold wt4; unfold wt3 at hlt; simp; omega)]
    · rfl
    · rfl
  have hmap3 : LinearMap.range ((dehomog F).toLinearMap.domRestrict UImg) = phiPlusImage F s J M := by
    apply le_antisymm
    · rintro _ ⟨⟨P, hP⟩, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
      · intro _ hmem; rw [Finset.mem_coe, Finset.mem_image] at hmem; obtain ⟨e, he, rfl⟩ := hmem
        have hle : e 0 + e 1 + e 2 ≤ q := by
          have := mem_exps3Lt_iff.mp (Finset.mem_filter.mp he).1; unfold wt3 at this; omega
        change dehomog F (trunc4 M (symU F _)) ∈ phiPlusImage F s J M
        rw [hdehomog_trunc (linear_preserves_deg4 (symU F) hsymU_deg (fun d' hd' => by
          rw [MvPolynomial.coeff_monomial] at hd'; split_ifs at hd' with hEq
          · rw [← hEq]; unfold deg4; simp; omega
          · exact (hd' rfl).elim)), ← AlgHom.comp_apply, dehomog_comp_symU, AlgHom.comp_apply,
          dehomog_monomial]
        have he_eq : exp3 (exp4 (q - (e 0 + e 1 + e 2)) (e 0) (e 1) (e 2) 1)
            (exp4 (q - (e 0 + e 1 + e 2)) (e 0) (e 1) (e 2) 2)
            (exp4 (q - (e 0 + e 1 + e 2)) (e 0) (e 1) (e 2) 3) = e := by
          ext j; fin_cases j <;> simp
        rw [he_eq]
        exact Submodule.subset_span (Finset.mem_image.mpr ⟨e, he, rfl⟩)
      · simp
      · intro x y _ _ hx hy; change dehomog F (x + y) ∈ _; rw [map_add]; exact Submodule.add_mem _ hx hy
      · intro a x _ hx; change dehomog F (a • x) ∈ _; rw [map_smul]; exact Submodule.smul_mem _ _ hx
    · rw [phiPlusImage, Submodule.span_le]; intro _ hmem
      rw [Finset.mem_coe, Finset.mem_image] at hmem; obtain ⟨e, he, rfl⟩ := hmem
      have hle : e 0 + e 1 + e 2 ≤ q := by
        have := mem_exps3Lt_iff.mp (Finset.mem_filter.mp he).1; unfold wt3 at this; omega
      let P4 := trunc4 M (symU F (MvPolynomial.monomial (exp4 (q - (e 0 + e 1 + e 2)) (e 0) (e 1) (e 2)) (1 : F)))
      refine ⟨⟨P4, Submodule.subset_span (Finset.mem_image.mpr ⟨e, he, rfl⟩)⟩, ?_⟩
      change dehomog F P4 = _
      rw [hdehomog_trunc (linear_preserves_deg4 (symU F) hsymU_deg (fun d' hd' => by
        rw [MvPolynomial.coeff_monomial] at hd'; split_ifs at hd' with hEq
        · rw [← hEq]; unfold deg4; simp; omega
        · exact (hd' rfl).elim)), ← AlgHom.comp_apply, dehomog_comp_symU, AlgHom.comp_apply,
        dehomog_monomial]
      have he_eq : exp3 (exp4 (q - (e 0 + e 1 + e 2)) (e 0) (e 1) (e 2) 1)
          (exp4 (q - (e 0 + e 1 + e 2)) (e 0) (e 1) (e 2) 2)
          (exp4 (q - (e 0 + e 1 + e 2)) (e 0) (e 1) (e 2) 3) = e := by
        ext j; fin_cases j <;> simp
      rw [he_eq]
  have hrank3 : Module.finrank F UImg = Module.finrank F (phiPlusImage F s J M) := by
    rw [← hmap3]; exact (LinearMap.finrank_range_of_inj hinj3).symm
  rw [hrank1, hrank2, hrank3]

/-- **Easy Full-Rank Lemma 1 (`M ≥ J + 1`, stabilized):**
`finrank F (phiPlusImage F s J M) = p3Count (J + 1) - p3Count s` whenever `s ≤ J + 1 ≤ M`. -/
theorem finrank_phiPlusImage_of_M_ge {s J M : ℕ} (hs : s ≤ J + 1) (hM : J + 1 ≤ M) :
    Module.finrank F (phiPlusImage F s J M) = p3Count (J + 1) - p3Count s := by
  let S := (exps3Lt (J + 1)).filter (fun e => s ≤ wt3 e)
  have hcard : S.card = p3Count (J + 1) - p3Count s := by
    have hsplit : S = exps3Lt (J + 1) \ exps3Lt s := by
      ext e; simp only [S, Finset.mem_filter, Finset.mem_sdiff, mem_exps3Lt_iff]; omega
    have hsub : exps3Lt s ⊆ exps3Lt (J + 1) := fun e he =>
      mem_exps3Lt_iff.mpr ((mem_exps3Lt_iff.mp he).trans_le hs)
    rw [hsplit, Finset.card_sdiff_of_subset hsub, card_exps3Lt, card_exps3Lt]
  have htr_id : ∀ P ∈ G3 F J, trunc3 M P = P := fun P hP => by
    ext e; rw [coeff_trunc3]
    split_ifs with hlt
    · rfl
    · exact ((mem_G3_iff.mp hP) e (by omega)).symm
  have hli : LinearIndependent F (fun e : S => trunc3 M (phiPlusAlg F (MvPolynomial.monomial e.1 (1 : F)))) := by
    rw [Fintype.linearIndependent_iff]; intro c hc e
    have hsum_G3 : ∑ d : S, c d • phiPlusAlg F (MvPolynomial.monomial d.1 (1 : F)) = 0 := by
      have h1 : ∀ d : S, trunc3 M (phiPlusAlg F (MvPolynomial.monomial d.1 (1 : F))) =
          phiPlusAlg F (MvPolynomial.monomial d.1 (1 : F)) := fun d =>
        htr_id _ (phiPlusAlg_mem_G3 (Submodule.subset_span
          (Finset.mem_image.mpr ⟨d.1, (Finset.mem_filter.mp d.2).1, rfl⟩)))
      simpa [h1] using hc
    have hpre : ∑ d : S, c d • (MvPolynomial.monomial d.1 (1 : F) : Poly3F F) = 0 := by
      have h2 := congrArg (phiMinusAlg F) hsum_G3
      simp only [map_sum, map_smul, map_zero] at h2
      have hinv : ∀ d : S, phiMinusAlg F (phiPlusAlg F (MvPolynomial.monomial d.1 (1 : F))) =
          MvPolynomial.monomial d.1 1 := fun d => by
        have := AlgHom.congr_fun (phiMinus_comp_phiPlus (F := F)) (MvPolynomial.monomial d.1 1)
        simpa using this
      simpa [hinv] using h2
    have hv := congrArg (fun P : Poly3F F => P.coeff e.1) hpre
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
      MvPolynomial.coeff_zero, smul_eq_mul, mul_ite, mul_one, mul_zero] at hv
    rw [Finset.sum_eq_single e] at hv
    · simpa using hv
    · intro d _ hne; exact ite_eq_right (fun h => hne (Subtype.ext h))
    · intro h'; exact (h' (Finset.mem_univ _)).elim
  have hsp : phiPlusImage F s J M =
      Submodule.span F (Set.range fun e : S => trunc3 M (phiPlusAlg F (MvPolynomial.monomial e.1 (1 : F)))) := by
    unfold phiPlusImage; congr 1; ext P; simp [S]
  rw [hsp, finrank_span_eq_card hli, Fintype.card_coe, hcard]

/-- **Easy Full-Rank Lemma 2 (`g ≥ 0`, ALL `q ≤ B`, `C ≥ J/2, D ≥ J/3`):**
For ANY `g ≥ 0`, `finrank F (blockImage m B J C D q g) = quadBlockNom m B J C D q g`! -/
theorem finrank_blockImage_eq_nom_of_nonneg {m B J C D q : ℕ} {g : ℤ}
    (hqB : q ≤ B) (hg : 0 ≤ g) (hC : J / 2 ≤ C) (hD : J / 3 ≤ D) :
    Module.finrank F (blockImage (F := F) m B J C D q g) = quadBlockNom m B J C D q g := by
  apply le_antisymm (Koala7065.QuadNodeRank.finrank_blockImage_le m B J C D q g)
  set M : ℕ := ((m : ℤ) - g - (q : ℤ)).toNat
  by_cases hM0 : M = 0
  · unfold quadBlockNom quadRowCount; dsimp only; rw [ite_eq_left hM0, zero_min]; exact Nat.zero_le _
  · -- For `g ≥ 0`, `rowToPoly4 q g` maps `blockImage` injectively onto `trunc4 M (symN (G4_{q, J}))`,
    -- and `symLInv` maps that onto `trunc4 M (symU (G4_{q, J}))` = `trunc4 M (G4_{q, J})` (since `symU`
    -- is an automorphism of `G4_{q, J}`!). Its basis is `{e : deg4 e = q, wt4 e ≤ min J (M - 1)}`,
    -- whose cardinality equals `min (quadRowCount m q g) (quadColCount B J C D q g)`!
    let K : ℕ := min J (M - 1)
    have hauto : ∀ d : Fin 4 →₀ ℕ, deg4 d = q → wt4 d < M →
        0 ≤ g + (q : ℤ) + (d 1 : ℤ) + 2 * (d 2 : ℤ) - (d 3 : ℤ) := by
      intro d hd _; unfold deg4 at hd; omega
    -- Compute `symU` invariance on `G4 q J`!
    let exps4Le (L : ℕ) : Finset (Fin 4 →₀ ℕ) :=
      (Finset.range (min q (L / 3) + 1)).biUnion fun d =>
        (Finset.range (min (q - d) ((L - 3 * d) / 2) + 1)).biUnion fun c =>
          (Finset.range (min (q - d - c) (L - 3 * d - 2 * c) + 1)).image fun b =>
            exp4 (q - b - c - d) b c d
    have hmem_exps4Le : ∀ {L : ℕ} {e : Fin 4 →₀ ℕ}, e ∈ exps4Le L ↔ deg4 e = q ∧ wt4 e ≤ L := by
      intro L e; unfold exps4Le deg4 wt4
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨d, hd, c, hc, b, hb, rfl⟩; simp; omega
      · rintro ⟨hqe, hwt⟩
        refine ⟨e 3, by omega, e 2, by omega, e 1, by omega, ?_⟩
        ext j; fin_cases j <;> simp; omega
    have hcard_exps4Le : ∀ L : ℕ, (exps4Le L).card =
        ∑ d ∈ Finset.range (min q (L / 3) + 1),
          ∑ c ∈ Finset.range (min (q - d) ((L - 3 * d) / 2) + 1),
            (min (q - d - c) (L - 3 * d - 2 * c) + 1) := by
      intro L; unfold exps4Le
      rw [Finset.card_biUnion]
      · apply Finset.sum_congr rfl; intro d _
        rw [Finset.card_biUnion]
        · apply Finset.sum_congr rfl; intro c _
          rw [Finset.card_image_of_injective, Finset.card_range]
          intro b₁ b₂ h; simpa using congrArg (fun f : Fin 4 →₀ ℕ => f 1) h
        · intro c₁ _ c₂ _ hne
          exact Finset.disjoint_left.mpr fun e h1 h2 => by
            rw [Finset.mem_image] at h1 h2
            obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, hEq⟩ := h2
            exact hne (by simpa using congrArg (fun f : Fin 4 →₀ ℕ => f 2) hEq.symm)
      · intro d₁ _ d₂ _ hne
        exact Finset.disjoint_left.mpr fun e h1 h2 => by
          simp only [Finset.mem_biUnion, Finset.mem_image] at h1 h2
          obtain ⟨_, _, _, _, rfl⟩ := h1; obtain ⟨_, _, _, _, hEq⟩ := h2
          exact hne (by simpa using congrArg (fun f : Fin 4 →₀ ℕ => f 3) hEq.symm)
    -- Show `quadColCount B J C D q g = (exps4Le J).card` and `quadRowCount m q g = (exps4Le (M - 1)).card`!
    have hcol_eq : quadColCount B J C D q g = (exps4Le J).card := by
      rw [hcard_exps4Le]; unfold quadColCount; rw [ite_eq_left hqB]
      have hd_min : min D (min q (J / 3)) = min q (J / 3) := by omega
      rw [hd_min]; apply Finset.sum_congr rfl; intro d hd; rw [Finset.mem_range] at hd
      have hc_min : min C (min (q - d) ((J - 3 * d) / 2)) = min (q - d) ((J - 3 * d) / 2) := by omega
      rw [hc_min]; apply Finset.sum_congr rfl; intro c _
      have hlo : (-g - 2 * (c : ℤ) - 3 * (d : ℤ)).toNat = 0 := by omega
      dsimp only; rw [hlo, Nat.sub_zero]
    have hrow_eq : quadRowCount m q g = (exps4Le (M - 1)).card := by
      have hcard_alt : (exps4Le (M - 1)).card =
          ∑ r ∈ Finset.range (min q ((M - 1) / 3) + 1),
            ∑ w ∈ Finset.range (min (q - r) ((M - 1 - 3 * r) / 2) + 1),
              (min (q - r - w) (M - 1 - 3 * r - 2 * w) + 1) := hcard_exps4Le (M - 1)
      rw [hcard_alt]; unfold quadRowCount; dsimp only; rw [ite_eq_right hM0]
      apply Finset.sum_congr rfl; intro r hr; rw [Finset.mem_range] at hr
      apply Finset.sum_congr rfl; intro w hw; rw [Finset.mem_range] at hw
      have hlo : ((r : ℤ) - 2 * (w : ℤ) - g - (q : ℤ)).toNat = 0 := by omega
      rw [hlo, Nat.sub_zero]
    have hnom_eq : quadBlockNom m B J C D q g = (exps4Le K).card := by
      unfold quadBlockNom; rw [hrow_eq, hcol_eq]
      by_cases hJM : J ≤ M - 1
      · have hK : K = J := min_eq_left hJM
        have hle : (exps4Le J).card ≤ (exps4Le (M - 1)).card :=
          Finset.card_le_card fun e he => hmem_exps4Le.mpr ⟨(hmem_exps4Le.mp he).1, (hmem_exps4Le.mp he).2.trans hJM⟩
        rw [hK, min_eq_right hle]
      · have hK : K = M - 1 := min_eq_right (by omega)
        have hle : (exps4Le (M - 1)).card ≤ (exps4Le J).card :=
          Finset.card_le_card fun e he => hmem_exps4Le.mpr ⟨(hmem_exps4Le.mp he).1, (hmem_exps4Le.mp he).2.trans (by omega)⟩
        rw [hK, min_eq_left hle]
    rw [hnom_eq]
    -- Produce `(exps4Le K).card` linearly independent vectors in `UImg` (= image of `blockImage` under `Linv ∘ rowToPoly4`)!
    have hblk_le : blockImage (F := F) m B J C D q g ≤ blockSubspace q g := by
      rw [blockImage, Submodule.span_le]; intro _ hmem
      rw [Finset.mem_coe, Finset.mem_image] at hmem; obtain ⟨ea, hea, rfl⟩ := hmem
      intro e' a' hnz; rw [coeff3_quadTrunc] at hnz; split_ifs at hnz with hlt
      · have hqg : quadGrade ea.1 = q ∧ quadBlockG ea.1 ea.2 = g := by
          unfold blockColSet at hea; rw [ite_eq_left hqB] at hea
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_Icc] at hea
          obtain ⟨d, _, c, _, b, _, hEq⟩ := hea; cases hEq
          exact ⟨by unfold quadGrade; simp [Finsupp.equivFunOnFinite]; omega,
            by unfold quadBlockG quadJetOrder; simp [Finsupp.equivFunOnFinite]; omega⟩
        exact (by rw [← hqg.1, ← hqg.2]; exact pureQuadShift_mem_block : pureQuadShift (mono3 ea.1 ea.2 (1 : F)) ∈ blockSubspace q g) e' a' hnz
      · exact (hnz rfl).elim
    let T : blockImage (F := F) m B J C D q g →ₗ[F] Poly4F F :=
      ((trunc4 M).comp ((symLInv F).toLinearMap.comp (rowToPoly4 q g))).domRestrict _
    have hsymUInv_deg : ∀ i : Fin 4, ∀ d, (symUInv F (MvPolynomial.X i)).coeff d ≠ 0 → deg4 d = 1 := by
      intro i d hnz; fin_cases i
      · have hv : symUInv F (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [symUInv]
        change (symUInv F (MvPolynomial.X 0)).coeff d ≠ 0 at hnz; rw [hv] at hnz
        rw [mv_coeff_X_ne hnz]; simp [deg4]
      · have hv : symUInv F (MvPolynomial.X 1) = MvPolynomial.X 0 - MvPolynomial.X 1 := by simp [symUInv]
        change (symUInv F (MvPolynomial.X 1)).coeff d ≠ 0 at hnz; rw [hv] at hnz
        rcases mv_coeff_sub_ne hnz with h1 | h2
        · rw [mv_coeff_X_ne h1]; simp [deg4]
        · rw [mv_coeff_X_ne h2]; simp [deg4]
      · have hv : symUInv F (MvPolynomial.X 2) = MvPolynomial.X 0 - MvPolynomial.X 1 - MvPolynomial.X 2 := by simp [symUInv]
        change (symUInv F (MvPolynomial.X 2)).coeff d ≠ 0 at hnz; rw [hv] at hnz
        rcases mv_coeff_sub_ne hnz with h12 | h3
        · rcases mv_coeff_sub_ne h12 with h1 | h2
          · rw [mv_coeff_X_ne h1]; simp [deg4]
          · rw [mv_coeff_X_ne h2]; simp [deg4]
        · rw [mv_coeff_X_ne h3]; simp [deg4]
      · have hv : symUInv F (MvPolynomial.X 3) = MvPolynomial.X 0 - MvPolynomial.X 1 - MvPolynomial.X 2 - MvPolynomial.X 3 := by simp [symUInv]
        change (symUInv F (MvPolynomial.X 3)).coeff d ≠ 0 at hnz; rw [hv] at hnz
        rcases mv_coeff_sub_ne hnz with h123 | h4
        · rcases mv_coeff_sub_ne h123 with h12 | h3
          · rcases mv_coeff_sub_ne h12 with h1 | h2
            · rw [mv_coeff_X_ne h1]; simp [deg4]
            · rw [mv_coeff_X_ne h2]; simp [deg4]
          · rw [mv_coeff_X_ne h3]; simp [deg4]
        · rw [mv_coeff_X_ne h4]; simp [deg4]
    have hsymUInv_wt : ∀ i : Fin 4, ∀ d, (symUInv F (MvPolynomial.X i)).coeff d ≠ 0 → wt4 d ≤ i.1 := by
      intro i d hnz; fin_cases i
      · have hv : symUInv F (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [symUInv]
        change (symUInv F (MvPolynomial.X 0)).coeff d ≠ 0 at hnz; rw [hv] at hnz
        rw [mv_coeff_X_ne hnz]; simp [wt4]
      · have hv : symUInv F (MvPolynomial.X 1) = MvPolynomial.X 0 - MvPolynomial.X 1 := by simp [symUInv]
        change (symUInv F (MvPolynomial.X 1)).coeff d ≠ 0 at hnz; rw [hv] at hnz
        rcases mv_coeff_sub_ne hnz with h1 | h2
        · rw [mv_coeff_X_ne h1]; simp [wt4]
        · rw [mv_coeff_X_ne h2]; simp [wt4]
      · have hv : symUInv F (MvPolynomial.X 2) = MvPolynomial.X 0 - MvPolynomial.X 1 - MvPolynomial.X 2 := by simp [symUInv]
        change (symUInv F (MvPolynomial.X 2)).coeff d ≠ 0 at hnz; rw [hv] at hnz
        rcases mv_coeff_sub_ne hnz with h12 | h3
        · rcases mv_coeff_sub_ne h12 with h1 | h2
          · rw [mv_coeff_X_ne h1]; simp [wt4]
          · rw [mv_coeff_X_ne h2]; simp [wt4]
        · rw [mv_coeff_X_ne h3]; simp [wt4]
      · have hv : symUInv F (MvPolynomial.X 3) = MvPolynomial.X 0 - MvPolynomial.X 1 - MvPolynomial.X 2 - MvPolynomial.X 3 := by simp [symUInv]
        change (symUInv F (MvPolynomial.X 3)).coeff d ≠ 0 at hnz; rw [hv] at hnz
        rcases mv_coeff_sub_ne hnz with h123 | h4
        · rcases mv_coeff_sub_ne h123 with h12 | h3
          · rcases mv_coeff_sub_ne h12 with h1 | h2
            · rw [mv_coeff_X_ne h1]; simp [wt4]
            · rw [mv_coeff_X_ne h2]; simp [wt4]
          · rw [mv_coeff_X_ne h3]; simp [wt4]
        · rw [mv_coeff_X_ne h4]; simp [wt4]
    have hcomm_Linv (P : Poly4F F) : trunc4 M (symLInv F (trunc4 M P)) = trunc4 M (symLInv F P) := by
      have hdiff : P - trunc4 M P ∈ ideal4 M := fun e he => by
        rw [MvPolynomial.coeff_sub, coeff_trunc4, ite_eq_left he, sub_self]
      have h0 : trunc4 M (symLInv F (P - trunc4 M P)) = 0 := by
        rw [← LinearMap.mem_ker, ker_trunc4]; exact symLInv_preserves_ideal4 hdiff
      rw [map_sub, map_sub, sub_eq_zero] at h0; exact h0.symm
    have hgen_in_range : ∀ d ∈ exps4Le J, trunc4 M (symU F (MvPolynomial.monomial d (1 : F))) ∈ LinearMap.range T := by
      intro d hd
      have ⟨hdq, hdJ⟩ := hmem_exps4Le.mp hd
      let a4 : ℕ := (g + (wt4 d : ℤ)).toNat
      have hbox : QuadBox B J C D d := by
        unfold QuadBox quadGrade quadJetOrder; unfold deg4 at hdq; unfold wt4 at hdJ; omega
      have hqd : quadGrade d = q := hdq
      have hgd : quadBlockG d a4 = g := by
        dsimp only [a4]; unfold quadBlockG quadJetOrder wt4; omega
      have hmem_col := mem_blockColSet hbox hqd hgd
      let P0 : JetPolys3 F := (-1 : F) ^ (d 2) • quadTrunc m (pureQuadShift (mono3 d a4 1))
      have hP0_mem : P0 ∈ blockImage (F := F) m B J C D q g :=
        Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image.mpr ⟨(d, a4), hmem_col, rfl⟩))
      refine ⟨⟨P0, hP0_mem⟩, ?_⟩
      change trunc4 M (symLInv F (rowToPoly4 q g P0)) = _
      dsimp only [P0]
      rw [map_smul, rowToPoly4_quadTrunc (by rw [← hqd, ← hgd]; exact pureQuadShift_mem_block) hauto,
        rowToPoly4_pureQuadShift_mono3 hqd hgd]
      simp only [map_smul, smul_smul]
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul, hcomm_Linv,
        ← AlgHom.comp_apply, symLInv_comp_symN]
    have hmono_in_range : ∀ e ∈ exps4Le K, MvPolynomial.monomial e (1 : F) ∈ LinearMap.range T := by
      intro e he
      have ⟨heq, heK⟩ := hmem_exps4Le.mp he
      have heJ : wt4 e ≤ J := heK.trans (min_le_left _ _)
      have heM : wt4 e < M := by have := heK.trans (min_le_right _ _); omega
      let Q := symUInv F (MvPolynomial.monomial e (1 : F))
      have hQ_supp : ∀ d ∈ Q.support, d ∈ exps4Le J := fun d hd => by
        have hnz := MvPolynomial.mem_support_iff.mp hd
        refine hmem_exps4Le.mpr ⟨?_, ?_⟩
        · exact linear_preserves_deg4 (symUInv F) hsymUInv_deg (fun d' hd' => by
            rw [MvPolynomial.coeff_monomial] at hd'
            by_cases h : e = d'
            · rwa [← h]
            · rw [ite_eq_right h] at hd'; exact (hd' rfl).elim) d hnz
        · exact weight_decreasing_preserves_le (symUInv F) hsymUInv_wt (fun d' hd' => by
            rw [MvPolynomial.coeff_monomial] at hd'
            by_cases h : e = d'
            · rwa [← h]
            · rw [ite_eq_right h] at hd'; exact (hd' rfl).elim) d hnz
      have hQ_img : trunc4 M (symU F Q) = MvPolynomial.monomial e (1 : F) := by
        have hinv := AlgHom.congr_fun (symU_comp_symUInv (F := F)) (MvPolynomial.monomial e 1)
        simp only [AlgHom.comp_apply, AlgHom.id_apply] at hinv
        rw [hinv]; ext d; rw [coeff_trunc4, MvPolynomial.coeff_monomial]
        by_cases h1 : wt4 d < M <;> by_cases h2 : e = d
        · simp [h1, h2]
        · simp [h1, h2]
        · subst h2; exact (h1 heM).elim
        · simp [h1, h2]
      rw [← hQ_img, Q.as_sum, map_sum, map_sum]
      apply Submodule.sum_mem; intro d hd
      have hsm : MvPolynomial.monomial d (Q.coeff d) = Q.coeff d • MvPolynomial.monomial d (1 : F) := by
        simp [MvPolynomial.smul_monomial]
      rw [hsm, map_smul, map_smul]
      exact Submodule.smul_mem _ _ (hgen_in_range d (hQ_supp d hd))
    have hli : LinearIndependent F (fun e : exps4Le K => (MvPolynomial.monomial e.1 (1 : F) : Poly4F F)) := by
      rw [Fintype.linearIndependent_iff]; intro c hc e
      have hv := congrArg (fun P : Poly4F F => P.coeff e.1) hc
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
        MvPolynomial.coeff_zero, smul_eq_mul, mul_ite, mul_one, mul_zero] at hv
      rw [Finset.sum_eq_single e] at hv
      · simpa using hv
      · intro e' _ hne; exact ite_eq_right (fun h => hne (Subtype.ext h))
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    have hle_span : Submodule.span F (Set.range fun e : exps4Le K => MvPolynomial.monomial e.1 (1 : F)) ≤
        LinearMap.range T := by
      rw [Submodule.span_le]; rintro _ ⟨e, rfl⟩; exact hmono_in_range e.1 e.2
    haveI : Module.Finite F (blockImage (F := F) m B J C D q g) :=
      Module.Finite.span_of_finite F (Finset.finite_toSet _)
    haveI : Module.Finite F (LinearMap.range T) := Module.Finite.range T
    have h1 : (exps4Le K).card ≤ Module.finrank F (LinearMap.range T) := by
      have := Submodule.finrank_mono hle_span
      rwa [finrank_span_eq_card hli, Fintype.card_coe] at this
    exact h1.trans (LinearMap.finrank_range_le T)

/-- Stabilized `stabUBDir s J M` bounds `finrank F (phiPlusImage F s J M)`. -/
theorem finrank_phiPlusImage_le_stabUBDir {s J M : ℕ} (hs : 1 ≤ s) (hsJ : s ≤ J) (hM : 1 ≤ M) :
    Module.finrank F (phiPlusImage F s J M) ≤ stabUBDir s J M := by
  let qRef : ℕ := max (max J M) (s + (M - 1) / 3)
  let mRef : ℕ := M + qRef - s
  have hM_eq : ((mRef : ℤ) + (s : ℤ) - (qRef : ℤ)).toNat = M := by omega
  have hstab : s + (((mRef : ℤ) + (s : ℤ) - (qRef : ℤ)).toNat - 1) / 3 ≤ qRef := by rw [hM_eq]; omega
  have hblk_eq := finrank_blockImage_eq_phiPlus (F := F) (m := mRef) (B := qRef) (J := J)
    (C := J / 2) (D := J / 3) (q := qRef) (s := s) le_rfl ((le_max_left J M).trans (le_max_left _ _)) le_rfl le_rfl hstab
  rw [hM_eq] at hblk_eq
  rw [← hblk_eq]
  -- Compare `quadBlockUBDir` at `(mRef, qRef, J, J/2, J/3, qRef, -s)` with `stabUBDir s J M`!
  unfold stabUBDir
  refine le_fold_min ?_ ?_
  · -- `finrank ≤ min (p3Count (J + 1) - p3Count s) (p3Count M)`
    apply le_min
    · rw [hblk_eq]
      have hcard : ((exps3Lt (J + 1)).filter (fun e => s ≤ wt3 e)).card = p3Count (J + 1) - p3Count s := by
        have hsplit : (exps3Lt (J + 1)).filter (fun e => s ≤ wt3 e) = exps3Lt (J + 1) \ exps3Lt s := by
          ext e; simp only [Finset.mem_filter, Finset.mem_sdiff, mem_exps3Lt_iff]; omega
        have hsub : exps3Lt s ⊆ exps3Lt (J + 1) := fun e he =>
          mem_exps3Lt_iff.mpr ((mem_exps3Lt_iff.mp he).trans_le (by omega))
        rw [hsplit, Finset.card_sdiff_of_subset hsub, card_exps3Lt, card_exps3Lt]
      exact ((finrank_span_le_card _).trans (by simpa using Finset.card_image_le)).trans_eq hcard
    · rw [hblk_eq]
      have hle : phiPlusImage F s J M ≤
          Submodule.span F ((exps3Lt M).image fun e => MvPolynomial.monomial e (1 : F)) := by
        rw [phiPlusImage, Submodule.span_le]; intro _ hmem
        rw [Finset.mem_coe, Finset.mem_image] at hmem; obtain ⟨e, _, rfl⟩ := hmem
        set Q := trunc3 M (phiPlusAlg F (MvPolynomial.monomial e (1 : F)))
        rw [Q.as_sum]; apply Submodule.sum_mem; intro d hd
        have hlt : wt3 d < M := by
          by_contra hge
          have h0 := coeff_trunc3 M (phiPlusAlg F (MvPolynomial.monomial e (1 : F))) d
          rw [ite_eq_right hge] at h0; exact (MvPolynomial.mem_support_iff.mp hd) h0
        have hsm : MvPolynomial.monomial d (Q.coeff d) = Q.coeff d • MvPolynomial.monomial d (1 : F) := by
          simp [MvPolynomial.smul_monomial]
        rw [hsm]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image.mpr ⟨d, mem_exps3Lt_iff.mpr hlt, rfl⟩))
      haveI : Module.Finite F (Submodule.span F (((exps3Lt M).image fun e => MvPolynomial.monomial e (1 : F)) : Set (Poly3F F))) :=
        Module.Finite.span_of_finite F (Finset.finite_toSet _)
      exact (Submodule.finrank_mono hle).trans
        (((finrank_span_le_card _).trans (by simpa using Finset.card_image_le)).trans_eq (card_exps3Lt M))
  · intro k _
    refine (finrank_blockImage_le_ubDirAt mRef qRef J (J / 2) (J / 3) qRef (-(s : ℤ)) k).trans ?_
    apply Nat.add_le_add
    · unfold quadColCountLe; rw [ite_eq_left le_rfl]
      have hd_eq : min (J / 3) (min qRef (min (J / 3) (k / 2))) = min (J / 3) (k / 2) := by omega
      rw [hd_eq]; apply Finset.sum_le_sum; intro d hd; rw [Finset.mem_range] at hd
      have hc_eq : min (J / 2) (min (qRef - d) (min ((J - 3 * d) / 2) (k - 2 * d))) =
          min ((J - 3 * d) / 2) (k - 2 * d) := by omega
      rw [hc_eq]; apply Finset.sum_le_sum; intro c hc; rw [Finset.mem_range] at hc
      dsimp only
      have hhi : min (qRef - d - c) (J - 3 * d - 2 * c) = J - 3 * d - 2 * c := by omega
      have hlo : (-(-(s : ℤ)) - 2 * (c : ℤ) - 3 * (d : ℤ)).toNat = s - (2 * c + 3 * d) := by omega
      rw [hhi, hlo]
    · unfold quadRowCountGt; dsimp only
      have hM' : ((mRef : ℤ) - -(s : ℤ) - (qRef : ℤ)).toNat = M := by omega
      rw [hM', ite_eq_right (by omega)]
      have hr_eq : min qRef ((M - 1) / 3) = (M - 1) / 3 := by omega
      rw [hr_eq]; apply Finset.sum_le_sum; intro r hr; rw [Finset.mem_range] at hr
      have hw_eq : min (qRef - r) ((M - 1 - 3 * r) / 2) = (M - 1 - 3 * r) / 2 := by omega
      rw [hw_eq]; apply Finset.sum_le_sum; intro w hw; rw [Finset.mem_range] at hw
      have hhi : min (qRef - r - w) (M - 1 - 3 * r - 2 * w) = M - 1 - 3 * r - 2 * w := by omega
      have hlo0 : ((r : ℤ) - 2 * (w : ℤ) - -(s : ℤ) - (qRef : ℤ)).toNat = 0 := by omega
      rw [hhi, hlo0, Nat.zero_max]

/-- **Main Block Upper Bound (`quad_block_ub_both`):**
Over EVERY field `F` of EVERY characteristic,
`finrank F (blockImage m B J C D q g) ≤ quadBlockUBBoth m B J C D q g`! -/
theorem quad_block_ub_both (m B J C D q : ℕ) (g : ℤ) :
    Module.finrank F (blockImage (F := F) m B J C D q g) ≤ quadBlockUBBoth m B J C D q g := by
  unfold quadBlockUBBoth
  dsimp only
  split_ifs with hq hg hcond
  · apply le_min (finrank_blockImage_le_ubDir m B J C D q g)
    obtain ⟨hs1, hsJ, hM1, hMJ, hJq, hstab, hC, hD⟩ := hcond
    set s : ℕ := (-g).toNat
    set M : ℕ := ((m : ℤ) - g - (q : ℤ)).toNat
    have hg_eq : g = -(s : ℤ) := by omega
    have hM_eq : ((m : ℤ) + (s : ℤ) - (q : ℤ)).toNat = M := by omega
    rw [hg_eq, finrank_blockImage_eq_phiPlus hq hJq hC hD (by omega), hM_eq]
    unfold stabUBBoth
    apply le_min (finrank_phiPlusImage_le_stabUBDir hs1 hsJ hM1)
    have hsw := finrank_phiPlus_swap (F := F) (s := s) (J := J) (M := M) (by omega) (by omega)
    have hdual := finrank_phiPlusImage_le_stabUBDir (F := F) (s := M) (J := J) (M := s) hM1 hMJ hs1
    omega
  · exact finrank_blockImage_le_ubDir m B J C D q g
  · exact finrank_blockImage_le_ubDir m B J C D q g
  · have hemp : blockColSet B J C D q g = ∅ := by unfold blockColSet; rw [ite_eq_right hq]
    simp [blockImage, hemp]

/-- **Total Node-Rank Upper Bound (`quadLocalRank_le_rank3UB`):**
Over EVERY field `F`, for ANY `S ≤ quadBoxSubmodule B J C D` and any node `(x, r)`,
`finrank F (range ((quadTrunc m ∘ quadShift x r)|_S)) ≤ rank3UB m B J C D`! -/
theorem quadLocalRank_le_rank3UB {m B J C D : ℕ} (x r : F) (S : Submodule F (JetPolys3 F))
    (hS : S ≤ quadBoxSubmodule B J C D) :
    Module.finrank F (LinearMap.range
      (((quadTrunc m).comp (quadShift x r).toLinearMap).domRestrict S)) ≤ rank3UB m B J C D := by
  have hle : LinearMap.range (((quadTrunc m).comp (quadShift x r).toLinearMap).domRestrict S) ≤
      totalBlockImage m B J C D := by
    rintro _ ⟨⟨P, hPS⟩, rfl⟩
    exact Koala7065.QuadNodeRank.quadTrunc_pureQuadShift_mem_totalBlockImage
      (recenter3_mem_quadBoxSubmodule x r (hS hPS))
  haveI : Module.Finite F (totalBlockImage (F := F) m B J C D) := finite_totalBlockImage m B J C D
  refine (Submodule.finrank_mono hle).trans ?_
  unfold totalBlockImage rank3UB
  have hfin_sup : ∀ s : Finset (ℕ × ℕ),
      Module.Finite F (⨆ p ∈ s, blockImage (F := F) m B J C D p.1 ((p.2 : ℤ) - (J : ℤ)) :
        Submodule F (JetPolys3 F)) ∧
      Module.finrank F (⨆ p ∈ s, blockImage (F := F) m B J C D p.1 ((p.2 : ℤ) - (J : ℤ)) :
        Submodule F (JetPolys3 F)) ≤
      ∑ p ∈ s, Module.finrank F (blockImage (F := F) m B J C D p.1 ((p.2 : ℤ) - (J : ℤ))) := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      have hbot : (⨆ p ∈ (∅ : Finset (ℕ × ℕ)), blockImage (F := F) m B J C D p.1 ((p.2 : ℤ) - (J : ℤ))) = ⊥ := by simp
      rw [hbot, Finset.sum_empty, finrank_bot]; exact ⟨inferInstance, le_rfl⟩
    | cons a s ha ih =>
      have hsup : (⨆ p ∈ Finset.cons a s ha, blockImage (F := F) m B J C D p.1 ((p.2 : ℤ) - (J : ℤ))) =
          blockImage (F := F) m B J C D a.1 ((a.2 : ℤ) - (J : ℤ)) ⊔
          ⨆ p ∈ s, blockImage (F := F) m B J C D p.1 ((p.2 : ℤ) - (J : ℤ)) := by
        rw [Finset.cons_eq_insert, Finset.iSup_insert]
      rw [hsup, Finset.sum_cons]
      haveI : Module.Finite F (blockImage (F := F) m B J C D a.1 ((a.2 : ℤ) - (J : ℤ))) :=
        Module.Finite.span_of_finite F (Finset.finite_toSet _)
      haveI := ih.1
      refine ⟨inferInstance, ?_⟩
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq
        (blockImage (F := F) m B J C D a.1 ((a.2 : ℤ) - (J : ℤ)))
        (⨆ p ∈ s, blockImage (F := F) m B J C D p.1 ((p.2 : ℤ) - (J : ℤ)))
      omega
  refine (hfin_sup _).2.trans ?_
  rw [Finset.sum_product]
  exact Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun u _ =>
    quad_block_ub_both m B J C D q ((u : ℤ) - (J : ℤ))

end HomogeneousSwapDuality

end

end Koala7065.QuadModRBlock

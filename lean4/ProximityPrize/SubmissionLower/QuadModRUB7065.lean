import ProximityPrize.SubmissionLower.QuadModRBlock7065

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

/-!
# Order-3 2D-Cut `D_3 = e_W + 2r + 2e_3` Block-Rank Upper Bound (`QuadModRUB7065.lean`)

Proves the characteristic-free 3-variable 2D-cut upper bound `stabUBD3 s J M` on stabilized
Order-3 blocks `phiPlusImage F s J M` and wires it into `quadBlockUBD3` and `rank3UBD3`
via `s <-> M` swap duality (`finrank_phiPlus_swap`), tightening `QuadModRBlock7065.rank3UB`
across all `mod-R` regimes (and directly closing borderline `(6..10, 5, 2, 1)` without
requiring `rj >= 5` support charts).

1. **Exact `(3, 1, 2)`-Weighted Change of Variables (`L3`, `U_inv`, `Φ_all`):**
   Maps `blockImage m q J (J/2) (J/3) q (-s)` injectively into `Poly3F F = F[y, w, z]`
   (weights `(3, 1, 2)`) truncated at `wt312 < M`, where generators become
   `Q_{d, t, c} = trunc312 M (w^(t - c - d) * (1 + w)^(c + 2*d) * (w + y - z)^c * z^d)`.
2. **Characteristic-Free Finite-Difference Vanishing (`coeff_VdtN_eq_zero_of_lt`):**
   For fixed `(d, t)`, the `c`-interval `S_{d, t}` is contiguous, so finite differences
   `V_{d, t, N} = Δ_c^N P_{d, t, c}` span the exact same subspace and satisfy BOTH `e_3 ≥ d`
   and `e_W + 2 * r + 2 * e_3 ≥ t + d + N` on every nonzero monomial (via Vandermonde's
   identity and the characteristic-free `ℤ` Pascal finite-difference theorem).
3. **Antitone 2D-Cut Bound (`finrank_phiPlusImage_le_of_antitoneCut`) & `O(M^2)` Memoized DP:**
   For any antitone cut `cut : ℕ → ℕ`, splitting spanning vectors at `t + d + N < cut d` vs
   `cut d ≤ t + d + N` gives `finrank ≤ ∑ e, (cPrefD3 s J M e (cut e) + rPrefD3 M e (cut e))`
   by `Submodule.finrank_sup_le`. Memoized list DP `stabUBD3` attains the exact minimum over
   all antitone cuts, yielding `quad_block_ub_d3` and `quadLocalRank_le_rank3UBD3`.
-/

namespace Koala7065.QuadModRUB

open Polynomial MvPolynomial Finset
open Koala7065.QuadNodeRank (JetPolys3 quadGrade quadJetOrder QuadBox quadBlockG contactWeight
  coeff3 mono3 coeff3_zero coeff3_add coeff3_smul coeff3_sum coeff3_mono3 mono3_decomp
  jetPolys3_ext jetPolys3_as_sum mem_supp3_iff supp3 pureQuadShift pureQuadShift_C
  pureQuadShift_X0 pureQuadShift_X1 pureQuadShift_X2 pureQuadShift_X3 pureQuadShift_mem_block
  recenter3 recenter3_mem_quadBoxSubmodule quadShift quadTrunc coeff3_quadTrunc
  quadBoxSubmodule blockSubspace blockColSet mem_blockColSet blockImage totalBlockImage
  finite_totalBlockImage)
open Koala7065.QuadModRBlock (Poly3F exp3 exp3_0 exp3_1 exp3_2 exp4 exp4_0 exp4_1 exp4_2 exp4_3
  p3Count phiPlusImage stabUBBoth quadBlockUBDir finrank_phiPlus_swap finrank_blockImage_eq_phiPlus
  finrank_phiPlusImage_le_stabUBDir finrank_blockImage_le_ubDir)
open scoped Polynomial BigOperators

/-! ### Section 1: Computable `O(M^2)` Memoized DP `stabUBD3` & `rank3UBD3` -/

/-- Exact `O(1)` column count `K_d(t) = #{c : 0 ≤ c ≤ (J - 3d)/2, c + d ≤ t ≤ c + d + min (J - s) (J - 3d - 2c)}`. -/
def colCountD3 (s J d t : ℕ) : ℕ :=
  if d ≤ t ∧ t + 2 * d ≤ J then
    min (t - d) (J - 2 * d - t) + 1 - (t - (d + (J - s)))
  else 0

/-- Exact count of `V_{d, t, N}` generators at level `d` with `t + d + N < D0` (and `t < M`). -/
def cPrefD3 (s J M d D0 : ℕ) : ℕ :=
  ∑ t ∈ Finset.range M, min (colCountD3 s J d t) (D0 - (t + d))

/-- Exact count of `(r, e_W, e_3)` rows with `3*r + e_W + 2*e_3 < M` and `D0 ≤ e_W + 2*r + 2*e_3`. -/
def rPrefD3 (M e3 D0 : ℕ) : ℕ :=
  ∑ D ∈ Finset.Ico D0 M,
    if 2 * e3 ≤ D then min ((D - 2 * e3) / 2) (M - 1 - D) + 1 else 0

/-- Linear-time suffix minimum on a list of natural numbers. -/
def sufMinList : List ℕ → List ℕ
  | [] => []
  | [x] => [x]
  | x :: xs =>
    let rest := sufMinList xs
    match rest with
    | [] => [x]
    | y :: _ => min x y :: rest

/-- Memoized DP row of length `M + 1` for `e = 0 .. (M - 1) / 2`. -/
def dpD3List (s J M : ℕ) : ℕ → List ℕ
  | 0 => List.ofFn fun D0 : Fin (M + 1) => cPrefD3 s J M 0 D0.1 + rPrefD3 M 0 D0.1
  | e + 1 =>
    let suf := sufMinList (dpD3List s J M e)
    List.ofFn fun D0 : Fin (M + 1) =>
      suf.getD D0.1 0 + cPrefD3 s J M (e + 1) D0.1 + rPrefD3 M (e + 1) D0.1

/-- Computable 2D-cut upper bound `stabUBD3 s J M` on `phiPlusImage F s J M`. -/
def stabUBD3 (s J M : ℕ) : ℕ :=
  if M = 0 then 0
  else (sufMinList (dpD3List s J M ((M - 1) / 2))).getD 0 0

/-- Stabilized two-sided upper bound combining `stabUBBoth` and `stabUBD3` (direct + `s <-> M` dual). -/
def stabUBD3Both (s J M : ℕ) : ℕ :=
  min (stabUBBoth s J M) (min (stabUBD3 s J M) (stabUBD3 M J s + p3Count M - p3Count s))

/-- Block-level `UB_D3` upper bound for `(m, B, J, C, D, q, g)`. -/
def quadBlockUBD3 (m B J C D q : ℕ) (g : ℤ) : ℕ :=
  let udir := quadBlockUBDir m B J C D q g
  if q ≤ B then
    if g < 0 then
      let s : ℕ := (-g).toNat
      let M : ℕ := ((m : ℤ) - g - (q : ℤ)).toNat
      if 1 ≤ s ∧ s ≤ J ∧ 1 ≤ M ∧ M ≤ J ∧ J ≤ q ∧ s + (M - 1) / 3 ≤ q ∧
          J / 2 ≤ C ∧ J / 3 ≤ D then
        min udir (stabUBD3Both s J M)
      else udir
    else udir
  else 0

/-- Total Order-3 node-rank upper bound `rank3UBD3 m B J C D` (sum of `quadBlockUBD3`). -/
def rank3UBD3 (m B J C D : ℕ) : ℕ :=
  ∑ q ∈ Finset.range (B + 1),
    ∑ u ∈ Finset.range (m + J),
      quadBlockUBD3 m B J C D q ((u : ℤ) - (J : ℤ))

/-! ### Section 2: `sufMinList` & Memoized DP Witness Extraction -/

section DPWitness

private lemma sufMinList_length (l : List ℕ) : (sufMinList l).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      change (match sufMinList (y :: ys) with | [] => [x] | z :: _ => min x z :: sufMinList (y :: ys)).length = _
      cases h : sufMinList (y :: ys) with
      | nil => rw [h] at ih; simp at ih
      | cons z zs =>
        rw [h] at ih
        simp only [List.length_cons] at ih ⊢
        omega

private lemma dpD3List_length (s J M e : ℕ) : (dpD3List s J M e).length = M + 1 := by
  cases e <;> simp [dpD3List]

private lemma sufMinList_exists_ge (l : List ℕ) (i : ℕ) (hi : i < l.length) :
    ∃ j, i ≤ j ∧ j < l.length ∧ (sufMinList l).getD i 0 = l.getD j 0 := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases xs with
    | nil =>
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; exact ⟨0, le_rfl, by simp, rfl⟩
    | cons y ys =>
      have hlen : (sufMinList (y :: ys)).length = (y :: ys).length := sufMinList_length (y :: ys)
      cases hsuf : sufMinList (y :: ys) with
      | nil => rw [hsuf] at hlen; simp at hlen
      | cons z zs =>
        have hstep : sufMinList (x :: y :: ys) = min x z :: z :: zs := by
          change (match sufMinList (y :: ys) with | [] => [x] | w :: _ => min x w :: sufMinList (y :: ys)) = _
          rw [hsuf]
        cases i with
        | zero =>
          rw [hstep]
          by_cases hxz : x ≤ z
          · refine ⟨0, le_rfl, by simp, ?_⟩
            simp [min_eq_left hxz]
          · obtain ⟨j, hj0, hjlen, hjeq⟩ := ih 0 (by simp)
            rw [hsuf] at hjeq
            refine ⟨j + 1, Nat.zero_le _, by simpa using hjlen, ?_⟩
            simp only [List.getD_cons_zero, min_eq_right (le_of_not_ge hxz)]
            simpa using hjeq
        | succ i' =>
          rw [hstep]
          have hi' : i' < (y :: ys).length := by simp at hi ⊢; omega
          obtain ⟨j, hjge, hjlen, hjeq⟩ := ih i' hi'
          rw [hsuf] at hjeq
          refine ⟨j + 1, Nat.succ_le_succ hjge, by simpa using hjlen, ?_⟩
          simpa using hjeq

private lemma getD_ofFn {n : ℕ} (f : Fin n → ℕ) (i : ℕ) (hi : i < n) :
    (List.ofFn f).getD i 0 = f ⟨i, hi⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hi]; rfl

private lemma exists_antitoneCut_eq_dpD3List (s J M e : ℕ) :
    ∀ D0 ≤ M, ∃ cut : ℕ → ℕ,
      (∀ a b, a ≤ b → b ≤ e → cut b ≤ cut a) ∧
      (∀ a ≤ e, cut a ≤ M) ∧
      cut e = D0 ∧
      (∑ a ∈ Finset.range (e + 1), (cPrefD3 s J M a (cut a) + rPrefD3 M a (cut a))) =
        (dpD3List s J M e).getD D0 0 := by
  induction e with
  | zero =>
    intro D0 hD0
    refine ⟨fun _ => D0, fun _ _ _ _ => le_rfl, fun _ _ => hD0, rfl, ?_⟩
    rw [Finset.sum_range_one]
    change cPrefD3 s J M 0 D0 + rPrefD3 M 0 D0 =
      (List.ofFn fun x : Fin (M + 1) => cPrefD3 s J M 0 x.1 + rPrefD3 M 0 x.1).getD D0 0
    exact (getD_ofFn (fun x : Fin (M + 1) => cPrefD3 s J M 0 x.1 + rPrefD3 M 0 x.1) D0
      (Nat.lt_succ_of_le hD0)).symm
  | succ e ih =>
    intro D0 hD0
    have hlen : (dpD3List s J M e).length = M + 1 := dpD3List_length s J M e
    obtain ⟨Dprev, hge, hlt, hmin⟩ := sufMinList_exists_ge (dpD3List s J M e) D0 (by omega)
    have hDprev : Dprev ≤ M := by omega
    obtain ⟨cutP, hantiP, hleP, hendP, hsumP⟩ := ih Dprev hDprev
    let cut : ℕ → ℕ := fun a => if a ≤ e then cutP a else D0
    refine ⟨cut, ?_, ?_, ?_, ?_⟩
    · intro a b hab hb
      dsimp only [cut]
      by_cases ha : a ≤ e
      · by_cases hb' : b ≤ e
        · rw [ite_eq_left hb', ite_eq_left ha]; exact hantiP a b hab hb'
        · rw [ite_eq_right hb', ite_eq_left ha]
          have h1 : cutP e ≤ cutP a := hantiP a e ha le_rfl
          rw [hendP] at h1; omega
      · have hb' : ¬ b ≤ e := by omega
        rw [ite_eq_right hb', ite_eq_right ha]
    · intro a ha
      dsimp only [cut]; split_ifs with hae
      · exact hleP a hae
      · exact hD0
    · dsimp only [cut]; rw [ite_eq_right (by omega)]
    · rw [Finset.sum_range_succ]
      have hcongr : (∑ a ∈ Finset.range (e + 1), (cPrefD3 s J M a (cut a) + rPrefD3 M a (cut a))) =
          ∑ a ∈ Finset.range (e + 1), (cPrefD3 s J M a (cutP a) + rPrefD3 M a (cutP a)) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have hae : a ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        simp only [cut, ite_eq_left hae]
      rw [hcongr, hsumP, ← hmin]
      have hlast : cut (e + 1) = D0 := by dsimp only [cut]; rw [ite_eq_right (by omega)]
      rw [hlast]
      have hget : (dpD3List s J M (e + 1)).getD D0 0 =
          (sufMinList (dpD3List s J M e)).getD D0 0 +
            cPrefD3 s J M (e + 1) D0 + rPrefD3 M (e + 1) D0 := by
        change (List.ofFn fun x : Fin (M + 1) =>
          (sufMinList (dpD3List s J M e)).getD x.1 0 +
            cPrefD3 s J M (e + 1) x.1 + rPrefD3 M (e + 1) x.1).getD D0 0 = _
        exact getD_ofFn _ D0 (Nat.lt_succ_of_le hD0)
      rw [hget]; omega

private lemma exists_antitoneCut_eq_stabUBD3 (s J M : ℕ) (hM : 1 ≤ M) :
    ∃ cut : ℕ → ℕ,
      (∀ a b, a ≤ b → cut b ≤ cut a) ∧
      (∀ a, cut a ≤ M) ∧
      (∑ e ∈ Finset.range ((M - 1) / 2 + 1), (cPrefD3 s J M e (cut e) + rPrefD3 M e (cut e))) =
        stabUBD3 s J M := by
  set em : ℕ := (M - 1) / 2
  have hlen : (dpD3List s J M em).length = M + 1 := dpD3List_length s J M em
  obtain ⟨Dlast, _, hDlast_lt, hmin⟩ := sufMinList_exists_ge (dpD3List s J M em) 0 (by omega)
  obtain ⟨cut0, hanti0, hle0, _, hsum0⟩ := exists_antitoneCut_eq_dpD3List s J M em Dlast (by omega)
  let cut : ℕ → ℕ := fun a => if a ≤ em then cut0 a else 0
  refine ⟨cut, ?_, ?_, ?_⟩
  · intro a b hab
    dsimp only [cut]
    split_ifs with hb ha
    · exact hanti0 a b hab hb
    · omega
    · exact Nat.zero_le _
    · exact le_rfl
  · intro a; dsimp only [cut]; split_ifs with ha
    · exact hle0 a ha
    · exact Nat.zero_le _
  · have hcongr : (∑ e ∈ Finset.range (em + 1), (cPrefD3 s J M e (cut e) + rPrefD3 M e (cut e))) =
        ∑ e ∈ Finset.range (em + 1), (cPrefD3 s J M e (cut0 e) + rPrefD3 M e (cut0 e)) := by
      refine Finset.sum_congr rfl fun e he => ?_
      have hem : e ≤ em := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
      simp only [cut, ite_eq_left hem]
    rw [hcongr, hsum0, ← hmin]
    unfold stabUBD3; rw [ite_eq_right (by omega)]

end DPWitness

/-! ### Section 3: Characteristic-Free Finite-Difference Identities in `ℤ` -/

section FiniteDiff3

private def fDiff3 : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0, f, c => f c
  | N + 1, f, c => fDiff3 N (fun x => f (x + 1) - f x) c

private lemma fDiff3_zero (N c : ℕ) : fDiff3 N (fun _ => (0 : ℤ)) c = 0 := by
  induction N generalizing c with
  | zero => rfl
  | succ N ih =>
    change fDiff3 N (fun _ => (0 : ℤ) - 0) c = 0
    simpa only [sub_self] using ih c

private lemma fDiff3_add (N : ℕ) (f g : ℕ → ℤ) (c : ℕ) :
    fDiff3 N (fun x => f x + g x) c = fDiff3 N f c + fDiff3 N g c := by
  induction N generalizing f g c with
  | zero => rfl
  | succ N ih =>
    change fDiff3 N (fun x => (f (x + 1) + g (x + 1)) - (f x + g x)) c = _
    have hfun : (fun x => (f (x + 1) + g (x + 1)) - (f x + g x)) =
        (fun x => (f (x + 1) - f x) + (g (x + 1) - g x)) := by ext x; ring
    rw [hfun]
    exact ih (fun x => f (x + 1) - f x) (fun x => g (x + 1) - g x) c

private lemma fDiff3_const_mul (N : ℕ) (a : ℤ) (f : ℕ → ℤ) (c : ℕ) :
    fDiff3 N (fun x => a * f x) c = a * fDiff3 N f c := by
  induction N generalizing f c with
  | zero => rfl
  | succ N ih =>
    change fDiff3 N (fun x => a * f (x + 1) - a * f x) c = _
    have hfun : (fun x => a * f (x + 1) - a * f x) = (fun x => a * (f (x + 1) - f x)) := by
      ext x; ring
    rw [hfun]; exact ih (fun x => f (x + 1) - f x) c

private lemma fDiff3_sum {ι : Type*} (s : Finset ι) (N : ℕ) (f : ι → ℕ → ℤ) (c : ℕ) :
    fDiff3 N (fun x => ∑ i ∈ s, f i x) c = ∑ i ∈ s, fDiff3 N (f i) c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fDiff3_zero]
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = (fun x => f a x + ∑ i ∈ s, f i x) := by
      ext x; exact Finset.sum_insert ha
    rw [hfun, fDiff3_add, ih, Finset.sum_insert ha]

private lemma fDiff3_eq_sum (N : ℕ) (f : ℕ → ℤ) (c₀ : ℕ) :
    fDiff3 N f c₀ = ∑ j ∈ Finset.range (N + 1),
      (-1 : ℤ) ^ (N - j) * ((N.choose j : ℕ) : ℤ) * f (c₀ + j) := by
  induction N generalizing f c₀ with
  | zero => simp [fDiff3]
  | succ N ih =>
    change fDiff3 N (fun x => f (x + 1) - f x) c₀ = _
    rw [ih]
    have hsplit : ∑ j ∈ Finset.range (N + 1),
        (-1 : ℤ) ^ (N - j) * ((N.choose j : ℕ) : ℤ) * (f (c₀ + j + 1) - f (c₀ + j)) =
      (∑ j ∈ Finset.range (N + 1), (-1 : ℤ) ^ (N - j) * ((N.choose j : ℕ) : ℤ) * f (c₀ + (j + 1))) -
      (∑ j ∈ Finset.range (N + 1), (-1 : ℤ) ^ (N - j) * ((N.choose j : ℕ) : ℤ) * f (c₀ + j)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit]
    rw [Finset.sum_range_succ (fun j => (-1 : ℤ) ^ (N - j) * ((N.choose j : ℕ) : ℤ) * f (c₀ + (j + 1))) N]
    rw [Finset.sum_range_succ' (fun j => (-1 : ℤ) ^ (N - j) * ((N.choose j : ℕ) : ℤ) * f (c₀ + j)) N]
    rw [Finset.sum_range_succ' (fun j => (-1 : ℤ) ^ (N + 1 - j) * (((N + 1).choose j : ℕ) : ℤ) * f (c₀ + j)) (N + 1)]
    rw [Finset.sum_range_succ (fun j => (-1 : ℤ) ^ (N + 1 - (j + 1)) * (((N + 1).choose (j + 1) : ℕ) : ℤ) * f (c₀ + (j + 1))) N]
    have hmid :
        (∑ j ∈ Finset.range N, (-1 : ℤ) ^ (N - j) * ((N.choose j : ℕ) : ℤ) * f (c₀ + (j + 1))) -
        (∑ j ∈ Finset.range N, (-1 : ℤ) ^ (N - (j + 1)) * ((N.choose (j + 1) : ℕ) : ℤ) * f (c₀ + (j + 1))) =
        ∑ j ∈ Finset.range N, (-1 : ℤ) ^ (N + 1 - (j + 1)) * (((N + 1).choose (j + 1) : ℕ) : ℤ) * f (c₀ + (j + 1)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hsub1 : N + 1 - (j + 1) = N - j := by omega
      have hsub2 : N - j = (N - (j + 1)) + 1 := by omega
      have hch : (((N + 1).choose (j + 1) : ℕ) : ℤ) = ((N.choose j : ℕ) : ℤ) + ((N.choose (j + 1) : ℕ) : ℤ) := by
        exact_mod_cast Nat.choose_succ_succ N j
      rw [hsub1, hch, hsub2, pow_succ]; ring
    have hhead : (-1 : ℤ) ^ (N - N) * ((N.choose N : ℕ) : ℤ) * f (c₀ + (N + 1)) =
        (-1 : ℤ) ^ (N + 1 - (N + 1)) * (((N + 1).choose (N + 1) : ℕ) : ℤ) * f (c₀ + (N + 1)) := by simp
    have htail : -((-1 : ℤ) ^ (N - 0) * ((N.choose 0 : ℕ) : ℤ) * f (c₀ + 0)) =
        (-1 : ℤ) ^ (N + 1 - 0) * (((N + 1).choose 0 : ℕ) : ℤ) * f (c₀ + 0) := by simp [pow_succ]
    linarith

private lemma fDiff3_choose_mul_choose_eq_zero (N p m c₀ : ℕ) (hlt : p + m < N) :
    fDiff3 N (fun x => ((x.choose p * x.choose m : ℕ) : ℤ)) c₀ = 0 := by
  induction N generalizing p m c₀ with
  | zero => omega
  | succ N ih =>
    cases p with
    | zero =>
      cases m with
      | zero =>
        change fDiff3 N (fun x => (((x + 1).choose 0 * (x + 1).choose 0 : ℕ) : ℤ) -
          ((x.choose 0 * x.choose 0 : ℕ) : ℤ)) c₀ = 0
        simpa only [Nat.choose_zero_right, mul_one, Nat.cast_one, sub_self] using fDiff3_zero N c₀
      | succ m' =>
        have hstep : (fun x : ℕ => (((x + 1).choose 0 * (x + 1).choose (m' + 1) : ℕ) : ℤ) -
            ((x.choose 0 * x.choose (m' + 1) : ℕ) : ℤ)) =
            (fun x : ℕ => ((x.choose 0 * x.choose m' : ℕ) : ℤ)) := by
          ext x
          have hch : (((x + 1).choose (m' + 1) : ℕ) : ℤ) =
              ((x.choose m' : ℕ) : ℤ) + ((x.choose (m' + 1) : ℕ) : ℤ) := by
            exact_mod_cast Nat.choose_succ_succ x m'
          simp only [Nat.choose_zero_right, one_mul, hch]; ring
        change fDiff3 N (fun x => (((x + 1).choose 0 * (x + 1).choose (m' + 1) : ℕ) : ℤ) -
            ((x.choose 0 * x.choose (m' + 1) : ℕ) : ℤ)) c₀ = 0
        rw [hstep]; exact ih 0 m' c₀ (by omega)
    | succ p' =>
      cases m with
      | zero =>
        have hstep : (fun x : ℕ => (((x + 1).choose (p' + 1) * (x + 1).choose 0 : ℕ) : ℤ) -
            ((x.choose (p' + 1) * x.choose 0 : ℕ) : ℤ)) =
            (fun x : ℕ => ((x.choose p' * x.choose 0 : ℕ) : ℤ)) := by
          ext x
          have hch : (((x + 1).choose (p' + 1) : ℕ) : ℤ) =
              ((x.choose p' : ℕ) : ℤ) + ((x.choose (p' + 1) : ℕ) : ℤ) := by
            exact_mod_cast Nat.choose_succ_succ x p'
          simp only [Nat.choose_zero_right, mul_one, hch]; ring
        change fDiff3 N (fun x => (((x + 1).choose (p' + 1) * (x + 1).choose 0 : ℕ) : ℤ) -
            ((x.choose (p' + 1) * x.choose 0 : ℕ) : ℤ)) c₀ = 0
        rw [hstep]; exact ih p' 0 c₀ (by omega)
      | succ m' =>
        have hstep : (fun x : ℕ => (((x + 1).choose (p' + 1) * (x + 1).choose (m' + 1) : ℕ) : ℤ) -
            ((x.choose (p' + 1) * x.choose (m' + 1) : ℕ) : ℤ)) =
            (fun x : ℕ => (((x.choose p' * x.choose (m' + 1) : ℕ) : ℤ) +
              ((x.choose (p' + 1) * x.choose m' : ℕ) : ℤ)) +
              ((x.choose p' * x.choose m' : ℕ) : ℤ)) := by
          ext x
          have hp : (((x + 1).choose (p' + 1) : ℕ) : ℤ) =
              ((x.choose p' : ℕ) : ℤ) + ((x.choose (p' + 1) : ℕ) : ℤ) := by
            exact_mod_cast Nat.choose_succ_succ x p'
          have hm : (((x + 1).choose (m' + 1) : ℕ) : ℤ) =
              ((x.choose m' : ℕ) : ℤ) + ((x.choose (m' + 1) : ℕ) : ℤ) := by
            exact_mod_cast Nat.choose_succ_succ x m'
          push_cast; rw [hp, hm]; ring
        change fDiff3 N (fun x => (((x + 1).choose (p' + 1) * (x + 1).choose (m' + 1) : ℕ) : ℤ) -
            ((x.choose (p' + 1) * x.choose (m' + 1) : ℕ) : ℤ)) c₀ = 0
        rw [hstep, fDiff3_add, fDiff3_add, ih p' (m' + 1) c₀ (by omega),
          ih (p' + 1) m' c₀ (by omega), ih p' m' c₀ (by omega)]
        ring

private lemma fDiff3_choose_add_mul_choose_eq_zero (N a p m c₀ : ℕ) (hlt : p + m < N) :
    fDiff3 N (fun x => (((x + a).choose p * x.choose m : ℕ) : ℤ)) c₀ = 0 := by
  have hfun : (fun x : ℕ => (((x + a).choose p * x.choose m : ℕ) : ℤ)) =
      (fun x : ℕ => ∑ j ∈ Finset.range (p + 1),
        ((a.choose (p - j) : ℕ) : ℤ) * ((x.choose j * x.choose m : ℕ) : ℤ)) := by
    ext x
    have hv := Nat.add_choose_eq x a p
    rw [hv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun u v => x.choose u * a.choose v) p,
      Finset.sum_mul, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => by push_cast; ring
  rw [hfun, fDiff3_sum]
  apply Finset.sum_eq_zero; intro j hj; rw [Finset.mem_range] at hj
  rw [fDiff3_const_mul, fDiff3_choose_mul_choose_eq_zero N j m c₀ (by omega), mul_zero]

/-- Characteristic-free binomial inversion for any `M`-module sequence `g : ℕ → V`. -/
private lemma binomial_inversion {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (g : ℕ → V) (c₀ j : ℕ) :
    g (c₀ + j) = ∑ N ∈ Finset.range (j + 1), ((j.choose N : ℕ) : F) •
      (∑ i ∈ Finset.range (N + 1), ((-1 : F) ^ (N - i) * ((N.choose i : ℕ) : F)) • g (c₀ + i)) := by
  have hexp : ∀ N ∈ Finset.range (j + 1),
      ((j.choose N : ℕ) : F) •
        (∑ i ∈ Finset.range (N + 1), ((-1 : F) ^ (N - i) * ((N.choose i : ℕ) : F)) • g (c₀ + i)) =
      ∑ i ∈ Finset.range (j + 1),
        (if i ≤ N then (((j.choose N : ℕ) : F) * ((-1 : F) ^ (N - i) * ((N.choose i : ℕ) : F))) else 0) •
          g (c₀ + i) := by
    intro N hN; rw [Finset.mem_range] at hN
    rw [Finset.smul_sum]
    simp_rw [ite_smul, zero_smul]
    rw [← Finset.sum_filter (s := Finset.range (j + 1)) (p := fun i => i ≤ N)]
    have hfilt : (Finset.range (j + 1)).filter (fun i => i ≤ N) = Finset.range (N + 1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt]
    refine Finset.sum_congr rfl fun i _ => by rw [smul_smul]
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  rw [Finset.sum_eq_single j]
  · simp_rw [← Finset.sum_smul]
    have hcoef : (∑ N ∈ Finset.range (j + 1),
        if j ≤ N then ((j.choose N : ℕ) : F) * ((-1 : F) ^ (N - j) * ((N.choose j : ℕ) : F)) else 0) = 1 := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro N hN hne; rw [Finset.mem_range] at hN; rw [ite_eq_right (by omega)]
      · intro h'; exact (h' (Finset.mem_range.mpr (Nat.lt_succ_self j))).elim
    rw [hcoef, one_smul]
  · intro i hi hij
    rw [Finset.mem_range] at hi
    rw [← Finset.sum_smul]
    have hcoef : (∑ N ∈ Finset.range (j + 1),
        if i ≤ N then ((j.choose N : ℕ) : F) * ((-1 : F) ^ (N - i) * ((N.choose i : ℕ) : F)) else 0) = 0 := by
      have hreidx : (∑ N ∈ Finset.range (j + 1),
          if i ≤ N then ((j.choose N : ℕ) : F) * ((-1 : F) ^ (N - i) * ((N.choose i : ℕ) : F)) else 0) =
          ∑ k ∈ Finset.range (j - i + 1),
            ((j.choose i : ℕ) : F) * ((-1 : F) ^ k * (((j - i).choose k : ℕ) : F)) := by
        rw [← Finset.sum_filter]
        have hbij : (Finset.range (j + 1)).filter (fun N => i ≤ N) =
            (Finset.range (j - i + 1)).image (fun k => i + k) := by
          ext N; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
          constructor
          · intro ⟨h1, h2⟩; exact ⟨N - i, by omega, by omega⟩
          · rintro ⟨k, hk, rfl⟩; omega
        rw [hbij, Finset.sum_image (fun _ _ _ _ h => by omega)]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        have hch : j.choose (i + k) * (i + k).choose i = j.choose i * (j - i).choose k := by
          have h2 := Nat.choose_mul (n := j) (k := i + k) (s := i) (by omega)
          rwa [show i + k - i = k by omega] at h2
        have hcast : ((j.choose (i + k) * (i + k).choose i : ℕ) : F) =
            ((j.choose i * (j - i).choose k : ℕ) : F) := congrArg Nat.cast hch
        push_cast at hcast
        rw [show i + k - i = k by omega]
        linear_combination (-1 : F) ^ k * hcast
      rw [hreidx, ← Finset.mul_sum]
      have hbin : (∑ k ∈ Finset.range (j - i + 1), (-1 : F) ^ k * (((j - i).choose k : ℕ) : F)) =
          ((-1 : F) + 1) ^ (j - i) := by
        rw [add_pow]
        refine Finset.sum_congr rfl fun k _ => by simp [one_pow]
      rw [hbin, neg_add_cancel, zero_pow (by omega), mul_zero]
    rw [hcoef, zero_smul]
  · intro h'; exact (h' (Finset.mem_range.mpr (Nat.lt_succ_self j))).elim

end FiniteDiff3

/-! ### Section 4: Weight-`(3, 1, 2)` Truncation, `L3`, `P_{d, t, c}`, and Antitone Cut Bound -/

noncomputable section MainUBProof

open Classical
variable {F : Type*} [Field F]

/-- `(3, 1, 2)` weight on `Poly3F F = F[y, w, z]`: `wt312 (r, eW, e3) = 3 * r + eW + 2 * e3`. -/
private def wt312 (e : Fin 3 →₀ ℕ) : ℕ := 3 * e 0 + e 1 + 2 * e 2

private lemma wt312_add (e₁ e₂ : Fin 3 →₀ ℕ) : wt312 (e₁ + e₂) = wt312 e₁ + wt312 e₂ := by
  unfold wt312; simp; ring

private lemma wt312_exp3 (r eW e3 : ℕ) : wt312 (exp3 r eW e3) = 3 * r + eW + 2 * e3 := by
  unfold wt312; simp

/-- Truncation `trunc312 M` killing monomials of `wt312 ≥ M`. -/
private def trunc312Fun (M : ℕ) (P : Poly3F F) : Poly3F F :=
  ∑ e ∈ P.support.filter (fun e => wt312 e < M), MvPolynomial.monomial e (P.coeff e)

private lemma coeff_trunc312Fun (M : ℕ) (P : Poly3F F) (e : Fin 3 →₀ ℕ) :
    (trunc312Fun M P).coeff e = if wt312 e < M then P.coeff e else 0 := by
  unfold trunc312Fun
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
  by_cases hlt : wt312 e < M
  · by_cases hs : e ∈ P.support
    · simp [hlt, hs]
    · simp [hlt, hs, MvPolynomial.notMem_support_iff.mp hs]
  · simp [hlt]

private def trunc312 (M : ℕ) : Poly3F F →ₗ[F] Poly3F F where
  toFun := trunc312Fun M
  map_add' P Q := by
    ext e; simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_trunc312Fun]; split_ifs <;> simp
  map_smul' c P := by
    ext e; simp only [RingHom.id_apply, MvPolynomial.coeff_smul, smul_eq_mul]
    rw [coeff_trunc312Fun, coeff_trunc312Fun, MvPolynomial.coeff_smul]; split_ifs <;> simp

private lemma coeff_trunc312 (M : ℕ) (P : Poly3F F) (e : Fin 3 →₀ ℕ) :
    (trunc312 M P).coeff e = if wt312 e < M then P.coeff e else 0 :=
  coeff_trunc312Fun M P e

private lemma trunc312_eq_of_sub_ker {M : ℕ} {P Q : Poly3F F}
    (h : ∀ e, wt312 e < M → (P - Q).coeff e = 0) : trunc312 M P = trunc312 M Q := by
  ext e; rw [coeff_trunc312, coeff_trunc312]; split_ifs with hlt
  · exact sub_eq_zero.mp (by simpa [MvPolynomial.coeff_sub] using h e hlt)
  · rfl

private lemma wt312_zero_mul_left {M : ℕ} {A B : Poly3F F}
    (hA : ∀ e, wt312 e < M → A.coeff e = 0) :
    ∀ e, wt312 e < M → (A * B).coeff e = 0 := by
  intro e he
  rw [MvPolynomial.coeff_mul]
  apply Finset.sum_eq_zero; intro p hp
  rw [Finset.mem_antidiagonal] at hp
  have h1 : wt312 p.1 < M := by have := wt312_add p.1 p.2; rw [hp] at this; omega
  rw [hA p.1 h1, zero_mul]

private lemma wt312_zero_mul_right {M : ℕ} {A B : Poly3F F}
    (hB : ∀ e, wt312 e < M → B.coeff e = 0) :
    ∀ e, wt312 e < M → (A * B).coeff e = 0 := by
  rw [mul_comm]; exact wt312_zero_mul_left hB

private lemma trunc312_mul_left {M : ℕ} (A B : Poly3F F) :
    trunc312 M (A * trunc312 M B) = trunc312 M (A * B) := by
  apply trunc312_eq_of_sub_ker
  rw [← mul_sub]
  refine wt312_zero_mul_right fun e he => ?_
  rw [MvPolynomial.coeff_sub, coeff_trunc312, ite_eq_left he, sub_self]

/-- Weight-`(3, 1, 2)`-preserving algebra automorphism `L3` and its inverse `L3Inv`. -/
private def L3 : Poly3F F →ₐ[F] Poly3F F :=
  MvPolynomial.aeval
    ![-(MvPolynomial.X 0 : Poly3F F),
      MvPolynomial.X 1 + MvPolynomial.X 0 - MvPolynomial.X 2,
      MvPolynomial.X 2]

private def L3Inv : Poly3F F →ₐ[F] Poly3F F :=
  MvPolynomial.aeval
    ![-(MvPolynomial.X 0 : Poly3F F),
      MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2,
      MvPolynomial.X 2]

private lemma L3_comp_L3Inv : (L3 (F := F)).comp L3Inv = AlgHom.id F (Poly3F F) := by
  apply MvPolynomial.algHom_ext; intro i
  fin_cases i
  · simp [L3, L3Inv]
  · simp [L3, L3Inv]; ring
  · simp [L3, L3Inv]

private lemma L3Inv_comp_L3 : (L3Inv (F := F)).comp L3 = AlgHom.id F (Poly3F F) := by
  apply MvPolynomial.algHom_ext; intro i
  fin_cases i
  · simp [L3, L3Inv]
  · simp [L3, L3Inv]; ring
  · simp [L3, L3Inv]

private lemma wt312_algHom_preserves_ker (φ : Poly3F F →ₐ[F] Poly3F F)
    (h0 : ∀ e, (φ (MvPolynomial.X 0)).coeff e ≠ 0 → 3 ≤ wt312 e)
    (h1 : ∀ e, (φ (MvPolynomial.X 1)).coeff e ≠ 0 → 1 ≤ wt312 e)
    (h2 : ∀ e, (φ (MvPolynomial.X 2)).coeff e ≠ 0 → 2 ≤ wt312 e)
    {M : ℕ} {P : Poly3F F} (hP : ∀ e, wt312 e < M → P.coeff e = 0) :
    ∀ e, wt312 e < M → (φ P).coeff e = 0 := by
  have hmul : ∀ {k₁ k₂ : ℕ} {A B : Poly3F F},
      (∀ e, A.coeff e ≠ 0 → k₁ ≤ wt312 e) → (∀ e, B.coeff e ≠ 0 → k₂ ≤ wt312 e) →
      ∀ e, (A * B).coeff e ≠ 0 → k₁ + k₂ ≤ wt312 e := by
    intro k₁ k₂ A B hA hB e hnz
    rw [MvPolynomial.coeff_mul] at hnz
    obtain ⟨⟨e₁, e₂⟩, he, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
    rw [Finset.mem_antidiagonal] at he
    have := wt312_add e₁ e₂; rw [he] at this
    have := hA e₁ (left_ne_zero_of_mul hterm)
    have := hB e₂ (right_ne_zero_of_mul hterm)
    omega
  have hpow : ∀ {k₁ : ℕ} {A : Poly3F F} (n : ℕ),
      (∀ e, A.coeff e ≠ 0 → k₁ ≤ wt312 e) → ∀ e, (A ^ n).coeff e ≠ 0 → n * k₁ ≤ wt312 e := by
    intro k₁ A n hA
    induction n with
    | zero => intro e _; simp
    | succ n ih => rw [pow_succ, Nat.succ_mul]; exact hmul ih hA
  intro e he
  rw [P.as_sum, map_sum, MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero; intro d hd
  have hdM : M ≤ wt312 d := by
    by_contra hlt; exact (MvPolynomial.mem_support_iff.mp hd) (hP d (by omega))
  by_contra hnz
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by intro j; simp),
    Fin.prod_univ_three, map_mul, map_mul, map_pow, map_pow, map_pow,
    MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq] at hnz
  have hC : ∀ d', (MvPolynomial.C (P.coeff d) : Poly3F F).coeff d' ≠ 0 → 0 ≤ wt312 d' :=
    fun _ _ => Nat.zero_le _
  have hres := hmul hC (hmul (hmul (hpow (d 0) h0) (hpow (d 1) h1)) (hpow (d 2) h2)) e hnz
  unfold wt312 at hdM; omega

private lemma mv3_coeff_X_ne {i : Fin 3} {e : Fin 3 →₀ ℕ}
    (h : (MvPolynomial.X i : Poly3F F).coeff e ≠ 0) : e = Finsupp.single i 1 := by
  rw [MvPolynomial.coeff_X] at h; by_contra hne; exact h (ite_eq_right (Ne.symm hne))

private lemma mv3_coeff_add_ne {A B : Poly3F F} {e : Fin 3 →₀ ℕ}
    (h : (A + B).coeff e ≠ 0) : A.coeff e ≠ 0 ∨ B.coeff e ≠ 0 := by
  change (A + B).coeff e ≠ 0 at h
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at h
  by_contra h'; push Not at h'; exact h (by rw [h'.1, h'.2, add_zero])

private lemma mv3_coeff_sub_ne {A B : Poly3F F} {e : Fin 3 →₀ ℕ}
    (h : (A - B).coeff e ≠ 0) : A.coeff e ≠ 0 ∨ B.coeff e ≠ 0 := by
  rw [MvPolynomial.coeff_sub] at h
  by_contra h'; push Not at h'; exact h (by rw [h'.1, h'.2, sub_self])

private lemma trunc312_L3_trunc312 (M : ℕ) (P : Poly3F F) :
    trunc312 M (L3 (trunc312 M P)) = trunc312 M (L3 P) := by
  apply trunc312_eq_of_sub_ker
  rw [← map_sub]
  refine wt312_algHom_preserves_ker L3 ?_ ?_ ?_ fun e he => by
    rw [MvPolynomial.coeff_sub, coeff_trunc312, ite_eq_left he, sub_self]
  · intro e hnz
    have hv : L3 (MvPolynomial.X 0 : Poly3F F) = -MvPolynomial.X 0 := by simp [L3]
    rw [hv, MvPolynomial.coeff_neg, neg_ne_zero] at hnz
    rw [mv3_coeff_X_ne hnz]; simp [wt312]
  · intro e hnz
    have hv : L3 (MvPolynomial.X 1 : Poly3F F) = MvPolynomial.X 1 + MvPolynomial.X 0 - MvPolynomial.X 2 := by simp [L3]
    rw [hv] at hnz
    rcases mv3_coeff_sub_ne hnz with h10 | h2
    · rcases mv3_coeff_add_ne h10 with h1 | h0
      · rw [mv3_coeff_X_ne h1]; simp [wt312]
      · rw [mv3_coeff_X_ne h0]; simp [wt312]
    · rw [mv3_coeff_X_ne h2]; simp [wt312]
  · intro e hnz
    have hv : L3 (MvPolynomial.X 2 : Poly3F F) = MvPolynomial.X 2 := by simp [L3]
    rw [hv] at hnz; rw [mv3_coeff_X_ne hnz]; simp [wt312]

private lemma trunc312_L3Inv_trunc312 (M : ℕ) (P : Poly3F F) :
    trunc312 M (L3Inv (trunc312 M P)) = trunc312 M (L3Inv P) := by
  apply trunc312_eq_of_sub_ker
  rw [← map_sub]
  refine wt312_algHom_preserves_ker L3Inv ?_ ?_ ?_ fun e he => by
    rw [MvPolynomial.coeff_sub, coeff_trunc312, ite_eq_left he, sub_self]
  · intro e hnz
    have hv : L3Inv (MvPolynomial.X 0 : Poly3F F) = -MvPolynomial.X 0 := by simp [L3Inv]
    rw [hv, MvPolynomial.coeff_neg, neg_ne_zero] at hnz
    rw [mv3_coeff_X_ne hnz]; simp [wt312]
  · intro e hnz
    have hv : L3Inv (MvPolynomial.X 1 : Poly3F F) = MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 := by simp [L3Inv]
    rw [hv] at hnz
    rcases mv3_coeff_add_ne hnz with h01 | h2
    · rcases mv3_coeff_add_ne h01 with h0 | h1
      · rw [mv3_coeff_X_ne h0]; simp [wt312]
      · rw [mv3_coeff_X_ne h1]; simp [wt312]
    · rw [mv3_coeff_X_ne h2]; simp [wt312]
  · intro e hnz
    have hv : L3Inv (MvPolynomial.X 2 : Poly3F F) = MvPolynomial.X 2 := by simp [L3Inv]
    rw [hv] at hnz; rw [mv3_coeff_X_ne hnz]; simp [wt312]

/-- Exact coefficient formula for `P_{d, t, c} = w^(t - c - d) * (1 + w)^(c + 2*d) * (w + y - z)^c * z^d`. -/
private lemma coeff_Pdtc (d t c : ℕ) (hcd : c + d ≤ t) (r eW e3 : ℕ) :
    let y : Poly3F F := MvPolynomial.X 0
    let w : Poly3F F := MvPolynomial.X 1
    let z : Poly3F F := MvPolynomial.X 2
    let P : Poly3F F := w ^ (t - c - d) * (1 + w) ^ (c + 2 * d) * (w + y - z) ^ c * z ^ d
    (e3 < d ∨ eW + r + e3 < t → P.coeff (exp3 r eW e3) = 0) ∧
    (d ≤ e3 → t ≤ eW + r + e3 →
      P.coeff (exp3 r eW e3) =
        (-1 : F) ^ (e3 - d) * (((r + (e3 - d)).choose r : ℕ) : F) *
          ((((c + 2 * d).choose (eW + r + e3 - t) * c.choose (r + (e3 - d)) : ℕ) : F))) := by
  dsimp only
  set y : Poly3F F := MvPolynomial.X 0
  set w : Poly3F F := MvPolynomial.X 1
  set z : Poly3F F := MvPolynomial.X 2
  have hexp : w ^ (t - c - d) * (1 + w) ^ (c + 2 * d) * (w + y - z) ^ c * z ^ d =
      ∑ p ∈ Finset.range (c + 2 * d + 1),
        ∑ k ∈ Finset.range (c + 1),
          ∑ a ∈ Finset.range (k + 1),
            MvPolynomial.monomial (exp3 a (t - d - k + p) (k - a + d))
              ((-1 : F) ^ (k - a) * ((k.choose a : ℕ) : F) *
                (((c + 2 * d).choose p * c.choose k : ℕ) : F)) := by
    have h1 : (1 + w) ^ (c + 2 * d) =
        ∑ p ∈ Finset.range (c + 2 * d + 1), (((c + 2 * d).choose p : ℕ) : Poly3F F) * w ^ p := by
      rw [add_comm 1 w, add_pow]
      refine Finset.sum_congr rfl fun p _ => by simp [one_pow, mul_comm]
    have h2 : (w + y - z) ^ c =
        ∑ k ∈ Finset.range (c + 1),
          ∑ a ∈ Finset.range (k + 1),
            ((-1 : Poly3F F) ^ (k - a) * ((k.choose a : ℕ) : Poly3F F) * ((c.choose k : ℕ) : Poly3F F)) *
              (y ^ a * w ^ (c - k) * z ^ (k - a)) := by
      rw [show w + y - z = (y + (-z)) + w by ring, add_pow]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [add_pow, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mem_range] at ha
      rw [neg_pow z (k - a)]; ring
    rw [h1, h2]
    rw [Finset.mul_sum (a := w ^ (t - c - d))]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_range] at hp
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_range] at ha
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_three,
      exp3_0, exp3_1, exp3_2]
    change _ = MvPolynomial.C ((-1 : F) ^ (k - a) * ((k.choose a : ℕ) : F) *
        (((c + 2 * d).choose p * c.choose k : ℕ) : F)) * (y ^ a * w ^ (t - d - k + p) * z ^ (k - a + d))
    have hpow_w : w ^ (t - c - d) * w ^ p * w ^ (c - k) = w ^ (t - d - k + p) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hpow_z : z ^ (k - a) * z ^ d = z ^ (k - a + d) := (pow_add z (k - a) d).symm
    have hC : MvPolynomial.C ((-1 : F) ^ (k - a) * ((k.choose a : ℕ) : F) *
        (((c + 2 * d).choose p * c.choose k : ℕ) : F)) =
        (-1 : Poly3F F) ^ (k - a) * ((k.choose a : ℕ) : Poly3F F) *
          (((c + 2 * d).choose p : ℕ) : Poly3F F) * ((c.choose k : ℕ) : Poly3F F) := by
      simp [map_mul, map_pow, map_neg, map_one, map_natCast, mul_assoc]
    rw [hC, ← hpow_w, ← hpow_z]; ring
  rw [hexp, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  have hmatch : ∀ p k a : ℕ, k ≤ c → a ≤ k →
      (exp3 a (t - d - k + p) (k - a + d) = exp3 r eW e3 ↔
        d ≤ e3 ∧ t ≤ eW + r + e3 ∧ a = r ∧ k = r + (e3 - d) ∧ p = eW + r + e3 - t) := by
    intro p k a hkc hak
    constructor
    · intro hEq
      have h0 : a = r := by simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 0) hEq
      have h1 : t - d - k + p = eW := by simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 1) hEq
      have h2 : k - a + d = e3 := by simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 2) hEq
      exact ⟨by omega, by omega, h0, by omega, by omega⟩
    · rintro ⟨hd3, hte, rfl, rfl, rfl⟩
      ext j; fin_cases j <;> simp <;> omega
  constructor
  · intro hbad
    apply Finset.sum_eq_zero; intro p _
    apply Finset.sum_eq_zero; intro k hk; rw [Finset.mem_range] at hk
    apply Finset.sum_eq_zero; intro a ha; rw [Finset.mem_range] at ha
    rw [ite_eq_right]
    intro hEq; have hm := (hmatch p k a (by omega) (by omega)).mp hEq
    rcases hbad with h1 | h2 <;> omega
  · intro hd3 hte
    set k0 : ℕ := r + (e3 - d)
    set p0 : ℕ := eW + r + e3 - t
    by_cases hp0 : p0 ≤ c + 2 * d
    · by_cases hk0 : k0 ≤ c
      · rw [Finset.sum_eq_single p0]
        · rw [Finset.sum_eq_single k0]
          · rw [Finset.sum_eq_single r]
            · rw [ite_eq_left ((hmatch p0 k0 r hk0 (by omega)).mpr ⟨hd3, hte, rfl, rfl, rfl⟩)]
              rw [show k0 - r = e3 - d by omega]
            · intro a ha har; rw [Finset.mem_range] at ha
              rw [ite_eq_right]; intro hEq; exact har ((hmatch p0 k0 a hk0 (by omega)).mp hEq).2.2.1
            · intro h'; exact (h' (Finset.mem_range.mpr (by omega))).elim
          · intro k hk hkne; rw [Finset.mem_range] at hk
            apply Finset.sum_eq_zero; intro a ha; rw [Finset.mem_range] at ha
            rw [ite_eq_right]; intro hEq; exact hkne ((hmatch p0 k a (by omega) (by omega)).mp hEq).2.2.2.1
          · intro h'; exact (h' (Finset.mem_range.mpr (by omega))).elim
        · intro p hp hpne; rw [Finset.mem_range] at hp
          apply Finset.sum_eq_zero; intro k hk; rw [Finset.mem_range] at hk
          apply Finset.sum_eq_zero; intro a ha; rw [Finset.mem_range] at ha
          rw [ite_eq_right]; intro hEq; exact hpne ((hmatch p k a (by omega) (by omega)).mp hEq).2.2.2.2
        · intro h'; exact (h' (Finset.mem_range.mpr (by omega))).elim
      · have h0 : c.choose k0 = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [h0, mul_zero, Nat.cast_zero, mul_zero]
        apply Finset.sum_eq_zero; intro p _
        apply Finset.sum_eq_zero; intro k hk; rw [Finset.mem_range] at hk
        apply Finset.sum_eq_zero; intro a ha; rw [Finset.mem_range] at ha
        rw [ite_eq_right]; intro hEq
        have := ((hmatch p k a (by omega) (by omega)).mp hEq).2.2.2.1; omega
    · have h0 : (c + 2 * d).choose p0 = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [h0, zero_mul, Nat.cast_zero, mul_zero]
      apply Finset.sum_eq_zero; intro p hp; rw [Finset.mem_range] at hp
      apply Finset.sum_eq_zero; intro k hk; rw [Finset.mem_range] at hk
      apply Finset.sum_eq_zero; intro a ha; rw [Finset.mem_range] at ha
      rw [ite_eq_right]; intro hEq
      have := ((hmatch p k a (by omega) (by omega)).mp hEq).2.2.2.2; omega

/-- **Core 2D-Cut Theorem (`finrank_phiPlusImage_le_of_antitoneCut`):**
Over EVERY field `F` of EVERY characteristic, for EVERY antitone cut `cut : ℕ → ℕ` with
`cut e ≤ M`, `finrank F (phiPlusImage F s J M) ≤ ∑ e ≤ (M - 1)/2, (cPrefD3 + rPrefD3)`. -/
theorem finrank_phiPlusImage_le_of_antitoneCut {s J M : ℕ}
    (hs : 1 ≤ s) (hsJ : s ≤ J) (hM : 1 ≤ M)
    (cut : ℕ → ℕ) (hcut_anti : ∀ a b, a ≤ b → cut b ≤ cut a) :
    Module.finrank F (phiPlusImage F s J M) ≤
      ∑ e ∈ Finset.range ((M - 1) / 2 + 1), (cPrefD3 s J M e (cut e) + rPrefD3 M e (cut e)) := by
  let q : ℕ := max (max J M) (s + (M - 1) / 3)
  let m : ℕ := M + q - s
  have hqJ : J ≤ q := (le_max_left J M).trans (le_max_left _ _)
  have hqM : M ≤ q := (le_max_right J M).trans (le_max_left _ _)
  have hqs : s + (M - 1) / 3 ≤ q := le_max_right _ _
  have hM_eq : ((m : ℤ) + (s : ℤ) - (q : ℤ)).toNat = M := by omega
  have hstab : s + (((m : ℤ) + (s : ℤ) - (q : ℤ)).toNat - 1) / 3 ≤ q := by rw [hM_eq]; exact hqs
  have hblk_eq := finrank_blockImage_eq_phiPlus (F := F) (m := m) (B := q) (J := J)
    (C := J / 2) (D := J / 3) (q := q) (s := s) le_rfl hqJ le_rfl le_rfl hstab
  rw [hM_eq] at hblk_eq
  rw [← hblk_eq]
  set BImg : Submodule F (JetPolys3 F) := blockImage (F := F) m q J (J / 2) (J / 3) q (-(s : ℤ))
  -- Step 1: Construct `ev3Lin : JetPolys3 F →ₗ[F] Poly3F F` and prove injectivity on `BImg`!
  let ev3 : JetPolys3 F →+* Poly3F F :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Polynomial.evalRingHom (1 : F)))
      ![MvPolynomial.X 0, 1, -MvPolynomial.X 1, MvPolynomial.X 2]
  let ev3Lin : JetPolys3 F →ₗ[F] Poly3F F :=
    { toFun := ev3
      map_add' := map_add ev3
      map_smul' := fun c P => by
        change ev3 (c • P) = c • ev3 P
        have hsm : c • P = MvPolynomial.C (Polynomial.C c) * P := by rw [Algebra.smul_def]; rfl
        rw [hsm, map_mul]
        have hC : ev3 (MvPolynomial.C (Polynomial.C c)) = MvPolynomial.C c := by simp [ev3]
        rw [hC, Algebra.smul_def, MvPolynomial.algebraMap_eq] }
  have hev3_mono : ∀ (e : Fin 4 →₀ ℕ) (a : ℕ) (c : F),
      ev3Lin (mono3 e a c) =
        MvPolynomial.monomial (exp3 (e 0) (e 2) (e 3)) ((-1 : F) ^ (e 2) * c) := by
    intro e a c
    change ev3 (mono3 e a c) = _
    rw [mono3_decomp, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]
    simp only [ev3, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', RingHom.comp_apply,
      Polynomial.coe_evalRingHom, Polynomial.eval_monomial, one_pow, mul_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_three,
      exp3_0, exp3_1, exp3_2, map_mul, map_pow, map_neg, map_one, neg_pow]
    ring
  have hBImg_sub : ∀ P ∈ BImg, P ∈ blockSubspace (F := F) q (-(s : ℤ)) ∧
      ∀ e a, coeff3 P e a ≠ 0 → contactWeight e a < m := by
    intro P hP
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
    · intro _ hmem; rw [Finset.mem_coe, Finset.mem_image] at hmem
      obtain ⟨ea, hea, rfl⟩ := hmem
      have hqg : quadGrade ea.1 = q ∧ quadBlockG ea.1 ea.2 = -(s : ℤ) := by
        unfold blockColSet at hea; rw [ite_eq_left le_rfl] at hea
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_Icc] at hea
        obtain ⟨d, _, c, _, b, _, hEq⟩ := hea; cases hEq
        exact ⟨by unfold quadGrade; simp [Finsupp.equivFunOnFinite]; omega,
          by unfold quadBlockG quadJetOrder; simp [Finsupp.equivFunOnFinite]; omega⟩
      refine ⟨fun e' a' hnz => ?_, fun e' a' hnz => ?_⟩
      · rw [coeff3_quadTrunc] at hnz; split_ifs at hnz with hlt
        · exact (by rw [← hqg.1, ← hqg.2]; exact pureQuadShift_mem_block :
            pureQuadShift (mono3 ea.1 ea.2 (1 : F)) ∈ blockSubspace q (-(s : ℤ))) e' a' hnz
        · exact (hnz rfl).elim
      · rw [coeff3_quadTrunc] at hnz; split_ifs at hnz with hlt
        · exact hlt
        · exact (hnz rfl).elim
    · exact ⟨fun _ _ h => (h (by simp)).elim, fun _ _ h => (h (by simp)).elim⟩
    · intro x y _ _ hx hy
      refine ⟨fun e a h => ?_, fun e a h => ?_⟩
      · rw [coeff3_add] at h
        by_cases h1 : coeff3 x e a = 0
        · exact hy.1 e a (by rwa [h1, zero_add] at h)
        · exact hx.1 e a h1
      · rw [coeff3_add] at h
        by_cases h1 : coeff3 x e a = 0
        · exact hy.2 e a (by rwa [h1, zero_add] at h)
        · exact hx.2 e a h1
    · intro c x _ hx
      refine ⟨fun e a h => hx.1 e a (by rw [coeff3_smul] at h; exact right_ne_zero_of_mul h),
        fun e a h => hx.2 e a (by rw [coeff3_smul] at h; exact right_ne_zero_of_mul h)⟩
  have hev3_coeff : ∀ R ∈ blockSubspace (F := F) q (-(s : ℤ)), ∀ d : Fin 3 →₀ ℕ,
      (ev3Lin R).coeff d =
        if d 0 + d 1 + d 2 ≤ q ∧ 0 ≤ -(s : ℤ) + (q : ℤ) + (d 1 : ℤ) + 2 * (d 2 : ℤ) - (d 0 : ℤ) then
          (-1 : F) ^ (d 1) * coeff3 R (exp4 (d 0) (q - d 0 - d 1 - d 2) (d 1) (d 2))
            (-(s : ℤ) + (q : ℤ) + (d 1 : ℤ) + 2 * (d 2 : ℤ) - (d 0 : ℤ)).toNat
        else 0 := by
    intro R hR d
    conv_lhs => rw [jetPolys3_as_sum R, map_sum, MvPolynomial.coeff_sum]
    simp_rw [hev3_mono, MvPolynomial.coeff_monomial]
    split_ifs with hcond
    · let ea0 := (exp4 (d 0) (q - d 0 - d 1 - d 2) (d 1) (d 2),
        (-(s : ℤ) + (q : ℤ) + (d 1 : ℤ) + 2 * (d 2 : ℤ) - (d 0 : ℤ)).toNat)
      by_cases hs0 : ea0 ∈ supp3 R
      · rw [Finset.sum_eq_single ea0]
        · have heq : exp3 (ea0.1 0) (ea0.1 2) (ea0.1 3) = d := by ext j; fin_cases j <;> simp [ea0]
          rw [ite_eq_left heq]; simp [ea0]
        · intro ea hea hne; rw [ite_eq_right]; intro heq; apply hne
          have hbg := hR ea.1 ea.2 (mem_supp3_iff.mp hea)
          have h0 : ea.1 0 = d 0 := by simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 0) heq
          have h2 : ea.1 2 = d 1 := by simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 1) heq
          have h3 : ea.1 3 = d 2 := by simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 2) heq
          apply Prod.ext
          · ext j; fin_cases j <;> simp [ea0, h0, h2, h3]; unfold quadGrade at hbg; omega
          · dsimp only [ea0]; unfold quadGrade quadBlockG quadJetOrder at hbg; omega
        · intro h'; exact (h' hs0).elim
      · rw [Finset.sum_eq_zero]
        · have hc0 : coeff3 R ea0.1 ea0.2 = 0 := by by_contra h; exact hs0 (mem_supp3_iff.mpr h)
          change 0 = (-1 : F) ^ (d 1) * coeff3 R ea0.1 ea0.2; rw [hc0, mul_zero]
        · intro ea hea; rw [ite_eq_right]; intro heq; apply hs0
          have hbg := hR ea.1 ea.2 (mem_supp3_iff.mp hea)
          have h0 : ea.1 0 = d 0 := by simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 0) heq
          have h2 : ea.1 2 = d 1 := by simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 1) heq
          have h3 : ea.1 3 = d 2 := by simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 2) heq
          have heq_ea : ea = ea0 := by
            apply Prod.ext
            · ext j; fin_cases j <;> simp [ea0, h0, h2, h3]; unfold quadGrade at hbg; omega
            · dsimp only [ea0]; unfold quadGrade quadBlockG quadJetOrder at hbg; omega
          rwa [← heq_ea]
    · apply Finset.sum_eq_zero; intro ea hea; rw [ite_eq_right]; intro heq; apply hcond
      have hbg := hR ea.1 ea.2 (mem_supp3_iff.mp hea)
      have h0 : ea.1 0 = d 0 := by simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 0) heq
      have h2 : ea.1 2 = d 1 := by simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 1) heq
      have h3 : ea.1 3 = d 2 := by simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 2) heq
      unfold quadGrade quadBlockG quadJetOrder at hbg; omega
  have hev3_trunc : ∀ Q ∈ blockSubspace (F := F) q (-(s : ℤ)),
      ev3Lin (quadTrunc m Q) = trunc312 M (ev3Lin Q) := by
    intro Q hQ
    have hq_blk : quadTrunc m Q ∈ blockSubspace (F := F) q (-(s : ℤ)) := fun e a hnz => by
      rw [coeff3_quadTrunc] at hnz; split_ifs at hnz with hlt
      · exact hQ e a hnz
      · exact (hnz rfl).elim
    ext d
    rw [coeff_trunc312, hev3_coeff _ hq_blk, hev3_coeff _ hQ]
    by_cases hwt : wt312 d < M
    · have hcond : d 0 + d 1 + d 2 ≤ q ∧ 0 ≤ -(s : ℤ) + (q : ℤ) + (d 1 : ℤ) + 2 * (d 2 : ℤ) - (d 0 : ℤ) := by
        unfold wt312 at hwt; omega
      rw [ite_eq_left hcond, ite_eq_left hwt, ite_eq_left hcond, coeff3_quadTrunc]
      have hcw : contactWeight (exp4 (d 0) (q - d 0 - d 1 - d 2) (d 1) (d 2))
          (-(s : ℤ) + (q : ℤ) + (d 1 : ℤ) + 2 * (d 2 : ℤ) - (d 0 : ℤ)).toNat < m := by
        unfold contactWeight wt312 at *; simp only [exp4_0]; omega
      rw [ite_eq_left hcw]
    · rw [ite_eq_right hwt]
      split_ifs with hcond
      · rw [coeff3_quadTrunc]
        have hcw : ¬ (contactWeight (exp4 (d 0) (q - d 0 - d 1 - d 2) (d 1) (d 2))
            (-(s : ℤ) + (q : ℤ) + (d 1 : ℤ) + 2 * (d 2 : ℤ) - (d 0 : ℤ)).toNat < m) := by
          unfold contactWeight wt312 at *; simp only [exp4_0]; omega
        rw [ite_eq_right hcw, mul_zero]
      · rfl
  have hev3_BImg_trunc : ∀ P ∈ BImg, trunc312 M (ev3Lin P) = ev3Lin P := by
    intro P hP
    obtain ⟨hblk, hlt⟩ := hBImg_sub P hP
    ext d; rw [coeff_trunc312, hev3_coeff P hblk]
    split_ifs with hwt hcond
    · rfl
    · rfl
    · have h0 : coeff3 P (exp4 (d 0) (q - d 0 - d 1 - d 2) (d 1) (d 2))
          (-(s : ℤ) + (q : ℤ) + (d 1 : ℤ) + 2 * (d 2 : ℤ) - (d 0 : ℤ)).toNat = 0 := by
        by_contra hnz
        have hc := hlt _ _ hnz
        unfold contactWeight wt312 at *; simp only [exp4_0] at hc; omega
      rw [h0, mul_zero]
    · rfl
  -- Step 2: Compose `ev3Lin`, `trunc312 M ∘ L3`, and `trunc312 M ∘ (U_inv^shift * ·)` -> injective on `BImg`!
  let shift : ℕ := q - J
  let y : Poly3F F := MvPolynomial.X 0
  let w : Poly3F F := MvPolynomial.X 1
  let z : Poly3F F := MvPolynomial.X 2
  let U_inv : Poly3F F := ∑ j ∈ Finset.range M, (-w) ^ j
  have hinv_one : ∀ e, wt312 e < M → (U_inv * (1 + w) - 1).coeff e = 0 := by
    have hgeom : U_inv * (1 + w) = 1 - (-w) ^ M := by
      dsimp only [U_inv]
      have h1 : (∑ j ∈ Finset.range M, (-w) ^ j) * (1 - (-w)) = 1 - (-w) ^ M := by
        have := geom_sum_mul (-w) M; linear_combination -this
      rw [show (1 : Poly3F F) + w = 1 - (-w) by ring]; exact h1
    intro e he; rw [hgeom, sub_sub_cancel_left, MvPolynomial.coeff_neg, neg_eq_zero]
    have hpow : (-w) ^ M = MvPolynomial.monomial (exp3 0 M 0) ((-1 : F) ^ M) := by
      rw [neg_pow, MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp),
        Fin.prod_univ_three, exp3_0, exp3_1, exp3_2, pow_zero, pow_zero, one_mul, mul_one,
        map_pow, map_neg, map_one]
    rw [hpow, MvPolynomial.coeff_monomial, ite_eq_right]
    intro heq; subst heq; unfold wt312 at he; simp at he
  have hcancel_shift : ∀ (n : ℕ) (P : Poly3F F),
      trunc312 M (U_inv ^ n * ((1 + w) ^ n * P)) = trunc312 M P := by
    intro n; induction n with
    | zero => intro P; simp
    | succ n ih =>
      intro P
      rw [show U_inv ^ (n + 1) * ((1 + w) ^ (n + 1) * P) =
        U_inv ^ n * ((1 + w) ^ n * ((U_inv * (1 + w)) * P)) by ring, ih]
      apply trunc312_eq_of_sub_ker
      rw [show U_inv * (1 + w) * P - P = (U_inv * (1 + w) - 1) * P by ring]
      exact wt312_zero_mul_left hinv_one
  have hcancel_shift_rev : ∀ (n : ℕ) (P : Poly3F F),
      trunc312 M ((1 + w) ^ n * (U_inv ^ n * P)) = trunc312 M P := by
    intro n P
    rw [show (1 + w) ^ n * (U_inv ^ n * P) = U_inv ^ n * ((1 + w) ^ n * P) by ring]
    exact hcancel_shift n P
  let Φ_all : JetPolys3 F →ₗ[F] Poly3F F :=
    ((trunc312 M).comp (LinearMap.mulLeft F (U_inv ^ shift))).comp
      ((trunc312 M).comp ((L3 (F := F)).toLinearMap.comp ev3Lin))
  let Img : Submodule F (Poly3F F) := Submodule.map Φ_all BImg
  have hPhi_inj : Set.InjOn Φ_all (BImg : Set (JetPolys3 F)) := by
    intro P hP Q hQ hEq
    have h1 : trunc312 M ((1 + w) ^ shift * Φ_all P) = trunc312 M ((1 + w) ^ shift * Φ_all Q) := by
      rw [hEq]
    have hunwind : ∀ R ∈ BImg, trunc312 M ((1 + w) ^ shift * Φ_all R) = trunc312 M (L3 (ev3Lin R)) := by
      intro R _
      simp only [Φ_all, LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply]
      rw [trunc312_mul_left, hcancel_shift_rev]
      ext e; rw [coeff_trunc312, coeff_trunc312]; split_ifs <;> rfl
    rw [hunwind P hP, hunwind Q hQ] at h1
    have h2 : trunc312 M (L3Inv (trunc312 M (L3 (ev3Lin P)))) =
        trunc312 M (L3Inv (trunc312 M (L3 (ev3Lin Q)))) := by rw [h1]
    rw [trunc312_L3Inv_trunc312, trunc312_L3Inv_trunc312, ← AlgHom.comp_apply, ← AlgHom.comp_apply,
      L3Inv_comp_L3, AlgHom.id_apply, AlgHom.id_apply, hev3_BImg_trunc P hP, hev3_BImg_trunc Q hQ] at h2
    obtain ⟨hPblk, _⟩ := hBImg_sub P hP
    obtain ⟨hQblk, _⟩ := hBImg_sub Q hQ
    apply jetPolys3_ext; intro e a
    by_cases hbg : quadGrade e = q ∧ quadBlockG e a = -(s : ℤ)
    · let d := exp3 (e 0) (e 2) (e 3)
      have hc := congrArg (fun R : Poly3F F => R.coeff d) h2
      rw [hev3_coeff P hPblk, hev3_coeff Q hQblk] at hc
      have hcond : d 0 + d 1 + d 2 ≤ q ∧ 0 ≤ -(s : ℤ) + (q : ℤ) + (d 1 : ℤ) + 2 * (d 2 : ℤ) - (d 0 : ℤ) := by
        unfold quadGrade quadBlockG quadJetOrder at hbg; simp [d]; omega
      rw [ite_eq_left hcond, ite_eq_left hcond] at hc
      have he_eq : exp4 (d 0) (q - d 0 - d 1 - d 2) (d 1) (d 2) = e := by
        ext j; fin_cases j <;> simp [d]; unfold quadGrade at hbg; omega
      have ha_eq : (-(s : ℤ) + (q : ℤ) + (d 1 : ℤ) + 2 * (d 2 : ℤ) - (d 0 : ℤ)).toNat = a := by
        unfold quadGrade quadBlockG quadJetOrder at hbg; simp [d]; omega
      rw [he_eq, ha_eq] at hc
      exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hc
    · have hP0 : coeff3 P e a = 0 := by by_contra hnz; exact hbg (hPblk e a hnz)
      have hQ0 : coeff3 Q e a = 0 := by by_contra hnz; exact hbg (hQblk e a hnz)
      rw [hP0, hQ0]
  have hfin_BImg_eq : Module.finrank F BImg = Module.finrank F Img := by
    let f : BImg →ₗ[F] Img := (Φ_all.domRestrict BImg).codRestrict Img fun x => ⟨x.1, x.2, rfl⟩
    have hf_bij : Function.Bijective f :=
      ⟨fun x y h => Subtype.ext (hPhi_inj x.2 y.2 (congrArg Subtype.val h)),
       fun ⟨_, ⟨x, hx, rfl⟩⟩ => ⟨⟨x, hx⟩, rfl⟩⟩
    exact (LinearEquiv.ofBijective f hf_bij).finrank_eq
  rw [hfin_BImg_eq]
  -- Step 3: Show `Img ≤ span { trunc312 M (V_{d, t, N}) }` and split by `t + d + N < cut d`!
  let cLo (d t : ℕ) : ℕ := t - (d + (J - s))
  let P_dtc (d t c : ℕ) : Poly3F F := w ^ (t - c - d) * (1 + w) ^ (c + 2 * d) * (w + y - z) ^ c * z ^ d
  let V_dtN (d t N : ℕ) : Poly3F F :=
    ∑ i ∈ Finset.range (N + 1),
      ((-1 : F) ^ (N - i) * ((N.choose i : ℕ) : F)) • P_dtc d t (cLo d t + i)
  have hV_vanish : ∀ (d t N : ℕ), d ≤ t → t + 2 * d ≤ J → N < colCountD3 s J d t →
      ∀ (r eW e3 : ℕ), (e3 < d ∨ eW + 2 * r + 2 * e3 < t + d + N) →
        (V_dtN d t N).coeff (exp3 r eW e3) = 0 := by
    intro d t N hdt ht2d hN r eW e3 hbad
    have hcnt : colCountD3 s J d t = min (t - d) (J - 2 * d - t) + 1 - cLo d t := by
      unfold colCountD3; rw [ite_eq_left ⟨hdt, ht2d⟩]
    dsimp only [V_dtN]; rw [MvPolynomial.coeff_sum]
    by_cases hlt1 : e3 < d ∨ eW + r + e3 < t
    · apply Finset.sum_eq_zero; intro i hi; rw [Finset.mem_range] at hi
      rw [MvPolynomial.coeff_smul, smul_eq_mul]
      have hcd : cLo d t + i + d ≤ t := by omega
      rw [(coeff_Pdtc d t (cLo d t + i) hcd r eW e3).1 hlt1, mul_zero]
    · push Not at hlt1
      have hlt2 : eW + 2 * r + 2 * e3 < t + d + N := hbad.resolve_left (not_lt.mpr hlt1.1)
      set p0 : ℕ := eW + r + e3 - t
      set m0 : ℕ := r + (e3 - d)
      have hpm : p0 + m0 < N := by omega
      have hsum_eq :
          (∑ i ∈ Finset.range (N + 1),
            (((-1 : F) ^ (N - i) * ((N.choose i : ℕ) : F)) • P_dtc d t (cLo d t + i)).coeff (exp3 r eW e3)) =
          ((-1 : F) ^ (e3 - d) * ((m0.choose r : ℕ) : F)) *
            ((fDiff3 N (fun x => (((x + 2 * d).choose p0 * x.choose m0 : ℕ) : ℤ)) (cLo d t) : ℤ) : F) := by
        rw [fDiff3_eq_sum, Int.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        have hcd : cLo d t + i + d ≤ t := by omega
        rw [MvPolynomial.coeff_smul, smul_eq_mul,
          (coeff_Pdtc d t (cLo d t + i) hcd r eW e3).2 hlt1.1 hlt1.2]
        push_cast; ring
      rw [hsum_eq, fDiff3_choose_add_mul_choose_eq_zero N (2 * d) p0 m0 (cLo d t) hpm, Int.cast_zero, mul_zero]
  set em : ℕ := (M - 1) / 2
  -- Index set of small columns `(d, t, N)` with `t + d + N < cut d` (and `d ≤ em, t < M, N < colCountD3 s J d t`):
  let SmallIdx : Finset (ℕ × ℕ × ℕ) :=
    (Finset.range (em + 1)).biUnion fun d =>
      (Finset.range M).biUnion fun t =>
        (Finset.range (min (colCountD3 s J d t) (cut d - (t + d)))).image fun N => (d, t, N)
  let LargeRows : Finset (Fin 3 →₀ ℕ) :=
    (Finset.range (em + 1)).biUnion fun e3 =>
      (Finset.Ico (cut e3) M).biUnion fun D =>
        if 2 * e3 ≤ D then
          (Finset.range (min ((D - 2 * e3) / 2) (M - 1 - D) + 1)).image fun r =>
            exp3 r (D - 2 * r - 2 * e3) e3
        else ∅
  let SmallSub : Submodule F (Poly3F F) :=
    Submodule.span F (SmallIdx.image fun p => trunc312 M (V_dtN p.1 p.2.1 p.2.2))
  let LargeSub : Submodule F (Poly3F F) :=
    Submodule.span F (LargeRows.image fun e => MvPolynomial.monomial e (1 : F))
  have hSmall_card : SmallIdx.card ≤ ∑ e ∈ Finset.range (em + 1), cPrefD3 s J M e (cut e) := by
    unfold SmallIdx cPrefD3
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun d _ => ?_)
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun t _ => ?_)
    exact Finset.card_image_le.trans (by rw [Finset.card_range])
  have hLarge_card : LargeRows.card ≤ ∑ e ∈ Finset.range (em + 1), rPrefD3 M e (cut e) := by
    unfold LargeRows rPrefD3
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun e3 _ => ?_)
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun D _ => ?_)
    split_ifs
    · exact Finset.card_image_le.trans (by rw [Finset.card_range])
    · simp
  have hV_mem_sup : ∀ (d t N : ℕ), d ≤ t → t + 2 * d ≤ J → N < colCountD3 s J d t →
      trunc312 M (V_dtN d t N) ∈ SmallSub ⊔ LargeSub := by
    intro d t N hdt ht2d hN
    by_cases hMge : M ≤ t + d + N
    · have hzero : trunc312 M (V_dtN d t N) = 0 := by
        ext e; rw [coeff_trunc312, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        split_ifs with hwt
        · have he_eq : e = exp3 (e 0) (e 1) (e 2) := by ext j; fin_cases j <;> simp
          rw [he_eq]
          exact hV_vanish d t N hdt ht2d hN (e 0) (e 1) (e 2) (Or.inr (by unfold wt312 at hwt; omega))
        · rfl
      rw [hzero]; exact Submodule.zero_mem _
    · push Not at hMge
      have hdem : d ≤ em := by omega
      have htM : t < M := by omega
      by_cases hcut : t + d + N < cut d
      · apply Submodule.mem_sup_left
        apply Submodule.subset_span
        refine Finset.mem_image.mpr ⟨(d, t, N), ?_, rfl⟩
        simp only [SmallIdx, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
        exact ⟨d, by omega, t, htM, N, by omega, rfl⟩
      · apply Submodule.mem_sup_right
        set Q := trunc312 M (V_dtN d t N)
        rw [Q.as_sum]
        apply Submodule.sum_mem; intro e he
        have hnz := MvPolynomial.mem_support_iff.mp he
        have hQcoeff : Q.coeff e = if wt312 e < M then (V_dtN d t N).coeff e else 0 := coeff_trunc312 M _ e
        rw [hQcoeff] at hnz
        have hwt : wt312 e < M := by by_contra h'; rw [ite_eq_right h'] at hnz; exact hnz rfl
        rw [ite_eq_left hwt] at hnz
        have he_eq : e = exp3 (e 0) (e 1) (e 2) := by ext j; fin_cases j <;> simp
        rw [he_eq] at hnz
        have hnotbad : ¬ (e 2 < d ∨ e 1 + 2 * e 0 + 2 * e 2 < t + d + N) :=
          fun hbad => hnz (hV_vanish d t N hdt ht2d hN (e 0) (e 1) (e 2) hbad)
        push Not at hnotbad
        obtain ⟨hde2, hDge⟩ := hnotbad
        have hcut_e2 : cut (e 2) ≤ cut d := hcut_anti d (e 2) hde2
        set D : ℕ := e 1 + 2 * e 0 + 2 * e 2
        have hD_lt_M : D < M := by unfold wt312 at hwt; omega
        have he2_em : e 2 ≤ em := by unfold wt312 at hwt; omega
        have he_in_Large : e ∈ LargeRows := by
          simp only [LargeRows, Finset.mem_biUnion, Finset.mem_range, Finset.mem_Ico]
          refine ⟨e 2, by omega, D, ⟨by omega, hD_lt_M⟩, ?_⟩
          rw [ite_eq_left (by omega)]
          simp only [Finset.mem_image, Finset.mem_range]
          refine ⟨e 0, by unfold wt312 at hwt; omega, ?_⟩
          ext j; fin_cases j <;> simp [D]; omega
        rw [show MvPolynomial.monomial e (Q.coeff e) = Q.coeff e • MvPolynomial.monomial e (1 : F) by
          simp [MvPolynomial.smul_monomial]]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image.mpr ⟨e, he_in_Large, rfl⟩))
  have hImg_le : Img ≤ SmallSub ⊔ LargeSub := by
    rintro _ ⟨P, hP, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
    · intro _ hmem; rw [Finset.mem_coe, Finset.mem_image] at hmem
      obtain ⟨ea, hea, rfl⟩ := hmem
      unfold blockColSet at hea; rw [ite_eq_left le_rfl] at hea
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_Icc] at hea
      obtain ⟨d, hd, c, hc, b, hb, hEq⟩ := hea; cases hEq
      set e4 : Fin 4 →₀ ℕ := exp4 (q - b - c - d) b c d
      set aX : ℕ := (-(s : ℤ) + (b : ℤ) + 2 * (c : ℤ) + 3 * (d : ℤ)).toNat
      have hqg : quadGrade e4 = q ∧ quadBlockG e4 aX = -(s : ℤ) := by
        exact ⟨by unfold quadGrade; simp [e4]; omega,
          by unfold quadBlockG quadJetOrder; simp [e4, aX]; omega⟩
      have hev_pq : ev3Lin (pureQuadShift (mono3 e4 aX (1 : F))) =
          (-1 : F) ^ c • ((1 + MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) ^ (q - b - c - d) *
            (MvPolynomial.X 1) ^ c * (MvPolynomial.X 2) ^ d) := by
        change ev3 (pureQuadShift (mono3 e4 aX (1 : F))) = _
        have hpq : pureQuadShift (mono3 e4 aX (1 : F)) =
            MvPolynomial.C (Polynomial.monomial aX (1 : F)) *
              (MvPolynomial.X 0 + MvPolynomial.C Polynomial.X * MvPolynomial.X 1 -
                MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 2 + MvPolynomial.C (Polynomial.X ^ 3) * MvPolynomial.X 3) ^ e4 0 *
              (MvPolynomial.X 1 : JetPolys3 F) ^ e4 1 * (MvPolynomial.X 2 : JetPolys3 F) ^ e4 2 *
              (MvPolynomial.X 3 : JetPolys3 F) ^ e4 3 := by
          rw [mono3_decomp, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
            pureQuadShift_C, pureQuadShift_X0, pureQuadShift_X1, pureQuadShift_X2, pureQuadShift_X3]
          ring
        rw [hpq, map_mul, map_mul, map_mul, map_mul, map_pow ev3, map_pow ev3, map_pow ev3, map_pow ev3]
        have hC : ev3 (MvPolynomial.C (Polynomial.monomial aX (1 : F))) = 1 := by simp [ev3]
        have hX0 : ev3 (MvPolynomial.X 0 + MvPolynomial.C Polynomial.X * MvPolynomial.X 1 -
            MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 2 + MvPolynomial.C (Polynomial.X ^ 3) * MvPolynomial.X 3) =
            1 + MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 := by simp [ev3]; ring
        have hX1 : ev3 (MvPolynomial.X 1) = 1 := by simp [ev3]
        have hX2 : ev3 (MvPolynomial.X 2) = -MvPolynomial.X 1 := by simp [ev3]
        have hX3 : ev3 (MvPolynomial.X 3) = MvPolynomial.X 2 := by simp [ev3]
        rw [hC, hX0, hX1, hX2, hX3, one_mul, one_pow, mul_one,
          show e4 0 = q - b - c - d by rfl, show e4 2 = c by rfl, show e4 3 = d by rfl,
          neg_pow, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_pow, map_neg, map_one]
        ring
      have hL3_eval : L3 ((1 + MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) ^ (q - b - c - d) *
          (MvPolynomial.X 1) ^ c * (MvPolynomial.X 2) ^ d) =
          (1 + w) ^ (q - b - c - d) * (w + y - z) ^ c * z ^ d := by
        rw [map_mul, map_mul, map_pow, map_pow, map_pow]
        have h1 : L3 (1 + MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 : Poly3F F) = 1 + w := by
          simp [L3, w]; ring
        have h2 : L3 (MvPolynomial.X 1 : Poly3F F) = w + y - z := by simp [L3, y, w, z]
        have h3 : L3 (MvPolynomial.X 2 : Poly3F F) = z := by simp [L3, z]
        rw [h1, h2, h3]
      set k' : ℕ := J - (b + 2 * c + 3 * d)
      have hq_exp : q - b - c - d = shift + (k' + (c + 2 * d)) := by omega
      have hPhi_eq : Φ_all (quadTrunc m (pureQuadShift (mono3 e4 aX (1 : F)))) =
          (-1 : F) ^ c • trunc312 M ((1 + w) ^ k' * ((1 + w) ^ (c + 2 * d) * (w + y - z) ^ c * z ^ d)) := by
        simp only [Φ_all, LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply]
        rw [hev3_trunc _ (by rw [← hqg.1, ← hqg.2]; exact pureQuadShift_mem_block),
          trunc312_L3_trunc312, hev_pq, map_smul, map_smul, mul_smul_comm, map_smul,
          trunc312_mul_left, hL3_eval, hq_exp, pow_add (1 + w) shift (k' + (c + 2 * d)),
          mul_assoc, mul_assoc, hcancel_shift shift, pow_add (1 + w) k' (c + 2 * d)]
        congr 2; ring
      change Φ_all (quadTrunc m (pureQuadShift (mono3 e4 aX (1 : F)))) ∈ SmallSub ⊔ LargeSub
      rw [hPhi_eq]
      apply Submodule.smul_mem
      have hbin_k : (1 + w) ^ k' * ((1 + w) ^ (c + 2 * d) * (w + y - z) ^ c * z ^ d) =
          ∑ i ∈ Finset.range (k' + 1), ((k'.choose i : ℕ) : F) • P_dtc d (c + d + i) c := by
        rw [add_comm 1 w, add_pow, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [P_dtc]
        rw [one_pow, mul_one, show c + d + i - c - d = i by omega,
          Algebra.smul_def, MvPolynomial.algebraMap_eq, map_natCast]
        ring
      rw [hbin_k, map_sum]
      apply Submodule.sum_mem; intro i hi; rw [Finset.mem_range] at hi
      rw [map_smul]; apply Submodule.smul_mem
      set t : ℕ := c + d + i
      have hdt : d ≤ t := by omega
      have ht2d : t + 2 * d ≤ J := by omega
      have hclo_le : cLo d t ≤ c := by dsimp only [cLo]; omega
      have hcnt : colCountD3 s J d t = min (t - d) (J - 2 * d - t) + 1 - cLo d t := by
        unfold colCountD3; rw [ite_eq_left ⟨hdt, ht2d⟩]
      have hj_lt : c - cLo d t < colCountD3 s J d t := by omega
      have hinv := binomial_inversion (F := F) (fun x => trunc312 M (P_dtc d t x)) (cLo d t) (c - cLo d t)
      rw [Nat.add_sub_of_le hclo_le] at hinv
      rw [hinv]
      apply Submodule.sum_mem; intro N hN; rw [Finset.mem_range] at hN
      apply Submodule.smul_mem
      have hVeq : (∑ idx ∈ Finset.range (N + 1),
          ((-1 : F) ^ (N - idx) * ((N.choose idx : ℕ) : F)) • trunc312 M (P_dtc d t (cLo d t + idx))) =
          trunc312 M (V_dtN d t N) := by
        dsimp only [V_dtN]; rw [map_sum]; exact Finset.sum_congr rfl fun idx _ => (map_smul _ _ _).symm
      rw [hVeq]
      exact hV_mem_sup d t N hdt ht2d (by omega)
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro a x _ hx; rw [map_smul]; exact Submodule.smul_mem _ _ hx
  -- Step 4: 3-line `Submodule.finrank_sup_le`!
  have : Module.Finite F SmallSub := Module.Finite.span_of_finite F (Finset.finite_toSet _)
  have : Module.Finite F LargeSub := Module.Finite.span_of_finite F (Finset.finite_toSet _)
  have : Module.Finite F (SmallSub ⊔ LargeSub : Submodule F (Poly3F F)) := inferInstance
  have hfin_Small : Module.finrank F SmallSub ≤ ∑ e ∈ Finset.range (em + 1), cPrefD3 s J M e (cut e) :=
    ((finrank_span_le_card _).trans (by simpa using Finset.card_image_le)).trans hSmall_card
  have hfin_Large : Module.finrank F LargeSub ≤ ∑ e ∈ Finset.range (em + 1), rPrefD3 M e (cut e) :=
    ((finrank_span_le_card _).trans (by simpa using Finset.card_image_le)).trans hLarge_card
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq SmallSub LargeSub
  calc Module.finrank F Img
      ≤ Module.finrank F (SmallSub ⊔ LargeSub : Submodule F (Poly3F F)) := Submodule.finrank_mono hImg_le
    _ ≤ Module.finrank F SmallSub + Module.finrank F LargeSub := by omega
    _ ≤ (∑ e ∈ Finset.range (em + 1), cPrefD3 s J M e (cut e)) +
        (∑ e ∈ Finset.range (em + 1), rPrefD3 M e (cut e)) := Nat.add_le_add hfin_Small hfin_Large
    _ = ∑ e ∈ Finset.range (em + 1), (cPrefD3 s J M e (cut e) + rPrefD3 M e (cut e)) :=
      (Finset.sum_add_distrib).symm

/-- **Stabilized `stabUBD3` Upper Bound (`finrank_phiPlusImage_le_stabUBD3`):**
Over EVERY field `F` of EVERY characteristic, `finrank F (phiPlusImage F s J M) ≤ stabUBD3 s J M`! -/
theorem finrank_phiPlusImage_le_stabUBD3 {s J M : ℕ} (hs : 1 ≤ s) (hsJ : s ≤ J) (hM : 1 ≤ M) :
    Module.finrank F (phiPlusImage F s J M) ≤ stabUBD3 s J M := by
  obtain ⟨cut, hanti, _, hsum⟩ := exists_antitoneCut_eq_stabUBD3 s J M hM
  rw [← hsum]
  exact finrank_phiPlusImage_le_of_antitoneCut hs hsJ hM cut hanti

/-- **Main Block Upper Bound (`quad_block_ub_d3`):**
Over EVERY field `F` of EVERY characteristic,
`finrank F (blockImage m B J C D q g) ≤ quadBlockUBD3 m B J C D q g`! -/
theorem quad_block_ub_d3 (m B J C D q : ℕ) (g : ℤ) :
    Module.finrank F (blockImage (F := F) m B J C D q g) ≤ quadBlockUBD3 m B J C D q g := by
  unfold quadBlockUBD3
  dsimp only
  split_ifs with hq hg hcond
  · apply le_min (finrank_blockImage_le_ubDir m B J C D q g)
    obtain ⟨hs1, hsJ, hM1, hMJ, hJq, hstab, hC, hD⟩ := hcond
    set s : ℕ := (-g).toNat
    set M : ℕ := ((m : ℤ) - g - (q : ℤ)).toNat
    have hg_eq : g = -(s : ℤ) := by omega
    have hM_eq : ((m : ℤ) + (s : ℤ) - (q : ℤ)).toNat = M := by omega
    rw [hg_eq, finrank_blockImage_eq_phiPlus hq hJq hC hD (by omega), hM_eq]
    unfold stabUBD3Both
    apply le_min
    · unfold stabUBBoth
      apply le_min (finrank_phiPlusImage_le_stabUBDir hs1 hsJ hM1)
      have hsw := finrank_phiPlus_swap (F := F) (s := s) (J := J) (M := M) (by omega) (by omega)
      have hdual := finrank_phiPlusImage_le_stabUBDir (F := F) (s := M) (J := J) (M := s) hM1 hMJ hs1
      omega
    · apply le_min (finrank_phiPlusImage_le_stabUBD3 hs1 hsJ hM1)
      have hsw := finrank_phiPlus_swap (F := F) (s := s) (J := J) (M := M) (by omega) (by omega)
      have hdual := finrank_phiPlusImage_le_stabUBD3 (F := F) (s := M) (J := J) (M := s) hM1 hMJ hs1
      omega
  · exact finrank_blockImage_le_ubDir m B J C D q g
  · exact finrank_blockImage_le_ubDir m B J C D q g
  · have hemp : blockColSet B J C D q g = ∅ := by unfold blockColSet; rw [ite_eq_right hq]
    simp [blockImage, hemp]

/-- **Total Node-Rank Upper Bound (`quadLocalRank_le_rank3UBD3`):**
Over EVERY field `F`, for ANY `S ≤ quadBoxSubmodule B J C D` and any node `(x, r)`,
`finrank F (range ((quadTrunc m ∘ quadShift x r)|_S)) ≤ rank3UBD3 m B J C D`! -/
theorem quadLocalRank_le_rank3UBD3 {m B J C D : ℕ} (x r : F) (S : Submodule F (JetPolys3 F))
    (hS : S ≤ quadBoxSubmodule B J C D) :
    Module.finrank F (LinearMap.range
      (((quadTrunc m).comp (quadShift x r).toLinearMap).domRestrict S)) ≤ rank3UBD3 m B J C D := by
  have hle : LinearMap.range (((quadTrunc m).comp (quadShift x r).toLinearMap).domRestrict S) ≤
      totalBlockImage m B J C D := by
    rintro _ ⟨⟨P, hPS⟩, rfl⟩
    exact Koala7065.QuadNodeRank.quadTrunc_pureQuadShift_mem_totalBlockImage
      (recenter3_mem_quadBoxSubmodule x r (hS hPS))
  have : Module.Finite F (totalBlockImage (F := F) m B J C D) := finite_totalBlockImage m B J C D
  refine (Submodule.finrank_mono hle).trans ?_
  unfold totalBlockImage rank3UBD3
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
      have : Module.Finite F (blockImage (F := F) m B J C D a.1 ((a.2 : ℤ) - (J : ℤ))) :=
        Module.Finite.span_of_finite F (Finset.finite_toSet _)
      have := ih.1
      refine ⟨inferInstance, ?_⟩
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq
        (blockImage (F := F) m B J C D a.1 ((a.2 : ℤ) - (J : ℤ)))
        (⨆ p ∈ s, blockImage (F := F) m B J C D p.1 ((p.2 : ℤ) - (J : ℤ)))
      omega
  refine (hfin_sup _).2.trans ?_
  rw [Finset.sum_product]
  exact Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun u _ =>
    quad_block_ub_d3 m B J C D q ((u : ℤ) - (J : ℤ))

end MainUBProof

end Koala7065.QuadModRUB

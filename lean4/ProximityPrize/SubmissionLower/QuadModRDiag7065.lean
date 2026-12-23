import ProximityPrize.SubmissionLower.QuadModRVand7065
import ProximityPrize.SubmissionLower.QuadJetBase7065

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000

/-!
# Order-3 `D = t + N` Block-Triangular Pascal-Vandermonde Lower Bound (`QuadModRDiag7065.lean`)

Drops the 5-line `D = t + N` block-triangular Pascal-Vandermonde lower bound `twoVarDiagDLB`
into `QuadModRVand.TwoVarBlockLB` (`157% -> 107.1%` stabilized deficiency ratio, and strictly
tighter than `twoVarVand2LB` on both stabilized and finite-`q'` order-ideal blocks!):

1. **Exact Finite-Difference Pascal Identity in `ℤ` (`fDiff_choose_mul_choose`):**
   Characteristic-free induction on `N` proving:
   `∑_{j ≤ N} (-1)^(N - j) * C(N, j) * C(c₀ + j, d) * C(c₀ + j, r) = if d + r = N then C(N, r) else 0`
   for all `d + r ≤ N`.
2. **Exact Coefficient Expansion of `P_{t, c} = w^(t - c) * (1 + w)^c * (w + y)^c` (`coeff_Ptc`):**
   Zero for `e + r < t`, and `C(c, e + r - t) * C(c, r)` for `e + r ≥ t`.
3. **Linear Automorphism `u ↦ -y, v ↦ y + w` + Unit Cancellation (`twoVarBlock_finrank_ge_diagD`):**
   On any order-ideal 2-variable block (`M' - 1 ≤ q'` and `(M' - 1) / 3 ≤ g' + q'`),
   composing `ev2Lin`, the weight-`(3, 1)`-preserving linear map `L_map`, and truncation-inverse
   multiplication by `(∑_{j < M'} (-w)^j)^(q' - J')` puts `truncWt M' P_{t, c}` into the image
   for every `c` in the contiguous interval `S_c(t)`. Taking `N`-th finite differences in `c`
   produces a `D = t + N` block-lower-triangular matrix whose `D`-th diagonal block is the
   Pascal-Vandermonde matrix `[C(D - t, r)]`, yielding `TwoVarBlockLB F pCap twoVarDiagDLB`
   (and `twoVarBlockLB_diagD_L : TwoVarBlockLB K1_14.L K1.p twoVarDiagDLB`).
-/

namespace Koala7065.QuadModRDiag

open Polynomial MvPolynomial Finset
open Koala7065.QuadNodeRank (JetPolys3 quadGrade quadJetOrder QuadBox quadBlockG contactWeight
  coeff3 mono3 coeff3_zero coeff3_add coeff3_smul coeff3_sum coeff3_mono3 mono3_decomp
  jetPolys3_ext jetPolys3_as_sum mem_supp3_iff supp3 pureQuadShift pureQuadShift_C
  pureQuadShift_X0 pureQuadShift_X1 pureQuadShift_X2 pureQuadShift_X3 pureQuadShift_mem_block
  quadTrunc coeff3_quadTrunc blockSubspace blockColSet mem_blockColSet blockImage)
open Koala7065.QuadModRBlock (twoVarVand2LB exp4 exp4_0 exp4_1 exp4_2 exp4_3)
open Koala7065.QuadModRVand (projW coeff3_projW twoVarBlockImage TwoVarBlockLB Poly2F exp2 exp2_0 exp2_1
  twoVarBlock_finrank_ge_vand2)
open scoped Polynomial BigOperators

/-! ### Section 1: Computable `twoVarDiagDLB` Definition -/

/-- Exact `D = t + N` Pascal-Vandermonde lower bound on an order-ideal 2-variable block
`(q', g', J', C', M')`. Matches `lb_diag_D(s, J, M)` bit-for-bit on every stabilized block
and handles finite-`q'` order-ideal blocks uniformly with zero inversion. -/
def twoVarDiagDIdealLB (q' : ℕ) (g' : ℤ) (J' C' M' : ℕ) : ℕ :=
  let shift : ℕ := q' - J'
  let K (t : ℕ) : ℕ :=
    ((Finset.range (min C' (min q' (min (J' / 2) t)) + 1)).filter fun (c : ℕ) =>
      let b_lo : ℕ := (-g' - 2 * (c : ℤ)).toNat
      let b_hi : ℕ := min (q' - c) (J' - 2 * c)
      b_lo ≤ b_hi ∧ shift + t ≤ q' - c - b_lo).card
  ∑ D ∈ Finset.range M',
    min ((Finset.range (D + 1)).filter fun t => D - t < K t).card
        (min D (M' - 1 - D) + 1)

/-- Full 2-variable block lower bound combining `twoVarDiagDIdealLB` (on all order-ideal blocks)
with `twoVarVand2LB` (on non-ideal finite-`q'` blocks and as a point-wise floor). -/
def twoVarDiagDLB (q' : ℕ) (g' : ℤ) (J' C' m' : ℕ) : ℕ :=
  let M' : ℕ := ((m' : ℤ) - g' - (q' : ℤ)).toNat
  let v0 : ℕ := twoVarVand2LB q' g' J' C' m'
  if M' = 0 then 0
  else if M' - 1 ≤ q' ∧ (((M' - 1) / 3 : ℕ) : ℤ) ≤ g' + (q' : ℤ) then
    max v0 (twoVarDiagDIdealLB q' g' J' C' M')
  else v0

/-! ### Section 2: Characteristic-Free Finite-Difference Pascal Identity in `ℤ` -/

section FiniteDiff

private def fDiff : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0, f, c => f c
  | N + 1, f, c => fDiff N (fun x => f (x + 1) - f x) c

private lemma fDiff_zero (N c : ℕ) : fDiff N (fun _ => (0 : ℤ)) c = 0 := by
  induction N generalizing c with
  | zero => rfl
  | succ N ih =>
    change fDiff N (fun _ => (0 : ℤ) - 0) c = 0
    simpa only [sub_self] using ih c

private lemma fDiff_add (N : ℕ) (f g : ℕ → ℤ) (c : ℕ) :
    fDiff N (fun x => f x + g x) c = fDiff N f c + fDiff N g c := by
  induction N generalizing f g c with
  | zero => rfl
  | succ N ih =>
    change fDiff N (fun x => (f (x + 1) + g (x + 1)) - (f x + g x)) c = _
    have hfun : (fun x => (f (x + 1) + g (x + 1)) - (f x + g x)) =
        (fun x => (f (x + 1) - f x) + (g (x + 1) - g x)) := by ext x; ring
    rw [hfun]
    exact ih (fun x => f (x + 1) - f x) (fun x => g (x + 1) - g x) c

private lemma fDiff_eq_sum (N : ℕ) (f : ℕ → ℤ) (c₀ : ℕ) :
    fDiff N f c₀ = ∑ j ∈ Finset.range (N + 1),
      (-1 : ℤ) ^ (N - j) * ((N.choose j : ℕ) : ℤ) * f (c₀ + j) := by
  induction N generalizing f c₀ with
  | zero => simp [fDiff]
  | succ N ih =>
    change fDiff N (fun x => f (x + 1) - f x) c₀ = _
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
      rw [hsub1, hch, hsub2, pow_succ]
      ring
    have hhead : (-1 : ℤ) ^ (N - N) * ((N.choose N : ℕ) : ℤ) * f (c₀ + (N + 1)) =
        (-1 : ℤ) ^ (N + 1 - (N + 1)) * (((N + 1).choose (N + 1) : ℕ) : ℤ) * f (c₀ + (N + 1)) := by
      simp
    have htail : -((-1 : ℤ) ^ (N - 0) * ((N.choose 0 : ℕ) : ℤ) * f (c₀ + 0)) =
        (-1 : ℤ) ^ (N + 1 - 0) * (((N + 1).choose 0 : ℕ) : ℤ) * f (c₀ + 0) := by
      simp [pow_succ]
    linarith

private lemma fDiff_choose_mul_choose (N d r c₀ : ℕ) (hle : d + r ≤ N) :
    fDiff N (fun x => ((x.choose d * x.choose r : ℕ) : ℤ)) c₀ =
      if d + r = N then ((N.choose r : ℕ) : ℤ) else 0 := by
  induction N generalizing d r c₀ with
  | zero =>
    have hd : d = 0 := by omega
    have hr : r = 0 := by omega
    subst hd; subst hr; simp [fDiff]
  | succ N ih =>
    cases d with
    | zero =>
      cases r with
      | zero =>
        have hne : ¬ (0 + 0 = N + 1) := by omega
        rw [if_neg hne]
        change fDiff N (fun x => (((x + 1).choose 0 * (x + 1).choose 0 : ℕ) : ℤ) -
          ((x.choose 0 * x.choose 0 : ℕ) : ℤ)) c₀ = 0
        simpa only [Nat.choose_zero_right, mul_one, Nat.cast_one, sub_self] using fDiff_zero N c₀
      | succ r' =>
        have hstep : (fun x : ℕ => (((x + 1).choose 0 * (x + 1).choose (r' + 1) : ℕ) : ℤ) -
            ((x.choose 0 * x.choose (r' + 1) : ℕ) : ℤ)) =
            (fun x : ℕ => ((x.choose 0 * x.choose r' : ℕ) : ℤ)) := by
          ext x
          have hch : (((x + 1).choose (r' + 1) : ℕ) : ℤ) = ((x.choose r' : ℕ) : ℤ) + ((x.choose (r' + 1) : ℕ) : ℤ) := by
            exact_mod_cast Nat.choose_succ_succ x r'
          simp only [Nat.choose_zero_right, one_mul, hch]
          ring
        change fDiff N (fun x => (((x + 1).choose 0 * (x + 1).choose (r' + 1) : ℕ) : ℤ) -
            ((x.choose 0 * x.choose (r' + 1) : ℕ) : ℤ)) c₀ = _
        rw [hstep, ih 0 r' c₀ (by omega)]
        by_cases heq : 0 + (r' + 1) = N + 1
        · have heq' : 0 + r' = N := by omega
          rw [if_pos heq, if_pos heq', show r' = N by omega, Nat.choose_self, Nat.choose_self]
        · have hne' : ¬ (0 + r' = N) := by omega
          rw [if_neg heq, if_neg hne']
    | succ d' =>
      cases r with
      | zero =>
        have hstep : (fun x : ℕ => (((x + 1).choose (d' + 1) * (x + 1).choose 0 : ℕ) : ℤ) -
            ((x.choose (d' + 1) * x.choose 0 : ℕ) : ℤ)) =
            (fun x : ℕ => ((x.choose d' * x.choose 0 : ℕ) : ℤ)) := by
          ext x
          have hch : (((x + 1).choose (d' + 1) : ℕ) : ℤ) = ((x.choose d' : ℕ) : ℤ) + ((x.choose (d' + 1) : ℕ) : ℤ) := by
            exact_mod_cast Nat.choose_succ_succ x d'
          simp only [Nat.choose_zero_right, mul_one, hch]
          ring
        change fDiff N (fun x => (((x + 1).choose (d' + 1) * (x + 1).choose 0 : ℕ) : ℤ) -
            ((x.choose (d' + 1) * x.choose 0 : ℕ) : ℤ)) c₀ = _
        rw [hstep, ih d' 0 c₀ (by omega)]
        by_cases heq : d' + 1 + 0 = N + 1
        · have heq' : d' + 0 = N := by omega
          rw [if_pos heq, if_pos heq']; simp
        · have hne' : ¬ (d' + 0 = N) := by omega
          rw [if_neg heq, if_neg hne']
      | succ r' =>
        have hstep : (fun x : ℕ => (((x + 1).choose (d' + 1) * (x + 1).choose (r' + 1) : ℕ) : ℤ) -
            ((x.choose (d' + 1) * x.choose (r' + 1) : ℕ) : ℤ)) =
            (fun x : ℕ => (((x.choose d' * x.choose (r' + 1) : ℕ) : ℤ) +
              ((x.choose (d' + 1) * x.choose r' : ℕ) : ℤ)) +
              ((x.choose d' * x.choose r' : ℕ) : ℤ)) := by
          ext x
          have hd : (((x + 1).choose (d' + 1) : ℕ) : ℤ) = ((x.choose d' : ℕ) : ℤ) + ((x.choose (d' + 1) : ℕ) : ℤ) := by
            exact_mod_cast Nat.choose_succ_succ x d'
          have hr : (((x + 1).choose (r' + 1) : ℕ) : ℤ) = ((x.choose r' : ℕ) : ℤ) + ((x.choose (r' + 1) : ℕ) : ℤ) := by
            exact_mod_cast Nat.choose_succ_succ x r'
          push_cast; rw [hd, hr]; ring
        change fDiff N (fun x => (((x + 1).choose (d' + 1) * (x + 1).choose (r' + 1) : ℕ) : ℤ) -
            ((x.choose (d' + 1) * x.choose (r' + 1) : ℕ) : ℤ)) c₀ = _
        rw [hstep, fDiff_add, fDiff_add, ih d' (r' + 1) c₀ (by omega),
          ih (d' + 1) r' c₀ (by omega), ih d' r' c₀ (by omega)]
        by_cases heq : d' + 1 + (r' + 1) = N + 1
        · have h1 : d' + (r' + 1) = N := by omega
          have h2 : d' + 1 + r' = N := by omega
          have h3 : ¬ (d' + r' = N) := by omega
          rw [if_pos heq, if_pos h1, if_pos h2, if_neg h3, add_zero]
          have hch : (((N + 1).choose (r' + 1) : ℕ) : ℤ) =
              ((N.choose r' : ℕ) : ℤ) + ((N.choose (r' + 1) : ℕ) : ℤ) := by
            exact_mod_cast Nat.choose_succ_succ N r'
          linarith
        · have h1 : ¬ (d' + (r' + 1) = N) := by omega
          have h2 : ¬ (d' + 1 + r' = N) := by omega
          have h3 : ¬ (d' + r' = N) := by omega
          rw [if_neg heq, if_neg h1, if_neg h2, if_neg h3]; ring

end FiniteDiff

/-! ### Section 3: Weight-`(3, 1)` Truncation, `L_map`, `P_{t, c}`, and Pascal-Vandermonde -/

noncomputable section MainProof

open Classical
variable {F : Type*} [Field F]

/-- Falling factorial identity in `F`: `∏_{l < r} ((n : F) - l) = (r! : F) * (n.choose r : F)`. -/
private lemma prod_sub_eq_factorial_mul_choose (n r : ℕ) :
    (∏ l ∈ Finset.range r, ((n : F) - (l : F))) = (r.factorial : F) * (n.choose r : F) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, ih]
    by_cases hle : r ≤ n
    · have hnat : r.factorial * n.choose r * (n - r) = (r + 1).factorial * n.choose (r + 1) := by
        have h1 := Nat.choose_succ_right_eq n r
        have h2 : (r + 1).factorial = (r + 1) * r.factorial := Nat.factorial_succ r
        rw [h2]; nlinarith
      have hcast : ((n : F) - (r : F)) = ((n - r : ℕ) : F) := by rw [Nat.cast_sub hle]
      rw [hcast]
      have hcast2 : ((r.factorial * n.choose r * (n - r) : ℕ) : F) =
          (((r + 1).factorial * n.choose (r + 1) : ℕ) : F) := congrArg Nat.cast hnat
      push_cast at hcast2; exact hcast2
    · have hc1 : n.choose r = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have hc2 : n.choose (r + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hc1, hc2]

/-- Falling-factorial Vandermonde linear independence for `[C(x i, r)]`. -/
private lemma choose_cols_li {pCap k : ℕ}
    (hp : ∀ n : ℕ, 0 < n → n < pCap → (n : F) ≠ 0)
    (hk : k ≤ pCap) (x : Fin k → ℕ)
    (hx_inj : Function.Injective x) (hx_lt : ∀ i, x i < pCap) :
    LinearIndependent F (fun i : Fin k => (fun r : Fin k => ((x i).choose r.1 : F))) := by
  let Mt : (Fin k → F) →ₗ[F] (Fin k → F) :=
    { toFun := fun β i => ∑ r : Fin k, β r * ((x i).choose r.1 : F)
      map_add' := fun β γ => by ext i; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c β => by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]; ring_nf }
  have hMt_inj : Function.Injective Mt := by
    rw [injective_iff_map_eq_zero]; intro β hβ
    have hfac_ne : ∀ r : Fin k, (r.1.factorial : F) ≠ 0 := fun r => by
      have hind : ∀ m : ℕ, m < pCap → (m.factorial : F) ≠ 0 := fun m => by
        induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm; rw [Nat.factorial_succ, Nat.cast_mul]
          exact mul_ne_zero (hp (m + 1) (Nat.succ_pos m) hm) (ih (by omega))
      exact hind r.1 (by omega)
    let Q (r : ℕ) : Polynomial F := ∏ l ∈ Finset.range r, (Polynomial.X - Polynomial.C (l : F))
    have hQ_monic : ∀ r, (Q r).Monic := fun r =>
      Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
    have hQ_deg : ∀ r, (Q r).natDegree = r := fun r => by
      dsimp only [Q]
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
      trans (∑ _l ∈ Finset.range r, 1)
      · exact Finset.sum_congr rfl fun l _ => Polynomial.natDegree_X_sub_C (l : F)
      · simp
    let P : Polynomial F := ∑ r : Fin k, Polynomial.C (β r / (r.1.factorial : F)) * Q r.1
    have hP_eval : ∀ i : Fin k, P.eval ((x i : ℕ) : F) = 0 := fun i => by
      have hi := congrFun hβ i
      dsimp only [Mt, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hi
      dsimp only [P]
      change Polynomial.evalRingHom ((x i : ℕ) : F) (∑ r : Fin k, Polynomial.C (β r / (r.1.factorial : F)) * Q r.1) = 0
      rw [map_sum]
      trans (∑ r : Fin k, β r * ((x i).choose r.1 : F))
      · apply Finset.sum_congr rfl; intro r _
        change (Polynomial.C (β r / (r.1.factorial : F)) * Q r.1).eval ((x i : ℕ) : F) = _
        rw [Polynomial.eval_mul, Polynomial.eval_C]
        have hQev : (Q r.1).eval ((x i : ℕ) : F) = (r.1.factorial : F) * ((x i).choose r.1 : F) := by
          dsimp only [Q]; rw [Polynomial.eval_prod]
          simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          exact prod_sub_eq_factorial_mul_choose (x i) r.1
        rw [hQev]; field_simp [hfac_ne r]
      · exact hi
    have hpts_inj : Function.Injective (fun i : Fin k => ((x i : ℕ) : F)) := fun i j hij => by
      dsimp only at hij; apply hx_inj; by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h0 : ((x j - x i : ℕ) : F) = 0 := by rw [Nat.cast_sub (le_of_lt hlt), hij, sub_self]
        exact hp (x j - x i) (by omega) (by have := hx_lt j; omega) h0
      · have h0 : ((x i - x j : ℕ) : F) = 0 := by rw [Nat.cast_sub (le_of_lt hgt), hij, sub_self]
        exact hp (x i - x j) (by omega) (by have := hx_lt i; omega) h0
    have hP_zero : P = 0 := by
      by_contra hPne
      have hdeg_lt : P.natDegree < k := by
        cases k with
        | zero => exact (hPne (by simp [P])).elim
        | succ k' =>
          refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le
            (Finset.univ : Finset (Fin (k' + 1))) _ (n := k') ?_) (Nat.lt_succ_self k')
          intro r _
          calc (Polynomial.C (β r / (r.1.factorial : F)) * Q r.1).natDegree
              ≤ (Polynomial.C (β r / (r.1.factorial : F))).natDegree + (Q r.1).natDegree :=
                Polynomial.natDegree_mul_le
            _ = r.1 := by rw [Polynomial.natDegree_C, zero_add, hQ_deg]
            _ ≤ k' := Nat.lt_succ_iff.mp r.2
      let rootsFin : Finset F := Finset.univ.image fun i : Fin k => ((x i : ℕ) : F)
      have hsub : rootsFin.val ⊆ P.roots := by
        intro a ha; have ha' : a ∈ rootsFin := ha; rw [Finset.mem_image] at ha'
        obtain ⟨i, _, rfl⟩ := ha'; exact (Polynomial.mem_roots hPne).mpr (hP_eval i)
      have hcard_le : k ≤ P.roots.card := by
        calc k = (Finset.univ : Finset (Fin k)).card := by simp
          _ = rootsFin.card := (Finset.card_image_of_injective _ hpts_inj).symm
          _ = rootsFin.val.card := rfl
          _ ≤ P.roots.card := Multiset.card_le_card ((Multiset.le_iff_subset rootsFin.nodup).mpr hsub)
      have hle_deg := Polynomial.card_roots' P
      omega
    ext r0; by_contra hne
    let S := Finset.univ.filter fun r : Fin k => β r ≠ 0
    have hneS : S.Nonempty := ⟨r0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
    let rmax : Fin k := S.max' hneS
    have hrmax_ne : β rmax ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hneS)).2
    have hcoeff0 : P.coeff rmax.1 = 0 := by rw [hP_zero, Polynomial.coeff_zero]
    dsimp only [P] at hcoeff0; rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single rmax] at hcoeff0
    · have hlead : (Q rmax.1).coeff (Q rmax.1).natDegree = 1 := by
        rw [Polynomial.coeff_natDegree, (hQ_monic rmax.1).leadingCoeff]
      rw [hQ_deg rmax.1] at hlead
      rw [Polynomial.coeff_C_mul, hlead, mul_one, div_eq_zero_iff] at hcoeff0
      exact hcoeff0.elim hrmax_ne (hfac_ne rmax)
    · intro r _ hne_r
      by_cases hβr : β r = 0
      · simp [hβr]
      · have hrS : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβr⟩
        have hlt : r.1 < rmax.1 := lt_of_le_of_ne (Finset.le_max' S r hrS) (fun h => hne_r (Fin.ext h))
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hQ_deg]; exact hlt), mul_zero]
    · intro h'; exact (h' (Finset.mem_univ _)).elim
  have hMt_surj : Function.Surjective Mt := LinearMap.injective_iff_surjective.mp hMt_inj
  rw [Fintype.linearIndependent_iff]; intro α hα i0
  obtain ⟨β, hβ⟩ := hMt_surj (Pi.single i0 (1 : F))
  have hpair : ∑ r : Fin k, β r * (∑ i : Fin k, α i * ((x i).choose r.1 : F)) = 0 := by
    apply Finset.sum_eq_zero; intro r _
    have hr := congrFun hα r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr
    rw [hr, mul_zero]
  have hswap : ∑ r : Fin k, β r * (∑ i : Fin k, α i * ((x i).choose r.1 : F)) =
      ∑ i : Fin k, α i * Mt β i := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [Mt, LinearMap.coe_mk, AddHom.coe_mk]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [hswap, hβ] at hpair; simpa [Pi.single_apply] using hpair

/-- Weight `(3, 1)` on `Fin 2 →₀ ℕ`: `wt2 d = 3 * d 0 + d 1`. -/
private def wt2 (d : Fin 2 →₀ ℕ) : ℕ := 3 * d 0 + d 1

private lemma wt2_add (d₁ d₂ : Fin 2 →₀ ℕ) : wt2 (d₁ + d₂) = wt2 d₁ + wt2 d₂ := by
  unfold wt2; simp; omega

private lemma wt2_zero_mul_left {M' : ℕ} {A B : Poly2F F}
    (hA : ∀ d, wt2 d < M' → A.coeff d = 0) :
    ∀ d, wt2 d < M' → (A * B).coeff d = 0 := by
  intro d hd; rw [MvPolynomial.coeff_mul]
  apply Finset.sum_eq_zero; rintro ⟨d₁, d₂⟩ hmem
  rw [Finset.mem_antidiagonal] at hmem
  have hwt : wt2 d₁ + wt2 d₂ = wt2 d := by rw [← wt2_add, hmem]
  rw [hA d₁ (by omega), zero_mul]

private lemma wt2_zero_mul_right {M' : ℕ} {A B : Poly2F F}
    (hB : ∀ d, wt2 d < M' → B.coeff d = 0) :
    ∀ d, wt2 d < M' → (A * B).coeff d = 0 := by
  rw [mul_comm]; exact wt2_zero_mul_left hB

private def truncWtFun (M' : ℕ) (P : Poly2F F) : Poly2F F :=
  ∑ d ∈ P.support.filter (fun d => wt2 d < M'), MvPolynomial.monomial d (P.coeff d)

private lemma coeff_truncWtFun (M' : ℕ) (P : Poly2F F) (d : Fin 2 →₀ ℕ) :
    (truncWtFun M' P).coeff d = if wt2 d < M' then P.coeff d else 0 := by
  unfold truncWtFun
  rw [MvPolynomial.coeff_sum]; simp_rw [MvPolynomial.coeff_monomial]; rw [Finset.sum_ite_eq']
  by_cases hk : wt2 d < M'
  · by_cases hs : d ∈ P.support
    · simp [hk, hs]
    · simp [hk, hs, MvPolynomial.notMem_support_iff.mp hs]
  · simp [hk]

private def truncWt (M' : ℕ) : Poly2F F →ₗ[F] Poly2F F where
  toFun := truncWtFun M'
  map_add' P Q := by
    ext d; rw [MvPolynomial.coeff_add, coeff_truncWtFun, coeff_truncWtFun, coeff_truncWtFun,
      MvPolynomial.coeff_add]; split_ifs <;> simp
  map_smul' c P := by
    ext d; simp only [RingHom.id_apply, MvPolynomial.coeff_smul, smul_eq_mul]
    rw [coeff_truncWtFun, coeff_truncWtFun, MvPolynomial.coeff_smul, smul_eq_mul]; split_ifs <;> simp

private lemma coeff_truncWt (M' : ℕ) (P : Poly2F F) (d : Fin 2 →₀ ℕ) :
    (truncWt M' P).coeff d = if wt2 d < M' then P.coeff d else 0 :=
  coeff_truncWtFun M' P d

private lemma truncWt_eq_of_sub_ker {M' : ℕ} {P Q : Poly2F F}
    (hsub : ∀ d, wt2 d < M' → (P - Q).coeff d = 0) :
    truncWt M' P = truncWt M' Q := by
  ext d; rw [coeff_truncWt, coeff_truncWt]; split_ifs with h
  · have := hsub d h; rw [MvPolynomial.coeff_sub, sub_eq_zero] at this; exact this
  · rfl

private lemma truncWt_mul_left (M' : ℕ) (A B : Poly2F F) :
    truncWt M' (A * truncWt M' B) = truncWt M' (A * B) := by
  apply truncWt_eq_of_sub_ker
  rw [← mul_sub]
  exact wt2_zero_mul_right fun d hd => by
    rw [MvPolynomial.coeff_sub, coeff_truncWt, if_pos hd, sub_self]

/-- Weight-`(3, 1)`-preserving linear map `L_map : F[u, v] →ₐ[F] F[y, w]` sending
`u ↦ -y`, `v ↦ y + w` (so `1 + u + v ↦ 1 + w` and `v ↦ w + y`). -/
private def L_map : Poly2F F →ₐ[F] Poly2F F :=
  MvPolynomial.aeval ![-MvPolynomial.X (0 : Fin 2), MvPolynomial.X 0 + MvPolynomial.X 1]

private lemma L_map_wt_ge (P : Poly2F F) (M' : ℕ)
    (hP : ∀ d, wt2 d < M' → P.coeff d = 0) :
    ∀ d, wt2 d < M' → (L_map P).coeff d = 0 := by
  have hmono : ∀ (e : Fin 2 →₀ ℕ) (c : F) (d : Fin 2 →₀ ℕ),
      wt2 d < wt2 e → (L_map (MvPolynomial.monomial e c)).coeff d = 0 := by
    intro e c
    have hX0 : ∀ d, wt2 d < 3 → (L_map (MvPolynomial.X 0 : Poly2F F)).coeff d = 0 := fun d hd => by
      simp only [L_map, MvPolynomial.aeval_X, Matrix.cons_val_zero, MvPolynomial.coeff_neg,
        MvPolynomial.coeff_X']
      split_ifs with h
      · exfalso; subst h; unfold wt2 at hd; simp at hd
      · simp
    have hX1 : ∀ d, wt2 d < 1 → (L_map (MvPolynomial.X 1 : Poly2F F)).coeff d = 0 := fun d hd => by
      simp only [L_map, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val,
        MvPolynomial.coeff_add, MvPolynomial.coeff_X']
      have hd0 : d = 0 := by
        ext j; fin_cases j <;> dsimp only <;> (unfold wt2 at hd; simp; omega)
      subst hd0
      have h0 : (Finsupp.single (0 : Fin 2) 1) ≠ 0 := by intro h; simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
      have h1 : (Finsupp.single (1 : Fin 2) 1) ≠ 0 := by intro h; simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
      rw [ite_eq_right h0, ite_eq_right h1, add_zero]
    have hpow : ∀ (k w0 : ℕ) (A : Poly2F F), (∀ d, wt2 d < w0 → A.coeff d = 0) →
        ∀ d, wt2 d < k * w0 → (A ^ k).coeff d = 0 := by
      intro k w0 A hA
      induction k with
      | zero => intro d hd; simp at hd
      | succ k ih =>
        intro d hd; rw [pow_succ, MvPolynomial.coeff_mul]
        apply Finset.sum_eq_zero; rintro ⟨d₁, d₂⟩ hmem
        rw [Finset.mem_antidiagonal] at hmem
        have hwt : wt2 d₁ + wt2 d₂ = wt2 d := by rw [← wt2_add, hmem]
        by_cases h1 : wt2 d₁ < k * w0
        · rw [ih d₁ h1, zero_mul]
        · rw [hA d₂ (by rw [Nat.succ_mul] at hd; omega), mul_zero]
    intro d hd
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_two,
      map_mul, map_mul, map_pow, map_pow]
    have hC : L_map (MvPolynomial.C c) = MvPolynomial.C c := by simp [L_map]
    rw [hC, MvPolynomial.coeff_C_mul]
    suffices h0 : (L_map (MvPolynomial.X 0 : Poly2F F) ^ e 0 * L_map (MvPolynomial.X 1 : Poly2F F) ^ e 1).coeff d = 0 by
      rw [h0, mul_zero]
    rw [MvPolynomial.coeff_mul]
    apply Finset.sum_eq_zero; rintro ⟨d₁, d₂⟩ hmem
    rw [Finset.mem_antidiagonal] at hmem
    have hwt : wt2 d₁ + wt2 d₂ = wt2 d := by rw [← wt2_add, hmem]
    have he_wt : wt2 e = e 0 * 3 + e 1 * 1 := by unfold wt2; omega
    by_cases h1 : wt2 d₁ < e 0 * 3
    · rw [hpow (e 0) 3 _ hX0 d₁ h1, zero_mul]
    · rw [hpow (e 1) 1 _ hX1 d₂ (by omega), mul_zero]
  intro d hd
  rw [P.as_sum, map_sum, MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero; intro e he
  have hge : M' ≤ wt2 e := by
    by_contra hlt; exact MvPolynomial.mem_support_iff.mp he (hP e (by omega))
  exact hmono e (P.coeff e) d (by omega)

private lemma truncWt_L_map_truncWt (M' : ℕ) (P : Poly2F F) :
    truncWt M' (L_map (truncWt M' P)) = truncWt M' (L_map P) := by
  apply truncWt_eq_of_sub_ker
  rw [← map_sub]
  exact L_map_wt_ge (truncWt M' P - P) M' fun d hd => by
    rw [MvPolynomial.coeff_sub, coeff_truncWt, if_pos hd, sub_self]

/-- Exact coefficient of `exp2 r e` in `P_{t, c} = w^(t - c) * (1 + w)^c * (w + y)^c` (`c ≤ t`). -/
private lemma coeff_Ptc (t c : ℕ) (hc : c ≤ t) :
    let y : Poly2F F := MvPolynomial.X 0
    let w : Poly2F F := MvPolynomial.X 1
    let P : Poly2F F := w ^ (t - c) * (1 + w) ^ c * (w + y) ^ c
    (∀ r e : ℕ, e + r < t → P.coeff (exp2 r e) = 0) ∧
    (∀ r e : ℕ, t ≤ e + r → P.coeff (exp2 r e) = ((c.choose (e + r - t) * c.choose r : ℕ) : F)) := by
  intro y w P
  have hexp : P = ∑ k ∈ Finset.range (c + 1), ∑ j ∈ Finset.range (c + 1),
      MvPolynomial.monomial (exp2 j (t - j + k)) ((c.choose k * c.choose j : ℕ) : F) := by
    have h1 : (1 + w) ^ c = ∑ k ∈ Finset.range (c + 1), w ^ k * ((c.choose k : ℕ) : Poly2F F) := by
      rw [add_comm, add_pow]; refine Finset.sum_congr rfl fun k _ => by simp
    have h2 : (w + y) ^ c = ∑ j ∈ Finset.range (c + 1), y ^ j * w ^ (c - j) * ((c.choose j : ℕ) : Poly2F F) := by
      rw [add_comm, add_pow]
    have h1' : w ^ (t - c) * (1 + w) ^ c =
        ∑ k ∈ Finset.range (c + 1), w ^ (t - c) * (w ^ k * ((c.choose k : ℕ) : Poly2F F)) := by
      rw [h1, Finset.mul_sum]
    dsimp only [P]; rw [h1', h2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hk hj
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro i; simp), Fin.prod_univ_two,
      exp2_0, exp2_1, Nat.cast_mul, map_mul, map_natCast, map_natCast]
    have hpow : t - c + k + (c - j) = t - j + k := by omega
    calc w ^ (t - c) * (w ^ k * ↑(c.choose k)) * (y ^ j * w ^ (c - j) * ↑(c.choose j))
        = ↑(c.choose k) * ↑(c.choose j) * (y ^ j * (w ^ (t - c) * w ^ k * w ^ (c - j))) := by ring
      _ = ↑(c.choose k) * ↑(c.choose j) * (y ^ j * w ^ (t - j + k)) := by
          rw [← pow_add, ← pow_add, hpow]
  have hcoeff_all (r e : ℕ) : P.coeff (exp2 r e) =
      ∑ k ∈ Finset.range (c + 1), ∑ j ∈ Finset.range (c + 1),
        if exp2 j (t - j + k) = exp2 r e then ((c.choose k * c.choose j : ℕ) : F) else 0 := by
    rw [hexp, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun j _ => MvPolynomial.coeff_monomial _ _ _
  constructor
  · intro r e hlt
    rw [hcoeff_all]; apply Finset.sum_eq_zero; intro k hk
    apply Finset.sum_eq_zero; intro j hj; rw [Finset.mem_range] at hk hj
    rw [if_neg]; intro heq
    have h0 : j = r := by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
    have h1 : t - j + k = e := by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
    omega
  · intro r e hge
    rw [hcoeff_all]
    set d := e + r - t
    by_cases hrc : r ≤ c ∧ d ≤ c
    · rw [Finset.sum_eq_single d]
      · rw [Finset.sum_eq_single r]
        · have heq : exp2 r (t - r + d) = exp2 r e := by ext i; fin_cases i <;> simp <;> omega
          rw [if_pos heq]
        · intro j hj hne; rw [Finset.mem_range] at hj; rw [if_neg]; intro heq
          exact hne (by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq)
        · intro h'; exact (h' (Finset.mem_range.mpr (by omega))).elim
      · intro k hk hne; apply Finset.sum_eq_zero; intro j hj
        rw [Finset.mem_range] at hk hj; rw [if_neg]; intro heq
        have h0 : j = r := by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
        have h1 : t - j + k = e := by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
        exact hne (by omega)
      · intro h'; exact (h' (Finset.mem_range.mpr (by omega))).elim
    · have hzero : ((c.choose d * c.choose r : ℕ) : F) = 0 := by
        rcases not_and_or.mp hrc with hr | hd
        · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hr), mul_zero, Nat.cast_zero]
        · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hd), zero_mul, Nat.cast_zero]
      rw [hzero]; apply Finset.sum_eq_zero; intro k hk
      apply Finset.sum_eq_zero; intro j hj; rw [Finset.mem_range] at hk hj
      rw [if_neg]; intro heq
      have h0 : j = r := by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
      have h1 : t - j + k = e := by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
      exact hrc ⟨by omega, by omega⟩

/-- **Main 2-Variable `D = t + N` Block-Triangular Pascal-Vandermonde Lower Bound (`twoVarBlock_finrank_ge_diagD`):**
Proves `TwoVarBlockLB F pCap twoVarDiagDLB` over ANY field `F` with
`∀ n, 0 < n → n < pCap → (n : F) ≠ 0`! -/
theorem twoVarBlock_finrank_ge_diagD {pCap : ℕ}
    (hp : ∀ n : ℕ, 0 < n → n < pCap → (n : F) ≠ 0) :
    TwoVarBlockLB F pCap twoVarDiagDLB := by
  intro q' g' J' C' m' hpCap
  have hv0 : twoVarVand2LB q' g' J' C' m' ≤ Module.finrank F (twoVarBlockImage F q' g' J' C' m') :=
    twoVarBlock_finrank_ge_vand2 hp q' g' J' C' m' hpCap
  unfold twoVarDiagDLB
  set M' : ℕ := ((m' : ℤ) - g' - (q' : ℤ)).toNat
  dsimp only
  split_ifs with hM0 hideal
  · exact Nat.zero_le _
  · apply max_le hv0
    obtain ⟨hMq, hMgq⟩ := hideal
    have hM_le_pCap : M' ≤ pCap := by
      have : min (q' + 1) M' = M' := min_eq_right (by omega)
      omega
    -- Step 1: Build `ev2Lin : JetPolys3 F →ₗ[F] Poly2F F` exactly as in `QuadModRVand`.
    let ev2 : JetPolys3 F →+* Poly2F F :=
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Polynomial.evalRingHom 1))
        ![MvPolynomial.X 0, 1, -MvPolynomial.X 1, 0]
    let ev2Lin : JetPolys3 F →ₗ[F] Poly2F F :=
      { toFun := ev2
        map_add' := map_add ev2
        map_smul' := fun c P => by
          change ev2 (c • P) = c • ev2 P
          have hsm : c • P = MvPolynomial.C (Polynomial.C c) * P := by rw [Algebra.smul_def]; rfl
          rw [hsm, map_mul]
          have hC : ev2 (MvPolynomial.C (Polynomial.C c)) = MvPolynomial.C c := by simp [ev2]
          rw [hC, Algebra.smul_def, MvPolynomial.algebraMap_eq] }
    have hev2_mono : ∀ (e : Fin 4 →₀ ℕ) (a : ℕ) (c : F),
        ev2Lin (mono3 e a c) =
          if e 3 = 0 then MvPolynomial.monomial (exp2 (e 0) (e 2)) ((-1 : F) ^ (e 2) * c) else 0 := by
      intro e a c; change ev2 (mono3 e a c) = _
      rw [mono3_decomp, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]
      simp only [ev2, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', RingHom.comp_apply,
        Polynomial.coe_evalRingHom, Polynomial.eval_monomial, one_pow, mul_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      split_ifs with he3
      · rw [he3, pow_zero, mul_one, MvPolynomial.monomial_eq,
          Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_two,
          exp2_0, exp2_1, map_mul, map_pow, map_neg, map_one, neg_pow]
        ring
      · simp [zero_pow he3]
    -- Under the order-ideal hypotheses, `ev2Lin (projW 0 (quadTrunc m' Q)) = truncWt M' (ev2Lin Q)`!
    have hev2_truncWt : ∀ Q ∈ blockSubspace (F := F) q' g',
        ev2Lin (projW 0 (quadTrunc m' Q)) = truncWt M' (ev2Lin Q) := by
      intro Q hQ
      have hsum_ev2 : ∀ R : JetPolys3 F, ev2Lin R =
          ∑ ea ∈ supp3 R,
            if ea.1 3 = 0 then MvPolynomial.monomial (exp2 (ea.1 0) (ea.1 2)) ((-1 : F) ^ (ea.1 2) * coeff3 R ea.1 ea.2)
            else 0 := fun R => by
        conv_lhs => rw [jetPolys3_as_sum R, map_sum]
        exact Finset.sum_congr rfl fun ea _ => hev2_mono ea.1 ea.2 _
      ext d
      rw [coeff_truncWt, hsum_ev2, hsum_ev2, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
      have huniq : ∀ R ∈ blockSubspace (F := F) q' g',
          (∑ ea ∈ supp3 R,
            (if ea.1 3 = 0 then MvPolynomial.monomial (exp2 (ea.1 0) (ea.1 2)) ((-1 : F) ^ (ea.1 2) * coeff3 R ea.1 ea.2)
             else 0)).coeff d =
          if d 0 + d 1 ≤ q' ∧ 0 ≤ g' + (q' : ℤ) + (d 1 : ℤ) - (d 0 : ℤ) then
            (-1 : F) ^ (d 1) * coeff3 R (exp4 (d 0) (q' - d 0 - d 1) (d 1) 0)
              (g' + (q' : ℤ) + (d 1 : ℤ) - (d 0 : ℤ)).toNat
          else 0 := by
        intro R hR; rw [MvPolynomial.coeff_sum]; split_ifs with hcond
        · let ea0 := (exp4 (d 0) (q' - d 0 - d 1) (d 1) 0, (g' + (q' : ℤ) + (d 1 : ℤ) - (d 0 : ℤ)).toNat)
          by_cases hs : ea0 ∈ supp3 R
          · rw [Finset.sum_eq_single ea0]
            · have heq : exp2 (ea0.1 0) (ea0.1 2) = d := by ext j; fin_cases j <;> simp [ea0]
              rw [if_pos (by simp [ea0]), MvPolynomial.coeff_monomial, if_pos heq]; simp [ea0]
            · intro ea hea hne; split_ifs with he3
              · rw [MvPolynomial.coeff_monomial, if_neg]; intro heq; apply hne
                have hbg := hR ea.1 ea.2 (mem_supp3_iff.mp hea)
                have h0 : ea.1 0 = d 0 := by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
                have h2 : ea.1 2 = d 1 := by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
                apply Prod.ext
                · ext j; fin_cases j <;> simp [ea0, h0, h2, he3]
                  unfold quadGrade at hbg; omega
                · dsimp only [ea0]; unfold quadGrade quadBlockG quadJetOrder at hbg; omega
              · simp
            · intro h'; exact (h' hs).elim
          · rw [Finset.sum_eq_zero]
            · have hc0 : coeff3 R ea0.1 ea0.2 = 0 := by by_contra h; exact hs (mem_supp3_iff.mpr h)
              change 0 = (-1 : F) ^ (d 1) * coeff3 R ea0.1 ea0.2; rw [hc0, mul_zero]
            · intro ea hea; split_ifs with he3
              · rw [MvPolynomial.coeff_monomial, if_neg]; intro heq; apply hs
                have hbg := hR ea.1 ea.2 (mem_supp3_iff.mp hea)
                have h0 : ea.1 0 = d 0 := by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
                have h2 : ea.1 2 = d 1 := by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
                have heq_ea : ea = ea0 := by
                  apply Prod.ext
                  · ext j; fin_cases j <;> simp [ea0, h0, h2, he3]
                    unfold quadGrade at hbg; omega
                  · dsimp only [ea0]; unfold quadGrade quadBlockG quadJetOrder at hbg; omega
                rwa [← heq_ea]
              · simp
        · apply Finset.sum_eq_zero; intro ea hea; split_ifs with he3
          · rw [MvPolynomial.coeff_monomial, if_neg]; intro heq; apply hcond
            have hbg := hR ea.1 ea.2 (mem_supp3_iff.mp hea)
            have h0 : ea.1 0 = d 0 := by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
            have h2 : ea.1 2 = d 1 := by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
            unfold quadGrade quadBlockG quadJetOrder at hbg; omega
          · simp
      have hproj_blk : projW 0 (quadTrunc m' Q) ∈ blockSubspace (F := F) q' g' := by
        intro e a hnz; rw [coeff3_projW] at hnz; split_ifs at hnz with he3
        · rw [coeff3_quadTrunc] at hnz; split_ifs at hnz with hlt
          · have hbg := hQ _ _ hnz
            have he_eq : exp4 (e 0) (e 1) (e 2) 0 = e := by ext j; fin_cases j <;> simp [he3]
            rwa [he_eq] at hbg
          · exact (hnz rfl).elim
        · exact (hnz rfl).elim
      have hL := huniq _ hproj_blk
      have hR := huniq Q hQ
      rw [MvPolynomial.coeff_sum] at hL hR; rw [hL, hR]
      by_cases hwt : wt2 d < M'
      · have hcond : d 0 + d 1 ≤ q' ∧ 0 ≤ g' + (q' : ℤ) + (d 1 : ℤ) - (d 0 : ℤ) := by
          unfold wt2 at hwt; omega
        rw [if_pos hcond, if_pos hcond, if_pos hwt, coeff3_projW, if_pos (by simp), coeff3_quadTrunc]
        have he4 : exp4 (exp4 (d 0) (q' - d 0 - d 1) (d 1) 0 0)
            (exp4 (d 0) (q' - d 0 - d 1) (d 1) 0 1)
            (exp4 (d 0) (q' - d 0 - d 1) (d 1) 0 2) 0 = exp4 (d 0) (q' - d 0 - d 1) (d 1) 0 := by
          ext j; fin_cases j <;> simp
        rw [he4]
        have hcw_lt : contactWeight (exp4 (d 0) (q' - d 0 - d 1) (d 1) 0)
            (g' + (q' : ℤ) + (d 1 : ℤ) - (d 0 : ℤ)).toNat < m' := by
          unfold contactWeight wt2 at *; simp only [exp4_0]; omega
        rw [if_pos hcw_lt]
      · rw [if_neg hwt]
        split_ifs with hcond
        · rw [coeff3_projW, if_pos (by simp), coeff3_quadTrunc]
          have hcw_ge : ¬ (contactWeight (exp4 (exp4 (d 0) (q' - d 0 - d 1) (d 1) 0 0)
              (exp4 (d 0) (q' - d 0 - d 1) (d 1) 0 1)
              (exp4 (d 0) (q' - d 0 - d 1) (d 1) 0 2) 0)
              (g' + (q' : ℤ) + (d 1 : ℤ) - (d 0 : ℤ)).toNat < m') := by
            unfold contactWeight wt2 at *; simp only [exp4_0]; omega
          rw [if_neg hcw_ge, mul_zero]
        · rfl
    -- Step 2: Compose `ev2Lin`, `truncWt M' ∘ L_map`, and `(∑_{j < M'} (-w)^j)^shift` multiplication!
    let shift : ℕ := q' - J'
    let y : Poly2F F := MvPolynomial.X 0
    let w : Poly2F F := MvPolynomial.X 1
    let U_inv : Poly2F F := ∑ j ∈ Finset.range M', (-w) ^ j
    let mulInv : Poly2F F →ₗ[F] Poly2F F :=
      (truncWt M').comp (LinearMap.mulLeft F (U_inv ^ shift))
    let Φ_all : JetPolys3 F →ₗ[F] Poly2F F :=
      mulInv.comp ((truncWt M').comp (L_map.toLinearMap.comp ev2Lin))
    let ImgP : Submodule F (Poly2F F) := Submodule.map Φ_all (twoVarBlockImage F q' g' J' C' m')
    have hfin_twoVar : Module.Finite F (twoVarBlockImage F q' g' J' C' m') := by
      unfold twoVarBlockImage blockImage
      haveI : Module.Finite F (Submodule.span F (((blockColSet q' J' C' 0 q' g').image fun ea =>
          quadTrunc m' (pureQuadShift (mono3 ea.1 ea.2 (1 : F)))) : Set (JetPolys3 F))) :=
        Module.Finite.span_of_finite F (Finset.finite_toSet _)
      exact Module.Finite.map _ (projW 0)
    have hImgP_le : Module.finrank F ImgP ≤ Module.finrank F (twoVarBlockImage F q' g' J' C' m') := by
      let f := Φ_all.domRestrict (twoVarBlockImage F q' g' J' C' m')
      have hr : LinearMap.range f = ImgP := by ext z; simp [f, ImgP, Submodule.mem_map]
      rw [← hr]; exact LinearMap.finrank_range_le f
    -- Check `(1 + w) * U_inv ≡ 1 (mod ker (truncWt M'))` and `mulInv (truncWt M' ((1 + w)^shift * P)) = truncWt M' P`!
    have hinv_one : ∀ d, wt2 d < M' → (U_inv * (1 + w) - 1).coeff d = 0 := by
      have hgeom : U_inv * (1 + w) = 1 - (-w) ^ M' := by
        dsimp only [U_inv]
        have h1 : (∑ j ∈ Finset.range M', (-w) ^ j) * (1 - (-w)) = 1 - (-w) ^ M' := by
          have := geom_sum_mul (-w) M'
          linear_combination -this
        have h2 : (1 : Poly2F F) - (-w) = 1 + w := by ring
        rw [← h2]; exact h1
      intro d hd; rw [hgeom, sub_sub_cancel_left, MvPolynomial.coeff_neg, neg_eq_zero]
      have hpow : (-w) ^ M' = MvPolynomial.monomial (exp2 0 M') ((-1 : F) ^ M') := by
        rw [neg_pow, MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp),
          Fin.prod_univ_two, exp2_0, exp2_1, pow_zero, one_mul, map_pow, map_neg, map_one]
      rw [hpow, MvPolynomial.coeff_monomial, if_neg]
      intro heq; subst heq; unfold wt2 at hd; simp at hd
    have hcancel_shift : ∀ (n : ℕ) (P : Poly2F F),
        truncWt M' (U_inv ^ n * ((1 + w) ^ n * P)) = truncWt M' P := by
      intro n
      induction n with
      | zero => intro P; simp
      | succ n ih =>
        intro P
        have hmul : U_inv ^ (n + 1) * ((1 + w) ^ (n + 1) * P) =
            U_inv ^ n * ((1 + w) ^ n * ((U_inv * (1 + w)) * P)) := by ring
        rw [hmul, ih]
        apply truncWt_eq_of_sub_ker
        have hsub : U_inv * (1 + w) * P - P = (U_inv * (1 + w) - 1) * P := by ring
        rw [hsub]; exact wt2_zero_mul_left hinv_one
    -- Show `truncWt M' (U_inv^shift * ((1 + w)^(q' - b - c) * (w + y)^c)) ∈ ImgP`!
    have hcol_in_ImgP : ∀ (c b : ℕ), c ≤ min C' (min q' (J' / 2)) →
        (-g' - 2 * (c : ℤ)).toNat ≤ b → b ≤ min (q' - c) (J' - 2 * c) →
        truncWt M' (U_inv ^ shift * ((1 + w) ^ (q' - b - c) * (w + y) ^ c)) ∈ ImgP := by
      intro c b hc hlo hhi
      let e := exp4 (q' - b - c) b c 0
      let aX := (g' + (b : ℤ) + 2 * (c : ℤ)).toNat
      have hbox : QuadBox q' J' C' 0 e := by unfold QuadBox quadGrade quadJetOrder; simp [e]; omega
      have hq : quadGrade e = q' := by unfold quadGrade; simp [e]; omega
      have hg : quadBlockG e aX = g' := by dsimp only [aX]; unfold quadBlockG quadJetOrder; simp [e]; omega
      have hmem_blk : quadTrunc m' (pureQuadShift (mono3 e aX (1 : F))) ∈ blockImage m' q' J' C' 0 q' g' :=
        Submodule.subset_span (Finset.mem_image.mpr ⟨(e, aX), mem_blockColSet hbox hq hg, rfl⟩)
      have hmem_tv : projW 0 (quadTrunc m' (pureQuadShift (mono3 e aX (1 : F)))) ∈ twoVarBlockImage F q' g' J' C' m' :=
        ⟨_, hmem_blk, rfl⟩
      have hmem_img : (-1 : F) ^ c • Φ_all (projW 0 (quadTrunc m' (pureQuadShift (mono3 e aX (1 : F))))) ∈ ImgP :=
        Submodule.smul_mem _ _ ⟨_, hmem_tv, rfl⟩
      have hev_pq : ev2Lin (pureQuadShift (mono3 e aX (1 : F))) =
          (-1 : F) ^ c • ((1 + MvPolynomial.X 0 + MvPolynomial.X 1) ^ (q' - b - c) * (MvPolynomial.X 1) ^ c) := by
        change ev2 (pureQuadShift (mono3 e aX (1 : F))) = _
        have hpq : pureQuadShift (mono3 e aX (1 : F)) =
            MvPolynomial.C (Polynomial.monomial aX (1 : F)) *
              (MvPolynomial.X 0 + MvPolynomial.C Polynomial.X * MvPolynomial.X 1 -
                MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 2 + MvPolynomial.C (Polynomial.X ^ 3) * MvPolynomial.X 3) ^ e 0 *
              (MvPolynomial.X 1 : JetPolys3 F) ^ e 1 * (MvPolynomial.X 2 : JetPolys3 F) ^ e 2 *
              (MvPolynomial.X 3 : JetPolys3 F) ^ e 3 := by
          rw [mono3_decomp, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
            pureQuadShift_C, pureQuadShift_X0, pureQuadShift_X1, pureQuadShift_X2, pureQuadShift_X3]
          ring
        rw [hpq, map_mul, map_mul, map_mul, map_mul, map_pow ev2, map_pow ev2, map_pow ev2, map_pow ev2]
        have hC : ev2 (MvPolynomial.C (Polynomial.monomial aX (1 : F))) = 1 := by simp [ev2]
        have hX0 : ev2 (MvPolynomial.X 0 + MvPolynomial.C Polynomial.X * MvPolynomial.X 1 -
            MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 2 + MvPolynomial.C (Polynomial.X ^ 3) * MvPolynomial.X 3) =
            1 + MvPolynomial.X 0 + MvPolynomial.X 1 := by simp [ev2]; ring
        have hX1 : ev2 (MvPolynomial.X 1) = 1 := by simp [ev2]
        have hX2 : ev2 (MvPolynomial.X 2) = -MvPolynomial.X 1 := by simp [ev2]
        have hX3 : ev2 (MvPolynomial.X 3) = 0 := by simp [ev2]
        rw [hC, hX0, hX1, hX2, hX3, one_mul, one_pow, mul_one, show e 3 = 0 by rfl, pow_zero, mul_one,
          show e 0 = q' - b - c by rfl, show e 2 = c by rfl, neg_pow,
          Algebra.smul_def, MvPolynomial.algebraMap_eq, map_pow, map_neg, map_one]
        ring
      have hL_eval : L_map ((1 + MvPolynomial.X 0 + MvPolynomial.X 1) ^ (q' - b - c) * (MvPolynomial.X 1) ^ c) =
          (1 + w) ^ (q' - b - c) * (w + y) ^ c := by
        rw [map_mul, map_pow, map_pow]
        have h1 : L_map (1 + MvPolynomial.X 0 + MvPolynomial.X 1 : Poly2F F) = 1 + w := by
          simp [L_map, w]
        have h2 : L_map (MvPolynomial.X 1 : Poly2F F) = w + y := by
          simp [L_map, y, w]; ring
        rw [h1, h2]
      have hPhi_eq : (-1 : F) ^ c • Φ_all (projW 0 (quadTrunc m' (pureQuadShift (mono3 e aX (1 : F))))) =
          truncWt M' (U_inv ^ shift * ((1 + w) ^ (q' - b - c) * (w + y) ^ c)) := by
        simp only [Φ_all, mulInv, LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply]
        rw [hev2_truncWt _ (by rw [← hq, ← hg]; exact pureQuadShift_mem_block),
          truncWt_L_map_truncWt, hev_pq, map_smul, map_smul, mul_smul_comm, map_smul, smul_smul,
          ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul, truncWt_mul_left, hL_eval]
      rwa [hPhi_eq] at hmem_img
    -- Step 3: For every `t < M'` and every `c ∈ S_c(t)`, `truncWt M' (P_{t, c}) ∈ ImgP`!
    let S_c (t : ℕ) : Finset ℕ :=
      (Finset.range (min C' (min q' (min (J' / 2) t)) + 1)).filter fun (c : ℕ) =>
        let b_lo : ℕ := (-g' - 2 * (c : ℤ)).toNat
        let b_hi : ℕ := min (q' - c) (J' - 2 * c)
        b_lo ≤ b_hi ∧ shift + t ≤ q' - c - b_lo
    let P_tc (t c : ℕ) : Poly2F F := w ^ (t - c) * (1 + w) ^ c * (w + y) ^ c
    have hPtc_in_ImgP : ∀ (t c : ℕ), c ∈ S_c t → truncWt M' (P_tc t c) ∈ ImgP := by
      intro t c hcS
      have hmem := Finset.mem_filter.mp hcS
      have hcr := Finset.mem_range.mp hmem.1
      obtain ⟨hb_le, ht_le⟩ := hmem.2
      have hexp : (1 + w) ^ shift * P_tc t c =
          ∑ j ∈ Finset.range (t - c + 1),
            ((-1 : F) ^ (t - c - j) * ((t - c).choose j : F)) •
              ((1 + w) ^ (shift + c + j) * (w + y) ^ c) := by
        dsimp only [P_tc]
        have hw_sub : w = (1 + w) + (-1 : Poly2F F) := by ring
        have hpow : (1 + w) ^ shift * (w ^ (t - c) * (1 + w) ^ c * (w + y) ^ c) =
            (1 + w) ^ (shift + c) * ((1 + w) + (-1 : Poly2F F)) ^ (t - c) * (w + y) ^ c := by
          rw [← hw_sub, pow_add]; ring
        rw [hpow, add_pow (1 + w) (-1 : Poly2F F), Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, map_pow, map_neg, map_one,
          map_natCast, pow_add (1 + w) (shift + c) j]
        ring
      have hsum_mem : truncWt M' (U_inv ^ shift * ((1 + w) ^ shift * P_tc t c)) ∈ ImgP := by
        rw [hexp, Finset.mul_sum, map_sum]
        apply Submodule.sum_mem; intro j hj; rw [Finset.mem_range] at hj
        rw [mul_smul_comm, map_smul]; apply Submodule.smul_mem
        set b : ℕ := q' - c - (shift + c + j)
        have hb_eq : q' - b - c = shift + c + j := by omega
        rw [← hb_eq]
        exact hcol_in_ImgP c b (by omega) (by omega) (by omega)
      rwa [hcancel_shift shift (P_tc t c)] at hsum_mem
    -- Step 4: Contiguity of `S_c(t)` gives `V_{t, N} = ∑_{j ≤ N} (-1)^(N-j) C(N, j) P_{t, c₀+j} ∈ ImgP`!
    have hSc_contig : ∀ (t : ℕ) (hne : (S_c t).Nonempty) (j : ℕ),
        j < (S_c t).card → (S_c t).min' hne + j ∈ S_c t := by
      intro t hne j hj
      let c_min := (S_c t).min' hne
      let c_max := (S_c t).max' hne
      have hmin_mem := Finset.min'_mem (S_c t) hne
      have hmax_mem := Finset.max'_mem (S_c t) hne
      have hsub_Icc : S_c t ⊆ Finset.Icc c_min c_max := fun x hx =>
        Finset.mem_Icc.mpr ⟨Finset.min'_le _ x hx, Finset.le_max' _ x hx⟩
      have hcard_le : (S_c t).card ≤ c_max + 1 - c_min := by
        simpa [Nat.card_Icc] using Finset.card_le_card hsub_Icc
      have hc_le_max : c_min + j ≤ c_max := by omega
      have h1 := Finset.mem_filter.mp hmin_mem
      have h2 := Finset.mem_filter.mp hmax_mem
      have h2r := Finset.mem_range.mp h2.1
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_, ?_⟩
      · have := h1.2.1; have := h2.2.1; omega
      · have := h1.2.2; have := h2.2.2; omega
    -- Step 5: Pick `T_D ⊆ S_D` of size `min S_D.card (min D (M' - 1 - D) + 1)` and prove linear independence!
    let S_D (D : ℕ) : Finset ℕ := (Finset.range (D + 1)).filter fun t => D - t < (S_c t).card
    have hSD_le_half : ∀ D : ℕ, (S_D D).card ≤ D / 2 + 1 := fun D => by
      have hsub : S_D D ⊆ Finset.Icc ((D + 1) / 2) D := by
        intro t ht
        have htm := Finset.mem_filter.mp ht
        have htr := Finset.mem_range.mp htm.1
        have hK_le : (S_c t).card ≤ t + 1 := by
          calc (S_c t).card ≤ (Finset.range (min C' (min q' (min (J' / 2) t)) + 1)).card :=
                Finset.card_filter_le _ _
            _ = min C' (min q' (min (J' / 2) t)) + 1 := Finset.card_range _
            _ ≤ t + 1 := by omega
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      calc (S_D D).card ≤ (Finset.Icc ((D + 1) / 2) D).card := Finset.card_le_card hsub
        _ = D + 1 - (D + 1) / 2 := Nat.card_Icc _ _
        _ = D / 2 + 1 := by omega
    have hex_TD : ∀ D : Fin M', ∃ T : Finset ℕ, T ⊆ S_D D.1 ∧
        T.card = min (S_D D.1).card (min D.1 (M' - 1 - D.1) + 1) :=
      fun D => Finset.exists_subset_card_eq (min_le_left _ _)
    choose T_D hTD_sub hTD_card using hex_TD
    let baseC (t : ℕ) : ℕ := if hne : (S_c t).Nonempty then (S_c t).min' hne else 0
    let V_vec (t N : ℕ) : Poly2F F :=
      ∑ j ∈ Finset.range (N + 1),
        ((-1 : F) ^ (N - j) * ((N.choose j : ℕ) : F)) • P_tc t (baseC t + j)
    let vec (p : Σ D : Fin M', T_D D) : Poly2F F :=
      truncWt M' (V_vec p.2.1 (p.1.1 - p.2.1))
    have hvec_mem : ∀ p, vec p ∈ ImgP := fun ⟨D, ⟨t, ht⟩⟩ => by
      have htS := Finset.mem_filter.mp (hTD_sub D ht)
      have hne : (S_c t).Nonempty := Finset.card_pos.mp (by omega)
      dsimp only [vec, V_vec]; rw [map_sum]
      apply Submodule.sum_mem; intro j hj; rw [Finset.mem_range] at hj
      rw [map_smul]; apply Submodule.smul_mem
      have hbc : baseC t = (S_c t).min' hne := dif_pos hne
      rw [hbc]
      exact hPtc_in_ImgP t _ (hSc_contig t hne j (by omega))
    -- Exact coefficient formula for `V_vec t N` at `exp2 r e` whenever `e + 2 * r ≤ t + N`!
    have hcoeff_V : ∀ (t N r e : ℕ) (hne : (S_c t).Nonempty),
        N < (S_c t).card → e + 2 * r ≤ t + N →
        (V_vec t N).coeff (exp2 r e) =
          if e + 2 * r = t + N then ((N.choose r : ℕ) : F) else 0 := by
      intro t N r e hne hN hle
      have hbc : baseC t = (S_c t).min' hne := dif_pos hne
      dsimp only [V_vec]; rw [MvPolynomial.coeff_sum]
      by_cases hlt_t : e + r < t
      · have h0 : ∑ j ∈ Finset.range (N + 1),
            (((-1 : F) ^ (N - j) * ((N.choose j : ℕ) : F)) • P_tc t (baseC t + j)).coeff (exp2 r e) = 0 := by
          apply Finset.sum_eq_zero; intro j hj; rw [Finset.mem_range] at hj
          rw [MvPolynomial.coeff_smul, smul_eq_mul]
          have hcmem : baseC t + j ∈ S_c t := hbc ▸ hSc_contig t hne j (by omega)
          have hcle : baseC t + j ≤ t := by
            have := Finset.mem_range.mp (Finset.mem_filter.mp hcmem).1; omega
          rw [(coeff_Ptc t (baseC t + j) hcle).1 r e hlt_t, mul_zero]
        rw [h0]
        split_ifs with heq
        · have hrN : N < r := by omega
          rw [Nat.choose_eq_zero_of_lt hrN, Nat.cast_zero]
        · rfl
      · set d : ℕ := e + r - t
        have hdr_le : d + r ≤ N := by omega
        have hsum_cast :
            (∑ j ∈ Finset.range (N + 1),
              (((-1 : F) ^ (N - j) * ((N.choose j : ℕ) : F)) • P_tc t (baseC t + j)).coeff (exp2 r e)) =
            ((fDiff N (fun x => ((x.choose d * x.choose r : ℕ) : ℤ)) (baseC t) : ℤ) : F) := by
          rw [fDiff_eq_sum, Int.cast_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_range] at hj
          have hcmem : baseC t + j ∈ S_c t := hbc ▸ hSc_contig t hne j (by omega)
          have hcle : baseC t + j ≤ t := by
            have := Finset.mem_range.mp (Finset.mem_filter.mp hcmem).1; omega
          rw [MvPolynomial.coeff_smul, smul_eq_mul, (coeff_Ptc t (baseC t + j) hcle).2 r e (by omega)]
          push_cast; rfl
        rw [hsum_cast, fDiff_choose_mul_choose N d r (baseC t) hdr_le]
        by_cases heq : e + 2 * r = t + N
        · have heq' : d + r = N := by omega
          rw [if_pos heq, if_pos heq']; simp
        · have hne' : ¬ (d + r = N) := by omega
          rw [if_neg heq, if_neg hne']; simp
    -- Step 6: Prove `LinearIndependent F vec` by minimal `D₀` + `choose_cols_li`!
    have hvec_li : LinearIndependent F vec := by
      rw [Fintype.linearIndependent_iff]; intro α hα
      by_contra hnot; push Not at hnot; obtain ⟨p0, hp0⟩ := hnot
      let badD : Finset (Fin M') := Finset.univ.filter fun D => ∃ t : T_D D, α ⟨D, t⟩ ≠ 0
      have hbad_ne : badD.Nonempty := ⟨p0.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p0.2, hp0⟩⟩⟩
      let D0 : Fin M' := badD.min' hbad_ne
      obtain ⟨t0, ht0_ne⟩ := (Finset.mem_filter.mp (Finset.min'_mem badD hbad_ne)).2
      let k := (T_D D0).card
      have hk_eq : k = min (S_D D0.1).card (min D0.1 (M' - 1 - D0.1) + 1) := hTD_card D0
      have hk_le_half : k ≤ D0.1 / 2 + 1 := (hk_eq ▸ min_le_left _ _).trans (hSD_le_half D0.1)
      have hk_le_M : k ≤ M' - 1 - D0.1 + 1 := (hk_eq ▸ min_le_right _ _).trans (by omega)
      have hk_le_pCap : k ≤ pCap := by omega
      let eTD : Fin k ≃ T_D D0 := (Fintype.equivFinOfCardEq (by simp [k])).symm
      let xCol : Fin k → ℕ := fun i => D0.1 - (eTD i).1
      have hx_inj : Function.Injective xCol := fun i₁ i₂ h => by
        apply eTD.injective; apply Subtype.ext
        have h1 := (Finset.mem_range.mp (Finset.mem_filter.mp (hTD_sub D0 (eTD i₁).2)).1)
        have h2 := (Finset.mem_range.mp (Finset.mem_filter.mp (hTD_sub D0 (eTD i₂).2)).1)
        dsimp only [xCol] at h; omega
      have hx_lt : ∀ i : Fin k, xCol i < pCap := fun i => by dsimp only [xCol]; omega
      have hli_blk := choose_cols_li (F := F) hp hk_le_pCap xCol hx_inj hx_lt
      have hlin_zero : ∑ i : Fin k, α ⟨D0, eTD i⟩ • (fun r : Fin k => ((xCol i).choose r.1 : F)) = 0 := by
        ext r
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        have hcoeff0 : (∑ p : Σ D : Fin M', T_D D, α p • vec p).coeff (exp2 r.1 (D0.1 - 2 * r.1)) = 0 := by
          simp [hα]
        rw [MvPolynomial.coeff_sum, Fintype.sum_sigma] at hcoeff0
        have h2r_le : 2 * r.1 ≤ D0.1 := by have := r.2; omega
        have hwt_lt : wt2 (exp2 r.1 (D0.1 - 2 * r.1)) < M' := by
          unfold wt2; simp; have := r.2; omega
        have hD_term : ∀ D : Fin M',
            (∑ t : T_D D, (α ⟨D, t⟩ • vec ⟨D, t⟩).coeff (exp2 r.1 (D0.1 - 2 * r.1))) =
            if D = D0 then ∑ i : Fin k, α ⟨D0, eTD i⟩ * ((xCol i).choose r.1 : F) else 0 := by
          intro D
          by_cases hD0 : D = D0
          · subst hD0; rw [ite_eq_left rfl]
            rw [← eTD.sum_comp fun t : T_D D0 => (α ⟨D0, t⟩ • vec ⟨D0, t⟩).coeff (exp2 r.1 (D0.1 - 2 * r.1))]
            refine Finset.sum_congr rfl fun i _ => ?_
            have htS := Finset.mem_filter.mp (hTD_sub D0 (eTD i).2)
            have htr := Finset.mem_range.mp htS.1
            have hne : (S_c (eTD i).1).Nonempty := Finset.card_pos.mp (by omega)
            rw [MvPolynomial.coeff_smul, smul_eq_mul]
            dsimp only [vec]; rw [coeff_truncWt, ite_eq_left hwt_lt]
            rw [hcoeff_V (eTD i).1 (D0.1 - (eTD i).1) r.1 (D0.1 - 2 * r.1) hne htS.2 (by omega),
              ite_eq_left (by omega)]
          · rw [ite_eq_right hD0]; apply Finset.sum_eq_zero; intro t _
            by_cases hlt : D < D0
            · have hα0 : α ⟨D, t⟩ = 0 := by
                by_contra hne
                have hmem : D ∈ badD := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨t, hne⟩⟩
                exact not_le_of_gt hlt (Finset.min'_le badD D hmem)
              simp [hα0]
            · have hgt : D0.1 < D.1 := by
                rcases lt_or_gt_of_ne (fun h => hD0 (Fin.ext h)) with h | h
                · exact (hlt h).elim
                · exact h
              have htS := Finset.mem_filter.mp (hTD_sub D t.2)
              have htr := Finset.mem_range.mp htS.1
              have hne : (S_c t.1).Nonempty := Finset.card_pos.mp (by omega)
              rw [MvPolynomial.coeff_smul, smul_eq_mul]
              dsimp only [vec]; rw [coeff_truncWt, ite_eq_left hwt_lt]
              rw [hcoeff_V t.1 (D.1 - t.1) r.1 (D0.1 - 2 * r.1) hne htS.2 (by omega),
                ite_eq_right (by omega), mul_zero]
        simp_rw [hD_term] at hcoeff0
        simpa using hcoeff0
      have hall0 := Fintype.linearIndependent_iff.mp hli_blk (fun i => α ⟨D0, eTD i⟩) hlin_zero
      have := hall0 (eTD.symm t0)
      rw [Equiv.apply_symm_apply] at this
      exact ht0_ne this
    -- Step 7: Card of index set equals `twoVarDiagDIdealLB q' g' J' C' M'`!
    have hcard_eq : Fintype.card (Σ D : Fin M', T_D D) = twoVarDiagDIdealLB q' g' J' C' M' := by
      rw [Fintype.card_sigma]
      simp_rw [Fintype.card_coe, hTD_card]
      exact Fin.sum_univ_eq_sum_range (fun D => min (S_D D).card (min D (M' - 1 - D) + 1)) M'
    have hfin_ImgP : Module.Finite F ImgP := Module.Finite.map _ Φ_all
    let vecSub : (Σ D : Fin M', T_D D) → ImgP := fun p => ⟨vec p, hvec_mem p⟩
    have hcomp : (Submodule.subtype ImgP) ∘ vecSub = vec := rfl
    have hli_sub : LinearIndependent F vecSub :=
      LinearIndependent.of_comp (Submodule.subtype ImgP) (hcomp.symm ▸ hvec_li)
    calc twoVarDiagDIdealLB q' g' J' C' M'
        = Fintype.card (Σ D : Fin M', T_D D) := hcard_eq.symm
      _ ≤ Module.finrank F ImgP := hli_sub.fintype_card_le_finrank
      _ ≤ Module.finrank F (twoVarBlockImage F q' g' J' C' m') := hImgP_le
  · exact hv0

/-- Instant `TwoVarBlockLB K1_14.L K1.p twoVarDiagDLB` instance over `K1_14.L`. -/
theorem twoVarBlockLB_diagD_L : TwoVarBlockLB K1_14.L K1.p twoVarDiagDLB := by
  have : CharP K1_14.L K1.p := charP_of_injective_ringHom (algebraMap K1.K K1_14.L).injective K1.p
  exact twoVarBlock_finrank_ge_diagD fun n hn0 hnp hcast => by
    have hdvd : K1.p ∣ n := (CharP.cast_eq_zero_iff K1_14.L K1.p n).mp hcast
    exact (not_le_of_gt hnp) (Nat.le_of_dvd hn0 hdvd)

end MainProof

end Koala7065.QuadModRDiag

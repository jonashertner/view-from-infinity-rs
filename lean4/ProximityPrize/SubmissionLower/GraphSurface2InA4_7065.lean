import ProximityPrize.SubmissionLower.Bezout5Cap7065
import ProximityPrize.SubmissionLower.GraphSurface7044
import ProximityPrize.SubmissionLower.ProofRectRoofShape7054

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

/-!
# Order-3 Graph Surface Counting on Complete Intersections `V(R, S')` in `A^4` and `Roof2` (`GraphSurface2InA4_7065.lean`)

Phase B Vanguard Crown Jewel (Risk #1) for KoalaBear Order-3 (`70.65 -> 70.75 -> 71.00`):

1. **Order-3 Differential Algebra & Graph Field (`D3`, `sep3`, `jacEW`, `flow3`, `W3`, `raised3`, `num3`, `Box5`):**
   - Lifts `GraphField7044` / `GraphCap7044` from `A^3` (`Poly4`, `G = p'''`) to `A^4` (`Poly5s`, `G5 = p^{(4)}`),
     with `Box5` weights `(b=1, j=4, a=1)` for `G5`, exact `rel3 R = sep3 R * G5 + D3 R`,
     `lift_eq3` (`rel3 R | num3 R (j + 1) - sep3 R ^ (j + 1) * raised3 R j`), and exact 5-cap budget
     `I5 (P, 0) (Q, 0) (tilt5 P) (high5 P) (scaleClass5 k (high5 P)) = k * (3 * MV4 P Q P P + 2 * MV4 P Q ray5 P)`.
2. **Complete Intersection Graph Lift, Prime Projection & `2 x 2` Jacobian Minor Separant (`jacEW`):**
   - Lifts any `dim = 2` prime `A` of `staticCI5 R S' = <R, S', X 4>` with `sep3 R_A ∉ A` to `active5 A R_A`
     in `Poly5s`, proves `jacEW R S' ∉ A` implies `K(A) / BaseField(Y, Z)` is finite separable of degree 2
     and forces `flow3 R_A S' ∈ A -> ∀ f ∈ A, flow3 R_A f ∈ A`.
3. **Parametric `dim <= 1`, `W`-Cylinder & Char-`p` Invariant Trajectory Bounds (`70.65 / 70.75 / 71.00`):**
   - Parametric in `(h_cap, T)` with `n7000 + 2 * k < 3 * T`, bounding all singular, separant, `W`-cylinder,
     and flow-invariant `dim <= 1` and `dim = 2` loci by `O(k) * MV4(...)` via 1 cut.
4. **Master 2-Cut Complete Intersection Theorem (`graph_surface2_in_A4_bound`):**
   - Proves `|Gamma_{R, S'}| <= O(k) * (...) + (k + 1) * k * (3 * MV4 P Q P P + 2 * MV4 P Q ray5 P)`
     (ZERO `k^3`!) on `V(R, S')` in `A^4`, plus the 4-simplex companion bound (`I5Simplex`).
5. **`Roof2` Convexity Ladder (`deg_W = 0` and `deg_W >= 1`):**
   - Wires `deg_W = 0` directly to `Koala7054.Roof` and proves exact `C = 1` AM-GM on `0 <= w <= d`,
     universal `C = 9/5` and tight Order-3 `C = 4/3` all-regime bounds for `deg_W >= 1`,
     wired directly into `Koala7054.Roof.Ladder` / `Ladder.find` for the `1 / (r + 1)^3` multiplicity ladder.
-/

namespace Koala7065.GraphSurface2InA4

noncomputable section

open Polynomial MvPolynomial Finset
open K1 (I K node)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData MarkResidues nodeL)
open K1_13_6 (GeoField)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7000.StaticDiff (n7000 b7000 natCast_ne_zero_baseField two_ne_zero_baseField
  factorial_ne_zero_baseField dX dX_algebraMap dX_zero dX_one dX_C dX_add dX_mul dX_neg dX_sub dX_pow
  poly_taylor_eval incidence_bound two_mul_hasse2)
open Koala7000.StaticSurface (localization_away_surjective finrank_localization_le
  exists_scalar_making_unit affineDegree_le_linear_cut_of_nzd mccoy_nzd_LX exists_t2_nzd_Lt
  one_le_affineDegree_of_natDegree_le_one coeffPoint)
open Koala7065.QuadJetBase
open Koala7065.Bezout5Cap
open scoped Polynomial BigOperators Pointwise Classical

noncomputable local instance : Field BaseField := inferInstance
noncomputable local instance : CommRing Poly5s := inferInstance
noncomputable local instance : CommRing (MvPolynomial (Fin 3) BaseField) := inferInstance

/-! ### Section 1: Order-3 Differential Algebra, `jacEW`, Graph Field `W3`, and `Box5` Caps -/

/-- Coefficient-wise `d/dX` derivation on `Poly5s = BaseField[Y, Z, E, W, G]`. -/
def pderivX5 (f : Poly5s) : Poly5s :=
  ∑ m ∈ f.support, MvPolynomial.monomial m (dX (f.coeff m))

lemma coeff_pderivX5 (f : Poly5s) (m : Fin 5 →₀ ℕ) :
    (pderivX5 f).coeff m = dX (f.coeff m) := by
  unfold pderivX5
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp hm, dX_zero]

lemma support_pderivX5_subset (f : Poly5s) : (pderivX5 f).support ⊆ f.support := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, coeff_pderivX5] at hm
  exact MvPolynomial.mem_support_iff.mpr fun h => hm (by rw [h, dX_zero])

lemma pderivX5_zero : pderivX5 0 = 0 := by
  ext m; rw [coeff_pderivX5, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, dX_zero]

lemma pderivX5_C (c : BaseField) : pderivX5 (MvPolynomial.C c) = MvPolynomial.C (dX c) := by
  ext m
  rw [coeff_pderivX5, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
  split_ifs <;> simp [dX_zero]

lemma pderivX5_X (i : Fin 5) : pderivX5 (MvPolynomial.X i) = 0 := by
  ext m
  rw [coeff_pderivX5, MvPolynomial.coeff_X, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  split_ifs <;> simp [dX_zero, dX_one]

lemma pderivX5_add (f g : Poly5s) : pderivX5 (f + g) = pderivX5 f + pderivX5 g := by
  ext m
  rw [coeff_pderivX5, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, dX_add,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_pderivX5, coeff_pderivX5]

lemma pderivX5_neg (f : Poly5s) : pderivX5 (-f) = -pderivX5 f := by
  ext m; rw [coeff_pderivX5, MvPolynomial.coeff_neg, MvPolynomial.coeff_neg, coeff_pderivX5, dX_neg]

lemma pderivX5_sub (f g : Poly5s) : pderivX5 (f - g) = pderivX5 f - pderivX5 g := by
  rw [sub_eq_add_neg, pderivX5_add, pderivX5_neg, ← sub_eq_add_neg]

lemma pderivX5_mul (f g : Poly5s) : pderivX5 (f * g) = pderivX5 f * g + f * pderivX5 g := by
  ext m
  rw [coeff_pderivX5, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul,
    ← Finset.sum_add_distrib]
  have hd : ∀ (s : Finset ((Fin 5 →₀ ℕ) × (Fin 5 →₀ ℕ))) (h : (Fin 5 →₀ ℕ) × (Fin 5 →₀ ℕ) → BaseField),
      dX (∑ x ∈ s, h x) = ∑ x ∈ s, dX (h x) := by
    classical
    intro s h; induction s using Finset.induction_on with
    | empty => simp [dX_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dX_add, ih]
  rw [hd]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [dX_mul, coeff_pderivX5, coeff_pderivX5]

lemma isZFree5_pderivX5 {f : Poly5s} (hf : IsZFree5 f) : IsZFree5 (pderivX5 f) :=
  fun m hm => hf m (support_pderivX5_subset f hm)

lemma dX_eval5 (x : Fin 5 → BaseField) (f : Poly5s) :
    dX (MvPolynomial.eval x f) =
      MvPolynomial.eval x (pderivX5 f) +
        ∑ i : Fin 5, dX (x i) * MvPolynomial.eval x (MvPolynomial.pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [pderivX5_C]
  | add p q hp hq =>
    rw [map_add, dX_add, hp, hq, pderivX5_add, map_add]
    simp_rw [map_add, mul_add, Finset.sum_add_distrib]
    ring
  | mul_X p j hp =>
    rw [map_mul, MvPolynomial.eval_X, dX_mul, hp, pderivX5_mul, pderivX5_X, mul_zero, add_zero,
      map_mul, MvPolynomial.eval_X]
    have hsum : ∑ i : Fin 5, dX (x i) * MvPolynomial.eval x (MvPolynomial.pderiv i (p * MvPolynomial.X j)) =
        (∑ i : Fin 5, dX (x i) * MvPolynomial.eval x (MvPolynomial.pderiv i p)) * x j +
          MvPolynomial.eval x p * dX (x j) := by
      have hterm : ∀ i : Fin 5, dX (x i) * MvPolynomial.eval x (MvPolynomial.pderiv i (p * MvPolynomial.X j)) =
          dX (x i) * MvPolynomial.eval x (MvPolynomial.pderiv i p) * x j +
          (if i = j then MvPolynomial.eval x p * dX (x j) else 0) := fun i => by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPolynomial.pderiv_X, map_add, map_mul,
          map_mul, MvPolynomial.eval_X]
        by_cases hij : i = j
        · subst hij; simp only [Pi.single_eq_same, ite_true, map_one, mul_one]; ring
        · simp only [Pi.single_eq_of_ne (Ne.symm hij), hij, ite_false, map_zero, mul_zero, add_zero]; ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq' Finset.univ j,
        ite_eq_left (Finset.mem_univ j)]
    rw [hsum]; ring

/-- Extra 5th coordinate `G5 = X 4` recording the 4th derivative `p^{(4)}` on the graph lift. -/
abbrev G5 : Poly5s := MvPolynomial.X 4

/-- Order-3 total drift excluding the `W`-derivative: `∂_X + Z ∂_Y + 2 E ∂_Z + 3 W ∂_E`. -/
def D3 (f : Poly5s) : Poly5s :=
  pderivX5 f + MvPolynomial.X 1 * MvPolynomial.pderiv 0 f +
    2 * MvPolynomial.X 2 * MvPolynomial.pderiv 1 f +
    3 * MvPolynomial.X 3 * MvPolynomial.pderiv 2 f

/-- Order-3 `W`-separant `(1/6) ∂_W f`. -/
def sep3 (f : Poly5s) : Poly5s :=
  MvPolynomial.C (6 : BaseField)⁻¹ * MvPolynomial.pderiv 3 f

/-- Negative drift `-D3 R`. -/
def B3 (R : Poly5s) : Poly5s := -D3 R

/-- Graph defining relation `sep3 R * G5 - B3 R = sep3 R * G5 + D3 R`. -/
def rel3 (R : Poly5s) : Poly5s := sep3 R * G5 - B3 R

/-- Order-3 cleared flow derivation along `R`: `sep3 R * D3 f - D3 R * sep3 f`. -/
def flow3 (R f : Poly5s) : Poly5s := sep3 R * D3 f - D3 R * sep3 f

/-- The `2 x 2` Jacobian minor `det ∂(R, S') / ∂(E, W)` on `(E = X 2, W = X 3)`. -/
def jacEW (R S' : Poly5s) : Poly5s :=
  MvPolynomial.pderiv 2 R * MvPolynomial.pderiv 3 S' -
    MvPolynomial.pderiv 3 R * MvPolynomial.pderiv 2 S'

/-- Lifted drift `D3 f + G5 * sep3 f`. -/
def drift3 (f : Poly5s) : Poly5s := D3 f + G5 * sep3 f

/-- Lifted graph vector field `W3 R` on `Poly5s`. -/
def W3 (R f : Poly5s) : Poly5s :=
  sep3 R * drift3 f + (drift3 (B3 R) - G5 * drift3 (sep3 R)) * MvPolynomial.pderiv 4 f

/-- Graph-lifted `j`-th derivative numerator (`raised3 R j` evaluates to `sep3 R ^ j * p^{(j+4)}`). -/
def raised3 (R : Poly5s) : ℕ → Poly5s
  | 0 => G5
  | j + 1 => W3 R (raised3 R j) - MvPolynomial.C (j : BaseField) * drift3 (sep3 R) * raised3 R j

/-- Unlifted flow numerator `num3 R m` (`eval = sep3 R ^ (2*m - 1) * p^{(m+3)}` for `m >= 1`). -/
def num3 (R : Poly5s) : ℕ → Poly5s
  | 0 => 0
  | 1 => B3 R
  | m + 2 =>
    sep3 R * flow3 R (num3 R (m + 1)) -
      MvPolynomial.C ((2 * (m + 1) - 1 : ℕ) : BaseField) * num3 R (m + 1) * flow3 R (sep3 R)

lemma sep3_zero : sep3 0 = 0 := by simp [sep3]
lemma sep3_C (c : BaseField) : sep3 (MvPolynomial.C c) = 0 := by simp [sep3]
lemma sep3_add (f g : Poly5s) : sep3 (f + g) = sep3 f + sep3 g := by unfold sep3; rw [map_add]; ring
lemma sep3_neg (f : Poly5s) : sep3 (-f) = -sep3 f := by unfold sep3; rw [map_neg]; ring
lemma sep3_sub (f g : Poly5s) : sep3 (f - g) = sep3 f - sep3 g := by unfold sep3; rw [map_sub]; ring
lemma sep3_mul (f g : Poly5s) : sep3 (f * g) = f * sep3 g + g * sep3 f := by
  unfold sep3; rw [Derivation.leibniz]; simp only [smul_eq_mul]; ring

lemma D3_zero : D3 0 = 0 := by simp [D3, pderivX5_zero]
lemma D3_C (c : BaseField) : D3 (MvPolynomial.C c) = MvPolynomial.C (dX c) := by
  simp [D3, pderivX5_C]
lemma D3_add (f g : Poly5s) : D3 (f + g) = D3 f + D3 g := by
  unfold D3; rw [pderivX5_add, map_add, map_add, map_add]; ring
lemma D3_neg (f : Poly5s) : D3 (-f) = -D3 f := by
  unfold D3; rw [pderivX5_neg, map_neg, map_neg, map_neg]; ring
lemma D3_sub (f g : Poly5s) : D3 (f - g) = D3 f - D3 g := by
  rw [sub_eq_add_neg, D3_add, D3_neg, ← sub_eq_add_neg]
lemma D3_mul (f g : Poly5s) : D3 (f * g) = f * D3 g + g * D3 f := by
  unfold D3
  rw [pderivX5_mul, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz]
  simp only [smul_eq_mul]; ring

lemma flow3_zero (R : Poly5s) : flow3 R 0 = 0 := by simp [flow3, D3_zero, sep3_zero]
lemma flow3_C (R : Poly5s) (c : BaseField) : flow3 R (MvPolynomial.C c) = sep3 R * MvPolynomial.C (dX c) := by
  simp [flow3, D3_C, sep3_C]
lemma flow3_add (R f g : Poly5s) : flow3 R (f + g) = flow3 R f + flow3 R g := by
  unfold flow3; rw [D3_add, sep3_add]; ring
lemma flow3_neg (R f : Poly5s) : flow3 R (-f) = -flow3 R f := by
  unfold flow3; rw [D3_neg, sep3_neg]; ring
lemma flow3_sub (R f g : Poly5s) : flow3 R (f - g) = flow3 R f - flow3 R g := by
  unfold flow3; rw [D3_sub, sep3_sub]; ring
lemma flow3_mul (R f g : Poly5s) : flow3 R (f * g) = f * flow3 R g + g * flow3 R f := by
  unfold flow3; rw [D3_mul, sep3_mul]; ring
lemma flow3_self (R : Poly5s) : flow3 R R = 0 := by unfold flow3; ring
lemma flow3_G5 (R : Poly5s) : flow3 R G5 = 0 := by
  unfold flow3 D3 sep3 G5; simp [pderivX5_X, MvPolynomial.pderiv_X]

lemma isZFree5_pderiv {f : Poly5s} (hf : IsZFree5 f) (i : Fin 5) : IsZFree5 (MvPolynomial.pderiv i f) := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  have hmem : m + Finsupp.single i 1 ∈ f.support :=
    MvPolynomial.mem_support_iff.mpr fun h0 => hm (by simp [h0])
  have h4 := hf _ hmem
  simp only [Finsupp.add_apply] at h4
  omega

lemma isZFree5_D3 {f : Poly5s} (hf : IsZFree5 f) : IsZFree5 (D3 f) := by
  unfold D3
  refine isZFree5_add (isZFree5_add (isZFree5_add (isZFree5_pderivX5 hf) ?_) ?_) ?_
  · exact isZFree5_mul (fun m hm => by rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; simp)
      (isZFree5_pderiv hf 0)
  · exact isZFree5_mul (isZFree5_mul (isZFree5_C _) (fun m hm => by rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; simp))
      (isZFree5_pderiv hf 1)
  · exact isZFree5_mul (isZFree5_mul (isZFree5_C _) (fun m hm => by rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; simp))
      (isZFree5_pderiv hf 2)

lemma isZFree5_sep3 {f : Poly5s} (hf : IsZFree5 f) : IsZFree5 (sep3 f) :=
  isZFree5_mul (isZFree5_C _) (isZFree5_pderiv hf 3)

lemma isZFree5_B3 {R : Poly5s} (hR : IsZFree5 R) : IsZFree5 (B3 R) :=
  isZFree5_neg (isZFree5_D3 hR)

lemma isZFree5_flow3 {R f : Poly5s} (hR : IsZFree5 R) (hf : IsZFree5 f) : IsZFree5 (flow3 R f) :=
  isZFree5_sub (isZFree5_mul (isZFree5_sep3 hR) (isZFree5_D3 hf))
    (isZFree5_mul (isZFree5_D3 hR) (isZFree5_sep3 hf))

lemma isZFree5_jacEW {R S' : Poly5s} (hR : IsZFree5 R) (hS : IsZFree5 S') : IsZFree5 (jacEW R S') :=
  isZFree5_sub (isZFree5_mul (isZFree5_pderiv hR 2) (isZFree5_pderiv hS 3))
    (isZFree5_mul (isZFree5_pderiv hR 3) (isZFree5_pderiv hS 2))

lemma isZFree5_num3 {R : Poly5s} (hR : IsZFree5 R) : ∀ m, IsZFree5 (num3 R m)
  | 0 => isZFree5_zero
  | 1 => isZFree5_B3 hR
  | m + 2 =>
    isZFree5_sub
      (isZFree5_mul (isZFree5_sep3 hR) (isZFree5_flow3 hR (isZFree5_num3 hR (m + 1))))
      (isZFree5_mul (isZFree5_mul (isZFree5_C _) (isZFree5_num3 hR (m + 1)))
        (isZFree5_flow3 hR (isZFree5_sep3 hR)))

lemma pd4_zero {f : Poly5s} (hf : IsZFree5 f) : MvPolynomial.pderiv 4 f = 0 := by
  apply MvPolynomial.pderiv_eq_zero_of_degreeOf_eq_zero
  rw [MvPolynomial.degreeOf_eq_sup]
  exact Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => (hf m hm).le)

lemma W3_add (R f g : Poly5s) : W3 R (f + g) = W3 R f + W3 R g := by
  unfold W3 drift3; rw [D3_add, sep3_add, map_add]; ring

lemma W3_mul (R f g : Poly5s) : W3 R (f * g) = f * W3 R g + g * W3 R f := by
  unfold W3 drift3; rw [D3_mul, sep3_mul, Derivation.leibniz]; simp only [smul_eq_mul]; ring

lemma W3_zero (R : Poly5s) : W3 R 0 = 0 := by simpa using (W3_add R 0 0).symm

lemma W3_sub (R f g : Poly5s) : W3 R (f - g) = W3 R f - W3 R g := by
  rw [eq_sub_iff_add_eq, ← W3_add, sub_add_cancel]

lemma W3_pow (R f : Poly5s) (j : ℕ) :
    W3 R (f ^ (j + 1)) = MvPolynomial.C ((j + 1 : ℕ) : BaseField) * f ^ j * W3 R f := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ f (j + 1), W3_mul, ih, pow_succ]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]; ring

lemma W3_free (R : Poly5s) {f : Poly5s} (hf : IsZFree5 f) : W3 R f = sep3 R * drift3 f := by
  rw [W3, pd4_zero hf, mul_zero, add_zero]

lemma W3_old (R : Poly5s) {f : Poly5s} (hf : IsZFree5 f) :
    W3 R f = flow3 R f + rel3 R * sep3 f := by
  rw [W3_free R hf]; unfold drift3 flow3 rel3 B3; ring

lemma W3_G5 (R : Poly5s) : W3 R G5 = drift3 (B3 R) - G5 * drift3 (sep3 R) := by
  have h : drift3 G5 = 0 := by simp [drift3, D3, G5, sep3, pderivX5_X, MvPolynomial.pderiv_X]
  rw [W3, h, mul_zero, zero_add]; simp [G5]

lemma W3_rel3 {R : Poly5s} (hR : IsZFree5 R) : W3 R (rel3 R) = 0 := by
  rw [rel3, W3_sub, W3_mul, W3_G5, W3_free R (isZFree5_sep3 hR), W3_free R (isZFree5_B3 hR)]; ring

lemma W3_preserve {R f : Poly5s} (hR : IsZFree5 R) (h : rel3 R ∣ f) : rel3 R ∣ W3 R f := by
  obtain ⟨q, rfl⟩ := h
  rw [W3_mul, W3_rel3 hR, mul_zero, add_zero]
  exact dvd_mul_right _ _

lemma W3_base {R : Poly5s} (hR : IsZFree5 R) : W3 R R = sep3 R * rel3 R := by
  rw [W3_old R hR, flow3_self, zero_add, mul_comm]

lemma W3_raised3 (R : Poly5s) (j : ℕ) :
    W3 R (raised3 R j) = raised3 R (j + 1) + MvPolynomial.C (j : BaseField) * drift3 (sep3 R) * raised3 R j := by
  rw [raised3, sub_add_cancel]

lemma lift_eq3 {R : Poly5s} (hR : IsZFree5 R) (j : ℕ) :
    rel3 R ∣ num3 R (j + 1) - sep3 R ^ (j + 1) * raised3 R j := by
  induction j with
  | zero =>
    rw [raised3, pow_one]
    exact ⟨-1, by unfold num3 rel3; ring⟩
  | succ j ih =>
    let Idl := Ideal.span ({rel3 R} : Set Poly5s)
    let π := Ideal.Quotient.mk Idl
    have he : ∀ f g : Poly5s, π f = π g ↔ rel3 R ∣ f - g := fun f g =>
      (Ideal.Quotient.eq (I := Idl)).trans Ideal.mem_span_singleton
    have er : π (rel3 R) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    have hflow : ∀ f : Poly5s, IsZFree5 f → π (flow3 R f) = π (W3 R f) := fun f hf => by
      rw [W3_old R hf, map_add, map_mul, er, zero_mul, add_zero]
    have hnum := (he _ _).mpr ih
    have hw := W3_preserve hR ih
    rw [W3_sub] at hw
    have hw' := (he _ _).mpr hw
    have hs : IsZFree5 (sep3 R) := isZFree5_sep3 hR
    rw [W3_mul, W3_pow, W3_free R hs] at hw'
    refine (he _ _).mp ?_
    change π (num3 R (j + 2)) = π (sep3 R ^ (j + 1 + 1) * raised3 R (j + 1))
    rw [num3, raised3]
    simp only [map_mul, map_sub]
    rw [hflow _ (isZFree5_num3 hR (j + 1)), hflow _ hs, W3_free R hs, hw', hnum]
    have hm : 2 * (j + 1) - 1 = (j + 1) + j := by omega
    rw [hm]
    simp only [map_add, map_mul, map_pow, Nat.cast_add, Nat.cast_one, map_one, pow_succ]
    ring

lemma lift_mod3 {R : Poly5s} (hR : IsZFree5 R) {Crv : Ideal Poly5s} (hc : rel3 R ∈ Crv) (j : ℕ) :
    num3 R (j + 1) - sep3 R ^ (j + 1) * raised3 R j ∈ Crv :=
  Ideal.mem_of_dvd Crv (lift_eq3 hR j) hc

/-! #### Order-3 Jet Evaluations on `jump5` and `polyJetPoint5` -/

/-- Lifted jet point `jump5 p = (p, p', hasse2 p, hasse3 p, p^{(4)})` in `Fin 5 → BaseField`. -/
def jump5 (p : Polynomial L) : Fin 5 → BaseField :=
  let ι := algebraMap (Polynomial L) BaseField
  ![ι p, ι p.derivative, ι (hasse2 p), ι (hasse3 p), ι (Polynomial.derivative^[4] p)]

/-- Family evaluation point along the lifted graph `jump5`. -/
def along5 {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A M Γ) (γ : K) : Fin 5 → BaseField :=
  jump5 (liftPoly (F.scalar γ))

lemma along5_injOn {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A M Γ) : Set.InjOn (along5 M F) (Γ : Set K) := by
  intro γ1 h1 γ2 h2 heq
  have h0 := congrFun heq 0
  simp only [along5, jump5, Matrix.cons_val_zero] at h0
  have hp : liftPoly (F.scalar γ1) = liftPoly (F.scalar γ2) :=
    IsFractionRing.injective (Polynomial L) BaseField h0
  have hs : F.scalar γ1 = F.scalar γ2 :=
    Polynomial.map_injective (algebraMap K L) (RingHom.injective _) hp
  exact F.distinct h1 h2 hs

lemma old_eval5 {p : Polynomial L} {f : Poly5s} (hf : IsZFree5 f) :
    MvPolynomial.eval (jump5 p) f = MvPolynomial.eval (polyJetPoint5 p) f := by
  rw [← f.support_sum_monomial_coeff, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [MvPolynomial.monomial_eq, map_mul, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_C,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
    Fin.prod_univ_five, hf m hm, pow_zero, mul_one]
  simp [jump5, polyJetPoint5]

lemma dX_polyJetPoint5_0 (p : Polynomial L) :
    dX (polyJetPoint5 p 0) = polyJetPoint5 p 1 := by
  simp [polyJetPoint5, dX_algebraMap]

lemma dX_polyJetPoint5_1 (p : Polynomial L) :
    dX (polyJetPoint5 p 1) = 2 * polyJetPoint5 p 2 := by
  simp only [polyJetPoint5, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Matrix.cons_val_zero, dX_algebraMap]
  rw [← map_ofNat (algebraMap (Polynomial L) BaseField) 2, ← map_mul, two_mul_hasse2]

lemma dX_polyJetPoint5_2 (p : Polynomial L) :
    dX (polyJetPoint5 p 2) = 3 * polyJetPoint5 p 3 := by
  simp only [polyJetPoint5, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, dX_algebraMap]
  rw [derivative_hasse2_eq, map_mul, map_ofNat]

lemma dX_polyJetPoint5_3 (p : Polynomial L) :
    dX (polyJetPoint5 p 3) = (6 : BaseField)⁻¹ * algebraMap (Polynomial L) BaseField (Polynomial.derivative^[4] p) := by
  simp only [polyJetPoint5, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, dX_algebraMap]
  apply mul_left_cancel₀ six_ne_zero_baseField
  rw [← mul_assoc, mul_inv_cancel₀ six_ne_zero_baseField, one_mul,
    ← map_ofNat (algebraMap (Polynomial L) BaseField) 6, ← map_mul, derivative_hasse3_eq]
  have h24 : (6 : Polynomial L) * (4 * Polynomial.hasseDeriv 4 p) = 24 * Polynomial.hasseDeriv 4 p := by ring
  rw [h24, twentyfour_mul_hasse4]

lemma dX_eval_polyJetPoint5 (p : Polynomial L) {f : Poly5s} (hf : IsZFree5 f) :
    dX (MvPolynomial.eval (polyJetPoint5 p) f) =
      MvPolynomial.eval (polyJetPoint5 p) (D3 f) +
        MvPolynomial.eval (polyJetPoint5 p) (sep3 f) *
          algebraMap (Polynomial L) BaseField (Polynomial.derivative^[4] p) := by
  rw [dX_eval5, Fin.sum_univ_five, pd4_zero hf, map_zero, mul_zero, add_zero,
    dX_polyJetPoint5_0, dX_polyJetPoint5_1, dX_polyJetPoint5_2, dX_polyJetPoint5_3]
  unfold D3 sep3
  simp only [map_add, map_mul, map_ofNat, MvPolynomial.eval_X, MvPolynomial.eval_C]
  ring

lemma eval_jump5_G5 (p : Polynomial L) :
    MvPolynomial.eval (jump5 p) G5 = algebraMap (Polynomial L) BaseField (Polynomial.derivative^[4] p) := by
  simp [G5, jump5]

lemma on_rel3 {p : Polynomial L} {R : Poly5s} (hR : IsZFree5 R)
    (hon : MvPolynomial.eval (polyJetPoint5 p) R = 0) :
    MvPolynomial.eval (jump5 p) (rel3 R) = 0 := by
  have hd := dX_eval_polyJetPoint5 p hR
  rw [hon, dX_zero] at hd
  unfold rel3 B3
  rw [map_sub, map_mul, map_neg, old_eval5 (isZFree5_sep3 hR), old_eval5 (isZFree5_D3 hR), eval_jump5_G5]
  linear_combination -hd

lemma eval_flow3 {p : Polynomial L} {R f : Poly5s} (hR : IsZFree5 R) (hf : IsZFree5 f)
    (hon : MvPolynomial.eval (polyJetPoint5 p) R = 0) :
    MvPolynomial.eval (polyJetPoint5 p) (flow3 R f) =
      MvPolynomial.eval (polyJetPoint5 p) (sep3 R) * dX (MvPolynomial.eval (polyJetPoint5 p) f) := by
  have hdR := dX_eval_polyJetPoint5 p hR
  rw [hon, dX_zero] at hdR
  have hdf := dX_eval_polyJetPoint5 p hf
  unfold flow3
  rw [map_sub, map_mul, map_mul]
  linear_combination -MvPolynomial.eval (polyJetPoint5 p) (sep3 R) * hdf +
    MvPolynomial.eval (polyJetPoint5 p) (sep3 f) * hdR

lemma eval_W3 {p : Polynomial L} {R : Poly5s} (hR : IsZFree5 R)
    (hon : MvPolynomial.eval (polyJetPoint5 p) R = 0) (f : Poly5s) :
    MvPolynomial.eval (jump5 p) (W3 R f) =
      MvPolynomial.eval (polyJetPoint5 p) (sep3 R) * dX (MvPolynomial.eval (jump5 p) f) := by
  have hrel : MvPolynomial.eval (jump5 p) (rel3 R) = 0 := on_rel3 hR hon
  have hd_jump : ∀ g : Poly5s, IsZFree5 g →
      MvPolynomial.eval (jump5 p) (drift3 g) = dX (MvPolynomial.eval (polyJetPoint5 p) g) := fun g hg => by
    unfold drift3
    rw [map_add, map_mul, old_eval5 (isZFree5_D3 hg), old_eval5 (isZFree5_sep3 hg), eval_jump5_G5,
      dX_eval_polyJetPoint5 p hg]
    ring
  have hG4 : jump5 p 4 = algebraMap (Polynomial L) BaseField (Polynomial.derivative^[4] p) := by
    simp [jump5]
  have hd4 : dX (jump5 p 4) * MvPolynomial.eval (polyJetPoint5 p) (sep3 R) =
      MvPolynomial.eval (jump5 p) (drift3 (B3 R) - G5 * drift3 (sep3 R)) := by
    have hrel0 : MvPolynomial.eval (polyJetPoint5 p) (sep3 R) * jump5 p 4 =
        MvPolynomial.eval (polyJetPoint5 p) (B3 R) := by
      have h := hrel
      unfold rel3 at h
      rw [map_sub, map_mul, old_eval5 (isZFree5_sep3 hR), old_eval5 (isZFree5_B3 hR), eval_jump5_G5, ← hG4] at h
      exact sub_eq_zero.mp h
    have hd := congrArg dX hrel0
    rw [dX_mul] at hd
    rw [map_sub, map_mul, eval_jump5_G5, ← hG4, hd_jump _ (isZFree5_B3 hR), hd_jump _ (isZFree5_sep3 hR)]
    linear_combination hd
  have hj0 : dX (jump5 p 0) = jump5 p 1 := dX_polyJetPoint5_0 p
  have hj1 : dX (jump5 p 1) = 2 * jump5 p 2 := dX_polyJetPoint5_1 p
  have hj2 : dX (jump5 p 2) = 3 * jump5 p 3 := dX_polyJetPoint5_2 p
  have hj3 : dX (jump5 p 3) = (6 : BaseField)⁻¹ * jump5 p 4 := by
    rw [hG4]; exact dX_polyJetPoint5_3 p
  have hdrift_f : MvPolynomial.eval (jump5 p) (drift3 f) +
      dX (jump5 p 4) * MvPolynomial.eval (jump5 p) (MvPolynomial.pderiv 4 f) =
      dX (MvPolynomial.eval (jump5 p) f) := by
    rw [dX_eval5 (jump5 p) f, Fin.sum_univ_five, hj0, hj1, hj2, hj3]
    unfold drift3 D3 sep3
    simp only [map_add, map_mul, map_ofNat, MvPolynomial.eval_X, MvPolynomial.eval_C]
    ring
  rw [W3, map_add, map_mul, map_mul, old_eval5 (isZFree5_sep3 hR), ← hd4, ← hdrift_f]
  ring

lemma eval_raised3 {p : Polynomial L} {R : Poly5s} (hR : IsZFree5 R)
    (hon : MvPolynomial.eval (polyJetPoint5 p) R = 0) (j : ℕ) :
    MvPolynomial.eval (jump5 p) (raised3 R j) =
      MvPolynomial.eval (polyJetPoint5 p) (sep3 R) ^ j *
        algebraMap (Polynomial L) BaseField (Polynomial.derivative^[j + 4] p) := by
  induction j with
  | zero => simp [raised3, G5, jump5]
  | succ j ih =>
    rw [raised3, map_sub, map_mul, map_mul, MvPolynomial.eval_C, eval_W3 hR hon, ih, dX_mul, dX_pow]
    have hd_s : MvPolynomial.eval (jump5 p) (drift3 (sep3 R)) =
        dX (MvPolynomial.eval (polyJetPoint5 p) (sep3 R)) := by
      unfold drift3
      rw [map_add, map_mul, old_eval5 (isZFree5_D3 (isZFree5_sep3 hR)),
        old_eval5 (isZFree5_sep3 (isZFree5_sep3 hR)), eval_jump5_G5, dX_eval_polyJetPoint5 p (isZFree5_sep3 hR)]
      ring
    have hd_p : dX (algebraMap (Polynomial L) BaseField (Polynomial.derivative^[j + 4] p)) =
        algebraMap (Polynomial L) BaseField (Polynomial.derivative^[j + 1 + 4] p) := by
      rw [dX_algebraMap, ← Function.iterate_succ_apply' Polynomial.derivative (j + 4) p]
    rw [hd_s, hd_p]
    cases j with
    | zero => simp [pow_zero, pow_one]
    | succ j =>
      simp only [Nat.succ_sub_one, pow_succ]
      ring

lemma eval_num3 {p : Polynomial L} {R : Poly5s} (hR : IsZFree5 R)
    (hon : MvPolynomial.eval (polyJetPoint5 p) R = 0) (m : ℕ) (hm : 1 ≤ m) :
    MvPolynomial.eval (polyJetPoint5 p) (num3 R m) =
      MvPolynomial.eval (polyJetPoint5 p) (sep3 R) ^ (2 * m - 1) *
        algebraMap (Polynomial L) BaseField (Polynomial.derivative^[m + 3] p) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hdiv := lift_eq3 hR j
  obtain ⟨q, hq⟩ := hdiv
  have he := congrArg (MvPolynomial.eval (jump5 p)) hq
  rw [map_sub, map_mul, map_mul, map_pow, on_rel3 hR hon, zero_mul, sub_eq_zero,
    old_eval5 (isZFree5_num3 hR (j + 1)), old_eval5 (isZFree5_sep3 hR),
    eval_raised3 hR hon j] at he
  rw [he, ← mul_assoc, ← pow_add, show (j + 1) + j = 2 * (j + 1) - 1 by omega,
    show j + 4 = (j + 1) + 3 by omega]

/-- Graph-lifted Taylor evaluation cut `cut3 R k x a` at node `x : L` and target `a : L`. -/
def cut3 (R : Poly5s) (k : ℕ) (x a : L) : Poly5s :=
  let ι := algebraMap (Polynomial L) BaseField
  let dx : BaseField := ι (Polynomial.C x - Polynomial.X)
  sep3 R ^ (k - 4) *
    (MvPolynomial.X 0 + MvPolynomial.C dx * MvPolynomial.X 1 +
      MvPolynomial.C (dx ^ 2) * MvPolynomial.X 2 + MvPolynomial.C (dx ^ 3) * MvPolynomial.X 3 -
      MvPolynomial.C (ι (Polynomial.C a))) +
    ∑ m ∈ Finset.range (k - 3),
      MvPolynomial.C (dx ^ (m + 4) * (((m + 4).factorial : ℕ) : BaseField)⁻¹) *
        sep3 R ^ (k - 4 - m) * raised3 R m

lemma eval_cut3 {p : Polynomial L} {R : Poly5s} (hR : IsZFree5 R)
    (hon : MvPolynomial.eval (polyJetPoint5 p) R = 0)
    {k : ℕ} (hk4 : 4 ≤ k) (hkp : k < p7000) (hdeg : p.natDegree ≤ k) (x a : L) :
    MvPolynomial.eval (jump5 p) (cut3 R k x a) =
      MvPolynomial.eval (polyJetPoint5 p) (sep3 R) ^ (k - 4) *
        algebraMap (Polynomial L) BaseField (Polynomial.C (p.eval x - a)) := by
  let ι := algebraMap (Polynomial L) BaseField
  let dx : BaseField := ι (Polynomial.C x - Polynomial.X)
  let sV : BaseField := MvPolynomial.eval (polyJetPoint5 p) (sep3 R)
  have htay := poly_taylor_eval p hdeg hkp x
  dsimp only at htay
  have hsplit : ∑ r ∈ Finset.range (k + 1),
      dx ^ r * ((r.factorial : ℕ) : BaseField)⁻¹ * ι (Polynomial.derivative^[r] p) =
      (ι p + dx * ι p.derivative + dx ^ 2 * ι (hasse2 p) + dx ^ 3 * ι (hasse3 p)) +
      ∑ m ∈ Finset.range (k - 3),
        dx ^ (m + 4) * (((m + 4).factorial : ℕ) : BaseField)⁻¹ * ι (Polynomial.derivative^[m + 4] p) := by
    have hk_eq : k + 1 = 4 + (k - 3) := by omega
    rw [hk_eq, Finset.sum_range_add]
    have h4 : ∑ r ∈ Finset.range 4,
        dx ^ r * ((r.factorial : ℕ) : BaseField)⁻¹ * ι (Polynomial.derivative^[r] p) =
        ι p + dx * ι p.derivative + dx ^ 2 * ι (hasse2 p) + dx ^ 3 * ι (hasse3 p) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, inv_one, one_mul, mul_one,
        Function.iterate_zero, id_eq, Function.iterate_one]
      have h2 : ((2 : ℕ) : BaseField)⁻¹ * ι (Polynomial.derivative^[2] p) = ι (hasse2 p) := by
        rw [Nat.cast_ofNat]
        apply mul_left_cancel₀ two_ne_zero_baseField
        rw [← mul_assoc, mul_inv_cancel₀ two_ne_zero_baseField, one_mul,
          ← map_ofNat ι 2, ← map_mul, two_mul_hasse2]
        rfl
      have h3 : ((Nat.factorial 3 : ℕ) : BaseField)⁻¹ * ι (Polynomial.derivative^[3] p) = ι (hasse3 p) := by
        rw [show Nat.factorial 3 = 6 by decide, Nat.cast_ofNat]
        apply mul_left_cancel₀ six_ne_zero_baseField
        rw [← mul_assoc, mul_inv_cancel₀ six_ne_zero_baseField, one_mul,
          ← map_ofNat ι 6, ← map_mul, six_mul_hasse3]
      rw [mul_assoc (dx ^ 2), h2, mul_assoc (dx ^ 3), h3]
    rw [h4]
    congr 1
    exact Finset.sum_congr rfl fun m _ => by rw [add_comm 4 m]
  unfold cut3
  have hj0 : jump5 p 0 = ι p := rfl
  have hj1 : jump5 p 1 = ι p.derivative := rfl
  have hj2 : jump5 p 2 = ι (hasse2 p) := rfl
  have hj3 : jump5 p 3 = ι (hasse3 p) := rfl
  simp only [map_add, map_sub, map_mul, map_pow, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X,
    old_eval5 (isZFree5_sep3 hR), hj0, hj1, hj2, hj3]
  have hsum_eq : ∑ m ∈ Finset.range (k - 3),
      dx ^ (m + 4) * (((m + 4).factorial : ℕ) : BaseField)⁻¹ * sV ^ (k - 4 - m) *
        MvPolynomial.eval (jump5 p) (raised3 R m) =
      sV ^ (k - 4) * ∑ m ∈ Finset.range (k - 3),
        dx ^ (m + 4) * (((m + 4).factorial : ℕ) : BaseField)⁻¹ * ι (Polynomial.derivative^[m + 4] p) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_le : m ≤ k - 4 := by rw [Finset.mem_range] at hm; omega
    rw [eval_raised3 hR hon m]
    have hpow : sV ^ (k - 4 - m) * sV ^ m = sV ^ (k - 4) := by
      rw [← pow_add, Nat.sub_add_cancel hm_le]
    calc dx ^ (m + 4) * (((m + 4).factorial : ℕ) : BaseField)⁻¹ * sV ^ (k - 4 - m) *
            (sV ^ m * ι (Polynomial.derivative^[m + 4] p))
        = (sV ^ (k - 4 - m) * sV ^ m) *
            (dx ^ (m + 4) * (((m + 4).factorial : ℕ) : BaseField)⁻¹ * ι (Polynomial.derivative^[m + 4] p)) := by ring
      _ = _ := by rw [hpow]
  have hdx : algebraMap (Polynomial L) BaseField (Polynomial.C x) -
      algebraMap (Polynomial L) BaseField Polynomial.X = dx := by
    dsimp only [dx]; rw [map_sub]
  simp_rw [hdx]
  change sV ^ (k - 4) *
      (ι p + dx * ι p.derivative + dx ^ 2 * ι (hasse2 p) + dx ^ 3 * ι (hasse3 p) -
        ι (Polynomial.C a)) +
      ∑ m ∈ Finset.range (k - 3),
        dx ^ (m + 4) * (((m + 4).factorial : ℕ) : BaseField)⁻¹ * sV ^ (k - 4 - m) *
          MvPolynomial.eval (jump5 p) (raised3 R m) = _
  rw [hsum_eq]
  dsimp only [dx, ι, sV] at hsplit ⊢
  rw [hsplit] at htay
  linear_combination sV ^ (k - 4) * htay

/-- Cleared derivatives `clearedDeriv3 R k r` (`0 <= r <= k`, `z`-free, `eval = sep3 R ^ (2*(k-3)-1) * p^{(r)}`). -/
def clearedDeriv3 (R : Poly5s) (k : ℕ) : ℕ → Poly5s
  | 0 => sep3 R ^ (2 * (k - 3) - 1) * MvPolynomial.X 0
  | 1 => sep3 R ^ (2 * (k - 3) - 1) * MvPolynomial.X 1
  | 2 => sep3 R ^ (2 * (k - 3) - 1) * (2 * MvPolynomial.X 2)
  | 3 => sep3 R ^ (2 * (k - 3) - 1) * (6 * MvPolynomial.X 3)
  | r + 4 => sep3 R ^ (2 * (k - 3) - 1 - (2 * (r + 1) - 1)) * num3 R (r + 1)

lemma isZFree5_clearedDeriv3 {R : Poly5s} (hR : IsZFree5 R) (k : ℕ) :
    ∀ r, IsZFree5 (clearedDeriv3 R k r)
  | 0 => isZFree5_mul (isZFree5_pow (isZFree5_sep3 hR) _) (fun m hm => by rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; simp)
  | 1 => isZFree5_mul (isZFree5_pow (isZFree5_sep3 hR) _) (fun m hm => by rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; simp)
  | 2 => isZFree5_mul (isZFree5_pow (isZFree5_sep3 hR) _) (isZFree5_mul (isZFree5_C _) (fun m hm => by rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; simp))
  | 3 => isZFree5_mul (isZFree5_pow (isZFree5_sep3 hR) _) (isZFree5_mul (isZFree5_C _) (fun m hm => by rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; simp))
  | r + 4 => isZFree5_mul (isZFree5_pow (isZFree5_sep3 hR) _) (isZFree5_num3 hR (r + 1))

lemma eval_clearedDeriv3 {p : Polynomial L} {R : Poly5s} (hR : IsZFree5 R)
    (hon : MvPolynomial.eval (polyJetPoint5 p) R = 0) {k : ℕ} (hk4 : 4 ≤ k)
    (r : ℕ) (hr : r ≤ k) :
    MvPolynomial.eval (polyJetPoint5 p) (clearedDeriv3 R k r) =
      MvPolynomial.eval (polyJetPoint5 p) (sep3 R) ^ (2 * (k - 3) - 1) *
        algebraMap (Polynomial L) BaseField (Polynomial.derivative^[r] p) := by
  match r with
  | 0 => simp [clearedDeriv3, polyJetPoint5]
  | 1 => simp [clearedDeriv3, polyJetPoint5]
  | 2 =>
    simp only [clearedDeriv3, map_mul, map_pow, map_ofNat, MvPolynomial.eval_X]
    congr 1; simp only [polyJetPoint5, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [← map_ofNat (algebraMap (Polynomial L) BaseField) 2, ← map_mul, two_mul_hasse2]; rfl
  | 3 =>
    simp only [clearedDeriv3, map_mul, map_pow, map_ofNat, MvPolynomial.eval_X]
    congr 1; simp only [polyJetPoint5, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    rw [← map_ofNat (algebraMap (Polynomial L) BaseField) 6, ← map_mul, six_mul_hasse3]
  | r + 4 =>
    simp only [clearedDeriv3, map_mul, map_pow]
    rw [eval_num3 hR hon (r + 1) (Nat.succ_pos r), ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel (by omega : 2 * (r + 1) - 1 ≤ 2 * (k - 3) - 1),
      show r + 1 + 3 = r + 4 by omega]

/-- Unlifted `z`-free Taylor cut `taylorCut3 R k t a` over `BaseField` (`t, a : BaseField`). -/
def taylorCut3 (R : Poly5s) (k : ℕ) (t a : BaseField) : Poly5s :=
  let xB : BaseField := algebraMap (Polynomial L) BaseField Polynomial.X
  let dx : BaseField := t - xB
  (∑ r ∈ Finset.range (k + 1),
      MvPolynomial.C (dx ^ r * ((r.factorial : ℕ) : BaseField)⁻¹) * clearedDeriv3 R k r) -
    MvPolynomial.C a * sep3 R ^ (2 * (k - 3) - 1)

lemma isZFree5_taylorCut3 {R : Poly5s} (hR : IsZFree5 R) (k : ℕ) (t a : BaseField) :
    IsZFree5 (taylorCut3 R k t a) := by
  unfold taylorCut3
  refine isZFree5_sub ?_ (isZFree5_mul (isZFree5_C _) (isZFree5_pow (isZFree5_sep3 hR) _))
  intro m hm
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → Poly5s), (∀ r ∈ s, IsZFree5 (f r)) → IsZFree5 (∑ r ∈ s, f r) := by
    classical
    intro s f hf; induction s using Finset.induction_on with
    | empty => simpa using isZFree5_zero
    | insert b s hb ih =>
      rw [Finset.sum_insert hb]
      exact isZFree5_add (hf b (Finset.mem_insert_self _ _)) (ih fun r hr => hf r (Finset.mem_insert_of_mem hr))
  exact hsum _ _ (fun r _ => isZFree5_mul (isZFree5_C _) (isZFree5_clearedDeriv3 hR k r)) m hm

lemma eval_taylorCut3_node {p : Polynomial L} {R : Poly5s} (hR : IsZFree5 R)
    (hon : MvPolynomial.eval (polyJetPoint5 p) R = 0)
    {k : ℕ} (hk4 : 4 ≤ k) (hkp : k < p7000) (hdeg : p.natDegree ≤ k) (x a : L) :
    MvPolynomial.eval (polyJetPoint5 p)
        (taylorCut3 R k (algebraMap L BaseField x) (algebraMap L BaseField a)) =
      MvPolynomial.eval (polyJetPoint5 p) (sep3 R) ^ (2 * (k - 3) - 1) *
        algebraMap (Polynomial L) BaseField (Polynomial.C (p.eval x - a)) := by
  unfold taylorCut3
  rw [map_sub, map_sum, map_mul, map_pow, MvPolynomial.eval_C]
  have hdx : algebraMap L BaseField x - algebraMap (Polynomial L) BaseField Polynomial.X =
      algebraMap (Polynomial L) BaseField (Polynomial.C x - Polynomial.X) := by
    rw [map_sub]; rfl
  have hsum : ∑ r ∈ Finset.range (k + 1),
      MvPolynomial.eval (polyJetPoint5 p)
        (MvPolynomial.C ((algebraMap L BaseField x - algebraMap (Polynomial L) BaseField Polynomial.X) ^ r *
          ((r.factorial : ℕ) : BaseField)⁻¹) * clearedDeriv3 R k r) =
      MvPolynomial.eval (polyJetPoint5 p) (sep3 R) ^ (2 * (k - 3) - 1) *
        algebraMap (Polynomial L) BaseField (Polynomial.C (p.eval x)) := by
    have ht := poly_taylor_eval p hdeg hkp x
    dsimp only at ht
    rw [← ht, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [map_mul, MvPolynomial.eval_C, eval_clearedDeriv3 hR hon hk4 r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)), hdx]
    ring
  rw [hsum, Polynomial.C_sub, map_sub]
  change _ - algebraMap (Polynomial L) BaseField (Polynomial.C a) * _ = _
  ring

/-! #### `Box5` Weight Calculus & Exact 5-Cap Budget `mix5` -/

/-- Order-3 graph box bounds with weights `(b=1, j=4, a=1)` for `G5 = X 4`. -/
def Box5 (f : Poly5s) (b j a : ℤ) : Prop :=
  ∀ m ∈ f.support, (m 4 : ℤ) ≤ a ∧
    (m 0 : ℤ) + m 1 + m 2 + m 3 + m 4 ≤ b ∧
    (m 1 : ℤ) + 2 * m 2 + 3 * m 3 + 4 * m 4 ≤ j

namespace Box5
variable {f g : Poly5s} {b j a B J A : ℤ}

lemma mono (h : Box5 f b j a) (hb : b ≤ B) (hj : j ≤ J) (ha : a ≤ A) : Box5 f B J A :=
  fun m hm => by have := h m hm; omega

lemma add (h : Box5 f b j a) (k : Box5 g b j a) : Box5 (f + g) b j a :=
  fun m hm => (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim (h m) (k m)

lemma neg (h : Box5 f b j a) : Box5 (-f) b j a :=
  fun m hm => h m (by simpa using hm)

lemma sub (h : Box5 f b j a) (k : Box5 g b j a) : Box5 (f - g) b j a :=
  by rw [sub_eq_add_neg]; exact h.add k.neg

lemma cmul (h : Box5 f b j a) (c : BaseField) : Box5 (MvPolynomial.C c * f) b j a := fun m hm => by
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hm
  exact h m (MvPolynomial.mem_support_iff.mpr fun e => hm (by rw [e, mul_zero]))

lemma mul (h : Box5 f b j a) (k : Box5 g B J A) : Box5 (f * g) (b + B) (j + J) (a + A) := by
  intro m hm
  obtain ⟨m1, h1, m2, h2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
  have hf := h m1 h1; have hg := k m2 h2
  simp only [Finsupp.add_apply, Nat.cast_add]; omega

lemma pow (h : Box5 f b j a) (n : ℕ) : Box5 (f ^ n) (n * b) (n * j) (n * a) := by
  induction n with
  | zero =>
    intro m hm; simp only [pow_zero] at hm
    have hm0 : m = 0 := Finset.mem_singleton.mp (MvPolynomial.support_C_subset hm)
    subst hm0; simp
  | succ n ih =>
    rw [pow_succ]
    exact (ih.mul h).mono (by push_cast; ring_nf; rfl) (by push_cast; ring_nf; rfl) (by push_cast; ring_nf; rfl)

lemma zero {b j a : ℤ} (_hb : 0 ≤ b) (_hj : 0 ≤ j) (_ha : 0 ≤ a) : Box5 0 b j a :=
  fun _ hm => by simp at hm

lemma box_G5 : Box5 G5 1 4 1 := by
  intro m hm; rw [G5, MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; simp

lemma pd_mem (i : Fin 5) {m : Fin 5 →₀ ℕ} (hm : m ∈ (MvPolynomial.pderiv i f).support) :
    m + Finsupp.single i 1 ∈ f.support := by
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  exact MvPolynomial.mem_support_iff.mpr fun h => hm (by simp [h])

lemma sep (h : Box5 f b j a) : Box5 (sep3 f) (b - 1) (j - 3) a := by
  unfold sep3; apply cmul; intro m hm
  have hx := h _ (pd_mem 3 hm); simp at hx; omega

lemma pdG (h : Box5 f b j a) : Box5 (MvPolynomial.pderiv 4 f) (b - 1) (j - 4) (a - 1) := by
  intro m hm; have hx := h _ (pd_mem 4 hm); simp at hx; omega

lemma step (h : Box5 f b j a) : Box5 (D3 f) b (j + 1) a := by
  unfold D3
  refine add (add (add ?_ ?_) ?_) ?_
  · exact (show Box5 (pderivX5 f) b j a from fun m hm => h m (support_pderivX5_subset f hm)).mono le_rfl (by omega) le_rfl
  · have hp : Box5 (MvPolynomial.pderiv 0 f) (b - 1) j a := fun m hm => by
      have hx := h _ (pd_mem 0 hm); simp at hx; omega
    have hx : Box5 (MvPolynomial.X 1) 1 1 0 := fun m hm => by
      rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; simp
    exact (hx.mul hp).mono (by omega) (by omega) (by omega)
  · have hp : Box5 (MvPolynomial.pderiv 1 f) (b - 1) (j - 1) a := fun m hm => by
      have hx := h _ (pd_mem 1 hm); simp at hx; omega
    have hx : Box5 (MvPolynomial.X 2) 1 2 0 := fun m hm => by
      rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; simp
    have hc := hx.cmul 2; rw [map_ofNat] at hc
    exact (hc.mul hp).mono (by omega) (by omega) (by omega)
  · have hp : Box5 (MvPolynomial.pderiv 2 f) (b - 1) (j - 2) a := fun m hm => by
      have hx := h _ (pd_mem 2 hm); simp at hx; omega
    have hx : Box5 (MvPolynomial.X 3) 1 3 0 := fun m hm => by
      rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; simp
    have hc := hx.cmul 3; rw [map_ofNat] at hc
    exact (hc.mul hp).mono (by omega) (by omega) (by omega)

lemma move (h : Box5 f b j a) : Box5 (drift3 f) b (j + 1) (a + 1) :=
  (h.step.mono le_rfl le_rfl (by omega)).add ((box_G5.mul h.sep).mono (by omega) (by omega) (by omega))

lemma start (h : Box5 f b j a) : Box5 (B3 f) b (j + 1) a := h.step.neg

lemma rel (h : Box5 f b j a) : Box5 (rel3 f) b (j + 1) (a + 1) :=
  ((h.sep.mul box_G5).mono (by omega) (by omega) (by omega)).sub
    (h.start.mono le_rfl le_rfl (by omega))

lemma flow (h : Box5 f b j a) (k : Box5 g B J A) : Box5 (flow3 f g) (b + B - 1) (j + J - 2) (a + A) :=
  ((h.sep.mul k.step).mono (by omega) (by omega) (by omega)).sub
    ((h.step.mul k.sep).mono (by omega) (by omega) (by omega))

lemma evolve (h : Box5 f b j a) (k : Box5 g B J A) : Box5 (W3 f g) (B + b) (J + j) (A + a + 1) := by
  apply add
  · exact (h.sep.mul k.move).mono (by omega) (by omega) (by omega)
  · have hc := h.start.move
    have hb := box_G5.mul h.sep.move
    have ht := (hc.mono le_rfl le_rfl (by omega : a + 1 ≤ a + 2)).sub
      (hb.mono (by omega) (by omega) (by omega))
    exact (ht.mul k.pdG).mono (by omega) (by omega) (by omega)

lemma toHasCap5BJ {b j a : ℕ} (h : Box5 f b j a) : HasCap5BJ f b j a := by
  intro m hm; have hx := h m hm
  simp only [Support5BJ, Set.mem_ofPred_eq]
  exact ⟨by omega, by omega, by omega⟩

end Box5

lemma box5_of_hasCap5BJ {b j : ℕ} {f : Poly5s} (h : HasCap5BJ f b j 0) : Box5 f b j 0 := by
  intro m hm; have hx := h m hm
  simp only [Support5BJ, Set.mem_ofPred_eq] at hx
  omega

lemma box5_of_hasCap5 {P : Cap5} {f : Poly5s} (h : HasCap5 f (P, 0)) : Box5 f P.1 P.2.1 0 :=
  box5_of_hasCap5BJ fun m hm => Support5Cap_subset_BJ _ _ _ _ _ (h m hm)

lemma box5_raised3 {b j : ℤ} {R : Poly5s} (h : Box5 R b j 0) (n : ℕ) :
    Box5 (raised3 R n) (1 + n * b) (4 + n * j) (n + 1) := by
  induction n with
  | zero => simpa [raised3] using Box5.box_G5
  | succ n ih =>
    rw [raised3]
    have h1 : Box5 (W3 R (raised3 R n)) (1 + ((n + 1 : ℕ) : ℤ) * b) (4 + ((n + 1 : ℕ) : ℤ) * j) (((n + 1 : ℕ) : ℤ) + 1) :=
      (h.evolve ih).mono (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    have h2 : Box5 (MvPolynomial.C (n : BaseField) * drift3 (sep3 R) * raised3 R n)
        (1 + ((n + 1 : ℕ) : ℤ) * b) (4 + ((n + 1 : ℕ) : ℤ) * j) (((n + 1 : ℕ) : ℤ) + 1) :=
      ((h.sep.move.cmul (n : BaseField)).mul ih).mono (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    exact h1.sub h2

lemma box5_num3 {b j : ℤ} (hb : 1 ≤ b) (hj : 2 ≤ j) {R : Poly5s} (h : Box5 R b j 0) :
    ∀ m : ℕ, 1 ≤ m → Box5 (num3 R m) (2 * m * b) (2 * m * j) 0
  | 0, hm => by omega
  | 1, _ => (h.start).mono (by push_cast; linarith) (by push_cast; linarith) le_rfl
  | m + 2, _ => by
    have ih := box5_num3 hb hj h (m + 1) (Nat.succ_pos m)
    rw [num3]
    have h1 : Box5 (sep3 R * flow3 R (num3 R (m + 1))) (2 * ((m + 2 : ℕ) : ℤ) * b) (2 * ((m + 2 : ℕ) : ℤ) * j) 0 :=
      (h.sep.mul (h.flow ih)).mono (by push_cast; linarith) (by push_cast; linarith) (by omega)
    have h2 : Box5 (MvPolynomial.C ((2 * (m + 1) - 1 : ℕ) : BaseField) * num3 R (m + 1) * flow3 R (sep3 R))
        (2 * ((m + 2 : ℕ) : ℤ) * b) (2 * ((m + 2 : ℕ) : ℤ) * j) 0 :=
      ((ih.cmul _).mul (h.flow h.sep)).mono (by push_cast; linarith) (by push_cast; linarith) (by omega)
    exact h1.sub h2

/-- Unit chamber ray `ray5 = (1, 1, 0, 0)` for `tilt5`. -/
def ray5 : Cap5 := (1, 1, 0, 0)
lemma chamber5_ray5 : Chamber5 ray5 := by simp [Chamber5, ray5]

/-- Graph-lifted class `high5 P = (P, 1)` and relation class `tilt5 P = (P + ray5, 1)`. -/
def high5 (P : Cap5) : Class5 := (P, 1)
def tilt5 (P : Cap5) : Class5 := (addCap5 P ray5, 1)

/-- Exact 4D mixed volume budget coefficient `mix5 P Q = 3 * MV4 P Q P P + 2 * MV4 P Q ray5 P`. -/
def mix5 (P Q : Cap5) : ℚ := 3 * MV4 P Q P P + 2 * MV4 P Q ray5 P

lemma budget5_eq (P Q : Cap5) (k : ℕ) :
    I5 (P, 0) (Q, 0) (tilt5 P) (high5 P) (scaleClass5 k (high5 P)) = (k : ℚ) * mix5 P Q := by
  simp only [I5, tilt5, high5, scaleClass5, scaleCap5, addCap5, ray5, mix5, MV4, MV4Z]
  push_cast
  ring

lemma cap_rel3 {P : Cap5} {R : Poly5s} (hR : HasCap5BJ R P.1 P.2.1 0) :
    HasCap5BJ (rel3 R) (tilt5 P).1.1 (tilt5 P).1.2.1 (tilt5 P).2 := by
  have h := (box5_of_hasCap5BJ hR).rel.mono (B := (P.1 + 1 : ℕ)) (J := (P.2.1 + 1 : ℕ)) (A := (1 : ℕ))
    (by push_cast; omega) (by push_cast; omega) (by omega)
  simpa [tilt5, addCap5, ray5] using h.toHasCap5BJ

lemma cap_raised3 {P : Cap5} (hb : 1 ≤ P.1) (hj : 2 ≤ P.2.1) {R : Poly5s}
    (hR : HasCap5BJ R P.1 P.2.1 0) (n : ℕ) :
    HasCap5BJ (raised3 R n)
      (scaleClass5 (n + 2) (high5 P)).1.1 (scaleClass5 (n + 2) (high5 P)).1.2.1
      (scaleClass5 (n + 2) (high5 P)).2 := by
  have h := (box5_raised3 (box5_of_hasCap5BJ hR) n).mono
    (B := ((n + 2) * P.1 : ℕ)) (J := ((n + 2) * P.2.1 : ℕ)) (A := (n + 2 : ℕ))
    (by push_cast; nlinarith) (by push_cast; nlinarith) (by push_cast; omega)
  simpa [scaleClass5, scaleCap5, high5] using h.toHasCap5BJ

lemma cap_cut3 {P : Cap5} (hb : 1 ≤ P.1) (hj : 3 ≤ P.2.1) {R : Poly5s}
    (hR : HasCap5BJ R P.1 P.2.1 0) {k : ℕ} (hk4 : 4 ≤ k) (x a : L) :
    HasCap5BJ (cut3 R k x a)
      (scaleClass5 k (high5 P)).1.1 (scaleClass5 k (high5 P)).1.2.1
      (scaleClass5 k (high5 P)).2 := by
  let ι := algebraMap (Polynomial L) BaseField
  let dx : BaseField := ι (Polynomial.C x - Polynomial.X)
  have hboxR := box5_of_hasCap5BJ hR
  have hsepPow : Box5 (sep3 R ^ (k - 4)) (((k - 4 : ℕ) : ℤ) * (P.1 - 1 : ℤ)) (((k - 4 : ℕ) : ℤ) * (P.2.1 - 3 : ℤ)) 0 :=
    (hboxR.sep.pow (k - 4)).mono le_rfl le_rfl (by simp)
  have hbase : Box5 (MvPolynomial.X 0 + MvPolynomial.C dx * MvPolynomial.X 1 +
      MvPolynomial.C (dx ^ 2) * MvPolynomial.X 2 + MvPolynomial.C (dx ^ 3) * MvPolynomial.X 3 -
      MvPolynomial.C (ι (Polynomial.C a))) 1 3 0 := by
    have hX : ∀ i : Fin 4, Box5 (MvPolynomial.X i.castSucc) 1 3 0 := fun i m hm => by
      rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; fin_cases i <;> simp
    have hC (c : BaseField) : Box5 (MvPolynomial.C c) 1 3 0 := fun m hm => by
      have hm0 := Finset.mem_singleton.mp (MvPolynomial.support_C_subset hm); subst hm0; simp
    exact (((hX 0).add ((hX 1).cmul dx)).add ((hX 2).cmul (dx ^ 2))).add ((hX 3).cmul (dx ^ 3)) |>.sub (hC _)
  have hbZ : (1 : ℤ) ≤ P.1 := by omega
  have hjZ : (3 : ℤ) ≤ P.2.1 := by omega
  have hk4Z : ((k - 4 : ℕ) : ℤ) = (k : ℤ) - 4 := by omega
  have hpart1 : Box5 (sep3 R ^ (k - 4) * (MvPolynomial.X 0 + MvPolynomial.C dx * MvPolynomial.X 1 +
      MvPolynomial.C (dx ^ 2) * MvPolynomial.X 2 + MvPolynomial.C (dx ^ 3) * MvPolynomial.X 3 -
      MvPolynomial.C (ι (Polynomial.C a)))) (k * P.1 : ℕ) (k * P.2.1 : ℕ) (k : ℕ) :=
    (hsepPow.mul hbase).mono
      (by push_cast; rw [hk4Z]; nlinarith)
      (by push_cast; rw [hk4Z]; nlinarith)
      (by omega)
  have hsum : ∀ (s : Finset ℕ), (∀ m ∈ s, m ≤ k - 4) →
      Box5 (∑ m ∈ s, MvPolynomial.C (dx ^ (m + 4) * (((m + 4).factorial : ℕ) : BaseField)⁻¹) *
        sep3 R ^ (k - 4 - m) * raised3 R m)
        (k * P.1 : ℕ) (k * P.2.1 : ℕ) (k : ℕ) := by
    classical
    intro s hs; induction s using Finset.induction_on with
    | empty => simpa using Box5.zero (by positivity) (by positivity) (by positivity)
    | insert m s hm ih =>
      rw [Finset.sum_insert hm]
      have hm_le := hs m (Finset.mem_insert_self _ _)
      have hkmZ : ((k - 4 - m : ℕ) : ℤ) = (k : ℤ) - 4 - (m : ℤ) := by omega
      have ht : Box5 (MvPolynomial.C (dx ^ (m + 4) * (((m + 4).factorial : ℕ) : BaseField)⁻¹) *
          sep3 R ^ (k - 4 - m) * raised3 R m)
          (k * P.1 : ℕ) (k * P.2.1 : ℕ) (k : ℕ) := by
        have h1 := ((hboxR.sep.pow (k - 4 - m)).cmul (dx ^ (m + 4) * (((m + 4).factorial : ℕ) : BaseField)⁻¹)).mul
          (box5_raised3 hboxR m)
        exact h1.mono
          (by push_cast; rw [hkmZ]; nlinarith)
          (by push_cast; rw [hkmZ]; nlinarith)
          (by push_cast; omega)
      exact ht.add (ih fun r hr => hs r (Finset.mem_insert_of_mem hr))
  have hcut : Box5 (cut3 R k x a) (k * P.1 : ℕ) (k * P.2.1 : ℕ) (k : ℕ) :=
    hpart1.add (hsum (Finset.range (k - 3)) fun m hm => by rw [Finset.mem_range] at hm; omega)
  simpa [scaleClass5, scaleCap5, high5] using hcut.toHasCap5BJ

lemma cap_num3 {P : Cap5} (hb : 1 ≤ P.1) (hj : 2 ≤ P.2.1) {R : Poly5s}
    (hR : HasCap5BJ R P.1 P.2.1 0) {m : ℕ} (hm : 1 ≤ m) :
    HasCap5BJ (num3 R m) (2 * m * P.1) (2 * m * P.2.1) 0 := by
  have h := box5_num3 (by omega) (by omega) (box5_of_hasCap5BJ hR) m hm
  have h' : Box5 (num3 R m) ((2 * m * P.1 : ℕ) : ℤ) ((2 * m * P.2.1 : ℕ) : ℤ) ((0 : ℕ) : ℤ) := by
    simpa [Nat.cast_mul, mul_assoc] using h
  exact h'.toHasCap5BJ

lemma cap_taylorCut3 {P : Cap5} (hb : 1 ≤ P.1) (hj : 3 ≤ P.2.1) {R : Poly5s}
    (hR : HasCap5BJ R P.1 P.2.1 0) {k : ℕ} (hk4 : 4 ≤ k) (t a : BaseField) :
    HasCap5BJ (taylorCut3 R k t a) (2 * k * P.1) (2 * k * P.2.1) 0 := by
  have hboxR := box5_of_hasCap5BJ hR
  have h2k7 : ((2 * (k - 3) - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 7 := by omega
  have hcl : ∀ r ≤ k, Box5 (clearedDeriv3 R k r) ((2 * k * P.1 : ℕ) : ℤ) ((2 * k * P.2.1 : ℕ) : ℤ) 0 := by
    intro r hr
    match r with
    | 0 =>
      have hX : Box5 (MvPolynomial.X 0) 1 0 0 := fun m hm => by
        rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; simp
      exact ((hboxR.sep.pow _).mul hX).mono
        (by push_cast; rw [h2k7]; nlinarith) (by push_cast; rw [h2k7]; nlinarith) (by simp)
    | 1 =>
      have hX : Box5 (MvPolynomial.X 1) 1 1 0 := fun m hm => by
        rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; simp
      exact ((hboxR.sep.pow _).mul hX).mono
        (by push_cast; rw [h2k7]; nlinarith) (by push_cast; rw [h2k7]; nlinarith) (by simp)
    | 2 =>
      have hX : Box5 (2 * MvPolynomial.X 2) 1 2 0 := by
        have h1 : Box5 (MvPolynomial.X 2) 1 2 0 := fun m hm => by
          rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; simp
        simpa [map_ofNat] using h1.cmul 2
      exact ((hboxR.sep.pow _).mul hX).mono
        (by push_cast; rw [h2k7]; nlinarith) (by push_cast; rw [h2k7]; nlinarith) (by simp)
    | 3 =>
      have hX : Box5 (6 * MvPolynomial.X 3) 1 3 0 := by
        have h1 : Box5 (MvPolynomial.X 3) 1 3 0 := fun m hm => by
          rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; simp
        simpa [map_ofNat] using h1.cmul 6
      exact ((hboxR.sep.pow _).mul hX).mono
        (by push_cast; rw [h2k7]; nlinarith) (by push_cast; rw [h2k7]; nlinarith) (by simp)
    | r + 4 =>
      have h1 := (hboxR.sep.pow (2 * (k - 3) - 1 - (2 * (r + 1) - 1))).mul
        (box5_num3 (by omega) (by omega) hboxR (r + 1) (Nat.succ_pos r))
      have hdiff : ((2 * (k - 3) - 1 - (2 * (r + 1) - 1) : ℕ) : ℤ) = 2 * ((k : ℤ) - (r : ℤ) - 4) := by omega
      exact h1.mono
        (by push_cast; rw [hdiff]; nlinarith)
        (by push_cast; rw [hdiff]; nlinarith)
        (by simp)
  let xB : BaseField := algebraMap (Polynomial L) BaseField Polynomial.X
  let dx : BaseField := t - xB
  have hsum : ∀ s : Finset ℕ, (∀ r ∈ s, r ≤ k) →
      Box5 (∑ r ∈ s, MvPolynomial.C (dx ^ r * ((r.factorial : ℕ) : BaseField)⁻¹) * clearedDeriv3 R k r)
        ((2 * k * P.1 : ℕ) : ℤ) ((2 * k * P.2.1 : ℕ) : ℤ) 0 := by
    classical
    intro s hs; induction s using Finset.induction_on with
    | empty => simpa using Box5.zero (by positivity) (by positivity) le_rfl
    | insert r s hr ih =>
      rw [Finset.sum_insert hr]
      exact ((hcl r (hs r (Finset.mem_insert_self _ _))).cmul _).add
        (ih fun x hx => hs x (Finset.mem_insert_of_mem hx))
  have h2 : Box5 (MvPolynomial.C a * sep3 R ^ (2 * (k - 3) - 1)) ((2 * k * P.1 : ℕ) : ℤ) ((2 * k * P.2.1 : ℕ) : ℤ) 0 :=
    ((hboxR.sep.pow _).cmul a).mono
      (by push_cast; rw [h2k7]; nlinarith) (by push_cast; rw [h2k7]; nlinarith) (by simp)
  exact ((hsum (Finset.range (k + 1)) fun r hr => Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)).sub h2).toHasCap5BJ

lemma one_le_B_and_three_le_J_of_degW_pos {P : Cap5} {R : Poly5s}
    (hR : HasCap5BJ R P.1 P.2.1 0) (hW : 1 ≤ R.degreeOf 3) :
    1 ≤ P.1 ∧ 3 ≤ P.2.1 := by
  have hne : R.support.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, MvPolynomial.support_eq_empty] at hemp
    subst hemp; simp at hW
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup' hne (fun m : Fin 5 →₀ ℕ => m 3)
  have hm3 : m 3 = R.degreeOf 3 := by
    rw [MvPolynomial.degreeOf_eq_sup, ← Finset.sup'_eq_sup hne]; exact hmax.symm
  have hbox := hR m hm
  simp only [Support5BJ, Set.mem_ofPred_eq] at hbox
  omega

/-! ### Section 2: Complete Intersection Graph Lift, Prime Projection & `jacEW` Separability -/

/-- Complete intersection static ideal `<R, S', X 4>` in `Poly5s`. -/
def staticCI5 (R S' : Poly5s) : Ideal Poly5s := Ideal.span {R, S', G5}

/-- Projection algebra hom `X 4 |-> 0` on `Poly5s`. -/
def lower5 : Poly5s →ₐ[BaseField] Poly5s :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3, 0]

lemma lower5_G5 : lower5 G5 = 0 := by simp [lower5, G5]

lemma lower5_fixed {f : Poly5s} (hf : IsZFree5 f) : lower5 f = f := by
  conv_rhs => rw [← f.support_sum_monomial_coeff]
  conv_lhs => rw [← f.support_sum_monomial_coeff, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [MvPolynomial.monomial_eq, map_mul,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
    Fin.prod_univ_five, hf m hm, pow_zero, mul_one]
  simp [lower5]

lemma forget_G5 (f : Poly5s) : IsZFree5 (lower5 f) ∧ G5 ∣ f - lower5 f := by
  induction f using MvPolynomial.induction_on with
  | C c => refine ⟨by simpa [lower5] using isZFree5_C c, by simp [lower5]⟩
  | add p q hp hq =>
    refine ⟨by rw [map_add]; exact isZFree5_add hp.1 hq.1, ?_⟩
    rw [map_add, show p + q - (lower5 p + lower5 q) = (p - lower5 p) + (q - lower5 q) by ring]
    exact dvd_add hp.2 hq.2
  | mul_X p i hp =>
    by_cases hi : i = 4
    · subst hi
      refine ⟨by rw [map_mul, show lower5 (MvPolynomial.X 4) = 0 from lower5_G5, mul_zero]; exact isZFree5_zero, ?_⟩
      rw [map_mul, show lower5 (MvPolynomial.X 4) = 0 from lower5_G5, mul_zero, sub_zero]; exact dvd_mul_left G5 p
    · have hXi : lower5 (MvPolynomial.X i) = MvPolynomial.X i := by fin_cases i <;> simp_all [lower5]
      have hzXi : IsZFree5 (MvPolynomial.X i) := fun m hm => by
        rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm
        simp [Finsupp.single_apply, hi]
      refine ⟨by rw [map_mul, hXi]; exact isZFree5_mul hp.1 hzXi, ?_⟩
      rw [map_mul, hXi, ← sub_mul]; exact dvd_mul_of_dvd_left hp.2 _

lemma clear_G5 {R : Poly5s} (hR : IsZFree5 R) (f : Poly5s) :
    ∃ d : ℕ, ∃ q : Poly5s, IsZFree5 q ∧ rel3 R ∣ sep3 R ^ d * f - q := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨0, MvPolynomial.C c, isZFree5_C c, by simp⟩
  | add p q hp hq =>
    obtain ⟨d1, q1, hq1, h1⟩ := hp
    obtain ⟨d2, q2, hq2, h2⟩ := hq
    refine ⟨d1 + d2, sep3 R ^ d2 * q1 + sep3 R ^ d1 * q2,
      isZFree5_add (isZFree5_mul (isZFree5_pow (isZFree5_sep3 hR) _) hq1)
        (isZFree5_mul (isZFree5_pow (isZFree5_sep3 hR) _) hq2), ?_⟩
    have heq : sep3 R ^ (d1 + d2) * (p + q) - (sep3 R ^ d2 * q1 + sep3 R ^ d1 * q2) =
        sep3 R ^ d2 * (sep3 R ^ d1 * p - q1) + sep3 R ^ d1 * (sep3 R ^ d2 * q - q2) := by
      rw [pow_add]; ring
    rw [heq]; exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
  | mul_X p i hp =>
    obtain ⟨d, q, hq, hd⟩ := hp
    by_cases hi : i = 4
    · subst hi
      refine ⟨d + 1, q * B3 R, isZFree5_mul hq (isZFree5_B3 hR), ?_⟩
      have heq : sep3 R ^ (d + 1) * (p * G5) - q * B3 R =
          (sep3 R ^ d * p - q) * (sep3 R * G5) + q * rel3 R := by
        rw [pow_succ]; unfold rel3; ring
      change rel3 R ∣ sep3 R ^ (d + 1) * (p * G5) - q * B3 R
      rw [heq]; exact dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_left _ _)
    · have hzXi : IsZFree5 (MvPolynomial.X i) := fun m hm => by
        rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm
        simp [Finsupp.single_apply, hi]
      refine ⟨d, q * MvPolynomial.X i, isZFree5_mul hq hzXi, ?_⟩
      rw [← mul_assoc, ← sub_mul]; exact dvd_mul_of_dvd_left hd _

/-- Saturation `satBy5 J a = { f | ∃ n, a^n * f ∈ J }` in `Poly5s`. -/
def satBy5 (J : Ideal Poly5s) (a : Poly5s) : Ideal Poly5s where
  carrier := {f | ∃ n : ℕ, a ^ n * f ∈ J}
  add_mem' := by
    rintro f g ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    rw [pow_add, mul_add]
    exact J.add_mem (by rw [mul_comm (a ^ n), mul_assoc]; exact J.mul_mem_left _ hn)
      (by rw [mul_assoc]; exact J.mul_mem_left _ hm)
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro c f ⟨n, hn⟩
    exact ⟨n, by rw [smul_eq_mul, mul_left_comm]; exact J.mul_mem_left c hn⟩

lemma le_satBy5 (J : Ideal Poly5s) (a : Poly5s) : J ≤ satBy5 J a :=
  fun f hf => ⟨0, by simpa using hf⟩

lemma not_mem_associatedPrimes_satBy5 (J : Ideal Poly5s) (a : Poly5s)
    {P : Ideal Poly5s} (hP : P ∈ associatedPrimes Poly5s (Poly5s ⧸ satBy5 J a)) : a ∉ P := by
  intro ha
  obtain ⟨hPprime, ⟨x, hx⟩⟩ := hP
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  have ha_rad : a ∈ (Submodule.colon (⊥ : Submodule Poly5s (Poly5s ⧸ satBy5 J a))
      {Ideal.Quotient.mk (satBy5 J a) f}).radical := hx ▸ ha
  obtain ⟨m, hm⟩ := ha_rad
  rw [Submodule.mem_colon_singleton] at hm
  have haf : a ^ m * f ∈ satBy5 J a := by
    change Ideal.Quotient.mk (satBy5 J a) (a ^ m * f) = 0 at hm
    exact Ideal.Quotient.eq_zero_iff_mem.mp hm
  obtain ⟨n, hn⟩ := haf
  have hf_sat : f ∈ satBy5 J a := ⟨n + m, by rw [pow_add, mul_assoc]; exact hn⟩
  have hx0 : Ideal.Quotient.mk (satBy5 J a) f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hf_sat
  have h1 : (1 : Poly5s) ∈ P := by
    rw [hx, hx0]
    exact ⟨1, by rw [pow_one, Submodule.mem_colon_singleton]; simp⟩
  exact hPprime.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)

/-- The `G5`-free part of an ideal `A : Ideal Poly5s` (`A ∩ BaseField[Y, Z, E, W]`, generated in `Poly5s`). -/
def zFreePart5 (A : Ideal Poly5s) : Ideal Poly5s :=
  Ideal.span {f : Poly5s | f ∈ A ∧ IsZFree5 f}

lemma zFreePart5_le (A : Ideal Poly5s) : zFreePart5 A ≤ A :=
  Ideal.span_le.mpr fun _ h => h.1

lemma mem_zFreePart5_of_zfree {A : Ideal Poly5s} {f : Poly5s} (hf : f ∈ A) (hz : IsZFree5 f) :
    f ∈ zFreePart5 A :=
  Ideal.subset_span ⟨hf, hz⟩

lemma zFreePart5_sup_G5 {A : Ideal Poly5s} (hG : G5 ∈ A) :
    zFreePart5 A ⊔ Ideal.span {G5} = A := by
  apply le_antisymm (sup_le (zFreePart5_le A) ((Ideal.span_singleton_le_iff_mem _).mpr hG))
  intro f hf
  obtain ⟨hlow, hdvd⟩ := forget_G5 f
  have hlowA : lower5 f ∈ A := by
    have hsub := Ideal.sub_mem A hf (Ideal.mem_of_dvd A hdvd hG)
    rwa [sub_sub_cancel] at hsub
  have heq : f = lower5 f + (f - lower5 f) := by ring
  rw [heq]
  exact Ideal.add_mem _ (Ideal.mem_sup_left (mem_zFreePart5_of_zfree hlowA hlow))
    (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr hdvd))

/-- Graph lift `entry5 A R = zFreePart5 A ⊔ ⟨rel3 R⟩` and its saturation `active5 A R`. -/
def entry5 (A : Ideal Poly5s) (R : Poly5s) : Ideal Poly5s :=
  zFreePart5 A ⊔ Ideal.span {rel3 R}

def active5 (A : Ideal Poly5s) (R : Poly5s) : Ideal Poly5s :=
  satBy5 (entry5 A R) (sep3 R)

lemma free_agree5 {E : Type*} [CommRing E] (π ρ : Poly5s →+* E)
    (hc : ∀ a, π (MvPolynomial.C a) = ρ (MvPolynomial.C a))
    (hx : ∀ i : Fin 5, i ≠ 4 → π (MvPolynomial.X i) = ρ (MvPolynomial.X i))
    {f : Poly5s} (hf : IsZFree5 f) : π f = ρ f := by
  rw [← f.support_sum_monomial_coeff, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [MvPolynomial.monomial_eq, map_mul, map_mul, hc,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
    Fin.prod_univ_five, hf m hm, pow_zero, mul_one]
  simp only [map_mul, map_pow, hx 0 (by decide), hx 1 (by decide), hx 2 (by decide), hx 3 (by decide)]

lemma lift_prime5 {R : Poly5s} (hR : IsZFree5 R) (A : Ideal Poly5s) [A.IsPrime]
    (hRA : R ∈ A) (hs : sep3 R ∉ A) :
    ∃ T : Ideal Poly5s, T.IsPrime ∧ entry5 A R ≤ T ∧ sep3 R ∉ T ∧
      ∀ f : Poly5s, IsZFree5 f → (f ∈ T ↔ f ∈ A) := by
  let E := FractionRing (Poly5s ⧸ A)
  let ρ : Poly5s →+* E := ((IsScalarTower.toAlgHom BaseField (Poly5s ⧸ A) E).comp
    (Ideal.Quotient.mkₐ BaseField A)).toRingHom
  have hrho : ∀ f : Poly5s, ρ f = 0 ↔ f ∈ A := fun f => by
    constructor
    · intro h0
      exact Ideal.Quotient.eq_zero_iff_mem.mp (IsFractionRing.injective (Poly5s ⧸ A) E
        (h0.trans (map_zero _).symm))
    · intro hf
      change algebraMap (Poly5s ⧸ A) E (Ideal.Quotient.mk A f) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero]
  let u := ρ (B3 R) / ρ (sep3 R)
  let π : Poly5s →+* E := MvPolynomial.eval₂Hom (ρ.comp MvPolynomial.C)
    ![ρ (MvPolynomial.X 0), ρ (MvPolynomial.X 1), ρ (MvPolynomial.X 2), ρ (MvPolynomial.X 3), u]
  have hπ : ∀ {f : Poly5s}, IsZFree5 f → π f = ρ f :=
    free_agree5 π ρ (fun a => by simp [π]) (fun i hi => by fin_cases i <;> simp_all [π])
  have hz : ρ (sep3 R) ≠ 0 := fun h => hs ((hrho _).mp h)
  have hw : π (sep3 R) ≠ 0 := by rw [hπ (isZFree5_sep3 hR)]; exact hz
  have hsub : entry5 A R ≤ RingHom.ker π := by
    refine sup_le (Ideal.span_le.mpr fun f hf => ?_) ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    · exact RingHom.mem_ker.mpr ((hπ hf.2).trans ((hrho f).mpr hf.1))
    · rw [RingHom.mem_ker, rel3, map_sub, map_mul, hπ (isZFree5_B3 hR), hπ (isZFree5_sep3 hR),
        show π G5 = u by simp [π, G5], sub_eq_zero]
      exact mul_div_cancel₀ _ hz
  exact ⟨RingHom.ker π, RingHom.ker_isPrime _, hsub, fun h => hw (RingHom.mem_ker.mp h),
    fun f hf => (RingHom.mem_ker).trans ((hπ hf).symm ▸ hrho f)⟩

lemma active5_le {A : Ideal Poly5s} {R : Poly5s} {Idl : Ideal Poly5s}
    (hp : Idl.IsPrime) (hs : sep3 R ∉ Idl) (hi : entry5 A R ≤ Idl) :
    active5 A R ≤ Idl := by
  rintro f ⟨n, hn⟩
  exact (hp.mem_or_mem (hi hn)).resolve_left fun h => hs (hp.mem_of_pow_mem n h)

lemma graph_le5 {R : Poly5s} (hR : IsZFree5 R) {A T Cp : Ideal Poly5s}
    (ht : entry5 A R ≤ T) (hc : entry5 A R ≤ Cp) (hp : Cp.IsPrime) (hs : sep3 R ∉ Cp)
    (hfree : ∀ q : Poly5s, IsZFree5 q → q ∈ T → q ∈ Cp) : T ≤ Cp := by
  intro f hf
  obtain ⟨d, q, hq, hd⟩ := clear_G5 hR f
  have hrel : rel3 R ∈ entry5 A R := Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  have hh := Ideal.mem_of_dvd (entry5 A R) hd hrel
  have hqT : q ∈ T := by
    have h := Ideal.sub_mem T (Ideal.mul_mem_left T (sep3 R ^ d) hf) (ht hh)
    rwa [sub_sub_cancel] at h
  have h := Ideal.add_mem Cp (hc hh) (hfree q hq hqT)
  rw [sub_add_cancel] at h
  exact (hp.mem_or_mem h).resolve_left fun e => hs (hp.mem_of_pow_mem d e)

lemma active5_properties {R : Poly5s} (hR : IsZFree5 R) {A : Ideal Poly5s} (hAp : A.IsPrime)
    (hRA : R ∈ A) (hs : sep3 R ∉ A) :
    (active5 A R).IsPrime ∧ sep3 R ∉ active5 A R ∧ (entry5 A R).IsMinimalPrime (active5 A R) ∧
      ∀ f : Poly5s, IsZFree5 f → (f ∈ active5 A R ↔ f ∈ A) := by
  let _ := hAp
  obtain ⟨T, hT, ht, hsT, hfree⟩ := lift_prime5 hR A hRA hs
  have heq : active5 A R = T := by
    apply le_antisymm (active5_le hT hsT ht)
    intro f hf
    obtain ⟨d, q, hq, hd⟩ := clear_G5 hR f
    have hrel : rel3 R ∈ entry5 A R := Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
    have hh := Ideal.mem_of_dvd (entry5 A R) hd hrel
    have hqT : q ∈ T := by
      have h := Ideal.sub_mem T (Ideal.mul_mem_left T (sep3 R ^ d) hf) (ht hh)
      rwa [sub_sub_cancel] at h
    have hqA : q ∈ A := (hfree q hq).mp hqT
    have hqEnt : q ∈ entry5 A R := Ideal.mem_sup_left (mem_zFreePart5_of_zfree hqA hq)
    refine ⟨d, ?_⟩
    have h := Ideal.add_mem (entry5 A R) hh hqEnt
    rwa [sub_add_cancel] at h
  rw [heq]
  refine ⟨hT, hsT, ⟨⟨hT, le_satBy5 _ _ |> fun h => heq ▸ h⟩, fun Q hQ hle => ?_⟩, hfree⟩
  exact heq ▸ active5_le hQ.1 (fun hm => hsT (hle hm)) hQ.2

lemma isZFree5_of_hasCap5BJ {b j : ℕ} {f : Poly5s} (h : HasCap5BJ f b j 0) : IsZFree5 f :=
  fun m hm => Nat.eq_zero_of_le_zero (h m hm).1

lemma isZFree5_emb45 (g : Poly4_0) : IsZFree5 (emb45 g) := by
  induction g using MvPolynomial.induction_on with
  | C c => rw [emb45_C]; exact isZFree5_C c
  | add a b ha hb => rw [map_add]; exact isZFree5_add ha hb
  | mul_X a i ha =>
    rw [map_mul, emb45_X]
    exact isZFree5_mul ha (fun m hm => by
      rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; fin_cases i <;> simp)

lemma poly5EquivPolyZ_emb45 (g : Poly4_0) : poly5EquivPolyZ (emb45 g) = Polynomial.C g := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [poly5EquivPolyZ, emb45]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | mul_X a i ha =>
    rw [map_mul, emb45_X, map_mul, ha, map_mul]
    congr 1; fin_cases i <;> simp [poly5EquivPolyZ]

lemma poly5EquivPolyZ_X4 : poly5EquivPolyZ G5 = Polynomial.X := by
  simp [poly5EquivPolyZ, G5]

lemma exists_emb45_of_isZFree5 {f : Poly5s} (hf : IsZFree5 f) : ∃ g : Poly4_0, emb45 g = f := by
  refine ⟨(poly5EquivPolyZ f).coeff 0, ?_⟩
  rw [emb45_coeff_poly5EquivPolyZ]
  ext m
  by_cases hm4 : m 4 = 0
  · rw [coeff_zCoeff5, ite_eq_left hm4, Finsupp.single_zero, add_zero]
  · rw [MvPolynomial.notMem_support_iff.mp (fun hm => hm4 (hf m hm))]
    exact MvPolynomial.notMem_support_iff.mp fun hm => hm4 (isZFree5_zCoeff5 0 f m hm)

/-- Polynomial-ring cylinder `zFreePart5 A` over a prime `A` (`G5 ∈ A`) is prime, `G5`-free,
and satisfies `dim(zFreePart5 A) = dim(A) + 1`. -/
lemma zFreePart5_isPrime_and_dim {A : Ideal Poly5s} (hAp : A.IsPrime) (hG : G5 ∈ A) :
    (zFreePart5 A).IsPrime ∧
      (∀ f : Poly5s, IsZFree5 f → (f ∈ zFreePart5 A ↔ f ∈ A)) ∧
      (MvPolynomial.affineHilbertPolynomial (zFreePart5 A)).natDegree =
        (MvPolynomial.affineHilbertPolynomial A).natDegree + 1 := by
  have hpoly_eq : ∀ f : Poly5s, f ∈ zFreePart5 A ↔
      ∀ k : ℕ, (poly5EquivPolyZ f).coeff k ∈ A.comap emb45.toRingHom := by
    intro f
    have hmem_emb : ∀ g : Poly4_0, g ∈ A.comap emb45.toRingHom → emb45 g ∈ zFreePart5 A := fun g hg =>
      mem_zFreePart5_of_zfree hg (isZFree5_emb45 g)
    have hmon : ∀ (g : Poly4_0) (k : ℕ),
        poly5EquivPolyZ.symm (Polynomial.monomial k g) = emb45 g * G5 ^ k := fun g k => by
      apply poly5EquivPolyZ.injective
      rw [AlgEquiv.apply_symm_apply, map_mul, map_pow, poly5EquivPolyZ_emb45, poly5EquivPolyZ_X4,
        Polynomial.C_mul_X_pow_eq_monomial]
    constructor
    · intro hf
      refine Submodule.span_induction (p := fun u _ => ∀ k : ℕ, (poly5EquivPolyZ u).coeff k ∈ A.comap emb45.toRingHom)
        ?_ ?_ ?_ ?_ hf
      · rintro u ⟨huA, huz⟩ k
        obtain ⟨u4, rfl⟩ := exists_emb45_of_isZFree5 huz
        rw [poly5EquivPolyZ_emb45, Polynomial.coeff_C]
        split_ifs
        · exact huA
        · exact Ideal.zero_mem _
      · intro k; simp
      · intro x y _ _ hx hy k; rw [map_add, Polynomial.coeff_add]; exact Ideal.add_mem _ (hx k) (hy k)
      · intro c x _ hx k
        rw [smul_eq_mul, map_mul, Polynomial.coeff_mul]
        exact Ideal.sum_mem _ fun p _ => Ideal.mul_mem_left _ _ (hx p.2)
    · intro hk
      have hdecomp : f = ∑ k ∈ (poly5EquivPolyZ f).support, emb45 ((poly5EquivPolyZ f).coeff k) * G5 ^ k := by
        conv_lhs => rw [← poly5EquivPolyZ.symm_apply_apply f, (poly5EquivPolyZ f).as_sum_support, map_sum]
        exact Finset.sum_congr rfl fun k _ => hmon _ k
      rw [hdecomp]
      exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ (hmem_emb _ (hk k))
  let A4 : Ideal Poly4_0 := A.comap emb45.toRingHom
  have hA4_prime : A4.IsPrime := hAp.comap _
  haveI := hA4_prime
  have hmap_ker : zFreePart5 A = RingHom.ker
      ((Polynomial.mapRingHom (Ideal.Quotient.mk A4)).comp poly5EquivPolyZ.toRingHom) := by
    ext f
    rw [RingHom.mem_ker, RingHom.comp_apply, Polynomial.coe_mapRingHom]
    constructor
    · intro hf; ext k; simp only [Polynomial.coeff_map, Polynomial.coeff_zero, Ideal.Quotient.eq_zero_iff_mem]
      exact (hpoly_eq f).mp hf k
    · intro hf; apply (hpoly_eq f).mpr; intro k
      have hk := congrArg (fun p : Polynomial (Poly4_0 ⧸ A4) => p.coeff k) hf
      simp only [Polynomial.coeff_map, Polynomial.coeff_zero, Ideal.Quotient.eq_zero_iff_mem, A4] at hk
      exact hk
  have hprime : (zFreePart5 A).IsPrime := by
    rw [hmap_ker]
    have : IsDomain (Polynomial (Poly4_0 ⧸ A4)) := inferInstance
    exact RingHom.ker_isPrime _
  have hzf : ∀ f : Poly5s, IsZFree5 f → (f ∈ zFreePart5 A ↔ f ∈ A) := fun f hf =>
    ⟨fun h => zFreePart5_le A h, fun h => mem_zFreePart5_of_zfree h hf⟩
  have hG_not : G5 ∉ zFreePart5 A := by
    intro hmem
    have h1 := (hpoly_eq G5).mp hmem 1
    rw [poly5EquivPolyZ_X4, Polynomial.coeff_X_one] at h1
    exact hA4_prime.ne_top (Ideal.eq_top_of_isUnit_mem A4 h1 isUnit_one)
  have hmin : (zFreePart5 A ⊔ Ideal.span {G5}).IsMinimalPrime A := by
    rw [zFreePart5_sup_G5 hG]
    exact ⟨⟨hAp, le_rfl⟩, fun _ hQ hle => hQ.2⟩
  have hdim := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one (P := zFreePart5 A) hG_not hmin
  exact ⟨hprime, hzf, hdim.symm⟩

lemma rel3_not_mem_zFreePart5 {R : Poly5s} (hR : IsZFree5 R) {A : Ideal Poly5s}
    (hAp : A.IsPrime) (hG : G5 ∈ A) (hs : sep3 R ∉ A) :
    rel3 R ∉ zFreePart5 A := by
  intro hmem
  have hzf := (zFreePart5_isPrime_and_dim hAp hG).2.1
  have hpoly : ∀ k : ℕ, (poly5EquivPolyZ (rel3 R)).coeff k ∈ A.comap emb45.toRingHom := by
    have : ∀ f ∈ zFreePart5 A, ∀ k : ℕ, (poly5EquivPolyZ f).coeff k ∈ A.comap emb45.toRingHom := by
      intro f hf
      refine Submodule.span_induction (p := fun u _ => ∀ k : ℕ, (poly5EquivPolyZ u).coeff k ∈ A.comap emb45.toRingHom)
        ?_ ?_ ?_ ?_ hf
      · rintro u ⟨huA, huz⟩ k
        obtain ⟨u4, rfl⟩ := exists_emb45_of_isZFree5 huz
        rw [poly5EquivPolyZ_emb45, Polynomial.coeff_C]
        split_ifs
        · exact huA
        · exact Ideal.zero_mem _
      · intro k; simp
      · intro x y _ _ hx hy k; rw [map_add, Polynomial.coeff_add]; exact Ideal.add_mem _ (hx k) (hy k)
      · intro c x _ hx k
        rw [smul_eq_mul, map_mul, Polynomial.coeff_mul]
        exact Ideal.sum_mem _ fun p _ => Ideal.mul_mem_left _ _ (hx p.2)
    exact this _ hmem
  obtain ⟨s4, hs4⟩ := exists_emb45_of_isZFree5 (isZFree5_sep3 hR)
  obtain ⟨b4, hb4⟩ := exists_emb45_of_isZFree5 (isZFree5_B3 hR)
  have h1 := hpoly 1
  rw [rel3, ← hs4, ← hb4, map_sub, map_mul, poly5EquivPolyZ_emb45, poly5EquivPolyZ_emb45,
    poly5EquivPolyZ_X4] at h1
  simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
    ite_true, show (1 : ℕ) ≠ 0 by decide, ite_false, sub_zero] at h1
  exact hs (hs4 ▸ h1)

/-- Polymorphic length-1 local saturation lemma. -/
private lemma exists_mul_mem_of_length5_eq_one {J Crv : Ideal Poly5s} (hC : Crv.IsPrime)
    (hlen : LengthAt5 J Crv hC = 1) {f : Poly5s} (hfC : f ∈ Crv) :
    ∃ s : Poly5s, s ∉ Crv ∧ s * f ∈ J := by
  haveI := hC
  let JA : Ideal (Localization.AtPrime Crv) := J.map (algebraMap Poly5s (Localization.AtPrime Crv))
  have hsimple : IsSimpleModule (Localization.AtPrime Crv) (Localization.AtPrime Crv ⧸ JA) :=
    Module.length_eq_one_iff.mp hlen
  have hJA_max : JA.IsMaximal := by
    rw [Ideal.isMaximal_def]; exact isSimpleModule_iff_isCoatom.mp hsimple
  have hJA_eq : JA = IsLocalRing.maximalIdeal (Localization.AtPrime Crv) :=
    IsLocalRing.eq_maximalIdeal hJA_max
  have hC_map : Crv.map (algebraMap Poly5s (Localization.AtPrime Crv)) = JA :=
    (Localization.AtPrime.map_eq_maximalIdeal (I := Crv)).trans hJA_eq.symm
  have hf_JA : algebraMap Poly5s (Localization.AtPrime Crv) f ∈ JA :=
    hC_map ▸ Ideal.mem_map_of_mem _ hfC
  obtain ⟨⟨⟨j, hxJ⟩, s⟩, heq⟩ :=
    (IsLocalization.mem_map_algebraMap_iff Crv.primeCompl (Localization.AtPrime Crv)).mp hf_JA
  have hEq : algebraMap Poly5s (Localization.AtPrime Crv) (f * s.1) =
      algebraMap Poly5s (Localization.AtPrime Crv) j := by rw [map_mul]; exact heq
  obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists Crv.primeCompl (Localization.AtPrime Crv)).mp hEq
  refine ⟨t.1 * s.1, fun hmem => (hC.mem_or_mem hmem).elim t.2 s.2, ?_⟩
  have : (t.1 * s.1) * f = t.1 * j := by linear_combination ht
  rw [this]; exact Ideal.mul_mem_left J t.1 hxJ

/-- Graph-lifted curve locus `active5 A R ⊔ ⟨raised3 R j⟩` and projected locus `A ⊔ ⟨num3 R (j+1)⟩`. -/
abbrev locus5 (A : Ideal Poly5s) (R : Poly5s) (j : ℕ) : Ideal Poly5s :=
  active5 A R ⊔ Ideal.span {raised3 R j}

abbrev oldLocus5 (A : Ideal Poly5s) (R : Poly5s) (j : ℕ) : Ideal Poly5s :=
  A ⊔ Ideal.span {num3 R (j + 1)}

abbrev project5 (Crv : Ideal Poly5s) : Ideal Poly5s := Crv.comap lower5.toRingHom

lemma proj5_mem {Crv : Ideal Poly5s} {f : Poly5s} (hf : IsZFree5 f) :
    f ∈ project5 Crv ↔ f ∈ Crv := by
  change lower5 f ∈ Crv ↔ _; rw [lower5_fixed hf]

lemma lower5_flow3 {R : Poly5s} (hR : IsZFree5 R) (f : Poly5s) :
    lower5 (flow3 R f) = flow3 R (lower5 f) := by
  obtain ⟨hf, t, ht⟩ := forget_G5 f
  have e := congrArg (fun u => lower5 (flow3 R u)) (show f = lower5 f + G5 * t by rw [← ht]; ring)
  rw [flow3_add, flow3_mul, flow3_G5, mul_zero, add_zero, map_add, map_mul, lower5_G5,
    zero_mul, add_zero, lower5_fixed (isZFree5_flow3 hR hf)] at e
  exact e

lemma W3_entry5 {A : Ideal Poly5s} {R : Poly5s} (hR : IsZFree5 R)
    (hflowA : ∀ f ∈ A, flow3 R f ∈ A) (f : Poly5s) (hf : f ∈ entry5 A R) :
    W3 R f ∈ entry5 A R := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hf
  rw [W3_add]
  refine Ideal.add_mem _ ?_ ?_
  · refine Submodule.span_induction (p := fun w _ => W3 R w ∈ entry5 A R) ?_ ?_ ?_ ?_ hu
    · rintro w ⟨hwA, hwz⟩
      rw [W3_old R hwz]
      exact Ideal.add_mem _
        (Ideal.mem_sup_left (mem_zFreePart5_of_zfree (hflowA w hwA) (isZFree5_flow3 hR hwz)))
        (Ideal.mul_mem_right _ _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
    · rw [W3_zero]; exact Ideal.zero_mem _
    · intro x y _ _ hx hy; rw [W3_add]; exact Ideal.add_mem _ hx hy
    · intro c x hx_mem hx
      rw [smul_eq_mul, W3_mul]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ c hx)
        (Ideal.mul_mem_right _ _ (Ideal.mem_sup_left hx_mem))
  · obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hv
    rw [W3_mul, W3_rel3 hR, mul_zero, add_zero]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))


lemma W3_active5 {A : Ideal Poly5s} {R : Poly5s} (hR : IsZFree5 R)
    (hflowA : ∀ f ∈ A, flow3 R f ∈ A) {Crv : Ideal Poly5s} (hp : Crv.IsPrime)
    (hs : sep3 R ∉ Crv) (hi : active5 A R ≤ Crv) (f : Poly5s) (hf : f ∈ active5 A R) :
    W3 R f ∈ Crv := by
  obtain ⟨n, hn⟩ := show f ∈ active5 A R from hf
  have hw := hi (le_satBy5 _ _ (W3_entry5 hR hflowA _ hn))
  rw [W3_mul] at hw
  have hw' := Ideal.sub_mem Crv hw (Ideal.mul_mem_right (W3 R (sep3 R ^ n)) Crv (hi hf))
  rw [add_sub_cancel_right] at hw'
  exact (hp.mem_or_mem hw').resolve_left fun h => hs (hp.mem_of_pow_mem _ h)

lemma W3_stable5 {A : Ideal Poly5s} {R : Poly5s} (hR : IsZFree5 R)
    (hflowA : ∀ f ∈ A, flow3 R f ∈ A) {Crv : Ideal Poly5s} (hp : Crv.IsPrime)
    (hs : sep3 R ∉ Crv) {j : ℕ} (hJ : locus5 A R j ≤ Crv)
    (hlen : LengthAt5 (locus5 A R j) Crv hp = 1) (hnext : raised3 R (j + 1) ∈ Crv) :
    ∀ f ∈ Crv, W3 R f ∈ Crv := by
  have hj : raised3 R j ∈ Crv := hJ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  have hw : W3 R (raised3 R j) ∈ Crv := by
    rw [W3_raised3]
    exact Ideal.add_mem Crv hnext (Ideal.mul_mem_left _ _ hj)
  intro f hf
  obtain ⟨s, hns, hm⟩ := exists_mul_mem_of_length5_eq_one hp hlen hf
  have hv : W3 R (s * f) ∈ Crv := by
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hm
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hv
    rw [← huv, W3_add, W3_mul]
    exact Ideal.add_mem Crv (W3_active5 hR hflowA hp hs (le_sup_left.trans hJ) u hu)
      (Ideal.add_mem Crv (Ideal.mul_mem_right _ Crv hj) (Ideal.mul_mem_left Crv _ hw))
  rw [W3_mul] at hv
  have he := Ideal.sub_mem Crv hv (Ideal.mul_mem_right (W3 R s) Crv hf)
  rw [add_sub_cancel_right] at he
  exact (hp.mem_or_mem he).resolve_left hns

lemma lift_iff5 {R : Poly5s} (hR : IsZFree5 R) {Crv : Ideal Poly5s} (hp : Crv.IsPrime)
    (he : rel3 R ∈ Crv) (hs : sep3 R ∉ Crv) (j : ℕ) :
    num3 R (j + 1) ∈ Crv ↔ raised3 R j ∈ Crv := by
  have hm := lift_mod3 hR he j
  constructor
  · intro h
    have e := Ideal.sub_mem Crv h hm
    rw [sub_sub_cancel] at e
    exact (hp.mem_or_mem e).resolve_left fun h' => hs (hp.mem_of_pow_mem _ h')
  · intro h
    have e := Ideal.add_mem Crv hm (Ideal.mul_mem_left Crv (sep3 R ^ (j + 1)) h)
    rwa [sub_add_cancel] at e

lemma project5_flow {R : Poly5s} (hR : IsZFree5 R) {Crv : Ideal Poly5s} (he : rel3 R ∈ Crv)
    (hw : ∀ f ∈ Crv, W3 R f ∈ Crv) :
    ∀ f ∈ project5 Crv, flow3 R f ∈ project5 Crv := by
  intro f hf
  change lower5 (flow3 R f) ∈ Crv
  rw [lower5_flow3 hR]
  have hv := hw (lower5 f) hf
  rw [W3_old R (forget_G5 f).1] at hv
  have hm := Ideal.sub_mem Crv hv (Ideal.mul_mem_right (sep3 (lower5 f)) Crv he)
  rwa [add_sub_cancel_right] at hm

lemma project5_min {A : Ideal Poly5s} {R : Poly5s} (hR : IsZFree5 R) (hAp : A.IsPrime)
    (hG : G5 ∈ A) (hRA : R ∈ A) (hsA : sep3 R ∉ A) {Crv : Ideal Poly5s} {j : ℕ}
    (hC : (locus5 A R j).IsMinimalPrime Crv) (hs : sep3 R ∉ Crv) :
    (oldLocus5 A R j).IsMinimalPrime (project5 Crv) := by
  have he : entry5 A R ≤ Crv := (le_satBy5 _ _).trans (le_sup_left.trans hC.1.2)
  have hq : raised3 R j ∈ Crv := hC.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  have hnum := isZFree5_num3 hR (j + 1)
  have hp : (project5 Crv).IsPrime := hC.isPrime.comap _
  refine ⟨⟨hp, sup_le ?_ ?_⟩, ?_⟩
  · rw [← zFreePart5_sup_G5 hG]
    refine sup_le ?_ ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    · refine Ideal.span_le.mpr fun f hf => ?_
      exact (proj5_mem hf.2).mpr (he (Ideal.mem_sup_left (mem_zFreePart5_of_zfree hf.1 hf.2)))
    · change lower5 G5 ∈ Crv; rw [lower5_G5]; exact Crv.zero_mem
  · exact (Ideal.span_singleton_le_iff_mem _).mpr
      ((proj5_mem hnum).mpr ((lift_iff5 hR hC.isPrime
        (he (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))) hs j).mpr hq))
  · intro T ht hsub
    let _ : T.IsPrime := ht.1
    have hAT : A ≤ T := le_sup_left.trans ht.2
    have hRT : R ∈ T := hAT hRA
    have hGT : G5 ∈ T := hAT hG
    have hsT : sep3 R ∉ T := fun h => hs ((proj5_mem (isZFree5_sep3 hR)).mp (hsub h))
    obtain ⟨U, hU, hu, hsU, hfree⟩ := lift_prime5 hR T hRT hsT
    have hAent_U : entry5 A R ≤ U :=
      (sup_le (Ideal.span_le.mpr (by rintro f ⟨hfA, hfz⟩; exact Ideal.mem_sup_left (mem_zFreePart5_of_zfree (hAT hfA) hfz)))
        le_sup_right).trans hu
    have huC : U ≤ Crv := graph_le5 hR hAent_U he hC.isPrime hs
      (fun f hf hm => (proj5_mem hf).mp (hsub ((hfree f hf).mp hm)))
    have hl : locus5 A R j ≤ U := by
      refine sup_le (active5_le hU hsU hAent_U) ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
      apply (lift_iff5 hR hU (hAent_U (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))) hsU j).mp
      exact (hfree _ hnum).mpr (ht.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
    have hcu := hC.2 ⟨hU, hl⟩ huC
    intro f hf
    obtain ⟨hq', hd⟩ := forget_G5 f
    have hm := Ideal.add_mem T (Ideal.mem_of_dvd T hd hGT) ((hfree _ hq').mp (hcu hf))
    rwa [sub_add_cancel] at hm

lemma project5_point {p : Polynomial L} {Crv : Ideal Poly5s} (hC : Crv ≤ pointKer5 (jump5 p)) :
    project5 Crv ≤ pointKer5 (polyJetPoint5 p) := by
  intro f hf
  obtain ⟨hq, hd⟩ := forget_G5 f
  have hl : lower5 f ∈ pointKer5 (jump5 p) := hC hf
  have he : MvPolynomial.eval (jump5 p) (lower5 f) = 0 := RingHom.mem_ker.mp hl
  rw [old_eval5 hq] at he
  have hg : G5 ∈ pointKer5 (polyJetPoint5 p) := RingHom.mem_ker.mpr (by
    change MvPolynomial.eval (polyJetPoint5 p) G5 = 0; simp [G5, polyJetPoint5])
  have hm := Ideal.add_mem _ (Ideal.mem_of_dvd _ hd hg) (RingHom.mem_ker.mpr he)
  rwa [sub_add_cancel] at hm

/-! #### Finite-Length Local Annihilation, Iterated Flow Dichotomy & `2 x 2` Jacobian `jacEW` Criterion -/

/-- If `A` is a minimal prime of `J` with finite length `L = (LengthAt5 J A hAp).toNat`, then
for every `h ∈ A` there exists `s ∉ A` with `s * h ^ L ∈ J`. -/
lemma exists_mul_pow_mem_of_length5 {J A : Ideal Poly5s} (hAp : A.IsPrime)
    (hfin : LengthAt5 J A hAp ≠ ⊤) {h : Poly5s} (hh : h ∈ A) :
    ∃ s : Poly5s, s ∉ A ∧ s * h ^ (LengthAt5 J A hAp).toNat ∈ J := by
  haveI := hAp
  let R_A := Localization.AtPrime A
  let ι : Poly5s →+* R_A := algebraMap Poly5s R_A
  let JA : Ideal R_A := J.map ι
  let mA : Ideal R_A := IsLocalRing.maximalIdeal R_A
  have hFL : IsFiniteLength R_A (R_A ⧸ JA) := Module.length_ne_top_iff.mp hfin
  obtain ⟨s, hs_bot, hs_top⟩ := isFiniteLength_iff_exists_compositionSeries.mp hFL
  have hs_len : (s.length : ℕ∞) = LengthAt5 J A hAp := Module.length_compositionSeries s hs_bot hs_top
  have hL : s.length = (LengthAt5 J A hAp).toNat := by rw [← hs_len]; simp
  have hstep : ∀ (i : Fin s.length) (a : R_A), a ∈ mA → ∀ x ∈ s i.succ, a • x ∈ s i.castSucc := by
    intro i a ha x hx
    by_contra hnot
    have hcov : s i.castSucc ⋖ s i.succ := s.step i
    have hlt : s i.castSucc < s i.castSucc ⊔ Submodule.span R_A {a • x} := by
      refine lt_of_le_of_ne le_sup_left fun heq => hnot ?_
      rw [heq]; exact Submodule.mem_sup_right (Submodule.subset_span rfl)
    have hle : s i.castSucc ⊔ Submodule.span R_A {a • x} ≤ s i.succ :=
      sup_le hcov.le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ((s i.succ).smul_mem a hx)))
    have heq_top : s i.castSucc ⊔ Submodule.span R_A {a • x} = s i.succ :=
      (hcov.eq_or_eq hlt.le hle).resolve_left hlt.ne'
    have hx_mem : x ∈ s i.castSucc ⊔ Submodule.span R_A {a • x} := heq_top ▸ hx
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hx_mem
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
    have hsub : (1 - r * a) • x = y := by
      rw [sub_smul, one_smul, mul_smul]
      exact sub_eq_of_eq_add hyz.symm
    have hra : r * a ∈ mA := Ideal.mul_mem_left mA r ha
    have hu : IsUnit (1 - r * a) := by
      by_contra hnu
      have h1ra : 1 - r * a ∈ mA := (IsLocalRing.mem_maximalIdeal (1 - r * a)).mpr hnu
      have h1 : (1 : R_A) ∈ mA := by
        have := mA.add_mem h1ra hra; rwa [sub_add_cancel] at this
      exact (IsLocalRing.maximalIdeal.isMaximal R_A).ne_top (Ideal.eq_top_of_isUnit_mem mA h1 isUnit_one)
    obtain ⟨u, hu_eq⟩ := hu
    have hx_in : x ∈ s i.castSucc := by
      have h1 : ((u⁻¹ : R_Aˣ) : R_A) • ((1 - r * a) • x) ∈ s i.castSucc := by
        rw [hsub]; exact (s i.castSucc).smul_mem _ hy
      rwa [smul_smul, ← hu_eq, Units.inv_mul, one_smul] at h1
    exact hnot ((s i.castSucc).smul_mem a hx_in)
  have hpow_step : ∀ k : ℕ, k ≤ s.length → ∀ a ∈ mA, ∀ x : R_A ⧸ JA,
      a ^ k • x ∈ s ⟨s.length - k, by omega⟩ := by
    intro k
    induction k with
    | zero =>
      intro _ _ _ x
      simp only [Nat.sub_zero]
      have hlast : s ⟨s.length, Nat.lt_succ_self _⟩ = ⊤ := hs_top
      rw [hlast]; trivial
    | succ k ih =>
      intro hk a ha x
      have hx' : a ^ k • x ∈ s ⟨s.length - k, by omega⟩ := ih (by omega) a ha x
      let idx : Fin s.length := ⟨s.length - (k + 1), by omega⟩
      have hsucc : idx.succ = ⟨s.length - k, by omega⟩ := by ext; dsimp [idx]; omega
      have hcast : idx.castSucc = ⟨s.length - (k + 1), by omega⟩ := by ext; rfl
      rw [pow_succ', mul_smul, ← hcast]
      exact hstep idx a ha (a ^ k • x) (hsucc ▸ hx')
  have hh_mA : ι h ∈ mA := by
    dsimp only [mA]
    rw [← Localization.AtPrime.map_eq_maximalIdeal (I := A)]
    exact Ideal.mem_map_of_mem ι hh
  have hzero : ι h ^ s.length • (1 : R_A ⧸ JA) = 0 := by
    have hmem := hpow_step s.length le_rfl (ι h) hh_mA 1
    have h0 : s ⟨s.length - s.length, by omega⟩ = ⊥ := by
      simp only [Nat.sub_self]; exact hs_bot
    rw [h0, Submodule.mem_bot] at hmem
    exact hmem
  have hmemJA : ι (h ^ s.length) ∈ JA := by
    rw [map_pow]
    have hq : Ideal.Quotient.mk JA (ι h ^ s.length) = 0 := by
      have h1 : ι h ^ s.length • (Ideal.Quotient.mkₐ R_A JA 1) = 0 := hzero
      rw [← map_smul, smul_eq_mul, mul_one] at h1
      exact h1
    exact Ideal.Quotient.eq_zero_iff_mem.mp hq
  obtain ⟨⟨⟨j, hj⟩, t⟩, heq⟩ := (IsLocalization.mem_map_algebraMap_iff A.primeCompl R_A).mp hmemJA
  have hEq : ι (h ^ s.length * t.1) = ι j := by rw [map_mul]; exact heq
  obtain ⟨u, hu⟩ := (IsLocalization.eq_iff_exists A.primeCompl R_A).mp hEq
  refine ⟨u.1 * t.1, fun hmem => (hAp.mem_or_mem hmem).elim u.2 t.2, ?_⟩
  rw [← hL]
  have : u.1 * t.1 * h ^ s.length = u.1 * j := by linear_combination hu
  rw [this]; exact Ideal.mul_mem_left J u.1 hj

lemma flow3_iter_add (R : Poly5s) : ∀ (n : ℕ) (f g : Poly5s),
    (flow3 R)^[n] (f + g) = (flow3 R)^[n] f + (flow3 R)^[n] g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      flow3_iter_add R n f g, flow3_add]

lemma flow3_iter_zero (R : Poly5s) : ∀ n : ℕ, (flow3 R)^[n] 0 = 0
  | 0 => rfl
  | n + 1 => by rw [Function.iterate_succ_apply', flow3_iter_zero R n, flow3_zero]

lemma flow3_iter_natCast_mul (R : Poly5s) : ∀ (n k : ℕ) (f : Poly5s),
    (flow3 R)^[n] ((k : Poly5s) * f) = (k : Poly5s) * (flow3 R)^[n] f
  | 0, _, _ => rfl
  | n + 1, k, f => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', flow3_iter_natCast_mul R n k f,
      flow3_mul, show (k : Poly5s) = MvPolynomial.C (k : BaseField) by simp, flow3_C,
      show dX (k : BaseField) = 0 by
        have h : (k : BaseField) = algebraMap (Polynomial L) BaseField (Polynomial.C (k : L)) := by simp
        rw [h, dX_C],
      map_zero, mul_zero, mul_zero, add_zero]

lemma flow3_iter_leibniz (R : Poly5s) : ∀ (n : ℕ) (u v : Poly5s),
    (flow3 R)^[n] (u * v) =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : Poly5s) * (flow3 R)^[i] u * (flow3 R)^[n - i] v
  | 0, u, v => by simp
  | n + 1, u, v => by
    rw [Function.iterate_succ_apply', flow3_iter_leibniz R n u v]
    have hsum_flow : ∀ (s : Finset ℕ) (F : ℕ → Poly5s),
        flow3 R (∑ i ∈ s, F i) = ∑ i ∈ s, flow3 R (F i) := by
      classical
      intro s F; induction s using Finset.induction_on with
      | empty => simpa using flow3_zero R
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, flow3_add, ih]
    rw [hsum_flow]
    have hterm : ∀ i ∈ Finset.range (n + 1),
        flow3 R ((n.choose i : Poly5s) * (flow3 R)^[i] u * (flow3 R)^[n - i] v) =
          (n.choose i : Poly5s) * (flow3 R)^[i + 1] u * (flow3 R)^[n - i] v +
          (n.choose i : Poly5s) * (flow3 R)^[i] u * (flow3 R)^[n - i + 1] v := fun i _ => by
      rw [mul_assoc, flow3_mul, show (n.choose i : Poly5s) = MvPolynomial.C (n.choose i : BaseField) by simp,
        flow3_C, show dX (n.choose i : BaseField) = 0 by
          have h : (n.choose i : BaseField) = algebraMap (Polynomial L) BaseField (Polynomial.C (n.choose i : L)) := by simp
          rw [h, dX_C],
        map_zero, mul_zero, mul_zero, add_zero, flow3_mul,
        ← Function.iterate_succ_apply' (flow3 R) i u, ← Function.iterate_succ_apply' (flow3 R) (n - i) v]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hS1 : ∑ i ∈ Finset.range (n + 1), (n.choose i : Poly5s) * (flow3 R)^[i + 1] u * (flow3 R)^[n - i] v =
        ∑ j ∈ Finset.range (n + 2),
          (if j = 0 then (0 : Poly5s) else (n.choose (j - 1) : Poly5s) * (flow3 R)^[j] u * (flow3 R)^[n + 1 - j] v) := by
      conv_rhs => rw [Finset.sum_range_succ', ite_eq_left rfl, add_zero]
      refine Finset.sum_congr rfl fun i _ => by simp
    have hS2 : ∑ i ∈ Finset.range (n + 1), (n.choose i : Poly5s) * (flow3 R)^[i] u * (flow3 R)^[n - i + 1] v =
        ∑ j ∈ Finset.range (n + 2),
          (if j = n + 1 then (0 : Poly5s) else (n.choose j : Poly5s) * (flow3 R)^[j] u * (flow3 R)^[n + 1 - j] v) := by
      conv_rhs => rw [Finset.sum_range_succ, ite_eq_left rfl, add_zero]
      refine Finset.sum_congr rfl fun i hi => by
        have hlt : i < n + 1 := Finset.mem_range.mp hi
        rw [ite_eq_right (by omega), show n - i + 1 = n + 1 - i by omega]
    rw [hS1, hS2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    cases j with
    | zero => simp
    | succ j =>
      by_cases hjn : j = n
      · subst hjn; simp
      · rw [ite_eq_right (Nat.succ_ne_zero j), ite_eq_right (by omega), Nat.succ_sub_one,
          Nat.choose_succ_succ, Nat.cast_add]; ring

lemma flow3_iter_pow_sub_factorial_mem {R : Poly5s} {A : Ideal Poly5s} {h : Poly5s} (hh : h ∈ A) :
    ∀ n : ℕ, (∀ j < n, (flow3 R)^[j] (h ^ n) ∈ A) ∧
      (flow3 R)^[n] (h ^ n) - (n.factorial : Poly5s) * (flow3 R h) ^ n ∈ A
  | 0 => ⟨fun _ hj => (Nat.not_lt_zero _ hj).elim, by simp⟩
  | n + 1 => by
    obtain ⟨ih_lt, ih_eq⟩ := flow3_iter_pow_sub_factorial_mem hh n
    constructor
    · intro j hj
      rw [pow_succ', flow3_iter_leibniz]
      refine Ideal.sum_mem A fun i hi => ?_
      have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      cases i with
      | zero =>
        simp only [Function.iterate_zero, id_eq]
        exact Ideal.mul_mem_right _ A (Ideal.mul_mem_left A _ hh)
      | succ i =>
        exact Ideal.mul_mem_left A _ (ih_lt (j - (i + 1)) (by omega))
    · rw [pow_succ', flow3_iter_leibniz, Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Function.iterate_zero, id_eq, Nat.sub_zero]
      have h0 : h * (flow3 R)^[n + 1] (h ^ n) ∈ A := Ideal.mul_mem_right _ A hh
      rw [Finset.sum_range_succ']
      simp only [Nat.zero_add, Nat.choose_one_right, Function.iterate_one, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      have htail : ∑ k ∈ Finset.range n,
          ((n + 1).choose (k + 1 + 1) : Poly5s) * (flow3 R)^[k + 1 + 1] h * (flow3 R)^[n - (k + 1)] (h ^ n) ∈ A :=
        Ideal.sum_mem A fun k hk => Ideal.mul_mem_left A _ (ih_lt (n - (k + 1)) (by have := Finset.mem_range.mp hk; omega))
      have hmain : ((n + 1 : ℕ) : Poly5s) * flow3 R h * (flow3 R)^[n] (h ^ n) -
          ((n + 1).factorial : Poly5s) * (flow3 R h) ^ (n + 1) ∈ A := by
        have heq : ((n + 1 : ℕ) : Poly5s) * flow3 R h * (flow3 R)^[n] (h ^ n) -
            ((n + 1).factorial : Poly5s) * (flow3 R h) ^ (n + 1) =
            ((n + 1 : ℕ) : Poly5s) * flow3 R h *
              ((flow3 R)^[n] (h ^ n) - (n.factorial : Poly5s) * (flow3 R h) ^ n) := by
          rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']; ring
        rw [heq]; exact Ideal.mul_mem_left A _ ih_eq
      have htotal : (∑ k ∈ Finset.range n,
            ((n + 1).choose (k + 1 + 1) : Poly5s) * (flow3 R)^[k + 1 + 1] h * (flow3 R)^[n - (k + 1)] (h ^ n)) +
          ((n + 1 : ℕ) : Poly5s) * flow3 R h * (flow3 R)^[n] (h ^ n) + h * (flow3 R)^[n + 1] (h ^ n) -
          ((n + 1).factorial : Poly5s) * (flow3 R h) ^ (n + 1) =
          (∑ k ∈ Finset.range n,
            ((n + 1).choose (k + 1 + 1) : Poly5s) * (flow3 R)^[k + 1 + 1] h * (flow3 R)^[n - (k + 1)] (h ^ n)) +
          h * (flow3 R)^[n + 1] (h ^ n) +
          (((n + 1 : ℕ) : Poly5s) * flow3 R h * (flow3 R)^[n] (h ^ n) -
            ((n + 1).factorial : Poly5s) * (flow3 R h) ^ (n + 1)) := by ring
      rw [htotal]
      exact Ideal.add_mem A (Ideal.add_mem A htail h0) hmain

/-- **Iterated-Flow Trichotomy on `staticCI5 R S'`:**
For ANY minimal prime `A` of `staticCI5 R S'` of finite length `L < p7000` and ANY ODE polynomial `R_ode`:
EITHER `A` is completely `flow3 R_ode`-invariant (`∀ f ∈ A, flow3 R_ode f ∈ A`),
OR some iterate `(flow3 R_ode)^[r] R` (`1 ≤ r ≤ L`) escapes `A` (impossible if `R_ode = R`),
OR some iterate `(flow3 R_ode)^[r] S'` (`1 ≤ r ≤ L`) escapes `A`! -/
theorem flow3_invariant_or_exists_iter_not_mem {R S' R_ode : Poly5s} {A : Ideal Poly5s} (hAp : A.IsPrime)
    (hmin : (staticCI5 R S').IsMinimalPrime A)
    (hfin : LengthAt5 (staticCI5 R S') A hAp ≠ ⊤)
    (hLlt : (LengthAt5 (staticCI5 R S') A hAp).toNat < p7000) :
    (∀ f ∈ A, flow3 R_ode f ∈ A) ∨
      (∃ r : ℕ, 1 ≤ r ∧ r ≤ (LengthAt5 (staticCI5 R S') A hAp).toNat ∧ (flow3 R_ode)^[r] R ∉ A) ∨
      (∃ r : ℕ, 1 ≤ r ∧ r ≤ (LengthAt5 (staticCI5 R S') A hAp).toNat ∧ (flow3 R_ode)^[r] S' ∉ A) := by
  classical
  set L := (LengthAt5 (staticCI5 R S') A hAp).toNat
  by_cases hexR : ∃ r : ℕ, 1 ≤ r ∧ r ≤ L ∧ (flow3 R_ode)^[r] R ∉ A
  · exact Or.inr (Or.inl hexR)
  · by_cases hexS : ∃ r : ℕ, 1 ≤ r ∧ r ≤ L ∧ (flow3 R_ode)^[r] S' ∉ A
    · exact Or.inr (Or.inr hexS)
    · left
      push Not at hexR hexS
      have hR_all : ∀ r ≤ L, (flow3 R_ode)^[r] R ∈ A := fun r hr => by
        cases r with
        | zero => exact hmin.1.2 (Ideal.subset_span (Set.mem_insert _ _))
        | succ r => exact hexR (r + 1) (Nat.succ_pos r) hr
      have hS'_all : ∀ r ≤ L, (flow3 R_ode)^[r] S' ∈ A := fun r hr => by
        cases r with
        | zero => exact hmin.1.2 (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        | succ r => exact hexS (r + 1) (Nat.succ_pos r) hr
      have hG_all : ∀ r : ℕ, (flow3 R_ode)^[r] G5 ∈ A := fun r => by
        cases r with
        | zero => exact hmin.1.2 (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
        | succ r =>
          rw [Function.iterate_succ_apply, flow3_G5, flow3_iter_zero]
          exact A.zero_mem
      intro h hh
      obtain ⟨s, hs_not, hsh⟩ := exists_mul_pow_mem_of_length5 hAp hfin hh
      change s * h ^ L ∈ staticCI5 R S' at hsh
      have hJ_mem : (flow3 R_ode)^[L] (s * h ^ L) ∈ A := by
        have hspan : ∀ g ∈ staticCI5 R S', (flow3 R_ode)^[L] g ∈ A := by
          intro g hg
          refine Submodule.span_induction (p := fun u _ => ∀ n ≤ L, (flow3 R_ode)^[n] u ∈ A) ?_ ?_ ?_ ?_ hg L le_rfl
          · rintro u (rfl | rfl | rfl) n hn
            · exact hR_all n hn
            · exact hS'_all n hn
            · exact hG_all n
          · intro n _; rw [flow3_iter_zero]; exact A.zero_mem
          · intro x y _ _ hx hy n hn; rw [flow3_iter_add]; exact A.add_mem (hx n hn) (hy n hn)
          · intro c x _ hx n hn
            rw [smul_eq_mul, flow3_iter_leibniz]
            exact Ideal.sum_mem A fun i hi => Ideal.mul_mem_left A _ (hx (n - i) (by omega))
        exact hspan _ hsh
      obtain ⟨hpow_lt, hpow_eq⟩ := flow3_iter_pow_sub_factorial_mem (R := R_ode) hh L
      rw [flow3_iter_leibniz, Finset.sum_range_succ'] at hJ_mem
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Function.iterate_zero, id_eq, Nat.sub_zero] at hJ_mem
      have htail : ∑ k ∈ Finset.range L,
          (L.choose (k + 1) : Poly5s) * (flow3 R_ode)^[k + 1] s * (flow3 R_ode)^[L - (k + 1)] (h ^ L) ∈ A :=
        Ideal.sum_mem A fun k hk => Ideal.mul_mem_left A _ (hpow_lt (L - (k + 1)) (by have := Finset.mem_range.mp hk; omega))
      have hs_pow : s * (flow3 R_ode)^[L] (h ^ L) ∈ A := by
        have := A.sub_mem hJ_mem htail; rwa [add_sub_cancel_left] at this
      have hfac_mem : (L.factorial : Poly5s) * (s * (flow3 R_ode h) ^ L) ∈ A := by
        have heq : (L.factorial : Poly5s) * (s * (flow3 R_ode h) ^ L) =
            s * (flow3 R_ode)^[L] (h ^ L) - s * ((flow3 R_ode)^[L] (h ^ L) - (L.factorial : Poly5s) * (flow3 R_ode h) ^ L) := by ring
        rw [heq]; exact A.sub_mem hs_pow (Ideal.mul_mem_left A s hpow_eq)
      have hfac_unit : IsUnit (MvPolynomial.C ((L.factorial : ℕ) : BaseField) : Poly5s) :=
        (isUnit_iff_ne_zero.mpr (factorial_ne_zero_baseField hLlt)).map MvPolynomial.C
      have hfac_eq : (L.factorial : Poly5s) = MvPolynomial.C ((L.factorial : ℕ) : BaseField) := by simp
      rw [hfac_eq] at hfac_mem
      have hsf_pow : s * (flow3 R_ode h) ^ L ∈ A :=
        (hAp.mem_or_mem hfac_mem).resolve_left fun hu => hAp.ne_top (Ideal.eq_top_of_isUnit_mem A hu hfac_unit)
      have hpowA : (flow3 R_ode h) ^ L ∈ A := (hAp.mem_or_mem hsf_pow).resolve_left hs_not
      exact hAp.mem_of_pow_mem L hpowA

/-- **`2 x 2` Jacobian Minor Separant (`jacEW`) Kernel Annihilation:**
On any prime `A` containing `R, S', G5`, if `jacEW R S' ∉ A` then any `BaseField(Y, Z)`-derivation
`δ` of `Poly5s ⧸ A` vanishes identically on `E = X 2` and `W = X 3` (hence everywhere). -/
theorem jacEW_derivation_vanish {R S' : Poly5s} (hR : IsZFree5 R) (hS' : IsZFree5 S')
    {A : Ideal Poly5s} (hAp : A.IsPrime) (hRA : R ∈ A) (hS'A : S' ∈ A)
    (hjac : jacEW R S' ∉ A)
    {M : Type*} [CommRing M] [IsDomain M] (mk : Poly5s →+* M) (hker : ∀ f, mk f = 0 ↔ f ∈ A)
    (δ : Poly5s → M)
    (hδ_add : ∀ f g, δ (f + g) = δ f + δ g)
    (hδ_mul : ∀ f g, δ (f * g) = mk f * δ g + mk g * δ f)
    (hδ_C : ∀ c, δ (MvPolynomial.C c) = 0)
    (hδ_A : ∀ f ∈ A, δ f = 0)
    (hδ_0 : δ (MvPolynomial.X 0) = 0) (hδ_1 : δ (MvPolynomial.X 1) = 0) :
    δ (MvPolynomial.X 2) = 0 ∧ δ (MvPolynomial.X 3) = 0 := by
  have hchain : ∀ f : Poly5s, IsZFree5 f →
      δ f = mk (MvPolynomial.pderiv 2 f) * δ (MvPolynomial.X 2) +
            mk (MvPolynomial.pderiv 3 f) * δ (MvPolynomial.X 3) := by
    have hgen : ∀ g : Poly5s, δ g = ∑ i : Fin 5, mk (MvPolynomial.pderiv i g) * δ (MvPolynomial.X i) := by
      intro g
      induction g using MvPolynomial.induction_on with
      | C c => simp [hδ_C]
      | add a b ha hb =>
        rw [hδ_add, ha, hb, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [map_add, map_add, add_mul]
      | mul_X a i ha =>
        rw [hδ_mul, ha, Finset.mul_sum]
        simp_rw [Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_X, Pi.single_apply,
          map_add, map_mul, add_mul, Finset.sum_add_distrib]
        have hxi : ∑ j : Fin 5, mk a * mk (if i = j then (1 : Poly5s) else 0) * δ (MvPolynomial.X j) =
            mk a * δ (MvPolynomial.X i) := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Ne.symm hji]
          · intro h; exact (h (Finset.mem_univ i)).elim
        rw [hxi]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by ring
    intro f hf
    rw [hgen f, Fin.sum_univ_five, hδ_0, hδ_1, mul_zero, mul_zero, zero_add, zero_add]
    have hp4 : MvPolynomial.pderiv 4 f = 0 := by
      ext m; rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      by_cases hmem : m + Finsupp.single 4 1 ∈ f.support
      · have := hf _ hmem; simp at this
      · rw [MvPolynomial.notMem_support_iff.mp hmem]; simp
    rw [hp4, map_zero, zero_mul, add_zero]
  have eR : mk (MvPolynomial.pderiv 2 R) * δ (MvPolynomial.X 2) +
      mk (MvPolynomial.pderiv 3 R) * δ (MvPolynomial.X 3) = 0 := by
    rw [← hchain R hR]; exact hδ_A R hRA
  have eS : mk (MvPolynomial.pderiv 2 S') * δ (MvPolynomial.X 2) +
      mk (MvPolynomial.pderiv 3 S') * δ (MvPolynomial.X 3) = 0 := by
    rw [← hchain S' hS']; exact hδ_A S' hS'A
  have hjac_ne : mk (jacEW R S') ≠ 0 := mt (hker _).mp hjac
  have hjac_eq : mk (jacEW R S') =
      mk (MvPolynomial.pderiv 2 R) * mk (MvPolynomial.pderiv 3 S') -
      mk (MvPolynomial.pderiv 3 R) * mk (MvPolynomial.pderiv 2 S') := by
    unfold jacEW; rw [map_sub, map_mul, map_mul]
  have hE : mk (jacEW R S') * δ (MvPolynomial.X 2) = 0 := by
    rw [hjac_eq]
    linear_combination mk (MvPolynomial.pderiv 3 S') * eR - mk (MvPolynomial.pderiv 3 R) * eS
  have hW : mk (jacEW R S') * δ (MvPolynomial.X 3) = 0 := by
    rw [hjac_eq]
    linear_combination mk (MvPolynomial.pderiv 2 R) * eS - mk (MvPolynomial.pderiv 2 S') * eR
  exact ⟨(mul_eq_zero.mp hE).resolve_left hjac_ne, (mul_eq_zero.mp hW).resolve_left hjac_ne⟩

/-! ### Section 3: Parametric Incidence, 1D Curve & `W`-Cylinder Bounds, and Char-`p` Trajectory Theorem -/

/-- **Parametric Double-Counting Incidence Bound (`70.65 / 70.75 / 71.00`):**
Whenever `n7000 + 2 * k < 3 * T` and `k < T`, if every nontrivial evaluation fiber has size `≤ B`,
then `|Γ0| ≤ 1 + 2 * B`. -/
lemma family_incidence_bound_param {h_cap T : ℕ} {u del} (M : P1.ModelAt h_cap u del)
    {Γ : Finset K} (F : P1.FamilyAt T M Γ)
    (hT_lt : n7000 + 2 * (b7000 + M.overhead.toNat) < 3 * T)
    (hkT : b7000 + M.overhead.toNat < T)
    {Γ0 : Finset K} (hsub : Γ0 ⊆ Γ) {B : ℚ} (hB0 : 0 ≤ B)
    (hfiber : ∀ (x a : L), (∃ γ0 ∈ Γ0, (liftPoly (F.scalar γ0)).eval x ≠ a) →
      ((Γ0.filter fun γ => (liftPoly (F.scalar γ)).eval x = a).card : ℚ) ≤ B) :
    (Γ0.card : ℚ) ≤ 1 + 2 * B := by
  by_cases hempty : Γ0 = ∅
  · simp [hempty]; linarith
  obtain ⟨γ0, hγ0⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
  set k := b7000 + M.overhead.toNat
  let I0 : Finset I := Finset.univ.filter fun i => (F.scalar γ0).eval (node i) = M.word i
  have hI0_ge : T ≤ I0.card :=
    (F.mark γ0 (hsub hγ0)).bad.agreement.trans (Finset.card_le_card fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, (F.mark γ0 (hsub hγ0)).scalar_hits i hi⟩)
  let J0 : Finset I := Finset.univ \ I0
  have hJ0_le : J0.card ≤ n7000 - T := by
    have hcard_I : (Finset.univ : Finset I).card = n7000 := by
      rw [Finset.card_univ, ProximityPrize.Benchmark.IRSProfile.card_index]
    rw [Finset.card_sdiff, Finset.inter_univ, hcard_I]; omega
  let Γ1 := Γ0.erase γ0
  have hΓ1_card : Γ1.card + 1 = Γ0.card := Finset.card_erase_add_one hγ0
  have hdeg_le : ∀ γ ∈ Γ, (liftPoly (F.scalar γ)).natDegree ≤ k := fun γ hγ => by
    have hm := (F.mark γ hγ).scalar_degree
    rw [liftPoly, Polynomial.natDegree_map]
    rcases hm with h0 | hle
    · simp [h0]
    · have hk_val : (P1.k : ℤ) - 1 = (b7000 : ℤ) := by decide
      omega
  have hγ_hits_J0 : ∀ γ ∈ Γ1,
      T - k ≤ (J0.filter fun i => (liftPoly (F.scalar γ)).eval (nodeL i) = algebraMap K L (M.word i)).card := by
    intro γ hγ
    have hγ0_ne : γ ≠ γ0 := Finset.ne_of_mem_erase hγ
    have hγ_mem : γ ∈ Γ := hsub (Finset.mem_of_mem_erase hγ)
    let Sγ := (F.mark γ hγ_mem).bad.support
    have hSγ_ge : T ≤ Sγ.card := (F.mark γ hγ_mem).bad.agreement
    have hdiff_ne : liftPoly (F.scalar γ) - liftPoly (F.scalar γ0) ≠ 0 := by
      intro h0
      have hsc : F.scalar γ = F.scalar γ0 :=
        Polynomial.map_injective (algebraMap K L) (RingHom.injective _) (sub_eq_zero.mp h0)
      exact hγ0_ne (F.distinct hγ_mem (hsub hγ0) hsc)
    have hinter_le : (Sγ ∩ I0).card ≤ k := by
      have hsub_roots : (Sγ ∩ I0).image nodeL ⊆ (liftPoly (F.scalar γ) - liftPoly (F.scalar γ0)).roots.toFinset := by
        intro y hy
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
        rw [Finset.mem_inter] at hi
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hdiff_ne, Polynomial.IsRoot, Polynomial.eval_sub,
          nodeL, liftPoly, Polynomial.eval_map_apply, (F.mark γ hγ_mem).scalar_hits i hi.1,
          liftPoly, Polynomial.eval_map_apply, (Finset.mem_filter.mp hi.2).2, sub_self]
      have hnode_inj : Function.Injective nodeL := fun i1 i2 h =>
        ProximityPrize.Benchmark.IRSProfile.domain.injective ((RingHom.injective (algebraMap K L)) h)
      have hc1 := Finset.card_le_card hsub_roots
      rw [Finset.card_image_of_injective _ hnode_inj] at hc1
      have hc2 := (Multiset.toFinset_card_le (liftPoly (F.scalar γ) - liftPoly (F.scalar γ0)).roots).trans
        (Polynomial.card_roots' (liftPoly (F.scalar γ) - liftPoly (F.scalar γ0)))
      have hc3 : (liftPoly (F.scalar γ) - liftPoly (F.scalar γ0)).natDegree ≤ k :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le (hdeg_le γ hγ_mem) (hdeg_le γ0 (hsub hγ0)))
      omega
    have hsub_J0 : Sγ \ I0 ⊆ J0.filter fun i => (liftPoly (F.scalar γ)).eval (nodeL i) = algebraMap K L (M.word i) := by
      intro i hi
      rw [Finset.mem_sdiff] at hi
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi.2⟩, ?_⟩
      rw [nodeL, liftPoly, Polynomial.eval_map_apply, (F.mark γ hγ_mem).scalar_hits i hi.1]
    have hc_sdiff : Sγ.card - (Sγ ∩ I0).card ≤ (Sγ \ I0).card := by
      have := Finset.card_sdiff_add_card_inter Sγ I0; omega
    exact le_trans (by omega) (hc_sdiff.trans (Finset.card_le_card hsub_J0))
  have hdouble : ((Γ1.card * (T - k) : ℕ) : ℚ) ≤ (J0.card : ℚ) * B := by
    have hsum_nat : Γ1.card * (T - k) ≤
        ∑ i ∈ J0, (Γ0.filter fun γ => (liftPoly (F.scalar γ)).eval (nodeL i) = algebraMap K L (M.word i)).card := by
      calc Γ1.card * (T - k)
          = ∑ _γ ∈ Γ1, (T - k) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ γ ∈ Γ1, (J0.filter fun i => (liftPoly (F.scalar γ)).eval (nodeL i) = algebraMap K L (M.word i)).card :=
            Finset.sum_le_sum fun γ hγ => hγ_hits_J0 γ hγ
        _ = ∑ i ∈ J0, (Γ1.filter fun γ => (liftPoly (F.scalar γ)).eval (nodeL i) = algebraMap K L (M.word i)).card := by
            simp_rw [Finset.card_filter]; exact Finset.sum_comm
        _ ≤ ∑ i ∈ J0, (Γ0.filter fun γ => (liftPoly (F.scalar γ)).eval (nodeL i) = algebraMap K L (M.word i)).card :=
            Finset.sum_le_sum fun i _ => Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
    have hsum_q : ((Γ1.card * (T - k) : ℕ) : ℚ) ≤
        ∑ i ∈ J0, ((Γ0.filter fun γ => (liftPoly (F.scalar γ)).eval (nodeL i) = algebraMap K L (M.word i)).card : ℚ) := by
      simpa only [Nat.cast_sum] using (Nat.cast_le (α := ℚ).mpr hsum_nat)
    refine hsum_q.trans ?_
    calc ∑ i ∈ J0, ((Γ0.filter fun γ => (liftPoly (F.scalar γ)).eval (nodeL i) = algebraMap K L (M.word i)).card : ℚ)
        ≤ ∑ _i ∈ J0, B := by
          refine Finset.sum_le_sum fun i hi => hfiber (nodeL i) (algebraMap K L (M.word i)) ?_
          refine ⟨γ0, hγ0, fun heq => ?_⟩
          have hi_not : i ∉ I0 := (Finset.mem_sdiff.mp hi).2
          have hhit : (F.scalar γ0).eval (node i) = M.word i := by
            apply RingHom.injective (algebraMap K L)
            rw [← Polynomial.eval_map_apply]; exact heq
          exact hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hhit⟩)
      _ = (J0.card : ℚ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
  have hgap : (J0.card : ℚ) ≤ 2 * ((T - k : ℕ) : ℚ) := by
    have : J0.card ≤ 2 * (T - k) := by omega
    exact_mod_cast this
  have hpos : (0 : ℚ) < ((T - k : ℕ) : ℚ) := by exact_mod_cast (show 0 < T - k by omega)
  have hΓ1_le : (Γ1.card : ℚ) ≤ 2 * B := by
    have h1 : (Γ1.card : ℚ) * ((T - k : ℕ) : ℚ) ≤ 2 * B * ((T - k : ℕ) : ℚ) := by
      have hcast : ((Γ1.card * (T - k) : ℕ) : ℚ) = (Γ1.card : ℚ) * ((T - k : ℕ) : ℚ) := by push_cast; rfl
      rw [← hcast]
      exact hdouble.trans (by
        calc (J0.card : ℚ) * B ≤ (2 * ((T - k : ℕ) : ℚ)) * B := mul_le_mul_of_nonneg_right hgap hB0
          _ = 2 * B * ((T - k : ℕ) : ℚ) := by ring)
    exact le_of_mul_le_mul_right h1 hpos
  have hΓ0_eq : (Γ0.card : ℚ) = (Γ1.card : ℚ) + 1 := by exact_mod_cast hΓ1_card.symm
  linarith

lemma eval_fixedCoefficientEvaluation_coeffPoint_param {h_cap T : ℕ} {u del} (M : P1.ModelAt h_cap u del)
    {Γ : Finset K} (F : P1.FamilyAt T M Γ) (γ : K) {k : ℕ}
    (hdeg : (liftPoly (F.scalar γ)).natDegree ≤ k) (x a : L) :
    MvPolynomial.eval (coeffPoint M F k γ)
      (MvPolynomial.fixedCoefficientEvaluation (k + 1) (algebraMap L BaseField x) (algebraMap L BaseField a)) =
      algebraMap L BaseField ((liftPoly (F.scalar γ)).eval x - a) := by
  unfold MvPolynomial.fixedCoefficientEvaluation coeffPoint
  rw [map_sub, map_sum, MvPolynomial.eval_C, map_sub]
  congr 1
  have hev := Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) (x := x)
  rw [hev, map_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, map_mul, map_pow, mul_comm]

lemma curve_family_count_param {h_cap T : ℕ} {u del} (M : P1.ModelAt h_cap u del)
    {Γ : Finset K} (F : P1.FamilyAt T M Γ)
    (hT_lt : n7000 + 2 * (b7000 + M.overhead.toNat) < 3 * T)
    (hkT : b7000 + M.overhead.toNat < T)
    {A : Ideal (MvPolynomial (Fin (b7000 + M.overhead.toNat + 1)) BaseField)}
    (hA : A.IsPrime) (hdim : (MvPolynomial.affineHilbertPolynomial A).natDegree ≤ 1)
    {Γ0 : Finset K} (hsub : Γ0 ⊆ Γ)
    (honA : ∀ γ ∈ Γ0, coeffPoint M F (b7000 + M.overhead.toNat) γ ∈ MvPolynomial.zeroLocus BaseField A) :
    (Γ0.card : ℚ) ≤ 3 * MvPolynomial.affineDegree A := by
  classical
  let k := b7000 + M.overhead.toNat
  have hdeg_le : ∀ γ ∈ Γ, (liftPoly (F.scalar γ)).natDegree ≤ k := fun γ hγ => by
    have hm := (F.mark γ hγ).scalar_degree
    rw [liftPoly, Polynomial.natDegree_map]
    rcases hm with h0 | hle
    · simp [h0]
    · have hk_val : (P1.k : ℤ) - 1 = (b7000 : ℤ) := by decide
      omega
  have hinj : Set.InjOn (coeffPoint M F k) (Γ : Set K) := by
    intro γ1 h1 γ2 h2 heq
    have hpoly : liftPoly (F.scalar γ1) = liftPoly (F.scalar γ2) := by
      apply AddMonoidAlgebra.ext; ext j
      by_cases hj : j ≤ k
      · exact RingHom.injective (algebraMap L BaseField) (congrFun heq ⟨j, Nat.lt_succ_of_le hj⟩)
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg_le γ1 h1) (not_le.mp hj)),
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg_le γ2 h2) (not_le.mp hj))]
    exact F.distinct h1 h2 (Polynomial.map_injective (algebraMap K L) (RingHom.injective _) hpoly)
  rcases Nat.eq_zero_or_pos (MvPolynomial.affineHilbertPolynomial A).natDegree with hd0 | hdpos
  · obtain ⟨hfin, hcard⟩ := MvPolynomial.finite_zeroLocus_and_ncard_le_affineDegree (K := BaseField) A hd0
    have hsub_z : (Γ0.image (coeffPoint M F k) : Set _) ⊆ MvPolynomial.zeroLocus BaseField A := by
      intro x hx; rw [Finset.mem_coe, Finset.mem_image] at hx; obtain ⟨γ, hγ, rfl⟩ := hx; exact honA γ hγ
    have hc := Set.ncard_le_ncard hsub_z hfin
    rw [Set.ncard_coe_finset, Finset.card_image_of_injOn (hinj.mono hsub)] at hc
    have hq : (Γ0.card : ℚ) ≤ MvPolynomial.affineDegree A := (Nat.cast_le.mpr hc).trans hcard
    linarith [MvPolynomial.affineDegree_nonneg A]
  · have hd1 : (MvPolynomial.affineHilbertPolynomial A).natDegree = 1 := by omega
    have h1_le : (1 : ℚ) ≤ MvPolynomial.affineDegree A :=
      one_le_affineDegree_of_natDegree_le_one hA.ne_top hdim
    have hinc := family_incidence_bound_param M F hT_lt hkT hsub (MvPolynomial.affineDegree_nonneg A)
      fun x a ⟨γ0, hγ0, hne⟩ => by
      let cut := MvPolynomial.fixedCoefficientEvaluation (k + 1) (algebraMap L BaseField x) (algebraMap L BaseField a)
      have hcut_not : cut ∉ A := fun hmem => by
        have h0 := honA γ0 hγ0 cut hmem
        change MvPolynomial.eval (coeffPoint M F k γ0) cut = 0 at h0
        rw [eval_fixedCoefficientEvaluation_coeffPoint_param M F γ0 (hdeg_le γ0 (hsub hγ0)) x a] at h0
        exact hne (sub_eq_zero.mp ((map_eq_zero_iff _ (RingHom.injective (algebraMap L BaseField))).mp h0))
      let J := A ⊔ Ideal.span {cut}
      have hcut_deg : cut.totalDegree ≤ 1 := MvPolynomial.totalDegree_fixedCoefficientEvaluation_le _ _ _
      obtain ⟨hJ1, hJ2⟩ :=
        MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime hA hcut_not hcut_deg
      change (MvPolynomial.affineHilbertPolynomial J).natDegree ≤ (MvPolynomial.affineHilbertPolynomial A).natDegree - 1 at hJ1
      have hJ0 : (MvPolynomial.affineHilbertPolynomial J).natDegree = 0 := by omega
      have hJdeg : MvPolynomial.affineDegree J ≤ MvPolynomial.affineDegree A := by
        rw [MvPolynomial.affineDegree, MvPolynomial.affineDegree, hJ0, hd1, Nat.factorial_zero,
          Nat.factorial_one, Nat.cast_one, one_mul, one_mul, Polynomial.leadingCoeff, Polynomial.leadingCoeff,
          hJ0, hd1]
        rw [hd1, Polynomial.leadingCoeff, hd1] at hJ2
        simpa [J, cut] using hJ2
      obtain ⟨hfin, hcard⟩ := MvPolynomial.finite_zeroLocus_and_ncard_le_affineDegree (K := BaseField) J hJ0
      let H := Γ0.filter fun γ => (liftPoly (F.scalar γ)).eval x = a
      have hsub_z : (H.image (coeffPoint M F k) : Set _) ⊆ MvPolynomial.zeroLocus BaseField J := by
        intro pt hpt; rw [Finset.mem_coe, Finset.mem_image] at hpt
        obtain ⟨γ, hγ, rfl⟩ := hpt; obtain ⟨hγ0', hev⟩ := Finset.mem_filter.mp hγ
        rw [MvPolynomial.mem_zeroLocus_sup_span_singleton_iff]
        refine ⟨honA γ hγ0', ?_⟩
        change MvPolynomial.eval (coeffPoint M F k γ) cut = 0
        rw [eval_fixedCoefficientEvaluation_coeffPoint_param M F γ (hdeg_le γ (hsub hγ0')) x a, hev, sub_self, map_zero]
      have hc := Set.ncard_le_ncard hsub_z hfin
      rw [Set.ncard_coe_finset, Finset.card_image_of_injOn (hinj.mono ((Finset.filter_subset _ _).trans hsub))] at hc
      exact (Nat.cast_le.mpr hc).trans (hcard.trans hJdeg)
    linarith

lemma surface_family_count_param {h_cap T : ℕ} {u del} (M : P1.ModelAt h_cap u del)
    {Γ : Finset K} (F : P1.FamilyAt T M Γ)
    (hT_lt : n7000 + 2 * (b7000 + M.overhead.toNat) < 3 * T)
    (hkT : b7000 + M.overhead.toNat < T)
    {A : Ideal (MvPolynomial (Fin (b7000 + M.overhead.toNat + 1)) BaseField)}
    (hA : A.IsPrime) (hdim : (MvPolynomial.affineHilbertPolynomial A).natDegree = 2)
    {Γ0 : Finset K} (hsub : Γ0 ⊆ Γ)
    (honA : ∀ γ ∈ Γ0, coeffPoint M F (b7000 + M.overhead.toNat) γ ∈ MvPolynomial.zeroLocus BaseField A) :
    (Γ0.card : ℚ) ≤ 1 + 6 * MvPolynomial.affineDegree A := by
  classical
  let k := b7000 + M.overhead.toNat
  have hdeg_le : ∀ γ ∈ Γ, (liftPoly (F.scalar γ)).natDegree ≤ k := fun γ hγ => by
    have hm := (F.mark γ hγ).scalar_degree
    rw [liftPoly, Polynomial.natDegree_map]
    rcases hm with h0 | hle
    · simp [h0]
    · have hk_val : (P1.k : ℤ) - 1 = (b7000 : ℤ) := by decide
      omega
  have hinc := family_incidence_bound_param M F hT_lt hkT hsub
    (by linarith [MvPolynomial.affineDegree_nonneg A]) (B := 3 * MvPolynomial.affineDegree A)
    fun x a ⟨γ0, hγ0, hne⟩ => by
    let cut := MvPolynomial.fixedCoefficientEvaluation (k + 1) (algebraMap L BaseField x) (algebraMap L BaseField a)
    have hcut_not : cut ∉ A := fun hmem => by
      have h0 := honA γ0 hγ0 cut hmem
      change MvPolynomial.eval (coeffPoint M F k γ0) cut = 0 at h0
      rw [eval_fixedCoefficientEvaluation_coeffPoint_param M F γ0 (hdeg_le γ0 (hsub hγ0)) x a] at h0
      exact hne (sub_eq_zero.mp ((map_eq_zero_iff _ (RingHom.injective (algebraMap L BaseField))).mp h0))
    let J := A ⊔ Ideal.span {cut}
    have hcut_deg : cut.totalDegree ≤ 1 := MvPolynomial.totalDegree_fixedCoefficientEvaluation_le _ _ _
    let H := Γ0.filter fun γ => (liftPoly (F.scalar γ)).eval x = a
    let Ts := J.minimalPrimesFinset
    have hcov : H ⊆ Ts.biUnion fun B => H.filter fun γ => coeffPoint M F k γ ∈ MvPolynomial.zeroLocus BaseField B := by
      intro γ hγ; obtain ⟨hγ0', hev⟩ := Finset.mem_filter.mp hγ
      have hzero : coeffPoint M F k γ ∈ MvPolynomial.zeroLocus BaseField J := by
        rw [MvPolynomial.mem_zeroLocus_sup_span_singleton_iff]
        refine ⟨honA γ hγ0', ?_⟩
        change MvPolynomial.eval (coeffPoint M F k γ) cut = 0
        rw [eval_fixedCoefficientEvaluation_coeffPoint_param M F γ (hdeg_le γ (hsub hγ0')) x a, hev, sub_self, map_zero]
      obtain ⟨B, hB, hxB⟩ := MvPolynomial.exists_retainedMinimalPrime_of_mem_zeroLocus J 1 _ hzero (by simp)
      exact Finset.mem_biUnion.mpr ⟨B, Ideal.mem_minimalPrimesFinset.mpr (Ideal.mem_retainedMinimalPrimes.mp hB).1,
        Finset.mem_filter.mpr ⟨hγ, hxB⟩⟩
    have hcard_le : (H.card : ℚ) ≤
        ∑ B ∈ Ts, ((H.filter fun γ => coeffPoint M F k γ ∈ MvPolynomial.zeroLocus BaseField B).card : ℚ) := by
      exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    refine hcard_le.trans ?_
    calc ∑ B ∈ Ts, ((H.filter fun γ => coeffPoint M F k γ ∈ MvPolynomial.zeroLocus BaseField B).card : ℚ)
        ≤ ∑ B ∈ Ts, 3 * MvPolynomial.affineDegree B := by
          refine Finset.sum_le_sum fun B hB => ?_
          have hBm : J.IsMinimalPrime B := Ideal.mem_minimalPrimesFinset.mp hB
          have hdB := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hcut_not hBm
          exact curve_family_count_param M F hT_lt hkT hBm.isPrime (by omega)
            ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hsub))
            fun γ hγ => (Finset.mem_filter.mp hγ).2
      _ = 3 * ∑ B ∈ Ts, MvPolynomial.affineDegree B := (Finset.mul_sum _ _ _).symm
      _ ≤ 3 * MvPolynomial.affineDegree A := by
          have hsum := MvPolynomial.principalCut_sum_affineDegree_minimalPrimes_le hcut_not hcut_deg
          simpa using mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℚ) ≤ 3)
  linarith

/-! #### 1D Curve Proper-Cut Counting, Lower Degree Bounds & 4-Step Descent `W -> E -> Z -> Y` -/

lemma coversCoords5_unit {cs : Fin 5 → Class5} {i : Fin 5} (hi : leClass5 unitClass5 (cs i)) :
    CoversCoords5 cs := by
  have hB : 3 ≤ (cs i).1.1 := hi.1.1
  have hJ : 3 ≤ (cs i).1.2.1 := hi.1.2.1
  have hA : 1 ≤ (cs i).2 := hi.2
  exact ⟨⟨i, by omega⟩, ⟨i, by omega, by omega⟩, ⟨i, by omega, by omega⟩,
    ⟨i, by omega, by omega⟩, ⟨i, hA⟩⟩

/-- Proper cut of a `dim ≤ 1` prime `C : Ideal Poly5s` by `D` (`HasCap5BJ D c`) bounds its rational points
by `curveDeg5 C c`. -/
lemma curve_proper_cut_count_A4 {C : Ideal Poly5s} (hP : C.IsPrime) (hdim : DimLE5 C 1)
    {c : Class5} {D : Poly5s} (hD : HasCap5BJ D c.1.1 c.1.2.1 c.2) (hprop : D ∉ C)
    {Γ_C : Finset K} (pt : K → Fin 5 → BaseField) (hinj : Set.InjOn pt (Γ_C : Set K))
    (honC : ∀ γ ∈ Γ_C, C ≤ pointKer5 (pt γ))
    (honD : ∀ γ ∈ Γ_C, MvPolynomial.eval (pt γ) D = 0) :
    (Γ_C.card : ℚ) ≤ curveDeg5 C c := by
  classical
  let cs : Fin 5 → Class5 := ![c, unitClass5, unitClass5, unitClass5, unitClass5]
  have hcov : CoversCoords5 cs := coversCoords5_unit (i := 1) (leClass5_refl _)
  have hreg : IsLeftRegular (Ideal.Quotient.mk C D) := by
    let _ := hP
    exact IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hprop)
  have hdim0 : DimLE5 (C ⊔ Ideal.span {D}) 0 := dimLE5_after_section hreg hdim
  have hdiv := divisorBound5_poly5_BJ cs hcov C ∅ 0 hP (by simp) (by simpa using hdim)
    D (by simpa [cs] using hD) hprop Γ_C (fun γ => pointKer5 (pt γ)) (fun _ => 1)
    (pointKer5_injective.comp_injOn hinj) (fun γ hγ =>
      point_component5_poly5 hdim0 (sup_le (honC γ hγ)
        ((Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr (honD γ hγ)))))
  have hcard : (Γ_C.card : ℚ) = ∑ γ ∈ Γ_C, ((1 : ℕ) : ℚ) * mixedDeg5 cs (pointKer5 (pt γ)) ∅ := by
    simp [mixedDeg5_pointKer5]
  rw [hcard]
  simpa [cs, curveDeg5] using hdiv

lemma exists_coord_sub_not_mem_of_not_dim0 {C : Ideal Poly5s} (hP : C.IsPrime)
    (hnd0 : ¬ DimLE5 C 0) {pt : Fin 5 → BaseField} (hon : C ≤ pointKer5 pt) :
    ∃ i : Fin 5, MvPolynomial.X i - MvPolynomial.C (pt i) ∉ C := by
  by_contra hall
  push Not at hall
  have hle : pointKer5 pt ≤ C := by
    intro f hf
    have hsub : f - MvPolynomial.C (MvPolynomial.eval pt f) ∈ C := by
      clear hf
      induction f using MvPolynomial.induction_on with
      | C c => simp
      | add a b ha hb =>
        rw [map_add, map_add, show a + b - (MvPolynomial.C (MvPolynomial.eval pt a) +
          MvPolynomial.C (MvPolynomial.eval pt b)) =
          (a - MvPolynomial.C (MvPolynomial.eval pt a)) + (b - MvPolynomial.C (MvPolynomial.eval pt b)) by ring]
        exact C.add_mem ha hb
      | mul_X a i ha =>
        rw [map_mul, MvPolynomial.eval_X, map_mul]
        have heq : a * MvPolynomial.X i - MvPolynomial.C (MvPolynomial.eval pt a) * MvPolynomial.C (pt i) =
            (a - MvPolynomial.C (MvPolynomial.eval pt a)) * MvPolynomial.X i +
            MvPolynomial.C (MvPolynomial.eval pt a) * (MvPolynomial.X i - MvPolynomial.C (pt i)) := by ring
        rw [heq]; exact C.add_mem (C.mul_mem_right _ ha) (C.mul_mem_left _ (hall i))
    have hf0 : MvPolynomial.eval pt f = 0 := RingHom.mem_ker.mp hf
    rwa [hf0, map_zero, sub_zero] at hsub
  have heq : C = pointKer5 pt := le_antisymm hon hle
  have hmax : (pointKer5 pt).IsMaximal := pointKer5_isMaximal pt
  have hdim0 : DimLE5 (pointKer5 pt) 0 := by
    rw [dimLE5_iff_hilbert_le hmax.ne_top 0]
    have hfin : Module.Finite BaseField (Poly5s ⧸ pointKer5 pt) := by
      let ev : Poly5s →ₐ[BaseField] BaseField := MvPolynomial.aeval pt
      have hker : RingHom.ker ev.toRingHom = pointKer5 pt := rfl
      have hsurj : Function.Surjective ev := fun c => ⟨MvPolynomial.C c, by simp [ev]⟩
      let eqv := (Ideal.quotientEquivAlgOfEq BaseField hker.symm).trans
        (Ideal.quotientKerAlgEquivOfSurjective hsurj)
      exact Module.Finite.of_surjective eqv.symm.toLinearMap eqv.symm.surjective
    rw [MvPolynomial.affineHilbertPolynomial_eq_C_finrank, Polynomial.natDegree_C]
  exact hnd0 (heq ▸ hdim0)

/-- Lower bound `1 ≤ curveDeg5 C (P, 0)` for any `dim = 1` static prime `C` (`G5 ∈ C`) having a rational point. -/
lemma one_le_curveDeg5_static {C : Ideal Poly5s} (hP : C.IsPrime) (hdim : DimLE5 C 1)
    (hnd0 : ¬ DimLE5 C 0) (hG : G5 ∈ C) {pt : Fin 5 → BaseField} (hon : C ≤ pointKer5 pt)
    {P : Cap5} (hb : 1 ≤ P.1) (hj : 3 ≤ P.2.1) :
    1 ≤ curveDeg5 C (P, 0) := by
  obtain ⟨i, hi⟩ := exists_coord_sub_not_mem_of_not_dim0 hP hnd0 hon
  have hi4 : i ≠ 4 := fun h => by
    subst h
    have hpt4 : pt 4 = 0 := by
      have := RingHom.mem_ker.mp (hon hG)
      simpa [G5] using this
    rw [hpt4, map_zero, sub_zero] at hi
    exact hi hG
  have hcap : HasCap5BJ (MvPolynomial.X i - MvPolynomial.C (pt i)) P.1 P.2.1 0 := by
    have hX : Box5 (MvPolynomial.X i) P.1 P.2.1 0 := fun m hm => by
      rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm
      fin_cases i
      · simp; omega
      · simp; omega
      · simp; omega
      · simp; omega
      · exact (hi4 rfl).elim
    have hC : Box5 (MvPolynomial.C (pt i)) P.1 P.2.1 0 := fun m hm => by
      have hm0 := Finset.mem_singleton.mp (MvPolynomial.support_C_subset hm); subst hm0; simp
    exact (hX.sub hC).toHasCap5BJ
  have hcut := curve_proper_cut_count_A4 hP hdim (c := (P, 0)) hcap hi (Γ_C := {0}) (fun _ => pt)
    (by simp [Set.InjOn]) (fun _ _ => hon) (fun _ _ => by simp)
  simpa using hcut

/-- Lower bound `(1 : ℚ) / 2 ≤ curveDeg5 C (high5 P)` for any `dim = 1` graph prime `C` having a rational point. -/
lemma half_le_curveDeg5_high {C : Ideal Poly5s} (hP : C.IsPrime) (hdim : DimLE5 C 1)
    (hnd0 : ¬ DimLE5 C 0) {pt : Fin 5 → BaseField} (hon : C ≤ pointKer5 pt)
    {P : Cap5} (hCh : Chamber5 P) (hb : 1 ≤ P.1) (hj : 3 ≤ P.2.1) :
    (1 : ℚ) / 2 ≤ curveDeg5 C (high5 P) := by
  obtain ⟨i, hi⟩ := exists_coord_sub_not_mem_of_not_dim0 hP hnd0 hon
  have hcap : HasCap5BJ (MvPolynomial.X i - MvPolynomial.C (pt i))
      (scaleClass5 2 (high5 P)).1.1 (scaleClass5 2 (high5 P)).1.2.1 (scaleClass5 2 (high5 P)).2 := by
    have hX : Box5 (MvPolynomial.X i) (2 * P.1 : ℕ) (2 * P.2.1 : ℕ) (2 : ℕ) := fun m hm => by
      rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm
      fin_cases i <;> (simp; omega)
    have hC : Box5 (MvPolynomial.C (pt i)) (2 * P.1 : ℕ) (2 * P.2.1 : ℕ) (2 : ℕ) := fun m hm => by
      have hm0 := Finset.mem_singleton.mp (MvPolynomial.support_C_subset hm); subst hm0; simp
    simpa [scaleClass5, scaleCap5, high5] using (hX.sub hC).toHasCap5BJ
  have hcut := curve_proper_cut_count_A4 hP hdim (c := scaleClass5 2 (high5 P)) hcap hi (Γ_C := {0}) (fun _ => pt)
    (by simp [Set.InjOn]) (fun _ _ => hon) (fun _ _ => by simp)
  rw [Finset.card_singleton, Nat.cast_one, curveDeg5_scale hdim hCh 2] at hcut
  norm_num at hcut
  linarith

/-- **Graph Curve Count (`curve_count_A4`):**
For any `dim = 1` graph curve `Crv` on `active5 A R` (even WITHOUT `W3_stable5`!),
`|Γ_C| ≤ 2 * k * curveDeg5 Crv (high5 P)` via `cut3 R k` + parametric incidence. -/
lemma curve_count_A4 {h_cap T : ℕ} {u del} (M : P1.ModelAt h_cap u del)
    {Γ : Finset K} (F : P1.FamilyAt T M Γ)
    (hT_lt : n7000 + 2 * (b7000 + M.overhead.toNat) < 3 * T)
    (hkT : b7000 + M.overhead.toNat < T)
    (h2Tk : 2 * (T - (b7000 + M.overhead.toNat)) ≤ b7000 + M.overhead.toNat)
    (hkp : b7000 + M.overhead.toNat < p7000)
    {Crv : Ideal Poly5s} (hP : Crv.IsPrime) (hdim : DimLE5 Crv 1)
    {P : Cap5} (hCh : Chamber5 P) (hb : 1 ≤ P.1) (hj : 3 ≤ P.2.1)
    {R : Poly5s} (hR : HasCap5BJ R P.1 P.2.1 0)
    (hdeg : (1 : ℚ) / 2 ≤ curveDeg5 Crv (high5 P))
    {Γ_C : Finset K} (hsub : Γ_C ⊆ Γ)
    (honC : ∀ γ ∈ Γ_C, Crv ≤ pointKer5 (along5 M F γ))
    (honR : ∀ γ ∈ Γ_C, MvPolynomial.eval (staticJetPoint5 M F γ) R = 0)
    (hsep : ∀ γ ∈ Γ_C, MvPolynomial.eval (staticJetPoint5 M F γ) (sep3 R) ≠ 0) :
    (Γ_C.card : ℚ) ≤ 2 * ((b7000 + M.overhead.toNat : ℕ) : ℚ) * curveDeg5 Crv (high5 P) := by
  classical
  set k := b7000 + M.overhead.toNat
  have hk4 : 4 ≤ k := by dsimp only [k, b7000]; omega
  have hRZ : IsZFree5 R := isZFree5_of_hasCap5BJ hR
  have hdeg_le : ∀ γ ∈ Γ_C, (F.scalar γ).natDegree ≤ k := fun γ hγ => by
    rcases (F.mark γ (hsub hγ)).scalar_degree with h0 | hle
    · simp [h0]
    · have hk_val : (P1.k : ℤ) - 1 = (b7000 : ℤ) := by decide
      omega
  have hhits : ∀ γ ∈ Γ_C, T ≤ (Finset.univ.filter fun i : I =>
      (F.scalar γ).eval (node i) = M.word i).card := fun γ hγ =>
    (F.mark γ (hsub hγ)).bad.agreement.trans (Finset.card_le_card fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (F.mark γ (hsub hγ)).scalar_hits i hi⟩)
  have hfib : ∀ i : I, (∃ γ ∈ Γ_C, (F.scalar γ).eval (node i) ≠ M.word i) →
      ((Γ_C.filter fun γ => (F.scalar γ).eval (node i) = M.word i).card : ℚ) ≤
        (k : ℚ) * curveDeg5 Crv (high5 P) := by
    intro i ⟨γ0, h0, hmiss⟩
    let Q := cut3 R k (nodeL i) (algebraMap K L (M.word i))
    have hev : ∀ γ ∈ Γ_C, MvPolynomial.eval (along5 M F γ) Q = 0 ↔
        (F.scalar γ).eval (node i) = M.word i := fun γ hγ => by
      have hdl : (liftPoly (F.scalar γ)).natDegree ≤ k := by
        rw [liftPoly, Polynomial.natDegree_map]; exact hdeg_le γ hγ
      have hv : (liftPoly (F.scalar γ)).eval (nodeL i) = algebraMap K L ((F.scalar γ).eval (node i)) := by
        rw [liftPoly, nodeL, Polynomial.eval_map_apply]
      dsimp only [along5, Q]
      have hsep_γ : MvPolynomial.eval (polyJetPoint5 (liftPoly (F.scalar γ))) (sep3 R) ≠ 0 := hsep γ hγ
      rw [eval_cut3 hRZ (honR γ hγ) hk4 hkp hdl, hv, mul_eq_zero,
        or_iff_right (pow_ne_zero _ hsep_γ)]
      constructor
      · intro hz
        have he := IsFractionRing.injective (Polynomial L) BaseField (hz.trans (map_zero _).symm)
        exact (algebraMap K L).injective (sub_eq_zero.mp (Polynomial.C_eq_zero.mp he))
      · intro he; rw [he, sub_self, map_zero, map_zero]
    have hn : Q ∉ Crv := fun h => hmiss ((hev γ0 h0).mp (RingHom.mem_ker.mp (honC γ0 h0 h)))
    have hcut := curve_proper_cut_count_A4 hP hdim (cap_cut3 hb hj hR hk4 _ _) hn
      (along5 M F) ((along5_injOn M F).mono ((Finset.filter_subset _ _).trans hsub))
      (fun γ hγ => honC γ (Finset.mem_filter.mp hγ).1)
      (fun γ hγ => (hev γ (Finset.mem_filter.mp hγ).1).mpr (Finset.mem_filter.mp hγ).2)
    exact hcut.trans_eq (curveDeg5_scale hdim hCh k)
  let D := (k : ℚ) * curveDeg5 Crv (high5 P)
  have hD_nn : 0 ≤ D := by positivity
  have hinc := incidence_bound hkT M.word F.scalar (F.distinct.mono hsub) hdeg_le hhits ⌊D⌋₊
    (fun i hi => Nat.le_floor (hfib i hi))
  have hgap : n7000 - T + 1 ≤ 2 * (T - k) := by omega
  have hD_ge : ((T - k : ℕ) : ℚ) ≤ D := by
    have h2 : (2 * (T - k : ℕ) : ℚ) ≤ (k : ℚ) := by exact_mod_cast h2Tk
    have hk_pos : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
    nlinarith
  have hT_pos : (0 : ℚ) < ((T - k : ℕ) : ℚ) := by exact_mod_cast (show 0 < T - k by omega)
  have hincQ : ((T - k : ℕ) : ℚ) * ((Γ_C.card - 1 : ℕ) : ℚ) ≤ ((n7000 - T : ℕ) : ℚ) * (⌊D⌋₊ : ℚ) := by
    exact_mod_cast hinc
  by_cases h0 : Γ_C.card = 0
  · rw [h0, Nat.cast_zero]; linarith
  have hsub1 : ((Γ_C.card - 1 : ℕ) : ℚ) = (Γ_C.card : ℚ) - 1 := by
    have h1 : 1 ≤ Γ_C.card := Nat.pos_of_ne_zero h0
    exact Nat.cast_sub h1
  rw [hsub1] at hincQ
  have hfl : (⌊D⌋₊ : ℚ) ≤ D := Nat.floor_le hD_nn
  have hgapQ : ((n7000 - T : ℕ) : ℚ) + 1 ≤ 2 * ((T - k : ℕ) : ℚ) := by exact_mod_cast hgap
  have hmul : ((T - k : ℕ) : ℚ) * (Γ_C.card : ℚ) ≤ ((T - k : ℕ) : ℚ) * (2 * D) := by
    nlinarith
  have hfin := le_of_mul_le_mul_left hmul hT_pos
  simpa [D, mul_assoc] using hfin

/-! #### Lower-Order (`h = 1, 2`) Static Taylor Cuts & 4-Step Descent `static_curve_count_A4` -/

/-- Order-1 and Order-2 `z`-free derivations (`D1_5, D2_5, sep1_5, sep2_5, flow12_5, num12_5, taylorCut12_5`)
on `Poly5s` for the `W -> E -> Z -> Y` descent on `dim = 1` static curves and `W`-cylinders. -/
def D12_5 (h : ℕ) (f : Poly5s) : Poly5s :=
  if h = 1 then
    pderivX5 f + MvPolynomial.X 1 * MvPolynomial.pderiv 0 f
  else
    pderivX5 f + MvPolynomial.X 1 * MvPolynomial.pderiv 0 f +
      2 * MvPolynomial.X 2 * MvPolynomial.pderiv 1 f

def sep12_5 (h : ℕ) (R : Poly5s) : Poly5s :=
  if h = 1 then MvPolynomial.pderiv 1 R else MvPolynomial.C (2 : BaseField)⁻¹ * MvPolynomial.pderiv 2 R

def flow12_5 (h : ℕ) (R f : Poly5s) : Poly5s :=
  sep12_5 h R * D12_5 h f - D12_5 h R * sep12_5 h f

def num12_5 (h : ℕ) (R : Poly5s) : ℕ → Poly5s
  | 0 => 0
  | 1 => -D12_5 h R
  | m + 2 => sep12_5 h R * flow12_5 h R (num12_5 h R (m + 1)) -
      MvPolynomial.C ((2 * (m + 1) - 1 : ℕ) : BaseField) * num12_5 h R (m + 1) * flow12_5 h R (sep12_5 h R)

def clearedDeriv12_5 (h : ℕ) (R : Poly5s) (k : ℕ) (r : ℕ) : Poly5s :=
  if r = 0 then sep12_5 h R ^ (2 * (k - h) - 1) * MvPolynomial.X 0
  else if r = 1 then sep12_5 h R ^ (2 * (k - h) - 1) * MvPolynomial.X 1
  else if h = 2 ∧ r = 2 then sep12_5 h R ^ (2 * (k - h) - 1) * (2 * MvPolynomial.X 2)
  else sep12_5 h R ^ (2 * (k - h) - 1 - (2 * (r - h) - 1)) * num12_5 h R (r - h)

def taylorCut12_5 (h : ℕ) (R : Poly5s) (k : ℕ) (t a : BaseField) : Poly5s :=
  let xB : BaseField := algebraMap (Polynomial L) BaseField Polynomial.X
  let dx : BaseField := t - xB
  (∑ r ∈ Finset.range (k + 1),
      MvPolynomial.C (dx ^ r * ((r.factorial : ℕ) : BaseField)⁻¹) * clearedDeriv12_5 h R k r) -
    MvPolynomial.C a * sep12_5 h R ^ (2 * (k - h) - 1)

/-- Variable-independence predicate `IsFree5 i f`: variable `i : Fin 5` does not appear in `f`. -/
def IsFree5 (i : Fin 5) (f : Poly5s) : Prop :=
  ∀ m ∈ f.support, m i = 0

lemma isFree5_pderiv_eq_zero {i : Fin 5} {f : Poly5s} (hf : IsFree5 i f) :
    MvPolynomial.pderiv i f = 0 := by
  ext m; rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_cases hmem : m + Finsupp.single i 1 ∈ f.support
  · have := hf _ hmem; simp at this
  · rw [MvPolynomial.notMem_support_iff.mp hmem]; simp

lemma isFree5_zero (i : Fin 5) : IsFree5 i 0 := fun _ h => by simp at h
lemma isFree5_C (i : Fin 5) (c : BaseField) : IsFree5 i (MvPolynomial.C c) := fun m hm => by
  have hm0 := Finset.mem_singleton.mp (MvPolynomial.support_C_subset hm); subst hm0; simp
lemma isFree5_add {i : Fin 5} {f g : Poly5s} (hf : IsFree5 i f) (hg : IsFree5 i g) : IsFree5 i (f + g) :=
  fun m hm => (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim (hf m) (hg m)
lemma isFree5_neg {i : Fin 5} {f : Poly5s} (hf : IsFree5 i f) : IsFree5 i (-f) :=
  fun m hm => hf m (by simpa using hm)
lemma isFree5_sub {i : Fin 5} {f g : Poly5s} (hf : IsFree5 i f) (hg : IsFree5 i g) : IsFree5 i (f - g) := by
  rw [sub_eq_add_neg]; exact isFree5_add hf (isFree5_neg hg)
lemma isFree5_mul {i : Fin 5} {f g : Poly5s} (hf : IsFree5 i f) (hg : IsFree5 i g) : IsFree5 i (f * g) := by
  intro m hm; obtain ⟨m1, h1, m2, h2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
  simp [hf m1 h1, hg m2 h2]
lemma isFree5_pow {i : Fin 5} {f : Poly5s} (hf : IsFree5 i f) : ∀ n, IsFree5 i (f ^ n)
  | 0 => isFree5_C i 1
  | n + 1 => by rw [pow_succ]; exact isFree5_mul (isFree5_pow hf n) hf
lemma isFree5_pderivX5 {i : Fin 5} {f : Poly5s} (hf : IsFree5 i f) : IsFree5 i (pderivX5 f) :=
  fun m hm => hf m (support_pderivX5_subset f hm)
lemma isFree5_pderiv {i j : Fin 5} {f : Poly5s} (hf : IsFree5 i f) : IsFree5 i (MvPolynomial.pderiv j f) := by
  intro m hm
  have hmem : m + Finsupp.single j 1 ∈ f.support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
    exact MvPolynomial.mem_support_iff.mpr fun h => hm (by simp [h])
  have h0 := hf _ hmem; simp at h0; omega
lemma isFree5_X_of_ne {i j : Fin 5} (hij : j ≠ i) : IsFree5 i (MvPolynomial.X j) := fun m hm => by
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; simp [Finsupp.single_apply, hij]

lemma isFree5_D12_5 {h : ℕ} (hh : h = 1 ∨ h = 2) {i : Fin 5} (hi : i = 3 ∨ i = 4 ∨ (h = 1 ∧ i = 2))
    {f : Poly5s} (hf : IsFree5 i f) : IsFree5 i (D12_5 h f) := by
  unfold D12_5
  split_ifs with h1
  · refine isFree5_add (isFree5_pderivX5 hf) (isFree5_mul (isFree5_X_of_ne ?_) (isFree5_pderiv hf))
    rcases hi with rfl | rfl | ⟨_, rfl⟩ <;> decide
  · refine isFree5_add (isFree5_add (isFree5_pderivX5 hf) (isFree5_mul (isFree5_X_of_ne ?_) (isFree5_pderiv hf)))
      (isFree5_mul (isFree5_mul (isFree5_C i _) (isFree5_X_of_ne ?_)) (isFree5_pderiv hf))
    · rcases hi with rfl | rfl | ⟨h1', _⟩
      · decide
      · decide
      · exact (h1 h1').elim
    · rcases hi with rfl | rfl | ⟨h1', _⟩
      · decide
      · decide
      · exact (h1 h1').elim

lemma isFree5_sep12_5 {h : ℕ} {i : Fin 5} {f : Poly5s} (hf : IsFree5 i f) : IsFree5 i (sep12_5 h f) := by
  unfold sep12_5; split_ifs
  · exact isFree5_pderiv hf
  · exact isFree5_mul (isFree5_C i _) (isFree5_pderiv hf)

lemma isFree5_flow12_5 {h : ℕ} (hh : h = 1 ∨ h = 2) {i : Fin 5} (hi : i = 3 ∨ i = 4 ∨ (h = 1 ∧ i = 2))
    {R f : Poly5s} (hR : IsFree5 i R) (hf : IsFree5 i f) : IsFree5 i (flow12_5 h R f) :=
  isFree5_sub (isFree5_mul (isFree5_sep12_5 hR) (isFree5_D12_5 hh hi hf))
    (isFree5_mul (isFree5_D12_5 hh hi hR) (isFree5_sep12_5 hf))

lemma isFree5_num12_5 {h : ℕ} (hh : h = 1 ∨ h = 2) {i : Fin 5} (hi : i = 3 ∨ i = 4 ∨ (h = 1 ∧ i = 2))
    {R : Poly5s} (hR : IsFree5 i R) : ∀ m, IsFree5 i (num12_5 h R m)
  | 0 => isFree5_zero i
  | 1 => isFree5_neg (isFree5_D12_5 hh hi hR)
  | m + 2 => isFree5_sub
      (isFree5_mul (isFree5_sep12_5 hR) (isFree5_flow12_5 hh hi hR (isFree5_num12_5 hh hi hR (m + 1))))
      (isFree5_mul (isFree5_mul (isFree5_C i _) (isFree5_num12_5 hh hi hR (m + 1)))
        (isFree5_flow12_5 hh hi hR (isFree5_sep12_5 hR)))

lemma isFree5_taylorCut12_5 {h : ℕ} (hh : h = 1 ∨ h = 2) {i : Fin 5} (hi : i = 3 ∨ i = 4)
    {R : Poly5s} (hR : IsFree5 i R) (k : ℕ) (t a : BaseField) :
    IsFree5 i (taylorCut12_5 h R k t a) := by
  have hi' : i = 3 ∨ i = 4 ∨ (h = 1 ∧ i = 2) := hi.elim Or.inl (Or.inr ∘ Or.inl)
  have hcl : ∀ r, IsFree5 i (clearedDeriv12_5 h R k r) := fun r => by
    unfold clearedDeriv12_5
    split_ifs
    · exact isFree5_mul (isFree5_pow (isFree5_sep12_5 hR) _) (isFree5_X_of_ne (by rcases hi with rfl | rfl <;> decide))
    · exact isFree5_mul (isFree5_pow (isFree5_sep12_5 hR) _) (isFree5_X_of_ne (by rcases hi with rfl | rfl <;> decide))
    · exact isFree5_mul (isFree5_pow (isFree5_sep12_5 hR) _)
        (isFree5_mul (isFree5_C i _) (isFree5_X_of_ne (by rcases hi with rfl | rfl <;> decide)))
    · exact isFree5_mul (isFree5_pow (isFree5_sep12_5 hR) _) (isFree5_num12_5 hh hi' hR _)
  unfold taylorCut12_5
  refine isFree5_sub ?_ (isFree5_mul (isFree5_C i _) (isFree5_pow (isFree5_sep12_5 hR) _))
  have hsum : ∀ s : Finset ℕ, IsFree5 i (∑ r ∈ s,
      MvPolynomial.C ((t - algebraMap (Polynomial L) BaseField Polynomial.X) ^ r *
        ((r.factorial : ℕ) : BaseField)⁻¹) * clearedDeriv12_5 h R k r) := by
    classical
    intro s; induction s using Finset.induction_on with
    | empty => simpa using isFree5_zero i
    | insert r s hr ih =>
      rw [Finset.sum_insert hr]; exact isFree5_add (isFree5_mul (isFree5_C i _) (hcl r)) ih
  exact hsum _

lemma dX_eval_polyJetPoint5_12 {p : Polynomial L} {h : ℕ} (hh : h = 1 ∨ h = 2) {f : Poly5s}
    (hf4 : IsFree5 4 f) (hf3 : IsFree5 3 f) (hf2 : h = 1 → IsFree5 2 f) :
    dX (MvPolynomial.eval (polyJetPoint5 p) f) =
      MvPolynomial.eval (polyJetPoint5 p) (D12_5 h f) +
        MvPolynomial.eval (polyJetPoint5 p) (sep12_5 h f) *
          algebraMap (Polynomial L) BaseField (Polynomial.derivative^[h + 1] p) := by
  rw [dX_eval5, Fin.sum_univ_five, isFree5_pderiv_eq_zero hf4, isFree5_pderiv_eq_zero hf3]
  simp only [map_zero, mul_zero, add_zero]
  rw [dX_polyJetPoint5_0, dX_polyJetPoint5_1, dX_polyJetPoint5_2]
  rcases hh with rfl | rfl
  · rw [isFree5_pderiv_eq_zero (hf2 rfl), map_zero, mul_zero, add_zero]
    simp only [D12_5, sep12_5, ite_true, map_add, map_mul, MvPolynomial.eval_X, polyJetPoint5,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Function.iterate_succ_apply', Function.iterate_zero, id_eq]
    have h2 : (2 : BaseField) * algebraMap (Polynomial L) BaseField (hasse2 p) =
        algebraMap (Polynomial L) BaseField (Polynomial.derivative (Polynomial.derivative p)) := by
      rw [← map_ofNat (algebraMap (Polynomial L) BaseField) 2, ← map_mul, two_mul_hasse2]
    rw [h2]; ring
  · simp only [D12_5, sep12_5, show (2 : ℕ) ≠ 1 by decide, ite_false, map_add, map_mul, map_ofNat,
      MvPolynomial.eval_C, MvPolynomial.eval_X, polyJetPoint5, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons]
    have h3 : (3 : BaseField) * algebraMap (Polynomial L) BaseField (hasse3 p) =
        (2 : BaseField)⁻¹ * algebraMap (Polynomial L) BaseField (Polynomial.derivative^[3] p) := by
      apply mul_left_cancel₀ two_ne_zero_baseField
      rw [mul_inv_cancel_left₀ two_ne_zero_baseField, ← mul_assoc,
        show (2 : BaseField) * 3 = 6 by norm_num,
        ← map_ofNat (algebraMap (Polynomial L) BaseField) 6, ← map_mul, six_mul_hasse3]
    rw [h3]; ring

lemma eval_taylorCut12_5_node {p : Polynomial L} {h : ℕ} (hh : h = 1 ∨ h = 2) {R : Poly5s}
    (hR4 : IsFree5 4 R) (hR3 : IsFree5 3 R) (hR2 : h = 1 → IsFree5 2 R)
    (hon : MvPolynomial.eval (polyJetPoint5 p) R = 0)
    {k : ℕ} (hk : h + 1 ≤ k) (hkp : k < p7000) (hdeg : p.natDegree ≤ k) (x a : L) :
    MvPolynomial.eval (polyJetPoint5 p)
        (taylorCut12_5 h R k (algebraMap L BaseField x) (algebraMap L BaseField a)) =
      MvPolynomial.eval (polyJetPoint5 p) (sep12_5 h R) ^ (2 * (k - h) - 1) *
        algebraMap (Polynomial L) BaseField (Polynomial.C (p.eval x - a)) := by
  have hflow_ev : ∀ f : Poly5s, IsFree5 4 f → IsFree5 3 f → (h = 1 → IsFree5 2 f) →
      MvPolynomial.eval (polyJetPoint5 p) (flow12_5 h R f) =
        MvPolynomial.eval (polyJetPoint5 p) (sep12_5 h R) * dX (MvPolynomial.eval (polyJetPoint5 p) f) := by
    intro f hf4 hf3 hf2
    have hRder := dX_eval_polyJetPoint5_12 (p := p) hh hR4 hR3 hR2
    rw [hon, dX_zero] at hRder
    rw [flow12_5, map_sub, map_mul, map_mul, dX_eval_polyJetPoint5_12 (p := p) hh hf4 hf3 hf2]
    linear_combination MvPolynomial.eval (polyJetPoint5 p) (sep12_5 h f) * hRder
  have hnum : ∀ m : ℕ, 1 ≤ m →
      MvPolynomial.eval (polyJetPoint5 p) (num12_5 h R m) =
        MvPolynomial.eval (polyJetPoint5 p) (sep12_5 h R) ^ (2 * m - 1) *
          algebraMap (Polynomial L) BaseField (Polynomial.derivative^[m + h] p) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero =>
        simp only [Nat.zero_add, Nat.mul_one, show 2 - 1 = 1 by decide, pow_one, num12_5, map_neg]
        have hRder := dX_eval_polyJetPoint5_12 (p := p) hh hR4 hR3 hR2
        rw [hon, dX_zero] at hRder
        rw [show 1 + h = h + 1 by omega]; linear_combination hRder
      | succ m =>
        have hprev := ih (Nat.succ_pos m)
        rw [num12_5, map_sub, map_mul, map_mul, map_mul, MvPolynomial.eval_C,
          hflow_ev _ (isFree5_num12_5 hh (Or.inr (Or.inl rfl)) hR4 _)
            (isFree5_num12_5 hh (Or.inl rfl) hR3 _)
            (fun h1 => isFree5_num12_5 hh (Or.inr (Or.inr ⟨h1, rfl⟩)) (hR2 h1) _),
          hflow_ev _ (isFree5_sep12_5 hR4) (isFree5_sep12_5 hR3) (fun h1 => isFree5_sep12_5 (hR2 h1)),
          hprev, dX_mul, dX_pow, dX_algebraMap]
        have hiter : (Polynomial.derivative^[m + 1 + h] p).derivative = Polynomial.derivative^[m + 2 + h] p := by
          rw [show m + 2 + h = (m + 1 + h) + 1 by omega, Function.iterate_succ_apply']
        rw [hiter]
        let t := 2 * (m + 1) - 2
        have ht1 : 2 * (m + 1) - 1 = t + 1 := by omega
        have ht2 : 2 * (m + 2) - 1 = t + 3 := by omega
        rw [ht1, ht2, Nat.add_sub_cancel]; ring
  have hcl : ∀ r ≤ k, MvPolynomial.eval (polyJetPoint5 p) (clearedDeriv12_5 h R k r) =
      MvPolynomial.eval (polyJetPoint5 p) (sep12_5 h R) ^ (2 * (k - h) - 1) *
        algebraMap (Polynomial L) BaseField (Polynomial.derivative^[r] p) := by
    intro r hr
    unfold clearedDeriv12_5
    split_ifs with h0 h1 h2
    · subst h0; simp [polyJetPoint5]
    · subst h1; simp [polyJetPoint5]
    · obtain ⟨rfl, rfl⟩ := h2
      simp only [map_mul, map_pow, map_ofNat, MvPolynomial.eval_X, polyJetPoint5,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      congr 1; rw [← map_ofNat (algebraMap (Polynomial L) BaseField) 2, ← map_mul, two_mul_hasse2]; rfl
    · have hrh : 1 ≤ r - h := by rcases hh with rfl | rfl <;> omega
      rw [map_mul, map_pow, hnum (r - h) hrh, ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel (by omega : 2 * (r - h) - 1 ≤ 2 * (k - h) - 1),
        Nat.sub_add_cancel (by omega : h ≤ r)]
  unfold taylorCut12_5
  rw [map_sub, map_sum, map_mul, map_pow, MvPolynomial.eval_C]
  have hdx : algebraMap L BaseField x - algebraMap (Polynomial L) BaseField Polynomial.X =
      algebraMap (Polynomial L) BaseField (Polynomial.C x - Polynomial.X) := by rw [map_sub]; rfl
  have hsum : ∑ r ∈ Finset.range (k + 1),
      MvPolynomial.eval (polyJetPoint5 p)
        (MvPolynomial.C ((algebraMap L BaseField x - algebraMap (Polynomial L) BaseField Polynomial.X) ^ r *
          ((r.factorial : ℕ) : BaseField)⁻¹) * clearedDeriv12_5 h R k r) =
      MvPolynomial.eval (polyJetPoint5 p) (sep12_5 h R) ^ (2 * (k - h) - 1) *
        algebraMap (Polynomial L) BaseField (Polynomial.C (p.eval x)) := by
    have ht := poly_taylor_eval p hdeg hkp x
    dsimp only at ht
    rw [← ht, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [map_mul, MvPolynomial.eval_C, hcl r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)), hdx]
    ring
  rw [hsum, Polynomial.C_sub, map_sub]
  change _ - algebraMap (Polynomial L) BaseField (Polynomial.C a) * _ = _
  ring

lemma cap_taylorCut12_5 {h : ℕ} (hh : h = 1 ∨ h = 2) {B J : ℕ} (hb : 1 ≤ B) (hj : h ≤ J)
    {R : Poly5s} (hR : HasCap5BJ R B J 0) {k : ℕ} (hk : h + 1 ≤ k) (t a : BaseField) :
    HasCap5BJ (taylorCut12_5 h R k t a) (2 * k * B) (2 * k * J) 0 := by
  have hboxR := box5_of_hasCap5BJ hR
  have hbox_sep : ∀ {f : Poly5s} {b j : ℤ}, Box5 f b j 0 → Box5 (sep12_5 h f) (b - 1) (j - h) 0 := by
    intro f b j hf; unfold sep12_5; split_ifs with h1
    · subst h1; intro m hm; have hx := hf _ (Box5.pd_mem 1 hm); simp at hx; omega
    · have hh2 : h = 2 := hh.resolve_left h1
      subst hh2; apply Box5.cmul; intro m hm; have hx := hf _ (Box5.pd_mem 2 hm); simp at hx; omega
  have hbox_D : ∀ {f : Poly5s} {b j : ℤ}, Box5 f b j 0 → Box5 (D12_5 h f) b (j + 1) 0 := by
    intro f b j hf; unfold D12_5; split_ifs with h1
    · refine Box5.add (Box5.mono (fun m hm => hf m (support_pderivX5_subset f hm)) le_rfl (by omega) le_rfl) ?_
      have hp : Box5 (MvPolynomial.pderiv 0 f) (b - 1) j 0 := fun m hm => by have hx := hf _ (Box5.pd_mem 0 hm); simp at hx; omega
      have hX : Box5 (MvPolynomial.X 1) 1 1 0 := fun m hm => by rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; simp
      exact (hX.mul hp).mono (by omega) (by omega) le_rfl
    · refine Box5.add (Box5.add (Box5.mono (fun m hm => hf m (support_pderivX5_subset f hm)) le_rfl (by omega) le_rfl) ?_) ?_
      · have hp : Box5 (MvPolynomial.pderiv 0 f) (b - 1) j 0 := fun m hm => by have hx := hf _ (Box5.pd_mem 0 hm); simp at hx; omega
        have hX : Box5 (MvPolynomial.X 1) 1 1 0 := fun m hm => by rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; simp
        exact (hX.mul hp).mono (by omega) (by omega) le_rfl
      · have hp : Box5 (MvPolynomial.pderiv 1 f) (b - 1) (j - 1) 0 := fun m hm => by have hx := hf _ (Box5.pd_mem 1 hm); simp at hx; omega
        have hX : Box5 (2 * MvPolynomial.X 2) 1 2 0 := by
          have h1' : Box5 (MvPolynomial.X 2) 1 2 0 := fun m hm => by rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; simp
          simpa [map_ofNat] using h1'.cmul 2
        exact (hX.mul hp).mono (by omega) (by omega) le_rfl
  have hbox_flow : ∀ {f g : Poly5s} {b j B' J' : ℤ}, Box5 f b j 0 → Box5 g B' J' 0 →
      Box5 (flow12_5 h f g) (b + B' - 1) (j + J' + 1 - h) 0 := fun hf hg =>
    ((hbox_sep hf).mul (hbox_D hg)).mono (by omega) (by omega) (by omega) |>.sub
      (((hbox_D hf).mul (hbox_sep hg)).mono (by omega) (by omega) (by omega))
  have hbZ : (1 : ℤ) ≤ B := by omega
  have hjZ : (h : ℤ) ≤ J := by omega
  have hkZ : (h : ℤ) + 1 ≤ k := by omega
  have h2kh : ((2 * (k - h) - 1 : ℕ) : ℤ) = 2 * ((k : ℤ) - (h : ℤ)) - 1 := by omega
  have hbox_num : ∀ m : ℕ, 1 ≤ m → Box5 (num12_5 h R m) (2 * (m : ℤ) * (B : ℤ)) (2 * (m : ℤ) * (J : ℤ)) 0 := by
    intro m; induction m with
    | zero => intro hm; omega
    | succ m ih =>
      intro _
      cases m with
      | zero =>
        exact (hbox_D hboxR).neg.mono (by push_cast; nlinarith) (by push_cast; rcases hh with rfl | rfl <;> nlinarith) le_rfl
      | succ m =>
        have hp := ih (Nat.succ_pos m)
        rw [num12_5]
        have h1 : Box5 (sep12_5 h R * flow12_5 h R (num12_5 h R (m + 1)))
            (2 * ((m + 2 : ℕ) : ℤ) * (B : ℤ)) (2 * ((m + 2 : ℕ) : ℤ) * (J : ℤ)) 0 :=
          ((hbox_sep hboxR).mul (hbox_flow hboxR hp)).mono
            (by rcases hh with rfl | rfl <;> (push_cast; nlinarith))
            (by rcases hh with rfl | rfl <;> (push_cast; nlinarith)) (by simp)
        have h2 : Box5 (MvPolynomial.C ((2 * (m + 1) - 1 : ℕ) : BaseField) * num12_5 h R (m + 1) * flow12_5 h R (sep12_5 h R))
            (2 * ((m + 2 : ℕ) : ℤ) * (B : ℤ)) (2 * ((m + 2 : ℕ) : ℤ) * (J : ℤ)) 0 :=
          ((hp.cmul _).mul (hbox_flow hboxR (hbox_sep hboxR))).mono
            (by rcases hh with rfl | rfl <;> (push_cast; nlinarith))
            (by rcases hh with rfl | rfl <;> (push_cast; nlinarith)) (by simp)
        exact h1.sub h2
  have hcl : ∀ r ≤ k, Box5 (clearedDeriv12_5 h R k r) ((2 * k * B : ℕ) : ℤ) ((2 * k * J : ℕ) : ℤ) 0 := by
    intro r hr; unfold clearedDeriv12_5
    split_ifs with h0 h1 h2
    · have hX : Box5 (MvPolynomial.X 0) 1 0 0 := fun m hm => by rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; simp
      exact (((hbox_sep hboxR).pow _).mul hX).mono
        (by push_cast; rw [h2kh]; rcases hh with rfl | rfl <;> nlinarith)
        (by push_cast; rw [h2kh]; rcases hh with rfl | rfl <;> nlinarith) (by simp)
    · have hX : Box5 (MvPolynomial.X 1) 1 1 0 := fun m hm => by rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; simp
      exact (((hbox_sep hboxR).pow _).mul hX).mono
        (by push_cast; rw [h2kh]; rcases hh with rfl | rfl <;> nlinarith)
        (by push_cast; rw [h2kh]; rcases hh with rfl | rfl <;> nlinarith) (by simp)
    · have hX : Box5 (2 * MvPolynomial.X 2) 1 2 0 := by
        have h1' : Box5 (MvPolynomial.X 2) 1 2 0 := fun m hm => by rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; simp
        simpa [map_ofNat] using h1'.cmul 2
      exact (((hbox_sep hboxR).pow _).mul hX).mono
        (by push_cast; rw [h2kh]; rcases hh with rfl | rfl <;> nlinarith)
        (by push_cast; rw [h2kh]; rcases hh with rfl | rfl <;> nlinarith) (by simp)
    · have hrh : 1 ≤ r - h := by rcases hh with rfl | rfl <;> omega
      have hdiff : ((2 * (k - h) - 1 - (2 * (r - h) - 1) : ℕ) : ℤ) = 2 * ((k : ℤ) - (r : ℤ)) := by
        rcases hh with rfl | rfl <;> omega
      have hrhZ : ((r - h : ℕ) : ℤ) = (r : ℤ) - (h : ℤ) := by rcases hh with rfl | rfl <;> omega
      exact (((hbox_sep hboxR).pow _).mul (hbox_num (r - h) hrh)).mono
        (by push_cast; rw [hdiff, hrhZ]; rcases hh with rfl | rfl <;> nlinarith)
        (by push_cast; rw [hdiff, hrhZ]; rcases hh with rfl | rfl <;> nlinarith) (by simp)
  let xB : BaseField := algebraMap (Polynomial L) BaseField Polynomial.X
  let dx : BaseField := t - xB
  have hsum : ∀ s : Finset ℕ, (∀ r ∈ s, r ≤ k) →
      Box5 (∑ r ∈ s, MvPolynomial.C (dx ^ r * ((r.factorial : ℕ) : BaseField)⁻¹) * clearedDeriv12_5 h R k r)
        ((2 * k * B : ℕ) : ℤ) ((2 * k * J : ℕ) : ℤ) 0 := by
    classical
    intro s hs; induction s using Finset.induction_on with
    | empty => simpa using Box5.zero (by positivity) (by positivity) le_rfl
    | insert r s hr ih =>
      rw [Finset.sum_insert hr]
      exact ((hcl r (hs r (Finset.mem_insert_self _ _))).cmul _).add
        (ih fun x hx => hs x (Finset.mem_insert_of_mem hx))
  have h2 : Box5 (MvPolynomial.C a * sep12_5 h R ^ (2 * (k - h) - 1)) ((2 * k * B : ℕ) : ℤ) ((2 * k * J : ℕ) : ℤ) 0 :=
    (((hbox_sep hboxR).pow _).cmul a).mono
      (by push_cast; rw [h2kh]; rcases hh with rfl | rfl <;> nlinarith)
      (by push_cast; rw [h2kh]; rcases hh with rfl | rfl <;> nlinarith) (by simp)
  exact ((hsum (Finset.range (k + 1)) fun r hr => Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)).sub h2).toHasCap5BJ

/-- Extract the coefficient of `(X i)^d` in `f : Poly5s` (returning an `IsFree5 i` polynomial of smaller/equal cap). -/
def varCoeff5 (i : Fin 5) (d : ℕ) (f : Poly5s) : Poly5s :=
  ∑ m ∈ f.support.filter (fun m => m i = d),
    MvPolynomial.monomial (m - Finsupp.single i d) (f.coeff m)

lemma coeff_varCoeff5 (i : Fin 5) (d : ℕ) (f : Poly5s) (u : Fin 5 →₀ ℕ) :
    (varCoeff5 i d f).coeff u = if u i = 0 then f.coeff (u + Finsupp.single i d) else 0 := by
  unfold varCoeff5
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  split_ifs with hu0
  · by_cases hmem : u + Finsupp.single i d ∈ f.support
    · rw [Finset.sum_eq_single (u + Finsupp.single i d)]
      · have hsub : u + Finsupp.single i d - Finsupp.single i d = u := by
          ext j; simp [Finsupp.tsub_apply, Finsupp.add_apply]
        rw [hsub, ite_eq_left rfl]
      · intro m hm hne
        rw [ite_eq_right]; intro heq; apply hne
        have hmi : m i = d := (Finset.mem_filter.mp hm).2
        rw [← heq]; ext j
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hj : i = j
        · subst hj; rw [ite_eq_left rfl]; omega
        · rw [ite_eq_right hj]; omega
      · intro hni; exact (hni (Finset.mem_filter.mpr ⟨hmem, by simp [hu0]⟩)).elim
    · rw [MvPolynomial.notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [ite_eq_right]; intro heq
      have hmi : m i = d := (Finset.mem_filter.mp hm).2
      have hmeq : m = u + Finsupp.single i d := by
        rw [← heq]; ext j; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hj : i = j
        · subst hj; rw [ite_eq_left rfl]; omega
        · rw [ite_eq_right hj]; omega
      exact hmem (hmeq ▸ (Finset.mem_filter.mp hm).1)
  · refine Finset.sum_eq_zero fun m hm => ?_
    rw [ite_eq_right]; intro heq
    have hmi : m i = d := (Finset.mem_filter.mp hm).2
    have := congrArg (fun g : Fin 5 →₀ ℕ => g i) heq
    simp [hmi] at this; exact hu0 this.symm

lemma isFree5_varCoeff5 (i : Fin 5) (d : ℕ) (f : Poly5s) : IsFree5 i (varCoeff5 i d f) := fun m hm => by
  rw [MvPolynomial.mem_support_iff, coeff_varCoeff5] at hm
  by_contra hne; rw [ite_eq_right hne] at hm; exact hm rfl

lemma isFree5_varCoeff5_of_isFree5 {i j : Fin 5} (d : ℕ) {f : Poly5s} (hf : IsFree5 j f) :
    IsFree5 j (varCoeff5 i d f) := fun m hm => by
  rw [MvPolynomial.mem_support_iff, coeff_varCoeff5] at hm
  split_ifs at hm with h0
  · have hmem : m + Finsupp.single i d ∈ f.support := MvPolynomial.mem_support_iff.mpr hm
    have h0' := hf _ hmem; simp at h0'; omega
  · exact (hm rfl).elim

lemma hasCap5BJ_varCoeff5 {B J : ℕ} (i : Fin 5) (d : ℕ) {f : Poly5s} (hf : HasCap5BJ f B J 0) :
    HasCap5BJ (varCoeff5 i d f) B J 0 := fun m hm => by
  rw [MvPolynomial.mem_support_iff, coeff_varCoeff5] at hm
  split_ifs at hm with h0
  · have hmem : m + Finsupp.single i d ∈ f.support := MvPolynomial.mem_support_iff.mpr hm
    have hbox := hf _ hmem
    simp only [Support5BJ, Set.mem_ofPred_eq, Finsupp.add_apply, Finsupp.single_apply] at hbox ⊢
    fin_cases i <;> (simp at hbox ⊢; omega)
  · exact (hm rfl).elim

lemma eq_sum_varCoeff5 (i : Fin 5) (f : Poly5s) :
    f = ∑ d ∈ Finset.range (f.degreeOf i + 1), varCoeff5 i d f * MvPolynomial.X i ^ d := by
  ext m
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ d : ℕ, (varCoeff5 i d f * MvPolynomial.X i ^ d).coeff m =
      if m i = d then f.coeff m else 0 := fun d => by
    have hX : (MvPolynomial.X i ^ d : Poly5s) = MvPolynomial.monomial (Finsupp.single i d) 1 := by
      rw [MvPolynomial.X_pow_eq_monomial]
    rw [hX, mul_comm, MvPolynomial.coeff_monomial_mul', one_mul]
    split_ifs with hle hEq
    · rw [coeff_varCoeff5, ite_eq_left (by simp [hEq])]
      congr 1; ext j; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hj : i = j
      · subst hj; rw [ite_eq_left rfl]; omega
      · rw [ite_eq_right hj]; omega
    · rw [coeff_varCoeff5, ite_eq_right (by
        have h1 : d ≤ m i := by simpa using hle i
        simp; omega)]
    · exfalso; apply hle; intro j
      simp only [Finsupp.single_apply]; split_ifs with hj
      · subst hj; omega
      · exact Nat.zero_le _
    · rfl
  simp_rw [hterm]
  by_cases hm : m ∈ f.support
  · have hle : m i ≤ f.degreeOf i := by
      rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 5 →₀ ℕ => s i) hm
    rw [Finset.sum_eq_single (m i)]
    · simp
    · intro d _ hd; rw [ite_eq_right (Ne.symm hd)]
    · intro hni; exact (hni (Finset.mem_range.mpr (by omega))).elim
  · rw [MvPolynomial.notMem_support_iff.mp hm]
    symm
    exact Finset.sum_eq_zero fun d _ => by simp

lemma varCoeff5_degreeOf_ne_zero (i : Fin 5) {f : Poly5s} (hf : f ≠ 0) :
    varCoeff5 i (f.degreeOf i) f ≠ 0 := by
  have hne : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup' hne (fun s : Fin 5 →₀ ℕ => s i)
  have hmi : m i = f.degreeOf i := by
    rw [MvPolynomial.degreeOf_eq_sup, ← Finset.sup'_eq_sup hne]; exact hmax.symm
  intro h0
  have hc := congrArg (fun g : Poly5s => g.coeff (m - Finsupp.single i (f.degreeOf i))) h0
  rw [MvPolynomial.coeff_zero, coeff_varCoeff5, ite_eq_left (by simp [hmi])] at hc
  have heq : m - Finsupp.single i (f.degreeOf i) + Finsupp.single i (f.degreeOf i) = m := by
    ext j; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases hj : i = j
    · subst hj; rw [ite_eq_left rfl]; omega
    · rw [ite_eq_right hj]; omega
  rw [heq] at hc
  exact MvPolynomial.mem_support_iff.mp hm hc

/-- **Variable Peel-and-Descend Lemma:**
Given a prime ideal `I` (`BaseField` char `p7000`) and a nonzero `f ∈ I` with `HasCap5BJ f B J 0`
and `B < p7000`, for any variable `i : Fin 5` (`i ≠ 4`), EITHER:
- ALL `X i`-coefficients of `f` lie in `I` (in which case `lc := varCoeff5 i (f.degreeOf i) f` is nonzero,
  `IsFree5 i lc`, `lc ∈ I`, `HasCap5BJ lc B J 0`, and preserves any `IsFree5 j f`), OR
- there exists `g ∈ I` with `HasCap5BJ g B J 0`, `1 ≤ g.degreeOf i`, `MvPolynomial.pderiv i g ∉ I`,
  and preserving any `IsFree5 j f`! -/
lemma peel_or_pderiv_not_mem {I : Ideal Poly5s} (hI : I.IsPrime) {B J : ℕ} (hBp : B < p7000)
    (i : Fin 5) (hi4 : i ≠ 4) {f : Poly5s} (hf_ne : f ≠ 0) (hfI : f ∈ I) (hf_cap : HasCap5BJ f B J 0) :
    (∀ d : ℕ, varCoeff5 i d f ∈ I) ∨
      ∃ g : Poly5s, g ∈ I ∧ MvPolynomial.pderiv i g ∉ I ∧ HasCap5BJ g B J 0 ∧
        1 ≤ g.degreeOf i ∧ ∀ j : Fin 5, IsFree5 j f → IsFree5 j g := by
  classical
  by_cases hall : ∀ d : ℕ, varCoeff5 i d f ∈ I
  · exact Or.inl hall
  · right
    push Not at hall
    -- Let `Sbad` be the nonempty finset of degrees `d ≤ f.degreeOf i` with `varCoeff5 i d f ∉ I`.
    have hex : ∃ d ∈ Finset.range (f.degreeOf i + 1), varCoeff5 i d f ∉ I := by
      obtain ⟨d, hd⟩ := hall
      refine ⟨d, Finset.mem_range.mpr ?_, hd⟩
      by_contra hgt
      have h0 : varCoeff5 i d f = 0 := by
        ext u; rw [MvPolynomial.coeff_zero, coeff_varCoeff5]
        split_ifs with hu0
        · apply MvPolynomial.notMem_support_iff.mp; intro hmem
          have hle : (u + Finsupp.single i d) i ≤ f.degreeOf i := by
            rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 5 →₀ ℕ => s i) hmem
          simp [hu0] at hle; omega
        · rfl
      exact hd (h0 ▸ I.zero_mem)
    let Sbad := (Finset.range (f.degreeOf i + 1)).filter fun d => varCoeff5 i d f ∉ I
    have hSbad_ne : Sbad.Nonempty := by
      obtain ⟨d, hd1, hd2⟩ := hex; exact ⟨d, Finset.mem_filter.mpr ⟨hd1, hd2⟩⟩
    let dmax := Sbad.max' hSbad_ne
    have hdmax_mem : dmax ∈ Sbad := Finset.max'_mem Sbad hSbad_ne
    have hdmax_not : varCoeff5 i dmax f ∉ I := (Finset.mem_filter.mp hdmax_mem).2
    have hdmax_le : dmax ≤ f.degreeOf i := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hdmax_mem).1)
    -- Define `g0 := ∑ d ∈ range (dmax + 1), varCoeff5 i d f * X i ^ d`: `g0 ∈ I` and `dmax ≥ 1`!
    let g0 : Poly5s := ∑ d ∈ Finset.range (dmax + 1), varCoeff5 i d f * MvPolynomial.X i ^ d
    have hg0_I : g0 ∈ I := by
      have hdiff : f - g0 = ∑ d ∈ (Finset.range (f.degreeOf i + 1)).filter (fun d => dmax < d),
          varCoeff5 i d f * MvPolynomial.X i ^ d := by
        have hsplit : Finset.range (f.degreeOf i + 1) =
            Finset.range (dmax + 1) ∪ (Finset.range (f.degreeOf i + 1)).filter (fun d => dmax < d) := by
          ext d; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]; omega
        have hdisj : Disjoint (Finset.range (dmax + 1))
            ((Finset.range (f.degreeOf i + 1)).filter (fun d => dmax < d)) := by
          rw [Finset.disjoint_left]; intro d h1 h2
          rw [Finset.mem_range] at h1; rw [Finset.mem_filter] at h2; omega
        conv_lhs => rw [eq_sum_varCoeff5 i f, hsplit, Finset.sum_union hdisj]
        dsimp only [g0]; abel
      have htail : f - g0 ∈ I := by
        rw [hdiff]; refine Ideal.sum_mem I fun d hd => ?_
        have hd_lt := (Finset.mem_filter.mp hd).2
        have hd_in : varCoeff5 i d f ∈ I := by
          by_contra hnot
          have hmem : d ∈ Sbad := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd).1, hnot⟩
          exact (not_le_of_gt hd_lt) (Finset.le_max' Sbad d hmem)
        exact Ideal.mul_mem_right _ I hd_in
      have := I.sub_mem hfI htail; rwa [sub_sub_cancel] at this
    have hdmax_pos : 1 ≤ dmax := by
      by_contra h0
      have hd0 : dmax = 0 := by omega
      simp only [g0, hd0, Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one] at hg0_I
      rw [hd0] at hdmax_not
      exact hdmax_not hg0_I
    have hg0_cap : HasCap5BJ g0 B J 0 := by
      intro m hm
      have hsub : g0.support ⊆ f.support := by
        intro u hu
        rw [MvPolynomial.mem_support_iff] at hu ⊢
        intro hf0; apply hu
        rw [MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun d _ => ?_
        have hX : (MvPolynomial.X i ^ d : Poly5s) = MvPolynomial.monomial (Finsupp.single i d) 1 := by
          rw [MvPolynomial.X_pow_eq_monomial]
        rw [hX, mul_comm, MvPolynomial.coeff_monomial_mul', one_mul]
        split_ifs with hle
        · rw [coeff_varCoeff5]
          split_ifs with h0
          · have heq : u - Finsupp.single i d + Finsupp.single i d = u := by
              ext j; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
              by_cases hj : i = j
              · subst hj; rw [ite_eq_left rfl]; have := hle i; simp at this; omega
              · rw [ite_eq_right hj]; omega
            rw [heq, hf0]
          · rfl
        · rfl
      exact hf_cap m (hsub hm)
    have hg0_free : ∀ j : Fin 5, IsFree5 j f → IsFree5 j g0 := fun j hj m hm => by
      have hsub : g0.support ⊆ f.support := by
        intro u hu; rw [MvPolynomial.mem_support_iff] at hu ⊢; intro hf0; apply hu
        rw [MvPolynomial.coeff_sum]; refine Finset.sum_eq_zero fun d _ => ?_
        rw [MvPolynomial.X_pow_eq_monomial, mul_comm, MvPolynomial.coeff_monomial_mul', one_mul]
        split_ifs with hle
        · rw [coeff_varCoeff5]; split_ifs
          · have heq : u - Finsupp.single i d + Finsupp.single i d = u := by
              ext t; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
              by_cases ht : i = t
              · subst ht; rw [ite_eq_left rfl]; have := hle i; simp at this; omega
              · rw [ite_eq_right ht]; omega
            rw [heq, hf0]
          · rfl
        · rfl
      exact hj m (hsub hm)
    have hdmax_lt : dmax < p7000 := by
      have hle : f.degreeOf i ≤ B := by
        rw [MvPolynomial.degreeOf_eq_sup]; refine Finset.sup_le fun m hm => ?_
        have hbox := hf_cap m hm; simp only [Support5BJ, Set.mem_ofPred_eq] at hbox
        fin_cases i <;> simp at hbox ⊢ <;> try omega
      omega
    -- Compute `(pderiv i)^[dmax] g0 = C (dmax!) * varCoeff5 i dmax f ∉ I`!
    have hiter_top : (MvPolynomial.pderiv i)^[dmax] g0 =
        MvPolynomial.C ((dmax.factorial : ℕ) : BaseField) * varCoeff5 i dmax f := by
      have hpd_pow : ∀ (r d : ℕ) (c : Poly5s), IsFree5 i c →
          (MvPolynomial.pderiv i)^[r] (c * MvPolynomial.X i ^ d) =
            if r ≤ d then MvPolynomial.C (((d.descFactorial r : ℕ) : BaseField)) * c * MvPolynomial.X i ^ (d - r)
            else 0 := by
        intro r; induction r with
        | zero => intro d c _; simp
        | succ r ih =>
          intro d c hc
          rw [Function.iterate_succ_apply', ih d c hc]
          split_ifs with h1 h2
          · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
              MvPolynomial.pderiv_C, isFree5_pderiv_eq_zero hc, mul_zero, mul_zero, add_zero, mul_zero, add_zero,
              MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one]
            have hdesc : d.descFactorial (r + 1) = (d - r) * d.descFactorial r := Nat.descFactorial_succ d r
            rw [hdesc, Nat.cast_mul, map_mul, show d - r - 1 = d - (r + 1) by omega]
            simp only [map_natCast]; ring
          · have heq : d = r := by omega
            subst heq
            rw [Nat.sub_self, pow_zero, mul_one, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
              MvPolynomial.pderiv_C, isFree5_pderiv_eq_zero hc, mul_zero, mul_zero, add_zero]
          · omega
          · rw [map_zero]
      have hpd_sum : ∀ (r : ℕ) (s : Finset ℕ) (F : ℕ → Poly5s),
          (MvPolynomial.pderiv i)^[r] (∑ d ∈ s, F d) = ∑ d ∈ s, (MvPolynomial.pderiv i)^[r] (F d) := by
        intro r; induction r with
        | zero => intro _ _; simp
        | succ r ih => intro s F; rw [Function.iterate_succ_apply', ih, map_sum]; simp_rw [← Function.iterate_succ_apply']
      dsimp only [g0]; rw [hpd_sum, Finset.sum_eq_single dmax]
      · rw [hpd_pow dmax dmax _ (isFree5_varCoeff5 i dmax f), ite_eq_left le_rfl,
          Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
      · intro d hd hne
        have hlt : d < dmax := by rw [Finset.mem_range] at hd; omega
        rw [hpd_pow dmax d _ (isFree5_varCoeff5 i d f), ite_eq_right (by omega)]
      · intro hni; exact (hni (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim
    have htop_not : (MvPolynomial.pderiv i)^[dmax] g0 ∉ I := by
      rw [hiter_top]; intro hmem
      have hu : IsUnit (MvPolynomial.C ((dmax.factorial : ℕ) : BaseField) : Poly5s) :=
        (isUnit_iff_ne_zero.mpr (factorial_ne_zero_baseField hdmax_lt)).map MvPolynomial.C
      exact hdmax_not ((hI.mem_or_mem hmem).resolve_left fun h => hI.ne_top (Ideal.eq_top_of_isUnit_mem I h hu))
    -- Pick the largest `r < dmax` with `(pderiv i)^[r] g0 ∈ I`!
    let Sgood := (Finset.range dmax).filter fun r => (MvPolynomial.pderiv i)^[r] g0 ∈ I
    have h0_mem : 0 ∈ Sgood := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa using hg0_I⟩
    let rmax := Sgood.max' ⟨0, h0_mem⟩
    have hrmax_mem : rmax ∈ Sgood := Finset.max'_mem Sgood ⟨0, h0_mem⟩
    have hrmax_lt : rmax < dmax := Finset.mem_range.mp (Finset.mem_filter.mp hrmax_mem).1
    have hrmax_I : (MvPolynomial.pderiv i)^[rmax] g0 ∈ I := (Finset.mem_filter.mp hrmax_mem).2
    have hnext_not : MvPolynomial.pderiv i ((MvPolynomial.pderiv i)^[rmax] g0) ∉ I := by
      rw [← Function.iterate_succ_apply' (MvPolynomial.pderiv i) rmax g0]
      change (MvPolynomial.pderiv i)^[rmax + 1] g0 ∉ I
      by_cases hlast : rmax + 1 = dmax
      · rw [hlast]; exact htop_not
      · intro hmem
        have : rmax + 1 ∈ Sgood := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmem⟩
        have := Finset.le_max' Sgood (rmax + 1) this; omega
    have hbox_iter : ∀ r : ℕ, HasCap5BJ ((MvPolynomial.pderiv i)^[r] g0) B J 0 := by
      intro r; induction r with
      | zero => exact hg0_cap
      | succ r ih =>
        rw [Function.iterate_succ_apply']
        intro m hm
        have hmem := Box5.pd_mem i hm
        have hbox := ih _ hmem
        simp only [Support5BJ, Set.mem_ofPred_eq, Finsupp.add_apply, Finsupp.single_apply] at hbox ⊢
        fin_cases i <;> simp at hbox ⊢ <;> try omega
    have hfree_iter : ∀ r : ℕ, ∀ j : Fin 5, IsFree5 j f → IsFree5 j ((MvPolynomial.pderiv i)^[r] g0) := by
      intro r; induction r with
      | zero => exact hg0_free
      | succ r ih => intro j hj; rw [Function.iterate_succ_apply']; exact isFree5_pderiv (ih j hj)
    have hdeg_pos : 1 ≤ ((MvPolynomial.pderiv i)^[rmax] g0).degreeOf i := by
      by_contra h0
      have hfree_i : IsFree5 i ((MvPolynomial.pderiv i)^[rmax] g0) := fun m hm => by
        have hle : m i ≤ ((MvPolynomial.pderiv i)^[rmax] g0).degreeOf i := by
          rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 5 →₀ ℕ => s i) hm
        omega
      rw [isFree5_pderiv_eq_zero hfree_i] at hnext_not
      exact hnext_not I.zero_mem
    exact ⟨(MvPolynomial.pderiv i)^[rmax] g0, hrmax_I, hnext_not, hbox_iter rmax, hdeg_pos, hfree_iter rmax⟩

/-- Constant-`Y` curve count: if a nonzero polynomial `g ∈ BaseField[Y]` lies in a prime `C`, then `|Γ_C| ≤ 1`. -/
lemma static_curve_count_constY_A4 {h_cap T : ℕ} {u del} (M : P1.ModelAt h_cap u del)
    {Γ : Finset K} (F : P1.FamilyAt T M Γ) {C : Ideal Poly5s} (hC : C.IsPrime)
    {g : Poly5s} (hg_ne : g ≠ 0) (hgC : g ∈ C)
    (hg1 : IsFree5 1 g) (hg2 : IsFree5 2 g) (hg3 : IsFree5 3 g) (hg4 : IsFree5 4 g)
    {Γ_C : Finset K} (hsub : Γ_C ⊆ Γ) (pt : K → Fin 5 → BaseField)
    (hpt0 : ∀ γ ∈ Γ_C, pt γ 0 = algebraMap (Polynomial L) BaseField (liftPoly (F.scalar γ)))
    (honC : ∀ γ ∈ Γ_C, C ≤ pointKer5 (pt γ)) :
    Γ_C.card ≤ 1 := by
  classical
  -- Express `g` as a nonzero univariate polynomial `g1 ∈ BaseField[Y]`.
  let toUni : Poly5s →ₐ[BaseField] Polynomial BaseField :=
    MvPolynomial.aeval ![Polynomial.X, 0, 0, 0, 0]
  let fromUni : Polynomial BaseField →ₐ[BaseField] Poly5s :=
    Polynomial.aeval (MvPolynomial.X 0)
  have hfg : ∀ u : Poly5s, IsFree5 1 u → IsFree5 2 u → IsFree5 3 u → IsFree5 4 u →
      fromUni (toUni u) = u := by
    intro u h1 h2 h3 h4
    conv_rhs => rw [← u.support_sum_monomial_coeff]
    conv_lhs => rw [← u.support_sum_monomial_coeff, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [MvPolynomial.monomial_eq, map_mul, map_mul,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      Fin.prod_univ_five, h1 m hm, h2 m hm, h3 m hm, h4 m hm]
    simp [toUni, fromUni]
  have htoUni_ne : toUni g ≠ 0 := fun h0 => hg_ne (by rw [← hfg g hg1 hg2 hg3 hg4, h0, map_zero])
  -- Any two points `γ1, γ2 ∈ Γ_C` give linear factors `X - C (pt γ 0)` dividing `toUni g`;
  -- actually `C.comap fromUni` is a nonzero prime ideal of the PID `BaseField[Y]`, hence generated by ONE
  -- irreducible polynomial `q`! Every `γ ∈ Γ_C` is a root of `q`, so `q = c * (Y - pt γ 0)`!
  by_contra hgt
  obtain ⟨γ1, hγ1, γ2, hγ2, hne12⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_le hgt)
  have hpt_ne : pt γ1 0 ≠ pt γ2 0 := by
    intro heq
    rw [hpt0 γ1 hγ1, hpt0 γ2 hγ2] at heq
    have hpoly := IsFractionRing.injective (Polynomial L) BaseField heq
    exact hne12 (F.distinct (hsub hγ1) (hsub hγ2)
      (Polynomial.map_injective (algebraMap K L) (RingHom.injective _) hpoly))
  -- Factor `toUni g` by `X - C (pt γ1 0)`: write `toUni g = (X - C (pt γ1 0))^r * h` with `h.eval (pt γ1 0) ≠ 0`!
  -- Wait: even simpler! By induction on `q.natDegree`, for ANY nonzero `q ∈ C.comap fromUni`:
  -- `∃ c0, X 0 - C c0 ∈ C` if `q.eval (pt γ1 0) = 0`!
  have hlin : ∀ (q : Polynomial BaseField), q ≠ 0 → fromUni q ∈ C →
      q.eval (pt γ1 0) = 0 → MvPolynomial.X 0 - MvPolynomial.C (pt γ1 0) ∈ C := by
    intro q
    induction hdeg : q.natDegree using Nat.strong_induction_on generalizing q with
    | ind n ih =>
      intro hq_ne hqC hq_root
      obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hq_root
      have hprod : (MvPolynomial.X 0 - MvPolynomial.C (pt γ1 0)) * fromUni r ∈ C := by
        have : (MvPolynomial.X 0 - MvPolynomial.C (pt γ1 0)) * fromUni r = fromUni q := by
          rw [hr, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]; rfl
        rw [this]; exact hqC
      rcases hC.mem_or_mem hprod with hlin1 | hrC
      · exact hlin1
      · have hr_ne : r ≠ 0 := fun h0 => hq_ne (by rw [hr, h0, mul_zero])
        have hr_deg : r.natDegree < n := by
          rw [← hdeg, hr, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hr_ne,
            Polynomial.natDegree_X_sub_C]; omega
        have hr_root : r.eval (pt γ1 0) = 0 := by
          have hev : MvPolynomial.eval (pt γ1) (fromUni r) = 0 := RingHom.mem_ker.mp (honC γ1 hγ1 hrC)
          have hfev : ∀ p : Polynomial BaseField, MvPolynomial.eval (pt γ1) (fromUni p) = p.eval (pt γ1 0) := fun p => by
            induction p using Polynomial.induction_on' with
            | add a b ha hb => rw [map_add, map_add, Polynomial.eval_add, ha, hb]
            | monomial d c => simp [fromUni]
          rwa [hfev] at hev
        exact ih r.natDegree hr_deg r rfl hr_ne hrC hr_root
  have hg_root : (toUni g).eval (pt γ1 0) = 0 := by
    have hev : MvPolynomial.eval (pt γ1) g = 0 := RingHom.mem_ker.mp (honC γ1 hγ1 hgC)
    have hfev : ∀ p : Polynomial BaseField, MvPolynomial.eval (pt γ1) (fromUni p) = p.eval (pt γ1 0) := fun p => by
      induction p using Polynomial.induction_on' with
      | add a b ha hb => rw [map_add, map_add, Polynomial.eval_add, ha, hb]
      | monomial d c => simp [fromUni]
    rw [← hfg g hg1 hg2 hg3 hg4, hfev] at hev
    exact hev
  have hX0_in : MvPolynomial.X 0 - MvPolynomial.C (pt γ1 0) ∈ C :=
    hlin (toUni g) htoUni_ne (by rw [hfg g hg1 hg2 hg3 hg4]; exact hgC) hg_root
  have hγ2_ev : MvPolynomial.eval (pt γ2) (MvPolynomial.X 0 - MvPolynomial.C (pt γ1 0)) = 0 :=
    RingHom.mem_ker.mp (honC γ2 hγ2 hX0_in)
  simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero] at hγ2_ev
  exact hpt_ne hγ2_ev.symm

/-- **4-Step Descent Static Curve Count (`static_curve_count_A4`):**
For ANY `dim = 1` prime `C : Ideal Poly5s` (`G5 ∈ C`) containing a nonzero `z`-free `H ∈ C` with
`HasCap5BJ H P.1 P.2.1 0` (`P.1 < p7000`, `1 ≤ P.1`, `3 ≤ P.2.1`, `Chamber5 P`),
`|Γ_C| ≤ (4 * k + 2) * curveDeg5 C (P, 0)`!
Works for BOTH regular jet points `staticJetPoint5` AND `W`-projected points `π_W ∘ staticJetPoint5`
(when `IsFree5 3 H`)! -/
lemma static_curve_count_A4 {h_cap T : ℕ} {u del} (M : P1.ModelAt h_cap u del)
    {Γ : Finset K} (F : P1.FamilyAt T M Γ)
    (hT_lt : n7000 + 2 * (b7000 + M.overhead.toNat) < 3 * T)
    (hkT : b7000 + M.overhead.toNat < T)
    (hkp : b7000 + M.overhead.toNat < p7000)
    {C : Ideal Poly5s} (hC : C.IsPrime) (hdim : DimLE5 C 1) (hnd0 : ¬ DimLE5 C 0)
    (hG : G5 ∈ C) {P : Cap5} (hCh : Chamber5 P) (hb : 1 ≤ P.1) (hj : 3 ≤ P.2.1) (hBp : P.1 < p7000)
    {H : Poly5s} (hH_ne : H ≠ 0) (hHC : H ∈ C) (hH_cap : HasCap5BJ H P.1 P.2.1 0)
    {Γ_C : Finset K} (hsub : Γ_C ⊆ Γ)
    (pt : K → Fin 5 → BaseField)
    (hpt_agree : ∀ γ ∈ Γ_C, ∀ f : Poly5s, IsFree5 4 f → (IsFree5 3 H → IsFree5 3 f) →
      MvPolynomial.eval (pt γ) f = MvPolynomial.eval (staticJetPoint5 M F γ) f)
    (honC : ∀ γ ∈ Γ_C, C ≤ pointKer5 (pt γ)) :
    (Γ_C.card : ℚ) ≤ (4 * ((b7000 + M.overhead.toNat : ℕ) : ℚ) + 2) * curveDeg5 C (P, 0) := by
  classical
  set k := b7000 + M.overhead.toNat
  have hk4 : 4 ≤ k := by dsimp only [k, b7000]; omega
  by_cases hemp : Γ_C = ∅
  · rw [hemp, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (by positivity) (curveDeg5_nonneg hdim (P, 0))
  obtain ⟨γ0, hγ0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
  have hdeg1 : 1 ≤ curveDeg5 C (P, 0) := one_le_curveDeg5_static hC hdim hnd0 hG (honC γ0 hγ0) hb hj
  have hpt_inj : Set.InjOn pt (Γ_C : Set K) := fun γ1 h1 γ2 h2 heq => by
    have h0 : MvPolynomial.eval (pt γ1) (MvPolynomial.X 0) = MvPolynomial.eval (pt γ2) (MvPolynomial.X 0) := by
      rw [heq]
    rw [hpt_agree γ1 h1 _ (isFree5_X_of_ne (by decide)) (fun _ => isFree5_X_of_ne (by decide)),
      hpt_agree γ2 h2 _ (isFree5_X_of_ne (by decide)) (fun _ => isFree5_X_of_ne (by decide))] at h0
    simp only [MvPolynomial.eval_X, staticJetPoint5, polyJetPoint5, Matrix.cons_val_zero] at h0
    exact F.distinct (hsub h1) (hsub h2)
      (Polynomial.map_injective (algebraMap K L) (RingHom.injective _)
        (IsFractionRing.injective (Polynomial L) BaseField h0))
  have hdeg_le : ∀ γ ∈ Γ, (liftPoly (F.scalar γ)).natDegree ≤ k := fun γ hγ => by
    have hm := (F.mark γ hγ).scalar_degree
    rw [liftPoly, Polynomial.natDegree_map]
    rcases hm with h0 | hle
    · simp [h0]
    · have hk_val : (P1.k : ℤ) - 1 = (b7000 : ℤ) := by decide
      omega
  have hH4 : IsFree5 4 H := isZFree5_of_hasCap5BJ hH_cap
  -- Helper: given a separator `sep ∉ C` (`HasCap5BJ sep P.1 P.2.1 0`) and a family of node cuts `cut x a`
  -- (`HasCap5BJ (cut x a) (2*k*P.1) (2*k*P.2.1) 0`) vanishing on `sep ≠ 0` iff `p.eval x = a`, bound `|Γ_C|`!
  have hfinish : ∀ (sep : Poly5s) (cutF : L → L → Poly5s),
      sep ∉ C → HasCap5BJ sep P.1 P.2.1 0 →
      (∀ x a : L, HasCap5BJ (cutF x a) (2 * k * P.1) (2 * k * P.2.1) 0) →
      (∀ γ ∈ Γ_C, MvPolynomial.eval (pt γ) sep ≠ 0 → ∀ x a : L,
        MvPolynomial.eval (pt γ) (cutF x a) = 0 ↔ (liftPoly (F.scalar γ)).eval x = a) →
      (Γ_C.card : ℚ) ≤ (4 * (k : ℚ) + 2) * curveDeg5 C (P, 0) := by
    intro sep cutF hsep_not hsep_cap hcut_cap hcut_iff
    let Γ_s := Γ_C.filter fun γ => MvPolynomial.eval (pt γ) sep = 0
    let Γ_r := Γ_C.filter fun γ => MvPolynomial.eval (pt γ) sep ≠ 0
    have hsplit : (Γ_C.card : ℚ) = (Γ_s.card : ℚ) + (Γ_r.card : ℚ) := by
      exact_mod_cast (Finset.card_filter_add_card_filter_not (s := Γ_C) (p := fun γ => MvPolynomial.eval (pt γ) sep = 0)).symm
    have hs_le : (Γ_s.card : ℚ) ≤ curveDeg5 C (P, 0) :=
      curve_proper_cut_count_A4 hC hdim hsep_cap hsep_not pt (hpt_inj.mono (Finset.filter_subset _ _))
        (fun γ hγ => honC γ (Finset.mem_filter.mp hγ).1) (fun γ hγ => (Finset.mem_filter.mp hγ).2)
    have hr_le : (Γ_r.card : ℚ) ≤ 1 + 2 * ((2 * k : ℚ) * curveDeg5 C (P, 0)) := by
      refine family_incidence_bound_param M F hT_lt hkT ((Finset.filter_subset _ _).trans hsub)
        (mul_nonneg (by positivity) (curveDeg5_nonneg hdim (P, 0))) fun x a ⟨γ1, hγ1, hne1⟩ => ?_
      have hcut_not : cutF x a ∉ C := fun hmem => by
        have h0 := RingHom.mem_ker.mp (honC γ1 (Finset.mem_filter.mp hγ1).1 hmem)
        exact hne1 ((hcut_iff γ1 (Finset.mem_filter.mp hγ1).1 (Finset.mem_filter.mp hγ1).2 x a).mp h0)
      have hcut_bd := curve_proper_cut_count_A4 hC hdim
        (c := scaleClass5 (2 * k) (P, 0)) (by simpa [scaleClass5, scaleCap5] using hcut_cap x a)
        hcut_not pt (hpt_inj.mono ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))
        (fun γ hγ => honC γ (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1)
        (fun γ hγ => (hcut_iff γ (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1
          (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).2 x a).mpr (Finset.mem_filter.mp hγ).2)
      rw [curveDeg5_scale hdim hCh (2 * k)] at hcut_bd
      simpa [Nat.cast_mul, Nat.cast_ofNat] using hcut_bd
    linarith
  -- Step 1: Peel/descend in `W = X 3`!
  rcases peel_or_pderiv_not_mem hC hBp 3 (by decide) hH_ne hHC hH_cap with hW_all | ⟨gW, hgWC, hpdW, hgW_cap, _, hgW_free⟩
  · -- All `W`-coefficients of `H` lie in `C`: pass to `HE = varCoeff5 3 (H.degreeOf 3) H` (`IsFree5 3 HE`)!
    let HE := varCoeff5 3 (H.degreeOf 3) H
    have hHE_ne : HE ≠ 0 := varCoeff5_degreeOf_ne_zero 3 hH_ne
    have hHE_C : HE ∈ C := hW_all (H.degreeOf 3)
    have hHE_cap : HasCap5BJ HE P.1 P.2.1 0 := hasCap5BJ_varCoeff5 3 _ hH_cap
    have hHE3 : IsFree5 3 HE := isFree5_varCoeff5 3 _ H
    have hHE4 : IsFree5 4 HE := isFree5_varCoeff5_of_isFree5 _ hH4
    -- Step 2: Peel/descend in `E = X 2`!
    rcases peel_or_pderiv_not_mem hC hBp 2 (by decide) hHE_ne hHE_C hHE_cap with hE_all | ⟨gE, hgEC, hpdE, hgE_cap, _, hgE_free⟩
    · -- All `E`-coefficients of `HE` lie in `C`: pass to `HZ = varCoeff5 2 (HE.degreeOf 2) HE`!
      let HZ := varCoeff5 2 (HE.degreeOf 2) HE
      have hHZ_ne : HZ ≠ 0 := varCoeff5_degreeOf_ne_zero 2 hHE_ne
      have hHZ_C : HZ ∈ C := hE_all (HE.degreeOf 2)
      have hHZ_cap : HasCap5BJ HZ P.1 P.2.1 0 := hasCap5BJ_varCoeff5 2 _ hHE_cap
      have hHZ2 : IsFree5 2 HZ := isFree5_varCoeff5 2 _ HE
      have hHZ3 : IsFree5 3 HZ := isFree5_varCoeff5_of_isFree5 _ hHE3
      have hHZ4 : IsFree5 4 HZ := isFree5_varCoeff5_of_isFree5 _ hHE4
      -- Step 3: Peel/descend in `Z = X 1`!
      rcases peel_or_pderiv_not_mem hC hBp 1 (by decide) hHZ_ne hHZ_C hHZ_cap with hZ_all | ⟨gZ, hgZC, hpdZ, hgZ_cap, _, hgZ_free⟩
      · -- Step 4: All `Z`-coefficients of `HZ` lie in `C`: `HY = varCoeff5 1 (HZ.degreeOf 1) HZ ∈ BaseField[Y] ∩ C` -> `|Γ_C| ≤ 1`!
        let HY := varCoeff5 1 (HZ.degreeOf 1) HZ
        have hHY_ne : HY ≠ 0 := varCoeff5_degreeOf_ne_zero 1 hHZ_ne
        have hHY_C : HY ∈ C := hZ_all (HZ.degreeOf 1)
        have hcard1 := static_curve_count_constY_A4 M F hC hHY_ne hHY_C
          (isFree5_varCoeff5 1 _ HZ) (isFree5_varCoeff5_of_isFree5 _ hHZ2)
          (isFree5_varCoeff5_of_isFree5 _ hHZ3) (isFree5_varCoeff5_of_isFree5 _ hHZ4)
          hsub pt (fun γ hγ => by
            have := hpt_agree γ hγ (MvPolynomial.X 0) (isFree5_X_of_ne (by decide)) (fun _ => isFree5_X_of_ne (by decide))
            simpa [staticJetPoint5, polyJetPoint5] using this) honC
        have hq : (Γ_C.card : ℚ) ≤ 1 := by exact_mod_cast hcard1
        nlinarith
      · -- Order-1 ODE (`h = 1`) from `gZ` (`IsFree5 2, 3, 4`, `sep12_5 1 gZ = pderiv 1 gZ ∉ C`)!
        have hgZ2 : IsFree5 2 gZ := hgZ_free 2 hHZ2
        have hgZ3 : IsFree5 3 gZ := hgZ_free 3 hHZ3
        have hgZ4 : IsFree5 4 gZ := hgZ_free 4 hHZ4
        refine hfinish (sep12_5 1 gZ) (fun x a => taylorCut12_5 1 gZ k (algebraMap L BaseField x) (algebraMap L BaseField a))
          (by simpa [sep12_5] using hpdZ)
          (by
            have hbox := (box5_of_hasCap5BJ hgZ_cap)
            have hs : Box5 (sep12_5 1 gZ) P.1 P.2.1 0 := fun m hm => by
              simp only [sep12_5, ite_true] at hm
              have hx := hbox _ (Box5.pd_mem 1 hm); simp at hx; omega
            exact hs.toHasCap5BJ)
          (fun x a => cap_taylorCut12_5 (Or.inl rfl) hb (by omega) hgZ_cap (by omega) _ _)
          (fun γ hγ hsepγ x a => by
            rw [hpt_agree γ hγ _ (isFree5_taylorCut12_5 (Or.inl rfl) (Or.inr rfl) hgZ4 _ _ _)
                (fun _ => isFree5_taylorCut12_5 (Or.inl rfl) (Or.inl rfl) hgZ3 _ _ _)]
            have hsep' : MvPolynomial.eval (staticJetPoint5 M F γ) (sep12_5 1 gZ) ≠ 0 := by
              rwa [← hpt_agree γ hγ _ (isFree5_sep12_5 hgZ4) (fun _ => isFree5_sep12_5 hgZ3)]
            have hgZ0 : MvPolynomial.eval (staticJetPoint5 M F γ) gZ = 0 := by
              rw [← hpt_agree γ hγ _ hgZ4 (fun _ => hgZ3)]; exact RingHom.mem_ker.mp (honC γ hγ hgZC)
            dsimp only [staticJetPoint5] at hsep' hgZ0 ⊢
            rw [eval_taylorCut12_5_node (Or.inl rfl) hgZ4 hgZ3 (fun _ => hgZ2) hgZ0
              (by omega) hkp (hdeg_le γ (hsub hγ)) x a, mul_eq_zero, or_iff_right (pow_ne_zero _ hsep')]
            constructor
            · intro hz
              exact sub_eq_zero.mp (Polynomial.C_eq_zero.mp
                (IsFractionRing.injective (Polynomial L) BaseField (hz.trans (map_zero _).symm)))
            · intro he; rw [he, sub_self, map_zero, map_zero])
    · -- Order-2 ODE (`h = 2`) from `gE` (`IsFree5 3, 4`, `sep12_5 2 gE = C 2⁻¹ * pderiv 2 gE ∉ C`)!
      have hgE3 : IsFree5 3 gE := hgE_free 3 hHE3
      have hgE4 : IsFree5 4 gE := hgE_free 4 hHE4
      have hsepE_not : sep12_5 2 gE ∉ C := fun hmem => by
        simp only [sep12_5, show (2 : ℕ) ≠ 1 by decide, ite_false] at hmem
        have hu : IsUnit (MvPolynomial.C (2 : BaseField)⁻¹ : Poly5s) :=
          (isUnit_iff_ne_zero.mpr (inv_ne_zero two_ne_zero_baseField)).map MvPolynomial.C
        exact hpdE ((hC.mem_or_mem hmem).resolve_left fun h => hC.ne_top (Ideal.eq_top_of_isUnit_mem C h hu))
      refine hfinish (sep12_5 2 gE) (fun x a => taylorCut12_5 2 gE k (algebraMap L BaseField x) (algebraMap L BaseField a))
        hsepE_not
        (by
          have hbox := (box5_of_hasCap5BJ hgE_cap)
          have hs : Box5 (sep12_5 2 gE) P.1 P.2.1 0 := by
            simp only [sep12_5, show (2 : ℕ) ≠ 1 by decide, ite_false]
            exact Box5.cmul (fun m hm => by have hx := hbox _ (Box5.pd_mem 2 hm); simp at hx; omega) _
          exact hs.toHasCap5BJ)
        (fun x a => cap_taylorCut12_5 (Or.inr rfl) hb (by omega) hgE_cap (by omega) _ _)
        (fun γ hγ hsepγ x a => by
          rw [hpt_agree γ hγ _ (isFree5_taylorCut12_5 (Or.inr rfl) (Or.inr rfl) hgE4 _ _ _)
              (fun _ => isFree5_taylorCut12_5 (Or.inr rfl) (Or.inl rfl) hgE3 _ _ _)]
          have hsep' : MvPolynomial.eval (staticJetPoint5 M F γ) (sep12_5 2 gE) ≠ 0 := by
            rwa [← hpt_agree γ hγ _ (isFree5_sep12_5 hgE4) (fun _ => isFree5_sep12_5 hgE3)]
          have hgE0 : MvPolynomial.eval (staticJetPoint5 M F γ) gE = 0 := by
            rw [← hpt_agree γ hγ _ hgE4 (fun _ => hgE3)]; exact RingHom.mem_ker.mp (honC γ hγ hgEC)
          dsimp only [staticJetPoint5] at hsep' hgE0 ⊢
          rw [eval_taylorCut12_5_node (Or.inr rfl) hgE4 hgE3 (fun h1 => (by omega : (2 : ℕ) ≠ 1) h1 |>.elim)
            hgE0 (by omega) hkp (hdeg_le γ (hsub hγ)) x a, mul_eq_zero, or_iff_right (pow_ne_zero _ hsep')]
          constructor
          · intro hz
            exact sub_eq_zero.mp (Polynomial.C_eq_zero.mp
              (IsFractionRing.injective (Polynomial L) BaseField (hz.trans (map_zero _).symm)))
          · intro he; rw [he, sub_self, map_zero, map_zero])
  · -- Order-3 ODE (`h = 3`) from `gW` (`sep3 gW = C 6⁻¹ * pderiv 3 gW ∉ C`, so `H` CANNOT be `W`-free)!
    have hH_not_Wfree : ¬ IsFree5 3 H := fun hH3 => by
      have hgW3 : IsFree5 3 gW := hgW_free 3 hH3
      rw [isFree5_pderiv_eq_zero hgW3] at hpdW
      exact hpdW C.zero_mem
    have hgW4 : IsFree5 4 gW := hgW_free 4 hH4
    have hsepW_not : sep3 gW ∉ C := fun hmem => by
      unfold sep3 at hmem
      have hu : IsUnit (MvPolynomial.C (6 : BaseField)⁻¹ : Poly5s) :=
        (isUnit_iff_ne_zero.mpr (inv_ne_zero six_ne_zero_baseField)).map MvPolynomial.C
      exact hpdW ((hC.mem_or_mem hmem).resolve_left fun h => hC.ne_top (Ideal.eq_top_of_isUnit_mem C h hu))
    refine hfinish (sep3 gW) (fun x a => taylorCut3 gW k (algebraMap L BaseField x) (algebraMap L BaseField a))
      hsepW_not
      ((box5_of_hasCap5BJ hgW_cap).sep.mono (by omega) (by omega) le_rfl |>.toHasCap5BJ)
      (fun x a => cap_taylorCut3 hb hj hgW_cap hk4 _ _)
      (fun γ hγ hsepγ x a => by
        rw [hpt_agree γ hγ _ (isZFree5_taylorCut3 hgW4 k _ _) (fun h3 => (hH_not_Wfree h3).elim)]
        have hsep' : MvPolynomial.eval (staticJetPoint5 M F γ) (sep3 gW) ≠ 0 := by
          rwa [← hpt_agree γ hγ _ (isZFree5_sep3 hgW4) (fun h3 => (hH_not_Wfree h3).elim)]
        have hgW0 : MvPolynomial.eval (staticJetPoint5 M F γ) gW = 0 := by
          rw [← hpt_agree γ hγ _ hgW4 (fun h3 => (hH_not_Wfree h3).elim)]; exact RingHom.mem_ker.mp (honC γ hγ hgWC)
        dsimp only [staticJetPoint5] at hsep' hgW0 ⊢
        rw [eval_taylorCut3_node hgW4 hgW0 hk4 hkp (hdeg_le γ (hsub hγ)) x a,
          mul_eq_zero, or_iff_right (pow_ne_zero _ hsep')]
        constructor
        · intro hz
          exact sub_eq_zero.mp (Polynomial.C_eq_zero.mp
            (IsFractionRing.injective (Polynomial L) BaseField (hz.trans (map_zero _).symm)))
        · intro he; rw [he, sub_self, map_zero, map_zero])

/-- **`W`-Cylinder Bound (`wCylinder_count_A4`):**
If `R` is irreducible (`IsZFree5 R`, `1 ≤ R.degreeOf 3`, `HasCap5BJ R P.1 P.2.1 0`) and `A` is a `dim = 2`
prime (`G5 ∈ A`) containing all `W`-coefficients of `R`, then `A` is AUTOMATICALLY a `W`-cylinder
`A = A_3[W] ⊔ ⟨G5⟩` with `X 3 ∉ A`, `A ⊔ ⟨X 3⟩` a `dim = 1` prime, and
`|Γ_A| ≤ (4 * k + 2) * mixedDeg5 cs A {0, 1}` (ZERO `k^2`!)! -/
lemma wCylinder_count_A4 {h_cap T : ℕ} {u del} (M : P1.ModelAt h_cap u del)
    {Γ : Finset K} (F : P1.FamilyAt T M Γ)
    (hT_lt : n7000 + 2 * (b7000 + M.overhead.toNat) < 3 * T)
    (hkT : b7000 + M.overhead.toNat < T)
    (hkp : b7000 + M.overhead.toNat < p7000)
    {A : Ideal Poly5s} (hA : A.IsPrime) (hA_dim : (MvPolynomial.affineHilbertPolynomial A).natDegree = 2)
    (hG : G5 ∈ A) {P : Cap5} (hCh : Chamber5 P) (hb : 1 ≤ P.1) (hj : 3 ≤ P.2.1) (hBp : P.1 < p7000)
    {R : Poly5s} (hRirr : Irreducible R) (hRW : 1 ≤ R.degreeOf 3) (hR_cap : HasCap5BJ R P.1 P.2.1 0)
    (hW_all : ∀ d : ℕ, varCoeff5 3 d R ∈ A)
    {Γ_A : Finset K} (hsub : Γ_A ⊆ Γ)
    (honA : ∀ γ ∈ Γ_A, A ≤ pointKer5 (staticJetPoint5 M F γ))
    {cs : Fin 5 → Class5} (hcs_ch : ∀ i, Chamber5 (cs i).1)
    (hcs2 : cs 2 = (P, 0)) (hcs3 : cs 3 = (P, 0))
    (hcsB : 3 ≤ ∑ j ∈ Finset.univ.erase (3 : Fin 5), (cs j).1.1)
    (hcsJ : 3 ≤ ∑ j ∈ Finset.univ.erase (3 : Fin 5), (cs j).1.2.1)
    (hcsA : 1 ≤ ∑ j ∈ Finset.univ.erase (3 : Fin 5), (cs j).2) :
    (Γ_A.card : ℚ) ≤ (4 * ((b7000 + M.overhead.toNat : ℕ) : ℚ) + 2) * mixedDeg5 cs A {2, 3} := by
  classical
  have hA_dimLE : DimLE5 A 2 := (dimLE5_iff_hilbert_le hA.ne_top 2).mpr (le_of_eq hA_dim)
  let HW := varCoeff5 3 (R.degreeOf 3) R
  have hHW_ne : HW ≠ 0 := varCoeff5_degreeOf_ne_zero 3 hRirr.ne_zero
  have hHW_A : HW ∈ A := hW_all (R.degreeOf 3)
  have hHW_cap : HasCap5BJ HW P.1 P.2.1 0 := hasCap5BJ_varCoeff5 3 _ hR_cap
  have hHW3 : IsFree5 3 HW := isFree5_varCoeff5 3 _ R
  have hHW4 : IsFree5 4 HW := isFree5_varCoeff5_of_isFree5 _ (isZFree5_of_hasCap5BJ hR_cap)
  -- Embed `Poly3 := BaseField[Y, Z, E]` into `Poly5s` via `![0, 1, 2]` and form `A3 := A.comap emb35`.
  let emb35 : MvPolynomial (Fin 3) BaseField →ₐ[BaseField] Poly5s := MvPolynomial.rename ![0, 1, 2]
  let proj53 : Poly5s →ₐ[BaseField] MvPolynomial (Fin 3) BaseField :=
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 0, 0]
  have hproj_emb : ∀ u : MvPolynomial (Fin 3) BaseField, proj53 (emb35 u) = u := fun u => by
    induction u using MvPolynomial.induction_on with
    | C c => simp [emb35, proj53]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | mul_X a i ha => rw [map_mul, map_mul, ha]; congr 1; fin_cases i <;> simp [emb35, proj53]
  have hemb_inj : Function.Injective emb35 := Function.LeftInverse.injective hproj_emb
  have hemb_free3 : ∀ u, IsFree5 3 (emb35 u) := fun u => by
    induction u using MvPolynomial.induction_on with
    | C c => simpa [emb35] using isFree5_C 3 c
    | add a b ha hb => rw [map_add]; exact isFree5_add ha hb
    | mul_X a i ha =>
      rw [map_mul]; exact isFree5_mul ha (by fin_cases i <;> simp only [emb35, MvPolynomial.rename_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> exact isFree5_X_of_ne (by decide))
  have hemb_free4 : ∀ u, IsFree5 4 (emb35 u) := fun u => by
    induction u using MvPolynomial.induction_on with
    | C c => simpa [emb35] using isFree5_C 4 c
    | add a b ha hb => rw [map_add]; exact isFree5_add ha hb
    | mul_X a i ha =>
      rw [map_mul]; exact isFree5_mul ha (by fin_cases i <;> simp only [emb35, MvPolynomial.rename_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> exact isFree5_X_of_ne (by decide))
  have hexists_emb35 : ∀ {f : Poly5s}, IsFree5 3 f → IsFree5 4 f → emb35 (proj53 f) = f := by
    intro f hf3 hf4
    conv_rhs => rw [← f.support_sum_monomial_coeff]
    conv_lhs => rw [← f.support_sum_monomial_coeff, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [MvPolynomial.monomial_eq, map_mul, map_mul,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      Fin.prod_univ_five, hf3 m hm, hf4 m hm]
    simp [emb35, proj53]
  -- Define `poly5Equiv3 : Poly5s ≃ₐ[BaseField] Polynomial (Polynomial (MvPolynomial (Fin 3) BaseField))`
  -- Wait: simpler! Define `A_cyl := (Ideal.span (emb35 '' (A3 : Set _))) ⊔ Ideal.span {G5}` directly via `ker`!
  let A3 : Ideal (MvPolynomial (Fin 3) BaseField) := A.comap emb35.toRingHom
  have hA3_prime : A3.IsPrime := hA.comap _
  let _ := hA3_prime
  -- Step 1: Prove `(affineHilbertPolynomial A3).natDegree ≤ 1` (since `R` is irreducible of `deg_W ≥ 1`)!
  have hA3_dim_le1 : (MvPolynomial.affineHilbertPolynomial A3).natDegree ≤ 1 := by
    let q0 : MvPolynomial (Fin 3) BaseField := proj53 HW
    have hq0_eq : emb35 q0 = HW := hexists_emb35 hHW3 hHW4
    have hq0_ne : q0 ≠ 0 := fun h0 => hHW_ne (by rw [← hq0_eq, h0, map_zero])
    have hq0_A3 : q0 ∈ A3 := by change emb35 q0 ∈ A; rw [hq0_eq]; exact hHW_A
    -- Extract an irreducible factor `q ∈ A3` of `q0` in the UFD `MvPolynomial (Fin 3) BaseField`!
    have hq_ex : ∃ q : MvPolynomial (Fin 3) BaseField, Irreducible q ∧ q ∈ A3 := by
      have hnu : ¬ IsUnit q0 := fun hu => hA3_prime.ne_top (Ideal.eq_top_of_isUnit_mem A3 hq0_A3 hu)
      let fset := UniqueFactorizationMonoid.factors q0
      have hprod : Associated fset.prod q0 := UniqueFactorizationMonoid.factors_prod hq0_ne
      have hprod_A3 : fset.prod ∈ A3 := by
        obtain ⟨u, hu⟩ := hprod
        have : fset.prod = q0 * (u⁻¹ : (MvPolynomial (Fin 3) BaseField)ˣ).val := by
          rw [← hu, mul_assoc, Units.mul_inv, mul_one]
        rw [this]; exact A3.mul_mem_right _ hq0_A3
      have hex_mem : ∃ q ∈ fset, q ∈ A3 := by
        by_contra hnone
        push Not at hnone
        have hnot_prod : ∀ s : Multiset (MvPolynomial (Fin 3) BaseField), (∀ q ∈ s, q ∉ A3) → s.prod ∉ A3 := by
          intro s; induction s using Multiset.induction_on with
          | empty => intro _ h1; exact hA3_prime.ne_top (Ideal.eq_top_of_isUnit_mem A3 h1 isUnit_one)
          | cons a s ih =>
            intro hs hmem; rw [Multiset.prod_cons] at hmem
            exact (hA3_prime.mem_or_mem hmem).elim (hs a (Multiset.mem_cons_self _ _))
              (ih (fun q hq => hs q (Multiset.mem_cons_of_mem hq)))
        exact hnot_prod fset hnone hprod_A3
      obtain ⟨q, hqf, hqA3⟩ := hex_mem
      exact ⟨q, UniqueFactorizationMonoid.irreducible_of_factor q hqf, hqA3⟩
    obtain ⟨q, hq_irr, hq_A3⟩ := hq_ex
    have hq_span_prime : (Ideal.span {q} : Ideal (MvPolynomial (Fin 3) BaseField)).IsPrime :=
      (Ideal.span_singleton_prime hq_irr.ne_zero).mpr hq_irr.prime
    have hq_le_A3 : Ideal.span {q} ≤ A3 := (Ideal.span_singleton_le_iff_mem _).mpr hq_A3
    have hq_lt_A3 : Ideal.span {q} < A3 := by
      refine lt_of_le_of_ne hq_le_A3 fun heq => ?_
      -- If `A3 = ⟨q⟩`, then `emb35 q` divides EVERY `varCoeff5 3 d R`, hence divides `R`!
      have hdvd_all : ∀ d : ℕ, emb35 q ∣ varCoeff5 3 d R := fun d => by
        have hdA : varCoeff5 3 d R ∈ A := hW_all d
        have hd_eq := hexists_emb35 (isFree5_varCoeff5 3 d R) (isFree5_varCoeff5_of_isFree5 d (isZFree5_of_hasCap5BJ hR_cap))
        have hd_A3 : proj53 (varCoeff5 3 d R) ∈ A3 := by change emb35 _ ∈ A; rwa [hd_eq]
        rw [← heq, Ideal.mem_span_singleton] at hd_A3
        obtain ⟨t, ht⟩ := hd_A3
        exact ⟨emb35 t, by rw [← map_mul, ← ht, hd_eq]⟩
      have hdvd_R : emb35 q ∣ R := by
        rw [eq_sum_varCoeff5 3 R]
        exact Finset.dvd_sum fun d _ => dvd_mul_of_dvd_left (hdvd_all d) _
      obtain ⟨u, hu⟩ := hdvd_R
      have hnu_q : ¬ IsUnit (emb35 q) := fun ⟨v, hv⟩ => by
        apply hq_irr.not_isUnit
        refine ⟨⟨q, proj53 v.inv, ?_, ?_⟩, rfl⟩
        · rw [← hproj_emb q, ← map_mul, ← hv, Units.val_inv, map_one]
        · rw [← hproj_emb q, ← map_mul, ← hv, Units.inv_val, map_one]
      have hu_unit : IsUnit u := (hRirr.isUnit_or_isUnit hu).resolve_left hnu_q
      have hdeg_u : u.degreeOf 3 = 0 := by
        obtain ⟨_, hnil⟩ := MvPolynomial.isUnit_iff.mp hu_unit
        have hu_eq : u = MvPolynomial.C (u.coeff 0) := by
          ext m; by_cases hm : m = 0
          · subst hm; simp
          · rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hm)]; exact IsNilpotent.eq_zero (hnil m hm)
        rw [hu_eq, MvPolynomial.degreeOf_C]
      have hdeg_q : (emb35 q).degreeOf 3 = 0 := by
        rw [MvPolynomial.degreeOf_eq_sup]; apply Nat.eq_zero_of_le_zero
        exact Finset.sup_le fun m hm => Nat.le_zero.mpr (hemb_free3 q m hm)
      have hdeg_R : R.degreeOf 3 = 0 := by
        rw [hu, MvPolynomial.degreeOf_mul_eq (fun h0 => hq_irr.ne_zero (hemb_inj (h0.trans (map_zero emb35).symm)))
          hu_unit.ne_zero, hdeg_q, hdeg_u]
      omega
    obtain ⟨g, hgA3, hgq⟩ := Set.exists_of_ssubset hq_lt_A3
    have hq_dim_le2 : (MvPolynomial.affineHilbertPolynomial (Ideal.span {q} : Ideal (MvPolynomial (Fin 3) BaseField))).natDegree ≤ 2 := by
      have hcut := (MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
        (I := (⊥ : Ideal (MvPolynomial (Fin 3) BaseField))) Ideal.isPrime_bot
        (show q ∉ (⊥ : Ideal _) from fun h => hq_irr.ne_zero (Ideal.mem_bot.mp h)) (b := q.totalDegree) le_rfl).1
      rw [bot_sup_eq] at hcut
      have hbot3 : (MvPolynomial.affineHilbertPolynomial (⊥ : Ideal (MvPolynomial (Fin 3) BaseField))).natDegree = 3 := by
        let g := Ideal.Quotient.mkₐ BaseField (⊥ : Ideal (MvPolynomial (Fin 3) BaseField))
        letI : Algebra (MvPolynomial (Fin 3) BaseField) (MvPolynomial (Fin 3) BaseField ⧸ (⊥ : Ideal _)) := g.toRingHom.toAlgebra
        have hgf : Module.Finite (MvPolynomial (Fin 3) BaseField) (MvPolynomial (Fin 3) BaseField ⧸ (⊥ : Ideal _)) :=
          Module.Finite.of_surjective (Algebra.linearMap _ _) Ideal.Quotient.mk_surjective
        simpa [Nat.card_fin] using MvPolynomial.natDegree_affineHilbertPolynomial_eq_card_of_finite_of_injective
          g hgf (fun a b hab => sub_eq_zero.mp (Ideal.mem_bot.mp (Ideal.Quotient.eq.mp hab)))
      omega
    have hcut2 := (MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
      hq_span_prime hgq (b := g.totalDegree) le_rfl).1
    have hle_A3 : Ideal.span {q} ⊔ Ideal.span {g} ≤ A3 := sup_le hq_le_A3 ((Ideal.span_singleton_le_iff_mem _).mpr hgA3)
    exact (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hle_A3).trans (by omega)
  -- Step 2: Build the prime cylinder `A_cyl = A3[W] ⊔ ⟨G5⟩` (`ker` of `Poly5s →+* Polynomial (Poly3 / A3)`)!
  let πCyl : Poly5s →ₐ[BaseField] Polynomial (MvPolynomial (Fin 3) BaseField ⧸ A3) :=
    MvPolynomial.aeval
      ![Polynomial.C (Ideal.Quotient.mk A3 (MvPolynomial.X 0)),
        Polynomial.C (Ideal.Quotient.mk A3 (MvPolynomial.X 1)),
        Polynomial.C (Ideal.Quotient.mk A3 (MvPolynomial.X 2)),
        Polynomial.X, 0]
  have hπCyl_emb : ∀ u : MvPolynomial (Fin 3) BaseField, πCyl (emb35 u) = Polynomial.C (Ideal.Quotient.mk A3 u) := by
    intro u
    induction u using MvPolynomial.induction_on with
    | C c => simp [emb35, πCyl]; rfl
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, Polynomial.C_add]
    | mul_X a i ha => rw [map_mul, map_mul, ha, map_mul, Polynomial.C_mul]; congr 1; fin_cases i <;> simp [emb35, πCyl]
  let Acyl : Ideal Poly5s := RingHom.ker πCyl.toRingHom
  have hAcyl_prime : Acyl.IsPrime := by
    have : IsDomain (Polynomial (MvPolynomial (Fin 3) BaseField ⧸ A3)) := inferInstance
    exact RingHom.ker_isPrime _
  have hAcyl_le_A : Acyl ≤ A := by
    intro f hf
    obtain ⟨hfz, hdG⟩ := forget_G5 f
    have hlow_mem : lower5 f ∈ Acyl := by
      have hG_cyl : G5 ∈ Acyl := by rw [RingHom.mem_ker]; simp [πCyl, G5]
      have := Acyl.sub_mem hf (Ideal.mem_of_dvd Acyl hdG hG_cyl); rwa [sub_sub_cancel] at this
    have hlow_A : lower5 f ∈ A := by
      rw [eq_sum_varCoeff5 3 (lower5 f)]
      refine Ideal.sum_mem A fun d hd => Ideal.mul_mem_right _ A ?_
      have hd_eq := hexists_emb35 (isFree5_varCoeff5 3 d (lower5 f)) (isFree5_varCoeff5_of_isFree5 d hfz)
      have hπ0 : πCyl (lower5 f) = 0 := RingHom.mem_ker.mp hlow_mem
      have hcoeff0 : (πCyl (lower5 f)).coeff d = 0 := by rw [hπ0, Polynomial.coeff_zero]
      have hπ_sum : πCyl (lower5 f) = ∑ r ∈ Finset.range ((lower5 f).degreeOf 3 + 1),
          Polynomial.C (Ideal.Quotient.mk A3 (proj53 (varCoeff5 3 r (lower5 f)))) * Polynomial.X ^ r := by
        conv_lhs => rw [eq_sum_varCoeff5 3 (lower5 f), map_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hr_eq := hexists_emb35 (isFree5_varCoeff5 3 r (lower5 f)) (isFree5_varCoeff5_of_isFree5 r hfz)
        rw [map_mul, map_pow]
        conv_lhs => rw [← hr_eq, hπCyl_emb]
        simp [πCyl]
      rw [hπ_sum, ← Polynomial.lcoeff_apply, map_sum] at hcoeff0
      simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] at hcoeff0
      rw [Finset.sum_eq_single d] at hcoeff0
      · rw [ite_eq_left rfl] at hcoeff0
        have hmemA3 : proj53 (varCoeff5 3 d (lower5 f)) ∈ A3 := Ideal.Quotient.eq_zero_iff_mem.mp hcoeff0
        change emb35 (proj53 (varCoeff5 3 d (lower5 f))) ∈ A at hmemA3
        rwa [hd_eq] at hmemA3
      · intro r _ hrd; rw [ite_eq_right (Ne.symm hrd)]
      · intro hni; exact (hni hd).elim
    have := A.add_mem (Ideal.mem_of_dvd A hdG hG) hlow_A; rwa [sub_add_cancel] at this
  -- Step 3: Prove `(affineHilbertPolynomial Acyl).natDegree ≤ 2`, hence `Acyl = A` and `X 3 ∉ A`!
  have hX3_not_Acyl : MvPolynomial.X 3 ∉ Acyl := fun hmem => by
    have h0 : (Polynomial.X : Polynomial (MvPolynomial (Fin 3) BaseField ⧸ A3)) = 0 := by
      simpa [πCyl] using RingHom.mem_ker.mp hmem
    exact Polynomial.X_ne_zero h0
  have hAcyl_X3_ker : Acyl ⊔ Ideal.span {MvPolynomial.X 3} =
      RingHom.ker ((Ideal.Quotient.mkₐ BaseField A3).comp proj53).toRingHom := by
    apply le_antisymm
    · refine sup_le ?_ ((Ideal.span_singleton_le_iff_mem _).mpr (by rw [RingHom.mem_ker]; simp [proj53]))
      intro f hf
      have h0 : πCyl f = 0 := RingHom.mem_ker.mp hf
      have hev0 : (πCyl f).eval 0 = 0 := by rw [h0, Polynomial.eval_zero]
      have hcomp : ∀ g : Poly5s, (πCyl g).eval 0 = Ideal.Quotient.mk A3 (proj53 g) := fun g => by
        induction g using MvPolynomial.induction_on with
        | C c => simp [πCyl, proj53]; rfl
        | add a b ha hb => rw [map_add, Polynomial.eval_add, ha, hb, map_add, map_add]
        | mul_X a i ha =>
          rw [map_mul, Polynomial.eval_mul, ha, map_mul, map_mul]
          congr 1; fin_cases i <;> simp [πCyl, proj53]
      rw [hcomp] at hev0
      exact RingHom.mem_ker.mpr hev0
    · intro f hf
      have hf3 : proj53 f ∈ A3 := Ideal.Quotient.eq_zero_iff_mem.mp (RingHom.mem_ker.mp hf)
      have hdiff : f - emb35 (proj53 f) ∈ Acyl ⊔ Ideal.span {MvPolynomial.X 3} := by
        have hG_in : G5 ∈ Acyl ⊔ Ideal.span {MvPolynomial.X 3} :=
          Ideal.mem_sup_left (by rw [RingHom.mem_ker]; simp [πCyl, G5])
        have hX3_in : MvPolynomial.X 3 ∈ Acyl ⊔ Ideal.span {MvPolynomial.X 3} :=
          Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
        clear hf hf3
        induction f using MvPolynomial.induction_on with
        | C c => simp [proj53, emb35]
        | add a b ha hb =>
          rw [map_add, map_add, show a + b - (emb35 (proj53 a) + emb35 (proj53 b)) =
            (a - emb35 (proj53 a)) + (b - emb35 (proj53 b)) by ring]
          exact Ideal.add_mem _ ha hb
        | mul_X a i ha =>
          rw [map_mul, map_mul]
          have hi : MvPolynomial.X i - emb35 (proj53 (MvPolynomial.X i)) ∈ Acyl ⊔ Ideal.span {MvPolynomial.X 3} := by
            fin_cases i
            · simp [proj53, emb35]
            · simp [proj53, emb35]
            · simp [proj53, emb35]
            · simpa [proj53, emb35] using hX3_in
            · simpa [proj53, emb35, G5] using hG_in
          have heq : a * MvPolynomial.X i - emb35 (proj53 a) * emb35 (proj53 (MvPolynomial.X i)) =
              (a - emb35 (proj53 a)) * MvPolynomial.X i +
              emb35 (proj53 a) * (MvPolynomial.X i - emb35 (proj53 (MvPolynomial.X i))) := by ring
          rw [heq]; exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_left _ _ hi)
      have hemb_in : emb35 (proj53 f) ∈ Acyl ⊔ Ideal.span {MvPolynomial.X 3} :=
        Ideal.mem_sup_left (by rw [RingHom.mem_ker]; change πCyl (emb35 (proj53 f)) = 0; rw [hπCyl_emb, Ideal.Quotient.eq_zero_iff_mem.mpr hf3, map_zero])
      have := Ideal.add_mem _ hdiff hemb_in; rwa [sub_add_cancel] at this
  have hAcyl_X3_prime : (Acyl ⊔ Ideal.span {MvPolynomial.X 3}).IsPrime := by
    rw [hAcyl_X3_ker]; exact RingHom.ker_isPrime _
  have hAcyl_X3_dim_le1 : (MvPolynomial.affineHilbertPolynomial (Acyl ⊔ Ideal.span {MvPolynomial.X 3})).natDegree ≤ 1 := by
    -- `Poly5s / (Acyl ⊔ ⟨X 3⟩) ≃ₐ[BaseField] Poly3 / A3`, so their affine Hilbert polynomials are equal!
    have hfn : ∀ N : ℕ, MvPolynomial.affineHilbertFunction (Acyl ⊔ Ideal.span {MvPolynomial.X 3}) N =
        MvPolynomial.affineHilbertFunction A3 N := fun N => by
      let ψ : Poly5s →ₐ[BaseField] MvPolynomial (Fin 3) BaseField ⧸ A3 :=
        (Ideal.Quotient.mkₐ BaseField A3).comp proj53
      have hψ_surj : Function.Surjective ψ := fun q => by
        obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective q
        exact ⟨emb35 u, by simp [ψ, hproj_emb]⟩
      let e : (Poly5s ⧸ (Acyl ⊔ Ideal.span {MvPolynomial.X 3})) ≃ₐ[BaseField]
          (MvPolynomial (Fin 3) BaseField ⧸ A3) :=
        (Ideal.quotientEquivAlgOfEq BaseField hAcyl_X3_ker).trans
          (Ideal.quotientKerAlgEquivOfSurjective hψ_surj)
      have hmap : ((MvPolynomial.restrictTotalDegree (Fin 5) BaseField N).map
          (Ideal.Quotient.mkₐ BaseField (Acyl ⊔ Ideal.span {MvPolynomial.X 3})).toLinearMap).map e.toLinearMap =
          (MvPolynomial.restrictTotalDegree (Fin 3) BaseField N).map
            (Ideal.Quotient.mkₐ BaseField A3).toLinearMap := by
        ext q; simp only [Submodule.mem_map, MvPolynomial.mem_restrictTotalDegree]
        constructor
        · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
          refine ⟨proj53 p, ?_, rfl⟩
          rw [← p.support_sum_monomial_coeff, map_sum]
          have hsum_td : ∀ (s : Finset (Fin 5 →₀ ℕ)) (g : (Fin 5 →₀ ℕ) → MvPolynomial (Fin 3) BaseField),
              (∀ m ∈ s, (g m).totalDegree ≤ N) → (∑ m ∈ s, g m).totalDegree ≤ N := fun s g hg => by
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.sum_insert ha]
              exact (MvPolynomial.totalDegree_add _ _).trans
                (max_le (hg a (Finset.mem_insert_self _ _)) (ih fun b hb => hg b (Finset.mem_insert_of_mem hb)))
          refine hsum_td _ _ fun m hm => ?_
          have hmd : m.degree ≤ N := (MvPolynomial.le_totalDegree hm).trans hp
          by_cases hm34 : m 3 = 0 ∧ m 4 = 0
          · have hmon : proj53 (MvPolynomial.monomial m (p.coeff m)) =
                MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![m 0, m 1, m 2]) (p.coeff m) := by
              rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.monomial_eq]
              dsimp only [proj53]; rw [MvPolynomial.aeval_C]
              congr 1
              rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
                Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
                Fin.prod_univ_five, Fin.prod_univ_three, hm34.1, hm34.2]
              simp
            rw [hmon]
            refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
            change (Finsupp.equivFunOnFinite.symm ![m 0, m 1, m 2]).degree ≤ N
            rw [Finsupp.degree_eq_sum] at hmd ⊢
            rw [Fin.sum_univ_three]
            rw [Fin.sum_univ_five] at hmd
            simp at hmd ⊢; omega
          · have hmon0 : proj53 (MvPolynomial.monomial m (p.coeff m)) = 0 := by
              rw [MvPolynomial.monomial_eq, map_mul,
                Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
                Fin.prod_univ_five]
              simp only [map_mul, map_pow]
              have hX3 : proj53 (MvPolynomial.X 3) = 0 := by simp [proj53]
              have hX4 : proj53 (MvPolynomial.X 4) = 0 := by simp [proj53]
              rw [hX3, hX4]
              by_cases h3 : m 3 = 0
              · have h4 : m 4 ≠ 0 := fun h4 => hm34 ⟨h3, h4⟩
                rw [zero_pow h4, mul_zero, mul_zero]
              · rw [zero_pow h3, mul_zero, zero_mul, mul_zero]
            rw [hmon0, MvPolynomial.totalDegree_zero]; exact Nat.zero_le N
        · rintro ⟨u, hu, rfl⟩
          refine ⟨Ideal.Quotient.mk _ (emb35 u), ⟨emb35 u, ?_, rfl⟩, ?_⟩
          · exact (MvPolynomial.totalDegree_rename_le _ u).trans hu
          · change Ideal.Quotient.mk A3 (proj53 (emb35 u)) = Ideal.Quotient.mk A3 u
            rw [hproj_emb]
      have hfr := (e.toLinearEquiv.submoduleMap ((MvPolynomial.restrictTotalDegree (Fin 5) BaseField N).map
        (Ideal.Quotient.mkₐ BaseField (Acyl ⊔ Ideal.span {MvPolynomial.X 3})).toLinearMap)).finrank_eq
      rw [hmap] at hfr; exact hfr
    obtain ⟨N0, hN0⟩ := MvPolynomial.exists_eval_affineHilbertPolynomial A3
    have hpoly : MvPolynomial.affineHilbertPolynomial (Acyl ⊔ Ideal.span {MvPolynomial.X 3}) =
        MvPolynomial.affineHilbertPolynomial A3 :=
      (MvPolynomial.eq_affineHilbertPolynomial_of_eval_eq (N₀ := N0) fun N hN => by rw [hfn N, ← hN0 N hN]).symm
    rw [hpoly]; exact hA3_dim_le1
  have hAcyl_dim_le2 : (MvPolynomial.affineHilbertPolynomial Acyl).natDegree ≤ 2 := by
    have hmin : (Acyl ⊔ Ideal.span {MvPolynomial.X 3}).IsMinimalPrime (Acyl ⊔ Ideal.span {MvPolynomial.X 3}) :=
      ⟨⟨hAcyl_X3_prime, le_rfl⟩, fun _ hQ _ => hQ.2⟩
    have hadd := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hX3_not_Acyl hmin
    omega
  have hAcyl_eq_A : Acyl = A := by
    by_contra hne
    have hlt : Acyl < A := lt_of_le_of_ne hAcyl_le_A hne
    obtain ⟨x, hxA, hxAcyl⟩ := Set.exists_of_ssubset hlt
    have hcut := (MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
      hAcyl_prime hxAcyl (b := x.totalDegree) le_rfl).1
    have hle : Acyl ⊔ Ideal.span {x} ≤ A := sup_le hAcyl_le_A ((Ideal.span_singleton_le_iff_mem _).mpr hxA)
    have hdim := MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hle
    omega
  -- Step 4: Now `C := A ⊔ ⟨X 3⟩` is a `dim = 1` prime (`= Acyl ⊔ ⟨X 3⟩`), `X 3 ∉ A`, and `πW` lands in `C`!
  let C := A ⊔ Ideal.span {MvPolynomial.X 3}
  have hC_prime : C.IsPrime := by dsimp only [C]; rwa [← hAcyl_eq_A]
  have hX3_not_A : MvPolynomial.X 3 ∉ A := hAcyl_eq_A ▸ hX3_not_Acyl
  have hC_min : C.IsMinimalPrime C := ⟨⟨hC_prime, le_rfl⟩, fun _ hQ _ => hQ.2⟩
  have hC_dim1 : (MvPolynomial.affineHilbertPolynomial C).natDegree = 1 := by
    have hadd := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one (P := A) hX3_not_A hC_min
    omega
  have hC_dimLE : DimLE5 C 1 := (dimLE5_iff_hilbert_le hC_prime.ne_top 1).mpr (le_of_eq hC_dim1)
  have hC_nd0 : ¬ DimLE5 C 0 := fun h0 => by
    have := (dimLE5_iff_hilbert_le hC_prime.ne_top 0).mp h0; omega
  let πW (γ : K) : Fin 5 → BaseField :=
    ![staticJetPoint5 M F γ 0, staticJetPoint5 M F γ 1, staticJetPoint5 M F γ 2, 0, 0]
  have hπW_agree : ∀ γ ∈ Γ_A, ∀ f : Poly5s, IsFree5 4 f → (IsFree5 3 HW → IsFree5 3 f) →
      MvPolynomial.eval (πW γ) f = MvPolynomial.eval (staticJetPoint5 M F γ) f := by
    intro γ _ f hf4 hf3_imp
    have hf3 : IsFree5 3 f := hf3_imp hHW3
    conv_lhs => rw [← f.support_sum_monomial_coeff, map_sum]
    conv_rhs => rw [← f.support_sum_monomial_coeff, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
    congr 1
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      Fin.prod_univ_five, Fin.prod_univ_five, hf3 m hm, hf4 m hm]
    simp [πW]
  have honC : ∀ γ ∈ Γ_A, C ≤ pointKer5 (πW γ) := fun γ hγ => by
    dsimp only [C]; rw [← hAcyl_eq_A, hAcyl_X3_ker]
    intro f hf
    have hf3 : proj53 f ∈ A3 := Ideal.Quotient.eq_zero_iff_mem.mp (RingHom.mem_ker.mp hf)
    have hembA : emb35 (proj53 f) ∈ A := hf3
    have hev_eq : ∀ g : Poly5s, MvPolynomial.eval (πW γ) g = MvPolynomial.eval (staticJetPoint5 M F γ) (emb35 (proj53 g)) := by
      intro g
      induction g using MvPolynomial.induction_on with
      | C c => simp [proj53, emb35]
      | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
      | mul_X a i ha =>
        rw [map_mul, map_mul, map_mul, map_mul, ha]
        congr 1; fin_cases i <;> simp [πW, proj53, emb35, staticJetPoint5, polyJetPoint5]
    change MvPolynomial.eval (πW γ) f = 0; rw [hev_eq]
    exact RingHom.mem_ker.mp (honA γ hγ hembA)
  have hcnt := static_curve_count_A4 M F hT_lt hkT hkp hC_prime hC_dimLE hC_nd0
    (Ideal.mem_sup_left hG) hCh hb hj hBp hHW_ne (Ideal.mem_sup_left hHW_A) hHW_cap hsub πW hπW_agree honC
  have hX3_cap : HasCap5BJ (MvPolynomial.X 3) P.1 P.2.1 0 := fun m hm => by
    rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm
    simp only [Support5BJ, Set.mem_ofPred_eq]; simp; omega
  have hreg : IsLeftRegular (Ideal.Quotient.mk A (MvPolynomial.X 3)) := by
    let _ := hA
    exact IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hX3_not_A)
  have hcut := properCut5_poly5_BJ cs A {3} 2 (by decide) (by simpa using hA_dimLE) (MvPolynomial.X 3)
    (by rw [hcs2]; exact hX3_cap) hreg
  have hC_eq : mixedDeg5 cs C {3} = curveDeg5 C (P, 0) := by
    rw [mixedDeg5_curve_eq_curveDeg5_at hC_dimLE hcs_ch (i := 3) hcsB hcsJ hcsA, hcs3]
  rw [hC_eq, show insert (2 : Fin 5) ({3} : Finset (Fin 5)) = {2, 3} by decide] at hcut
  exact hcnt.trans (mul_le_mul_of_nonneg_left hcut (by positivity))


/-! #### Section 3b: Order-3 Char-`p` Invariant Trajectory Theorem (`invariant_trajectory_char_p_A4`) -/

/-- Embedding `L[Y, Z, E, W, X] →+* Poly5s` (`0 ↦ Y, 1 ↦ Z, 2 ↦ E, 3 ↦ W, 4 ↦ C xB`). -/
def embedL5 : MvPolynomial (Fin 5) L →+* Poly5s :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap L BaseField))
    ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3,
      MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X)]

lemma isZFree5_embedL5 (R0 : MvPolynomial (Fin 5) L) : IsZFree5 (embedL5 R0) := by
  induction R0 using MvPolynomial.induction_on with
  | C c => simpa [embedL5] using isZFree5_C (algebraMap L BaseField c)
  | add p q hp hq => rw [map_add]; exact isZFree5_add hp hq
  | mul_X p i hp =>
    rw [map_mul]; refine isZFree5_mul hp ?_
    fin_cases i
    · intro m hm; rw [embedL5, MvPolynomial.eval₂Hom_X'] at hm
      change m ∈ (MvPolynomial.X 0 : Poly5s).support at hm
      rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; simp
    · intro m hm; rw [embedL5, MvPolynomial.eval₂Hom_X'] at hm
      change m ∈ (MvPolynomial.X 1 : Poly5s).support at hm
      rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; simp
    · intro m hm; rw [embedL5, MvPolynomial.eval₂Hom_X'] at hm
      change m ∈ (MvPolynomial.X 2 : Poly5s).support at hm
      rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; simp
    · intro m hm; rw [embedL5, MvPolynomial.eval₂Hom_X'] at hm
      change m ∈ (MvPolynomial.X 3 : Poly5s).support at hm
      rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; simp
    · rw [embedL5, MvPolynomial.eval₂Hom_X']; exact isZFree5_C _

/-- Order-3 weighted `X`-degree `< M` at degree cap `k` for a `z`-free polynomial `R ∈ Poly5s`. -/
def TrueWeightLT5 (R : Poly5s) (k M : ℕ) : Prop :=
  ∃ (R0 : MvPolynomial (Fin 5) L) (c : BaseField),
    c ≠ 0 ∧ R = MvPolynomial.C c * embedL5 R0 ∧
    ∀ m ∈ R0.support, m 4 + k * m 0 + (k - 1) * m 1 + (k - 2) * m 2 + (k - 3) * m 3 < M

/-- Order-3 cleared Taylor coefficient numerator `coeffNum3 R k j ∈ Poly5s` representing `sep3 R ^ (2*(k-3)-1) * c_j`. -/
def coeffNum3 (R : Poly5s) (k j : ℕ) : Poly5s :=
  let xB : BaseField := algebraMap (Polynomial L) BaseField Polynomial.X
  MvPolynomial.C ((j.factorial : ℕ) : BaseField)⁻¹ *
    ∑ m ∈ Finset.range (k + 1 - j),
      MvPolynomial.C ((-xB) ^ m * ((m.factorial : ℕ) : BaseField)⁻¹) * clearedDeriv3 R k (j + m)

/-- Universal Order-3 jet-map `jetCoeffAlgHom5 : Poly5s →ₐ[BaseField] BaseField[c_0, ..., c_k]` sending
`Y ↦ ∑ c_j X^j`, `Z ↦ ∑ j c_j X^{j-1}`, `E ↦ ∑ (j(j-1)/2) c_j X^{j-2}`,
`W ↦ ∑ (j(j-1)(j-2)/6) c_j X^{j-3}`, `G5 ↦ 0`. -/
def jetCoeffAlgHom5 (k : ℕ) : Poly5s →ₐ[BaseField] MvPolynomial (Fin (k + 1)) BaseField :=
  let xB : BaseField := algebraMap (Polynomial L) BaseField Polynomial.X
  MvPolynomial.aeval
    ![∑ j : Fin (k + 1), MvPolynomial.C (xB ^ (j : ℕ)) * MvPolynomial.X j,
      ∑ j : Fin (k + 1), MvPolynomial.C ((j : BaseField) * xB ^ ((j : ℕ) - 1)) * MvPolynomial.X j,
      ∑ j : Fin (k + 1), MvPolynomial.C ((2 : BaseField)⁻¹ * (j : BaseField) * (((j : ℕ) - 1 : ℕ) : BaseField) *
        xB ^ ((j : ℕ) - 2)) * MvPolynomial.X j,
      ∑ j : Fin (k + 1), MvPolynomial.C ((6 : BaseField)⁻¹ * (j : BaseField) * (((j : ℕ) - 1 : ℕ) : BaseField) *
        (((j : ℕ) - 2 : ℕ) : BaseField) * xB ^ ((j : ℕ) - 3)) * MvPolynomial.X j,
      0]

private lemma p7000_prime5 : Nat.Prime p7000 :=
  (CharP.char_is_prime_or_zero K p7000).resolve_right (by decide)

private def mkQuotAlgHom5 {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (I : Ideal S) [I.IsPrime] : S →+* FractionRing (S ⧸ I) :=
  letI : IsDomain (S ⧸ I) := Ideal.Quotient.isDomain I
  (algebraMap (S ⧸ I) (FractionRing (S ⧸ I))).comp (Ideal.Quotient.mk I)

private def fracLiftQuot5 {R S : Type*} [CommRing R] [Field S]
    (P : Ideal R) [P.IsPrime] (f : R →+* S) (hf : ∀ x ∈ P, f x = 0)
    (hinj : ∀ x, f x = 0 → x ∈ P) : FractionRing (R ⧸ P) →+* S :=
  letI : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
  IsFractionRing.lift (g := Ideal.Quotient.lift P f hf) fun a b hab => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [Ideal.Quotient.eq]; exact hinj (x - y) (by rw [map_sub, sub_eq_zero]; exact hab)

private lemma fracLiftQuot5_mk {R S : Type*} [CommRing R] [Field S]
    (P : Ideal R) [P.IsPrime] (f : R →+* S) (hf : ∀ x ∈ P, f x = 0)
    (hinj : ∀ x, f x = 0 → x ∈ P) (x : R) :
    fracLiftQuot5 P f hf hinj (algebraMap (R ⧸ P) (FractionRing (R ⧸ P)) (Ideal.Quotient.mk P x)) = f x := by
  letI : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
  exact IsFractionRing.lift_algebraMap _ (Ideal.Quotient.mk P x)

private lemma fracQuot5_localization_mk {R : Type*} [CommRing R] (P : Ideal R) [P.IsPrime]
    (a : R ⧸ P) (b : nonZeroDivisors (R ⧸ P)) :
    letI : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
    Localization.mk a b =
      algebraMap (R ⧸ P) (FractionRing (R ⧸ P)) a *
        (algebraMap (R ⧸ P) (FractionRing (R ⧸ P)) b.1)⁻¹ := by
  letI : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
  have hb : algebraMap (R ⧸ P) (FractionRing (R ⧸ P)) b.1 ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (R ⧸ P) (FractionRing (R ⧸ P)))).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp b.2)
  rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one]
  congr 1; apply mul_left_cancel₀ hb
  rw [mul_inv_cancel₀ hb, ← map_one (algebraMap (R ⧸ P) (FractionRing (R ⧸ P)))]
  exact IsLocalization.mk'_spec' (FractionRing (R ⧸ P)) (1 : R ⧸ P) b

private lemma trdeg_eq_of_fracLiftQuot5.{u} {L B σ KT : Type u}
    [Field L] [CommRing B] [Field KT] [Algebra L B] [Algebra L KT]
    (P : Ideal (MvPolynomial σ B)) [P.IsPrime]
    (f : MvPolynomial σ B →+* KT) (hf : ∀ x ∈ P, f x = 0) (hinj : ∀ x, f x = 0 → x ∈ P)
    (hsurj : Function.Surjective (fracLiftQuot5 P f hf hinj))
    (hcomm : ∀ a : L, f (MvPolynomial.C (algebraMap L B a)) = algebraMap L KT a) :
    Algebra.trdeg L (FractionRing (MvPolynomial σ B ⧸ P)) = Algebra.trdeg L KT := by
  letI : IsDomain (MvPolynomial σ B ⧸ P) := Ideal.Quotient.isDomain P
  exact (AlgEquiv.ofBijective
    { toRingHom := fracLiftQuot5 P f hf hinj
      commutes' := fun a => by
        rw [IsScalarTower.algebraMap_apply L B (FractionRing (MvPolynomial σ B ⧸ P)),
          IsScalarTower.algebraMap_apply B (MvPolynomial σ B ⧸ P) (FractionRing (MvPolynomial σ B ⧸ P))]
        change fracLiftQuot5 P f hf hinj
          (algebraMap (MvPolynomial σ B ⧸ P) _ (Ideal.Quotient.mk P (MvPolynomial.C (algebraMap L B a)))) = _
        rw [fracLiftQuot5_mk, hcomm a] }
    ⟨RingHom.injective _, hsurj⟩).trdeg_eq

private lemma isAlgebraic_aeval5 {E K : Type*} [Field E] [Field K] [Algebra E K]
    {x : K} (hx : IsAlgebraic E x) (p : Polynomial E) :
    IsAlgebraic E (Polynomial.aeval x p) := by
  induction p using Polynomial.induction_on' with
  | add p1 p2 h1 h2 => rw [map_add]; exact h1.add h2
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    exact (isAlgebraic_algebraMap c).mul (hx.pow n)

private lemma isAlgebraic_poly5_of_gens {K : Type*} [Field K] [Algebra L K]
    (E : IntermediateField L K) (f : Poly5s →+* K)
    (hL : ∀ a : L, f (MvPolynomial.C (algebraMap (Polynomial L) BaseField (Polynomial.C a))) =
      algebraMap E K (algebraMap L E a))
    (hX : IsAlgebraic E (f (MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X))))
    (h0 : IsAlgebraic E (f (MvPolynomial.X 0)))
    (h1 : IsAlgebraic E (f (MvPolynomial.X 1)))
    (h2 : IsAlgebraic E (f (MvPolynomial.X 2)))
    (h3 : IsAlgebraic E (f (MvPolynomial.X 3)))
    (h4 : IsAlgebraic E (f (MvPolynomial.X 4)))
    (p : Poly5s) : IsAlgebraic E (f p) := by
  induction p using MvPolynomial.induction_on with
  | C b =>
    refine Localization.induction_on b fun ⟨num, den⟩ => ?_
    have hpoly : ∀ s : Polynomial L,
        IsAlgebraic E (f (MvPolynomial.C (algebraMap (Polynomial L) BaseField s))) := by
      intro s
      induction s using Polynomial.induction_on' with
      | add a1 a2 h1 h2 => rw [map_add, map_add, map_add]; exact h1.add h2
      | monomial n a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, map_mul, map_pow, hL a]
        exact (isAlgebraic_algebraMap (algebraMap L E a)).mul (hX.pow n)
    have hden_ne : f (MvPolynomial.C (algebraMap (Polynomial L) BaseField den.1)) ≠ 0 := by
      have hdB : algebraMap (Polynomial L) BaseField den.1 ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial L) BaseField)).mpr
          (mem_nonZeroDivisors_iff_ne_zero.mp den.2)
      exact (isUnit_iff_ne_zero.mpr hdB |>.map (f.comp MvPolynomial.C)).ne_zero
    have hmk : f (MvPolynomial.C (Localization.mk num den)) =
        f (MvPolynomial.C (algebraMap (Polynomial L) BaseField num)) *
          (f (MvPolynomial.C (algebraMap (Polynomial L) BaseField den.1)))⁻¹ := by
      rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one, map_mul, map_mul]
      congr 1; apply mul_left_cancel₀ hden_ne
      rw [mul_inv_cancel₀ hden_ne, ← map_mul, ← map_mul, IsLocalization.mk'_spec', map_one, map_one, map_one]
    rw [hmk]; exact (hpoly num).mul (hpoly den.1).inv
  | add a b ha hb => rw [map_add]; exact ha.add hb
  | mul_X a i ha =>
    rw [map_mul]; refine ha.mul ?_
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4

private def derivFrac5 {R : Type*} [CommRing R] [IsDomain R]
    (δR : R → FractionRing R)
    (_hadd : ∀ a b, δR (a + b) = δR a + δR b)
    (hmul : ∀ a b, δR (a * b) = algebraMap R (FractionRing R) a * δR b + algebraMap R (FractionRing R) b * δR a)
    (x : FractionRing R) : FractionRing R :=
  Localization.liftOn x
    (fun (a : R) (b : nonZeroDivisors R) =>
      (algebraMap R (FractionRing R) b.1 * δR a - algebraMap R (FractionRing R) a * δR b.1) *
        (algebraMap R (FractionRing R) b.1 * algebraMap R (FractionRing R) b.1)⁻¹)
    (fun {a1 a2 b1 b2} heq => by
      rw [Localization.r_iff_exists] at heq
      obtain ⟨c, hc⟩ := heq
      have hne_c : c.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp c.2
      have hcross : b2.1 * a1 = b1.1 * a2 := mul_left_cancel₀ hne_c (by linear_combination hc)
      have hb1 : algebraMap R (FractionRing R) b1.1 ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr (mem_nonZeroDivisors_iff_ne_zero.mp b1.2)
      have hb2 : algebraMap R (FractionRing R) b2.1 ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr (mem_nonZeroDivisors_iff_ne_zero.mp b2.2)
      have hder := congrArg δR hcross
      rw [hmul, hmul] at hder
      have hcrossF : algebraMap R (FractionRing R) b2.1 * algebraMap R (FractionRing R) a1 =
          algebraMap R (FractionRing R) b1.1 * algebraMap R (FractionRing R) a2 := by
        rw [← map_mul, ← map_mul, hcross]
      field_simp [hb1, hb2]
      linear_combination
        algebraMap R (FractionRing R) b1.1 * algebraMap R (FractionRing R) b2.1 * hder +
        (-δR b2.1 * algebraMap R (FractionRing R) b1.1 - δR b1.1 * algebraMap R (FractionRing R) b2.1) * hcrossF)

private lemma derivFrac5_one_R {R : Type*} [CommRing R] [IsDomain R]
    (δR : R → FractionRing R)
    (hmul : ∀ a b, δR (a * b) = algebraMap R (FractionRing R) a * δR b + algebraMap R (FractionRing R) b * δR a) :
    δR 1 = 0 := by
  have h := hmul 1 1; simp only [mul_one, map_one, one_mul] at h
  have : δR 1 + 0 = δR 1 + δR 1 := by rw [add_zero]; exact h
  exact (add_left_cancel this).symm

private lemma derivFrac5_algebraMap {R : Type*} [CommRing R] [IsDomain R]
    (δR : R → FractionRing R) (hadd : ∀ a b, δR (a + b) = δR a + δR b)
    (hmul : ∀ a b, δR (a * b) = algebraMap R (FractionRing R) a * δR b + algebraMap R (FractionRing R) b * δR a)
    (a : R) : derivFrac5 δR hadd hmul (algebraMap R (FractionRing R) a) = δR a := by
  rw [← Localization.mk_one_eq_algebraMap]
  dsimp only [derivFrac5]
  rw [Localization.liftOn_mk]
  simp [derivFrac5_one_R δR hmul]

private lemma derivFrac5_add {R : Type*} [CommRing R] [IsDomain R]
    (δR : R → FractionRing R) (hadd : ∀ a b, δR (a + b) = δR a + δR b)
    (hmul : ∀ a b, δR (a * b) = algebraMap R (FractionRing R) a * δR b + algebraMap R (FractionRing R) b * δR a)
    (x y : FractionRing R) :
    derivFrac5 δR hadd hmul (x + y) = derivFrac5 δR hadd hmul x + derivFrac5 δR hadd hmul y := by
  refine Localization.induction_on₂ x y fun ⟨a1, b1⟩ ⟨a2, b2⟩ => ?_
  rw [Localization.add_mk]; dsimp only [derivFrac5]
  rw [Localization.liftOn_mk, Localization.liftOn_mk, Localization.liftOn_mk]
  have hb1 : algebraMap R (FractionRing R) b1.1 ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr (mem_nonZeroDivisors_iff_ne_zero.mp b1.2)
  have hb2 : algebraMap R (FractionRing R) b2.1 ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr (mem_nonZeroDivisors_iff_ne_zero.mp b2.2)
  simp only [Submonoid.coe_mul, map_mul, map_add]; rw [hadd, hmul, hmul, hmul]
  field_simp [hb1, hb2]; ring

private lemma derivFrac5_mul {R : Type*} [CommRing R] [IsDomain R]
    (δR : R → FractionRing R) (hadd : ∀ a b, δR (a + b) = δR a + δR b)
    (hmul : ∀ a b, δR (a * b) = algebraMap R (FractionRing R) a * δR b + algebraMap R (FractionRing R) b * δR a)
    (x y : FractionRing R) :
    derivFrac5 δR hadd hmul (x * y) = x * derivFrac5 δR hadd hmul y + y * derivFrac5 δR hadd hmul x := by
  refine Localization.induction_on₂ x y fun ⟨a1, b1⟩ ⟨a2, b2⟩ => ?_
  rw [Localization.mk_mul]; dsimp only [derivFrac5]
  rw [Localization.liftOn_mk, Localization.liftOn_mk, Localization.liftOn_mk]
  have hb1 : algebraMap R (FractionRing R) b1.1 ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr (mem_nonZeroDivisors_iff_ne_zero.mp b1.2)
  have hb2 : algebraMap R (FractionRing R) b2.1 ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr (mem_nonZeroDivisors_iff_ne_zero.mp b2.2)
  have hmk1 : Localization.mk a1 b1 = algebraMap R (FractionRing R) a1 * (algebraMap R (FractionRing R) b1.1)⁻¹ := by
    rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one]; congr 1; apply mul_left_cancel₀ hb1
    rw [mul_inv_cancel₀ hb1, ← map_one (algebraMap R (FractionRing R))]; exact IsLocalization.mk'_spec' _ (1 : R) b1
  have hmk2 : Localization.mk a2 b2 = algebraMap R (FractionRing R) a2 * (algebraMap R (FractionRing R) b2.1)⁻¹ := by
    rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one]; congr 1; apply mul_left_cancel₀ hb2
    rw [mul_inv_cancel₀ hb2, ← map_one (algebraMap R (FractionRing R))]; exact IsLocalization.mk'_spec' _ (1 : R) b2
  rw [hmk1, hmk2]; simp only [Submonoid.coe_mul, map_mul]; rw [hmul, hmul]
  field_simp [hb1, hb2]; ring

private lemma derivFrac5_zero {R : Type*} [CommRing R] [IsDomain R]
    (δR : R → FractionRing R) (hadd : ∀ a b, δR (a + b) = δR a + δR b)
    (hmul : ∀ a b, δR (a * b) = algebraMap R (FractionRing R) a * δR b + algebraMap R (FractionRing R) b * δR a) :
    derivFrac5 δR hadd hmul 0 = 0 := by
  have h := derivFrac5_add δR hadd hmul 0 0; rw [add_zero] at h
  have : derivFrac5 δR hadd hmul 0 + 0 = derivFrac5 δR hadd hmul 0 + derivFrac5 δR hadd hmul 0 := by rw [add_zero]; exact h
  exact (add_left_cancel this).symm

private lemma derivFrac5_neg {R : Type*} [CommRing R] [IsDomain R]
    (δR : R → FractionRing R) (hadd : ∀ a b, δR (a + b) = δR a + δR b)
    (hmul : ∀ a b, δR (a * b) = algebraMap R (FractionRing R) a * δR b + algebraMap R (FractionRing R) b * δR a)
    (x : FractionRing R) : derivFrac5 δR hadd hmul (-x) = -derivFrac5 δR hadd hmul x := by
  have h := derivFrac5_add δR hadd hmul x (-x); rw [add_neg_cancel, derivFrac5_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma derivFrac5_pow {R : Type*} [CommRing R] [IsDomain R]
    (δR : R → FractionRing R) (hadd : ∀ a b, δR (a + b) = δR a + δR b)
    (hmul : ∀ a b, δR (a * b) = algebraMap R (FractionRing R) a * δR b + algebraMap R (FractionRing R) b * δR a)
    (x : FractionRing R) : ∀ n : ℕ,
    derivFrac5 δR hadd hmul (x ^ n) = (n : FractionRing R) * x ^ (n - 1) * derivFrac5 δR hadd hmul x
  | 0 => by rw [pow_zero, Nat.cast_zero, zero_mul, zero_mul, ← map_one (algebraMap R _), derivFrac5_algebraMap, derivFrac5_one_R δR hmul]
  | n + 1 => by
    rw [pow_succ, derivFrac5_mul, derivFrac5_pow δR hadd hmul x n]
    cases n with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; rw [pow_succ x m]; ring

private lemma derivFrac5_sum {R : Type*} [CommRing R] [IsDomain R]
    (δR : R → FractionRing R) (hadd : ∀ a b, δR (a + b) = δR a + δR b)
    (hmul : ∀ a b, δR (a * b) = algebraMap R (FractionRing R) a * δR b + algebraMap R (FractionRing R) b * δR a)
    {ι : Type*} (s : Finset ι) (f : ι → FractionRing R) :
    derivFrac5 δR hadd hmul (∑ i ∈ s, f i) = ∑ i ∈ s, derivFrac5 δR hadd hmul (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using derivFrac5_zero δR hadd hmul
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, derivFrac5_add, ih]

private lemma derivFrac5_eval_constPoly {R E : Type*} [CommRing R] [IsDomain R]
    [Field E] [Algebra E (FractionRing R)]
    (δR : R → FractionRing R) (hadd : ∀ a b, δR (a + b) = δR a + δR b)
    (hmul : ∀ a b, δR (a * b) = algebraMap R (FractionRing R) a * δR b + algebraMap R (FractionRing R) b * δR a)
    (hE : ∀ c : E, derivFrac5 δR hadd hmul (algebraMap E (FractionRing R) c) = 0)
    (x : FractionRing R) (hx : derivFrac5 δR hadd hmul x = 1) (p : Polynomial E) :
    derivFrac5 δR hadd hmul (Polynomial.aeval x p) = Polynomial.aeval x p.derivative := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, Polynomial.derivative_add, map_add, derivFrac5_add, ha, hb]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial,
      derivFrac5_mul, derivFrac5_pow, hx, mul_one, hE c, mul_zero, add_zero]
    cases n with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel, map_mul, map_natCast]; ring

private lemma trdeg_fractionRing_quotient5 {F : Type} [Field F] {m : ℕ} {P : Ideal (MvPolynomial (Fin m) F)}
    (hP : P.IsPrime) :
    Algebra.trdeg F (FractionRing (MvPolynomial (Fin m) F ⧸ P)) =
      ((MvPolynomial.affineHilbertPolynomial P).natDegree : Cardinal) := by
  let Q := MvPolynomial (Fin m) F ⧸ P
  have : IsDomain Q := Ideal.Quotient.isDomain P
  obtain ⟨d, ψ, hψ_inj, hψ_fin⟩ := exists_finite_inj_algHom_of_fg F Q
  have hd : (MvPolynomial.affineHilbertPolynomial P).natDegree = d := by
    simpa [Nat.card_fin] using MvPolynomial.natDegree_affineHilbertPolynomial_eq_card_of_finite_of_injective ψ hψ_fin hψ_inj
  let ιQ : Q →+* FractionRing Q := algebraMap Q (FractionRing Q)
  let t : Fin d → FractionRing Q := fun i => ιQ (ψ (MvPolynomial.X i))
  have ht_ind : AlgebraicIndependent F t := by
    rw [algebraicIndependent_iff_injective_aeval]
    have heq : (MvPolynomial.aeval t).toRingHom = ιQ.comp ψ.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [ιQ, Algebra.algebraMap_eq_smul_one]
      · intro i; simp [t]
    change Function.Injective (MvPolynomial.aeval t).toRingHom
    rw [heq]; exact (IsFractionRing.injective Q (FractionRing Q)).comp hψ_inj
  have hQ_int : ∀ q : Q, IsAlgebraic (Algebra.adjoin F (Set.range t)) (ιQ q) := by
    intro q
    obtain ⟨p, hp_mon, hp_ev⟩ :=
      (@Algebra.IsIntegral.of_finite (MvPolynomial (Fin d) F) Q _ _ ψ.toRingHom.toAlgebra hψ_fin).isIntegral q
    let toAdj : MvPolynomial (Fin d) F →ₐ[F] Algebra.adjoin F (Set.range t) :=
      MvPolynomial.aeval fun i : Fin d => (⟨t i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin F (Set.range t))
    refine ⟨p.map toAdj.toRingHom, (hp_mon.map toAdj.toRingHom).ne_zero, ?_⟩
    have hcomp : ∀ r : MvPolynomial (Fin d) F, ((toAdj r : Algebra.adjoin F (Set.range t)) : FractionRing Q) = ιQ (ψ r) := by
      intro r; induction r using MvPolynomial.induction_on with
      | C c => simp [toAdj, ιQ, Algebra.algebraMap_eq_smul_one]
      | add a b ha hb => simp [map_add, ha, hb]
      | mul_X a i ha => rw [map_mul, Subalgebra.coe_mul, ha, map_mul, map_mul]; congr 1; simp [toAdj, t]
    have hev : ∀ p0 : Polynomial (MvPolynomial (Fin d) F),
        Polynomial.aeval (ιQ q) (p0.map toAdj.toRingHom) = ιQ (Polynomial.eval₂ ψ.toRingHom q p0) := by
      intro p0; induction p0 using Polynomial.induction_on' with
      | add a b ha hb => rw [Polynomial.map_add, map_add, Polynomial.eval₂_add, map_add, ha, hb]
      | monomial n c =>
        rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.eval₂_monomial, map_mul, map_pow]
        congr 1; exact hcomp c
    have hp_ev' : Polynomial.eval₂ ψ.toRingHom q p = 0 := hp_ev
    rw [hev p, hp_ev', map_zero]
  have hKQ_alg : Algebra.IsAlgebraic (Algebra.adjoin F (Set.range t)) (FractionRing Q) := by
    refine ⟨fun x => ?_⟩
    refine Localization.induction_on x fun ⟨a, b⟩ => ?_
    have hb_ne : ιQ b.1 ≠ 0 :=
      (map_ne_zero_iff ιQ (IsFractionRing.injective Q (FractionRing Q))).mpr (mem_nonZeroDivisors_iff_ne_zero.mp b.2)
    have hmk : Localization.mk a b = ιQ a * (ιQ b.1)⁻¹ := by
      rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one]; congr 1; apply mul_left_cancel₀ hb_ne
      rw [mul_inv_cancel₀ hb_ne, ← map_one ιQ]; exact IsLocalization.mk'_spec' (FractionRing Q) (1 : Q) b
    rw [hmk]; exact (hQ_int a).mul (hQ_int b.1).inv
  have htb : IsTranscendenceBasis F t := ht_ind.isTranscendenceBasis_iff_isAlgebraic.mpr hKQ_alg
  have hcard := htb.lift_cardinalMk_eq_trdeg
  simp only [Cardinal.mk_fintype, Fintype.card_fin, Cardinal.lift_natCast, Cardinal.lift_id] at hcard
  rw [hd, ← hcard]

private lemma trdeg_fractionRing_polynomial5.{u} (F : Type u) [Field F] :
    Algebra.trdeg F (FractionRing (Polynomial F)) = 1 := by
  have halg : Algebra.IsAlgebraic (Polynomial F) (FractionRing (Polynomial F)) := by
    refine ⟨fun x => ?_⟩
    refine Localization.induction_on x fun ⟨a, b⟩ => ?_
    refine ⟨Polynomial.C b.1 * Polynomial.X - Polynomial.C a, ?_, ?_⟩
    · intro h0
      have hc := congrArg (fun p : Polynomial (Polynomial F) => p.coeff 1) h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
        Polynomial.coeff_C, one_ne_zero, ite_false, sub_zero, Polynomial.coeff_zero] at hc
      exact mem_nonZeroDivisors_iff_ne_zero.mp b.2 hc
    · rw [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C,
        Localization.mk_eq_mk', IsLocalization.mk'_spec', sub_self]
  haveI : FaithfulSMul (Polynomial F) (FractionRing (Polynomial F)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (IsFractionRing.injective _ _)
  have htb := (IsTranscendenceBasis.polynomial PUnit.{u + 1} F).algebraMap_comp (A := FractionRing (Polynomial F))
  have hc := htb.lift_cardinalMk_eq_trdeg
  simp only [Cardinal.mk_fintype, Fintype.card_punit, Nat.cast_one, Cardinal.lift_one, Cardinal.lift_id] at hc
  exact hc.symm

private lemma ker_aeval_baseField_eq_map5 {σ K0 : Type*} [Field K0]
    [Algebra BaseField K0] [Algebra L K0] [IsScalarTower L BaseField K0]
    (c : σ → K0) (Esub : IntermediateField L K0) (hcE : ∀ j, c j ∈ Esub)
    (hxK_trans : ¬ IsAlgebraic Esub
      (algebraMap BaseField K0 (algebraMap (Polynomial L) BaseField Polynomial.X))) :
    RingHom.ker (MvPolynomial.aeval (R := BaseField) c).toRingHom =
      (RingHom.ker (MvPolynomial.aeval (R := L) c).toRingHom).map
        (MvPolynomial.map (algebraMap L BaseField)) := by
  classical
  let xB : BaseField := algebraMap (Polynomial L) BaseField Polynomial.X
  let xK : K0 := algebraMap BaseField K0 xB
  let ψL : MvPolynomial σ L →+* K0 := (MvPolynomial.aeval c).toRingHom
  let A_L : Ideal (MvPolynomial σ L) := RingHom.ker ψL
  let ιLB : L →+* BaseField := algebraMap L BaseField
  let A : Ideal (MvPolynomial σ BaseField) := A_L.map (MvPolynomial.map ιLB)
  let ψB : MvPolynomial σ BaseField →ₐ[BaseField] K0 := MvPolynomial.aeval c
  let cE : σ → Esub := fun j => ⟨c j, hcE j⟩
  apply le_antisymm
  · intro f hf
    have hcoeff_frac : ∀ u ∈ f.support, ∃ num den : Polynomial L, den ≠ 0 ∧
        algebraMap (Polynomial L) BaseField den * f.coeff u = algebraMap (Polynomial L) BaseField num := by
      intro u _
      obtain ⟨⟨num, den, hden⟩, hmk⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial L)) (f.coeff u)
      refine ⟨num, den, mem_nonZeroDivisors_iff_ne_zero.mp hden, ?_⟩
      rw [← hmk]; exact IsLocalization.mk'_spec' BaseField num ⟨den, hden⟩
    choose num den hden_ne hden_eq using fun u : f.support => hcoeff_frac u.1 u.2
    let D : Polynomial L := ∏ u ∈ f.support.attach, den u
    have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u _ => hden_ne u
    let coeffP (u : f.support) : Polynomial L := (∏ v ∈ f.support.attach.erase u, den v) * num u
    have hcoeffP_eq : ∀ u : f.support,
        algebraMap (Polynomial L) BaseField D * f.coeff u.1 = algebraMap (Polynomial L) BaseField (coeffP u) := fun u => by
      dsimp only [D, coeffP]
      rw [(Finset.prod_erase_mul _ _ (Finset.mem_attach _ u)).symm, map_mul, mul_assoc, hden_eq u, ← map_mul]
    let fP : Polynomial (MvPolynomial σ L) :=
      ∑ u ∈ f.support.attach,
        ∑ i ∈ (coeffP u).support, Polynomial.monomial i (MvPolynomial.monomial u.1 ((coeffP u).coeff i))
    have hfP_eq : MvPolynomial.C (algebraMap (Polynomial L) BaseField D) * f =
        Polynomial.eval₂ (MvPolynomial.map ιLB) (MvPolynomial.C xB) fP := by
      dsimp only [fP]; rw [← Polynomial.coe_eval₂RingHom, map_sum]
      conv_lhs => rw [← f.support_sum_monomial_coeff, Finset.mul_sum, ← Finset.sum_attach f.support]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_sum, MvPolynomial.C_mul_monomial, hcoeffP_eq u]
      have hpoly_eq : algebraMap (Polynomial L) BaseField (coeffP u) =
          ∑ i ∈ (coeffP u).support, ιLB ((coeffP u).coeff i) * xB ^ i := by
        conv_lhs => rw [(coeffP u).as_sum_support_C_mul_X_pow]
        rw [map_sum]; refine Finset.sum_congr rfl fun i _ => by rw [map_mul, map_pow]; rfl
      rw [hpoly_eq, map_sum (MvPolynomial.monomial u.1)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, MvPolynomial.map_monomial,
        ← MvPolynomial.C_pow, mul_comm (MvPolynomial.monomial u.1 _), MvPolynomial.C_mul_monomial, mul_comm]
    let ψE : MvPolynomial σ L →+* Esub := (MvPolynomial.aeval cE).toRingHom
    let pE : Polynomial Esub := fP.map ψE
    have hpE_xK : Polynomial.aeval xK pE = 0 := by
      have hev : ∀ q : Polynomial (MvPolynomial σ L),
          Polynomial.aeval xK (q.map ψE) = ψB (Polynomial.eval₂ (MvPolynomial.map ιLB) (MvPolynomial.C xB) q) := by
        intro q; induction q using Polynomial.induction_on' with
        | add a b ha hb => rw [Polynomial.map_add, map_add, Polynomial.eval₂_add, map_add, ha, hb]
        | monomial n g =>
          rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.eval₂_monomial, map_mul, map_pow]
          have h1 : algebraMap Esub K0 (ψE g) = ψB (MvPolynomial.map ιLB g) := by
            induction g using MvPolynomial.induction_on with
            | C a =>
              change algebraMap Esub K0 (MvPolynomial.aeval cE (MvPolynomial.C a)) =
                MvPolynomial.aeval c (MvPolynomial.map ιLB (MvPolynomial.C a))
              rw [MvPolynomial.aeval_C, MvPolynomial.map_C, MvPolynomial.aeval_C,
                ← IsScalarTower.algebraMap_apply L Esub K0, IsScalarTower.algebraMap_apply L BaseField K0]
            | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
            | mul_X a j ha => rw [map_mul, map_mul, map_mul, map_mul, ha]; congr 1; simp [ψE, ψB, cE]
          rw [h1, MvPolynomial.aeval_C]
      have hf0 : ψB f = 0 := RingHom.mem_ker.mp hf
      rw [hev fP, ← hfP_eq, map_mul, hf0, mul_zero]
    have hpE_zero : pE = 0 := by by_contra hne; exact hxK_trans ⟨pE, hne, hpE_xK⟩
    have hψE_val : ∀ g : MvPolynomial σ L, (ψE g : K0) = ψL g := fun g => by
      induction g using MvPolynomial.induction_on with
      | C a => simp [ψE, ψL]
      | add a b ha hb => rw [map_add, IntermediateField.coe_add, ha, hb, map_add]
      | mul_X a j ha => rw [map_mul, IntermediateField.coe_mul, ha, map_mul]; congr 1; simp [ψE, ψL, cE]
    have hfP_AL : ∀ i : ℕ, fP.coeff i ∈ A_L := fun i => by
      have hc := congrArg (fun p : Polynomial Esub => p.coeff i) hpE_zero
      rw [Polynomial.coeff_zero, Polynomial.coeff_map] at hc
      have hval := congrArg Subtype.val hc; rw [hψE_val] at hval; exact RingHom.mem_ker.mpr hval
    have hDf_A : MvPolynomial.C (algebraMap (Polynomial L) BaseField D) * f ∈ A := by
      rw [hfP_eq, Polynomial.eval₂_eq_sum_range]
      refine Ideal.sum_mem A fun i _ => Ideal.mul_mem_right _ A (Ideal.mem_map_of_mem _ (hfP_AL i))
    have hDB_ne : algebraMap (Polynomial L) BaseField D ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial L) BaseField)).mpr hD_ne
    have hf_eq : f = MvPolynomial.C (algebraMap (Polynomial L) BaseField D)⁻¹ *
        (MvPolynomial.C (algebraMap (Polynomial L) BaseField D) * f) := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hDB_ne, map_one, one_mul]
    rw [hf_eq]; exact Ideal.mul_mem_left A _ hDf_A
  · rw [Ideal.map_le_iff_le_comap]
    have heq : ∀ g : MvPolynomial σ L, ψB (MvPolynomial.map ιLB g) = ψL g := fun g => by
      induction g using MvPolynomial.induction_on with
      | C a =>
        change MvPolynomial.aeval c (MvPolynomial.map ιLB (MvPolynomial.C a)) = MvPolynomial.aeval c (MvPolynomial.C a)
        rw [MvPolynomial.map_C, MvPolynomial.aeval_C, MvPolynomial.aeval_C, ← IsScalarTower.algebraMap_apply L BaseField K0]
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | mul_X a j ha => rw [map_mul, map_mul, map_mul, ha]; congr 1; simp [ψB, ψL]
    intro g hg; change ψB (MvPolynomial.map ιLB g) = 0; rw [heq g]; exact RingHom.mem_ker.mp hg

private lemma poly_taylor_from_jets5 {F : Type*} [Field F] [CharP F p7000]
    {k : ℕ} (hk : k < p7000) (x0 : F) (y : ℕ → F) :
    let c : ℕ → F := fun j =>
      ((j.factorial : ℕ) : F)⁻¹ *
        ∑ m ∈ Finset.range (k + 1 - j), (-x0) ^ m * ((m.factorial : ℕ) : F)⁻¹ * y (j + m)
    ∑ j ∈ Finset.range (k + 1), Polynomial.C (c j) * Polynomial.X ^ j =
      ∑ r ∈ Finset.range (k + 1),
        Polynomial.C (y r * ((r.factorial : ℕ) : F)⁻¹) * (Polynomial.X - Polynomial.C x0) ^ r := by
  intro c
  have hfac_ne : ∀ n ≤ k, ((n.factorial : ℕ) : F) ≠ 0 := fun n hn h0 => by
    have := p7000_prime5.dvd_factorial.mp ((CharP.cast_eq_zero_iff F p7000 n.factorial).mp h0); omega
  apply AddMonoidAlgebra.ext; ext j
  change (∑ i ∈ Finset.range (k + 1), Polynomial.C (c i) * Polynomial.X ^ i).coeff j =
    (∑ r ∈ Finset.range (k + 1),
      Polynomial.C (y r * ((r.factorial : ℕ) : F)⁻¹) * (Polynomial.X - Polynomial.C x0) ^ r).coeff j
  rw [← Polynomial.lcoeff_apply, map_sum, ← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
  by_cases hj : j ≤ k
  · rw [Finset.sum_eq_single j]
    · rw [Polynomial.coeff_X_pow_self, mul_one]
      have hpow_coeff : ∀ r : ℕ, ((Polynomial.X - Polynomial.C x0) ^ r).coeff j =
          if j ≤ r then ((r.choose j : ℕ) : F) * (-x0) ^ (r - j) else 0 := fun r => by
        rw [sub_eq_add_neg, add_pow, ← Polynomial.lcoeff_apply, map_sum]; simp_rw [Polynomial.lcoeff_apply]
        by_cases hjr : j ≤ r
        · rw [ite_eq_left hjr, Finset.sum_eq_single j]
          · rw [show Polynomial.X ^ j * (-Polynomial.C x0) ^ (r - j) * ((r.choose j : ℕ) : Polynomial F) =
                Polynomial.C (((r.choose j : ℕ) : F) * (-x0) ^ (r - j)) * Polynomial.X ^ j by
                simp only [← map_neg, ← map_pow, ← Polynomial.C_eq_natCast, map_mul]; ring,
              Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
          · intro i _ hij
            rw [show Polynomial.X ^ i * (-Polynomial.C x0) ^ (r - i) * ((r.choose i : ℕ) : Polynomial F) =
                Polynomial.C (((r.choose i : ℕ) : F) * (-x0) ^ (r - i)) * Polynomial.X ^ i by
                simp only [← map_neg, ← map_pow, ← Polynomial.C_eq_natCast, map_mul]; ring,
              Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hij)]
          · intro hni; exact (hni (Finset.mem_range.mpr (by omega))).elim
        · rw [ite_eq_right hjr]; refine Finset.sum_eq_zero fun i hi => ?_
          have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [show Polynomial.X ^ i * (-Polynomial.C x0) ^ (r - i) * ((r.choose i : ℕ) : Polynomial F) =
              Polynomial.C (((r.choose i : ℕ) : F) * (-x0) ^ (r - i)) * Polynomial.X ^ i by
              simp only [← map_neg, ← map_pow, ← Polynomial.C_eq_natCast, map_mul]; ring,
            Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
      simp_rw [hpow_coeff]; dsimp only [c]; rw [Finset.mul_sum]
      rw [show ∑ r ∈ Finset.range (k + 1),
          y r * ((r.factorial : ℕ) : F)⁻¹ * (if j ≤ r then ((r.choose j : ℕ) : F) * (-x0) ^ (r - j) else 0) =
          ∑ r ∈ (Finset.range (k + 1)).filter (fun r => j ≤ r),
            y r * ((r.factorial : ℕ) : F)⁻¹ * (((r.choose j : ℕ) : F) * (-x0) ^ (r - j)) by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun r _ => by split_ifs <;> ring]
      refine Finset.sum_nbij (fun m => j + m) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_filter, Finset.mem_range]; omega
      · intro m1 _ m2 _ h; dsimp only at h; omega
      · intro r hr; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr
        exact ⟨r - j, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
      · intro m hm
        have hmk : j + m ≤ k := by rw [Finset.mem_range] at hm; omega
        have hch : (((j + m).choose j : ℕ) : F) * ((j.factorial : ℕ) : F) * ((m.factorial : ℕ) : F) =
            (((j + m).factorial : ℕ) : F) := by
          have hnat := Nat.choose_mul_factorial_mul_factorial (show j ≤ j + m by omega)
          simpa [Nat.add_sub_cancel_left, Nat.cast_mul] using congrArg (Nat.cast : ℕ → F) hnat
        have hfj := hfac_ne j hj; have hfm := hfac_ne m (by omega); have hfjm := hfac_ne (j + m) hmk
        rw [Nat.add_sub_cancel_left]
        field_simp [hfj, hfm, hfjm]; linear_combination (-y (j + m) * (-x0) ^ m) * hch
    · intro i _ hij; rw [Polynomial.coeff_X_pow, ite_eq_right (Ne.symm hij), mul_zero]
    · intro hnj; exact (hnj (Finset.mem_range.mpr (by omega))).elim
  · rw [Finset.sum_eq_zero fun i hi => by
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero]]
    symm; refine Finset.sum_eq_zero fun r hr => ?_
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hdeg : ((Polynomial.X - Polynomial.C x0) ^ r).natDegree ≤ r :=
      Polynomial.natDegree_pow_le.trans (by rw [Polynomial.natDegree_X_sub_C, mul_one])
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]

private lemma poly_taylor_recover_coeff5 {F : Type*} [Field F] [CharP F p7000]
    {k : ℕ} (hk : k < p7000) (p : Polynomial F) (hdeg : p.natDegree ≤ k) (j : ℕ) (hj : j ≤ k) :
    Polynomial.C ((j.factorial : ℕ) : F)⁻¹ *
      ∑ m ∈ Finset.range (k + 1 - j),
        (-Polynomial.X) ^ m * Polynomial.C ((m.factorial : ℕ) : F)⁻¹ * (Polynomial.derivative^[j + m] p) =
      Polynomial.C (p.coeff j) := by
  have hfac_ne : ∀ n ≤ k, ((n.factorial : ℕ) : F) ≠ 0 := fun n hn h0 => by
    have := p7000_prime5.dvd_factorial.mp ((CharP.cast_eq_zero_iff F p7000 n.factorial).mp h0); omega
  have hmon : ∀ (d : ℕ) (a : F), d ≤ k →
      Polynomial.C ((j.factorial : ℕ) : F)⁻¹ *
        ∑ m ∈ Finset.range (k + 1 - j),
          (-Polynomial.X) ^ m * Polynomial.C ((m.factorial : ℕ) : F)⁻¹ *
            (Polynomial.derivative^[j + m] (Polynomial.C a * Polynomial.X ^ d)) =
        Polynomial.C (if d = j then a else 0) := by
    intro d a hd
    have hder : ∀ r : ℕ, Polynomial.derivative^[r] (Polynomial.C a * Polynomial.X ^ d) =
        if r ≤ d then Polynomial.C (a * ((d.choose r : ℕ) : F) * ((r.factorial : ℕ) : F)) * Polynomial.X ^ (d - r)
        else 0 := fun r => by
      have hhd := congrFun (Polynomial.factorial_smul_hasseDeriv (R := F) r) (Polynomial.C a * Polynomial.X ^ d)
      rw [← hhd, LinearMap.smul_apply, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.hasseDeriv_monomial, nsmul_eq_mul]
      by_cases hrd : r ≤ d
      · rw [ite_eq_left hrd, ← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_eq_natCast]; simp only [map_mul]; ring
      · rw [ite_eq_right hrd, Nat.choose_eq_zero_of_lt (by omega)]; simp
    simp_rw [hder]
    by_cases hdj : d < j
    · rw [ite_eq_right (by omega : d ≠ j), map_zero]
      rw [Finset.sum_eq_zero fun m _ => by rw [ite_eq_right (by omega), mul_zero], mul_zero]
    · by_cases hdeq : d = j
      · subst hdeq; rw [ite_eq_left rfl, Finset.sum_eq_single 0]
        · simp only [Nat.add_zero, le_refl, ite_true, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one,
            inv_one, map_one, Nat.choose_self, Nat.sub_self, mul_one]
          rw [← map_mul, mul_comm, mul_assoc, mul_inv_cancel₀ (hfac_ne d hd), mul_one]
        · intro m _ hm0; rw [ite_eq_right (by omega), mul_zero]
        · intro h0; exact (h0 (Finset.mem_range.mpr (by omega))).elim
      · have hjlt : j < d := by omega
        rw [ite_eq_right hdeq, map_zero]
        have hsub : ∑ m ∈ Finset.range (k + 1 - j),
            (-Polynomial.X) ^ m * Polynomial.C ((m.factorial : ℕ) : F)⁻¹ *
              (if j + m ≤ d then Polynomial.C (a * ((d.choose (j + m) : ℕ) : F) * (((j + m).factorial : ℕ) : F)) *
                Polynomial.X ^ (d - (j + m)) else 0) =
            ∑ m ∈ Finset.range (d - j + 1),
              Polynomial.C (a * ((d.factorial : ℕ) : F) * (((d - j).factorial : ℕ) : F)⁻¹ *
                (((d - j).choose m : ℕ) : F) * (-1 : F) ^ m) * Polynomial.X ^ (d - j) := by
          rw [← Finset.sum_subset (Finset.range_mono (show d - j + 1 ≤ k + 1 - j by omega))]
          · refine Finset.sum_congr rfl fun m hm => ?_
            have hmd : m ≤ d - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
            rw [ite_eq_left (by omega)]
            have hpowX : (-Polynomial.X : Polynomial F) ^ m * Polynomial.X ^ (d - (j + m)) =
                Polynomial.C ((-1 : F) ^ m) * Polynomial.X ^ (d - j) := by
              rw [show (-Polynomial.X : Polynomial F) = Polynomial.C (-1 : F) * Polynomial.X by simp,
                mul_pow, ← map_pow, mul_assoc, ← pow_add, show m + (d - (j + m)) = d - j by omega]
            have h1F : ((d.choose (j + m) : ℕ) : F) * (((j + m).factorial : ℕ) : F) *
                (((d - (j + m)).factorial : ℕ) : F) = ((d.factorial : ℕ) : F) := by
              simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → F) (Nat.choose_mul_factorial_mul_factorial (show j + m ≤ d by omega))
            have h2F : (((d - j).choose m : ℕ) : F) * ((m.factorial : ℕ) : F) *
                (((d - (j + m)).factorial : ℕ) : F) = (((d - j).factorial : ℕ) : F) := by
              rw [show d - (j + m) = d - j - m by omega]
              simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → F) (Nat.choose_mul_factorial_mul_factorial hmd)
            have hfm := hfac_ne m (by omega); have hfdj := hfac_ne (d - j) (by omega)
            have hfdjm := hfac_ne (d - (j + m)) (by omega)
            have hnum : ((d.choose (j + m) : ℕ) : F) * (((j + m).factorial : ℕ) : F) * (((d - j).factorial : ℕ) : F) =
                ((d.factorial : ℕ) : F) * (((d - j).choose m : ℕ) : F) * ((m.factorial : ℕ) : F) :=
              mul_right_cancel₀ hfdjm (by
                linear_combination (((d - j).factorial : ℕ) : F) * h1F - ((d.factorial : ℕ) : F) * h2F)
            have hfac_id : ((d.choose (j + m) : ℕ) : F) * (((j + m).factorial : ℕ) : F) * ((m.factorial : ℕ) : F)⁻¹ =
                ((d.factorial : ℕ) : F) * (((d - j).factorial : ℕ) : F)⁻¹ * (((d - j).choose m : ℕ) : F) := by
              field_simp [hfm, hfdj]; linear_combination hnum
            calc (-Polynomial.X : Polynomial F) ^ m * Polynomial.C ((m.factorial : ℕ) : F)⁻¹ *
                    (Polynomial.C (a * ((d.choose (j + m) : ℕ) : F) * (((j + m).factorial : ℕ) : F)) *
                      Polynomial.X ^ (d - (j + m)))
                = Polynomial.C (a * (((d.choose (j + m) : ℕ) : F) * (((j + m).factorial : ℕ) : F) *
                    ((m.factorial : ℕ) : F)⁻¹)) * ((-Polynomial.X) ^ m * Polynomial.X ^ (d - (j + m))) := by
                      simp only [map_mul]; ring
              _ = _ := by rw [hfac_id, hpowX]; simp only [map_mul]; ring
          · intro m _ hm; rw [Finset.mem_range] at hm; rw [ite_eq_right (by omega), mul_zero]
        rw [hsub, ← Finset.sum_mul, ← map_sum]
        have hbin0 : ∑ m ∈ Finset.range (d - j + 1),
            a * ((d.factorial : ℕ) : F) * (((d - j).factorial : ℕ) : F)⁻¹ *
              (((d - j).choose m : ℕ) : F) * (-1 : F) ^ m = 0 := by
          have hfact : ∑ m ∈ Finset.range (d - j + 1),
              a * ((d.factorial : ℕ) : F) * (((d - j).factorial : ℕ) : F)⁻¹ *
                (((d - j).choose m : ℕ) : F) * (-1 : F) ^ m =
              (a * ((d.factorial : ℕ) : F) * (((d - j).factorial : ℕ) : F)⁻¹) *
                ∑ m ∈ Finset.range (d - j + 1), (-1 : F) ^ m * (1 : F) ^ (d - j - m) * (((d - j).choose m : ℕ) : F) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by rw [one_pow, mul_one]; ring
          rw [hfact, ← add_pow, show (-1 : F) + 1 = 0 by ring, zero_pow (by omega), mul_zero]
        rw [hbin0, map_zero, zero_mul, mul_zero]
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' (p := p) (Nat.lt_succ_of_le hdeg)]
  have hlin : ∀ r : ℕ, Polynomial.derivative^[r] (∑ d ∈ Finset.range (k + 1), Polynomial.C (p.coeff d) * Polynomial.X ^ d) =
      ∑ d ∈ Finset.range (k + 1), Polynomial.derivative^[r] (Polynomial.C (p.coeff d) * Polynomial.X ^ d) := by
    intro r; induction r with
    | zero => simp
    | succ r ih => rw [Function.iterate_succ_apply', ih, map_sum]; simp_rw [← Function.iterate_succ_apply']
  simp_rw [hlin, Finset.mul_sum]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
  rw [Finset.mul_sum, Finset.sum_congr rfl fun d hd => hmon d (p.coeff d) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)),
    Finset.sum_eq_single j]
  · rw [ite_eq_left rfl]
  · intro d _ hdj; rw [ite_eq_right hdj, map_zero]
  · intro hnj; exact (hnj (Finset.mem_range.mpr (by omega))).elim

private def clearDenom5 {F R σ : Type*} [CommRing F] [CommRing R] [Algebra F R] [Fintype σ]
    (S_pow : R) (num : σ → R) (p : MvPolynomial σ F) : R :=
  ∑ m ∈ p.support, algebraMap F R (p.coeff m) * S_pow ^ (p.totalDegree - m.sum fun _ e => e) *
    ∏ j : σ, num j ^ m j

private lemma map_clearDenom5 {F R K σ : Type*} [CommRing F] [CommRing R] [CommRing K]
    [Algebra F R] [Algebra F K] [Fintype σ] (ψ : R →+* K)
    (hψF : ∀ b : F, ψ (algebraMap F R b) = algebraMap F K b)
    (S_pow : R) (num : σ → R) (pt : σ → K) (hnum : ∀ j, ψ (num j) = ψ S_pow * pt j)
    (p : MvPolynomial σ F) :
    ψ (clearDenom5 S_pow num p) = ψ S_pow ^ p.totalDegree * MvPolynomial.eval₂ (algebraMap F K) pt p := by
  classical
  dsimp only [clearDenom5]; rw [map_sum, MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [map_mul, map_mul, hψF, map_pow, map_prod]
  have hprod : ∏ j : σ, ψ (num j ^ m j) = ψ S_pow ^ (m.sum fun _ e => e) * ∏ j : σ, pt j ^ m j := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => by rw [map_pow, hnum j, mul_pow]
  rw [hprod]
  have hle : (m.sum fun _ e => e) ≤ p.totalDegree := Finset.le_sup (f := fun s : σ →₀ ℕ => s.sum fun _ e => e) hm
  have hpow : ψ S_pow ^ (p.totalDegree - m.sum fun _ e => e) * ψ S_pow ^ (m.sum fun _ e => e) = ψ S_pow ^ p.totalDegree := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  calc algebraMap F K (p.coeff m) * ψ S_pow ^ (p.totalDegree - m.sum fun _ e => e) *
        (ψ S_pow ^ (m.sum fun _ e => e) * ∏ j : σ, pt j ^ m j)
      = algebraMap F K (p.coeff m) *
          (ψ S_pow ^ (p.totalDegree - m.sum fun _ e => e) * ψ S_pow ^ (m.sum fun _ e => e)) *
          ∏ j : σ, pt j ^ m j := by ring
    _ = _ := by rw [hpow]; ring

private lemma finrank_quot_le_of_away_gen5 {F R σ : Type*} [Field F] [CommRing R] [Algebra F R]
    (I : Ideal R) (A : Ideal (MvPolynomial σ F))
    (φ : R →ₐ[F] MvPolynomial σ F) (hker : ∀ r ∈ I, Ideal.Quotient.mk A (φ r) = 0)
    (S_el : R) (N : ℕ) (huS : IsUnit (Ideal.Quotient.mk A (φ S_el)))
    (num : σ → R) (hgen_rel : ∀ j : σ, φ (num j) - φ S_el ^ N * MvPolynomial.X j ∈ A)
    [Module.Finite F (R ⧸ I)] :
    Module.finrank F (MvPolynomial σ F ⧸ A) ≤ Module.finrank F (R ⧸ I) := by
  let B := MvPolynomial σ F ⧸ A
  let π : R →ₐ[F] B := (Ideal.Quotient.mkₐ F A).comp φ
  let πQ : (R ⧸ I) →ₐ[F] B := Ideal.Quotient.liftₐ I π hker
  let S1 : R ⧸ I := Ideal.Quotient.mk I S_el
  let πLoc : Localization.Away S1 →ₐ[F] B :=
    { toRingHom := IsLocalization.Away.lift S1 (g := πQ.toRingHom) (show IsUnit (πQ S1) from huS)
      commutes' := fun b => by
        change IsLocalization.Away.lift S1 (g := πQ.toRingHom) (show IsUnit (πQ S1) from huS)
          (algebraMap (R ⧸ I) _ (algebraMap F (R ⧸ I) b)) = _
        rw [IsLocalization.Away.lift_eq]; exact πQ.commutes b }
  have hπLoc_eq : ∀ x : R ⧸ I, πLoc (algebraMap (R ⧸ I) (Localization.Away S1) x) = πQ x := fun x =>
    IsLocalization.Away.lift_eq (x := S1) (show IsUnit (πQ S1) from huS) x
  have hsurj : Function.Surjective πLoc := by
    intro y; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hgen : ∀ j : σ, Ideal.Quotient.mk A (MvPolynomial.X j) ∈ Set.range πLoc := fun j => by
      let sN : Submonoid.powers S1 := ⟨S1 ^ N, ⟨N, rfl⟩⟩
      refine ⟨IsLocalization.mk' (Localization.Away S1) (Ideal.Quotient.mk I (num j)) sN, ?_⟩
      have hu_pow : IsUnit (Ideal.Quotient.mk A (φ S_el ^ N)) := by rw [map_pow]; exact huS.pow N
      apply hu_pow.mul_left_cancel
      have hspec := congrArg πLoc (IsLocalization.mk'_spec' (Localization.Away S1) (Ideal.Quotient.mk I (num j)) sN)
      rw [map_mul, hπLoc_eq, hπLoc_eq, show πQ (S1 ^ N) = Ideal.Quotient.mk A (φ S_el ^ N) by rw [map_pow, map_pow]; rfl] at hspec
      rw [hspec]; change Ideal.Quotient.mk A (φ (num j)) = Ideal.Quotient.mk A (φ S_el ^ N) * Ideal.Quotient.mk A (MvPolynomial.X j)
      rw [← map_mul, Ideal.Quotient.eq]; exact hgen_rel j
    induction p using MvPolynomial.induction_on with
    | C b => refine ⟨algebraMap F _ b, ?_⟩; rw [AlgHom.commutes]; rfl
    | add a b ha hb => obtain ⟨xa, hxa⟩ := ha; obtain ⟨xb, hxb⟩ := hb; exact ⟨xa + xb, by rw [map_add, map_add, hxa, hxb]⟩
    | mul_X a j ha => obtain ⟨xa, hxa⟩ := ha; obtain ⟨xj, hxj⟩ := hgen j; exact ⟨xa * xj, by rw [map_mul, map_mul, hxa, hxj]⟩
  have hπQ_surj : Function.Surjective πQ := fun y => by
    obtain ⟨z, rfl⟩ := hsurj y; obtain ⟨x, rfl⟩ := localization_away_surjective (F := F) S1 z
    exact ⟨x, (hπLoc_eq x).symm⟩
  exact LinearMap.finrank_le_finrank_of_surjective (f := πQ.toLinearMap) hπQ_surj

private lemma embedL5_C (a : L) :
    embedL5 (MvPolynomial.C a) = MvPolynomial.C (algebraMap L BaseField a) :=
  MvPolynomial.eval₂Hom_C _ _ a
private lemma embedL5_0 : embedL5 (MvPolynomial.X 0) = MvPolynomial.X 0 := MvPolynomial.eval₂Hom_X' _ _ 0
private lemma embedL5_1 : embedL5 (MvPolynomial.X 1) = MvPolynomial.X 1 := MvPolynomial.eval₂Hom_X' _ _ 1
private lemma embedL5_2 : embedL5 (MvPolynomial.X 2) = MvPolynomial.X 2 := MvPolynomial.eval₂Hom_X' _ _ 2
private lemma embedL5_3 : embedL5 (MvPolynomial.X 3) = MvPolynomial.X 3 := MvPolynomial.eval₂Hom_X' _ _ 3
private lemma embedL5_4 : embedL5 (MvPolynomial.X 4) =
    MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X) :=
  MvPolynomial.eval₂Hom_X' _ _ 4

private lemma pderiv3_embedL5 (q : MvPolynomial (Fin 5) L) :
    MvPolynomial.pderiv 3 (embedL5 q) = embedL5 (MvPolynomial.pderiv 3 q) := by
  induction q using MvPolynomial.induction_on with
  | C a => rw [embedL5_C, MvPolynomial.pderiv_C, MvPolynomial.pderiv_C, map_zero]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | mul_X a i ha =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      map_add, map_mul, map_mul, ha]
    congr 1; congr 1
    fin_cases i
    · change MvPolynomial.pderiv 3 (embedL5 (MvPolynomial.X 0)) = embedL5 (MvPolynomial.pderiv 3 (MvPolynomial.X 0))
      rw [embedL5_0, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X]; simp
    · change MvPolynomial.pderiv 3 (embedL5 (MvPolynomial.X 1)) = embedL5 (MvPolynomial.pderiv 3 (MvPolynomial.X 1))
      rw [embedL5_1, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X]; simp
    · change MvPolynomial.pderiv 3 (embedL5 (MvPolynomial.X 2)) = embedL5 (MvPolynomial.pderiv 3 (MvPolynomial.X 2))
      rw [embedL5_2, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X]; simp
    · change MvPolynomial.pderiv 3 (embedL5 (MvPolynomial.X 3)) = embedL5 (MvPolynomial.pderiv 3 (MvPolynomial.X 3))
      rw [embedL5_3, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X]; simp
    · change MvPolynomial.pderiv 3 (embedL5 (MvPolynomial.X 4)) = embedL5 (MvPolynomial.pderiv 3 (MvPolynomial.X 4))
      rw [embedL5_4, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X]; simp

private def embBTOf (E : Type*) [Field E] [Algebra L E] : BaseField →+* FractionRing (Polynomial E) :=
  IsFractionRing.lift
    (g := (algebraMap (Polynomial E) (FractionRing (Polynomial E))).comp (Polynomial.mapRingHom (algebraMap L E)))
    ((IsFractionRing.injective (Polynomial E) (FractionRing (Polynomial E))).comp
      (Polynomial.map_injective _ (RingHom.injective (algebraMap L E))))

private lemma embBTOf_poly (E : Type*) [Field E] [Algebra L E] (p : Polynomial L) :
    embBTOf E (algebraMap (Polynomial L) BaseField p) =
      algebraMap (Polynomial E) (FractionRing (Polynomial E)) (p.map (algebraMap L E)) := by
  dsimp only [embBTOf]
  have h1 := IsFractionRing.lift_algebraMap (K := BaseField)
    (g := (algebraMap (Polynomial E) (FractionRing (Polynomial E))).comp (Polynomial.mapRingHom (algebraMap L E)))
    ((IsFractionRing.injective (Polynomial E) (FractionRing (Polynomial E))).comp
      (Polynomial.map_injective _ (RingHom.injective (algebraMap L E)))) p
  rw [h1, RingHom.comp_apply, Polynomial.coe_mapRingHom]

private def evalPolyE5Of (E : Type*) [Field E] [Algebra L E] (U : Polynomial E) :
    MvPolynomial (Fin 5) L →+* Polynomial E :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap L E))
    ![U, U.derivative, Polynomial.C (2 : E)⁻¹ * U.derivative.derivative,
      Polynomial.C (6 : E)⁻¹ * Polynomial.derivative^[3] U, Polynomial.X]

private lemma evalPolyE5Of_C (E : Type*) [Field E] [Algebra L E] (U : Polynomial E) (a : L) :
    evalPolyE5Of E U (MvPolynomial.C a) = Polynomial.C (algebraMap L E a) :=
  MvPolynomial.eval₂Hom_C _ _ a
private lemma evalPolyE5Of_0 (E : Type*) [Field E] [Algebra L E] (U : Polynomial E) :
    evalPolyE5Of E U (MvPolynomial.X 0) = U := MvPolynomial.eval₂Hom_X' _ _ 0
private lemma evalPolyE5Of_1 (E : Type*) [Field E] [Algebra L E] (U : Polynomial E) :
    evalPolyE5Of E U (MvPolynomial.X 1) = U.derivative := MvPolynomial.eval₂Hom_X' _ _ 1
private lemma evalPolyE5Of_2 (E : Type*) [Field E] [Algebra L E] (U : Polynomial E) :
    evalPolyE5Of E U (MvPolynomial.X 2) = Polynomial.C (2 : E)⁻¹ * U.derivative.derivative :=
  MvPolynomial.eval₂Hom_X' _ _ 2
private lemma evalPolyE5Of_3 (E : Type*) [Field E] [Algebra L E] (U : Polynomial E) :
    evalPolyE5Of E U (MvPolynomial.X 3) = Polynomial.C (6 : E)⁻¹ * Polynomial.derivative^[3] U :=
  MvPolynomial.eval₂Hom_X' _ _ 3
private lemma evalPolyE5Of_4 (E : Type*) [Field E] [Algebra L E] (U : Polynomial E) :
    evalPolyE5Of E U (MvPolynomial.X 4) = Polynomial.X := MvPolynomial.eval₂Hom_X' _ _ 4

private def ptTOf (E : Type*) [Field E] (U : Polynomial E) : Fin 5 → FractionRing (Polynomial E) :=
  ![algebraMap (Polynomial E) (FractionRing (Polynomial E)) U,
    algebraMap (Polynomial E) (FractionRing (Polynomial E)) U.derivative,
    algebraMap (Polynomial E) (FractionRing (Polynomial E)) (Polynomial.C (2 : E)⁻¹ * U.derivative.derivative),
    algebraMap (Polynomial E) (FractionRing (Polynomial E)) (Polynomial.C (6 : E)⁻¹ * Polynomial.derivative^[3] U), 0]

private def evτOf (E : Type*) [Field E] [Algebra L E] (U : Polynomial E) :
    Poly5s →+* FractionRing (Polynomial E) :=
  MvPolynomial.eval₂Hom (embBTOf E) (ptTOf E U)

private lemma evτOf_C (E : Type*) [Field E] [Algebra L E] (U : Polynomial E) (c : BaseField) :
    evτOf E U (MvPolynomial.C c) = embBTOf E c := MvPolynomial.eval₂Hom_C _ _ c

private lemma evτOf_X (E : Type*) [Field E] [Algebra L E] (U : Polynomial E) (i : Fin 5) :
    evτOf E U (MvPolynomial.X i) = ptTOf E U i := MvPolynomial.eval₂Hom_X' _ _ i

private lemma ptTOf_0 (E : Type*) [Field E] (U : Polynomial E) :
    ptTOf E U 0 = algebraMap (Polynomial E) (FractionRing (Polynomial E)) U := rfl

private lemma ptTOf_1 (E : Type*) [Field E] (U : Polynomial E) :
    ptTOf E U 1 = algebraMap (Polynomial E) (FractionRing (Polynomial E)) U.derivative := rfl

private lemma ptTOf_2 (E : Type*) [Field E] (U : Polynomial E) :
    ptTOf E U 2 = algebraMap (Polynomial E) (FractionRing (Polynomial E))
      (Polynomial.C (2 : E)⁻¹ * U.derivative.derivative) := rfl

private lemma ptTOf_3 (E : Type*) [Field E] (U : Polynomial E) :
    ptTOf E U 3 = algebraMap (Polynomial E) (FractionRing (Polynomial E))
      (Polynomial.C (6 : E)⁻¹ * Polynomial.derivative^[3] U) := rfl

private lemma ptTOf_4 (E : Type*) [Field E] (U : Polynomial E) :
    ptTOf E U 4 = 0 := rfl

private lemma evalT_clearedDeriv3_and_num3 {E : Type*} [Field E] [Algebra L E]
    {R : Poly5s} (hRZ : IsZFree5 R) {k : ℕ} (hk4 : 4 ≤ k) (U : Polynomial E) :
    let KT := FractionRing (Polynomial E)
    let ιT := algebraMap (Polynomial E) KT
    let evτ : Poly5s →+* KT := evτOf E U
    evτ R = 0 →
    (∀ j : ℕ, 1 ≤ j →
      evτ (num3 R j) = evτ (sep3 R) ^ (2 * j - 1) * ιT (Polynomial.derivative^[j + 3] U)) ∧
    (∀ r : ℕ, r ≤ k →
      evτ (clearedDeriv3 R k r) = evτ (sep3 R) ^ (2 * (k - 3) - 1) * ιT (Polynomial.derivative^[r] U)) := by
  intro KT ιT evτ hR0
  let embBT : BaseField →+* KT := embBTOf E
  let ptT : Fin 5 → KT := ptTOf E U
  have h2E : (2 : E) ≠ 0 := by
    have h2L : (2 : L) ≠ 0 := by
      rw [show (2 : L) = algebraMap K L 2 by rw [map_ofNat]]
      exact (map_ne_zero_iff (algebraMap K L) (RingHom.injective _)).mpr (by decide)
    rw [show (2 : E) = algebraMap L E 2 by rw [map_ofNat]]
    exact (map_ne_zero_iff (algebraMap L E) (RingHom.injective _)).mpr h2L
  have h6E : (6 : E) ≠ 0 := by
    have h6L : (6 : L) ≠ 0 := by
      rw [show (6 : L) = algebraMap K L 6 by rw [map_ofNat]]
      exact (map_ne_zero_iff (algebraMap K L) (RingHom.injective _)).mpr (by decide)
    rw [show (6 : E) = algebraMap L E 6 by rw [map_ofNat]]
    exact (map_ne_zero_iff (algebraMap L E) (RingHom.injective _)).mpr h6L
  have h2KT : (2 : KT) ≠ 0 := by
    rw [show (2 : KT) = ιT (Polynomial.C (2 : E)) by rw [map_ofNat, map_ofNat]]
    exact (map_ne_zero_iff ιT (IsFractionRing.injective (Polynomial E) KT)).mpr (Polynomial.C_ne_zero.mpr h2E)
  have h6KT : (6 : KT) ≠ 0 := by
    rw [show (6 : KT) = ιT (Polynomial.C (6 : E)) by rw [map_ofNat, map_ofNat]]
    exact (map_ne_zero_iff ιT (IsFractionRing.injective (Polynomial E) KT)).mpr (Polynomial.C_ne_zero.mpr h6E)
  have h2inv_KT : ιT (Polynomial.C (2 : E)⁻¹) = (2 : KT)⁻¹ := by
    apply mul_left_cancel₀ h2KT
    rw [mul_inv_cancel₀ h2KT, show (2 : KT) = ιT (Polynomial.C (2 : E)) by rw [map_ofNat, map_ofNat],
      ← map_mul, ← map_mul, mul_inv_cancel₀ h2E, map_one, map_one]
  have h6inv_KT : ιT (Polynomial.C (6 : E)⁻¹) = (6 : KT)⁻¹ := by
    apply mul_left_cancel₀ h6KT
    rw [mul_inv_cancel₀ h6KT, show (6 : KT) = ιT (Polynomial.C (6 : E)) by rw [map_ofNat, map_ofNat],
      ← map_mul, ← map_mul, mul_inv_cancel₀ h6E, map_one, map_one]
  let δR : Polynomial E → KT := fun p => ιT p.derivative
  have hδR_add : ∀ a b, δR (a + b) = δR a + δR b := fun a b => by simp [δR]
  have hδR_mul : ∀ a b, δR (a * b) = ιT a * δR b + ιT b * δR a := fun a b => by
    simp only [δR, Polynomial.derivative_mul, map_add, map_mul]; ring
  let dT : KT → KT := derivFrac5 δR hδR_add hδR_mul
  have hdT_add : ∀ x y : KT, dT (x + y) = dT x + dT y := derivFrac5_add δR hδR_add hδR_mul
  have hdT_mul : ∀ x y : KT, dT (x * y) = x * dT y + y * dT x := derivFrac5_mul δR hδR_add hδR_mul
  have hdT_zero : dT 0 = 0 := derivFrac5_zero δR hδR_add hδR_mul
  have hdT_pow : ∀ (x : KT) (n : ℕ), dT (x ^ n) = (n : KT) * x ^ (n - 1) * dT x := derivFrac5_pow δR hδR_add hδR_mul
  have hdT_ι : ∀ p : Polynomial E, dT (ιT p) = ιT p.derivative := derivFrac5_algebraMap δR hδR_add hδR_mul
  have hdT_emb : ∀ c : BaseField, dT (embBT c) = embBT (dX c) := by
    intro c; refine Localization.induction_on c fun ⟨a, b⟩ => ?_
    have hb0 : b.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
    have hbB : algebraMap (Polynomial L) BaseField b.1 ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial L) BaseField)).mpr hb0
    have hmk : Localization.mk a b = algebraMap (Polynomial L) BaseField a * (algebraMap (Polynomial L) BaseField b.1)⁻¹ := by
      rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one]; congr 1; apply mul_left_cancel₀ hbB
      rw [mul_inv_cancel₀ hbB, ← map_one (algebraMap (Polynomial L) BaseField)]; exact IsLocalization.mk'_spec' _ _ b
    have hemb_alg : ∀ p : Polynomial L, embBT (algebraMap (Polynomial L) BaseField p) =
        ιT (p.map (algebraMap L E)) := fun p => by
      dsimp only [embBT, embBTOf]; exact IsFractionRing.lift_algebraMap _ p
    have hdT_inv : ∀ x : KT, x ≠ 0 → dT x⁻¹ = -(x * x)⁻¹ * dT x := fun x hx => by
      have h1 := hdT_mul x x⁻¹
      rw [mul_inv_cancel₀ hx, ← map_one ιT, hdT_ι, Polynomial.derivative_one, map_zero] at h1
      apply mul_left_cancel₀ (mul_ne_zero hx hx)
      calc (x * x) * dT x⁻¹ = x * (x * dT x⁻¹) := by ring
        _ = x * (-(x⁻¹ * dT x)) := by congr 1; linear_combination -h1
        _ = -((x * x⁻¹) * dT x) := by ring
        _ = -dT x := by rw [mul_inv_cancel₀ hx, one_mul]
        _ = (x * x) * (-(x * x)⁻¹ * dT x) := by rw [neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hx hx), one_mul]
    rw [Koala7000.StaticDiff.dX_mk, hmk, map_mul, map_inv₀, hdT_mul, hemb_alg, hemb_alg]
    have hneT : ιT (b.1.map (algebraMap L E)) ≠ 0 :=
      (map_ne_zero_iff ιT (IsFractionRing.injective (Polynomial E) KT)).mpr
        ((Polynomial.map_ne_zero_iff (RingHom.injective (algebraMap L E))).mpr hb0)
    rw [hdT_inv _ hneT, hdT_ι, hdT_ι, Polynomial.derivative_map, Polynomial.derivative_map,
      map_div₀, map_sub, map_mul, map_mul, map_pow, hemb_alg, hemb_alg, hemb_alg, hemb_alg]
    field_simp [hneT]; ring
  have hdT_ev : ∀ f : Poly5s, IsZFree5 f →
      dT (evτ f) = evτ (D3 f) + evτ (sep3 f) * ιT (Polynomial.derivative^[4] U) := by
    intro f hfZ
    have hgen : ∀ g : Poly5s, dT (evτ g) = evτ (pderivX5 g) +
        ∑ i : Fin 5, evτ (MvPolynomial.pderiv i g) * dT (ptT i) := by
      intro g; induction g using MvPolynomial.induction_on with
      | C c =>
        simp only [pderivX5_C, MvPolynomial.pderiv_C, map_zero, zero_mul,
          Finset.sum_const_zero, add_zero]
        change dT (evτOf E U (MvPolynomial.C c)) = evτOf E U (MvPolynomial.C (dX c))
        rw [evτOf_C, evτOf_C]; exact hdT_emb c
      | add a b ha hb => rw [map_add, hdT_add, ha, hb, pderivX5_add, map_add]; simp_rw [map_add, add_mul, Finset.sum_add_distrib]; ring
      | mul_X a i ha =>
        rw [map_mul, hdT_mul, ha, pderivX5_mul, pderivX5_X, mul_zero, add_zero, map_mul]
        simp_rw [Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_X, Pi.single_apply, map_add, map_mul, add_mul, Finset.sum_add_distrib]
        have hxi : ∑ j : Fin 5, evτ a * evτ (if i = j then (1 : Poly5s) else 0) * dT (ptT j) = evτ a * dT (ptT i) := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Ne.symm hji]
          · intro h; exact (h (Finset.mem_univ i)).elim
        rw [hxi]
        have hsum_mul : ∑ j : Fin 5, evτ (MvPolynomial.X i) * evτ (MvPolynomial.pderiv j a) * dT (ptT j) =
            evτ (MvPolynomial.X i) * ∑ j : Fin 5, evτ (MvPolynomial.pderiv j a) * dT (ptT j) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hsum_mul, show evτ (MvPolynomial.X i) = ptT i from evτOf_X E U i]; ring
    rw [hgen f, Fin.sum_univ_five, isFree5_pderiv_eq_zero hfZ, map_zero, zero_mul, add_zero]
    have hd0 : dT (ptT 0) = ptT 1 := by
      change dT (ptTOf E U 0) = ptTOf E U 1; rw [ptTOf_0, ptTOf_1]; exact hdT_ι U
    have hd1 : dT (ptT 1) = 2 * ptT 2 := by
      change dT (ptTOf E U 1) = 2 * ptTOf E U 2
      rw [ptTOf_1, ptTOf_2, show dT (algebraMap (Polynomial E) (FractionRing (Polynomial E)) U.derivative) =
        ιT U.derivative.derivative from hdT_ι U.derivative, map_mul, h2inv_KT]
      field_simp [h2KT]; rfl
    have hd2 : dT (ptT 2) = 3 * ptT 3 := by
      change dT (ptTOf E U 2) = 3 * ptTOf E U 3
      rw [ptTOf_2, ptTOf_3, hdT_ι, Polynomial.derivative_C_mul, map_mul, map_mul, h2inv_KT, h6inv_KT]
      change (2 : KT)⁻¹ * ιT (Polynomial.derivative^[3] U) = 3 * ((6 : KT)⁻¹ * ιT (Polynomial.derivative^[3] U))
      field_simp [h2KT, h6KT]; ring
    have hd3 : dT (ptT 3) = (6 : KT)⁻¹ * ιT (Polynomial.derivative^[4] U) := by
      change dT (ptTOf E U 3) = _
      rw [ptTOf_3, hdT_ι, Polynomial.derivative_C_mul, map_mul, h6inv_KT, ← Function.iterate_succ_apply' Polynomial.derivative 3 U]
    rw [hd0, hd1, hd2, hd3]
    have hX1 : ptT 1 = evτ (MvPolynomial.X 1) := (evτOf_X E U 1).symm
    have hX2 : ptT 2 = evτ (MvPolynomial.X 2) := (evτOf_X E U 2).symm
    have hX3 : ptT 3 = evτ (MvPolynomial.X 3) := (evτOf_X E U 3).symm
    have h6inv : evτ (MvPolynomial.C (6 : BaseField)⁻¹) = (6 : KT)⁻¹ := by
      change evτOf E U _ = _; rw [evτOf_C, map_inv₀, map_ofNat]
    simp only [D3, sep3, map_add, map_mul, map_ofNat, h6inv]
    rw [hX1, hX2, hX3]; ring
  have hflow_ev : ∀ f : Poly5s, IsZFree5 f → evτ (flow3 R f) = evτ (sep3 R) * dT (evτ f) := fun f hfZ => by
    have hRder := hdT_ev R hRZ; rw [hR0, hdT_zero] at hRder
    rw [flow3, map_sub, map_mul, map_mul, hdT_ev f hfZ]
    linear_combination evτ (sep3 f) * hRder
  have hnum : ∀ j : ℕ, 1 ≤ j →
      evτ (num3 R j) = evτ (sep3 R) ^ (2 * j - 1) * ιT (Polynomial.derivative^[j + 3] U) := by
    intro j hj; induction j with
    | zero => omega
    | succ j ih =>
      cases j with
      | zero =>
        simp only [Nat.zero_add, Nat.mul_one, show 2 - 1 = 1 by decide, pow_one, num3, B3, map_neg]
        have hRder := hdT_ev R hRZ; rw [hR0, hdT_zero] at hRder; linear_combination hRder
      | succ j =>
        have hprev := ih (Nat.succ_pos j)
        rw [num3, map_sub, map_mul, map_mul, map_mul, hflow_ev _ (isZFree5_num3 hRZ (j + 1)),
          hflow_ev _ (isZFree5_sep3 hRZ), hprev, hdT_mul, hdT_pow, hdT_ι]
        have hembN : evτ (MvPolynomial.C ((2 * (j + 1) - 1 : ℕ) : BaseField)) = ((2 * (j + 1) - 1 : ℕ) : KT) := by
          change evτOf E U _ = _; rw [evτOf_C, map_natCast]
        rw [hembN, show (Polynomial.derivative^[j + 1 + 3] U).derivative = Polynomial.derivative^[j + 1 + 1 + 3] U from
          (Function.iterate_succ_apply' Polynomial.derivative (j + 4) U).symm]
        let m := 2 * (j + 1) - 2
        have hm1 : 2 * (j + 1) - 1 = m + 1 := by omega
        have hm2 : 2 * (j + 1 + 1) - 1 = m + 3 := by omega
        rw [hm1, hm2, Nat.add_sub_cancel]; ring
  refine ⟨hnum, fun r hr => ?_⟩
  match r with
  | 0 =>
    change evτOf E U (sep3 R ^ (2 * (k - 3) - 1) * MvPolynomial.X 0) = _
    rw [map_mul, map_pow, evτOf_X, ptTOf_0, Function.iterate_zero, id_eq]
  | 1 =>
    change evτOf E U (sep3 R ^ (2 * (k - 3) - 1) * MvPolynomial.X 1) = _
    rw [map_mul, map_pow, evτOf_X, ptTOf_1, Function.iterate_one]
  | 2 =>
    simp only [clearedDeriv3, map_mul, map_pow, map_ofNat, show evτ (MvPolynomial.X 2) = ptT 2 from evτOf_X E U 2]
    change evτ (sep3 R) ^ (2 * (k - 3) - 1) * (2 * ptTOf E U 2) =
      evτ (sep3 R) ^ (2 * (k - 3) - 1) * ιT U.derivative.derivative
    rw [ptTOf_2, map_mul, h2inv_KT]; field_simp [h2KT]; rfl
  | 3 =>
    simp only [clearedDeriv3, map_mul, map_pow, map_ofNat, show evτ (MvPolynomial.X 3) = ptT 3 from evτOf_X E U 3]
    change evτ (sep3 R) ^ (2 * (k - 3) - 1) * (6 * ptTOf E U 3) = _
    rw [ptTOf_3, map_mul, h6inv_KT]; field_simp [h6KT]; rfl
  | r + 4 =>
    rw [clearedDeriv3, map_mul, map_pow, hnum (r + 1) (Nat.succ_pos r), ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel (by omega : 2 * (r + 1) - 1 ≤ 2 * (k - 3) - 1), show r + 1 + 3 = r + 4 by omega]

private lemma evτOf_embedL5 {E : Type*} [Field E] [Algebra L E] (U : Polynomial E) (q : MvPolynomial (Fin 5) L) :
    evτOf E U (embedL5 q) =
      algebraMap (Polynomial E) (FractionRing (Polynomial E)) (evalPolyE5Of E U q) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    rw [embedL5_C, evτOf_C, evalPolyE5Of_C]
    change embBTOf E (algebraMap (Polynomial L) BaseField (Polynomial.C a)) = _
    rw [embBTOf_poly, Polynomial.map_C]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | mul_X a i ha =>
    rw [map_mul, map_mul, map_mul, map_mul, ha]; congr 1
    fin_cases i
    · change evτOf E U (embedL5 (MvPolynomial.X 0)) =
        algebraMap (Polynomial E) (FractionRing (Polynomial E)) (evalPolyE5Of E U (MvPolynomial.X 0))
      rw [embedL5_0, evalPolyE5Of_0, evτOf_X, ptTOf_0]
    · change evτOf E U (embedL5 (MvPolynomial.X 1)) =
        algebraMap (Polynomial E) (FractionRing (Polynomial E)) (evalPolyE5Of E U (MvPolynomial.X 1))
      rw [embedL5_1, evalPolyE5Of_1, evτOf_X, ptTOf_1]
    · change evτOf E U (embedL5 (MvPolynomial.X 2)) =
        algebraMap (Polynomial E) (FractionRing (Polynomial E)) (evalPolyE5Of E U (MvPolynomial.X 2))
      rw [embedL5_2, evalPolyE5Of_2, evτOf_X, ptTOf_2]
    · change evτOf E U (embedL5 (MvPolynomial.X 3)) =
        algebraMap (Polynomial E) (FractionRing (Polynomial E)) (evalPolyE5Of E U (MvPolynomial.X 3))
      rw [embedL5_3, evalPolyE5Of_3, evτOf_X, ptTOf_3]
    · change evτOf E U (embedL5 (MvPolynomial.X 4)) =
        algebraMap (Polynomial E) (FractionRing (Polynomial E)) (evalPolyE5Of E U (MvPolynomial.X 4))
      rw [embedL5_4, evalPolyE5Of_4, evτOf_C, embBTOf_poly, Polynomial.map_X]

private lemma evalPolyE5Of_natDegree_lt_p7000 {E : Type*} [Field E] [Algebra L E]
    {k : ℕ} {U : Polynomial E} (hU_deg : U.natDegree ≤ k)
    {F0 : MvPolynomial (Fin 5) L}
    (hFwt : ∀ u ∈ F0.support, u 4 + k * u 0 + (k - 1) * u 1 + (k - 2) * u 2 + (k - 3) * u 3 < p7000) :
    (evalPolyE5Of E U F0).natDegree < p7000 := by
  rw [← F0.support_sum_monomial_coeff, map_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
  change F0.support.sup (fun u => (evalPolyE5Of E U (MvPolynomial.monomial u (F0.coeff u))).natDegree) < p7000
  rw [Finset.sup_lt_iff (show 0 < p7000 by decide)]
  intro u hu; have hu_wt := hFwt u hu
  rw [MvPolynomial.monomial_eq, map_mul, evalPolyE5Of_C,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _), Fin.prod_univ_five]
  simp only [map_mul, map_pow, evalPolyE5Of_0, evalPolyE5Of_1, evalPolyE5Of_2, evalPolyE5Of_3, evalPolyE5Of_4]
  have hd0 : (U ^ u 0).natDegree ≤ k * u 0 :=
    Polynomial.natDegree_pow_le.trans (by rw [mul_comm]; exact Nat.mul_le_mul_right _ hU_deg)
  have hd1 : (U.derivative ^ u 1).natDegree ≤ (k - 1) * u 1 :=
    Polynomial.natDegree_pow_le.trans (by rw [mul_comm]; exact Nat.mul_le_mul_right _ ((Polynomial.natDegree_derivative_le _).trans (by omega)))
  have hd2 : ((Polynomial.C (2 : E)⁻¹ * U.derivative.derivative) ^ u 2).natDegree ≤ (k - 2) * u 2 :=
    Polynomial.natDegree_pow_le.trans (by
      have hdd : (Polynomial.C (2 : E)⁻¹ * U.derivative.derivative).natDegree ≤ k - 2 :=
        (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_derivative_le _).trans
          (Nat.sub_le_sub_right ((Polynomial.natDegree_derivative_le _).trans (Nat.sub_le_sub_right hU_deg 1)) 1))
      rw [mul_comm]; exact Nat.mul_le_mul_right _ hdd)
  have hd3 : ((Polynomial.C (6 : E)⁻¹ * Polynomial.derivative^[3] U) ^ u 3).natDegree ≤ (k - 3) * u 3 :=
    Polynomial.natDegree_pow_le.trans (by
      have hddd : (Polynomial.C (6 : E)⁻¹ * Polynomial.derivative^[3] U).natDegree ≤ k - 3 :=
        (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_derivative_le _).trans
          (Nat.sub_le_sub_right ((Polynomial.natDegree_derivative_le _).trans
            (Nat.sub_le_sub_right ((Polynomial.natDegree_derivative_le _).trans (Nat.sub_le_sub_right hU_deg 1)) 1)) 1))
      rw [mul_comm]; exact Nat.mul_le_mul_right _ hddd)
  have hd4 : (Polynomial.X ^ u 4 : Polynomial E).natDegree ≤ u 4 := Polynomial.natDegree_X_pow_le (u 4)
  calc (Polynomial.C (algebraMap L E (F0.coeff u)) *
          (U ^ u 0 * U.derivative ^ u 1 * (Polynomial.C (2 : E)⁻¹ * U.derivative.derivative) ^ u 2 *
            (Polynomial.C (6 : E)⁻¹ * Polynomial.derivative^[3] U) ^ u 3 * Polynomial.X ^ u 4)).natDegree
      ≤ (U ^ u 0 * U.derivative ^ u 1 * (Polynomial.C (2 : E)⁻¹ * U.derivative.derivative) ^ u 2 *
          (Polynomial.C (6 : E)⁻¹ * Polynomial.derivative^[3] U) ^ u 3 * Polynomial.X ^ u 4).natDegree := Polynomial.natDegree_C_mul_le _ _
    _ ≤ (U ^ u 0 * U.derivative ^ u 1 * (Polynomial.C (2 : E)⁻¹ * U.derivative.derivative) ^ u 2 *
          (Polynomial.C (6 : E)⁻¹ * Polynomial.derivative^[3] U) ^ u 3).natDegree +
          (Polynomial.X ^ u 4 : Polynomial E).natDegree := Polynomial.natDegree_mul_le
    _ ≤ (U ^ u 0 * U.derivative ^ u 1 * (Polynomial.C (2 : E)⁻¹ * U.derivative.derivative) ^ u 2).natDegree +
          ((Polynomial.C (6 : E)⁻¹ * Polynomial.derivative^[3] U) ^ u 3).natDegree +
          (Polynomial.X ^ u 4 : Polynomial E).natDegree := Nat.add_le_add_right Polynomial.natDegree_mul_le _
    _ ≤ (U ^ u 0 * U.derivative ^ u 1).natDegree +
          ((Polynomial.C (2 : E)⁻¹ * U.derivative.derivative) ^ u 2).natDegree +
          ((Polynomial.C (6 : E)⁻¹ * Polynomial.derivative^[3] U) ^ u 3).natDegree +
          (Polynomial.X ^ u 4 : Polynomial E).natDegree := Nat.add_le_add_right (Nat.add_le_add_right Polynomial.natDegree_mul_le _) _
    _ ≤ (U ^ u 0).natDegree + (U.derivative ^ u 1).natDegree +
          ((Polynomial.C (2 : E)⁻¹ * U.derivative.derivative) ^ u 2).natDegree +
          ((Polynomial.C (6 : E)⁻¹ * Polynomial.derivative^[3] U) ^ u 3).natDegree +
          (Polynomial.X ^ u 4 : Polynomial E).natDegree := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right Polynomial.natDegree_mul_le _) _) _
    _ < p7000 := by omega

private lemma ker_evτOf_le_I0 {I0 : Ideal Poly5s} (hI0_prime : I0.IsPrime) [IsDomain (Poly5s ⧸ I0)]
    (hG_I0 : G5 ∈ I0)
    (letE : IntermediateField L (FractionRing (Poly5s ⧸ I0)))
    (UE : Polynomial letE)
    (hev_evalPolyE5 : ∀ q : MvPolynomial (Fin 5) L,
      Polynomial.aeval (mkQuotAlgHom5 (R := BaseField) I0 (MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X)))
        (evalPolyE5Of letE UE q) = mkQuotAlgHom5 (R := BaseField) I0 (embedL5 q)) :
    RingHom.ker (evτOf letE UE) ≤ I0 := by
  classical
  let xB : BaseField := algebraMap (Polynomial L) BaseField Polynomial.X
  let Q0 := Poly5s ⧸ I0
  let K0 := FractionRing Q0
  let mk0 : Poly5s →+* K0 := mkQuotAlgHom5 (R := BaseField) I0
  have hmk0_zero : ∀ f : Poly5s, mk0 f = 0 ↔ f ∈ I0 := fun f => by
    change algebraMap Q0 K0 (Ideal.Quotient.mk I0 f) = 0 ↔ f ∈ I0
    rw [map_eq_zero_iff _ (IsFractionRing.injective Q0 K0), Ideal.Quotient.eq_zero_iff_mem]
  let KT := FractionRing (Polynomial letE)
  let ιT := algebraMap (Polynomial letE) KT
  let evτ : Poly5s →+* KT := evτOf letE UE
  intro f hf
  obtain ⟨hfz, hdG⟩ := forget_G5 f
  have hlow_ker : evτ (lower5 f) = 0 := by
    have hG_ker : evτ G5 = 0 := by dsimp only [G5, evτ]; rw [evτOf_X, ptTOf_4]
    obtain ⟨t, ht⟩ := hdG
    have := congrArg evτ (show lower5 f = f - G5 * t by rw [← ht]; ring)
    rw [map_sub, map_mul, RingHom.mem_ker.mp hf, hG_ker, zero_mul, sub_zero] at this
    exact this
  have hcoeff_frac : ∀ u ∈ (lower5 f).support, ∃ num den : Polynomial L, den ≠ 0 ∧
      algebraMap (Polynomial L) BaseField den * (lower5 f).coeff u = algebraMap (Polynomial L) BaseField num := fun u _ => by
    obtain ⟨⟨num, den, hden⟩, hmk⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial L)) ((lower5 f).coeff u)
    exact ⟨num, den, mem_nonZeroDivisors_iff_ne_zero.mp hden, by rw [← hmk]; exact IsLocalization.mk'_spec' BaseField num ⟨den, hden⟩⟩
  choose num den hden_ne hden_eq using fun u : (lower5 f).support => hcoeff_frac u.1 u.2
  let D : Polynomial L := ∏ u ∈ (lower5 f).support.attach, den u
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u _ => hden_ne u
  let coeffP (u : (lower5 f).support) : Polynomial L := (∏ v ∈ (lower5 f).support.attach.erase u, den v) * num u
  have hcoeffP_eq : ∀ u : (lower5 f).support,
      algebraMap (Polynomial L) BaseField D * (lower5 f).coeff u.1 = algebraMap (Polynomial L) BaseField (coeffP u) := fun u => by
    dsimp only [D, coeffP]
    rw [(Finset.prod_erase_mul _ _ (Finset.mem_attach _ u)).symm, map_mul, mul_assoc, hden_eq u, ← map_mul]
  let f0 : MvPolynomial (Fin 5) L :=
    ∑ u ∈ (lower5 f).support.attach,
      ∑ i ∈ (coeffP u).support, MvPolynomial.monomial (u.1 + Finsupp.single 4 i) ((coeffP u).coeff i)
  have hf0_eq : MvPolynomial.C (algebraMap (Polynomial L) BaseField D) * lower5 f = embedL5 f0 := by
    dsimp only [f0]; rw [map_sum]
    conv_lhs => rw [← (lower5 f).support_sum_monomial_coeff, Finset.mul_sum, ← Finset.sum_attach (lower5 f).support]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_sum, MvPolynomial.C_mul_monomial, hcoeffP_eq u]
    have hpoly_eq : algebraMap (Polynomial L) BaseField (coeffP u) =
        ∑ i ∈ (coeffP u).support, algebraMap L BaseField ((coeffP u).coeff i) * xB ^ i := by
      conv_lhs => rw [(coeffP u).as_sum_support_C_mul_X_pow]
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_mul, map_pow]; rfl
    rw [hpoly_eq, map_sum (MvPolynomial.monomial u.1)]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [MvPolynomial.monomial_eq, map_mul, embedL5_C,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      Fin.prod_univ_five, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply]
    have hu4 : u.1 4 = 0 := hfz u.1 u.2
    simp only [Finsupp.single_apply, Fin.reduceEq, ite_false, ite_true, add_zero, zero_add, hu4,
      embedL5_0, embedL5_1, embedL5_2, embedL5_3, embedL5_4, map_mul, map_pow]
    rw [MvPolynomial.monomial_eq, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      Fin.prod_univ_five, hu4, pow_zero, mul_one, map_mul, map_pow]; ring
  have hev_f0 : ιT (evalPolyE5Of letE UE f0) = 0 := by
    rw [← evτOf_embedL5 UE f0, ← hf0_eq, map_mul, hlow_ker, mul_zero]
  have hPoly_f0 : evalPolyE5Of letE UE f0 = 0 :=
    (map_eq_zero_iff ιT (IsFractionRing.injective (Polynomial letE) KT)).mp hev_f0
  have hmk_f0 : mk0 (MvPolynomial.C (algebraMap (Polynomial L) BaseField D) * lower5 f) = 0 := by
    rw [hf0_eq, ← hev_evalPolyE5 f0, hPoly_f0, map_zero]
  have hDB_ne : algebraMap (Polynomial L) BaseField D ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial L) BaseField)).mpr hD_ne
  have hD_mk_ne : mk0 (MvPolynomial.C (algebraMap (Polynomial L) BaseField D)) ≠ 0 := mt (hmk0_zero _).mp fun h =>
    hI0_prime.ne_top (Ideal.eq_top_of_isUnit_mem I0 h ((isUnit_iff_ne_zero.mpr hDB_ne).map MvPolynomial.C))
  have hlow_I0 : lower5 f ∈ I0 := (hmk0_zero _).mp ((mul_eq_zero.mp (by rwa [map_mul] at hmk_f0)).resolve_left hD_mk_ne)
  have := I0.add_mem (Ideal.mem_of_dvd I0 hdG hG_I0) hlow_I0; rwa [sub_add_cancel] at this

private lemma evτOf_coeffNum3_eq {E : Type*} [Field E] [Algebra L E] [CharP E p7000]
    {k : ℕ} (hkp : k < p7000) {R_ode : Poly5s} (U : Polynomial E) (hU_deg : U.natDegree ≤ k)
    (hevτ_cl : ∀ r ≤ k, evτOf E U (clearedDeriv3 R_ode k r) =
      evτOf E U (sep3 R_ode) ^ (2 * (k - 3) - 1) *
        algebraMap (Polynomial E) (FractionRing (Polynomial E)) (Polynomial.derivative^[r] U))
    (j : ℕ) (hj : j ≤ k) :
    evτOf E U (coeffNum3 R_ode k j) =
      evτOf E U (sep3 R_ode ^ (2 * (k - 3) - 1)) *
        algebraMap (Polynomial E) (FractionRing (Polynomial E)) (Polynomial.C (U.coeff j)) := by
  let xB : BaseField := algebraMap (Polynomial L) BaseField Polynomial.X
  let KT := FractionRing (Polynomial E)
  let ιT := algebraMap (Polynomial E) KT
  let evτ : Poly5s →+* KT := evτOf E U
  dsimp only [coeffNum3]; rw [map_mul, map_sum, map_pow]
  have hfac_emb : ∀ n : ℕ, evτ (MvPolynomial.C ((n.factorial : ℕ) : BaseField)⁻¹) =
      ιT (Polynomial.C ((n.factorial : ℕ) : E)⁻¹) := fun n => by
    dsimp only [evτ]; rw [evτOf_C, map_inv₀, map_natCast,
      show ιT (Polynomial.C ((n.factorial : ℕ) : E)⁻¹) = (ιT.comp Polynomial.C) ((n.factorial : ℕ) : E)⁻¹ from rfl,
      map_inv₀, map_natCast]
  have hx_emb : evτ (MvPolynomial.C (-xB)) = ιT (-Polynomial.X) := by
    dsimp only [evτ, xB]; rw [evτOf_C, map_neg, embBTOf_poly, Polynomial.map_X, map_neg]
  rw [hfac_emb j]
  have hsum : ∑ m ∈ Finset.range (k + 1 - j),
      evτ (MvPolynomial.C ((-xB) ^ m * ((m.factorial : ℕ) : BaseField)⁻¹) * clearedDeriv3 R_ode k (j + m)) =
      evτ (sep3 R_ode) ^ (2 * (k - 3) - 1) *
        ιT (∑ m ∈ Finset.range (k + 1 - j),
          (-Polynomial.X) ^ m * Polynomial.C ((m.factorial : ℕ) : E)⁻¹ * Polynomial.derivative^[j + m] U) := by
    rw [map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm => ?_
    have hterm_rhs : ιT ((-Polynomial.X) ^ m * Polynomial.C ((m.factorial : ℕ) : E)⁻¹ * Polynomial.derivative^[j + m] U) =
        ιT (-Polynomial.X) ^ m * ιT (Polynomial.C ((m.factorial : ℕ) : E)⁻¹) * ιT (Polynomial.derivative^[j + m] U) := by
      rw [map_mul, map_mul, map_pow]
    have hcl_m : evτ (clearedDeriv3 R_ode k (j + m)) =
        evτ (sep3 R_ode) ^ (2 * (k - 3) - 1) * ιT (Polynomial.derivative^[j + m] U) :=
      hevτ_cl (j + m) (by rw [Finset.mem_range] at hm; omega)
    have hlhs_m : evτ (MvPolynomial.C ((-xB) ^ m * ((m.factorial : ℕ) : BaseField)⁻¹) * clearedDeriv3 R_ode k (j + m)) =
        (ιT (-Polynomial.X) ^ m * ιT (Polynomial.C ((m.factorial : ℕ) : E)⁻¹)) *
          (evτ (sep3 R_ode) ^ (2 * (k - 3) - 1) * ιT (Polynomial.derivative^[j + m] U)) := by
      rw [map_mul]
      refine congrArg₂ (· * ·) ?_ hcl_m
      rw [MvPolynomial.C_mul, MvPolynomial.C_pow, map_mul, map_pow]
      exact congrArg₂ (· * ·) (congrArg (· ^ m) hx_emb) (hfac_emb m)
    rw [hlhs_m, hterm_rhs]
    exact mul_left_comm _ _ _
  rw [hsum, mul_left_comm]
  refine congrArg (evτ (sep3 R_ode) ^ (2 * (k - 3) - 1) * ·) ?_
  rw [← map_mul, poly_taylor_recover_coeff5 hkp U hU_deg j hj]

private lemma evτOf_fracLift_surjective {k : ℕ} (hkp : k < p7000)
    {R_ode : Poly5s} {I0 : Ideal Poly5s} [IsDomain (Poly5s ⧸ I0)]
    (c : Fin (k + 1) → FractionRing (Poly5s ⧸ I0))
    (letE : IntermediateField L (FractionRing (Poly5s ⧸ I0)))
    (hE_eq : letE = IntermediateField.adjoin L (Set.range c))
    (cE : Fin (k + 1) → letE) (hcE : ∀ j, (cE j : FractionRing (Poly5s ⧸ I0)) = c j)
    (UE : Polynomial letE) (hUE_def : UE = ∑ j : Fin (k + 1), Polynomial.C (cE j) * Polynomial.X ^ (j : ℕ))
    (hUE_deg : UE.natDegree ≤ k)
    (hevτ_S_ne : evτOf letE UE (sep3 R_ode) ≠ 0)
    (hevτ_cl : ∀ r ≤ k, evτOf letE UE (clearedDeriv3 R_ode k r) =
      evτOf letE UE (sep3 R_ode) ^ (2 * (k - 3) - 1) *
        algebraMap (Polynomial letE) (FractionRing (Polynomial letE)) (Polynomial.derivative^[r] UE))
    [(RingHom.ker (evτOf letE UE)).IsPrime]
    [IsDomain (Poly5s ⧸ RingHom.ker (evτOf letE UE))] :
    Function.Surjective (fracLiftQuot5 (RingHom.ker (evτOf letE UE)) (evτOf letE UE)
      (fun _ hf => RingHom.mem_ker.mp hf) (fun _ hf => RingHom.mem_ker.mpr hf)) := by
  have : CharP L p7000 := charP_of_injective_algebraMap (algebraMap K L).injective p7000
  have : CharP letE p7000 := charP_of_injective_algebraMap (algebraMap L letE).injective p7000
  let Pτ := RingHom.ker (evτOf letE UE)
  let xB : BaseField := algebraMap (Polynomial L) BaseField Polynomial.X
  let KT := FractionRing (Polynomial letE)
  let ιT := algebraMap (Polynomial letE) KT
  let evτ : Poly5s →+* KT := evτOf letE UE
  let Qτ := Poly5s ⧸ Pτ
  let Kτ := FractionRing Qτ
  have hPτ_mem : ∀ x, x ∈ Pτ → evτ x = 0 := fun _ hf => RingHom.mem_ker.mp hf
  have hPτ_ker : ∀ x, evτ x = 0 → x ∈ Pτ := fun _ hf => RingHom.mem_ker.mpr hf
  let evτK : Kτ →+* KT := fracLiftQuot5 Pτ evτ hPτ_mem hPτ_ker
  let Rng : Subfield KT := evτK.fieldRange
  have hmk_mem : ∀ f : Poly5s, evτ f ∈ Rng := fun f =>
    RingHom.mem_fieldRange.mpr ⟨algebraMap Qτ Kτ (Ideal.Quotient.mk Pτ f), fracLiftQuot5_mk Pτ evτ hPτ_mem hPτ_ker f⟩
  have hT_mem : ιT Polynomial.X ∈ Rng := by
    rw [show ιT Polynomial.X = evτ (MvPolynomial.C xB) by
      dsimp only [evτ, xB]; rw [evτOf_C, embBTOf_poly, Polynomial.map_X]]
    exact hmk_mem _
  have hL_ev : ∀ a : L, evτ (MvPolynomial.C (algebraMap L BaseField a)) = ιT (Polynomial.C (algebraMap L letE a)) := fun a => by
    dsimp only [evτ]; rw [evτOf_C, IsScalarTower.algebraMap_apply L (Polynomial L) BaseField,
      Polynomial.algebraMap_eq, embBTOf_poly, Polynomial.map_C]
  have hL_mem : ∀ a : L, ιT (Polynomial.C (algebraMap L letE a)) ∈ Rng := fun a => by rw [← hL_ev a]; exact hmk_mem _
  have hc_mem : ∀ j : Fin (k + 1), ιT (Polynomial.C (cE j)) ∈ Rng := fun j => by
    let num := coeffNum3 R_ode k j.1
    let den := sep3 R_ode ^ (2 * (k - 3) - 1)
    have hden_ev_ne : evτ den ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ hevτ_S_ne
    have hnum_ev : evτ num = evτ den * ιT (Polynomial.C (UE.coeff j.1)) :=
      evτOf_coeffNum3_eq hkp UE hUE_deg hevτ_cl j.1 (Nat.lt_succ_iff.mp j.2)
    have hUE_coeff : UE.coeff j.1 = cE j := by
      rw [hUE_def, ← Polynomial.lcoeff_apply, map_sum]; simp_rw [Polynomial.lcoeff_apply]
      rw [Finset.sum_eq_single j]
      · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
      · intro l _ hlj; rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right fun h => hlj (Fin.ext h.symm)]
      · intro h; exact (h (Finset.mem_univ j)).elim
    have heq_c : evτ num * (evτ den)⁻¹ = ιT (Polynomial.C (cE j)) := by
      rw [hnum_ev, hUE_coeff]
      exact (mul_right_comm (evτ den) (ιT (Polynomial.C (cE j))) (evτ den)⁻¹).trans
        ((congrArg (· * ιT (Polynomial.C (cE j))) (mul_inv_cancel₀ hden_ev_ne)).trans
          (one_mul _))
    rw [← heq_c]; exact Rng.mul_mem (hmk_mem num) (Rng.inv_mem (hmk_mem den))
  let ιC : letE →+* KT := ιT.comp Polynomial.C
  have hEsub_all : ∀ e : letE, ιC e ∈ Rng := by
    let S1 : Subfield letE := Rng.comap ιC
    let S0 : IntermediateField L (FractionRing (Poly5s ⧸ I0)) :=
      { S1.map letE.val.toRingHom with
        algebraMap_mem' := fun a => ⟨algebraMap L letE a, hL_mem a, AlgHom.commutes letE.val a⟩ }
    have hle : letE ≤ S0 := by
      rw [hE_eq]; exact IntermediateField.adjoin_le_iff.mpr (by
        rintro _ ⟨j, rfl⟩; exact ⟨cE j, hc_mem j, hcE j⟩)
    intro e
    obtain ⟨e', he'S1, he'_eq⟩ := hle e.2
    exact (Subtype.ext he'_eq : e' = e) ▸ he'S1
  have hpoly_mem : ∀ p : Polynomial letE, ιT p ∈ Rng := fun p => by
    induction p using Polynomial.induction_on' with
    | add a b ha hb => rw [ιT.map_add]; exact Rng.add_mem ha hb
    | monomial n a => rw [← Polynomial.C_mul_X_pow_eq_monomial, ιT.map_mul, ιT.map_pow]; exact Rng.mul_mem (hEsub_all a) (Rng.pow_mem hT_mem n)
  intro z; refine Localization.induction_on z fun ⟨a, b⟩ => ?_
  have hb_ne : ιT b.1 ≠ 0 := (map_ne_zero_iff ιT (IsFractionRing.injective (Polynomial letE) KT)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp b.2)
  have hmk : Localization.mk a b = ιT a * (ιT b.1)⁻¹ := by
    rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one]; congr 1; apply mul_left_cancel₀ hb_ne
    rw [mul_inv_cancel₀ hb_ne, ← map_one ιT]; exact IsLocalization.mk'_spec' KT (1 : Polynomial letE) b
  rw [hmk]; exact Rng.mul_mem (hpoly_mem a) (Rng.inv_mem (hpoly_mem b.1))

private lemma faithfulSMul_of_injective_algebraMap (R A : Type*) [CommRing R] [Ring A] [Algebra R A]
    (hinj : Function.Injective (algebraMap R A)) : FaithfulSMul R A :=
  ⟨fun {a b} hab => hinj (by
    have h1 := hab 1
    rw [Algebra.smul_def, Algebra.smul_def, mul_one, mul_one] at h1
    exact h1)⟩

private lemma trdeg_fractionRing_polynomial_over_L (E : Type) [Field E] [Algebra L E] :
    Algebra.trdeg L (FractionRing (Polynomial E)) = Algebra.trdeg L E + 1 := by
  have : FaithfulSMul L E := faithfulSMul_of_injective_algebraMap L E (algebraMap L E).injective
  have : FaithfulSMul E (FractionRing (Polynomial E)) :=
    faithfulSMul_of_injective_algebraMap E (FractionRing (Polynomial E))
      (algebraMap E (FractionRing (Polynomial E))).injective
  have h1 := trdeg_add_eq (A := FractionRing (Polynomial E)) L E
  rw [trdeg_fractionRing_polynomial5 E] at h1
  exact h1.symm

set_option maxHeartbeats 2000000 in
/-- Step 3 helper for `invariant_trajectory_char_p_A4`: proves `xK` is transcendental over `Esub`
via `TrueWeightLT5`, `Pτ ≤ I0`, and `trdeg_add_eq`. -/
private lemma transcendental_xK_of_invariant_flow3
    {k r : ℕ} (hk4 : 4 ≤ k) (hkp : k < p7000)
    {R S' R_ode : Poly5s} (hOdeZ : IsZFree5 R_ode)
    (hwtR : TrueWeightLT5 R k p7000) (hwtS' : TrueWeightLT5 S' k p7000) (hwtOde : TrueWeightLT5 R_ode k p7000)
    {I0 : Ideal Poly5s} (hI0_prime : I0.IsPrime)
    (hCI_le : staticCI5 R S' ≤ I0) (hOde_in : R_ode ∈ I0) (hS_not : sep3 R_ode ∉ I0)
    (hr12 : r = 1 ∨ r = 2) (hI0_dim : (MvPolynomial.affineHilbertPolynomial I0).natDegree = r)
    (hCI_dim2 : ∀ A' ∈ (staticCI5 R S').minimalPrimes, (MvPolynomial.affineHilbertPolynomial A').natDegree ≤ 2)
    (hcase1 : r = 1 → ∀ A' ∈ (staticCI5 R S').minimalPrimes, A' ≤ I0 → R_ode ∉ A' ∨ num3 R_ode (k - 2) ∉ A')
    [IsDomain (Poly5s ⧸ I0)]
    (c : Fin (k + 1) → FractionRing (Poly5s ⧸ I0))
    (letE : IntermediateField L (FractionRing (Poly5s ⧸ I0)))
    (hE_eq : letE = IntermediateField.adjoin L (Set.range c))
    (cE : Fin (k + 1) → letE)
    (hcE : ∀ j, (cE j : FractionRing (Poly5s ⧸ I0)) = c j)
    (UE : Polynomial letE)
    (hUE_def : UE = ∑ j : Fin (k + 1), Polynomial.C (cE j) * Polynomial.X ^ (j : ℕ))
    (hUE_deg : UE.natDegree ≤ k)
    (hUE_eval_xK : Polynomial.aeval (mkQuotAlgHom5 (R := BaseField) I0 (MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X))) UE =
      mkQuotAlgHom5 (R := BaseField) I0 (MvPolynomial.X 0))
    (hUE_der_xK : Polynomial.aeval (mkQuotAlgHom5 (R := BaseField) I0 (MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X))) UE.derivative =
      mkQuotAlgHom5 (R := BaseField) I0 (MvPolynomial.X 1))
    (hUE_der2_xK : Polynomial.aeval (mkQuotAlgHom5 (R := BaseField) I0 (MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X)))
      (Polynomial.C (2 : letE)⁻¹ * UE.derivative.derivative) =
      mkQuotAlgHom5 (R := BaseField) I0 (MvPolynomial.X 2))
    (hUE_der3_xK : Polynomial.aeval (mkQuotAlgHom5 (R := BaseField) I0 (MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X)))
      (Polynomial.C (6 : letE)⁻¹ * Polynomial.derivative^[3] UE) =
      mkQuotAlgHom5 (R := BaseField) I0 (MvPolynomial.X 3))
    (hm_der0_of_alg : IsAlgebraic letE (mkQuotAlgHom5 (R := BaseField) I0 (MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X))) →
      (minpoly letE (mkQuotAlgHom5 (R := BaseField) I0 (MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X)))).derivative = 0) :
    Transcendental letE (mkQuotAlgHom5 (R := BaseField) I0 (MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X))) := by
  classical
  let xB : BaseField := algebraMap (Polynomial L) BaseField Polynomial.X
  let Q0 := Poly5s ⧸ I0
  let K0 := FractionRing Q0
  let mk0 : Poly5s →+* K0 := mkQuotAlgHom5 (R := BaseField) I0
  have hmk0_eq : ∀ f : Poly5s, mk0 f = algebraMap Q0 K0 (Ideal.Quotient.mk I0 f) := fun _ => rfl
  have hmk0_zero : ∀ f : Poly5s, mk0 f = 0 ↔ f ∈ I0 := fun f => by
    rw [hmk0_eq, map_eq_zero_iff _ (IsFractionRing.injective Q0 K0), Ideal.Quotient.eq_zero_iff_mem]
  have hS0 : mk0 (sep3 R_ode) ≠ 0 := mt (hmk0_zero _).mp hS_not
  let xK : K0 := mk0 (MvPolynomial.C xB)
  intro halg
  let m : Polynomial letE := minpoly letE xK
  have hm_mon : m.Monic := minpoly.monic halg.isIntegral
  have hm_pos : 0 < m.natDegree := minpoly.natDegree_pos halg.isIntegral
  have hm_der0 : m.derivative = 0 := hm_der0_of_alg halg
  have hcharL : CharP L p7000 := charP_of_injective_algebraMap (algebraMap K L).injective p7000
  have hcharE : CharP letE p7000 := charP_of_injective_algebraMap (algebraMap L letE).injective p7000
  have hm_ge_p : p7000 ≤ m.natDegree := by
    have hc := congrArg (fun q : Polynomial letE => q.coeff (m.natDegree - 1)) hm_der0
    rw [Polynomial.coeff_zero, Polynomial.coeff_derivative, Nat.sub_add_cancel hm_pos,
      show m.coeff m.natDegree = 1 from hm_mon.leadingCoeff, one_mul,
      ← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hm_pos] at hc
    exact Nat.le_of_dvd hm_pos ((CharP.cast_eq_zero_iff letE p7000 m.natDegree).mp hc)
  have hev_evalPolyE5 : ∀ q : MvPolynomial (Fin 5) L, Polynomial.aeval xK (evalPolyE5Of letE UE q) = mk0 (embedL5 q) := by
    intro q; induction q using MvPolynomial.induction_on with
    | C a => rw [evalPolyE5Of_C, embedL5_C, Polynomial.aeval_C, hmk0_eq]; rfl
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | mul_X a i ha =>
      rw [map_mul, map_mul, map_mul, map_mul, ha]; congr 1
      fin_cases i
      · change Polynomial.aeval xK (evalPolyE5Of letE UE (MvPolynomial.X 0)) = mk0 (embedL5 (MvPolynomial.X 0))
        rw [evalPolyE5Of_0, embedL5_0]; exact hUE_eval_xK
      · change Polynomial.aeval xK (evalPolyE5Of letE UE (MvPolynomial.X 1)) = mk0 (embedL5 (MvPolynomial.X 1))
        rw [evalPolyE5Of_1, embedL5_1]; exact hUE_der_xK
      · change Polynomial.aeval xK (evalPolyE5Of letE UE (MvPolynomial.X 2)) = mk0 (embedL5 (MvPolynomial.X 2))
        rw [evalPolyE5Of_2, embedL5_2]; exact hUE_der2_xK
      · change Polynomial.aeval xK (evalPolyE5Of letE UE (MvPolynomial.X 3)) = mk0 (embedL5 (MvPolynomial.X 3))
        rw [evalPolyE5Of_3, embedL5_3]; exact hUE_der3_xK
      · change Polynomial.aeval xK (evalPolyE5Of letE UE (MvPolynomial.X 4)) = mk0 (embedL5 (MvPolynomial.X 4))
        rw [evalPolyE5Of_4, embedL5_4, Polynomial.aeval_X]
  have hvanish_wt : ∀ (F0 : MvPolynomial (Fin 5) L) (cF : BaseField), cF ≠ 0 →
      MvPolynomial.C cF * embedL5 F0 ∈ I0 →
      (∀ u ∈ F0.support, u 4 + k * u 0 + (k - 1) * u 1 + (k - 2) * u 2 + (k - 3) * u 3 < p7000) →
      evalPolyE5Of letE UE F0 = 0 := fun F0 cF hcF hFI0 hFwt => by
    have hdeg_lt := evalPolyE5Of_natDegree_lt_p7000 hUE_deg hFwt
    have hax : Polynomial.aeval xK (evalPolyE5Of letE UE F0) = 0 := by
      rw [hev_evalPolyE5 F0]
      have h0 := (hmk0_zero _).mpr hFI0; rw [map_mul] at h0
      have hc_ne : mk0 (MvPolynomial.C cF) ≠ 0 := mt (hmk0_zero _).mp fun h =>
        hI0_prime.ne_top (Ideal.eq_top_of_isUnit_mem I0 h ((isUnit_iff_ne_zero.mpr hcF).map MvPolynomial.C))
      exact (mul_eq_zero.mp h0).resolve_left hc_ne
    by_contra hne
    have hle : m.natDegree ≤ (evalPolyE5Of letE UE F0).natDegree :=
      Polynomial.natDegree_le_of_dvd (minpoly.dvd letE xK hax) hne
    omega
  obtain ⟨R0, cR, hcR_ne, hR_eq, hR0_wt⟩ := hwtR
  obtain ⟨S0', cS', hcS'_ne, hS'_eq, hS0'_wt⟩ := hwtS'
  obtain ⟨Ode0, cOde, hcOde_ne, hOde_eq, hOde0_wt⟩ := hwtOde
  have hΦR_zero : evalPolyE5Of letE UE R0 = 0 := hvanish_wt R0 cR hcR_ne (hR_eq ▸ hCI_le (Ideal.subset_span (Set.mem_insert _ _))) hR0_wt
  have hΦS'_zero : evalPolyE5Of letE UE S0' = 0 := hvanish_wt S0' cS' hcS'_ne (hS'_eq ▸ hCI_le (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))) hS0'_wt
  have hΦOde_zero : evalPolyE5Of letE UE Ode0 = 0 := hvanish_wt Ode0 cOde hcOde_ne (hOde_eq ▸ hOde_in) hOde0_wt
  let KT := FractionRing (Polynomial letE)
  let ιT := algebraMap (Polynomial letE) KT
  let evτ : Poly5s →+* KT := evτOf letE UE
  have hevτ_R : evτ R = 0 := by rw [hR_eq, map_mul, evτOf_embedL5 UE R0, hΦR_zero, map_zero, mul_zero]
  have hevτ_S' : evτ S' = 0 := by rw [hS'_eq, map_mul, evτOf_embedL5 UE S0', hΦS'_zero, map_zero, mul_zero]
  have hevτ_Ode : evτ R_ode = 0 := by rw [hOde_eq, map_mul, evτOf_embedL5 UE Ode0, hΦOde_zero, map_zero, mul_zero]
  have hevτ_S_ne : evτ (sep3 R_ode) ≠ 0 := by
    intro h0
    have hsep_eq : sep3 R_ode = MvPolynomial.C ((6 : BaseField)⁻¹ * cOde) * embedL5 (MvPolynomial.pderiv 3 Ode0) := by
      rw [hOde_eq, sep3, Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPolynomial.pderiv_C, mul_zero, add_zero,
        pderiv3_embedL5 Ode0, map_mul]; ring
    have h0' : embBTOf letE ((6 : BaseField)⁻¹ * cOde) * ιT (evalPolyE5Of letE UE (MvPolynomial.pderiv 3 Ode0)) = 0 := by
      rw [← evτOf_C letE UE, ← evτOf_embedL5 UE, ← map_mul, ← hsep_eq]; exact h0
    have hc6 : embBTOf letE ((6 : BaseField)⁻¹ * cOde) ≠ 0 :=
      (map_ne_zero_iff (embBTOf letE) (RingHom.injective (embBTOf letE))).mpr (mul_ne_zero (inv_ne_zero six_ne_zero_baseField) hcOde_ne)
    have hΨ0 : evalPolyE5Of letE UE (MvPolynomial.pderiv 3 Ode0) = 0 :=
      (map_eq_zero_iff ιT (IsFractionRing.injective (Polynomial letE) KT)).mp ((mul_eq_zero.mp h0').resolve_left hc6)
    exact hS0 (by rw [hsep_eq, map_mul, ← hev_evalPolyE5, hΨ0, map_zero, mul_zero])
  obtain ⟨hevτ_num, hevτ_cl⟩ := evalT_clearedDeriv3_and_num3 hOdeZ hk4 UE hevτ_Ode
  let Pτ : Ideal Poly5s := RingHom.ker evτ
  have hPτ_prime : Pτ.IsPrime := RingHom.ker_isPrime evτ
  have hG_I0 : G5 ∈ I0 := hCI_le (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
  have hCI_le_Pτ : staticCI5 R S' ≤ Pτ := by
    rw [staticCI5, Ideal.span_le]
    rintro _ (rfl | rfl | rfl)
    · exact RingHom.mem_ker.mpr hevτ_R
    · exact RingHom.mem_ker.mpr hevτ_S'
    · exact RingHom.mem_ker.mpr (by dsimp only [G5, evτ]; rw [evτOf_X, ptTOf_4])
  have hPτ_le_I0 : Pτ ≤ I0 := ker_evτOf_le_I0 hI0_prime hG_I0 letE UE hev_evalPolyE5
  have hBk2_Pτ : num3 R_ode (k - 2) ∈ Pτ := by
    have h1 := hevτ_num (k - 2) (by omega)
    rw [show k - 2 + 3 = k + 1 by omega,
      Polynomial.iterate_derivative_eq_zero (lt_of_le_of_lt hUE_deg (Nat.lt_succ_self k)),
      map_zero, mul_zero] at h1
    exact h1
  have hPτ_dim_le : (MvPolynomial.affineHilbertPolynomial Pτ).natDegree ≤ r := by
    obtain ⟨A', hA'min, hA'le⟩ := Ideal.exists_minimalPrimes_le hCI_le_Pτ
    have hA'dim := hCI_dim2 A' hA'min
    rcases hr12 with rfl | rfl
    · rcases hcase1 rfl A' hA'min (hA'le.trans hPτ_le_I0) with hnotR | hnot
      · have hR_Pτ : R_ode ∈ Pτ := RingHom.mem_ker.mpr hevτ_Ode
        have hdrop := (MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
          hA'min.isPrime hnotR (b := R_ode.totalDegree) le_rfl).1
        exact (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le
          (sup_le hA'le ((Ideal.span_singleton_le_iff_mem _).mpr hR_Pτ))).trans (by omega)
      · have hdrop := (MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
          hA'min.isPrime hnot (b := (num3 R_ode (k - 2)).totalDegree) le_rfl).1
        exact (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le
          (sup_le hA'le ((Ideal.span_singleton_le_iff_mem _).mpr hBk2_Pτ))).trans (by omega)
    · exact (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hA'le).trans hA'dim
  let Qτ := Poly5s ⧸ Pτ
  have : IsDomain Qτ := Ideal.Quotient.isDomain Pτ
  let Kτ := FractionRing Qτ
  have hPτ_mem : ∀ x, x ∈ Pτ → evτ x = 0 := fun _ hf => RingHom.mem_ker.mp hf
  have hPτ_ker : ∀ x, evτ x = 0 → x ∈ Pτ := fun _ hf => RingHom.mem_ker.mpr hf
  have hL_ev : ∀ a : L, evτ (MvPolynomial.C (algebraMap L BaseField a)) = ιT (Polynomial.C (algebraMap L letE a)) := fun a => by
    dsimp only [evτ]; rw [evτOf_C, IsScalarTower.algebraMap_apply L (Polynomial L) BaseField,
      Polynomial.algebraMap_eq, embBTOf_poly, Polynomial.map_C]
  have : Pτ.IsPrime := hPτ_prime
  have hevτK_surj := evτOf_fracLift_surjective hkp c letE hE_eq cE hcE UE hUE_def hUE_deg hevτ_S_ne hevτ_cl
  have hK0_eq : Algebra.trdeg L K0 = ((1 + r : ℕ) : Cardinal) := by
    have : FaithfulSMul L BaseField := faithfulSMul_of_injective_algebraMap L BaseField (algebraMap L BaseField).injective
    have : FaithfulSMul BaseField K0 := faithfulSMul_of_injective_algebraMap BaseField K0 (algebraMap BaseField K0).injective
    have h1 := trdeg_add_eq (A := K0) L BaseField
    rw [trdeg_fractionRing_polynomial5 L, trdeg_fractionRing_quotient5 hI0_prime, hI0_dim] at h1
    rw [← h1]; push_cast; rfl
  have hK0_alg_Esub : Algebra.IsAlgebraic letE K0 := by
    have hL_mk0 : ∀ a : L, mk0 (MvPolynomial.C (algebraMap (Polynomial L) BaseField (Polynomial.C a))) =
        algebraMap letE K0 (algebraMap L letE a) := fun a => by
      rw [← IsScalarTower.algebraMap_apply L letE K0, hmk0_eq, IsScalarTower.algebraMap_apply L Q0 K0]; rfl
    have hgens : ∀ f : Poly5s, IsAlgebraic letE (mk0 f) := isAlgebraic_poly5_of_gens letE mk0 hL_mk0 halg
      (hUE_eval_xK ▸ isAlgebraic_aeval5 halg UE)
      (hUE_der_xK ▸ isAlgebraic_aeval5 halg UE.derivative)
      (hUE_der2_xK ▸ isAlgebraic_aeval5 halg (Polynomial.C (2 : letE)⁻¹ * UE.derivative.derivative))
      (hUE_der3_xK ▸ isAlgebraic_aeval5 halg (Polynomial.C (6 : letE)⁻¹ * Polynomial.derivative^[3] UE))
      (by rw [(hmk0_zero _).mpr hG_I0]; exact isAlgebraic_zero)
    refine ⟨fun z => ?_⟩
    refine Localization.induction_on z fun ⟨a, b⟩ => ?_
    obtain ⟨fa, rfl⟩ := Ideal.Quotient.mk_surjective a; obtain ⟨fb, hfb⟩ := Ideal.Quotient.mk_surjective b.1
    rw [fracQuot5_localization_mk I0 (Ideal.Quotient.mk I0 fa) b, ← hfb]; exact (hgens fa).mul (hgens fb).inv
  have hEsub_trdeg : Algebra.trdeg L letE = ((1 + r : ℕ) : Cardinal) := by
    have : FaithfulSMul L letE := faithfulSMul_of_injective_algebraMap L letE (algebraMap L letE).injective
    have : FaithfulSMul letE K0 := faithfulSMul_of_injective_algebraMap letE K0 (algebraMap letE K0).injective
    have h1 := trdeg_add_eq (A := K0) L letE
    have h0 : Algebra.trdeg letE K0 = 0 := trdeg_eq_zero
    rw [h0, add_zero] at h1; rw [h1, hK0_eq]
  have hKT_trdeg : Algebra.trdeg L KT = ((2 + r : ℕ) : Cardinal) := by
    change Algebra.trdeg L (FractionRing (Polynomial letE)) = _
    rw [trdeg_fractionRing_polynomial_over_L letE, hEsub_trdeg]
    push_cast; ring
  have heq_tr : Algebra.trdeg L Kτ = Algebra.trdeg L KT :=
    trdeg_eq_of_fracLiftQuot5 Pτ evτ hPτ_mem hPτ_ker hevτK_surj fun a => by
      rw [hL_ev a, IsScalarTower.algebraMap_apply L letE KT, IsScalarTower.algebraMap_apply letE (Polynomial letE) KT, Polynomial.algebraMap_eq]
  have hKτ_le : Algebra.trdeg L Kτ ≤ ((1 + r : ℕ) : Cardinal) := by
    have : FaithfulSMul L BaseField := faithfulSMul_of_injective_algebraMap L BaseField (algebraMap L BaseField).injective
    have : FaithfulSMul BaseField Kτ := faithfulSMul_of_injective_algebraMap BaseField Kτ (algebraMap BaseField Kτ).injective
    have h1 := trdeg_add_eq (A := Kτ) L BaseField
    rw [trdeg_fractionRing_polynomial5 L, trdeg_fractionRing_quotient5 hPτ_prime] at h1
    rw [← h1]; calc (1 : Cardinal) + ((MvPolynomial.affineHilbertPolynomial Pτ).natDegree : Cardinal)
        ≤ 1 + (r : Cardinal) := add_le_add le_rfl (Nat.cast_le.mpr hPτ_dim_le)
      _ = ((1 + r : ℕ) : Cardinal) := by push_cast; rfl
  rw [heq_tr, hKT_trdeg] at hKτ_le
  have hnat : 2 + r ≤ 1 + r := Nat.cast_le.mp hKτ_le; omega

set_option maxHeartbeats 2000000 in
/-- **Order-3 Differential-Invariant Trajectory Theorem (`invariant_trajectory_char_p_A4`):**
Complete intersection `A^4` lift of `StaticSurface7000.invariant_trajectory_char_p`:
for any `flow3 R_ode`-invariant prime `I0` of dimension `r ∈ {1, 2}` containing `staticCI5 R S'`
and `R_ode` and `num3 R_ode (k - 2)` with `sep3 R_ode ∉ I0` and `TrueWeightLT5` for `R, S', R_ode`,
using `Pτ ≤ I0` to eliminate cross-component collisions automatically! -/
theorem invariant_trajectory_char_p_A4 {h_cap T : ℕ} {u del} (M : P1.ModelAt h_cap u del)
    {Γ : Finset K} (F : P1.FamilyAt T M Γ)
    (hkp : b7000 + M.overhead.toNat < p7000)
    {R S' R_ode : Poly5s} (hRZ : IsZFree5 R) (hS'Z : IsZFree5 S') (hOdeZ : IsZFree5 R_ode)
    (hwtR : TrueWeightLT5 R (b7000 + M.overhead.toNat) p7000)
    (hwtS' : TrueWeightLT5 S' (b7000 + M.overhead.toNat) p7000)
    (hwtOde : TrueWeightLT5 R_ode (b7000 + M.overhead.toNat) p7000)
    {I0 : Ideal Poly5s} (hI0_prime : I0.IsPrime)
    (hCI_le : staticCI5 R S' ≤ I0) (hOde_in : R_ode ∈ I0)
    (hS_not : sep3 R_ode ∉ I0)
    (hBk2 : num3 R_ode (b7000 + M.overhead.toNat - 2) ∈ I0)
    (hflow : ∀ f ∈ I0, flow3 R_ode f ∈ I0)
    {r : ℕ} (hr12 : r = 1 ∨ r = 2)
    (hI0_dim : (MvPolynomial.affineHilbertPolynomial I0).natDegree = r)
    (hCI_dim2 : ∀ A' ∈ (staticCI5 R S').minimalPrimes, (MvPolynomial.affineHilbertPolynomial A').natDegree ≤ 2)
    (hcase1 : r = 1 → ∀ A' ∈ (staticCI5 R S').minimalPrimes, A' ≤ I0 → R_ode ∉ A' ∨ num3 R_ode (b7000 + M.overhead.toNat - 2) ∉ A') :
    let k := b7000 + M.overhead.toNat
    let xB : BaseField := algebraMap (Polynomial L) BaseField Polynomial.X
    let LX : MvPolynomial (Fin (k + 1)) BaseField :=
      ∑ j : Fin (k + 1), MvPolynomial.C (xB ^ (j : ℕ)) * MvPolynomial.X j
    ∃ (A_L : Ideal (MvPolynomial (Fin (k + 1)) L)),
      let A := A_L.map (MvPolynomial.map (algebraMap L BaseField))
      A.IsPrime ∧
      (MvPolynomial.affineHilbertPolynomial A).natDegree = r ∧
      jetCoeffAlgHom5 k (sep3 R_ode) ∉ A ∧
      (∀ γ ∈ Γ, I0 ≤ pointKer5 (staticJetPoint5 M F γ) →
        MvPolynomial.eval (staticJetPoint5 M F γ) (sep3 R_ode) ≠ 0 →
        coeffPoint M F k γ ∈ MvPolynomial.zeroLocus BaseField A) ∧
      (∀ a1 : BaseField,
        IsUnit (Ideal.Quotient.mk (A ⊔ Ideal.span {LX - MvPolynomial.C a1}) (jetCoeffAlgHom5 k (sep3 R_ode))) →
        Module.Finite BaseField (Poly5s ⧸ (I0 ⊔ Ideal.span {MvPolynomial.X 0 - MvPolynomial.C a1})) →
        Module.finrank BaseField (MvPolynomial (Fin (k + 1)) BaseField ⧸ (A ⊔ Ideal.span {LX - MvPolynomial.C a1})) ≤
          Module.finrank BaseField (Poly5s ⧸ (I0 ⊔ Ideal.span {MvPolynomial.X 0 - MvPolynomial.C a1}))) ∧
      (∀ (a1 t2 a2 : BaseField) (I1 : Ideal Poly5s),
        let Lt2 : MvPolynomial (Fin (k + 1)) BaseField :=
          ∑ j : Fin (k + 1), MvPolynomial.C (t2 ^ (j : ℕ)) * MvPolynomial.X j
        let A2 := A ⊔ Ideal.span {LX - MvPolynomial.C a1, Lt2 - MvPolynomial.C a2}
        let I2 := I1 ⊔ Ideal.span {taylorCut3 R_ode k t2 a2}
        I0 ⊔ Ideal.span {MvPolynomial.X 0 - MvPolynomial.C a1} ≤ I1 →
        I1 ≤ satBy5 (I0 ⊔ Ideal.span {MvPolynomial.X 0 - MvPolynomial.C a1}) (sep3 R_ode) →
        IsUnit (Ideal.Quotient.mk A2 (jetCoeffAlgHom5 k (sep3 R_ode))) →
        Module.Finite BaseField (Poly5s ⧸ I2) →
        Module.finrank BaseField (MvPolynomial (Fin (k + 1)) BaseField ⧸ A2) ≤
          Module.finrank BaseField (Poly5s ⧸ I2)) := by
  classical
  set k := b7000 + M.overhead.toNat
  have hk4 : 4 ≤ k := by dsimp only [k, b7000]; omega
  let xB : BaseField := algebraMap (Polynomial L) BaseField Polynomial.X
  let LX : MvPolynomial (Fin (k + 1)) BaseField :=
    ∑ j : Fin (k + 1), MvPolynomial.C (xB ^ (j : ℕ)) * MvPolynomial.X j
  let Q0 := Poly5s ⧸ I0
  have : IsDomain Q0 := Ideal.Quotient.isDomain I0
  let K0 := FractionRing Q0
  let mk0 : Poly5s →+* K0 := mkQuotAlgHom5 (R := BaseField) I0
  have hmk0_eq : ∀ f : Poly5s, mk0 f = algebraMap Q0 K0 (Ideal.Quotient.mk I0 f) := fun _ => rfl
  have hmk0_zero : ∀ f : Poly5s, mk0 f = 0 ↔ f ∈ I0 := fun f => by
    rw [hmk0_eq, map_eq_zero_iff _ (IsFractionRing.injective Q0 K0), Ideal.Quotient.eq_zero_iff_mem]
  have hcharB : CharP BaseField p7000 := by
    have hK : CharP K p7000 := by unfold p7000; infer_instance
    have hL : CharP L p7000 := charP_of_injective_algebraMap (algebraMap K L).injective p7000
    exact charP_of_injective_algebraMap (IsFractionRing.injective (Polynomial L) BaseField) p7000
  have hcharK0 : CharP K0 p7000 := charP_of_injective_algebraMap (algebraMap BaseField K0).injective p7000
  have hS0 : mk0 (sep3 R_ode) ≠ 0 := mt (hmk0_zero _).mp hS_not
  -- Step 1: Flow derivation `δ : K0 → K0` with `δ(xK) = 1`, `δ(L) = 0`, `δ(y_j) = y_{j+1}`, `δ(y_k) = 0`.
  let δ0 : Poly5s → K0 := fun f => mk0 (flow3 R_ode f) * (mk0 (sep3 R_ode))⁻¹
  have hδ0_zero_I0 : ∀ f ∈ I0, δ0 f = 0 := fun f hf => by dsimp only [δ0]; rw [(hmk0_zero _).mpr (hflow f hf), zero_mul]
  let δQ : Q0 → K0 := fun q =>
    Quotient.liftOn' q δ0 fun a b hab => by
      have hsub : b - a ∈ I0 := by rw [Submodule.quotientRel_def] at hab; simpa using Submodule.neg_mem I0 hab
      have h1 : δ0 (b - a) = 0 := hδ0_zero_I0 (b - a) hsub
      have hsub_eq : δ0 (b - a) = δ0 b - δ0 a := by
        dsimp only [δ0]; rw [flow3_sub, map_sub]; ring
      rw [hsub_eq, sub_eq_zero] at h1; exact h1.symm
  have hδQ_mk : ∀ f : Poly5s, δQ (Ideal.Quotient.mk I0 f) = δ0 f := fun _ => rfl
  have hδQ_add : ∀ a b : Q0, δQ (a + b) = δQ a + δQ b := fun a b => by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a; obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_add, hδQ_mk, hδQ_mk, hδQ_mk]; dsimp only [δ0]; rw [flow3_add, map_add, add_mul]
  have hδQ_mul : ∀ a b : Q0, δQ (a * b) = algebraMap Q0 K0 a * δQ b + algebraMap Q0 K0 b * δQ a := fun a b => by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a; obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul, hδQ_mk, hδQ_mk, hδQ_mk, ← hmk0_eq, ← hmk0_eq]; dsimp only [δ0]; rw [flow3_mul, map_add, map_mul, map_mul]; ring
  let δ : K0 → K0 := derivFrac5 δQ hδQ_add hδQ_mul
  have hδ_add : ∀ x y : K0, δ (x + y) = δ x + δ y := derivFrac5_add δQ hδQ_add hδQ_mul
  have hδ_mul : ∀ x y : K0, δ (x * y) = x * δ y + y * δ x := derivFrac5_mul δQ hδQ_add hδQ_mul
  have hδ_zero : δ 0 = 0 := derivFrac5_zero δQ hδQ_add hδQ_mul
  have hδ_neg : ∀ x : K0, δ (-x) = -δ x := derivFrac5_neg δQ hδQ_add hδQ_mul
  have hδ_pow : ∀ (x : K0) (n : ℕ), δ (x ^ n) = (n : K0) * x ^ (n - 1) * δ x := derivFrac5_pow δQ hδQ_add hδQ_mul
  have hδ_sum : ∀ (s : Finset ℕ) (f : ℕ → K0), δ (∑ i ∈ s, f i) = ∑ i ∈ s, δ (f i) :=
    fun s f => derivFrac5_sum δQ hδQ_add hδQ_mul s f
  have hδ_mk0 : ∀ f : Poly5s, δ (mk0 f) = mk0 (flow3 R_ode f) * (mk0 (sep3 R_ode))⁻¹ := fun f => by
    rw [hmk0_eq]; exact (derivFrac5_algebraMap δQ hδQ_add hδQ_mul _).trans (hδQ_mk f)
  let xK : K0 := mk0 (MvPolynomial.C xB)
  have hδ_C : ∀ c : BaseField, δ (mk0 (MvPolynomial.C c)) = mk0 (MvPolynomial.C (dX c)) := fun c => by
    rw [hδ_mk0, flow3_C, map_mul, mul_comm (mk0 (sep3 R_ode)), mul_assoc, mul_inv_cancel₀ hS0, mul_one]
  have hδ_xK : δ xK = 1 := by
    rw [hδ_C, show dX xB = 1 by rw [show xB = algebraMap (Polynomial L) BaseField Polynomial.X from rfl,
      dX_algebraMap, Polynomial.derivative_X, map_one], map_one, map_one]
  have hδ_L : ∀ c : L, δ (algebraMap L K0 c) = 0 := fun c => by
    have h1 : algebraMap L K0 c = mk0 (MvPolynomial.C (algebraMap L BaseField c)) := by rw [hmk0_eq]; rfl
    rw [h1, hδ_C, show algebraMap L BaseField c = algebraMap (Polynomial L) BaseField (Polynomial.C c) from rfl,
      dX_C, map_zero, map_zero]
  have h2K0 : (2 : K0) ≠ 0 := by
    rw [show (2 : K0) = algebraMap L K0 2 by rw [map_ofNat]]
    exact (map_ne_zero_iff (algebraMap L K0) (RingHom.injective _)).mpr
      (by rw [show (2 : L) = algebraMap K L 2 by rw [map_ofNat]]; exact (map_ne_zero_iff _ (RingHom.injective _)).mpr (by decide))
  have h6K0 : (6 : K0) ≠ 0 := by
    rw [show (6 : K0) = algebraMap L K0 6 by rw [map_ofNat]]
    exact (map_ne_zero_iff (algebraMap L K0) (RingHom.injective _)).mpr
      (by rw [show (6 : L) = algebraMap K L 6 by rw [map_ofNat]]; exact (map_ne_zero_iff _ (RingHom.injective _)).mpr (by decide))
  let sPow : K0 := mk0 (sep3 R_ode) ^ (2 * (k - 3) - 1)
  have hsPow_ne : sPow ≠ 0 := pow_ne_zero _ hS0
  let y : ℕ → K0 := fun j => mk0 (clearedDeriv3 R_ode k j) * sPow⁻¹
  have hy0 : y 0 = mk0 (MvPolynomial.X 0) := by
    dsimp only [y, sPow]; rw [clearedDeriv3, map_mul, map_pow, mul_comm, ← mul_assoc, inv_mul_cancel₀ hsPow_ne, one_mul]
  have hy1 : y 1 = mk0 (MvPolynomial.X 1) := by
    dsimp only [y, sPow]; rw [clearedDeriv3, map_mul, map_pow, mul_comm, ← mul_assoc, inv_mul_cancel₀ hsPow_ne, one_mul]
  have hy2 : y 2 = 2 * mk0 (MvPolynomial.X 2) := by
    dsimp only [y, sPow]; rw [clearedDeriv3, map_mul, map_mul, map_ofNat, map_pow]; field_simp [hsPow_ne]
  have hy3 : y 3 = 6 * mk0 (MvPolynomial.X 3) := by
    dsimp only [y, sPow]; rw [clearedDeriv3, map_mul, map_mul, map_ofNat, map_pow]; field_simp [hsPow_ne]
  have hδ_inv : ∀ x : K0, x ≠ 0 → δ x⁻¹ = -(x * x)⁻¹ * δ x := fun x hx => by
    have h1 := hδ_mul x x⁻¹; rw [mul_inv_cancel₀ hx, show δ 1 = 0 by simpa using hδ_L 1] at h1
    apply mul_left_cancel₀ (mul_ne_zero hx hx)
    calc (x * x) * δ x⁻¹ = x * (x * δ x⁻¹) := by ring
      _ = x * (-(x⁻¹ * δ x)) := by congr 1; linear_combination -h1
      _ = -((x * x⁻¹) * δ x) := by ring
      _ = -δ x := by rw [mul_inv_cancel₀ hx, one_mul]
      _ = (x * x) * (-(x * x)⁻¹ * δ x) := by rw [neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hx hx), one_mul]
  have hδ_y : ∀ j : ℕ, j < k → δ (y j) = y (j + 1) := by
    intro j hj
    match j with
    | 0 =>
      rw [hy0, hy1, hδ_mk0]
      have hf : flow3 R_ode (MvPolynomial.X 0) = sep3 R_ode * MvPolynomial.X 1 := by unfold flow3 D3 sep3; simp [pderivX5_X]
      rw [hf, map_mul, mul_comm (mk0 (sep3 R_ode)), mul_assoc, mul_inv_cancel₀ hS0, mul_one]
    | 1 =>
      rw [hy1, hy2, hδ_mk0]
      have hf : flow3 R_ode (MvPolynomial.X 1) = sep3 R_ode * (2 * MvPolynomial.X 2) := by unfold flow3 D3 sep3; simp [pderivX5_X]
      rw [hf, map_mul, map_mul, map_ofNat, mul_comm (mk0 (sep3 R_ode)), mul_assoc, mul_inv_cancel₀ hS0, mul_one]
    | 2 =>
      rw [hy2, hy3, hδ_mul, show δ 2 = 0 by rw [show (2 : K0) = algebraMap L K0 2 by rw [map_ofNat]]; exact hδ_L 2,
        mul_zero, add_zero, hδ_mk0]
      have hf : flow3 R_ode (MvPolynomial.X 2) = sep3 R_ode * (3 * MvPolynomial.X 3) := by unfold flow3 D3 sep3; simp [pderivX5_X]
      rw [hf, map_mul, map_mul, map_ofNat, mul_comm (mk0 (sep3 R_ode)), mul_assoc, mul_inv_cancel₀ hS0, mul_one]; ring
    | 3 =>
      rw [hy3, hδ_mul, show δ 6 = 0 by rw [show (6 : K0) = algebraMap L K0 6 by rw [map_ofNat]]; exact hδ_L 6,
        mul_zero, add_zero, hδ_mk0]
      have hf : flow3 R_ode (MvPolynomial.X 3) = MvPolynomial.C (6 : BaseField)⁻¹ * num3 R_ode 1 := by
        unfold flow3 num3 B3 D3 sep3; simp [pderivX5_X]; ring
      rw [hf, map_mul]
      have hC6inv : mk0 (MvPolynomial.C (6 : BaseField)⁻¹) = (6 : K0)⁻¹ := by
        apply mul_left_cancel₀ h6K0
        rw [mul_inv_cancel₀ h6K0, show (6 : K0) = mk0 (MvPolynomial.C 6) by rw [map_ofNat, map_ofNat],
          ← map_mul, ← map_mul, mul_inv_cancel₀ six_ne_zero_baseField, map_one, map_one]
      rw [hC6inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h6K0, one_mul]
      dsimp only [y, sPow]; rw [show (3 + 1 : ℕ) = 0 + 4 from rfl, clearedDeriv3, map_mul, map_pow]
      let m := 2 * (k - 3) - 2
      have hm : 2 * (k - 3) - 1 = m + 1 := by omega
      rw [hm, show 2 * (0 + 1) - 1 = 1 by decide, Nat.add_sub_cancel]; field_simp [hS0]; ring
    | j + 4 =>
      have hy_eq : ∀ m : ℕ, 1 ≤ m → 2 * m - 1 ≤ 2 * (k - 3) - 1 →
          y (m + 3) = mk0 (num3 R_ode m) * (mk0 (sep3 R_ode) ^ (2 * m - 1))⁻¹ := fun m hm1 hml => by
        rw [show m + 3 = (m - 1) + 4 by omega]; dsimp only [y, sPow]
        rw [clearedDeriv3, show m - 1 + 1 = m by omega, map_mul, map_pow]
        have hsp : mk0 (sep3 R_ode) ^ (2 * (k - 3) - 1) =
            mk0 (sep3 R_ode) ^ (2 * (k - 3) - 1 - (2 * m - 1)) * mk0 (sep3 R_ode) ^ (2 * m - 1) := by
          rw [← pow_add, Nat.sub_add_cancel hml]
        rw [hsp]; field_simp [hS0]
      rw [show j + 4 = (j + 1) + 3 by omega, show (j + 1) + 3 + 1 = (j + 2) + 3 by omega,
        hy_eq (j + 1) (by omega) (by omega), hy_eq (j + 2) (by omega) (by omega),
        hδ_mul, hδ_inv _ (pow_ne_zero _ hS0), hδ_pow, hδ_mk0, hδ_mk0, num3, map_sub, map_mul, map_mul, map_mul,
        show mk0 (MvPolynomial.C ((2 * (j + 1) - 1 : ℕ) : BaseField)) = ((2 * (j + 1) - 1 : ℕ) : K0) by rw [map_natCast, map_natCast]]
      let m := 2 * (j + 1) - 2
      have hm1 : 2 * (j + 1) - 1 = m + 1 := by omega
      have hm2 : 2 * (j + 2) - 1 = m + 3 := by omega
      rw [hm1, hm2, Nat.add_sub_cancel]; field_simp [hS0]; ring
  have hδ_yk : δ (y k) = 0 := by
    have hyk : y k = mk0 (num3 R_ode (k - 3)) * (mk0 (sep3 R_ode) ^ (2 * (k - 3) - 1))⁻¹ := by
      conv_lhs => rw [show k = (k - 4) + 4 by omega]
      dsimp only [y, sPow]; rw [clearedDeriv3, show k - 4 + 1 = k - 3 by omega, Nat.sub_self, pow_zero, one_mul]
    rw [hyk, hδ_mul, hδ_inv _ (pow_ne_zero _ hS0), hδ_pow, hδ_mk0, hδ_mk0]
    have hnum_zero : mk0 (num3 R_ode (k - 2)) = 0 := (hmk0_zero _).mpr hBk2
    have hnum_eq : num3 R_ode (k - 2) =
        sep3 R_ode * flow3 R_ode (num3 R_ode (k - 3)) -
          MvPolynomial.C ((2 * (k - 3) - 1 : ℕ) : BaseField) * num3 R_ode (k - 3) * flow3 R_ode (sep3 R_ode) := by
      conv_lhs => rw [show k - 2 = (k - 4) + 2 by omega, num3]
      rw [show k - 4 + 1 = k - 3 by omega]
    rw [hnum_eq, map_sub, map_mul, map_mul, map_mul,
      show mk0 (MvPolynomial.C ((2 * (k - 3) - 1 : ℕ) : BaseField)) = ((2 * (k - 3) - 1 : ℕ) : K0) by rw [map_natCast, map_natCast]] at hnum_zero
    let m := 2 * (k - 3) - 2
    have hm1 : 2 * (k - 3) - 1 = m + 1 := by omega
    rw [hm1, Nat.add_sub_cancel]; rw [hm1] at hnum_zero; field_simp [hS0]
    linear_combination mk0 (sep3 R_ode) ^ m * hnum_zero
  -- Step 2: Taylor coefficients `c : Fin (k + 1) → K0` with `δ (c j) = 0`, `Esub := adjoin L (range c)`, `UE ∈ Esub[T]`.
  let cNat : ℕ → K0 := fun j =>
    ((j.factorial : ℕ) : K0)⁻¹ *
      ∑ m ∈ Finset.range (k + 1 - j), (-xK) ^ m * ((m.factorial : ℕ) : K0)⁻¹ * y (j + m)
  let c : Fin (k + 1) → K0 := fun j => cNat j.1
  have hδ_c : ∀ j : Fin (k + 1), δ (c j) = 0 := by
    intro j; dsimp only [c, cNat]
    have hδ_fac : δ ((j.1.factorial : ℕ) : K0)⁻¹ = 0 := by
      rw [show ((j.1.factorial : ℕ) : K0)⁻¹ = algebraMap L K0 ((j.1.factorial : ℕ) : L)⁻¹ by simp]; exact hδ_L _
    rw [hδ_mul, hδ_fac, mul_zero, add_zero, hδ_sum (Finset.range (k + 1 - j.1))]
    have hterm : ∀ m ∈ Finset.range (k + 1 - j.1),
        δ ((-xK) ^ m * ((m.factorial : ℕ) : K0)⁻¹ * y (j.1 + m)) =
          (if m = 0 then 0 else -((-xK) ^ (m - 1) * (((m - 1).factorial : ℕ) : K0)⁻¹ * y (j.1 + m))) +
          (if j.1 + m < k then (-xK) ^ m * ((m.factorial : ℕ) : K0)⁻¹ * y (j.1 + m + 1) else 0) := fun m hm => by
      have hmk : j.1 + m ≤ k := by rw [Finset.mem_range] at hm; omega
      have hδ_mf : δ ((m.factorial : ℕ) : K0)⁻¹ = 0 := by
        rw [show ((m.factorial : ℕ) : K0)⁻¹ = algebraMap L K0 ((m.factorial : ℕ) : L)⁻¹ by simp]; exact hδ_L _
      rw [hδ_mul ((-xK) ^ m * ((m.factorial : ℕ) : K0)⁻¹) (y (j.1 + m)),
        hδ_mul ((-xK) ^ m) ((m.factorial : ℕ) : K0)⁻¹, hδ_mf, mul_zero, zero_add, hδ_pow, hδ_neg, hδ_xK]
      have h1 : (m : K0) * (-xK) ^ (m - 1) * (-1) * ((m.factorial : ℕ) : K0)⁻¹ * y (j.1 + m) =
          if m = 0 then 0 else -((-xK) ^ (m - 1) * (((m - 1).factorial : ℕ) : K0)⁻¹ * y (j.1 + m)) := by
        cases m with
        | zero => simp
        | succ m =>
          rw [ite_eq_right (Nat.succ_ne_zero m), Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul, mul_inv]
          have hm1 : ((m + 1 : ℕ) : K0) ≠ 0 := fun h0 => by
            have := Nat.le_of_dvd (Nat.succ_pos m) ((CharP.cast_eq_zero_iff K0 p7000 (m + 1)).mp h0); omega
          field_simp [hm1]
      have h2 : (-xK) ^ m * ((m.factorial : ℕ) : K0)⁻¹ * δ (y (j.1 + m)) =
          if j.1 + m < k then (-xK) ^ m * ((m.factorial : ℕ) : K0)⁻¹ * y (j.1 + m + 1) else 0 := by
        by_cases hlt : j.1 + m < k
        · rw [ite_eq_left hlt, hδ_y (j.1 + m) hlt]
        · rw [ite_eq_right hlt, show j.1 + m = k by omega, hδ_yk, mul_zero]
      rw [add_comm]; congr 1; rw [← h1]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    let f : ℕ → K0 := fun m => (-xK) ^ m * ((m.factorial : ℕ) : K0)⁻¹ * y (j.1 + m + 1)
    have hS1 : ∑ m ∈ Finset.range (k + 1 - j.1),
        (if m = 0 then 0 else -((-xK) ^ (m - 1) * (((m - 1).factorial : ℕ) : K0)⁻¹ * y (j.1 + m))) =
        - ∑ m ∈ Finset.range (k - j.1), f m := by
      rw [show k + 1 - j.1 = (k - j.1) + 1 by omega, Finset.sum_range_succ', ite_eq_left rfl, add_zero, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ => by
        rw [ite_eq_right (Nat.succ_ne_zero m), Nat.succ_sub_one]; dsimp only [f]; rw [show j.1 + (m + 1) = j.1 + m + 1 by omega]
    have hS2 : ∑ m ∈ Finset.range (k + 1 - j.1),
        (if j.1 + m < k then (-xK) ^ m * ((m.factorial : ℕ) : K0)⁻¹ * y (j.1 + m + 1) else 0) =
        ∑ m ∈ Finset.range (k - j.1), f m := by
      rw [show k + 1 - j.1 = (k - j.1) + 1 by omega, Finset.sum_range_succ, ite_eq_right (by omega), add_zero]
      refine Finset.sum_congr rfl fun m hm => by rw [ite_eq_left (by rw [Finset.mem_range] at hm; omega)]
    rw [hS1, hS2, neg_add_cancel, mul_zero]
  let Esub : IntermediateField L K0 := IntermediateField.adjoin L (Set.range c)
  have hEsub_const : ∀ z : Esub, derivFrac5 δQ hδQ_add hδQ_mul (algebraMap Esub K0 z) = 0 := by
    let constSF : Subfield K0 :=
      { carrier := { x | δ x = 0 }
        zero_mem' := hδ_zero
        one_mem' := by simpa using hδ_L 1
        add_mem' := fun hx hy => by change δ (_ + _) = 0; rw [hδ_add, hx, hy, add_zero]
        neg_mem' := fun hx => by change δ (-_) = 0; rw [hδ_neg, hx, neg_zero]
        mul_mem' := fun hx hy => by change δ (_ * _) = 0; rw [hδ_mul, hx, hy]; ring
        inv_mem' := fun {x} hx => by
          change δ x⁻¹ = 0
          by_cases hx0 : x = 0
          · rw [hx0, inv_zero, hδ_zero]
          · rw [hδ_inv x hx0, hx, mul_zero] }
    let constIF : IntermediateField L K0 := { constSF with algebraMap_mem' := fun a => hδ_L a }
    have hle : Esub ≤ constIF := IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨j, rfl⟩; exact hδ_c j)
    exact fun z => hle z.2
  let cE : Fin (k + 1) → Esub := fun j => ⟨c j, IntermediateField.subset_adjoin L _ ⟨j, rfl⟩⟩
  let UE : Polynomial Esub := ∑ j : Fin (k + 1), Polynomial.C (cE j) * Polynomial.X ^ (j : ℕ)
  have hUE_deg : UE.natDegree ≤ k :=
    (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ =>
      ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le (j : ℕ))).trans (Nat.lt_succ_iff.mp j.2))
  have hUE_map : UE.map (algebraMap Esub K0) =
      ∑ r ∈ Finset.range (k + 1),
        Polynomial.C (y r * ((r.factorial : ℕ) : K0)⁻¹) * (Polynomial.X - Polynomial.C xK) ^ r := by
    rw [show UE.map (algebraMap Esub K0) = ∑ j ∈ Finset.range (k + 1), Polynomial.C (cNat j) * Polynomial.X ^ j by
      dsimp only [UE]; rw [Polynomial.map_sum, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ => by simp [cE, c]]
    exact poly_taylor_from_jets5 hkp xK y
  have hUE_eval_xK : Polynomial.aeval xK UE = mk0 (MvPolynomial.X 0) := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hUE_map, ← Polynomial.coe_evalRingHom, map_sum, Finset.sum_eq_single 0]
    · simp [hy0]
    · intro i _ hi0; simp [zero_pow hi0]
    · intro h0; exact (h0 (Finset.mem_range.mpr (by omega))).elim
  have hUE_der_xK : Polynomial.aeval xK UE.derivative = mk0 (MvPolynomial.X 1) := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← Polynomial.derivative_map, hUE_map, map_sum,
      ← Polynomial.coe_evalRingHom, map_sum, Finset.sum_eq_single 1]
    · simp [hy1]
    · intro i _ hi1
      simp only [Polynomial.coe_evalRingHom, Polynomial.derivative_C_mul, Polynomial.derivative_pow,
        Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
      cases i with | zero => simp | succ i => rw [Nat.succ_sub_one, zero_pow (by omega), mul_zero, mul_zero]
    · intro h1; exact (h1 (Finset.mem_range.mpr (by omega))).elim
  have hUE_der2_xK : Polynomial.aeval xK (Polynomial.C (2 : Esub)⁻¹ * UE.derivative.derivative) = mk0 (MvPolynomial.X 2) := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_mul, Polynomial.map_C,
      ← Polynomial.derivative_map, ← Polynomial.derivative_map, hUE_map, map_sum, map_sum,
      Polynomial.eval_mul, Polynomial.eval_C, ← Polynomial.coe_evalRingHom, map_sum, Finset.sum_eq_single 2]
    · rw [Polynomial.coe_evalRingHom, Nat.factorial_two, Nat.cast_ofNat, hy2, Polynomial.derivative_C_mul,
        Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
        sub_zero, mul_one, show (2 : ℕ) - 1 = 1 by decide, pow_one, Polynomial.derivative_C_mul,
        Polynomial.derivative_C_mul, Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
        sub_zero, mul_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C, map_inv₀, map_ofNat]
      field_simp [h2K0]; push_cast; ring
    · intro i _ hi2
      match i with
      | 0 => simp | 1 => simp | 2 => exact (hi2 rfl).elim
      | i + 3 =>
        rw [Polynomial.coe_evalRingHom, Polynomial.derivative_C_mul, Polynomial.derivative_pow,
          Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one,
          Polynomial.derivative_C_mul, Polynomial.derivative_C_mul, Polynomial.derivative_pow,
          Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          sub_self, show i + 3 - 1 - 1 = i + 1 by omega, zero_pow (Nat.succ_ne_zero i)]; ring
    · intro h2; exact (h2 (Finset.mem_range.mpr (by omega))).elim
  have hUE_der3_xK : Polynomial.aeval xK (Polynomial.C (6 : Esub)⁻¹ * Polynomial.derivative^[3] UE) = mk0 (MvPolynomial.X 3) := by
    rw [show Polynomial.derivative^[3] UE = UE.derivative.derivative.derivative from rfl,
      Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_mul, Polynomial.map_C,
      ← Polynomial.derivative_map, ← Polynomial.derivative_map, ← Polynomial.derivative_map, hUE_map,
      map_sum, map_sum, map_sum, Polynomial.eval_mul, Polynomial.eval_C, ← Polynomial.coe_evalRingHom, map_sum,
      Finset.sum_eq_single 3]
    · have h3der : ((Polynomial.X - Polynomial.C xK) ^ 3).derivative.derivative.derivative = Polynomial.C (6 : K0) := by
        have h : ((Polynomial.X - Polynomial.C xK) ^ 3).derivative.derivative.derivative = (6 : Polynomial K0) := by
          simp [pow_succ, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
            Polynomial.derivative_C]; ring
        rw [h]; exact (map_ofNat Polynomial.C 6).symm
      rw [Polynomial.coe_evalRingHom, show Nat.factorial 3 = 6 by decide, Nat.cast_ofNat, hy3,
        Polynomial.derivative_C_mul, Polynomial.derivative_C_mul, Polynomial.derivative_C_mul, h3der,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C, map_inv₀, map_ofNat]
      field_simp [h6K0]
    · intro i _ hi3
      match i with
      | 0 => simp | 1 => simp
      | 2 => simp [Polynomial.derivative_C_mul, Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C]
      | 3 => exact (hi3 rfl).elim
      | i + 4 =>
        simp only [Polynomial.coe_evalRingHom, Polynomial.derivative_C_mul, Polynomial.derivative_pow,
          Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
          sub_self, show i + 4 - 1 - 1 - 1 = i + 1 by omega, zero_pow (Nat.succ_ne_zero i)]; ring
    · intro h3; exact (h3 (Finset.mem_range.mpr (by omega))).elim
  -- Step 3: Prove `xK` is TRANSCENDENTAL over `Esub` via `transcendental_xK_of_invariant_flow3`!
  have hxK_trans : Transcendental Esub xK :=
    transcendental_xK_of_invariant_flow3 hk4 hkp hOdeZ hwtR hwtS' hwtOde hI0_prime hCI_le hOde_in hS_not
      hr12 hI0_dim hCI_dim2 hcase1 c Esub rfl cE (fun _ => rfl) UE rfl hUE_deg
      hUE_eval_xK hUE_der_xK hUE_der2_xK hUE_der3_xK fun halg => by
        let m : Polynomial Esub := minpoly Esub xK
        have hm_ev : Polynomial.aeval xK m = 0 := minpoly.aeval Esub xK
        have hm_pos : 0 < m.natDegree := minpoly.natDegree_pos halg.isIntegral
        have hev : Polynomial.aeval xK m.derivative = 0 := by
          rw [← derivFrac5_eval_constPoly δQ hδQ_add hδQ_mul hEsub_const xK hδ_xK m, hm_ev, derivFrac5_zero]
        by_contra hne
        have hle : m.natDegree ≤ m.derivative.natDegree := Polynomial.natDegree_le_of_dvd (minpoly.dvd Esub xK hev) hne
        have hlt : m.derivative.natDegree < m.natDegree := Polynomial.natDegree_derivative_lt (by omega)
        omega
  -- Step 4: Define `A_L = ker (aeval c : L[c] →+* K0)` and `A = A_L.map (map ιLB)`.
  let ψL : MvPolynomial (Fin (k + 1)) L →+* K0 := (MvPolynomial.aeval c).toRingHom
  let A_L : Ideal (MvPolynomial (Fin (k + 1)) L) := RingHom.ker ψL
  let ιLB : L →+* BaseField := algebraMap L BaseField
  let A : Ideal (MvPolynomial (Fin (k + 1)) BaseField) := A_L.map (MvPolynomial.map ιLB)
  let ψB : MvPolynomial (Fin (k + 1)) BaseField →ₐ[BaseField] K0 := MvPolynomial.aeval c
  have hker_ψB : RingHom.ker ψB.toRingHom = A := ker_aeval_baseField_eq_map5 c Esub (fun j => (cE j).2) hxK_trans
  have hA_prime : A.IsPrime := hker_ψB ▸ RingHom.ker_isPrime ψB.toRingHom
  let φP := jetCoeffAlgHom5 k
  have hUE_map_c : UE.map (algebraMap Esub K0) = ∑ j : Fin (k + 1), Polynomial.C (c j) * Polynomial.X ^ (j : ℕ) := by
    dsimp only [UE]; rw [Polynomial.map_sum]; exact Finset.sum_congr rfl fun j _ => by simp [cE, c]
  have hψB_φP : ∀ f : Poly5s, ψB (φP f) = mk0 f := by
    intro f; induction f using MvPolynomial.induction_on with
    | C b => simp [ψB, φP, jetCoeffAlgHom5, hmk0_eq]; rfl
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | mul_X a i ha =>
      rw [map_mul, map_mul, map_mul, ha]; congr 1
      fin_cases i
      · change ψB (φP (MvPolynomial.X 0)) = mk0 (MvPolynomial.X 0)
        simp only [ψB, φP, jetCoeffAlgHom5, MvPolynomial.aeval_X, Matrix.cons_val_zero, map_sum, map_mul, MvPolynomial.aeval_C]
        rw [← hUE_eval_xK, Polynomial.aeval_def, ← Polynomial.eval_map, hUE_map_c, ← Polynomial.coe_evalRingHom, map_sum]
        refine Finset.sum_congr rfl fun j _ => by
          rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
            show algebraMap BaseField K0 (xB ^ (j : ℕ)) = xK ^ (j : ℕ) by rw [map_pow]; rfl, mul_comm]
      · change ψB (φP (MvPolynomial.X 1)) = mk0 (MvPolynomial.X 1)
        simp only [ψB, φP, jetCoeffAlgHom5, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_sum, map_mul, MvPolynomial.aeval_C]
        rw [← hUE_der_xK, Polynomial.aeval_def, ← Polynomial.eval_map, ← Polynomial.derivative_map, hUE_map_c, map_sum, ← Polynomial.coe_evalRingHom, map_sum]
        refine Finset.sum_congr rfl fun j _ => by
          rw [Polynomial.coe_evalRingHom, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, map_natCast, map_pow]
          change (j : K0) * xK ^ ((j : ℕ) - 1) * c j = c j * ((j : K0) * xK ^ ((j : ℕ) - 1)); ring
      · change ψB (φP (MvPolynomial.X 2)) = mk0 (MvPolynomial.X 2)
        simp only [ψB, φP, jetCoeffAlgHom5, MvPolynomial.aeval_X, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_sum, map_mul, MvPolynomial.aeval_C]
        rw [← hUE_der2_xK, Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_mul, Polynomial.map_C,
          ← Polynomial.derivative_map, ← Polynomial.derivative_map, hUE_map_c, map_sum, map_sum,
          Polynomial.eval_mul, Polynomial.eval_C, ← Polynomial.coe_evalRingHom, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by
          rw [Polynomial.coe_evalRingHom, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow,
            Polynomial.derivative_C_mul, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
            Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
            map_inv₀, map_ofNat, map_natCast, map_natCast, map_pow, map_inv₀, map_ofNat,
            show (j : ℕ) - 1 - 1 = (j : ℕ) - 2 by omega,
            show algebraMap BaseField K0 (algebraMap (Polynomial L) BaseField Polynomial.X) = xK from rfl]; ring
      · change ψB (φP (MvPolynomial.X 3)) = mk0 (MvPolynomial.X 3)
        simp only [ψB, φP, jetCoeffAlgHom5, MvPolynomial.aeval_X, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, map_sum, map_mul, MvPolynomial.aeval_C]
        rw [← hUE_der3_xK, show Polynomial.derivative^[3] UE = UE.derivative.derivative.derivative from rfl,
          Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_mul, Polynomial.map_C,
          ← Polynomial.derivative_map, ← Polynomial.derivative_map, ← Polynomial.derivative_map, hUE_map_c,
          map_sum, map_sum, map_sum, Polynomial.eval_mul, Polynomial.eval_C, ← Polynomial.coe_evalRingHom, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by
          simp only [Polynomial.coe_evalRingHom, Polynomial.derivative_C_mul, Polynomial.derivative_mul,
            Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_natCast,
            Polynomial.derivative_X_pow, zero_mul, mul_zero, zero_add, add_zero,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_natCast, map_inv₀, map_ofNat, map_natCast, map_pow,
            show (j : ℕ) - 1 - 1 = (j : ℕ) - 2 by omega,
            show (j : ℕ) - 2 - 1 = (j : ℕ) - 3 by omega,
            show (j : ℕ) - 1 - 1 - 1 = (j : ℕ) - 3 by omega,
            show algebraMap BaseField K0 (algebraMap (Polynomial L) BaseField Polynomial.X) = xK from rfl]; ring
      · change ψB (φP (MvPolynomial.X 4)) = mk0 (MvPolynomial.X 4)
        simp only [φP, jetCoeffAlgHom5, MvPolynomial.aeval_X, Matrix.cons_val_four, map_zero]
        exact ((hmk0_zero _).mpr (hCI_le (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))))).symm
  have hS_not_A : φP (sep3 R_ode) ∉ A := fun h => hS0 (by rw [← hψB_φP]; exact RingHom.mem_ker.mp (hker_ψB.symm ▸ h))
  have hA_dim : (MvPolynomial.affineHilbertPolynomial A).natDegree = r := by
    let QA := MvPolynomial (Fin (k + 1)) BaseField ⧸ A
    have : IsDomain QA := Ideal.Quotient.isDomain A
    let KA := FractionRing QA
    have hA_mem : ∀ x, x ∈ A → ψB.toRingHom x = 0 := fun _ hf => RingHom.mem_ker.mp (hker_ψB.symm ▸ hf)
    have hA_ker : ∀ x, ψB.toRingHom x = 0 → x ∈ A := fun _ hf => hker_ψB ▸ RingHom.mem_ker.mpr hf
    let ψK : KA →+* K0 := fracLiftQuot5 A ψB.toRingHom hA_mem hA_ker
    have hψK_surj : Function.Surjective ψK := by
      let Rng : Subfield K0 := ψK.fieldRange
      have hmk_mem : ∀ f : Poly5s, mk0 f ∈ Rng := fun f =>
        ⟨algebraMap QA KA (Ideal.Quotient.mk A (φP f)), (fracLiftQuot5_mk A ψB.toRingHom hA_mem hA_ker (φP f)).trans (hψB_φP f)⟩
      intro z; refine Localization.induction_on z fun ⟨a, b⟩ => ?_
      obtain ⟨fa, rfl⟩ := Ideal.Quotient.mk_surjective a; obtain ⟨fb, hfb⟩ := Ideal.Quotient.mk_surjective b.1
      rw [fracQuot5_localization_mk I0 (Ideal.Quotient.mk I0 fa) b, ← hfb]
      exact Rng.mul_mem (hmk_mem fa) (Rng.inv_mem (hmk_mem fb))
    have htr := trdeg_eq_of_fracLiftQuot5 A ψB.toRingHom hA_mem hA_ker hψK_surj fun b => MvPolynomial.aeval_C c b
    rw [trdeg_fractionRing_quotient5 hA_prime, trdeg_fractionRing_quotient5 hI0_prime, hI0_dim] at htr
    exact Nat.cast_injective htr
  have hcoeffNum_modA : ∀ j : Fin (k + 1),
      φP (coeffNum3 R_ode k j.1) - φP (sep3 R_ode) ^ (2 * (k - 3) - 1) * MvPolynomial.X j ∈ A := fun j => by
    rw [← hker_ψB, RingHom.mem_ker]
    change ψB (φP (coeffNum3 R_ode k j.1) - φP (sep3 R_ode) ^ (2 * (k - 3) - 1) * MvPolynomial.X j) = 0
    rw [map_sub, map_mul, map_pow, hψB_φP, hψB_φP, show ψB (MvPolynomial.X j) = c j from MvPolynomial.aeval_X c j, sub_eq_zero]
    dsimp only [coeffNum3, c, cNat, y, sPow]
    rw [map_mul, map_sum, Finset.mul_sum, Finset.mul_sum]
    have hC_eq : ∀ b : BaseField, mk0 (MvPolynomial.C b) = algebraMap BaseField K0 b := fun _ => rfl
    rw [hC_eq, show algebraMap BaseField K0 ((j.1.factorial : ℕ) : BaseField)⁻¹ = ((j.1.factorial : ℕ) : K0)⁻¹ by simp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, hC_eq, map_mul, map_pow, map_neg, show algebraMap BaseField K0 xB = xK from rfl,
      show algebraMap BaseField K0 ((m.factorial : ℕ) : BaseField)⁻¹ = ((m.factorial : ℕ) : K0)⁻¹ by simp]
    field_simp [hsPow_ne]
  have htaylor_modA : ∀ (t2 a2 : BaseField),
      let Lt2 : MvPolynomial (Fin (k + 1)) BaseField := ∑ j : Fin (k + 1), MvPolynomial.C (t2 ^ (j : ℕ)) * MvPolynomial.X j
      φP (taylorCut3 R_ode k t2 a2) - φP (sep3 R_ode) ^ (2 * (k - 3) - 1) * (Lt2 - MvPolynomial.C a2) ∈ A := by
    intro t2 a2; dsimp only
    let Lt2 : MvPolynomial (Fin (k + 1)) BaseField := ∑ j : Fin (k + 1), MvPolynomial.C (t2 ^ (j : ℕ)) * MvPolynomial.X j
    rw [← hker_ψB, RingHom.mem_ker]
    change ψB (φP (taylorCut3 R_ode k t2 a2) - φP (sep3 R_ode) ^ (2 * (k - 3) - 1) * (Lt2 - MvPolynomial.C a2)) = 0
    rw [map_sub, map_mul, map_pow, hψB_φP, hψB_φP, sub_eq_zero]
    have ht2_eval : ψB Lt2 = Polynomial.eval (algebraMap BaseField K0 t2) (UE.map (algebraMap Esub K0)) := by
      dsimp only [Lt2, UE]; rw [map_sum, Polynomial.map_sum, ← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.coe_evalRingHom, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Algebra.algebraMap_eq_smul_one, Algebra.smul_def, mul_one, map_pow, mul_comm]; rfl
    rw [map_sub, MvPolynomial.aeval_C, ht2_eval, hUE_map, ← Polynomial.coe_evalRingHom, map_sum]
    dsimp only [taylorCut3]; rw [map_sub, map_sum, map_mul, map_pow, show mk0 (MvPolynomial.C a2) = algebraMap BaseField K0 a2 from rfl,
      mul_sub, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [Polynomial.coe_evalRingHom, map_mul,
        show mk0 (MvPolynomial.C ((t2 - xB) ^ r * ((r.factorial : ℕ) : BaseField)⁻¹)) =
          (algebraMap BaseField K0 t2 - xK) ^ r * ((r.factorial : ℕ) : K0)⁻¹ by
            change algebraMap BaseField K0 _ = _
            rw [map_mul, map_pow, map_sub, map_inv₀, map_natCast, show algebraMap BaseField K0 xB = xK from rfl],
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      dsimp only [y, sPow]; field_simp [hsPow_ne]
    · ring
  refine ⟨A_L, hA_prime, hA_dim, hS_not_A, ?_, ?_, ?_⟩
  · -- (a) Every regular witness on `I0` has `coeffPoint M F k γ ∈ zeroLocus BaseField A`.
    intro γ hγ honI0 hSne
    let g := liftPoly (F.scalar γ)
    have hg_deg : g.natDegree ≤ k := by
      have hm := (F.mark γ hγ).scalar_degree; dsimp only [g, liftPoly]; rw [Polynomial.natDegree_map]
      rcases hm with h0 | hle
      · simp [h0]
      · have hpk : (P0.k : ℤ) - 1 = (b7000 : ℤ) := by decide
        dsimp only [k]; omega
    have hOde_g : MvPolynomial.eval (polyJetPoint5 g) R_ode = 0 := RingHom.mem_ker.mp (honI0 hOde_in)
    have hev_cnum : ∀ j : Fin (k + 1),
        MvPolynomial.eval (polyJetPoint5 g) (coeffNum3 R_ode k j.1) =
          MvPolynomial.eval (polyJetPoint5 g) (sep3 R_ode) ^ (2 * (k - 3) - 1) * coeffPoint M F k γ j := fun j => by
      dsimp only [coeffNum3, coeffPoint]; rw [map_mul, map_sum, MvPolynomial.eval_C]
      have hsum : ∑ m ∈ Finset.range (k + 1 - j.1),
          MvPolynomial.eval (polyJetPoint5 g)
            (MvPolynomial.C ((-xB) ^ m * ((m.factorial : ℕ) : BaseField)⁻¹) * clearedDeriv3 R_ode k (j.1 + m)) =
          MvPolynomial.eval (polyJetPoint5 g) (sep3 R_ode) ^ (2 * (k - 3) - 1) *
            algebraMap (Polynomial L) BaseField
              (∑ m ∈ Finset.range (k + 1 - j.1),
                (-Polynomial.X) ^ m * Polynomial.C ((m.factorial : ℕ) : L)⁻¹ * Polynomial.derivative^[j.1 + m] g) := by
        rw [map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm => ?_
        rw [map_mul, MvPolynomial.eval_C, eval_clearedDeriv3 hOdeZ hOde_g hk4 (j.1 + m) (by rw [Finset.mem_range] at hm; omega),
          map_mul, map_mul, map_pow, map_neg, show algebraMap (Polynomial L) BaseField Polynomial.X = xB from rfl,
          show algebraMap (Polynomial L) BaseField (Polynomial.C ((m.factorial : ℕ) : L)⁻¹) = ((m.factorial : ℕ) : BaseField)⁻¹ by
            change algebraMap L BaseField ((m.factorial : ℕ) : L)⁻¹ = _; rw [map_inv₀, map_natCast]]; ring
      rw [hsum, mul_left_comm, show ((j.1.factorial : ℕ) : BaseField)⁻¹ =
          algebraMap (Polynomial L) BaseField (Polynomial.C ((j.1.factorial : ℕ) : L)⁻¹) by
            change _ = algebraMap L BaseField ((j.1.factorial : ℕ) : L)⁻¹; rw [map_inv₀, map_natCast],
        ← map_mul, poly_taylor_recover_coeff5 hkp g hg_deg j.1 (Nat.lt_succ_iff.mp j.2)]; rfl
    intro p hpA; rw [MvPolynomial.aeval_def]
    let S_pow : Poly5s := sep3 R_ode ^ (2 * (k - 3) - 1)
    let num : Fin (k + 1) → Poly5s := fun j => coeffNum3 R_ode k j.1
    have hnum_K0 : ∀ j : Fin (k + 1), mk0 (num j) = mk0 S_pow * c j := fun j => by
      have hmem := hcoeffNum_modA j; rw [← hker_ψB, RingHom.mem_ker] at hmem
      change ψB (φP (coeffNum3 R_ode k j.1) - φP (sep3 R_ode) ^ (2 * (k - 3) - 1) * MvPolynomial.X j) = 0 at hmem
      rw [map_sub, map_mul, map_pow, hψB_φP, hψB_φP, show ψB (MvPolynomial.X j) = c j from MvPolynomial.aeval_X c j, sub_eq_zero] at hmem
      dsimp only [num, S_pow]; rw [map_pow]; exact hmem
    have hnum_ev : ∀ j : Fin (k + 1), MvPolynomial.eval (polyJetPoint5 g) (num j) =
        MvPolynomial.eval (polyJetPoint5 g) S_pow * coeffPoint M F k γ j := fun j => by
      dsimp only [num, S_pow]; rw [map_pow]; exact hev_cnum j
    have hcd_K0 : mk0 (clearDenom5 S_pow num p) = 0 := by
      rw [map_clearDenom5 (F := BaseField) mk0 (fun _ => rfl) S_pow num c hnum_K0 p]
      have hp0 : MvPolynomial.eval₂ (algebraMap BaseField K0) c p = 0 := by change ψB p = 0; exact RingHom.mem_ker.mp (hker_ψB.symm ▸ hpA)
      rw [hp0, mul_zero]
    have hcd_ev0 : MvPolynomial.eval (polyJetPoint5 g) (clearDenom5 S_pow num p) = 0 :=
      RingHom.mem_ker.mp (honI0 ((hmk0_zero _).mp hcd_K0))
    rw [map_clearDenom5 (F := BaseField) (MvPolynomial.eval (polyJetPoint5 g)) (fun b => MvPolynomial.eval_C b)
      S_pow num (coeffPoint M F k γ) hnum_ev p] at hcd_ev0
    exact (mul_eq_zero.mp hcd_ev0).resolve_left (by dsimp only [S_pow]; rw [map_pow]; exact pow_ne_zero _ (pow_ne_zero _ hSne))
  · -- (b) Single-cut finrank bound (`r = 1`).
    intro a1 huS hfinI1
    let A1 := A ⊔ Ideal.span {LX - MvPolynomial.C a1}
    let I1 := I0 ⊔ Ideal.span {MvPolynomial.X 0 - MvPolynomial.C a1}
    refine finrank_quot_le_of_away_gen5 I1 A1 φP ?_ (sep3 R_ode) (2 * (k - 3) - 1) huS
      (fun j => coeffNum3 R_ode k j.1) (fun j => Ideal.mem_sup_left (hcoeffNum_modA j))
    intro f hf; obtain ⟨u, huI0, v, hvX, rfl⟩ := Submodule.mem_sup.mp hf
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hvX
    rw [map_add, map_mul, map_add, map_mul]
    have hu0 : Ideal.Quotient.mk A1 (φP u) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left (by
      rw [← hker_ψB, RingHom.mem_ker]; change ψB (φP u) = 0; rw [hψB_φP, (hmk0_zero _).mpr huI0]))
    have hX0 : Ideal.Quotient.mk A1 (φP (MvPolynomial.X 0 - MvPolynomial.C a1)) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem, map_sub,
        show φP (MvPolynomial.X 0) = LX by simp only [φP, jetCoeffAlgHom5, MvPolynomial.aeval_X, Matrix.cons_val_zero, LX, xB],
        show φP (MvPolynomial.C a1) = MvPolynomial.C a1 by simp [φP, jetCoeffAlgHom5]]
      exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
    rw [hu0, hX0, zero_mul, add_zero]
  · -- (c) Double-cut finrank bound (`r = 2`).
    intro a1 t2 a2 I1 Lt2 A2 I2 hI0_le hI1_sat huS hfinI2
    refine finrank_quot_le_of_away_gen5 I2 A2 φP ?_ (sep3 R_ode) (2 * (k - 3) - 1) huS
      (fun j => coeffNum3 R_ode k j.1) (fun j => Ideal.mem_sup_left (hcoeffNum_modA j))
    have hI01_ker : ∀ f ∈ I0 ⊔ Ideal.span {MvPolynomial.X 0 - MvPolynomial.C a1}, Ideal.Quotient.mk A2 (φP f) = 0 := fun f hf => by
      obtain ⟨u, huI0, v, hvX, rfl⟩ := Submodule.mem_sup.mp hf
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hvX
      rw [map_add, map_mul, map_add, map_mul]
      have hu0 : Ideal.Quotient.mk A2 (φP u) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left (by
        change φP u ∈ A
        rw [← hker_ψB, RingHom.mem_ker]; change ψB (φP u) = 0; rw [hψB_φP, (hmk0_zero _).mpr huI0]))
      have hX0 : Ideal.Quotient.mk A2 (φP (MvPolynomial.X 0 - MvPolynomial.C a1)) = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem, map_sub,
          show φP (MvPolynomial.X 0) = LX by simp only [φP, jetCoeffAlgHom5, MvPolynomial.aeval_X, Matrix.cons_val_zero, LX, xB],
          show φP (MvPolynomial.C a1) = MvPolynomial.C a1 by simp [φP, jetCoeffAlgHom5]]
        exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert _ _))
      rw [hu0, hX0, zero_mul, add_zero]
    intro f hf; obtain ⟨u, huI1, v, hvT, rfl⟩ := Submodule.mem_sup.mp hf
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hvT
    rw [map_add, map_mul, map_add, map_mul]
    have hu0 : Ideal.Quotient.mk A2 (φP u) = 0 := by
      obtain ⟨n, hn⟩ := hI1_sat huI1
      have h0 := hI01_ker _ hn
      rw [map_mul, map_pow, map_mul, map_pow] at h0
      exact (huS.pow n).mul_left_cancel (by rw [h0, mul_zero])
    have hT0 : Ideal.Quotient.mk A2 (φP (taylorCut3 R_ode k t2 a2)) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem]
      have h1 : φP (taylorCut3 R_ode k t2 a2) - φP (sep3 R_ode) ^ (2 * (k - 3) - 1) * (Lt2 - MvPolynomial.C a2) ∈ A2 :=
        Ideal.mem_sup_left (htaylor_modA t2 a2)
      have h2 : φP (sep3 R_ode) ^ (2 * (k - 3) - 1) * (Lt2 - MvPolynomial.C a2) ∈ A2 :=
        Ideal.mul_mem_left A2 _ (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
      have := A2.add_mem h1 h2; rwa [sub_add_cancel] at this
    rw [hu0, hT0, zero_mul, add_zero]


/-! ### Section 4: Master 2-Cut Theorem on Complete Intersections `V(R, S')` in `A^4` -/

lemma natDegree_cut_le_pred_of_not_mem_minimalPrimes5 {F σ : Type*} [Field F] [Finite σ]
    {I : Ideal (MvPolynomial σ F)} {r : ℕ} (hr : 1 ≤ r)
    (hI : (MvPolynomial.affineHilbertPolynomial I).natDegree ≤ r)
    {H : MvPolynomial σ F} (hH : ∀ P ∈ I.minimalPrimes, H ∉ P) :
    (MvPolynomial.affineHilbertPolynomial (I ⊔ Ideal.span {H})).natDegree ≤ r - 1 := by
  classical
  let J := I ⊔ Ideal.span {H}
  by_cases hJ : J = ⊤
  · change (MvPolynomial.affineHilbertPolynomial J).natDegree ≤ r - 1
    rw [hJ, MvPolynomial.affineHilbertPolynomial_top, Polynomial.natDegree_zero]; exact Nat.zero_le _
  let S := J.minimalPrimesFinset
  have hQ_deg : ∀ Q ∈ S, (MvPolynomial.affineHilbertPolynomial Q).natDegree ≤ r - 1 := fun Q hQ => by
    have hQm : J.IsMinimalPrime Q := Ideal.mem_minimalPrimesFinset.mp hQ
    have : Q.IsPrime := hQm.1.1
    obtain ⟨P, hPmin, hPQ⟩ := Ideal.exists_minimalPrimes_le (show I ≤ Q from le_sup_left.trans hQm.1.2)
    have hPH_le : P ⊔ Ideal.span {H} ≤ Q :=
      sup_le hPQ ((Ideal.span_singleton_le_iff_mem _).mpr (hQm.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self H))))
    have hP_deg : (MvPolynomial.affineHilbertPolynomial P).natDegree ≤ r :=
      (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hPmin.1.2).trans hI
    have hcut := (MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
      hPmin.1.1 (hH P hPmin) (b := H.totalDegree) le_rfl).1
    exact (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hPH_le).trans (by omega)
  have hrad_eq : J.radical = ⨅ Q ∈ S, Q := by
    apply le_antisymm
    · refine le_iInf₂ fun Q hQ => (Ideal.mem_minimalPrimesFinset.mp hQ).1.1.radical_le_iff.mpr (Ideal.mem_minimalPrimesFinset.mp hQ).1.2
    · rw [Ideal.radical_eq_sInf]; refine le_sInf fun Q hQ => ?_
      have : Q.IsPrime := hQ.2
      obtain ⟨P, hPmin, hPQ⟩ := Ideal.exists_minimalPrimes_le hQ.1
      exact (iInf₂_le P (Ideal.mem_minimalPrimesFinset.mpr hPmin)).trans hPQ
  have hfunc_le : ∀ N : ℕ, MvPolynomial.affineHilbertFunction J.radical N ≤
      ∑ Q ∈ S, MvPolynomial.affineHilbertFunction Q N := fun N => by
    let φ : MvPolynomial.quotientDegreeLE J.radical N →ₗ[F] (Q : S) → MvPolynomial.quotientDegreeLE Q.1 N :=
      { toFun := fun x Q =>
          ⟨Ideal.Quotient.factor (hrad_eq ▸ iInf₂_le Q.1 Q.2) x.1, by
            obtain ⟨p, hp, hpx⟩ := x.2; exact ⟨p, hp, by rw [← hpx]; rfl⟩⟩
        map_add' := fun x y => by ext Q; exact map_add _ _ _
        map_smul' := fun c x => by
          ext Q; change Ideal.Quotient.factor _ (c • x.1) = c • Ideal.Quotient.factor _ x.1
          rw [Algebra.smul_def, Algebra.smul_def, map_mul]; rfl }
    have hφ_inj : Function.Injective φ := fun x y hxy => by
      apply Subtype.ext
      obtain ⟨px, hpx⟩ := Ideal.Quotient.mk_surjective x.1
      obtain ⟨py, hpy⟩ := Ideal.Quotient.mk_surjective y.1
      rw [← hpx, ← hpy, Ideal.Quotient.eq, hrad_eq, Ideal.mem_iInf]
      intro Q; rw [Ideal.mem_iInf]; intro hQ
      have hQeq := congrArg (fun f : (Q : S) → MvPolynomial.quotientDegreeLE Q.1 N => (f ⟨Q, hQ⟩).1) hxy
      change Ideal.Quotient.factor _ x.1 = Ideal.Quotient.factor _ y.1 at hQeq
      rw [← hpx, ← hpy] at hQeq; exact Ideal.Quotient.eq.mp hQeq
    haveI : ∀ Q : S, Module.Free F (MvPolynomial.quotientDegreeLE Q.1 N) := fun _ => Module.Free.of_divisionRing _ _
    exact (LinearMap.finrank_le_finrank_of_injective hφ_inj).trans_eq
      (by rw [Module.finrank_pi_fintype]; exact Finset.sum_coe_sort S fun Q => Module.finrank F (MvPolynomial.quotientDegreeLE Q N))
  rw [← MvPolynomial.natDegree_affineHilbertPolynomial_radical J]
  have hrad_ne_top : J.radical ≠ ⊤ := fun htop => hJ (Ideal.radical_eq_top.mp htop)
  let PR := MvPolynomial.affineHilbertPolynomial J.radical
  let PS := ∑ Q ∈ S, MvPolynomial.affineHilbertPolynomial Q
  have hPS_deg : PS.natDegree ≤ r - 1 := (Polynomial.natDegree_sum_le S _).trans (Finset.sup_le fun Q hQ => hQ_deg Q hQ)
  have hev_le : ∀ᶠ N : ℕ in Filter.atTop, PR.eval (N : ℚ) ≤ PS.eval (N : ℚ) := by
    have hall : ∀ᶠ N : ℕ in Filter.atTop, ∀ Q ∈ S,
        (MvPolynomial.affineHilbertPolynomial Q).eval (N : ℚ) = (MvPolynomial.affineHilbertFunction Q N : ℚ) :=
      Filter.eventually_all_finset S |>.mpr fun Q _ => MvPolynomial.eventually_eval_affineHilbertPolynomial Q
    filter_upwards [MvPolynomial.eventually_eval_affineHilbertPolynomial J.radical, hall] with N hPR hPS
    rw [hPR, show PS.eval (N : ℚ) = ∑ Q ∈ S, (MvPolynomial.affineHilbertFunction Q N : ℚ) by
      dsimp only [PS]; rw [← Polynomial.coe_evalRingHom, map_sum]; exact Finset.sum_congr rfl fun Q hQ => hPS Q hQ]
    exact_mod_cast hfunc_le N
  by_contra hgt; push Not at hgt; change r - 1 < PR.natDegree at hgt
  have hdiff_lc : (PR - PS).leadingCoeff = PR.leadingCoeff := Polynomial.leadingCoeff_sub_of_degree_lt (Polynomial.degree_lt_degree (by omega))
  have hdiff_pos : 0 < (PR - PS).leadingCoeff := hdiff_lc ▸ MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos hrad_ne_top
  have htend : Filter.Tendsto (fun N : ℕ => (PR - PS).eval (N : ℚ)) Filter.atTop Filter.atTop :=
    (Polynomial.tendsto_atTop_of_leadingCoeff_nonneg (P := PR - PS) (by
      rw [Polynomial.degree_eq_natDegree (fun h0 => by rw [h0, Polynomial.leadingCoeff_zero] at hdiff_pos; linarith),
        Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega)]; exact_mod_cast (show 1 ≤ PR.natDegree by omega))
      hdiff_pos.le).comp
      (Filter.tendsto_atTop_atTop.mpr fun q : ℚ => ⟨Nat.ceil q, fun n hn => (Nat.le_ceil q).trans (by exact_mod_cast hn)⟩)
  obtain ⟨N, hNle, hNpos⟩ := (hev_le.and (htend.eventually (Filter.eventually_gt_atTop 0))).exists
  rw [Polynomial.eval_sub] at hNpos; linarith

private lemma exists_scalar_avoiding_primes5 {F σ : Type*} [Field F] [Infinite F]
    (Ps : Finset (Ideal (MvPolynomial σ F))) (hPs : ∀ P ∈ Ps, P.IsPrime)
    (L s : MvPolynomial σ F) (hs : ∀ P ∈ Ps, s ∉ P) :
    ∃ bad : Finset F, ∀ a : F, a ∉ bad → ∀ P ∈ Ps, L - MvPolynomial.C a * s ∉ P := by
  classical
  have huniq : ∀ P ∈ Ps, ∀ a1 a2 : F, L - MvPolynomial.C a1 * s ∈ P → L - MvPolynomial.C a2 * s ∈ P → a1 = a2 := fun P hP a1 a2 h1 h2 => by
    have hdiff : MvPolynomial.C (a2 - a1) * s ∈ P := by
      have : MvPolynomial.C (a2 - a1) * s = (L - MvPolynomial.C a1 * s) - (L - MvPolynomial.C a2 * s) := by rw [map_sub]; ring
      rw [this]; exact Ideal.sub_mem P h1 h2
    rcases (hPs P hP).mem_or_mem hdiff with hC | hsP
    · by_contra hne
      exact (hPs P hP).ne_top (Ideal.eq_top_of_isUnit_mem P hC ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hne))).map MvPolynomial.C))
    · exact (hs P hP hsP).elim
  let pick (P : Ideal (MvPolynomial σ F)) : Finset F :=
    if h : ∃ a : F, L - MvPolynomial.C a * s ∈ P then {Classical.choose h} else ∅
  refine ⟨Ps.biUnion pick, fun a ha P hP hmem => ha ?_⟩
  refine Finset.mem_biUnion.mpr ⟨P, hP, ?_⟩
  have hex : ∃ b : F, L - MvPolynomial.C b * s ∈ P := ⟨a, hmem⟩
  dsimp only [pick]; rw [dite_eq_left hex, Finset.mem_singleton]
  exact huniq P hP a (Classical.choose hex) hmem (Classical.choose_spec hex)

/-- Complete-intersection regular sequence bounds for `staticCI5 R S' = ⟨R, S', G5⟩` and `⟨R, S'⟩` in `Poly5s`. -/
lemma staticCI5_dim_and_mixedDeg {R S' : Poly5s} (hRirr : Irreducible R)
    (hRZ : IsZFree5 R) (hS'Z : IsZFree5 S') (hndvd : ¬ R ∣ S') :
    DimLE5 (staticCI5 R S') 2 ∧
      DimLE5 (Ideal.span {R, S'}) 3 ∧
      (∀ A ∈ (staticCI5 R S').minimalPrimes, (MvPolynomial.affineHilbertPolynomial A).natDegree = 2) ∧
      (∀ (cs : Fin 5 → Class5), (∀ i, Chamber5 (cs i).1) →
        HasCap5BJ R (cs 0).1.1 (cs 0).1.2.1 (cs 0).2 →
        HasCap5BJ S' (cs 1).1.1 (cs 1).1.2.1 (cs 1).2 →
        HasCap5BJ G5 (cs 4).1.1 (cs 4).1.2.1 (cs 4).2 →
        mixedDeg5 cs (staticCI5 R S') {2, 3} ≤ I5 (cs 0) (cs 1) (cs 2) (cs 3) (cs 4)) ∧
      (∀ (cs : Fin 5 → Class5), (∀ i, Chamber5 (cs i).1) →
        HasCap5BJ R (cs 0).1.1 (cs 0).1.2.1 (cs 0).2 →
        HasCap5BJ S' (cs 1).1.1 (cs 1).1.2.1 (cs 1).2 →
        mixedDeg5 cs (Ideal.span {R, S'}) {2, 3, 4} ≤ I5 (cs 0) (cs 1) (cs 2) (cs 3) (cs 4)) := by
  have hG5_prime : (Ideal.span {G5} : Ideal Poly5s).IsPrime := by
    have hker : RingHom.ker (MvPolynomial.aeval (R := BaseField)
        ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3, (0 : Poly4_0)]).toRingHom =
        Ideal.span {G5} := by
      let ev4 : Poly5s →ₐ[BaseField] Poly4_0 :=
        MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3, 0]
      apply le_antisymm
      · intro f hf
        obtain ⟨hfz, hdG⟩ := forget_G5 f
        have hlow0 : lower5 f = 0 := by
          obtain ⟨f4, hf4⟩ := exists_emb45_of_isZFree5 hfz
          have hev_emb : ∀ u : Poly4_0, ev4 (emb45 u) = u := fun u => by
            induction u using MvPolynomial.induction_on with
            | C c => simp [ev4, emb45]
            | add a b ha hb => rw [map_add, map_add, ha, hb]
            | mul_X a i ha => rw [map_mul, map_mul, ha]; congr 1; fin_cases i <;> simp [ev4, emb45]
          have hevG : ev4 G5 = 0 := by simp [ev4, G5]
          obtain ⟨t, ht⟩ := hdG
          have hf0 : ev4 f = 0 := RingHom.mem_ker.mp hf
          have he := congrArg ev4 (show lower5 f = f - G5 * t by rw [← ht]; ring)
          rw [map_sub, map_mul, hf0, hevG, zero_mul, sub_zero, ← hf4, hev_emb] at he
          rw [← hf4, he, map_zero]
        rw [hlow0, sub_zero] at hdG; exact Ideal.mem_span_singleton.mpr hdG
      · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]; simp [G5]
    rw [← hker]; exact RingHom.ker_isPrime _
  have hG5_reg : IsLeftRegular (Ideal.Quotient.mk (⊥ : Ideal Poly5s) G5) := by
    intro a b hab; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a; obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
    dsimp only at hab; rw [← map_mul, ← map_mul, Ideal.Quotient.eq] at hab
    have hpq : p - q = 0 := (mul_eq_zero.mp (by simpa [mul_sub] using hab)).resolve_left (MvPolynomial.X_ne_zero 4)
    exact Ideal.Quotient.eq.mpr (by simp [hpq])
  have hR_reg_bot : IsLeftRegular (Ideal.Quotient.mk (⊥ : Ideal Poly5s) R) := by
    intro a b hab; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a; obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
    dsimp only at hab; rw [← map_mul, ← map_mul, Ideal.Quotient.eq] at hab
    have hpq : p - q = 0 := (mul_eq_zero.mp (by simpa [mul_sub] using hab)).resolve_left hRirr.ne_zero
    exact Ideal.Quotient.eq.mpr (by simp [hpq])
  have hR_not_G5 : R ∉ (Ideal.span {G5} : Ideal Poly5s) := fun h => by
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp h
    have hlow := congrArg lower5 hq
    rw [lower5_fixed hRZ, map_mul, lower5_G5, zero_mul] at hlow
    exact hRirr.ne_zero hlow
  have hR_reg_G5 : IsLeftRegular (Ideal.Quotient.mk (Ideal.span {G5}) R) := by
    have : IsDomain (Poly5s ⧸ (Ideal.span {G5} : Ideal Poly5s)) := Ideal.Quotient.isDomain _
    intro a b hab; exact mul_left_cancel₀ (mt Ideal.Quotient.eq_zero_iff_mem.mp hR_not_G5) hab
  have hRG5_prime : (Ideal.span {R, G5} : Ideal Poly5s).IsPrime := by
    -- `Ideal.span {R, G5} = ker (Poly5s → Poly4_0 ⧸ ⟨R4⟩)` where `R4` is irreducible!
    obtain ⟨R4, hR4⟩ := exists_emb45_of_isZFree5 hRZ
    let ev4 : Poly5s →ₐ[BaseField] Poly4_0 :=
      MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3, 0]
    have hev_emb : ∀ u : Poly4_0, ev4 (emb45 u) = u := fun u => by
      induction u using MvPolynomial.induction_on with
      | C c => simp [ev4, emb45]
      | add a b ha hb => rw [map_add, map_add, ha, hb]
      | mul_X a i ha => rw [map_mul, map_mul, ha]; congr 1; fin_cases i <;> simp [ev4, emb45]
    have hR4_irr : Irreducible R4 := by
      refine ⟨fun hu => hRirr.not_isUnit (hR4 ▸ hu.map emb45), fun a b hab => ?_⟩
      have hmul : R = emb45 a * emb45 b := by rw [← hR4, hab, map_mul]
      rcases hRirr.isUnit_or_isUnit hmul with ⟨v, hv⟩ | ⟨v, hv⟩
      · left
        refine ⟨⟨a, ev4 v.inv, ?_, ?_⟩, rfl⟩
        · rw [← hev_emb a, ← map_mul, ← hv, Units.val_inv, map_one]
        · rw [← hev_emb a, ← map_mul, ← hv, Units.inv_val, map_one]
      · right
        refine ⟨⟨b, ev4 v.inv, ?_, ?_⟩, rfl⟩
        · rw [← hev_emb b, ← map_mul, ← hv, Units.val_inv, map_one]
        · rw [← hev_emb b, ← map_mul, ← hv, Units.inv_val, map_one]
    have hR4_p : (Ideal.span {R4} : Ideal Poly4_0).IsPrime := (Ideal.span_singleton_prime hR4_irr.ne_zero).mpr hR4_irr.prime
    have hker : RingHom.ker ((Ideal.Quotient.mkₐ BaseField (Ideal.span {R4})).comp ev4).toRingHom =
        Ideal.span {R, G5} := by
      apply le_antisymm
      · intro f hf
        obtain ⟨hfz, hdG⟩ := forget_G5 f
        obtain ⟨f4, hf4⟩ := exists_emb45_of_isZFree5 hfz
        have hfev : ev4 f = f4 := by
          obtain ⟨t, ht⟩ := hdG
          have := congrArg ev4 (show f = emb45 f4 + G5 * t by rw [hf4, ← ht]; ring)
          rw [map_add, map_mul, hev_emb, show ev4 G5 = 0 by simp [ev4, G5], zero_mul, add_zero] at this
          exact this
        have hf0 : Ideal.Quotient.mk (Ideal.span {R4}) (ev4 f) = 0 := RingHom.mem_ker.mp hf
        rw [hfev] at hf0
        have hf4_in : f4 ∈ Ideal.span {R4} := Ideal.Quotient.eq_zero_iff_mem.mp hf0
        obtain ⟨q4, hq4⟩ := Ideal.mem_span_singleton.mp hf4_in
        have hlow_in : lower5 f ∈ Ideal.span {R, G5} := by
          rw [← hf4, hq4, map_mul, hR4]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
        have hG_in : G5 ∈ Ideal.span {R, G5} := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
        have := Ideal.add_mem _ (Ideal.mem_of_dvd _ hdG hG_in) hlow_in; rwa [sub_add_cancel] at this
      · rw [Ideal.span_le]; rintro x (hx | hx)
        · rw [hx]; change Ideal.Quotient.mk _ (ev4 R) = 0
          rw [← hR4, hev_emb, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton_self R4
        · rw [hx]; change Ideal.Quotient.mk _ (ev4 G5) = 0; simp [ev4, G5]
    rw [← hker]; let _ := hR4_p; exact RingHom.ker_isPrime _
  have hS'_not_RG5 : S' ∉ (Ideal.span {R, G5} : Ideal Poly5s) := fun h => by
    rw [Ideal.mem_span_pair] at h; obtain ⟨a, b, hab⟩ := h
    have hlow := congrArg lower5 hab
    rw [map_add, map_mul, map_mul, lower5_fixed hS'Z, lower5_fixed hRZ, lower5_G5, mul_zero, add_zero] at hlow
    exact hndvd ⟨lower5 a, by rw [← hlow, mul_comm]⟩
  have hS'_reg_RG5 : IsLeftRegular (Ideal.Quotient.mk (Ideal.span {R, G5}) S') := by
    have : IsDomain (Poly5s ⧸ (Ideal.span {R, G5} : Ideal Poly5s)) := Ideal.Quotient.isDomain _
    intro a b hab; exact mul_left_cancel₀ (mt Ideal.Quotient.eq_zero_iff_mem.mp hS'_not_RG5) hab
  have hR_prime : (Ideal.span {R} : Ideal Poly5s).IsPrime := (Ideal.span_singleton_prime hRirr.ne_zero).mpr hRirr.prime
  have hS'_not_R : S' ∉ (Ideal.span {R} : Ideal Poly5s) := fun h => hndvd (Ideal.mem_span_singleton.mp h)
  have hS'_reg_R : IsLeftRegular (Ideal.Quotient.mk (Ideal.span {R}) S') := by
    have : IsDomain (Poly5s ⧸ (Ideal.span {R} : Ideal Poly5s)) := Ideal.Quotient.isDomain _
    intro a b hab; exact mul_left_cancel₀ (mt Ideal.Quotient.eq_zero_iff_mem.mp hS'_not_R) hab
  have hdim_G5 : DimLE5 (Ideal.span {G5}) 4 := by simpa using dimLE5_after_section hG5_reg dimLE5_bot
  have hdim_RG5 : DimLE5 (Ideal.span {R, G5}) 3 := by
    have h1 := dimLE5_after_section hR_reg_G5 hdim_G5
    rwa [← Ideal.span_union, Set.singleton_union, Set.pair_comm] at h1
  have hdim_CI : DimLE5 (staticCI5 R S') 2 := by
    have h1 := dimLE5_after_section hS'_reg_RG5 hdim_RG5
    have heq : Ideal.span {R, G5} ⊔ Ideal.span {S'} = staticCI5 R S' := by
      unfold staticCI5; rw [← Ideal.span_union]; congr 1; ext x; simp [or_comm, or_left_comm]
    rwa [heq] at h1
  have hdim_R : DimLE5 (Ideal.span {R}) 4 := by simpa using dimLE5_after_section hR_reg_bot dimLE5_bot
  have hdim_RS : DimLE5 (Ideal.span {R, S'}) 3 := by
    have h1 := dimLE5_after_section hS'_reg_R hdim_R
    rwa [← Ideal.span_union, Set.singleton_union] at h1
  have hbot5 : (MvPolynomial.affineHilbertPolynomial (⊥ : Ideal Poly5s)).natDegree = 5 := by
    let g := Ideal.Quotient.mkₐ BaseField (⊥ : Ideal Poly5s)
    letI : Algebra Poly5s (Poly5s ⧸ (⊥ : Ideal Poly5s)) := g.toRingHom.toAlgebra
    have hgf : Module.Finite Poly5s (Poly5s ⧸ (⊥ : Ideal Poly5s)) :=
      Module.Finite.of_surjective (Algebra.linearMap _ _) Ideal.Quotient.mk_surjective
    simpa [Nat.card_fin] using MvPolynomial.natDegree_affineHilbertPolynomial_eq_card_of_finite_of_injective
      g hgf (fun a b hab => sub_eq_zero.mp (Ideal.mem_bot.mp (Ideal.Quotient.eq.mp hab)))
  have hRG5_dim3 : (MvPolynomial.affineHilbertPolynomial (Ideal.span {R, G5} : Ideal Poly5s)).natDegree = 3 := by
    have hG5_min : ((⊥ : Ideal Poly5s) ⊔ Ideal.span {G5}).IsMinimalPrime (Ideal.span {G5}) := by
      rw [bot_sup_eq]; exact ⟨⟨hG5_prime, le_rfl⟩, fun _ hQ _ => hQ.2⟩
    have hG5_dim4 := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one
      (P := (⊥ : Ideal Poly5s)) (show G5 ∉ (⊥ : Ideal Poly5s) from fun h => MvPolynomial.X_ne_zero 4 (Ideal.mem_bot.mp h)) hG5_min
    have hRG5_min : (Ideal.span {G5} ⊔ Ideal.span {R}).IsMinimalPrime (Ideal.span {R, G5}) := by
      rw [← Ideal.span_union, Set.singleton_union, Set.pair_comm]; exact ⟨⟨hRG5_prime, le_rfl⟩, fun _ hQ _ => hQ.2⟩
    have hRG5_d := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hR_not_G5 hRG5_min
    omega
  refine ⟨hdim_CI, hdim_RS, ?_, ?_, ?_⟩
  · intro A hAmin
    have heq : Ideal.span {R, G5} ⊔ Ideal.span {S'} = staticCI5 R S' := by
      unfold staticCI5; rw [← Ideal.span_union]; congr 1; ext x; simp [or_comm, or_left_comm]
    have hadd := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hS'_not_RG5 (heq ▸ hAmin)
    omega
  · intro cs hcs_ch hR0 hS'1 hG4
    have hcut3 := properCut5_poly5_BJ cs (Ideal.span {R, G5}) {2, 3} 1 (by decide) (by simpa using hdim_RG5) S' hS'1 hS'_reg_RG5
    have hcut2 := properCut5_poly5_BJ cs (Ideal.span {G5}) {1, 2, 3} 0 (by decide) (by simpa using hdim_G5) R hR0 hR_reg_G5
    have hcut1 := properCut5_poly5_BJ cs ⊥ {0, 1, 2, 3} 4 (by decide) (by simpa using dimLE5_bot) G5 hG4 hG5_reg
    have heq3 : Ideal.span {R, G5} ⊔ Ideal.span {S'} = staticCI5 R S' := by
      unfold staticCI5; rw [← Ideal.span_union]; congr 1; ext x; simp [or_comm, or_left_comm]
    have heq2 : Ideal.span {G5} ⊔ Ideal.span {R} = Ideal.span {R, G5} := by rw [← Ideal.span_union, Set.singleton_union, Set.pair_comm]
    rw [heq3, show insert (1 : Fin 5) ({2, 3} : Finset (Fin 5)) = {1, 2, 3} by decide] at hcut3
    rw [heq2, show insert (0 : Fin 5) ({1, 2, 3} : Finset (Fin 5)) = {0, 1, 2, 3} by decide] at hcut2
    rw [bot_sup_eq, show insert (4 : Fin 5) ({0, 1, 2, 3} : Finset (Fin 5)) = Finset.univ by decide] at hcut1
    exact (hcut3.trans (hcut2.trans hcut1)).trans (le_of_eq (mixedDeg5_bot_eq_I5 cs hcs_ch))
  · intro cs hcs_ch hR0 hS'1
    have hcut2 := properCut5_poly5_BJ cs (Ideal.span {R}) {2, 3, 4} 1 (by decide) (by simpa using hdim_R) S' hS'1 hS'_reg_R
    have hcut1 := properCut5_poly5_BJ cs ⊥ {1, 2, 3, 4} 0 (by decide) (by simpa using dimLE5_bot) R hR0 hR_reg_bot
    have heq2 : Ideal.span {R} ⊔ Ideal.span {S'} = Ideal.span {R, S'} := by rw [← Ideal.span_union, Set.singleton_union]
    rw [heq2, show insert (1 : Fin 5) ({2, 3, 4} : Finset (Fin 5)) = {1, 2, 3, 4} by decide] at hcut2
    rw [bot_sup_eq, show insert (0 : Fin 5) ({1, 2, 3, 4} : Finset (Fin 5)) = Finset.univ by decide] at hcut1
    exact (hcut2.trans hcut1).trans (le_of_eq (mixedDeg5_bot_eq_I5 cs hcs_ch))

lemma zFreePart5_minPrime_of_staticCI5 {R S' : Poly5s} (hRZ : IsZFree5 R) (hS'Z : IsZFree5 S')
    {A : Ideal Poly5s} (hAmin : (staticCI5 R S').IsMinimalPrime A) :
    (Ideal.span {R, S'}).IsMinimalPrime (zFreePart5 A) := by
  have hG : G5 ∈ A := hAmin.1.2 (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
  obtain ⟨hzp, hzf, _⟩ := zFreePart5_isPrime_and_dim hAmin.isPrime hG
  refine ⟨⟨hzp, Ideal.span_le.mpr ?_⟩, fun Q hQ hQle => ?_⟩
  · rintro _ (rfl | rfl)
    · exact mem_zFreePart5_of_zfree (hAmin.1.2 (Ideal.subset_span (Set.mem_insert _ _))) hRZ
    · exact mem_zFreePart5_of_zfree (hAmin.1.2 (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))) hS'Z
  · -- `Q ⊔ ⟨G5⟩ ≤ A`, pick a minimal prime `B` of `Q ⊔ ⟨G5⟩` with `B ≤ A`; then `staticCI5 R S' ≤ B ≤ A`, so `B = A`!
    have hQG_le : Q ⊔ Ideal.span {G5} ≤ A := sup_le (hQle.trans (zFreePart5_le A)) ((Ideal.span_singleton_le_iff_mem _).mpr hG)
    have hCI_le : staticCI5 R S' ≤ Q ⊔ Ideal.span {G5} := by
      rw [staticCI5, Ideal.span_le]
      rintro _ (rfl | rfl | rfl)
      · exact Ideal.mem_sup_left (hQ.2 (Ideal.subset_span (Set.mem_insert _ _)))
      · exact Ideal.mem_sup_left (hQ.2 (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
      · exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
    have hQ_eq : zFreePart5 A ≤ Q := by
      -- Since `Q` is prime, `Q ≤ zFreePart5 A`, and `Q ⊔ ⟨G5⟩ ≤ A` with `G5 ∉ Q` (since `G5 ∉ zFreePart5 A`):
      -- `dim(Q ⊔ ⟨G5⟩) = dim(Q) - 1`, while `B` minimal over `Q ⊔ ⟨G5⟩` contained in `A` gives `B = A` (`dim A = dim Q - 1`),
      -- so `dim Q = dim A + 1 = dim (zFreePart5 A)`! Since `Q ≤ zFreePart5 A` are BOTH primes of equal dimension, `Q = zFreePart5 A`!
      have hG_not_Q : G5 ∉ Q := fun hGQ => by
        have hG_z : G5 ∈ zFreePart5 A := hQle hGQ
        -- `zFreePart5 A` cannot contain `G5` since `zFreePart5 A < A`!
        have hne : zFreePart5 A ≠ A := fun heq => by
          have := (zFreePart5_isPrime_and_dim hAmin.isPrime hG).2.2; rw [heq] at this; omega
        exact hne (le_antisymm (zFreePart5_le A) (by
          conv_lhs => rw [← zFreePart5_sup_G5 hG]
          exact sup_le le_rfl ((Ideal.span_singleton_le_iff_mem _).mpr hG_z)))
      haveI := hAmin.isPrime
      haveI : Q.IsPrime := hQ.1
      obtain ⟨B, hBmin, hBA⟩ := Ideal.exists_minimalPrimes_le hQG_le
      have hBA_eq : B = A := le_antisymm hBA (hAmin.2 ⟨hBmin.isPrime, hCI_le.trans hBmin.1.2⟩ hBA)
      have hadd := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one (P := Q) hG_not_Q (hBA_eq ▸ hBmin)
      have hdim_z := (zFreePart5_isPrime_and_dim hAmin.isPrime hG).2.2
      by_contra hnot
      obtain ⟨x, hxZ, hxQ⟩ := Set.exists_of_ssubset (lt_of_le_of_ne hQle fun h => hnot h.ge)
      have hcut := (MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
        hQ.1 hxQ (b := x.totalDegree) le_rfl).1
      have hle := MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le (sup_le hQle ((Ideal.span_singleton_le_iff_mem _).mpr hxZ))
      omega
    exact hQ_eq

lemma trueWeightLT5_peel_pderiv {R : Poly5s} {k M : ℕ} (hwt : TrueWeightLT5 R k M)
    {I : Ideal Poly5s} (hI : I.IsPrime) {B J : ℕ} (hBp : B < p7000)
    (hR_ne : R ≠ 0) (hRI : R ∈ I) (hR_cap : HasCap5BJ R B J 0) :
    (∀ d : ℕ, varCoeff5 3 d R ∈ I) ∨
      ∃ R_ode : Poly5s, R_ode ∈ I ∧ sep3 R_ode ∉ I ∧ HasCap5BJ R_ode B J 0 ∧
        1 ≤ R_ode.degreeOf 3 ∧ IsZFree5 R_ode ∧ TrueWeightLT5 R_ode k M := by
  classical
  by_cases hall : ∀ d : ℕ, varCoeff5 3 d R ∈ I
  · exact Or.inl hall
  · right
    obtain ⟨R0, cR, hcR_ne, hR_eq, hR0_wt⟩ := hwt
    have hex : ∃ d ∈ Finset.range (R.degreeOf 3 + 1), varCoeff5 3 d R ∉ I := by
      push Not at hall; obtain ⟨d, hd⟩ := hall
      refine ⟨d, Finset.mem_range.mpr ?_, hd⟩
      by_contra hgt
      have h0 : varCoeff5 3 d R = 0 := by
        ext u; rw [MvPolynomial.coeff_zero, coeff_varCoeff5]
        split_ifs with hu0
        · apply MvPolynomial.notMem_support_iff.mp; intro hmem
          have hle : (u + Finsupp.single (3 : Fin 5) d) 3 ≤ R.degreeOf 3 := by
            rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 5 →₀ ℕ => s 3) hmem
          simp [hu0] at hle; omega
        · rfl
      exact hd (h0 ▸ I.zero_mem)
    let Sbad := (Finset.range (R.degreeOf 3 + 1)).filter fun d => varCoeff5 3 d R ∉ I
    have hSbad_ne : Sbad.Nonempty := by obtain ⟨d, h1, h2⟩ := hex; exact ⟨d, Finset.mem_filter.mpr ⟨h1, h2⟩⟩
    let dmax := Sbad.max' hSbad_ne
    have hdmax_mem : dmax ∈ Sbad := Finset.max'_mem Sbad hSbad_ne
    have hdmax_not : varCoeff5 3 dmax R ∉ I := (Finset.mem_filter.mp hdmax_mem).2
    have hdmax_le : dmax ≤ R.degreeOf 3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hdmax_mem).1)
    let R0_trunc : MvPolynomial (Fin 5) L := ∑ u ∈ R0.support.filter (fun u => u 3 ≤ dmax), MvPolynomial.monomial u (R0.coeff u)
    let g0 : Poly5s := ∑ d ∈ Finset.range (dmax + 1), varCoeff5 3 d R * MvPolynomial.X 3 ^ d
    have hg0_eq : g0 = MvPolynomial.C cR * embedL5 R0_trunc := by
      have hcoeff_R0 : ∀ u : Fin 5 →₀ ℕ, (MvPolynomial.C cR * embedL5 R0_trunc).coeff u =
          if u 3 ≤ dmax then R.coeff u else 0 := by
        intro u
        have hemb_coeff : ∀ q : MvPolynomial (Fin 5) L,
            (embedL5 q).coeff u = if u 4 = 0 then
              ∑ v ∈ q.support.filter (fun v => v 0 = u 0 ∧ v 1 = u 1 ∧ v 2 = u 2 ∧ v 3 = u 3),
                algebraMap L BaseField (q.coeff v) * (algebraMap (Polynomial L) BaseField Polynomial.X) ^ (v 4)
            else 0 := fun q => by
          conv_lhs => rw [← q.support_sum_monomial_coeff, map_sum, MvPolynomial.coeff_sum]
          have hmon : ∀ v : Fin 5 →₀ ℕ, (embedL5 (MvPolynomial.monomial v (q.coeff v))).coeff u =
              if u 4 = 0 ∧ v 0 = u 0 ∧ v 1 = u 1 ∧ v 2 = u 2 ∧ v 3 = u 3 then
                algebraMap L BaseField (q.coeff v) * (algebraMap (Polynomial L) BaseField Polynomial.X) ^ (v 4)
              else 0 := fun v => by
            rw [MvPolynomial.monomial_eq, map_mul, embedL5, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
              Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
              Fin.prod_univ_five, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, map_pow]
            simp only [MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
            let m' : Fin 5 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![v 0, v 1, v 2, v 3, 0]
            have heq_mon : MvPolynomial.C (algebraMap L BaseField (q.coeff v)) *
                (MvPolynomial.X 0 ^ v 0 * MvPolynomial.X 1 ^ v 1 * MvPolynomial.X 2 ^ v 2 * MvPolynomial.X 3 ^ v 3 *
                  MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X) ^ v 4) =
                MvPolynomial.monomial m' (algebraMap L BaseField (q.coeff v) *
                  (algebraMap (Polynomial L) BaseField Polynomial.X) ^ v 4) := by
              rw [MvPolynomial.monomial_eq, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
                Fin.prod_univ_five]
              simp only [m', Finsupp.equivFunOnFinite_symm_apply_apply,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
                Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, pow_zero, mul_one, map_mul, map_pow]
              ring
            rw [heq_mon, MvPolynomial.coeff_monomial]
            have hiff : m' = u ↔ u 4 = 0 ∧ v 0 = u 0 ∧ v 1 = u 1 ∧ v 2 = u 2 ∧ v 3 = u 3 := by
              constructor
              · rintro rfl; simp [m']
              · rintro ⟨h4, h0, h1, h2, h3⟩; ext j; fin_cases j <;> simp [m', h0, h1, h2, h3, h4]
            by_cases h : m' = u
            · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
            · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
          simp_rw [hmon]
          split_ifs with hu4
          · rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun v _ => by simp [hu4]
          · exact Finset.sum_eq_zero fun v _ => by simp [hu4]
        rw [MvPolynomial.coeff_C_mul, hemb_coeff R0_trunc, hR_eq, MvPolynomial.coeff_C_mul, hemb_coeff R0]
        have hsupp_trunc : R0_trunc.support = R0.support.filter (fun v => v 3 ≤ dmax) := by
          ext v; rw [Finset.mem_filter, MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff]
          dsimp only [R0_trunc]; rw [MvPolynomial.coeff_sum]; simp_rw [MvPolynomial.coeff_monomial]
          by_cases hv : v ∈ R0.support ∧ v 3 ≤ dmax
          · rw [Finset.sum_eq_single v]
            · simp [MvPolynomial.mem_support_iff.mp hv.1, hv.2]
            · intro w _ hne; exact ite_eq_right hne
            · intro hni; exact (hni (Finset.mem_filter.mpr hv)).elim
          · rw [Finset.sum_eq_zero fun w hw => ite_eq_right fun h => by subst h; exact hv (Finset.mem_filter.mp hw)]
            constructor
            · intro h; exact (h rfl).elim
            · rintro ⟨h1, h2⟩; exact (hv ⟨MvPolynomial.mem_support_iff.mpr h1, h2⟩).elim
        have hcoeff_trunc : ∀ v ∈ R0_trunc.support, R0_trunc.coeff v = R0.coeff v := fun v hv => by
          dsimp only [R0_trunc]; rw [MvPolynomial.coeff_sum]; simp_rw [MvPolynomial.coeff_monomial]
          rw [Finset.sum_eq_single v]
          · simp
          · intro w _ hne; exact ite_eq_right hne
          · intro hni; exact (hni (hsupp_trunc ▸ hv)).elim
        by_cases hu4 : u 4 = 0
        · simp only [hu4, ite_true]
          by_cases hu3 : u 3 ≤ dmax
          · simp only [hu3, ite_true]
            congr 1
            have hfilt : R0_trunc.support.filter (fun v => v 0 = u 0 ∧ v 1 = u 1 ∧ v 2 = u 2 ∧ v 3 = u 3) =
                R0.support.filter (fun v => v 0 = u 0 ∧ v 1 = u 1 ∧ v 2 = u 2 ∧ v 3 = u 3) := by
              rw [hsupp_trunc]; ext v; simp only [Finset.mem_filter]; constructor
              · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
              · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.2.2.2 ▸ hu3⟩, h2⟩
            rw [hfilt]; refine Finset.sum_congr rfl fun v hv => ?_
            rw [hcoeff_trunc v (hsupp_trunc ▸ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2.2.2.2 ▸ hu3⟩)]
          · simp only [hu3, ite_false]
            rw [Finset.sum_eq_zero fun v hv => by
              exfalso; rw [Finset.mem_filter, hsupp_trunc, Finset.mem_filter] at hv; omega, mul_zero]
        · simp [hu4]
      ext u; rw [hcoeff_R0 u]; dsimp only [g0]; rw [MvPolynomial.coeff_sum]
      have hterm : ∀ d, (varCoeff5 3 d R * MvPolynomial.X 3 ^ d).coeff u = if u 3 = d then R.coeff u else 0 := fun d => by
        rw [MvPolynomial.X_pow_eq_monomial, mul_comm, MvPolynomial.coeff_monomial_mul', one_mul]
        split_ifs with hle hEq
        · rw [coeff_varCoeff5, ite_eq_left (by simp [hEq])]
          congr 1; ext j; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hj : (3 : Fin 5) = j
          · subst hj; rw [ite_eq_left rfl]; omega
          · rw [ite_eq_right hj]; omega
        · rw [coeff_varCoeff5, ite_eq_right (by have := hle 3; simp at this ⊢; omega)]
        · exfalso; apply hle; intro j; simp only [Finsupp.single_apply]
          split_ifs with hj
          · subst hj; omega
          · exact Nat.zero_le _
        · rfl
      simp_rw [hterm]
      split_ifs with hu3
      · rw [Finset.sum_eq_single (u 3)]
        · simp
        · intro d _ hd; rw [ite_eq_right (Ne.symm hd)]
        · intro hni; exact (hni (Finset.mem_range.mpr (by omega))).elim
      · exact Finset.sum_eq_zero fun d hd => ite_eq_right (by rw [Finset.mem_range] at hd; omega)
    -- Now pick the maximal `r < dmax` with `(pderiv 3)^[r] g0 ∈ I`, just as in `peel_or_pderiv_not_mem`!
    have hg0_I : g0 ∈ I := by
      have hdiff : R - g0 = ∑ d ∈ (Finset.range (R.degreeOf 3 + 1)).filter (fun d => dmax < d),
          varCoeff5 3 d R * MvPolynomial.X 3 ^ d := by
        have hsplit : Finset.range (R.degreeOf 3 + 1) =
            Finset.range (dmax + 1) ∪ (Finset.range (R.degreeOf 3 + 1)).filter (fun d => dmax < d) := by
          ext d; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]; omega
        have hdisj : Disjoint (Finset.range (dmax + 1)) ((Finset.range (R.degreeOf 3 + 1)).filter (fun d => dmax < d)) := by
          rw [Finset.disjoint_left]; intro d h1 h2; rw [Finset.mem_range] at h1; rw [Finset.mem_filter] at h2; omega
        conv_lhs => rw [eq_sum_varCoeff5 3 R, hsplit, Finset.sum_union hdisj]
        dsimp only [g0]; abel
      have htail : R - g0 ∈ I := by
        rw [hdiff]; refine Ideal.sum_mem I fun d hd => Ideal.mul_mem_right _ I ?_
        by_contra hnot; exact (not_le_of_gt (Finset.mem_filter.mp hd).2) (Finset.le_max' Sbad d (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd).1, hnot⟩))
      have := I.sub_mem hRI htail; rwa [sub_sub_cancel] at this
    have hdmax_pos : 1 ≤ dmax := by
      by_contra h0; have hd0 : dmax = 0 := by omega
      simp only [g0, hd0, Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one] at hg0_I
      rw [hd0] at hdmax_not
      exact hdmax_not hg0_I
    have hdmax_lt : dmax < p7000 := by
      have hle : R.degreeOf 3 ≤ B := by
        rw [MvPolynomial.degreeOf_eq_sup]; refine Finset.sup_le fun m hm => ?_
        have hbox := hR_cap m hm; simp only [Support5BJ, Set.mem_ofPred_eq] at hbox; omega
      omega
    have htop_not : (MvPolynomial.pderiv 3)^[dmax] g0 ∉ I := by
      have hpd_pow : ∀ (r d : ℕ) (c : Poly5s), IsFree5 3 c →
          (MvPolynomial.pderiv 3)^[r] (c * MvPolynomial.X 3 ^ d) =
            if r ≤ d then MvPolynomial.C ((d.descFactorial r : ℕ) : BaseField) * c * MvPolynomial.X 3 ^ (d - r) else 0 := by
        intro r; induction r with
        | zero => intro d c _; simp
        | succ r ih =>
          intro d c hc; rw [Function.iterate_succ_apply', ih d c hc]; split_ifs with h1 h2
          · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
              MvPolynomial.pderiv_C, isFree5_pderiv_eq_zero hc, mul_zero, mul_zero, add_zero, mul_zero, add_zero,
              MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one, Nat.descFactorial_succ, Nat.cast_mul,
              map_mul, show d - r - 1 = d - (r + 1) by omega]; simp only [map_natCast]; ring
          · have : d = r := by omega
            subst this; rw [Nat.sub_self, pow_zero, mul_one, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
              MvPolynomial.pderiv_C, isFree5_pderiv_eq_zero hc, mul_zero, mul_zero, add_zero]
          · omega
          · rw [map_zero]
      have hpd_sum : ∀ (r : ℕ) (s : Finset ℕ) (F : ℕ → Poly5s),
          (MvPolynomial.pderiv 3)^[r] (∑ d ∈ s, F d) = ∑ d ∈ s, (MvPolynomial.pderiv 3)^[r] (F d) := by
        intro r; induction r with | zero => intro _ _; simp | succ r ih => intro s F; rw [Function.iterate_succ_apply', ih, map_sum]; simp_rw [← Function.iterate_succ_apply']
      have htop : (MvPolynomial.pderiv 3)^[dmax] g0 = MvPolynomial.C ((dmax.factorial : ℕ) : BaseField) * varCoeff5 3 dmax R := by
        dsimp only [g0]; rw [hpd_sum, Finset.sum_eq_single dmax]
        · rw [hpd_pow dmax dmax _ (isFree5_varCoeff5 3 dmax R), ite_eq_left le_rfl, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
        · intro d hd hne; rw [hpd_pow dmax d _ (isFree5_varCoeff5 3 d R), ite_eq_right (by rw [Finset.mem_range] at hd; omega)]
        · intro hni; exact (hni (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim
      rw [htop]; intro hmem
      have hu : IsUnit (MvPolynomial.C ((dmax.factorial : ℕ) : BaseField) : Poly5s) :=
        (isUnit_iff_ne_zero.mpr (factorial_ne_zero_baseField hdmax_lt)).map MvPolynomial.C
      exact hdmax_not ((hI.mem_or_mem hmem).resolve_left fun h => hI.ne_top (Ideal.eq_top_of_isUnit_mem I h hu))
    let Sgood := (Finset.range dmax).filter fun r => (MvPolynomial.pderiv 3)^[r] g0 ∈ I
    have h0_mem : 0 ∈ Sgood := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa using hg0_I⟩
    let rmax := Sgood.max' ⟨0, h0_mem⟩
    have hrmax_mem := Finset.max'_mem Sgood ⟨0, h0_mem⟩
    have hrmax_lt : rmax < dmax := Finset.mem_range.mp (Finset.mem_filter.mp hrmax_mem).1
    have hrmax_I : (MvPolynomial.pderiv 3)^[rmax] g0 ∈ I := (Finset.mem_filter.mp hrmax_mem).2
    have hpd_not : MvPolynomial.pderiv 3 ((MvPolynomial.pderiv 3)^[rmax] g0) ∉ I := by
      rw [← Function.iterate_succ_apply' (MvPolynomial.pderiv 3) rmax g0]
      change (MvPolynomial.pderiv 3)^[rmax + 1] g0 ∉ I
      by_cases hlast : rmax + 1 = dmax
      · rw [hlast]; exact htop_not
      · intro hmem; exact (not_lt_of_ge (Finset.le_max' Sgood (rmax + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmem⟩))) (Nat.lt_succ_self _)
    have hsep_not : sep3 ((MvPolynomial.pderiv 3)^[rmax] g0) ∉ I := fun hmem => by
      unfold sep3 at hmem
      have hu : IsUnit (MvPolynomial.C (6 : BaseField)⁻¹ : Poly5s) := (isUnit_iff_ne_zero.mpr (inv_ne_zero six_ne_zero_baseField)).map MvPolynomial.C
      exact hpd_not ((hI.mem_or_mem hmem).resolve_left fun h => hI.ne_top (Ideal.eq_top_of_isUnit_mem I h hu))
    have hg0_cap : HasCap5BJ g0 B J 0 := fun m hm => by
      have hsub : g0.support ⊆ R.support := fun u hu => by
        rw [MvPolynomial.mem_support_iff] at hu ⊢; intro hR0'; apply hu; rw [MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun d _ => ?_
        rw [MvPolynomial.X_pow_eq_monomial, mul_comm, MvPolynomial.coeff_monomial_mul', one_mul]
        split_ifs with hle
        · rw [coeff_varCoeff5]
          split_ifs
          · have heq : u - Finsupp.single 3 d + Finsupp.single 3 d = u := by
              ext t; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
              by_cases ht : (3 : Fin 5) = t
              · subst ht; rw [ite_eq_left rfl]; have := hle 3; simp at this; omega
              · rw [ite_eq_right ht]; omega
            rw [heq, hR0']
          · rfl
        · rfl
      exact hR_cap m (hsub hm)
    have hbox_iter : ∀ r, HasCap5BJ ((MvPolynomial.pderiv 3)^[r] g0) B J 0 := by
      intro r; induction r with
      | zero => exact hg0_cap
      | succ r ih => rw [Function.iterate_succ_apply']; intro m hm; have hx := ih _ (Box5.pd_mem 3 hm); simp only [Support5BJ, Set.mem_ofPred_eq] at hx ⊢; simp at hx; omega
    have hdeg_pos : 1 ≤ ((MvPolynomial.pderiv 3)^[rmax] g0).degreeOf 3 := by
      by_contra h0
      have hfr : IsFree5 3 ((MvPolynomial.pderiv 3)^[rmax] g0) := fun m hm => by
        have hle : m 3 ≤ ((MvPolynomial.pderiv 3)^[rmax] g0).degreeOf 3 := by
          rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 5 →₀ ℕ => s 3) hm
        omega
      rw [isFree5_pderiv_eq_zero hfr] at hpd_not; exact hpd_not I.zero_mem
    have hwt_iter : TrueWeightLT5 ((MvPolynomial.pderiv 3)^[rmax] g0) k M := by
      have hpderiv_emb : ∀ q : MvPolynomial (Fin 5) L, MvPolynomial.pderiv 3 (embedL5 q) = embedL5 (MvPolynomial.pderiv 3 q) := fun q => by
        induction q using MvPolynomial.induction_on with
        | C a => simp [embedL5]
        | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
        | mul_X a i ha =>
          rw [map_mul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
            map_add, map_mul, map_mul, ha]; congr 1; fin_cases i <;> simp [embedL5, MvPolynomial.pderiv_X]
      have hcomm : ∀ r q, (MvPolynomial.pderiv 3)^[r] (MvPolynomial.C cR * embedL5 q) =
          MvPolynomial.C cR * embedL5 ((MvPolynomial.pderiv 3)^[r] q) := by
        intro r; induction r with
        | zero => intro q; rfl
        | succ r ih =>
          intro q; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih q, Derivation.leibniz,
            smul_eq_mul, smul_eq_mul, MvPolynomial.pderiv_C, mul_zero, add_zero, hpderiv_emb]
      have hwt_trunc : ∀ u ∈ R0_trunc.support, u 4 + k * u 0 + (k - 1) * u 1 + (k - 2) * u 2 + (k - 3) * u 3 < M := fun u hu => by
        have hsub : R0_trunc.support ⊆ R0.support := fun v hv => by
          dsimp only [R0_trunc] at hv; rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hv
          by_contra hni; apply hv; refine Finset.sum_eq_zero fun w hw => ?_
          rw [MvPolynomial.coeff_monomial, if_neg (fun (h : w = v) => hni (h ▸ (Finset.mem_filter.mp hw).1))]
        exact hR0_wt u (hsub hu)
      have hwt_pd : ∀ r, ∀ u ∈ ((MvPolynomial.pderiv 3)^[r] R0_trunc).support,
          u 4 + k * u 0 + (k - 1) * u 1 + (k - 2) * u 2 + (k - 3) * u 3 < M := by
        intro r; induction r with
        | zero => exact hwt_trunc
        | succ r ih =>
          intro u hu; rw [Function.iterate_succ_apply'] at hu
          have hmem : u + Finsupp.single 3 1 ∈ ((MvPolynomial.pderiv 3)^[r] R0_trunc).support := by
            rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hu
            exact MvPolynomial.mem_support_iff.mpr fun h => hu (by simp [h])
          have h := ih _ hmem
          simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ite_false, ite_true, add_zero] at h
          rw [Nat.mul_add, mul_one] at h; omega
      exact ⟨(MvPolynomial.pderiv 3)^[rmax] R0_trunc, cR, hcR_ne, hg0_eq ▸ hcomm rmax R0_trunc, hwt_pd rmax⟩
    exact ⟨(MvPolynomial.pderiv 3)^[rmax] g0, hrmax_I, hsep_not, hbox_iter rmax, hdeg_pos,
      isZFree5_of_hasCap5BJ (hbox_iter rmax), hwt_iter⟩

/-- Weight `wt5 J Crv ∈ {1, 2}` for minimal primes `Crv` of `locus5 A R_ode j`. -/
def wt5 (J Crv : Ideal Poly5s) : ℕ :=
  if h : J.IsMinimalPrime Crv then if (2 : ℕ∞) ≤ LengthAt5 J Crv h.isPrime then 2 else 1 else 1

/-- Exceptional point on a `flow3 R_ode`-invariant minimal curve of `oldLocus5 A R_ode j`. -/
def exceptional5 (A : Ideal Poly5s) (R_ode : Poly5s) (j : ℕ) (pt : Fin 5 → BaseField) : Prop :=
  ∃ Crv : Ideal Poly5s, (oldLocus5 A R_ode j).IsMinimalPrime Crv ∧
    (∀ f ∈ Crv, flow3 R_ode f ∈ Crv) ∧ Crv ≤ pointKer5 pt

/-- Exact weighted curve-degree sum on `locus5 A R_ode j` bounded by `mixedDeg5 cs_mix (zFreePart5 A) {2, 3, 4}`. -/
lemma sum_degrees_A4 {P Q : Cap5} (hChP : Chamber5 P) (hChQ : Chamber5 Q) (hb : 1 ≤ P.1) (hj : 3 ≤ P.2.1)
    {A : Ideal Poly5s} (hAp : A.IsPrime) (hG : G5 ∈ A)
    (hA_dim : (MvPolynomial.affineHilbertPolynomial A).natDegree = 2)
    {R_ode : Poly5s} (hOde_cap : HasCap5BJ R_ode P.1 P.2.1 0)
    (hOde_A : R_ode ∈ A) (hsep_not : sep3 R_ode ∉ A)
    {j : ℕ} (hproper : raised3 R_ode j ∉ active5 A R_ode) :
    let cs_mix : Fin 5 → Class5 := ![(P, 0), (Q, 0), tilt5 P, high5 P, scaleClass5 (j + 2) (high5 P)]
    ∑ Crv ∈ (locus5 A R_ode j).minimalPrimesFinset, (wt5 (locus5 A R_ode j) Crv : ℚ) * curveDeg5 Crv (high5 P)
      ≤ mixedDeg5 cs_mix (zFreePart5 A) {2, 3, 4} := by
  classical
  let cs_mix : Fin 5 → Class5 := ![(P, 0), (Q, 0), tilt5 P, high5 P, scaleClass5 (j + 2) (high5 P)]
  have hOdeZ : IsZFree5 R_ode := isZFree5_of_hasCap5BJ hOde_cap
  have hcs_ch : ∀ i, Chamber5 (cs_mix i).1 := fun i => by
    fin_cases i
    · exact hChP
    · exact hChQ
    · exact chamber5_add hChP chamber5_ray5
    · exact hChP
    · exact chamber5_scale hChP (j + 2)
  have hP1 : 3 ≤ P.1 := by unfold Chamber5 at hChP; omega
  have hcs_cov : CoversCoords5 cs_mix := by
    refine ⟨⟨2, by simp [cs_mix, tilt5, addCap5, ray5]⟩,
      ⟨2, by simp [cs_mix, tilt5, addCap5, ray5], by simp [cs_mix, tilt5, addCap5, ray5]⟩,
      ⟨2, by simp [cs_mix, tilt5, addCap5, ray5], by simp [cs_mix, tilt5, addCap5, ray5]; omega⟩,
      ⟨2, by simp [cs_mix, tilt5, addCap5, ray5], by simp [cs_mix, tilt5, addCap5, ray5]; omega⟩,
      ⟨2, by simp [cs_mix, tilt5]⟩⟩
  obtain ⟨hzp, _, hzdim⟩ := zFreePart5_isPrime_and_dim hAp hG
  have hzdim3 : (MvPolynomial.affineHilbertPolynomial (zFreePart5 A)).natDegree = 3 := by omega
  have hzdimLE3 : DimLE5 (zFreePart5 A) 3 := (dimLE5_iff_hilbert_le hzp.ne_top 3).mpr (le_of_eq hzdim3)
  have hrel_not : rel3 R_ode ∉ zFreePart5 A := rel3_not_mem_zFreePart5 hOdeZ hAp hG hsep_not
  obtain ⟨ha_prime, _, ha_min, _⟩ := active5_properties hOdeZ hAp hOde_A hsep_not
  have ha_dim2 : (MvPolynomial.affineHilbertPolynomial (active5 A R_ode)).natDegree = 2 := by
    have := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hrel_not ha_min; omega
  have ha_dimLE2 : DimLE5 (active5 A R_ode) 2 := (dimLE5_iff_hilbert_le ha_prime.ne_top 2).mpr (le_of_eq ha_dim2)
  let T := (locus5 A R_ode j).minimalPrimesFinset
  have hdiv1 := divisorBound5_poly5_BJ cs_mix hcs_cov (active5 A R_ode) {3} 4 ha_prime (by decide)
    (by simpa using ha_dimLE2) (raised3 R_ode j) (by simpa [cs_mix] using cap_raised3 hb (by omega) hOde_cap j)
    hproper T id (wt5 (locus5 A R_ode j)) (Set.injOn_id _) (fun Crv hC => by
      have hCm : (locus5 A R_ode j).IsMinimalPrime Crv := Ideal.mem_minimalPrimesFinset.mp hC
      refine ⟨hCm, ?_⟩; dsimp only [wt5]; rw [dite_eq_left hCm]; split_ifs with h2
      · exact h2
      · exact one_le_lengthAt5 hCm.isPrime hCm.1.2)
  have heq1 : ∑ Crv ∈ T, (wt5 (locus5 A R_ode j) Crv : ℚ) * mixedDeg5 cs_mix Crv {3} =
      ∑ Crv ∈ T, (wt5 (locus5 A R_ode j) Crv : ℚ) * curveDeg5 Crv (high5 P) := by
    refine Finset.sum_congr rfl fun Crv hC => ?_
    have hCm := Ideal.mem_minimalPrimesFinset.mp hC
    have hCdim := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hproper hCm
    have hCdimLE : DimLE5 Crv 1 := (dimLE5_iff_hilbert_le hCm.isPrime.ne_top 1).mpr (by omega)
    rw [mixedDeg5_curve_eq_curveDeg5_at hCdimLE hcs_ch (i := 3)
      (by have hmem : (0 : Fin 5) ∈ Finset.univ.erase (3 : Fin 5) := by decide
          have hle := Finset.single_le_sum (f := fun t : Fin 5 => (cs_mix t).1.1) (fun _ _ => Nat.zero_le _) hmem
          have h0 : (cs_mix 0).1.1 = P.1 := rfl
          omega)
      (by have hmem : (0 : Fin 5) ∈ Finset.univ.erase (3 : Fin 5) := by decide
          have hle := Finset.single_le_sum (f := fun t : Fin 5 => (cs_mix t).1.2.1) (fun _ _ => Nat.zero_le _) hmem
          have h0 : (cs_mix 0).1.2.1 = P.2.1 := rfl
          omega)
      (by have hmem : (2 : Fin 5) ∈ Finset.univ.erase (3 : Fin 5) := by decide
          have hle := Finset.single_le_sum (f := fun t : Fin 5 => (cs_mix t).2) (fun _ _ => Nat.zero_le _) hmem
          have h2 : (cs_mix 2).2 = 1 := rfl
          omega)]
    rfl
  simp only [id_eq] at hdiv1
  rw [heq1, show insert (4 : Fin 5) ({3} : Finset (Fin 5)) = {3, 4} by decide] at hdiv1
  have hdiv2 := divisorBound5_poly5_BJ cs_mix hcs_cov (zFreePart5 A) {3, 4} 2 hzp (by decide)
    (by simpa using hzdimLE3) (rel3 R_ode) (by simpa [cs_mix] using cap_rel3 hOde_cap) hrel_not
    ({active5 A R_ode} : Finset _) id (fun _ => 1) (Set.injOn_id _)
    (fun _ hC => by
      rw [Finset.mem_singleton] at hC; subst hC
      exact ⟨ha_min, one_le_lengthAt5 ha_prime ha_min.1.2⟩)
  simp only [Finset.sum_singleton, id_eq, Nat.cast_one, one_mul,
    show insert (2 : Fin 5) ({3, 4} : Finset (Fin 5)) = {2, 3, 4} by decide] at hdiv2
  exact hdiv1.trans hdiv2

/-- **Graph 2-Cut Count on a `flow3 R_ode`-Invariant Component `A` (`graph_count_A4`):**
Exact `(k + 1) * mixedDeg5 cs_mix (zFreePart5 A) {2, 3, 4}` bound on non-exceptional regular points! -/
lemma graph_count_A4 {h_cap T : ℕ} {u del} (M : P1.ModelAt h_cap u del)
    {Γ : Finset K} (F : P1.FamilyAt T M Γ)
    (hT_lt : n7000 + 2 * (b7000 + M.overhead.toNat) < 3 * T)
    (hkT : b7000 + M.overhead.toNat < T)
    (h2Tk : 2 * (T - (b7000 + M.overhead.toNat)) ≤ b7000 + M.overhead.toNat)
    (hkp : b7000 + M.overhead.toNat < p7000)
    {P Q : Cap5} (hChP : Chamber5 P) (hChQ : Chamber5 Q) (hb : 1 ≤ P.1) (hj : 3 ≤ P.2.1)
    {A : Ideal Poly5s} (hAp : A.IsPrime) (hG : G5 ∈ A)
    (hA_dim : (MvPolynomial.affineHilbertPolynomial A).natDegree = 2)
    {R_ode : Poly5s} (hOde_cap : HasCap5BJ R_ode P.1 P.2.1 0)
    (hOde_A : R_ode ∈ A) (hsep_not : sep3 R_ode ∉ A)
    (hflowA : ∀ f ∈ A, flow3 R_ode f ∈ A)
    {k j : ℕ} (hek : k = b7000 + M.overhead.toNat) (hej : j + 3 = k)
    (hproper : num3 R_ode (j + 1) ∉ A)
    {Γ_T : Finset K} (hsub : Γ_T ⊆ Γ)
    (honA : ∀ γ ∈ Γ_T, A ≤ pointKer5 (staticJetPoint5 M F γ))
    (hsep : ∀ γ ∈ Γ_T, MvPolynomial.eval (staticJetPoint5 M F γ) (sep3 R_ode) ≠ 0)
    (hgood : ∀ γ ∈ Γ_T, ¬ exceptional5 A R_ode j (staticJetPoint5 M F γ)) :
    let cs_mix : Fin 5 → Class5 := ![(P, 0), (Q, 0), tilt5 P, high5 P, scaleClass5 (j + 2) (high5 P)]
    (Γ_T.card : ℚ) ≤ ((k : ℚ) + 1) * mixedDeg5 cs_mix (zFreePart5 A) {2, 3, 4} := by
  classical
  have hOdeZ : IsZFree5 R_ode := isZFree5_of_hasCap5BJ hOde_cap
  obtain ⟨ha_prime, hsA, ha_min, hfree⟩ := active5_properties hOdeZ hAp hOde_A hsep_not
  have hd : raised3 R_ode j ∉ active5 A R_ode := fun h => hproper ((hfree _ (isZFree5_num3 hOdeZ _)).mp
    ((lift_iff5 hOdeZ ha_prime (le_satBy5 _ _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))) hsA j).mpr h))
  have hsum := sum_degrees_A4 (Q := Q) hChP hChQ hb hj hAp hG hA_dim hOde_cap hOde_A hsep_not hd
  have hdeg_le : ∀ γ ∈ Γ_T, (liftPoly (F.scalar γ)).natDegree ≤ k := fun γ hγ => by
    have hm := (F.mark γ (hsub hγ)).scalar_degree; rw [liftPoly, Polynomial.natDegree_map]
    rcases hm with h0 | hle
    · simp [h0]
    · have : (P1.k : ℤ) - 1 = (b7000 : ℤ) := by decide
      omega
  have honR : ∀ γ ∈ Γ_T, MvPolynomial.eval (staticJetPoint5 M F γ) R_ode = 0 := fun γ hγ =>
    RingHom.mem_ker.mp (honA γ hγ hOde_A)
  have hse : ∀ γ ∈ Γ_T, sep3 R_ode ∉ pointKer5 (along5 M F γ) := fun γ hγ hm => by
    have he : MvPolynomial.eval (jump5 (liftPoly (F.scalar γ))) (sep3 R_ode) = 0 := RingHom.mem_ker.mp hm
    rw [old_eval5 (isZFree5_sep3 hOdeZ)] at he; exact hsep γ hγ he
  have hz : ∀ γ ∈ Γ_T, ∀ m, j ≤ m → MvPolynomial.eval (along5 M F γ) (raised3 R_ode m) = 0 := fun γ hγ m hm => by
    have hlt := hdeg_le γ hγ
    rw [along5, eval_raised3 hOdeZ (honR γ hγ) m, Polynomial.iterate_derivative_eq_zero (by omega), map_zero, mul_zero]
  let J := locus5 A R_ode j
  let Bs := J.minimalPrimesFinset
  let fibre := fun Crv : Ideal Poly5s => Γ_T.filter fun γ => Crv ≤ pointKer5 (along5 M F γ)
  have hcov : Γ_T ⊆ Bs.biUnion fibre := fun γ hγ => by
    have hp : (pointKer5 (along5 M F γ)).IsPrime := RingHom.ker_isPrime _
    have he : entry5 A R_ode ≤ pointKer5 (along5 M F γ) := sup_le
      (Ideal.span_le.mpr fun f ⟨hfA, hfz⟩ => by
        change MvPolynomial.eval (jump5 (liftPoly (F.scalar γ))) f = 0
        rw [old_eval5 hfz]; exact RingHom.mem_ker.mp (honA γ hγ hfA))
      ((Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr (on_rel3 hOdeZ (honR γ hγ))))
    have hle : J ≤ pointKer5 (along5 M F γ) := sup_le (active5_le hp (hse γ hγ) he)
      ((Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr (hz γ hγ j le_rfl)))
    obtain ⟨Crv, hC, hpt⟩ := Ideal.exists_minimalPrimes_le hle
    exact Finset.mem_biUnion.mpr ⟨Crv, Ideal.mem_minimalPrimesFinset.mpr hC, Finset.mem_filter.mpr ⟨hγ, hpt⟩⟩
  have hb_sum : (Γ_T.card : ℚ) ≤ ∑ Crv ∈ Bs, ((fibre Crv).card : ℚ) := by
    exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  refine hb_sum.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by positivity)))
  rw [Finset.mul_sum]
  obtain ⟨hzp, _, hzdim⟩ := zFreePart5_isPrime_and_dim hAp hG
  have ha_dim2 : (MvPolynomial.affineHilbertPolynomial (active5 A R_ode)).natDegree = 2 := by
    have := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one
      (rel3_not_mem_zFreePart5 hOdeZ hAp hG hsep_not) ha_min; omega
  refine Finset.sum_le_sum fun Crv hC => ?_
  have hm : J.IsMinimalPrime Crv := Ideal.mem_minimalPrimesFinset.mp hC
  have hCdim1 : (MvPolynomial.affineHilbertPolynomial Crv).natDegree = 1 := by
    have := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hd hm; omega
  have hdim : DimLE5 Crv 1 := (dimLE5_iff_hilbert_le hm.isPrime.ne_top 1).mpr (le_of_eq hCdim1)
  have hnd0 : ¬ DimLE5 Crv 0 := fun h0 => by
    have := (dimLE5_iff_hilbert_le hm.isPrime.ne_top 0).mp h0; omega
  have hn : 0 ≤ curveDeg5 Crv (high5 P) := curveDeg5_nonneg hdim (high5 P)
  by_cases hemp : fibre Crv = ∅
  · rw [hemp, Finset.card_empty, Nat.cast_zero]; exact mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) hn)
  obtain ⟨γ0, h0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
  have hT_sub : fibre Crv ⊆ Γ_T := Finset.filter_subset _ _
  have hpt : ∀ γ ∈ fibre Crv, Crv ≤ pointKer5 (along5 M F γ) := fun γ hγ => (Finset.mem_filter.mp hγ).2
  have hsC : sep3 R_ode ∉ Crv := fun h => hse _ (hT_sub h0) (hpt _ h0 h)
  by_cases h2 : (2 : ℕ∞) ≤ LengthAt5 J Crv hm.isPrime
  · have hw : (wt5 J Crv : ℚ) = 2 := by dsimp only [wt5]; rw [dite_eq_left hm, ite_eq_left h2]; norm_num
    have hcnt := curve_count_A4 M F hT_lt hkT h2Tk hkp hm.isPrime hdim hChP hb hj hOde_cap
      (half_le_curveDeg5_high hm.isPrime hdim hnd0 (hpt _ h0) hChP hb hj)
      (hT_sub.trans hsub) hpt (fun γ hγ => honR γ (hT_sub hγ)) (fun γ hγ => hsep γ (hT_sub hγ))
    change ((fibre Crv).card : ℚ) ≤ ((k : ℚ) + 1) * ((wt5 J Crv : ℚ) * _)
    rw [hw, hek]; linarith
  · have h1 : LengthAt5 J Crv hm.isPrime = 1 := by
      have hge := one_le_lengthAt5 hm.isPrime hm.1.2
      cases e : LengthAt5 J Crv hm.isPrime with
      | top => rw [e] at h2; exact (h2 le_top).elim
      | coe n =>
        rw [e] at h2 hge
        have hge' : 1 ≤ n := by exact_mod_cast hge
        have hlt' : ¬ 2 ≤ n := fun h => h2 (by exact_mod_cast h)
        have : n = 1 := by omega
        subst n; rfl
    have hcut : raised3 R_ode (j + 1) ∉ Crv := fun h => by
      have he : entry5 A R_ode ≤ Crv := (le_satBy5 _ _).trans (le_sup_left.trans hm.1.2)
      have hflow := W3_stable5 hOdeZ hflowA hm.isPrime hsC hm.1.2 h1 h
      exact hgood γ0 (hT_sub h0) ⟨project5 Crv, project5_min hOdeZ hAp hG hOde_A hsep_not hm hsC,
        project5_flow hOdeZ (he (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))) hflow,
        project5_point (hpt _ h0)⟩
    have hw : (wt5 J Crv : ℚ) = 1 := by dsimp only [wt5]; rw [dite_eq_left hm, ite_eq_right h2]; norm_num
    have hcnt := curve_proper_cut_count_A4 hm.isPrime hdim (cap_raised3 hb (by omega) hOde_cap (j + 1)) hcut
      (along5 M F) ((along5_injOn M F).mono (hT_sub.trans hsub)) hpt (fun γ hγ => hz γ (hT_sub hγ) _ (by omega))
    rw [curveDeg5_scale hdim hChP (j + 1 + 2), show j + 1 + 2 = k by omega] at hcnt
    change ((fibre Crv).card : ℚ) ≤ ((k : ℚ) + 1) * ((wt5 J Crv : ℚ) * _)
    rw [hw, one_mul]; linarith

private lemma varCoeff5_zero (i : Fin 5) (d : ℕ) : varCoeff5 i d 0 = 0 := by
  simp [varCoeff5]

private lemma varCoeff5_add (i : Fin 5) (d : ℕ) (f g : Poly5s) :
    varCoeff5 i d (f + g) = varCoeff5 i d f + varCoeff5 i d g := by
  ext u
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_varCoeff5, coeff_varCoeff5, coeff_varCoeff5]
  split_ifs <;> simp [AddMonoidAlgebra.coeff_add]

private lemma varCoeff5_sum {ι : Type*} (s : Finset ι) (i : Fin 5) (d : ℕ) (f : ι → Poly5s) :
    varCoeff5 i d (∑ a ∈ s, f a) = ∑ a ∈ s, varCoeff5 i d (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [varCoeff5_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, varCoeff5_add, ih, Finset.sum_insert ha]

private lemma coeff_mul_X_pow5 (i : Fin 5) (k : ℕ) (p : Poly5s) (m : Fin 5 →₀ ℕ) :
    (p * MvPolynomial.X i ^ k).coeff m =
      if k ≤ m i then p.coeff (m - Finsupp.single i k) else 0 := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, MvPolynomial.coeff_mul_X']
    by_cases h1 : i ∈ m.support
    · have hm1 : 1 ≤ m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h1)
      rw [ite_eq_left h1, ih]
      have hsub : ((m - Finsupp.single i 1 : Fin 5 →₀ ℕ) i) = m i - 1 := by simp
      rw [hsub]
      by_cases h2 : k + 1 ≤ m i
      · rw [ite_eq_left (by omega), ite_eq_left h2]
        congr 1; ext j
        simp only [Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hj : i = j
        · simp [hj]; omega
        · simp [hj]
      · rw [ite_eq_right (by omega), ite_eq_right h2]
    · have hm0 : m i = 0 := Finsupp.notMem_support_iff.mp h1
      rw [ite_eq_right h1, ite_eq_right (by omega)]

private lemma varCoeff5_mul_X_pow_of_isFree5 {i : Fin 5} (d k : ℕ) {h : Poly5s} (hh : IsFree5 i h) :
    varCoeff5 i d (h * MvPolynomial.X i ^ k) = if k = d then h else 0 := by
  ext u
  rw [coeff_varCoeff5, coeff_mul_X_pow5]
  by_cases hu0 : u i = 0
  · rw [ite_eq_left hu0]
    by_cases hkd : k = d
    · subst hkd
      have hsub : u + Finsupp.single i k - Finsupp.single i k = u := by
        ext j; simp
      rw [ite_eq_left (by simp [hu0]), ite_eq_left rfl, hsub]
    · rw [ite_eq_right hkd, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      by_cases hle : k ≤ (u + Finsupp.single i d) i
      · rw [ite_eq_left hle]
        by_contra hne
        have hmem : u + Finsupp.single i d - Finsupp.single i k ∈ h.support :=
          MvPolynomial.mem_support_iff.mpr hne
        have h0 := hh _ hmem
        simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same, hu0, zero_add] at h0 hle
        omega
      · rw [ite_eq_right hle]
  · rw [ite_eq_right hu0]
    by_cases hkd : k = d
    · rw [ite_eq_left hkd]
      by_contra hne
      exact hu0 (hh u (MvPolynomial.mem_support_iff.mpr (Ne.symm hne)))
    · rw [ite_eq_right hkd, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]

private lemma varCoeff5_mul_of_isFree5 {i : Fin 5} (d : ℕ) (f : Poly5s) {g : Poly5s} (hg : IsFree5 i g) :
    varCoeff5 i d (f * g) = varCoeff5 i d f * g := by
  have hmul : f * g = ∑ k ∈ Finset.range (f.degreeOf i + 1), (varCoeff5 i k f * g) * MvPolynomial.X i ^ k := by
    conv_lhs => rw [eq_sum_varCoeff5 i f]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hmul, varCoeff5_sum]
  have hterm : ∀ k ∈ Finset.range (f.degreeOf i + 1),
      varCoeff5 i d ((varCoeff5 i k f * g) * MvPolynomial.X i ^ k) =
        if k = d then varCoeff5 i k f * g else 0 := fun k _ => by
    apply varCoeff5_mul_X_pow_of_isFree5
    intro m hm
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
    simp [isFree5_varCoeff5 i k f u hu, hg v hv]
  rw [Finset.sum_congr rfl hterm]
  by_cases hd : d ≤ f.degreeOf i
  · rw [Finset.sum_ite_eq' (Finset.range (f.degreeOf i + 1)) d,
      ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))]
  · rw [Finset.sum_ite_eq' (Finset.range (f.degreeOf i + 1)) d,
      ite_eq_right (fun h => hd (Nat.lt_succ_iff.mp (Finset.mem_range.mp h)))]
    have hzero : varCoeff5 i d f = 0 := by
      ext u
      rw [AddMonoidAlgebra.coeff_zero, coeff_varCoeff5]
      split_ifs with hu0
      · by_contra hne
        have hmem : u + Finsupp.single i d ∈ f.support := MvPolynomial.mem_support_iff.mpr hne
        have hle := MvPolynomial.le_degreeOf_of_mem_support i hmem
        simp [hu0] at hle; omega
      · rfl
    rw [hzero, zero_mul]

private lemma varCoeff5_mem_of_mem_zFreePart5 {J : Ideal Poly5s} {f : Poly5s}
    (hf : f ∈ zFreePart5 J) (d : ℕ) : varCoeff5 4 d f ∈ J := by
  unfold zFreePart5 at hf
  rw [Ideal.span, Submodule.mem_span_set] at hf
  obtain ⟨c, hc_supp, rfl⟩ := hf
  change varCoeff5 4 d (∑ g ∈ c.support, c g * g) ∈ J
  rw [varCoeff5_sum]
  refine Ideal.sum_mem J fun g hg => ?_
  have hgs := hc_supp hg
  rw [varCoeff5_mul_of_isFree5 d (c g) hgs.2]
  exact J.mul_mem_left _ hgs.1

/-- **Flatness-Free Length Monotonicity (`lengthAt5_staticCI5_le_zFreePart5`):**
For `z`-free `R, S'` and any prime `A` containing `G5`, the local length of `staticCI5 R S' = ⟨R, S', G5⟩`
at `A` is bounded above by the local length of `⟨R, S'⟩` at `zFreePart5 A`. -/
lemma lengthAt5_staticCI5_le_zFreePart5 {R S' : Poly5s} (hRZ : IsZFree5 R) (hS'Z : IsZFree5 S')
    {A : Ideal Poly5s} (hAp : A.IsPrime) (hG : G5 ∈ A) :
    LengthAt5 (staticCI5 R S') A hAp ≤
      LengthAt5 (Ideal.span {R, S'}) (zFreePart5 A) (zFreePart5_isPrime_and_dim hAp hG).1 := by
  have hZp : (zFreePart5 A).IsPrime := (zFreePart5_isPrime_and_dim hAp hG).1
  have : A.IsPrime := hAp
  have : (zFreePart5 A).IsPrime := hZp
  let O_A := Localization.AtPrime A
  let O_Z := Localization.AtPrime (zFreePart5 A)
  let fA : Poly5s →+* O_A := algebraMap Poly5s O_A
  let fZ : Poly5s →+* O_Z := algebraMap Poly5s O_Z
  let I_A : Ideal O_A := (staticCI5 R S').map fA
  let I_Z : Ideal O_Z := (Ideal.span {R, S'}).map fZ
  let N_A := O_A ⧸ I_A
  let N_Z := O_Z ⧸ I_Z
  let liftJ (M : Submodule O_A N_A) : Ideal Poly5s := Ideal.comap fA (M.comap I_A.mkQ)
  let Φ (M : Submodule O_A N_A) : Submodule O_Z N_Z :=
    Submodule.map I_Z.mkQ ((zFreePart5 (liftJ M)).map fZ)
  have hIZ_le : ∀ M : Submodule O_A N_A, I_Z ≤ (zFreePart5 (liftJ M)).map fZ := fun M => by
    refine Ideal.map_mono (Ideal.span_le.mpr ?_)
    rintro x (hx | hx)
    · rw [hx]
      exact mem_zFreePart5_of_zfree
        (by
          show I_A.mkQ (fA R) ∈ M
          rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero I_A).mpr (Ideal.mem_map_of_mem fA
            (Ideal.subset_span (Set.mem_insert R _)))]
          exact M.zero_mem) hRZ
    · rw [hx]
      exact mem_zFreePart5_of_zfree
        (by
          show I_A.mkQ (fA S') ∈ M
          rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero I_A).mpr (Ideal.mem_map_of_mem fA
            (Ideal.subset_span (Set.mem_insert_of_mem R (Set.mem_insert S' _))))]
          exact M.zero_mem) hS'Z
  have hΦ_strict : StrictMono Φ := by
    intro M₁ M₂ hlt
    have hle : Φ M₁ ≤ Φ M₂ := Submodule.map_mono (Ideal.map_mono (Ideal.span_mono fun x hx =>
      ⟨Ideal.comap_mono (Submodule.comap_mono hlt.le) hx.1, hx.2⟩))
    refine lt_of_le_of_ne hle fun heq => ?_
    have hKlt : M₁.comap I_A.mkQ < M₂.comap I_A.mkQ := by
      refine lt_of_le_of_ne (Submodule.comap_mono hlt.le) fun hKeq => hlt.ne ?_
      rw [← Submodule.map_comap_eq_of_surjective I_A.mkQ_surjective M₁,
          ← Submodule.map_comap_eq_of_surjective I_A.mkQ_surjective M₂, hKeq]
    have hJlt : liftJ M₁ < liftJ M₂ := by
      refine lt_of_le_of_ne (Ideal.comap_mono hKlt.le) fun hJeq => ?_
      obtain ⟨x, hx2, hx1⟩ := Set.not_subset.mp hKlt.not_ge
      obtain ⟨⟨a, s⟩, hxs⟩ := IsLocalization.surj A.primeCompl x
      have ha2 : a ∈ liftJ M₂ := by
        show fA a ∈ M₂.comap I_A.mkQ
        rw [← hxs, mul_comm]
        exact (M₂.comap I_A.mkQ).smul_mem (fA s.1) hx2
      have ha1 : a ∈ liftJ M₁ := hJeq ▸ ha2
      have hxs1 : x * fA s.1 ∈ M₁.comap I_A.mkQ := hxs.symm ▸ ha1
      obtain ⟨u, hu_eq⟩ := IsLocalization.map_units O_A s
      have hinv : (↑u⁻¹ : O_A) * (↑u : O_A) = 1 := u.inv_mul
      have hx1' := (M₁.comap I_A.mkQ).smul_mem (↑u⁻¹ : O_A) hxs1
      change (↑u⁻¹ : O_A) * (x * fA s.1) ∈ M₁.comap I_A.mkQ at hx1'
      rw [← hu_eq, show (↑u⁻¹ : O_A) * (x * (↑u : O_A)) = ((↑u⁻¹ : O_A) * (↑u : O_A)) * x by ring,
        hinv, one_mul] at hx1'
      exact hx1 hx1'
    obtain ⟨f, hf2, hf1⟩ := Set.not_subset.mp hJlt.not_ge
    have hG1 : G5 ∈ liftJ M₁ := by
      show I_A.mkQ (fA G5) ∈ M₁
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero I_A).mpr (Ideal.mem_map_of_mem fA
        (Ideal.subset_span (Set.mem_insert_of_mem R (Set.mem_insert_of_mem S' rfl))))]
      exact M₁.zero_mem
    obtain ⟨hlow_z, hdvdG⟩ := forget_G5 f
    have hdiff1 : f - lower5 f ∈ liftJ M₁ := Ideal.mem_of_dvd (liftJ M₁) hdvdG hG1
    have hg2 : lower5 f ∈ liftJ M₂ := by
      have := (liftJ M₂).sub_mem hf2 (hJlt.le hdiff1); rwa [sub_sub_cancel] at this
    have hg1 : lower5 f ∉ liftJ M₁ := fun hg =>
      hf1 (by have := (liftJ M₁).add_mem hdiff1 hg; rwa [sub_add_cancel] at this)
    have hmem2 : I_Z.mkQ (fZ (lower5 f)) ∈ Φ M₂ :=
      Submodule.mem_map_of_mem (Ideal.mem_map_of_mem fZ (mem_zFreePart5_of_zfree hg2 hlow_z))
    rw [← heq] at hmem2
    obtain ⟨y, hy1, hy_eq⟩ := Submodule.mem_map.mp hmem2
    have hsub_IZ : fZ (lower5 f) - y ∈ I_Z := (Submodule.Quotient.mk_eq_zero I_Z).mp
      (by change I_Z.mkQ (fZ (lower5 f) - y) = 0; rw [map_sub, hy_eq, sub_self])
    have hfZg : fZ (lower5 f) ∈ (zFreePart5 (liftJ M₁)).map fZ := by
      have := Ideal.add_mem _ (hIZ_le M₁ hsub_IZ) hy1; rwa [sub_add_cancel] at this
    obtain ⟨s, hs_notZ, hsg⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff (zFreePart5 A).primeCompl O_Z _ _).mp hfZg
    have hex_d : ∃ d : ℕ, varCoeff5 4 d s ∉ A := by
      by_contra hall; push Not at hall
      apply hs_notZ
      rw [eq_sum_varCoeff5 4 s]
      exact Ideal.sum_mem _ fun d _ => Ideal.mul_mem_right _ _
        (mem_zFreePart5_of_zfree (hall d) (isFree5_varCoeff5 4 d s))
    obtain ⟨d, hd_notA⟩ := hex_d
    have hmul_in : varCoeff5 4 d s * lower5 f ∈ liftJ M₁ := by
      have hvc := varCoeff5_mem_of_mem_zFreePart5 hsg d
      rwa [varCoeff5_mul_of_isFree5 d s hlow_z] at hvc
    have hu : IsUnit (fA (varCoeff5 4 d s)) :=
      IsLocalization.map_units O_A (⟨varCoeff5 4 d s, hd_notA⟩ : A.primeCompl)
    have hfA_mul : fA (varCoeff5 4 d s) * fA (lower5 f) ∈ M₁.comap I_A.mkQ := by
      rw [← map_mul]; exact hmul_in
    have hfA_g : fA (lower5 f) ∈ M₁.comap I_A.mkQ := by
      obtain ⟨u, hu_eq⟩ := hu
      have hinv : (↑u⁻¹ : O_A) * (↑u : O_A) = 1 := u.inv_mul
      have hstep := (M₁.comap I_A.mkQ).smul_mem (↑u⁻¹ : O_A) hfA_mul
      change (↑u⁻¹ : O_A) * (fA (varCoeff5 4 d s) * fA (lower5 f)) ∈ M₁.comap I_A.mkQ at hstep
      rwa [← mul_assoc, ← hu_eq, hinv, one_mul] at hstep
    exact hg1 hfA_g
  change Module.length O_A N_A ≤ Module.length O_Z N_Z
  change (Order.krullDim (Submodule O_A N_A)).unbot _ ≤ (Order.krullDim (Submodule O_Z N_Z)).unbot _
  rw [← WithBot.coe_le_coe, WithBot.coe_unbot, WithBot.coe_unbot]
  exact Order.krullDim_le_of_strictMono Φ hΦ_strict

/-- Master Order-3 complete-intersection bound expression `total5 P Q k` (ZERO `k^3`!). -/
def total5 (P Q : Cap5) (k : ℕ) : ℚ :=
  (34 * (k : ℚ) + 9) * MV4 P Q P P +
  (4 * (k : ℚ) + 2) * MV4 P Q (addCap5 P Q) P +
  ((k : ℚ) + 1) * (k : ℚ) * mix5 P Q

/-- Unweighted bad-component bound `total5Bad P Q k` (ZERO `MV4 P Q unitCap5 unitCap5` factor!). -/
def total5Bad (P Q : Cap5) (k : ℕ) : ℚ :=
  (28 * (k : ℚ) + 9) * MV4 P Q P P + (4 * (k : ℚ) + 2) * MV4 P Q (addCap5 P Q) P

/-- Multiplicity-weighted good-component bound `total5GoodWeighted P Q k` (ZERO `MV4 P Q unitCap5 unitCap5` factor!). -/
def total5GoodWeighted (P Q : Cap5) (k : ℕ) : ℚ :=
  (10 * (k : ℚ) + 2) * MV4 P Q P P + ((k : ℚ) + 1) * (k : ℚ) * mix5 P Q

/-- Multiplicity-weighted Order-3 complete-intersection bound `total5Weighted P Q k` (ZERO `k^3`,
identical `O(k^2)` leading term `(k + 1) * k * mix5 P Q`!). -/
def total5Weighted (P Q : Cap5) (k : ℕ) : ℚ :=
  (MV4 P Q unitCap5 unitCap5 * (28 * (k : ℚ) + 9) + (10 * (k : ℚ) + 2)) * MV4 P Q P P +
  MV4 P Q unitCap5 unitCap5 * (4 * (k : ℚ) + 2) * MV4 P Q (addCap5 P Q) P +
  ((k : ℚ) + 1) * (k : ℚ) * mix5 P Q

set_option maxHeartbeats 2000000 in
private theorem graph_surface2_in_A4_core {h_cap T : ℕ} {u del} (M : P1.ModelAt h_cap u del)
    {Γ : Finset K} (F : P1.FamilyAt T M Γ)
    (hT_lt : n7000 + 2 * (b7000 + M.overhead.toNat) < 3 * T)
    (hkT : b7000 + M.overhead.toNat < T)
    (h2Tk : 2 * (T - (b7000 + M.overhead.toNat)) ≤ b7000 + M.overhead.toNat)
    (hkp : b7000 + M.overhead.toNat < p7000)
    {P Q : Cap5} (hChP : Chamber5 P) (hChQ : Chamber5 Q)
    (hBp : P.1 < p7000) (hL_bound : MV4 P Q unitCap5 unitCap5 < (p7000 : ℚ))
    {R S' : Poly5s} (hRirr : Irreducible R) (hndvd : ¬ R ∣ S')
    (hRcap : HasCap5 R (P, 0)) (hS'cap : HasCap5 S' (Q, 0))
    (hRW : 1 ≤ R.degreeOf 3)
    (hwtR : TrueWeightLT5 R (b7000 + M.overhead.toNat) p7000)
    (hwtS' : TrueWeightLT5 S' (b7000 + M.overhead.toNat) p7000)
    {Γ_RS : Finset K} (hsub : Γ_RS ⊆ Γ)
    (honR : ∀ γ ∈ Γ_RS, MvPolynomial.eval (staticJetPoint5 M F γ) R = 0)
    (honS' : ∀ γ ∈ Γ_RS, MvPolynomial.eval (staticJetPoint5 M F γ) S' = 0) :
    (Γ_RS.card : ℚ) ≤ total5 P Q (b7000 + M.overhead.toNat) ∧
    (∑ A ∈ (staticCI5 R S').minimalPrimesFinset,
      (weight5 (staticCI5 R S') A : ℚ) *
        ((Γ_RS.filter fun γ => A ≤ pointKer5 (staticJetPoint5 M F γ)).card : ℚ) ≤
      total5Weighted P Q (b7000 + M.overhead.toNat)) ∧
    (∃ Γ_bad Γ_good : Finset K,
      Γ_RS = Γ_bad ∪ Γ_good ∧
      (Γ_bad.card : ℚ) ≤ total5Bad P Q (b7000 + M.overhead.toNat) ∧
      ∑ A ∈ (staticCI5 R S').minimalPrimesFinset,
        (weight5 (staticCI5 R S') A : ℚ) *
          ((Γ_good.filter fun γ => A ≤ pointKer5 (staticJetPoint5 M F γ)).card : ℚ) ≤
        total5GoodWeighted P Q (b7000 + M.overhead.toNat)) := by
  classical
  set k := b7000 + M.overhead.toNat
  have hk4 : 4 ≤ k := by dsimp only [k, b7000]; omega
  have hRBJ : HasCap5BJ R P.1 P.2.1 0 := fun m hm => Support5Cap_subset_BJ _ _ _ _ _ (hRcap m hm)
  have hS'BJ : HasCap5BJ S' Q.1 Q.2.1 0 := fun m hm => Support5Cap_subset_BJ _ _ _ _ _ (hS'cap m hm)
  have hRZ : IsZFree5 R := isZFree5_of_hasCap5BJ hRBJ
  have hS'Z : IsZFree5 S' := isZFree5_of_hasCap5BJ hS'BJ
  obtain ⟨hb1, hj3⟩ := one_le_B_and_three_le_J_of_degW_pos hRBJ hRW
  have hb3 : 3 ≤ P.1 := by unfold Chamber5 at hChP; omega
  obtain ⟨hdimCI, hdimRS, hCI_dim2, hCI_deg, hRS_deg⟩ := staticCI5_dim_and_mixedDeg hRirr hRZ hS'Z hndvd
  -- Canonical 5-tuples `cs_P`, `cs_PQ`, `cs_u`, `cs_mix`:
  let cs_P : Fin 5 → Class5 := ![(P, 0), (Q, 0), (P, 0), (P, 0), UClass5]
  let cs_PQ : Fin 5 → Class5 := ![(P, 0), (Q, 0), (addCap5 P Q, 0), (P, 0), UClass5]
  let cs_u : Fin 5 → Class5 := ![(P, 0), (Q, 0), (unitCap5, 0), (unitCap5, 0), UClass5]
  let j0 := k - 3
  have hj0 : j0 + 3 = k := by dsimp only [j0]; omega
  let cs_mix : Fin 5 → Class5 := ![(P, 0), (Q, 0), tilt5 P, high5 P, scaleClass5 (j0 + 2) (high5 P)]
  have hChU : Chamber5 UClass5.1 := by simp [Chamber5, UClass5, zeroCap5]
  have hcsP_ch : ∀ i, Chamber5 (cs_P i).1 := fun i => by fin_cases i <;> [exact hChP; exact hChQ; exact hChP; exact hChP; exact hChU]
  have hcsPQ_ch : ∀ i, Chamber5 (cs_PQ i).1 := fun i => by fin_cases i <;> [exact hChP; exact hChQ; exact chamber5_add hChP hChQ; exact hChP; exact hChU]
  have hcsu_ch : ∀ i, Chamber5 (cs_u i).1 := fun i => by fin_cases i <;> [exact hChP; exact hChQ; exact chamber5_unit; exact chamber5_unit; exact hChU]
  have hcsmix_ch : ∀ i, Chamber5 (cs_mix i).1 := fun i => by
    fin_cases i <;> [exact hChP; exact hChQ; exact chamber5_add hChP chamber5_ray5; exact hChP; exact chamber5_scale hChP (j0 + 2)]
  have hmk_cov : ∀ cs : Fin 5 → Class5, 3 ≤ (cs 0).1.1 → 3 ≤ (cs 0).1.2.1 → 1 ≤ (cs 4).2 → CoversCoords5 cs := fun cs hB hJ hA =>
    ⟨⟨0, by omega⟩, ⟨0, by omega, by omega⟩, ⟨0, by omega, by omega⟩, ⟨0, by omega, by omega⟩, ⟨4, hA⟩⟩
  have hcsP_cov : CoversCoords5 cs_P := hmk_cov cs_P hb3 hj3 (by simp [cs_P, UClass5])
  have hcsPQ_cov : CoversCoords5 cs_PQ := hmk_cov cs_PQ hb3 hj3 (by simp [cs_PQ, UClass5])
  have hcsu_cov : CoversCoords5 cs_u := hmk_cov cs_u hb3 hj3 (by simp [cs_u, UClass5])
  have hcsmix_cov : CoversCoords5 cs_mix := by
    refine ⟨⟨2, by simp [cs_mix, tilt5, addCap5, ray5]⟩,
      ⟨2, by simp [cs_mix, tilt5, addCap5, ray5], by simp [cs_mix, tilt5, addCap5, ray5]⟩,
      ⟨2, by simp [cs_mix, tilt5, addCap5, ray5], by simp [cs_mix, tilt5, addCap5, ray5]; omega⟩,
      ⟨2, by simp [cs_mix, tilt5, addCap5, ray5], by simp [cs_mix, tilt5, addCap5, ray5]; omega⟩,
      ⟨2, by simp [cs_mix, tilt5]⟩⟩
  have hG5_U : HasCap5BJ G5 UClass5.1.1 UClass5.1.2.1 UClass5.2 := fun m hm => by
    rw [G5, MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm
    simp [Support5BJ, UClass5, zeroCap5]
  have hCI_P : mixedDeg5 cs_P (staticCI5 R S') {2, 3} ≤ MV4 P Q P P := by
    have h1 := hCI_deg cs_P hcsP_ch hRBJ hS'BJ hG5_U
    have hI5 : I5 (P, 0) (Q, 0) (P, 0) (P, 0) UClass5 = MV4 P Q P P := by simp [I5, UClass5, zeroCap5]
    simpa [cs_P, hI5] using h1
  have hCI_PQ : mixedDeg5 cs_PQ (staticCI5 R S') {2, 3} ≤ MV4 P Q (addCap5 P Q) P := by
    have h1 := hCI_deg cs_PQ hcsPQ_ch hRBJ hS'BJ hG5_U
    have hI5 : I5 (P, 0) (Q, 0) (addCap5 P Q, 0) (P, 0) UClass5 = MV4 P Q (addCap5 P Q) P := by simp [I5, UClass5, zeroCap5]
    simpa [cs_PQ, hI5] using h1
  have hCI_u : mixedDeg5 cs_u (staticCI5 R S') {2, 3} ≤ MV4 P Q unitCap5 unitCap5 := by
    have h1 := hCI_deg cs_u hcsu_ch hRBJ hS'BJ hG5_U
    have hI5 : I5 (P, 0) (Q, 0) (unitCap5, 0) (unitCap5, 0) UClass5 = MV4 P Q unitCap5 unitCap5 := by simp [I5, UClass5, zeroCap5]
    simpa [cs_u, hI5] using h1
  have hRS_mix : mixedDeg5 cs_mix (Ideal.span {R, S'}) {2, 3, 4} ≤ (k : ℚ) * mix5 P Q := by
    have h1 := hRS_deg cs_mix hcsmix_ch hRBJ hS'BJ
    have hI5 := budget5_eq P Q (j0 + 2)
    have hmix_nn : 0 ≤ mix5 P Q := by
      have h1' := MV4_nonneg hChP hChQ hChP hChP
      have h2' := MV4_nonneg hChP hChQ chamber5_ray5 hChP
      unfold mix5; linarith
    have hle : ((j0 + 2 : ℕ) : ℚ) * mix5 P Q ≤ (k : ℚ) * mix5 P Q :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show j0 + 2 ≤ k by omega)) hmix_nn
    exact h1.trans (by simpa [cs_mix, hI5] using hle)
  let As := (staticCI5 R S').minimalPrimesFinset
  have hhonCI : ∀ γ ∈ Γ_RS, staticCI5 R S' ≤ pointKer5 (staticJetPoint5 M F γ) := fun γ hγ => by
    rw [staticCI5, Ideal.span_le]
    rintro _ (rfl | rfl | rfl)
    · exact RingHom.mem_ker.mpr (honR γ hγ)
    · exact RingHom.mem_ker.mpr (honS' γ hγ)
    · exact RingHom.mem_ker.mpr (by simp [G5, staticJetPoint5, polyJetPoint5])
  -- Helper: for any `A ∈ As`, `LengthAt5 (staticCI5 R S') A hAp ≠ ⊤`, and if `A ≤ pointKer5 pt` then `1 ≤ mixedDeg5 cs_u A {2, 3}`,
  -- hence `(LengthAt5 (staticCI5 R S') A hAp).toNat < p7000`!
  have hA_fin : ∀ A ∈ As, ∀ (hAp : A.IsPrime), LengthAt5 (staticCI5 R S') A hAp ≠ ⊤ := fun A hA hAp => by
    have hAmin : (staticCI5 R S').IsMinimalPrime A := Ideal.mem_minimalPrimesFinset.mp hA
    let R_A := Localization.AtPrime A
    let JA : Ideal R_A := (staticCI5 R S').map (algebraMap Poly5s R_A)
    have hrad : JA.radical = IsLocalRing.maximalIdeal R_A := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal (I := A)]
      apply le_antisymm
      · rw [Localization.AtPrime.map_eq_maximalIdeal (I := A)]
        exact (IsLocalRing.maximalIdeal.isMaximal R_A).isPrime.radical_le_iff.mpr (by
          rw [← Localization.AtPrime.map_eq_maximalIdeal (I := A)]; exact Ideal.map_mono hAmin.1.2)
      · rw [Ideal.radical_eq_sInf]; refine le_sInf fun Q hQ => ?_
        have : Q.IsPrime := hQ.2
        have hQ_comap : (Q.comap (algebraMap Poly5s R_A)).IsPrime := hQ.2.comap _
        have hQ_le_A : Q.comap (algebraMap Poly5s R_A) ≤ A := fun x hx => by
          by_contra hxA
          have hu : IsUnit (algebraMap Poly5s R_A x) := IsLocalization.map_units R_A (⟨x, hxA⟩ : A.primeCompl)
          exact hQ.2.ne_top (Ideal.eq_top_of_isUnit_mem Q hx hu)
        have hCI_le_Q : staticCI5 R S' ≤ Q.comap (algebraMap Poly5s R_A) := fun x hx => hQ.1 (Ideal.mem_map_of_mem _ hx)
        have hA_le_Q := hAmin.2 ⟨hQ_comap, hCI_le_Q⟩ hQ_le_A
        exact Ideal.map_le_iff_le_comap.mpr hA_le_Q
    -- Every Noetherian local ring where `JA.radical = mA` has `IsArtinianRing (R_A / JA)` -> finite length!
    have hnoeth : IsNoetherianRing (R_A ⧸ JA) := inferInstance
    have hkrull : Ring.KrullDimLE 0 (R_A ⧸ JA) := Ring.krullDimLE_zero_iff.mpr fun p hp => by
      have hp_comap : (p.comap (Ideal.Quotient.mk JA)).IsPrime := hp.comap _
      have hJA_le : JA ≤ p.comap (Ideal.Quotient.mk JA) := fun x hx => by
        rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact p.zero_mem
      have hm_le : IsLocalRing.maximalIdeal R_A ≤ p.comap (Ideal.Quotient.mk JA) :=
        hrad ▸ hp_comap.radical_le_iff.mpr hJA_le
      have hmax : (p.comap (Ideal.Quotient.mk JA)).IsMaximal :=
        ((IsLocalRing.maximalIdeal.isMaximal R_A).eq_of_le hp_comap.ne_top hm_le) ▸ IsLocalRing.maximalIdeal.isMaximal R_A
      refine ⟨⟨hp.ne_top, fun q hlt => ?_⟩⟩
      have hlt_c : p.comap (Ideal.Quotient.mk JA) < q.comap (Ideal.Quotient.mk JA) :=
        lt_of_le_of_ne (Ideal.comap_mono hlt.le) fun hEq => hlt.ne (by
          ext y; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
          exact SetLike.ext_iff.mp hEq r)
      have h1 : (1 : R_A) ∈ q.comap (Ideal.Quotient.mk JA) := by
        rw [hmax.out.2 _ hlt_c]; trivial
      exact Ideal.eq_top_of_isUnit_mem q (by simpa using h1) isUnit_one
    have hart : IsArtinianRing (R_A ⧸ JA) := (isArtinianRing_iff_krullDimLE_zero (R := R_A ⧸ JA)).mpr hkrull
    have hartM : IsArtinian R_A (R_A ⧸ JA) :=
      isArtinian_of_surjective_algebraMap (S := R_A) (R := R_A ⧸ JA) (M := R_A ⧸ JA) Ideal.Quotient.mk_surjective
    have hnoethM : IsNoetherian R_A (R_A ⧸ JA) :=
      isNoetherian_of_surjective (Ideal.Quotient.mkₐ R_A JA).toLinearMap
        (LinearMap.range_eq_top.mpr Ideal.Quotient.mk_surjective)
    exact Module.length_ne_top
  have hA_one_le : ∀ A ∈ As, ∀ pt : Fin 5 → BaseField, A ≤ pointKer5 pt →
      1 ≤ mixedDeg5 cs_u A {2, 3} ∧ 1 ≤ mixedDeg5 cs_P A {2, 3} := fun A hA pt hApt => by
    have hAmin := Ideal.mem_minimalPrimesFinset.mp hA
    have hAdim := hCI_dim2 A hAmin
    have hAdimLE : DimLE5 A 2 := (dimLE5_iff_hilbert_le hAmin.isPrime.ne_top 2).mpr (le_of_eq hAdim)
    have hAnd0 : ¬ DimLE5 A 0 := fun h0 => by have := (dimLE5_iff_hilbert_le hAmin.isPrime.ne_top 0).mp h0; omega
    have hGA : G5 ∈ A := hAmin.1.2 (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
    obtain ⟨i, hi⟩ := exists_coord_sub_not_mem_of_not_dim0 hAmin.isPrime hAnd0 hApt
    have hi4 : i ≠ 4 := fun h => by
      subst h; have hpt4 : pt 4 = 0 := by simpa [G5] using RingHom.mem_ker.mp (hApt hGA)
      rw [hpt4, map_zero, sub_zero] at hi; exact hi hGA
    let D := MvPolynomial.X i - MvPolynomial.C (pt i)
    have hDu : HasCap5BJ D unitCap5.1 unitCap5.2.1 0 := by
      have hX : Box5 (MvPolynomial.X i) unitCap5.1 unitCap5.2.1 0 := fun m hm => by
        rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm
        fin_cases i
        · simp [unitCap5]
        · simp [unitCap5]
        · simp [unitCap5]
        · simp [unitCap5]
        · exact (hi4 rfl).elim
      have hC : Box5 (MvPolynomial.C (pt i)) unitCap5.1 unitCap5.2.1 0 := fun m hm => by
        have hm0 := Finset.mem_singleton.mp (MvPolynomial.support_C_subset hm); subst hm0; simp [unitCap5]
      exact (hX.sub hC).toHasCap5BJ
    have hDP : HasCap5BJ D P.1 P.2.1 0 := fun m hm => Support5BJ_mono hb3 hj3 le_rfl (hDu m hm)
    have hleD : A ⊔ Ideal.span {D} ≤ pointKer5 pt :=
      sup_le hApt ((Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr (by simp [D])))
    haveI : A.IsPrime := hAmin.isPrime
    haveI : (pointKer5 pt).IsPrime := RingHom.ker_isPrime _
    obtain ⟨C1, hC1min, hC1pt⟩ := Ideal.exists_minimalPrimes_le hleD
    have hC1dim : (MvPolynomial.affineHilbertPolynomial C1).natDegree = 1 := by
      have := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hi hC1min; omega
    have hC1dimLE : DimLE5 C1 1 := (dimLE5_iff_hilbert_le hC1min.isPrime.ne_top 1).mpr (le_of_eq hC1dim)
    have hC1nd0 : ¬ DimLE5 C1 0 := fun h0 => by have := (dimLE5_iff_hilbert_le hC1min.isPrime.ne_top 0).mp h0; omega
    have hGC1 : G5 ∈ C1 := hC1min.1.2 (Ideal.mem_sup_left hGA)
    have h1u : 1 ≤ curveDeg5 C1 (unitCap5, 0) :=
      one_le_curveDeg5_static hC1min.isPrime hC1dimLE hC1nd0 hGC1 hC1pt (by decide) (by decide)
    have h1P : 1 ≤ curveDeg5 C1 (P, 0) :=
      one_le_curveDeg5_static hC1min.isPrime hC1dimLE hC1nd0 hGC1 hC1pt hb1 hj3
    have hdiv_u := divisorBound5_poly5_BJ cs_u hcsu_cov A {3} 2 hAmin.isPrime (by decide) (by simpa using hAdimLE)
      D (by simpa [cs_u] using hDu) hi ({C1} : Finset _) id (fun _ => 1) (Set.injOn_id _)
      (fun _ h => by rw [Finset.mem_singleton] at h; subst h; exact ⟨hC1min, one_le_lengthAt5 hC1min.isPrime hC1min.1.2⟩)
    have hdiv_P := divisorBound5_poly5_BJ cs_P hcsP_cov A {3} 2 hAmin.isPrime (by decide) (by simpa using hAdimLE)
      D (by simpa [cs_P] using hDP) hi ({C1} : Finset _) id (fun _ => 1) (Set.injOn_id _)
      (fun _ h => by rw [Finset.mem_singleton] at h; subst h; exact ⟨hC1min, one_le_lengthAt5 hC1min.isPrime hC1min.1.2⟩)
    simp only [Finset.sum_singleton, id_eq, Nat.cast_one, one_mul] at hdiv_u hdiv_P
    rw [mixedDeg5_curve_eq_curveDeg5_at hC1dimLE hcsu_ch (i := 3)
      (by have : (0 : Fin 5) ∈ Finset.univ.erase (3 : Fin 5) := by decide
          have h := Finset.single_le_sum (f := fun t : Fin 5 => (cs_u t).1.1) (fun _ _ => Nat.zero_le _) this
          change P.1 ≤ _ at h; omega)
      (by have : (0 : Fin 5) ∈ Finset.univ.erase (3 : Fin 5) := by decide
          have h := Finset.single_le_sum (f := fun t : Fin 5 => (cs_u t).1.2.1) (fun _ _ => Nat.zero_le _) this
          change P.2.1 ≤ _ at h; omega)
      (by have : (4 : Fin 5) ∈ Finset.univ.erase (3 : Fin 5) := by decide
          have h := Finset.single_le_sum (f := fun t : Fin 5 => (cs_u t).2) (fun _ _ => Nat.zero_le _) this
          change 1 ≤ _ at h; omega)] at hdiv_u
    rw [mixedDeg5_curve_eq_curveDeg5_at hC1dimLE hcsP_ch (i := 3)
      (by have : (0 : Fin 5) ∈ Finset.univ.erase (3 : Fin 5) := by decide
          have h := Finset.single_le_sum (f := fun t : Fin 5 => (cs_P t).1.1) (fun _ _ => Nat.zero_le _) this
          change P.1 ≤ _ at h; omega)
      (by have : (0 : Fin 5) ∈ Finset.univ.erase (3 : Fin 5) := by decide
          have h := Finset.single_le_sum (f := fun t : Fin 5 => (cs_P t).1.2.1) (fun _ _ => Nat.zero_le _) this
          change P.2.1 ≤ _ at h; omega)
      (by have : (4 : Fin 5) ∈ Finset.univ.erase (3 : Fin 5) := by decide
          have h := Finset.single_le_sum (f := fun t : Fin 5 => (cs_P t).2) (fun _ _ => Nat.zero_le _) this
          change 1 ≤ _ at h; omega)] at hdiv_P
    exact ⟨h1u.trans (by simpa [cs_u] using hdiv_u), h1P.trans (by simpa [cs_P] using hdiv_P)⟩
  -- For every `A ∈ As`, define its `LengthAt5` natural multiplicity `LA A`!
  let LA (A : Ideal Poly5s) : ℕ :=
    if h : A ∈ As then (LengthAt5 (staticCI5 R S') A (Ideal.mem_minimalPrimesFinset.mp h).isPrime).toNat else 1
  have hLA_ge1 : ∀ A ∈ As, 1 ≤ LA A := fun A hA => by
    dsimp only [LA]; rw [dite_eq_left hA]
    have hAmin := Ideal.mem_minimalPrimesFinset.mp hA
    have h1 := one_le_lengthAt5 hAmin.isPrime hAmin.1.2
    have hne := hA_fin A hA hAmin.isPrime
    cases e : LengthAt5 (staticCI5 R S') A hAmin.isPrime with
    | top => exact (hne e).elim
    | coe n => rw [e] at h1; exact_mod_cast h1
  have hLA_le_len : ∀ A (hA : A ∈ As), (LA A : ℕ∞) ≤ LengthAt5 (staticCI5 R S') A (Ideal.mem_minimalPrimesFinset.mp hA).isPrime := fun A hA => by
    dsimp only [LA]; rw [dite_eq_left hA]
    have hAmin := Ideal.mem_minimalPrimesFinset.mp hA
    have hne := hA_fin A hA hAmin.isPrime
    cases e : LengthAt5 (staticCI5 R S') A hAmin.isPrime with
    | top => exact (hne e).elim
    | coe n => simp
  have hsum_P : ∑ A ∈ As, (LA A : ℚ) * mixedDeg5 cs_P A {2, 3} ≤ MV4 P Q P P :=
    (cycleComparison5_poly5 cs_P hcsP_cov (staticCI5 R S') {2, 3} (by simpa using hdimCI) As id LA (Set.injOn_id _)
      (fun A hA => ⟨Ideal.mem_minimalPrimesFinset.mp hA, hLA_le_len A hA⟩)).trans hCI_P
  have hsum_PQ : ∑ A ∈ As, (LA A : ℚ) * mixedDeg5 cs_PQ A {2, 3} ≤ MV4 P Q (addCap5 P Q) P :=
    (cycleComparison5_poly5 cs_PQ hcsPQ_cov (staticCI5 R S') {2, 3} (by simpa using hdimCI) As id LA (Set.injOn_id _)
      (fun A hA => ⟨Ideal.mem_minimalPrimesFinset.mp hA, hLA_le_len A hA⟩)).trans hCI_PQ
  have hsum_u : ∑ A ∈ As, (LA A : ℚ) * mixedDeg5 cs_u A {2, 3} ≤ MV4 P Q unitCap5 unitCap5 :=
    (cycleComparison5_poly5 cs_u hcsu_cov (staticCI5 R S') {2, 3} (by simpa using hdimCI) As id LA (Set.injOn_id _)
      (fun A hA => ⟨Ideal.mem_minimalPrimesFinset.mp hA, hLA_le_len A hA⟩)).trans hCI_u
  have hsum_mix_wt : ∑ A ∈ As, (LA A : ℚ) * mixedDeg5 cs_mix (zFreePart5 A) {2, 3, 4} ≤ (k : ℚ) * mix5 P Q := by
    have hinj_z : Set.InjOn zFreePart5 (As : Set (Ideal Poly5s)) := fun A1 h1 A2 h2 heq => by
      have hG1 : G5 ∈ A1 := (Ideal.mem_minimalPrimesFinset.mp h1).1.2 (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
      have hG2 : G5 ∈ A2 := (Ideal.mem_minimalPrimesFinset.mp h2).1.2 (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
      rw [← zFreePart5_sup_G5 hG1, ← zFreePart5_sup_G5 hG2, heq]
    have hcyc := cycleComparison5_poly5 cs_mix hcsmix_cov (Ideal.span {R, S'}) {2, 3, 4} (by simpa using hdimRS)
      As zFreePart5 LA hinj_z (fun A hA => by
        have hAmin := Ideal.mem_minimalPrimesFinset.mp hA
        have hGA : G5 ∈ A := hAmin.1.2 (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
        have hzm := zFreePart5_minPrime_of_staticCI5 hRZ hS'Z hAmin
        exact ⟨hzm, (hLA_le_len A hA).trans (lengthAt5_staticCI5_le_zFreePart5 hRZ hS'Z hAmin.isPrime hGA)⟩)
    exact hcyc.trans hRS_mix
  have hsum_mix : ∑ A ∈ As, mixedDeg5 cs_mix (zFreePart5 A) {2, 3, 4} ≤ (k : ℚ) * mix5 P Q := by
    refine (Finset.sum_le_sum fun A hA => ?_).trans hsum_mix_wt
    have hzm := zFreePart5_minPrime_of_staticCI5 hRZ hS'Z (Ideal.mem_minimalPrimesFinset.mp hA)
    have hzd := (zFreePart5_isPrime_and_dim (Ideal.mem_minimalPrimesFinset.mp hA).isPrime
      ((Ideal.mem_minimalPrimesFinset.mp hA).1.2 (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))))).2
    have hAd := hCI_dim2 A (Ideal.mem_minimalPrimesFinset.mp hA)
    have hnn := mixedDeg5_nonneg cs_mix (zFreePart5 A) {2, 3, 4}
      ((dimLE5_iff_hilbert_le hzm.isPrime.ne_top 3).mpr (by omega))
    exact le_mul_of_one_le_left hnn (by exact_mod_cast hLA_ge1 A hA)
  have hLA_lt_p : ∀ A ∈ As, ∀ pt : Fin 5 → BaseField, A ≤ pointKer5 pt → LA A < p7000 := fun A hA pt hApt => by
    have h1 := (hA_one_le A hA pt hApt).1
    have hnn : ∀ B ∈ As, 0 ≤ (LA B : ℚ) * mixedDeg5 cs_u B {2, 3} := fun B hB =>
      mul_nonneg (Nat.cast_nonneg _) (mixedDeg5_nonneg cs_u B {2, 3}
        ((dimLE5_iff_hilbert_le (Ideal.mem_minimalPrimesFinset.mp hB).isPrime.ne_top 2).mpr (le_of_eq (hCI_dim2 B (Ideal.mem_minimalPrimesFinset.mp hB)))))
    have hsingle := (Finset.single_le_sum hnn hA).trans hsum_u
    have hq : (LA A : ℚ) < (p7000 : ℚ) := by nlinarith
    exact_mod_cast hq
  -- For each `A ∈ As`, classify `A` and pick `R_ode A` (when not a `W`-cylinder).
  -- Step 1: Peel off ALL points `Γ_peel` lying on ANY `A ∈ As` that is a `W`-cylinder, non-`flow3`-invariant,
  -- or `num3`-invariant! The remaining points `Γ_rem := Γ_RS \ Γ_peel` lie ONLY on `flow3`-invariant, `num3`-noninvariant
  -- components `A` (eliminating cross-component `num3` collisions for `r = 1`!).
  let isWCyl (A : Ideal Poly5s) : Prop := ∀ d : ℕ, varCoeff5 3 d R ∈ A
  let hasOde (A : Ideal Poly5s) : Prop :=
    ∃ R_ode : Poly5s, R_ode ∈ A ∧ sep3 R_ode ∉ A ∧ HasCap5BJ R_ode P.1 P.2.1 0 ∧
      1 ≤ R_ode.degreeOf 3 ∧ IsZFree5 R_ode ∧ TrueWeightLT5 R_ode k p7000
  have hA_dichot : ∀ A ∈ As, isWCyl A ∨ hasOde A := fun A hA =>
    trueWeightLT5_peel_pderiv hwtR (Ideal.mem_minimalPrimesFinset.mp hA).isPrime hBp hRirr.ne_zero
      ((Ideal.mem_minimalPrimesFinset.mp hA).1.2 (Ideal.subset_span (Set.mem_insert _ _))) hRBJ
  let isGoodSurf (A : Ideal Poly5s) : Prop :=
    ∃ (h : hasOde A),
      (∀ f ∈ A, flow3 (Classical.choose h) f ∈ A) ∧ num3 (Classical.choose h) (k - 2) ∉ A
  -- Helper: bound points on a single `dim = 2` prime `A ∈ As` that is cut by `D ∉ A` with `HasCap5BJ D (m*C) 0`!
  have hcut_surf_count : ∀ (A : Ideal Poly5s) (hA : A ∈ As) (C0 : Cap5) (hChC : Chamber5 C0)
      (m : ℕ) (hm : 1 ≤ m) (D : Poly5s) (hD_cap : HasCap5BJ D (m * C0.1) (m * C0.2.1) 0) (hD_not : D ∉ A)
      (Γ0 : Finset K) (hΓ0 : Γ0 ⊆ Γ_RS) (honA0 : ∀ γ ∈ Γ0, A ≤ pointKer5 (staticJetPoint5 M F γ))
      (honD0 : ∀ γ ∈ Γ0, MvPolynomial.eval (staticJetPoint5 M F γ) D = 0),
      let cs_C : Fin 5 → Class5 := ![(P, 0), (Q, 0), (C0, 0), (P, 0), UClass5]
      (Γ0.card : ℚ) ≤ (4 * (k : ℚ) + 2) * (m : ℚ) * mixedDeg5 cs_C A {2, 3} := by
    intro A hA C0 hChC m hm D hD_cap hD_not Γ0 hΓ0 honA0 honD0 cs_C
    have hAmin := Ideal.mem_minimalPrimesFinset.mp hA
    have hAdim := hCI_dim2 A hAmin
    have hAdimLE : DimLE5 A 2 := (dimLE5_iff_hilbert_le hAmin.isPrime.ne_top 2).mpr (le_of_eq hAdim)
    have hGA : G5 ∈ A := hAmin.1.2 (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
    have hRA : R ∈ A := hAmin.1.2 (Ideal.subset_span (Set.mem_insert _ _))
    let cs_m : Fin 5 → Class5 := Function.update cs_C 2 (scaleClass5 m (cs_C 2))
    have hcsC_ch : ∀ i, Chamber5 (cs_C i).1 := fun i => by fin_cases i <;> [exact hChP; exact hChQ; exact hChC; exact hChP; exact hChU]
    have hcsm_ch : ∀ i, Chamber5 (cs_m i).1 := fun i => by
      by_cases hi : i = 2
      · subst hi; simpa [cs_m, cs_C, scaleClass5] using chamber5_scale hChC m
      · simpa [cs_m, hi] using hcsC_ch i
    have hcsm_cov : CoversCoords5 cs_m := hmk_cov cs_m (by simp [cs_m, cs_C]; exact hb3) (by simp [cs_m, cs_C]; exact hj3) (by simp [cs_m, cs_C, UClass5])
    let J := A ⊔ Ideal.span {D}
    let Ts := J.minimalPrimesFinset
    have hcov : Γ0 ⊆ Ts.biUnion fun C => Γ0.filter fun γ => C ≤ pointKer5 (staticJetPoint5 M F γ) := fun γ hγ => by
      have hle : J ≤ pointKer5 (staticJetPoint5 M F γ) := sup_le (honA0 γ hγ)
        ((Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr (honD0 γ hγ)))
      haveI : (pointKer5 (staticJetPoint5 M F γ)).IsPrime := RingHom.ker_isPrime _
      obtain ⟨C, hCm, hCpt⟩ := Ideal.exists_minimalPrimes_le hle
      exact Finset.mem_biUnion.mpr ⟨C, Ideal.mem_minimalPrimesFinset.mpr hCm, Finset.mem_filter.mpr ⟨hγ, hCpt⟩⟩
    have hcard_le : (Γ0.card : ℚ) ≤ ∑ C ∈ Ts, ((Γ0.filter fun γ => C ≤ pointKer5 (staticJetPoint5 M F γ)).card : ℚ) := by
      exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have hdiv := divisorBound5_poly5_BJ cs_m hcsm_cov A {3} 2 hAmin.isPrime (by decide) (by simpa using hAdimLE)
      D (by simpa [cs_m, cs_C, scaleClass5, scaleCap5] using hD_cap) hD_not Ts id (fun _ => 1) (Set.injOn_id _)
      (fun C hC => ⟨Ideal.mem_minimalPrimesFinset.mp hC, one_le_lengthAt5 (Ideal.mem_minimalPrimesFinset.mp hC).isPrime (Ideal.mem_minimalPrimesFinset.mp hC).1.2⟩)
    simp only [id_eq, Nat.cast_one, one_mul] at hdiv
    rw [mixedDeg5_scale_slot hcsC_ch A {2, 3} 2 (by decide) m hm] at hdiv
    haveI : A.IsPrime := hAmin.isPrime
    refine hcard_le.trans ?_
    calc ∑ C ∈ Ts, ((Γ0.filter fun γ => C ≤ pointKer5 (staticJetPoint5 M F γ)).card : ℚ)
        ≤ ∑ C ∈ Ts, (4 * (k : ℚ) + 2) * curveDeg5 C (P, 0) := by
          refine Finset.sum_le_sum fun C hC => ?_
          have hCm := Ideal.mem_minimalPrimesFinset.mp hC
          have hCdim : (MvPolynomial.affineHilbertPolynomial C).natDegree = 1 := by
            have := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hD_not hCm; omega
          have hCdimLE : DimLE5 C 1 := (dimLE5_iff_hilbert_le hCm.isPrime.ne_top 1).mpr (le_of_eq hCdim)
          have hCnd0 : ¬ DimLE5 C 0 := fun h0 => by have := (dimLE5_iff_hilbert_le hCm.isPrime.ne_top 0).mp h0; omega
          exact static_curve_count_A4 M F hT_lt hkT hkp hCm.isPrime hCdimLE hCnd0
            (hCm.1.2 (Ideal.mem_sup_left hGA)) hChP hb1 hj3 hBp hRirr.ne_zero
            (hCm.1.2 (Ideal.mem_sup_left hRA)) hRBJ
            ((Finset.filter_subset _ _).trans (hΓ0.trans hsub)) (staticJetPoint5 M F) (fun _ _ _ _ _ => rfl)
            (fun γ hγ => (Finset.mem_filter.mp hγ).2)
      _ = (4 * (k : ℚ) + 2) * ∑ C ∈ Ts, curveDeg5 C (P, 0) := (Finset.mul_sum _ _ _).symm
      _ = (4 * (k : ℚ) + 2) * ∑ C ∈ Ts, mixedDeg5 cs_m C {3} := by
          congr 1; refine Finset.sum_congr rfl fun C hC => ?_
          have hCm := Ideal.mem_minimalPrimesFinset.mp hC
          have hCdim : (MvPolynomial.affineHilbertPolynomial C).natDegree = 1 := by
            have := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hD_not hCm; omega
          have hCdimLE : DimLE5 C 1 := (dimLE5_iff_hilbert_le hCm.isPrime.ne_top 1).mpr (le_of_eq hCdim)
          symm
          rw [mixedDeg5_curve_eq_curveDeg5_at hCdimLE hcsm_ch (i := 3)
            (by have : (0 : Fin 5) ∈ Finset.univ.erase (3 : Fin 5) := by decide
                have h := Finset.single_le_sum (f := fun t : Fin 5 => (cs_m t).1.1) (fun _ _ => Nat.zero_le _) this
                change P.1 ≤ _ at h; omega)
            (by have : (0 : Fin 5) ∈ Finset.univ.erase (3 : Fin 5) := by decide
                have h := Finset.single_le_sum (f := fun t : Fin 5 => (cs_m t).1.2.1) (fun _ _ => Nat.zero_le _) this
                change P.2.1 ≤ _ at h; omega)
            (by have : (4 : Fin 5) ∈ Finset.univ.erase (3 : Fin 5) := by decide
                have h := Finset.single_le_sum (f := fun t : Fin 5 => (cs_m t).2) (fun _ _ => Nat.zero_le _) this
                change 1 ≤ _ at h; omega)]
          simp [cs_m, cs_C]
      _ ≤ (4 * (k : ℚ) + 2) * ((m : ℚ) * mixedDeg5 cs_C A {2, 3}) := mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = (4 * (k : ℚ) + 2) * (m : ℚ) * mixedDeg5 cs_C A {2, 3} := by ring
  -- Split `As` into `As_bad` (peeled surfaces, including any `A` that is `num3`-invariant for any component's `R_ode`)
  -- and `As_good = As \ As_bad` (strictly good surfaces, free of cross-component `num3` collisions!).
  let isBadComp (A : Ideal Poly5s) : Prop :=
    ¬ isGoodSurf A ∨
    ∃ A0 ∈ As, ∃ h : hasOde A0,
      Classical.choose h ∈ A ∧ sep3 (Classical.choose h) ∉ A ∧ num3 (Classical.choose h) (k - 2) ∈ A
  let As_bad := As.filter isBadComp
  let As_good := As.filter (fun A => ¬ isBadComp A)
  let Γ_bad := Γ_RS.filter fun γ => ∃ A ∈ As_bad, A ≤ pointKer5 (staticJetPoint5 M F γ)
  let Γ_good := Γ_RS.filter fun γ => ¬ ∃ A ∈ As_bad, A ≤ pointKer5 (staticJetPoint5 M F γ)
  have hpart_RS : (Γ_RS.card : ℚ) = (Γ_bad.card : ℚ) + (Γ_good.card : ℚ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := Γ_RS)
      (p := fun γ => ∃ A ∈ As_bad, A ≤ pointKer5 (staticJetPoint5 M F γ))).symm
  -- Helper: bound `Γ_A` for ANY `A ∈ As` given an ODE `R_ode` on `A` that is `num3`-invariant whenever `A` is `flow3`-invariant!
  have hbad_with_ode : ∀ (A : Ideal Poly5s) (hA : A ∈ As) (R_ode : Poly5s)
      (hOde_A : R_ode ∈ A) (hsep_not : sep3 R_ode ∉ A) (hOde_cap : HasCap5BJ R_ode P.1 P.2.1 0)
      (_hOde_W : 1 ≤ R_ode.degreeOf 3) (hOde_Z : IsZFree5 R_ode) (hOde_wt : TrueWeightLT5 R_ode k p7000)
      (hnum_if_flow : (∀ f ∈ A, flow3 R_ode f ∈ A) → num3 R_ode (k - 2) ∈ A),
      ((Γ_RS.filter fun γ => A ≤ pointKer5 (staticJetPoint5 M F γ)).card : ℚ) ≤
        (28 * (k : ℚ) + 9) * (LA A : ℚ) * mixedDeg5 cs_P A {2, 3} +
        (4 * (k : ℚ) + 2) * (LA A : ℚ) * mixedDeg5 cs_PQ A {2, 3} := by
    intro A hA R_ode hOde_A hsep_not hOde_cap _hOde_W hOde_Z hOde_wt hnum_if_flow
    have hAmin := Ideal.mem_minimalPrimesFinset.mp hA
    have hAdim := hCI_dim2 A hAmin
    have hAdimLE : DimLE5 A 2 := (dimLE5_iff_hilbert_le hAmin.isPrime.ne_top 2).mpr (le_of_eq hAdim)
    let Γ_A := Γ_RS.filter fun γ => A ≤ pointKer5 (staticJetPoint5 M F γ)
    have hP_nn : 0 ≤ mixedDeg5 cs_P A {2, 3} := mixedDeg5_nonneg cs_P A {2, 3} (by simpa using hAdimLE)
    have hPQ_nn : 0 ≤ mixedDeg5 cs_PQ A {2, 3} := mixedDeg5_nonneg cs_PQ A {2, 3} (by simpa using hAdimLE)
    have hLA1 : (1 : ℚ) ≤ (LA A : ℚ) := by exact_mod_cast hLA_ge1 A hA
    have hk0 : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
    have hLA_P : mixedDeg5 cs_P A {2, 3} ≤ (LA A : ℚ) * mixedDeg5 cs_P A {2, 3} :=
      le_mul_of_one_le_left hP_nn hLA1
    have hLA_PQ : 0 ≤ (LA A : ℚ) * mixedDeg5 cs_PQ A {2, 3} :=
      mul_nonneg (by linarith) hPQ_nn
    rw [mul_assoc (28 * (k : ℚ) + 9), mul_assoc (4 * (k : ℚ) + 2)]
    by_cases hemp : Γ_A = ∅
    · change (Γ_A.card : ℚ) ≤ _; rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
    obtain ⟨γ_w, hγ_w⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    have hLA_lt : LA A < p7000 := hLA_lt_p A hA (staticJetPoint5 M F γ_w) (Finset.mem_filter.mp hγ_w).2
    have h1P : 1 ≤ mixedDeg5 cs_P A {2, 3} := (hA_one_le A hA (staticJetPoint5 M F γ_w) (Finset.mem_filter.mp hγ_w).2).2
    -- Split `Γ_A = Γ_sep ∪ Γ_reg` by `eval (sep3 R_ode) = 0` vs `≠ 0`.
    let Γ_sep := Γ_A.filter fun γ => MvPolynomial.eval (staticJetPoint5 M F γ) (sep3 R_ode) = 0
    let Γ_reg := Γ_A.filter fun γ => MvPolynomial.eval (staticJetPoint5 M F γ) (sep3 R_ode) ≠ 0
    have hsp : (Γ_A.card : ℚ) = (Γ_sep.card : ℚ) + (Γ_reg.card : ℚ) := by
      exact_mod_cast (Finset.card_filter_add_card_filter_not (s := Γ_A)
        (p := fun γ => MvPolynomial.eval (staticJetPoint5 M F γ) (sep3 R_ode) = 0)).symm
    have hsep_bd : (Γ_sep.card : ℚ) ≤ (4 * (k : ℚ) + 2) * mixedDeg5 cs_P A {2, 3} := by
      have hsep_cap : HasCap5BJ (sep3 R_ode) (1 * P.1) (1 * P.2.1) 0 := by
        simpa using ((box5_of_hasCap5BJ hOde_cap).sep.mono (by omega) (by omega) le_rfl).toHasCap5BJ
      have h := hcut_surf_count A hA P hChP 1 le_rfl (sep3 R_ode) hsep_cap hsep_not Γ_sep
        ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
        (fun γ hγ => (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).2)
        (fun γ hγ => (Finset.mem_filter.mp hγ).2)
      simpa [cs_P] using h
    have hev_flow_iter : ∀ γ ∈ Γ_reg, ∀ f : Poly5s, IsZFree5 f →
        MvPolynomial.eval (staticJetPoint5 M F γ) f = 0 →
        ∀ r : ℕ, MvPolynomial.eval (staticJetPoint5 M F γ) ((flow3 R_ode)^[r] f) = 0 := fun γ hγ => by
      have honOde : MvPolynomial.eval (staticJetPoint5 M F γ) R_ode = 0 :=
        RingHom.mem_ker.mp ((Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).2 hOde_A)
      have hflow_z : ∀ r g, IsZFree5 g → IsZFree5 ((flow3 R_ode)^[r] g) := by
        intro r; induction r with | zero => intro g hg; exact hg | succ r ih => intro g hg; rw [Function.iterate_succ_apply']; exact isZFree5_flow3 hOde_Z (ih g hg)
      intro f hfZ hf0 r; induction r with
      | zero => exact hf0
      | succ r ih =>
        rw [Function.iterate_succ_apply']
        change MvPolynomial.eval (polyJetPoint5 (liftPoly (F.scalar γ))) (flow3 R_ode ((flow3 R_ode)^[r] f)) = 0
        rw [eval_flow3 hOde_Z (hflow_z r f hfZ) honOde]
        change _ * dX (MvPolynomial.eval (staticJetPoint5 M F γ) ((flow3 R_ode)^[r] f)) = 0
        rw [ih, dX_zero, mul_zero]
    have hL_eq : (LengthAt5 (staticCI5 R S') A hAmin.isPrime).toNat = LA A := by dsimp only [LA]; rw [dite_eq_left hA]
    rcases flow3_invariant_or_exists_iter_not_mem (R_ode := R_ode) hAmin.isPrime hAmin
      (hA_fin A hA hAmin.isPrime) (hL_eq ▸ hLA_lt) with hflowA | ⟨r, hr1, hrL, hR_esc⟩ | ⟨r, hr1, hrL, hS'_esc⟩
    · -- Subcase 2a: `A` IS `flow3 R_ode`-invariant -> `num3 R_ode (k - 2) ∈ A`!
      have hnum_in : num3 R_ode (k - 2) ∈ A := hnum_if_flow hflowA
      -- Apply `invariant_trajectory_char_p_A4` (`r = 2`) + `surface_family_count_param`!
      obtain ⟨A_L, hAL_prime, hAL_dim, hS_not_AL, honAL, _, hfin_cut2⟩ :=
        invariant_trajectory_char_p_A4 M F hkp hRZ hS'Z hOde_Z hwtR hwtS' hOde_wt hAmin.isPrime hAmin.1.2 hOde_A
          hsep_not hnum_in hflowA (Or.inr rfl) hAdim (fun A' hA' => le_of_eq (hCI_dim2 A' hA')) (fun h => by omega)
      let xB : BaseField := algebraMap (Polynomial L) BaseField Polynomial.X
      let LX : MvPolynomial (Fin (k + 1)) BaseField := ∑ j : Fin (k + 1), MvPolynomial.C (xB ^ (j : ℕ)) * MvPolynomial.X j
      let A_c := A_L.map (MvPolynomial.map (algebraMap L BaseField))
      have hLX_hom : LX.IsHomogeneous 1 := MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => by
        simpa using (MvPolynomial.isHomogeneous_C (Fin (k + 1)) (xB ^ (j : ℕ))).mul (MvPolynomial.isHomogeneous_X BaseField j)
      have hInf_B : Infinite BaseField := Infinite.of_injective (algebraMap L BaseField)
        ((IsFractionRing.injective (Polynomial L) BaseField).comp Polynomial.C_injective)
      -- Check whether `∃ c0 : BaseField, X 0 - C c0 ∈ A` (constant `Y` -> `|Γ_reg| ≤ 1`!).
      by_cases hconstY : ∃ c0 : BaseField, MvPolynomial.X 0 - MvPolynomial.C c0 ∈ A
      · obtain ⟨c0, hc0⟩ := hconstY
        have hcard1 : Γ_reg.card ≤ 1 := static_curve_count_constY_A4 M F hAmin.isPrime
          (fun h0 => by
            have hc := congrArg (fun p : Poly5s => p.coeff (Finsupp.single 0 1)) h0
            rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X', MvPolynomial.coeff_C, ite_eq_left rfl,
              ite_eq_right (Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)), sub_zero, MvPolynomial.coeff_zero] at hc
            exact one_ne_zero hc)
          hc0 (isFree5_sub (isFree5_X_of_ne (by decide)) (isFree5_C 1 _))
          (isFree5_sub (isFree5_X_of_ne (by decide)) (isFree5_C 2 _))
          (isFree5_sub (isFree5_X_of_ne (by decide)) (isFree5_C 3 _))
          (isFree5_sub (isFree5_X_of_ne (by decide)) (isFree5_C 4 _))
          ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hsub))
          (staticJetPoint5 M F) (fun _ _ => rfl)
          (fun γ hγ => (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).2)
        have hq1 : (Γ_reg.card : ℚ) ≤ 1 := by exact_mod_cast hcard1
        change (Γ_A.card : ℚ) ≤ _
        nlinarith
      · push Not at hconstY
        -- Two generic cuts `(a1, t2, a2)` bounding `affineDegree A_c ≤ 2 * k * mixedDeg5 cs_P A {2, 3}`!
        let PsA1 : Finset (Ideal (MvPolynomial (Fin (k + 1)) BaseField)) :=
          insert A_c (A_c ⊔ Ideal.span {jetCoeffAlgHom5 k (sep3 R_ode)}).minimalPrimesFinset
        obtain ⟨badA1, hbadA1⟩ := exists_scalar_avoiding_primes5 PsA1
          (fun Q hQ => by
          rcases Finset.mem_insert.mp hQ with rfl | hQm
          · exact hAL_prime
          · exact (Ideal.mem_minimalPrimesFinset.mp hQm).isPrime)
          LX 1 (fun Q hQ h1 => by
            rcases Finset.mem_insert.mp hQ with rfl | hQm
            · exact hAL_prime.ne_top (Ideal.eq_top_of_isUnit_mem A_c h1 isUnit_one)
            · exact (Ideal.mem_minimalPrimesFinset.mp hQm).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem Q h1 isUnit_one))
        obtain ⟨a1, ha1⟩ := Set.Infinite.nonempty (Set.infinite_univ.sdiff badA1.finite_toSet)
        have hLX_nA : LX - MvPolynomial.C a1 ∉ A_c := by simpa [mul_one] using hbadA1 a1 ha1.2 A_c (Finset.mem_insert_self _ _)
        have hLX_nAS : ∀ Q ∈ (A_c ⊔ Ideal.span {jetCoeffAlgHom5 k (sep3 R_ode)}).minimalPrimes, LX - MvPolynomial.C a1 ∉ Q :=
          fun Q hQ => by simpa [mul_one] using hbadA1 a1 ha1.2 Q (Finset.mem_insert_of_mem (Ideal.mem_minimalPrimesFinset.mpr hQ))
        obtain ⟨_, hnzd_LX⟩ := mccoy_nzd_LX k A_L
        let A1 := A_c ⊔ Ideal.span {LX - MvPolynomial.C a1}
        have hA1_drop : (MvPolynomial.affineHilbertPolynomial A1).natDegree ≤ 1 := by
          have hcut := (MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
            hAL_prime hLX_nA ((MvPolynomial.totalDegree_sub _ _).trans (max_le hLX_hom.totalDegree_le (MvPolynomial.totalDegree_C a1 ▸ Nat.zero_le 1)))).1
          rw [show (MvPolynomial.affineHilbertPolynomial A_c).natDegree = 2 from hAL_dim] at hcut; dsimp only [A1]; omega
        obtain ⟨hA1_dim, hA_le_A1⟩ := affineDegree_le_linear_cut_of_nzd hAL_prime.ne_top hLX_hom a1
          (by rw [hAL_dim]; exact hA1_drop) hnzd_LX (by rw [hAL_dim]; omega)
        rw [hAL_dim] at hA1_dim
        have hA1S_dim0 : (MvPolynomial.affineHilbertPolynomial (A1 ⊔ Ideal.span {jetCoeffAlgHom5 k (sep3 R_ode)})).natDegree = 0 := by
          have hAS_le1 : (MvPolynomial.affineHilbertPolynomial (A_c ⊔ Ideal.span {jetCoeffAlgHom5 k (sep3 R_ode)})).natDegree ≤ 1 := by
            have hcut := (MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
              hAL_prime hS_not_AL (b := (jetCoeffAlgHom5 k (sep3 R_ode)).totalDegree) le_rfl).1
            have hdimAc : (MvPolynomial.affineHilbertPolynomial A_c).natDegree = 2 := hAL_dim
            rw [hdimAc] at hcut; omega
          have heq_sup : A1 ⊔ Ideal.span {jetCoeffAlgHom5 k (sep3 R_ode)} =
              (A_c ⊔ Ideal.span {jetCoeffAlgHom5 k (sep3 R_ode)}) ⊔ Ideal.span {LX - MvPolynomial.C a1} := by
            dsimp only [A1]; rw [sup_assoc, sup_comm (Ideal.span {LX - MvPolynomial.C a1}), ← sup_assoc]
          rw [heq_sup]; exact Nat.eq_zero_of_le_zero (natDegree_cut_le_pred_of_not_mem_minimalPrimes5 (r := 1) le_rfl hAS_le1 hLX_nAS)
        have hfin_A1S := MvPolynomial.moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hA1S_dim0
        obtain ⟨t2, _, hnzd_Lt2⟩ := exists_t2_nzd_Lt k A1
        let Lt2 : MvPolynomial (Fin (k + 1)) BaseField := ∑ j : Fin (k + 1), MvPolynomial.C (t2 ^ (j : ℕ)) * MvPolynomial.X j
        have hLt2_hom : Lt2.IsHomogeneous 1 := MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => by
          simpa using (MvPolynomial.isHomogeneous_C (Fin (k + 1)) (t2 ^ (j : ℕ))).mul (MvPolynomial.isHomogeneous_X BaseField j)
        let I01 := A ⊔ Ideal.span {MvPolynomial.X 0 - MvPolynomial.C a1}
        let I1 := satBy5 I01 (sep3 R_ode)
        have hAss_fin := associatedPrimes.finite Poly5s (Poly5s ⧸ I1)
        obtain ⟨badA2_A, hbadA2_A⟩ := exists_scalar_avoiding_primes5 A1.minimalPrimesFinset
          (fun Q hQ => (Ideal.mem_minimalPrimesFinset.mp hQ).isPrime) Lt2 1
          (fun Q hQ h1 => (Ideal.mem_minimalPrimesFinset.mp hQ).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem Q h1 isUnit_one))
        let T0 := ∑ r ∈ Finset.range (k + 1), MvPolynomial.C ((t2 - xB) ^ r * ((r.factorial : ℕ) : BaseField)⁻¹) * clearedDeriv3 R_ode k r
        obtain ⟨badA2_I, hbadA2_I⟩ := exists_scalar_avoiding_primes5 hAss_fin.toFinset
          (fun Q hQ => (hAss_fin.mem_toFinset.mp hQ).1) T0 (sep3 R_ode ^ (2 * (k - 3) - 1))
          (fun Q hQ hpow => not_mem_associatedPrimes_satBy5 I01 (sep3 R_ode) (hAss_fin.mem_toFinset.mp hQ)
            ((hAss_fin.mem_toFinset.mp hQ).1.mem_of_pow_mem _ hpow))
        obtain ⟨a2, ha2_not, huS_A2⟩ := exists_scalar_making_unit A1 (jetCoeffAlgHom5 k (sep3 R_ode)) Lt2 hfin_A1S (badA2_A ∪ badA2_I)
        let A2 := A1 ⊔ Ideal.span {Lt2 - MvPolynomial.C a2}
        have hA2_eq : A2 = A_c ⊔ Ideal.span {LX - MvPolynomial.C a1, Lt2 - MvPolynomial.C a2} := by
          dsimp only [A2, A1]; rw [sup_assoc, ← Ideal.span_union, Set.union_singleton, Set.pair_comm]
        have hA2_dim0 : (MvPolynomial.affineHilbertPolynomial A2).natDegree = 0 :=
          Nat.eq_zero_of_le_zero (natDegree_cut_le_pred_of_not_mem_minimalPrimes5 (r := 1) le_rfl (le_of_eq hA1_dim)
            (fun Q hQ => by simpa [mul_one] using hbadA2_A a2 (fun h => ha2_not (Finset.mem_union_left _ h)) Q (Ideal.mem_minimalPrimesFinset.mpr hQ)))
        have hA1_ne_top : A1 ≠ ⊤ := fun htop => by
          have h0 : (MvPolynomial.affineHilbertPolynomial A1).natDegree = 2 - 1 := hA1_dim
          rw [htop, MvPolynomial.affineHilbertPolynomial_top, Polynomial.natDegree_zero] at h0; omega
        have hA1_le_A2 := (affineDegree_le_linear_cut_of_nzd hA1_ne_top hLt2_hom a2 (by rw [hA1_dim, hA2_dim0]) hnzd_Lt2 (by rw [hA1_dim])).2
        have : Module.Finite BaseField (MvPolynomial (Fin (k + 1)) BaseField ⧸ A2) :=
          MvPolynomial.moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hA2_dim0
        have htay_reg : IsLeftRegular (Ideal.Quotient.mk I1 (taylorCut3 R_ode k t2 a2)) := fun u v huv => by
          dsimp only at huv
          have hsub0 : Ideal.Quotient.mk I1 (taylorCut3 R_ode k t2 a2) * (u - v) = 0 := by rw [mul_sub, huv, sub_self]
          by_contra hne
          have hzd : taylorCut3 R_ode k t2 a2 ∈ ⋃ Q ∈ associatedPrimes Poly5s (Poly5s ⧸ I1), (Q : Set Poly5s) := by
            rw [biUnion_associatedPrimes_eq_zero_divisors]; exact ⟨u - v, sub_ne_zero.mpr hne, hsub0⟩
          obtain ⟨Q, hQ, hmem⟩ := Set.mem_iUnion₂.mp hzd
          exact hbadA2_I a2 (fun h => ha2_not (Finset.mem_union_right _ h)) Q (hAss_fin.mem_toFinset.mpr hQ) hmem
        have hX0_reg : IsLeftRegular (Ideal.Quotient.mk A (MvPolynomial.X 0 - MvPolynomial.C a1)) := by
          let _ := hAmin.isPrime; exact IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp (hconstY a1))
        have hdim_I01 : DimLE5 I01 1 := dimLE5_after_section hX0_reg hAdimLE
        have hdim_I1 : DimLE5 I1 1 := dimLE5_of_le (le_satBy5 I01 (sep3 R_ode)) hdim_I01
        let I2 := I1 ⊔ Ideal.span {taylorCut3 R_ode k t2 a2}
        have hdim_I2 : DimLE5 I2 0 := dimLE5_after_section htay_reg hdim_I1
        have hfin_I2 : Module.Finite BaseField (Poly5s ⧸ I2) := by
          by_cases htop : I2 = ⊤
          · rw [htop]; have : Subsingleton (Poly5s ⧸ (⊤ : Ideal Poly5s)) := Ideal.Quotient.subsingleton_iff.mpr rfl; infer_instance
          · exact MvPolynomial.moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero (Nat.eq_zero_of_le_zero ((dimLE5_iff_hilbert_le htop 0).mp hdim_I2))
        let cs_2k := Function.update cs_P 2 (scaleClass5 (2 * k) (cs_P 2))
        have hcs2k_cov : CoversCoords5 cs_2k := hmk_cov cs_2k (by simp [cs_2k, cs_P]; exact hb3) (by simp [cs_2k, cs_P]; exact hj3) (by simp [cs_2k, cs_P, UClass5])
        have hI2_deg : (Module.finrank BaseField (Poly5s ⧸ I2) : ℚ) ≤ (2 * k : ℚ) * mixedDeg5 cs_P A {2, 3} := by
          rw [← mixedDeg5_empty_eq_finrank hcs2k_cov hdim_I2]
          have hcut2 := properCut5_poly5_BJ cs_2k I1 ∅ 2 (by simp) (by simpa using hdim_I1)
            (taylorCut3 R_ode k t2 a2) (by simpa [cs_2k, cs_P, scaleClass5, scaleCap5] using cap_taylorCut3 hb1 hj3 hOde_cap hk4 t2 a2) htay_reg
          have hmono := mixedDeg5_mono_ideal hcs2k_cov (le_satBy5 I01 (sep3 R_ode)) (S := {2}) (by simpa using hdim_I01)
          have hX0_box : Box5 (MvPolynomial.X 0) P.1 P.2.1 0 := fun m hm => by
            rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; simp; omega
          have hC0_box : Box5 (MvPolynomial.C a1) P.1 P.2.1 0 := fun m hm => by
            have := Finset.mem_singleton.mp (MvPolynomial.support_C_subset hm); subst this; simp
          have hX0_cap : HasCap5BJ (MvPolynomial.X 0 - MvPolynomial.C a1) P.1 P.2.1 0 := (hX0_box.sub hC0_box).toHasCap5BJ
          have hcut1 := properCut5_poly5_BJ cs_2k A {2} 3 (by decide) (by simpa using hAdimLE)
            (MvPolynomial.X 0 - MvPolynomial.C a1) (by simpa [cs_2k, cs_P] using hX0_cap) hX0_reg
          rw [show insert (3 : Fin 5) ({2} : Finset (Fin 5)) = {2, 3} by decide] at hcut1
          have hsc := mixedDeg5_scale_slot hcsP_ch A {2, 3} 2 (by decide) (2 * k) (by omega)
          calc mixedDeg5 cs_2k I2 ∅ ≤ mixedDeg5 cs_2k I1 {2} := by simpa using hcut2
            _ ≤ mixedDeg5 cs_2k I01 {2} := hmono
            _ ≤ mixedDeg5 cs_2k A {2, 3} := hcut1
            _ = (2 * k : ℚ) * mixedDeg5 cs_P A {2, 3} := by simpa [cs_2k, Nat.cast_mul, Nat.cast_ofNat] using hsc
        have hfin_cmp := hfin_cut2 a1 t2 a2 I1 (le_satBy5 I01 (sep3 R_ode)) le_rfl (hA2_eq ▸ huS_A2) hfin_I2
        rw [← hA2_eq] at hfin_cmp
        have hA_deg_le : MvPolynomial.affineDegree A_c ≤ (2 * k : ℚ) * mixedDeg5 cs_P A {2, 3} := by
          calc MvPolynomial.affineDegree A_c ≤ MvPolynomial.affineDegree A1 := hA_le_A1
            _ ≤ MvPolynomial.affineDegree A2 := hA1_le_A2
            _ = (Module.finrank BaseField (MvPolynomial (Fin (k + 1)) BaseField ⧸ A2) : ℚ) := MvPolynomial.affineDegree_eq_finrank A2
            _ ≤ (Module.finrank BaseField (Poly5s ⧸ I2) : ℚ) := by exact_mod_cast hfin_cmp
            _ ≤ (2 * k : ℚ) * mixedDeg5 cs_P A {2, 3} := hI2_deg
        have hcnt := surface_family_count_param M F hT_lt hkT hAL_prime hAL_dim
          ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hsub))
          (fun γ hγ => honAL γ (hsub (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1)
            (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).2 (Finset.mem_filter.mp hγ).2)
        change (Γ_A.card : ℚ) ≤ _
        nlinarith
    · -- Subcase 2b: `(flow3 R_ode)^[r] R ∉ A` (`1 ≤ r ≤ LA A`)!
      have hr_le : r ≤ LA A := hL_eq ▸ hrL
      have hbox_r : Box5 ((flow3 R_ode)^[r] R) ((2 * r * P.1 : ℕ) : ℤ) ((2 * r * P.2.1 : ℕ) : ℤ) 0 := by
        have hiter : ∀ n : ℕ, Box5 ((flow3 R_ode)^[n] R) ((n + 1 : ℕ) * P.1) ((n + 1 : ℕ) * P.2.1) 0 := by
          intro n; induction n with
          | zero => simpa using box5_of_hasCap5BJ hRBJ
          | succ n ih =>
            rw [Function.iterate_succ_apply']
            exact ((box5_of_hasCap5BJ hOde_cap).flow ih).mono (by push_cast; linarith) (by push_cast; linarith) le_rfl
        exact (hiter r).mono (by push_cast; nlinarith) (by push_cast; nlinarith) le_rfl
      have hreg_bd := hcut_surf_count A hA P hChP (2 * r) (by omega) ((flow3 R_ode)^[r] R)
        (by simpa [Nat.cast_mul, mul_assoc] using hbox_r.toHasCap5BJ) hR_esc Γ_reg
        ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
        (fun γ hγ => (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).2)
        (fun γ hγ => hev_flow_iter γ hγ R hRZ (honR γ (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1) r)
      have hrQ : (r : ℚ) ≤ (LA A : ℚ) := by exact_mod_cast hr_le
      have hrP : (r : ℚ) * mixedDeg5 cs_P A {2, 3} ≤ (LA A : ℚ) * mixedDeg5 cs_P A {2, 3} :=
        mul_le_mul_of_nonneg_right hrQ hP_nn
      change (Γ_reg.card : ℚ) ≤ (4 * (k : ℚ) + 2) * ((2 * r : ℕ) : ℚ) * mixedDeg5 cs_P A {2, 3} at hreg_bd
      have hreg_bd' : (Γ_reg.card : ℚ) ≤ (8 * (k : ℚ) + 4) * ((LA A : ℚ) * mixedDeg5 cs_P A {2, 3}) := by
        push_cast at hreg_bd
        have hstep : (4 * (k : ℚ) + 2) * (2 * (r : ℚ)) * mixedDeg5 cs_P A {2, 3} =
            (8 * (k : ℚ) + 4) * ((r : ℚ) * mixedDeg5 cs_P A {2, 3}) := by ring
        rw [hstep] at hreg_bd
        exact hreg_bd.trans (mul_le_mul_of_nonneg_left hrP (by linarith))
      change (Γ_A.card : ℚ) ≤ _
      nlinarith
    · -- Subcase 2c: `(flow3 R_ode)^[r] S' ∉ A` (`1 ≤ r ≤ LA A`)!
      have hr_le : r ≤ LA A := hL_eq ▸ hrL
      have hbox_r : Box5 ((flow3 R_ode)^[r] S') ((r * (P.1 + Q.1) : ℕ) : ℤ) ((r * (P.2.1 + Q.2.1) : ℕ) : ℤ) 0 := by
        have hiter : ∀ n : ℕ, Box5 ((flow3 R_ode)^[n] S') (Q.1 + n * P.1) (Q.2.1 + n * P.2.1) 0 := by
          intro n; induction n with
          | zero => simpa using box5_of_hasCap5BJ hS'BJ
          | succ n ih =>
            rw [Function.iterate_succ_apply']
            exact ((box5_of_hasCap5BJ hOde_cap).flow ih).mono (by push_cast; linarith) (by push_cast; linarith) le_rfl
        exact (hiter r).mono (by push_cast; nlinarith) (by push_cast; nlinarith) le_rfl
      have hreg_bd := hcut_surf_count A hA (addCap5 P Q) (chamber5_add hChP hChQ) r hr1 ((flow3 R_ode)^[r] S')
        (by simpa [addCap5, Nat.cast_mul, mul_assoc] using hbox_r.toHasCap5BJ) hS'_esc Γ_reg
        ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
        (fun γ hγ => (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).2)
        (fun γ hγ => hev_flow_iter γ hγ S' hS'Z (honS' γ (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1) r)
      have hrQ : (r : ℚ) ≤ (LA A : ℚ) := by exact_mod_cast hr_le
      have hrPQ : (r : ℚ) * mixedDeg5 cs_PQ A {2, 3} ≤ (LA A : ℚ) * mixedDeg5 cs_PQ A {2, 3} :=
        mul_le_mul_of_nonneg_right hrQ hPQ_nn
      change (Γ_reg.card : ℚ) ≤ (4 * (k : ℚ) + 2) * (r : ℚ) * mixedDeg5 cs_PQ A {2, 3} at hreg_bd
      have hreg_bd' : (Γ_reg.card : ℚ) ≤ (4 * (k : ℚ) + 2) * ((LA A : ℚ) * mixedDeg5 cs_PQ A {2, 3}) := by
        rw [mul_assoc] at hreg_bd
        exact hreg_bd.trans (mul_le_mul_of_nonneg_left hrPQ (by linarith))
      change (Γ_A.card : ℚ) ≤ _
      nlinarith
  -- Bound `Γ_A` on any `A ∈ As_bad` using either `wCylinder_count_A4` or `hbad_with_ode`!
  have hbad_comp : ∀ A ∈ As_bad,
      ((Γ_RS.filter fun γ => A ≤ pointKer5 (staticJetPoint5 M F γ)).card : ℚ) ≤
        (28 * (k : ℚ) + 9) * (LA A : ℚ) * mixedDeg5 cs_P A {2, 3} +
        (4 * (k : ℚ) + 2) * (LA A : ℚ) * mixedDeg5 cs_PQ A {2, 3} := by
    intro A hAbad
    have hA : A ∈ As := (Finset.mem_filter.mp hAbad).1
    have hbadA : isBadComp A := (Finset.mem_filter.mp hAbad).2
    have hAmin := Ideal.mem_minimalPrimesFinset.mp hA
    have hAdim := hCI_dim2 A hAmin
    have hAdimLE : DimLE5 A 2 := (dimLE5_iff_hilbert_le hAmin.isPrime.ne_top 2).mpr (le_of_eq hAdim)
    have hGA : G5 ∈ A := hAmin.1.2 (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
    have hP_nn : 0 ≤ mixedDeg5 cs_P A {2, 3} := mixedDeg5_nonneg cs_P A {2, 3} (by simpa using hAdimLE)
    have hPQ_nn : 0 ≤ mixedDeg5 cs_PQ A {2, 3} := mixedDeg5_nonneg cs_PQ A {2, 3} (by simpa using hAdimLE)
    have hLA1 : (1 : ℚ) ≤ (LA A : ℚ) := by exact_mod_cast hLA_ge1 A hA
    rcases hbadA with hnotgood | ⟨A0, _, hode0, hOde_A, hsep_not, hnum_in⟩
    · rcases hA_dichot A hA with hWcyl | hode
      · have hwc := wCylinder_count_A4 M F hT_lt hkT hkp hAmin.isPrime hAdim hGA hChP hb1 hj3 hBp
          hRirr hRW hRBJ hWcyl ((Finset.filter_subset _ _).trans hsub)
          (fun γ hγ => (Finset.mem_filter.mp hγ).2) hcsP_ch rfl rfl
          (by have : (0 : Fin 5) ∈ Finset.univ.erase (3 : Fin 5) := by decide
              have h := Finset.single_le_sum (f := fun t : Fin 5 => (cs_P t).1.1) (fun _ _ => Nat.zero_le _) this
              change P.1 ≤ _ at h; omega)
          (by have : (0 : Fin 5) ∈ Finset.univ.erase (3 : Fin 5) := by decide
              have h := Finset.single_le_sum (f := fun t : Fin 5 => (cs_P t).1.2.1) (fun _ _ => Nat.zero_le _) this
              change P.2.1 ≤ _ at h; omega)
          (by have : (4 : Fin 5) ∈ Finset.univ.erase (3 : Fin 5) := by decide
              have h := Finset.single_le_sum (f := fun t : Fin 5 => (cs_P t).2) (fun _ _ => Nat.zero_le _) this
              change 1 ≤ _ at h; omega)
        change _ ≤ (4 * (k : ℚ) + 2) * mixedDeg5 cs_P A {2, 3} at hwc
        have hk0 : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
        have hLA_P : mixedDeg5 cs_P A {2, 3} ≤ (LA A : ℚ) * mixedDeg5 cs_P A {2, 3} :=
          le_mul_of_one_le_left hP_nn hLA1
        have hLA_PQ : 0 ≤ (LA A : ℚ) * mixedDeg5 cs_PQ A {2, 3} :=
          mul_nonneg (by linarith) hPQ_nn
        rw [mul_assoc (28 * (k : ℚ) + 9), mul_assoc (4 * (k : ℚ) + 2)]
        nlinarith
      · obtain ⟨hOde_A, hsep_not, hOde_cap, hOde_W, hOde_Z, hOde_wt⟩ := Classical.choose_spec hode
        exact hbad_with_ode A hA (Classical.choose hode) hOde_A hsep_not hOde_cap hOde_W hOde_Z hOde_wt
          (fun hfl => by by_contra hnot; exact hnotgood ⟨hode, hfl, hnot⟩)
    · obtain ⟨_, _, hOde_cap, hOde_W, hOde_Z, hOde_wt⟩ := Classical.choose_spec hode0
      exact hbad_with_ode A hA (Classical.choose hode0) hOde_A hsep_not hOde_cap hOde_W hOde_Z hOde_wt (fun _ => hnum_in)
  -- Bound `Γ_bad` by summing `hbad_comp` over `As_bad`!
  have hbad_total : (Γ_bad.card : ℚ) ≤
      (28 * (k : ℚ) + 9) * ∑ A ∈ As_bad, (LA A : ℚ) * mixedDeg5 cs_P A {2, 3} +
      (4 * (k : ℚ) + 2) * ∑ A ∈ As_bad, (LA A : ℚ) * mixedDeg5 cs_PQ A {2, 3} := by
    have hcov : Γ_bad ⊆ As_bad.biUnion fun A => Γ_RS.filter fun γ => A ≤ pointKer5 (staticJetPoint5 M F γ) := fun γ hγ => by
      obtain ⟨hγR, A, hAb, hApt⟩ := Finset.mem_filter.mp hγ
      exact Finset.mem_biUnion.mpr ⟨A, hAb, Finset.mem_filter.mpr ⟨hγR, hApt⟩⟩
    have hcard : (Γ_bad.card : ℚ) ≤ ∑ A ∈ As_bad, ((Γ_RS.filter fun γ => A ≤ pointKer5 (staticJetPoint5 M F γ)).card : ℚ) := by
      exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    refine hcard.trans ((Finset.sum_le_sum fun A hA => hbad_comp A hA).trans ?_)
    rw [Finset.sum_add_distrib]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    exact le_rfl
  -- Bound `Γ_good` on each `A ∈ As_good` WITHOUT requiring `LA A` on the RHS (`hgood_comp_raw`),
  -- giving both the unweighted `total5` bound AND the `LA A`-weighted `total5Weighted` bound!
  have hgood_comp_raw : ∀ A ∈ As_good,
      ((Γ_good.filter fun γ => A ≤ pointKer5 (staticJetPoint5 M F γ)).card : ℚ) ≤
        (10 * (k : ℚ) + 2) * mixedDeg5 cs_P A {2, 3} +
        ((k : ℚ) + 1) * mixedDeg5 cs_mix (zFreePart5 A) {2, 3, 4} := by
    intro A hAgood
    have hA : A ∈ As := (Finset.mem_filter.mp hAgood).1
    have hnotbad : ¬ isBadComp A := (Finset.mem_filter.mp hAgood).2
    have hgoodA : isGoodSurf A := by by_contra hng; exact hnotbad (Or.inl hng)
    obtain ⟨hode, hflowA, hnum_not⟩ := hgoodA
    let R_ode := Classical.choose hode
    obtain ⟨hOde_A, hsep_not, hOde_cap, hOde_W, hOde_Z, hOde_wt⟩ := Classical.choose_spec hode
    have hAmin := Ideal.mem_minimalPrimesFinset.mp hA
    have hAdim := hCI_dim2 A hAmin
    have hAdimLE : DimLE5 A 2 := (dimLE5_iff_hilbert_le hAmin.isPrime.ne_top 2).mpr (le_of_eq hAdim)
    have hGA : G5 ∈ A := hAmin.1.2 (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
    have hP_nn : 0 ≤ mixedDeg5 cs_P A {2, 3} := mixedDeg5_nonneg cs_P A {2, 3} (by simpa using hAdimLE)
    have hLA1 : (1 : ℚ) ≤ (LA A : ℚ) := by exact_mod_cast hLA_ge1 A hA
    let Γ_A := Γ_good.filter fun γ => A ≤ pointKer5 (staticJetPoint5 M F γ)
    -- Split `Γ_A = Γ_sep ∪ Γ_reg` by `eval (sep3 R_ode) = 0` vs `≠ 0`.
    let Γ_sep := Γ_A.filter fun γ => MvPolynomial.eval (staticJetPoint5 M F γ) (sep3 R_ode) = 0
    let Γ_reg := Γ_A.filter fun γ => MvPolynomial.eval (staticJetPoint5 M F γ) (sep3 R_ode) ≠ 0
    have hsp1 : (Γ_A.card : ℚ) = (Γ_sep.card : ℚ) + (Γ_reg.card : ℚ) := by
      exact_mod_cast (Finset.card_filter_add_card_filter_not (s := Γ_A)
        (p := fun γ => MvPolynomial.eval (staticJetPoint5 M F γ) (sep3 R_ode) = 0)).symm
    have hsep_bd : (Γ_sep.card : ℚ) ≤ (4 * (k : ℚ) + 2) * mixedDeg5 cs_P A {2, 3} := by
      have hsep_cap : HasCap5BJ (sep3 R_ode) (1 * P.1) (1 * P.2.1) 0 := by
        simpa using ((box5_of_hasCap5BJ hOde_cap).sep.mono (by omega) (by omega) le_rfl).toHasCap5BJ
      have h := hcut_surf_count A hA P hChP 1 le_rfl (sep3 R_ode) hsep_cap hsep_not Γ_sep
        ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))
        (fun γ hγ => (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).2)
        (fun γ hγ => (Finset.mem_filter.mp hγ).2)
      simpa [cs_P] using h
    -- Split `Γ_reg = Γ_exc ∪ Γ_T` by `exceptional5 A R_ode j0`.
    let badPt := fun γ => exceptional5 A R_ode j0 (staticJetPoint5 M F γ)
    let Γ_exc := Γ_reg.filter badPt
    let Γ_T := Γ_reg.filter fun γ => ¬ badPt γ
    have hsp2 : (Γ_reg.card : ℚ) = (Γ_exc.card : ℚ) + (Γ_T.card : ℚ) := by
      exact_mod_cast (Finset.card_filter_add_card_filter_not (s := Γ_reg) (p := badPt)).symm
    have hT_bd := graph_count_A4 M F hT_lt hkT h2Tk hkp hChP hChQ hb1 hj3 hAmin.isPrime hGA hAdim
      hOde_cap hOde_A hsep_not hflowA rfl hj0 (by rw [show j0 + 1 = k - 2 by omega]; exact hnum_not)
      (Γ_T := Γ_T)
      (fun γ hγ => hsub (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1).1).1)
      (fun γ hγ => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1).2)
      (fun γ hγ => (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).2)
      (fun γ hγ => (Finset.mem_filter.mp hγ).2)
    -- Bound `Γ_exc`: every `γ ∈ Γ_exc` lies on a `flow3 R_ode`-invariant minimal curve `C` of `A ⊔ ⟨num3 R_ode (k - 2)⟩`,
    -- and since `γ ∈ Γ_good` (not on any `As_bad`), every `A' ∈ As` with `A' ≤ C` satisfies `R_ode ∉ A' ∨ num3 R_ode (k - 2) ∉ A'`!
    let Jb := A ⊔ Ideal.span {num3 R_ode (k - 2)}
    let Tb := Jb.minimalPrimesFinset.filter fun C => ∀ f ∈ C, flow3 R_ode f ∈ C
    have hcov_exc : Γ_exc ⊆ Tb.biUnion fun C => Γ_reg.filter fun γ => C ≤ pointKer5 (staticJetPoint5 M F γ) := fun γ hγ => by
      obtain ⟨hγr, C, hCm, hfl, hpt⟩ := Finset.mem_filter.mp hγ
      rw [oldLocus5, show j0 + 1 = k - 2 by omega] at hCm
      exact Finset.mem_biUnion.mpr ⟨C, Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hCm, hfl⟩, Finset.mem_filter.mpr ⟨hγr, hpt⟩⟩
    have hcard_exc : (Γ_exc.card : ℚ) ≤ ∑ C ∈ Tb, ((Γ_reg.filter fun γ => C ≤ pointKer5 (staticJetPoint5 M F γ)).card : ℚ) := by
      exact_mod_cast (Finset.card_le_card hcov_exc).trans Finset.card_biUnion_le
    let cs_exc := Function.update cs_P 2 (scaleClass5 (2 * (k - 2)) (cs_P 2))
    have hcs_exc_ch : ∀ i, Chamber5 (cs_exc i).1 := fun i => by
      by_cases hi : i = 2
      · subst hi; simpa [cs_exc, cs_P, scaleClass5] using chamber5_scale hChP (2 * (k - 2))
      · simpa [cs_exc, hi] using hcsP_ch i
    have hcs_exc_cov : CoversCoords5 cs_exc := hmk_cov cs_exc (by simp [cs_exc, cs_P]; exact hb3) (by simp [cs_exc, cs_P]; exact hj3) (by simp [cs_exc, cs_P, UClass5])
    have hdiv_exc := divisorBound5_poly5_BJ cs_exc hcs_exc_cov A {3} 2 hAmin.isPrime (by decide) (by simpa using hAdimLE)
      (num3 R_ode (k - 2)) (by simpa [cs_exc, cs_P, scaleClass5, scaleCap5] using cap_num3 hb1 (by omega) hOde_cap (by omega : 1 ≤ k - 2))
      hnum_not Tb id (fun _ => 1) (Set.injOn_id _)
      (fun C hC => ⟨Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hC).1,
        one_le_lengthAt5 (Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hC).1).isPrime
          (Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hC).1).1.2⟩)
    simp only [id_eq, Nat.cast_one, one_mul, show insert (2 : Fin 5) ({3} : Finset (Fin 5)) = {2, 3} by decide] at hdiv_exc
    rw [mixedDeg5_scale_slot hcsP_ch A {2, 3} 2 (by decide) (2 * (k - 2)) (by omega)] at hdiv_exc
    have hsum_exc_deg : ∑ C ∈ Tb, curveDeg5 C (P, 0) ≤ (2 * (k - 2 : ℕ) : ℚ) * mixedDeg5 cs_P A {2, 3} := by
      have : A.IsPrime := hAmin.isPrime
      have h1 : ∑ C ∈ Tb, mixedDeg5 cs_exc C {3} = ∑ C ∈ Tb, curveDeg5 C (P, 0) := by
        refine Finset.sum_congr rfl fun C hC => ?_
        have hCm := Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hC).1
        have hCdim : (MvPolynomial.affineHilbertPolynomial C).natDegree = 1 := by
          have := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hnum_not hCm; omega
        have hCdimLE : DimLE5 C 1 := (dimLE5_iff_hilbert_le hCm.isPrime.ne_top 1).mpr (le_of_eq hCdim)
        rw [mixedDeg5_curve_eq_curveDeg5_at hCdimLE hcs_exc_ch (i := 3)
          (by have : (0 : Fin 5) ∈ Finset.univ.erase (3 : Fin 5) := by decide
              have h := Finset.single_le_sum (f := fun t : Fin 5 => (cs_exc t).1.1) (fun _ _ => Nat.zero_le _) this
              change P.1 ≤ _ at h; omega)
          (by have : (0 : Fin 5) ∈ Finset.univ.erase (3 : Fin 5) := by decide
              have h := Finset.single_le_sum (f := fun t : Fin 5 => (cs_exc t).1.2.1) (fun _ _ => Nat.zero_le _) this
              change P.2.1 ≤ _ at h; omega)
          (by have : (4 : Fin 5) ∈ Finset.univ.erase (3 : Fin 5) := by decide
              have h := Finset.single_le_sum (f := fun t : Fin 5 => (cs_exc t).2) (fun _ _ => Nat.zero_le _) this
              change 1 ≤ _ at h; omega)]
        simp [cs_exc, cs_P]
      rw [← h1]; simpa [Nat.cast_mul, Nat.cast_ofNat] using hdiv_exc
    -- For each `C ∈ Tb`, prove `|Γ_reg ∩ C| ≤ 3 * curveDeg5 C (P, 0)` using `invariant_trajectory_char_p_A4` (`r = 1`)!
    have hexc_each : ∀ C ∈ Tb,
        ((Γ_reg.filter fun γ => C ≤ pointKer5 (staticJetPoint5 M F γ)).card : ℚ) ≤ 3 * curveDeg5 C (P, 0) := by
      intro C hC
      have : A.IsPrime := hAmin.isPrime
      have hCm := Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hC).1
      have hCflow : ∀ f ∈ C, flow3 R_ode f ∈ C := (Finset.mem_filter.mp hC).2
      have hCdim : (MvPolynomial.affineHilbertPolynomial C).natDegree = 1 := by
        have := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hnum_not hCm; omega
      have hCdimLE : DimLE5 C 1 := (dimLE5_iff_hilbert_le hCm.isPrime.ne_top 1).mpr (le_of_eq hCdim)
      have hCnd0 : ¬ DimLE5 C 0 := fun h0 => by have := (dimLE5_iff_hilbert_le hCm.isPrime.ne_top 0).mp h0; omega
      have hGC : G5 ∈ C := hCm.1.2 (Ideal.mem_sup_left hGA)
      let Γ_C := Γ_reg.filter fun γ => C ≤ pointKer5 (staticJetPoint5 M F γ)
      by_cases hempC : Γ_C = ∅
      · change (Γ_C.card : ℚ) ≤ _; rw [hempC, Finset.card_empty, Nat.cast_zero]
        exact mul_nonneg (by norm_num) (mixedDeg5_nonneg _ C {0} (by simpa using hCdimLE))
      obtain ⟨γ0, hγ0⟩ := Finset.nonempty_iff_ne_empty.mpr hempC
      have hγ0_reg : γ0 ∈ Γ_reg := (Finset.mem_filter.mp hγ0).1
      have hγ0_C : C ≤ pointKer5 (staticJetPoint5 M F γ0) := (Finset.mem_filter.mp hγ0).2
      have hγ0_sep : MvPolynomial.eval (staticJetPoint5 M F γ0) (sep3 R_ode) ≠ 0 := (Finset.mem_filter.mp hγ0_reg).2
      have hγ0_good : γ0 ∈ Γ_good := (Finset.mem_filter.mp (Finset.mem_filter.mp hγ0_reg).1).1
      have hγ0_nbad : ¬ ∃ A' ∈ As_bad, A' ≤ pointKer5 (staticJetPoint5 M F γ0) := (Finset.mem_filter.mp hγ0_good).2
      have hsep_not_C : sep3 R_ode ∉ C := fun h => hγ0_sep (RingHom.mem_ker.mp (hγ0_C h))
      by_cases hconstY : ∃ c0 : BaseField, MvPolynomial.X 0 - MvPolynomial.C c0 ∈ C
      · obtain ⟨c0, hc0⟩ := hconstY
        have hcard1 : Γ_C.card ≤ 1 := static_curve_count_constY_A4 M F hCm.isPrime
          (fun h0 => by
            have hc := congrArg (fun p : Poly5s => p.coeff (Finsupp.single 0 1)) h0
            rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X', MvPolynomial.coeff_C, ite_eq_left rfl,
              ite_eq_right (Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)), sub_zero, MvPolynomial.coeff_zero] at hc
            exact one_ne_zero hc)
          hc0 (isFree5_sub (isFree5_X_of_ne (by decide)) (isFree5_C 1 _))
          (isFree5_sub (isFree5_X_of_ne (by decide)) (isFree5_C 2 _))
          (isFree5_sub (isFree5_X_of_ne (by decide)) (isFree5_C 3 _))
          (isFree5_sub (isFree5_X_of_ne (by decide)) (isFree5_C 4 _))
          ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hsub))))
          (staticJetPoint5 M F) (fun _ _ => rfl) (fun γ hγ => (Finset.mem_filter.mp hγ).2)
        have h1C : 1 ≤ curveDeg5 C (P, 0) :=
          one_le_curveDeg5_static hCm.isPrime hCdimLE hCnd0 hGC hγ0_C hb1 hj3
        have hq1 : (Γ_C.card : ℚ) ≤ 1 := by exact_mod_cast hcard1
        linarith
      · push Not at hconstY
        have hcase1_C : ∀ A' ∈ (staticCI5 R S').minimalPrimes, A' ≤ C →
            R_ode ∉ A' ∨ num3 R_ode (k - 2) ∉ A' := fun A' hA'm hA'C => by
          by_contra hboth
          push Not at hboth
          have hA'_in : A' ∈ As := Ideal.mem_minimalPrimesFinset.mpr hA'm
          have hsep_not_A' : sep3 R_ode ∉ A' := fun h => hsep_not_C (hA'C h)
          have hA'_bad : A' ∈ As_bad := Finset.mem_filter.mpr ⟨hA'_in, Or.inr ⟨A, hA, hode, hboth.1, hsep_not_A', hboth.2⟩⟩
          exact hγ0_nbad ⟨A', hA'_bad, hA'C.trans hγ0_C⟩
        obtain ⟨A_L, hAL_prime, hAL_dim, hS_not_AL, honAL, hfin_cut1, _⟩ :=
          invariant_trajectory_char_p_A4 M F hkp hRZ hS'Z hOde_Z hwtR hwtS' hOde_wt hCm.isPrime
            (hAmin.1.2.trans (le_sup_left.trans hCm.1.2))
            (hCm.1.2 (Ideal.mem_sup_left hOde_A)) hsep_not_C
            (hCm.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
            hCflow (Or.inl rfl) hCdim (fun A' hA' => le_of_eq (hCI_dim2 A' hA')) (fun _ => hcase1_C)
        let xB : BaseField := algebraMap (Polynomial L) BaseField Polynomial.X
        let LX : MvPolynomial (Fin (k + 1)) BaseField := ∑ j : Fin (k + 1), MvPolynomial.C (xB ^ (j : ℕ)) * MvPolynomial.X j
        let A_c := A_L.map (MvPolynomial.map (algebraMap L BaseField))
        have hLX_hom : LX.IsHomogeneous 1 := MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => by
          simpa using (MvPolynomial.isHomogeneous_C (Fin (k + 1)) (xB ^ (j : ℕ))).mul (MvPolynomial.isHomogeneous_X BaseField j)
        have hAS_dim0 : (MvPolynomial.affineHilbertPolynomial (A_c ⊔ Ideal.span {jetCoeffAlgHom5 k (sep3 R_ode)})).natDegree = 0 := by
          have hcut := (MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
            hAL_prime hS_not_AL (b := (jetCoeffAlgHom5 k (sep3 R_ode)).totalDegree) le_rfl).1
          rw [show (MvPolynomial.affineHilbertPolynomial A_c).natDegree = 1 from hAL_dim] at hcut
          exact Nat.eq_zero_of_le_zero hcut
        have hfin_AS := MvPolynomial.moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hAS_dim0
        have : Infinite BaseField :=
          Infinite.of_injective (algebraMap (Polynomial L) BaseField) (IsFractionRing.injective _ _)
        obtain ⟨badA, hbadA⟩ := exists_scalar_avoiding_primes5 ({A_c} : Finset _)
          (fun Q hQ => by rw [Finset.mem_singleton] at hQ; subst hQ; exact hAL_prime) LX 1
          (fun Q hQ h1 => by rw [Finset.mem_singleton] at hQ; subst hQ; exact hAL_prime.ne_top (Ideal.eq_top_of_isUnit_mem A_c h1 isUnit_one))
        obtain ⟨a1, ha1_not, huS_A1⟩ := exists_scalar_making_unit A_c (jetCoeffAlgHom5 k (sep3 R_ode)) LX hfin_AS badA
        have hLX_nA : LX - MvPolynomial.C a1 ∉ A_c := by simpa [mul_one] using hbadA a1 ha1_not A_c (Finset.mem_singleton_self _)
        obtain ⟨_, hnzd_LX⟩ := mccoy_nzd_LX k A_L
        let A1 := A_c ⊔ Ideal.span {LX - MvPolynomial.C a1}
        have hA1_dim0 : (MvPolynomial.affineHilbertPolynomial A1).natDegree = 0 := by
          have hdeg_LX : (LX - MvPolynomial.C a1).totalDegree ≤ 1 :=
            (MvPolynomial.totalDegree_sub _ _).trans (max_le hLX_hom.totalDegree_le (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1))
          have hcut := (MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
            hAL_prime hLX_nA hdeg_LX).1
          rw [show (MvPolynomial.affineHilbertPolynomial A_c).natDegree = 1 from hAL_dim] at hcut
          exact Nat.eq_zero_of_le_zero hcut
        have hA_le_A1 := (affineDegree_le_linear_cut_of_nzd hAL_prime.ne_top hLX_hom a1 (by rw [hAL_dim, hA1_dim0]) hnzd_LX (by rw [hAL_dim])).2
        have hX0_reg : IsLeftRegular (Ideal.Quotient.mk C (MvPolynomial.X 0 - MvPolynomial.C a1)) := by
          let _ := hCm.isPrime; exact IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp (hconstY a1))
        let C1 := C ⊔ Ideal.span {MvPolynomial.X 0 - MvPolynomial.C a1}
        have hdim_C1 : DimLE5 C1 0 := dimLE5_after_section hX0_reg hCdimLE
        have hfin_C1 : Module.Finite BaseField (Poly5s ⧸ C1) := by
          by_cases htop : C1 = ⊤
          · rw [htop]; have : Subsingleton (Poly5s ⧸ (⊤ : Ideal Poly5s)) := Ideal.Quotient.subsingleton_iff.mpr rfl; infer_instance
          · exact MvPolynomial.moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero (Nat.eq_zero_of_le_zero ((dimLE5_iff_hilbert_le htop 0).mp hdim_C1))
        let cs_C1 : Fin 5 → Class5 := ![(P, 0), unitClass5, unitClass5, unitClass5, unitClass5]
        have hC1_deg : (Module.finrank BaseField (Poly5s ⧸ C1) : ℚ) ≤ curveDeg5 C (P, 0) := by
          rw [← mixedDeg5_empty_eq_finrank (coversCoords5_unit (cs := cs_C1) (i := 1) (by simp [cs_C1, leClass5_refl])) hdim_C1]
          have hX0_box : Box5 (MvPolynomial.X 0) P.1 P.2.1 0 := fun m hm => by
            rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; simp; omega
          have hC_box : Box5 (MvPolynomial.C a1) P.1 P.2.1 0 := fun m hm => by
            have := Finset.mem_singleton.mp (MvPolynomial.support_C_subset hm); subst this; simp
          have hX0_cap : HasCap5BJ (MvPolynomial.X 0 - MvPolynomial.C a1) P.1 P.2.1 0 :=
            (hX0_box.sub hC_box).toHasCap5BJ
          have hcut := properCut5_poly5_BJ cs_C1 C ∅ 0 (by simp) (by simpa using hCdimLE)
            (MvPolynomial.X 0 - MvPolynomial.C a1) (by simpa [cs_C1] using hX0_cap) hX0_reg
          simpa [curveDeg5, cs_C1] using hcut
        have : Module.Finite BaseField (MvPolynomial (Fin (k + 1)) BaseField ⧸ A1) :=
          MvPolynomial.moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hA1_dim0
        have hA_deg_le : MvPolynomial.affineDegree A_c ≤ curveDeg5 C (P, 0) := by
          calc MvPolynomial.affineDegree A_c ≤ MvPolynomial.affineDegree A1 := hA_le_A1
            _ = (Module.finrank BaseField (MvPolynomial (Fin (k + 1)) BaseField ⧸ A1) : ℚ) := MvPolynomial.affineDegree_eq_finrank A1
            _ ≤ (Module.finrank BaseField (Poly5s ⧸ C1) : ℚ) := by exact_mod_cast hfin_cut1 a1 huS_A1 hfin_C1
            _ ≤ curveDeg5 C (P, 0) := hC1_deg
        have hcnt := curve_family_count_param M F hT_lt hkT hAL_prime (le_of_eq hAL_dim)
          (Γ0 := Γ_C)
          ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hsub))))
          (fun γ hγ => honAL γ (hsub (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1).1).1)
            (Finset.mem_filter.mp hγ).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).2)
        linarith
    have hexc_bd : (Γ_exc.card : ℚ) ≤ 6 * (k : ℚ) * mixedDeg5 cs_P A {2, 3} := by
      calc (Γ_exc.card : ℚ)
          ≤ ∑ C ∈ Tb, ((Γ_reg.filter fun γ => C ≤ pointKer5 (staticJetPoint5 M F γ)).card : ℚ) := hcard_exc
        _ ≤ ∑ C ∈ Tb, 3 * curveDeg5 C (P, 0) := Finset.sum_le_sum fun C hC => hexc_each C hC
        _ = 3 * ∑ C ∈ Tb, curveDeg5 C (P, 0) := (Finset.mul_sum _ _ _).symm
        _ ≤ 3 * ((2 * (k - 2 : ℕ) : ℚ) * mixedDeg5 cs_P A {2, 3}) := mul_le_mul_of_nonneg_left hsum_exc_deg (by norm_num)
        _ ≤ 6 * (k : ℚ) * mixedDeg5 cs_P A {2, 3} := by
            have hk2 : ((k - 2 : ℕ) : ℚ) ≤ (k : ℚ) := by exact_mod_cast Nat.sub_le k 2
            nlinarith
    have hmix_eq : mixedDeg5 ![(P, 0), (Q, 0), tilt5 P, high5 P, scaleClass5 (j0 + 2) (high5 P)] (zFreePart5 A) {2, 3, 4} =
        mixedDeg5 cs_mix (zFreePart5 A) {2, 3, 4} := rfl
    dsimp only at hT_bd
    rw [hmix_eq] at hT_bd
    have hT_bd' : (Γ_T.card : ℚ) ≤ ((k : ℚ) + 1) * mixedDeg5 cs_mix (zFreePart5 A) {2, 3, 4} := hT_bd
    change (Γ_A.card : ℚ) ≤ _
    nlinarith
  have hgood_comp : ∀ A ∈ As_good,
      ((Γ_good.filter fun γ => A ≤ pointKer5 (staticJetPoint5 M F γ)).card : ℚ) ≤
        (10 * (k : ℚ) + 2) * (LA A : ℚ) * mixedDeg5 cs_P A {2, 3} +
        ((k : ℚ) + 1) * mixedDeg5 cs_mix (zFreePart5 A) {2, 3, 4} := fun A hAgood => by
    have hA : A ∈ As := (Finset.mem_filter.mp hAgood).1
    have hAmin := Ideal.mem_minimalPrimesFinset.mp hA
    have hAdimLE : DimLE5 A 2 := (dimLE5_iff_hilbert_le hAmin.isPrime.ne_top 2).mpr (le_of_eq (hCI_dim2 A hAmin))
    have hP_nn : 0 ≤ mixedDeg5 cs_P A {2, 3} := mixedDeg5_nonneg cs_P A {2, 3} (by simpa using hAdimLE)
    have hLA1 : (1 : ℚ) ≤ (LA A : ℚ) := by exact_mod_cast hLA_ge1 A hA
    have hk0 : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
    have hLA_P : mixedDeg5 cs_P A {2, 3} ≤ (LA A : ℚ) * mixedDeg5 cs_P A {2, 3} :=
      le_mul_of_one_le_left hP_nn hLA1
    have hraw := hgood_comp_raw A hAgood
    rw [mul_assoc (10 * (k : ℚ) + 2)]
    nlinarith
  -- Bound `Γ_good` by summing `hgood_comp` over `As_good` and combine with `hbad_total`!
  have hgood_total : (Γ_good.card : ℚ) ≤
      (10 * (k : ℚ) + 2) * ∑ A ∈ As_good, (LA A : ℚ) * mixedDeg5 cs_P A {2, 3} +
      ((k : ℚ) + 1) * ∑ A ∈ As_good, mixedDeg5 cs_mix (zFreePart5 A) {2, 3, 4} := by
    have hcov : Γ_good ⊆ As_good.biUnion fun A => Γ_good.filter fun γ => A ≤ pointKer5 (staticJetPoint5 M F γ) := fun γ hγ => by
      have hγR : γ ∈ Γ_RS := (Finset.mem_filter.mp hγ).1
      have hnbad : ¬ ∃ A ∈ As_bad, A ≤ pointKer5 (staticJetPoint5 M F γ) := (Finset.mem_filter.mp hγ).2
      haveI : (pointKer5 (staticJetPoint5 M F γ)).IsPrime := RingHom.ker_isPrime _
      obtain ⟨A, hAm, hApt⟩ := Ideal.exists_minimalPrimes_le (hhonCI γ hγR)
      have hA_in : A ∈ As := Ideal.mem_minimalPrimesFinset.mpr hAm
      have hA_good : A ∈ As_good := Finset.mem_filter.mpr ⟨hA_in, fun hb => hnbad ⟨A, Finset.mem_filter.mpr ⟨hA_in, hb⟩, hApt⟩⟩
      exact Finset.mem_biUnion.mpr ⟨A, hA_good, Finset.mem_filter.mpr ⟨hγ, hApt⟩⟩
    have hcard : (Γ_good.card : ℚ) ≤ ∑ A ∈ As_good, ((Γ_good.filter fun γ => A ≤ pointKer5 (staticJetPoint5 M F γ)).card : ℚ) := by
      exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    refine hcard.trans ((Finset.sum_le_sum fun A hA => hgood_comp A hA).trans ?_)
    rw [Finset.sum_add_distrib]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    exact le_rfl
  have hP_nonneg_each : ∀ A ∈ As, 0 ≤ (LA A : ℚ) * mixedDeg5 cs_P A {2, 3} := fun A hA =>
    mul_nonneg (Nat.cast_nonneg _) (mixedDeg5_nonneg cs_P A {2, 3}
      ((dimLE5_iff_hilbert_le (Ideal.mem_minimalPrimesFinset.mp hA).isPrime.ne_top 2).mpr (le_of_eq (hCI_dim2 A (Ideal.mem_minimalPrimesFinset.mp hA)))))
  have hPQ_nonneg_each : ∀ A ∈ As, 0 ≤ (LA A : ℚ) * mixedDeg5 cs_PQ A {2, 3} := fun A hA =>
    mul_nonneg (Nat.cast_nonneg _) (mixedDeg5_nonneg cs_PQ A {2, 3}
      ((dimLE5_iff_hilbert_le (Ideal.mem_minimalPrimesFinset.mp hA).isPrime.ne_top 2).mpr (le_of_eq (hCI_dim2 A (Ideal.mem_minimalPrimesFinset.mp hA)))))
  have hmix_nonneg_each : ∀ A ∈ As, 0 ≤ mixedDeg5 cs_mix (zFreePart5 A) {2, 3, 4} := fun A hA => by
    have hzm := zFreePart5_minPrime_of_staticCI5 hRZ hS'Z (Ideal.mem_minimalPrimesFinset.mp hA)
    have hzd := (zFreePart5_isPrime_and_dim (Ideal.mem_minimalPrimesFinset.mp hA).isPrime
      ((Ideal.mem_minimalPrimesFinset.mp hA).1.2 (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))))).2
    have hAd := hCI_dim2 A (Ideal.mem_minimalPrimesFinset.mp hA)
    exact mixedDeg5_nonneg cs_mix (zFreePart5 A) {2, 3, 4}
      ((dimLE5_iff_hilbert_le hzm.isPrime.ne_top 3).mpr (by omega))
  have hsum_P_split : ∑ A ∈ As_bad, (LA A : ℚ) * mixedDeg5 cs_P A {2, 3} +
      ∑ A ∈ As_good, (LA A : ℚ) * mixedDeg5 cs_P A {2, 3} =
      ∑ A ∈ As, (LA A : ℚ) * mixedDeg5 cs_P A {2, 3} :=
    Finset.sum_filter_add_sum_filter_not As isBadComp _
  have hsum_P_good_nn : 0 ≤ ∑ A ∈ As_good, (LA A : ℚ) * mixedDeg5 cs_P A {2, 3} :=
    Finset.sum_nonneg fun A hA => hP_nonneg_each A (Finset.mem_filter.mp hA).1
  have hsum_PQ_bad : ∑ A ∈ As_bad, (LA A : ℚ) * mixedDeg5 cs_PQ A {2, 3} ≤
      ∑ A ∈ As, (LA A : ℚ) * mixedDeg5 cs_PQ A {2, 3} :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun A hA _ => hPQ_nonneg_each A hA
  have hsum_mix_good : ∑ A ∈ As_good, mixedDeg5 cs_mix (zFreePart5 A) {2, 3, 4} ≤
      ∑ A ∈ As, mixedDeg5 cs_mix (zFreePart5 A) {2, 3, 4} :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun A hA _ => hmix_nonneg_each A hA
  have hMV_P_nn : 0 ≤ MV4 P Q P P := MV4_nonneg hChP hChQ hChP hChP
  have hMV_u_nn : 0 ≤ MV4 P Q unitCap5 unitCap5 := MV4_nonneg hChP hChQ chamber5_unit chamber5_unit
  have hMV_PQ_nn : 0 ≤ MV4 P Q (addCap5 P Q) P := MV4_nonneg hChP hChQ (chamber5_add hChP hChQ) hChP
  refine ⟨by unfold total5; nlinarith, ?_⟩
  -- Part 2: Multiplicity-weighted sum over `As`!
  have hwt_eq_LA : ∀ A ∈ As, weight5 (staticCI5 R S') A = LA A := fun A hA => by
    rw [weight5_eq (Ideal.mem_minimalPrimesFinset.mp hA).isPrime]
    dsimp only [LA]; rw [dite_eq_left hA]
  have hsum_eq_LA : ∑ A ∈ As, (weight5 (staticCI5 R S') A : ℚ) *
      ((Γ_RS.filter fun γ => A ≤ pointKer5 (staticJetPoint5 M F γ)).card : ℚ) =
      ∑ A ∈ As, (LA A : ℚ) * ((Γ_RS.filter fun γ => A ≤ pointKer5 (staticJetPoint5 M F γ)).card : ℚ) :=
    Finset.sum_congr rfl fun A hA => by rw [hwt_eq_LA A hA]
  have hsum_good_eq_LA : ∑ A ∈ As, (weight5 (staticCI5 R S') A : ℚ) *
      ((Γ_good.filter fun γ => A ≤ pointKer5 (staticJetPoint5 M F γ)).card : ℚ) =
      ∑ A ∈ As, (LA A : ℚ) * ((Γ_good.filter fun γ => A ≤ pointKer5 (staticJetPoint5 M F γ)).card : ℚ) :=
    Finset.sum_congr rfl fun A hA => by rw [hwt_eq_LA A hA]
  have hsplit_A : ∀ A ∈ As,
      ((Γ_RS.filter fun γ => A ≤ pointKer5 (staticJetPoint5 M F γ)).card : ℚ) =
        ((Γ_bad.filter fun γ => A ≤ pointKer5 (staticJetPoint5 M F γ)).card : ℚ) +
        ((Γ_good.filter fun γ => A ≤ pointKer5 (staticJetPoint5 M F γ)).card : ℚ) := fun A _ => by
    have hdisj : Disjoint (Γ_bad.filter fun γ => A ≤ pointKer5 (staticJetPoint5 M F γ))
        (Γ_good.filter fun γ => A ≤ pointKer5 (staticJetPoint5 M F γ)) := by
      rw [Finset.disjoint_left]
      intro γ h1 h2
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
    have hunion : (Γ_bad.filter fun γ => A ≤ pointKer5 (staticJetPoint5 M F γ)) ∪
        (Γ_good.filter fun γ => A ≤ pointKer5 (staticJetPoint5 M F γ)) =
        Γ_RS.filter fun γ => A ≤ pointKer5 (staticJetPoint5 M F γ) := by
      ext γ; simp only [Finset.mem_union, Finset.mem_filter, Γ_bad, Γ_good]
      by_cases h : ∃ A ∈ As_bad, A ≤ pointKer5 (staticJetPoint5 M F γ) <;> simp [h]
    rw [← hunion, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
  have hsum_split :
      ∑ A ∈ As, (LA A : ℚ) * ((Γ_RS.filter fun γ => A ≤ pointKer5 (staticJetPoint5 M F γ)).card : ℚ) =
      (∑ A ∈ As, (LA A : ℚ) * ((Γ_bad.filter fun γ => A ≤ pointKer5 (staticJetPoint5 M F γ)).card : ℚ)) +
      (∑ A ∈ As, (LA A : ℚ) * ((Γ_good.filter fun γ => A ≤ pointKer5 (staticJetPoint5 M F γ)).card : ℚ)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun A hA => by rw [hsplit_A A hA, mul_add]
  have hbad_le_direct : (Γ_bad.card : ℚ) ≤ total5Bad P Q k := by
    have hsum_P_bad : ∑ A ∈ As_bad, (LA A : ℚ) * mixedDeg5 cs_P A {2, 3} ≤
        ∑ A ∈ As, (LA A : ℚ) * mixedDeg5 cs_P A {2, 3} :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun A hA _ => hP_nonneg_each A hA
    have hk0 : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
    unfold total5Bad
    nlinarith
  -- 2a: Weighted sum over `Γ_bad` via Fubini swap + `∑_{A ≤ pt} LA A ≤ MV4 P Q u u`!
  have hwt_bad :
      ∑ A ∈ As, (LA A : ℚ) * ((Γ_bad.filter fun γ => A ≤ pointKer5 (staticJetPoint5 M F γ)).card : ℚ) ≤
        MV4 P Q unitCap5 unitCap5 * ((28 * (k : ℚ) + 9) * MV4 P Q P P +
          (4 * (k : ℚ) + 2) * MV4 P Q (addCap5 P Q) P) := by
    have hfub :
        ∑ A ∈ As, (LA A : ℚ) * ((Γ_bad.filter fun γ => A ≤ pointKer5 (staticJetPoint5 M F γ)).card : ℚ) =
        ∑ γ ∈ Γ_bad, ∑ A ∈ As.filter (fun A => A ≤ pointKer5 (staticJetPoint5 M F γ)), (LA A : ℚ) := by
      have h1 : ∀ A ∈ As, (LA A : ℚ) * ((Γ_bad.filter fun γ => A ≤ pointKer5 (staticJetPoint5 M F γ)).card : ℚ) =
          ∑ γ ∈ Γ_bad, if A ≤ pointKer5 (staticJetPoint5 M F γ) then (LA A : ℚ) else 0 := fun A _ => by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun γ _ => by rw [Finset.sum_filter]
    rw [hfub]
    have hpt_le : ∀ γ ∈ Γ_bad,
        ∑ A ∈ As.filter (fun A => A ≤ pointKer5 (staticJetPoint5 M F γ)), (LA A : ℚ) ≤
          MV4 P Q unitCap5 unitCap5 := fun γ _ => by
      have h1 : ∑ A ∈ As.filter (fun A => A ≤ pointKer5 (staticJetPoint5 M F γ)), (LA A : ℚ) ≤
          ∑ A ∈ As.filter (fun A => A ≤ pointKer5 (staticJetPoint5 M F γ)), (LA A : ℚ) * mixedDeg5 cs_u A {2, 3} :=
        Finset.sum_le_sum fun A hAf => by
          obtain ⟨hA, hApt⟩ := Finset.mem_filter.mp hAf
          exact le_mul_of_one_le_right (Nat.cast_nonneg _) (hA_one_le A hA _ hApt).1
      have h2 : ∑ A ∈ As.filter (fun A => A ≤ pointKer5 (staticJetPoint5 M F γ)),
            (LA A : ℚ) * mixedDeg5 cs_u A {2, 3} ≤
          ∑ A ∈ As, (LA A : ℚ) * mixedDeg5 cs_u A {2, 3} :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun A hA _ =>
          mul_nonneg (Nat.cast_nonneg _) (mixedDeg5_nonneg cs_u A {2, 3}
            ((dimLE5_iff_hilbert_le (Ideal.mem_minimalPrimesFinset.mp hA).isPrime.ne_top 2).mpr
              (le_of_eq (hCI_dim2 A (Ideal.mem_minimalPrimesFinset.mp hA)))))
      exact (h1.trans h2).trans hsum_u
    have hsum_le : ∑ γ ∈ Γ_bad, ∑ A ∈ As.filter (fun A => A ≤ pointKer5 (staticJetPoint5 M F γ)), (LA A : ℚ) ≤
        MV4 P Q unitCap5 unitCap5 * (Γ_bad.card : ℚ) := by
      calc _ ≤ ∑ _γ ∈ Γ_bad, MV4 P Q unitCap5 unitCap5 := Finset.sum_le_sum hpt_le
        _ = (Γ_bad.card : ℚ) * MV4 P Q unitCap5 unitCap5 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = MV4 P Q unitCap5 unitCap5 * (Γ_bad.card : ℚ) := mul_comm _ _
    exact hsum_le.trans (mul_le_mul_of_nonneg_left hbad_le_direct hMV_u_nn)
  -- 2b: Weighted sum over `Γ_good` (zero on `As_bad`, exact `LA A`-weighted bound on `As_good`!)
  have hwt_good :
      ∑ A ∈ As, (LA A : ℚ) * ((Γ_good.filter fun γ => A ≤ pointKer5 (staticJetPoint5 M F γ)).card : ℚ) ≤
        total5GoodWeighted P Q k := by
    have hzero_bad : ∀ A ∈ As_bad,
        (LA A : ℚ) * ((Γ_good.filter fun γ => A ≤ pointKer5 (staticJetPoint5 M F γ)).card : ℚ) = 0 := fun A hAb => by
      have hemp : (Γ_good.filter fun γ => A ≤ pointKer5 (staticJetPoint5 M F γ)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro γ hγ hApt
        exact (Finset.mem_filter.mp hγ).2 ⟨A, hAb, hApt⟩
      rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero]
    rw [← Finset.sum_filter_add_sum_filter_not As isBadComp,
      Finset.sum_eq_zero hzero_bad, zero_add]
    have hterm : ∀ A ∈ As_good,
        (LA A : ℚ) * ((Γ_good.filter fun γ => A ≤ pointKer5 (staticJetPoint5 M F γ)).card : ℚ) ≤
          (10 * (k : ℚ) + 2) * ((LA A : ℚ) * mixedDeg5 cs_P A {2, 3}) +
          ((k : ℚ) + 1) * ((LA A : ℚ) * mixedDeg5 cs_mix (zFreePart5 A) {2, 3, 4}) := fun A hAg => by
      have hraw := hgood_comp_raw A hAg
      have hmul := mul_le_mul_of_nonneg_left hraw (Nat.cast_nonneg (LA A))
      linarith
    have h1 := (Finset.sum_le_sum hterm).trans (by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum])
    have hP_sub : ∑ A ∈ As_good, (LA A : ℚ) * mixedDeg5 cs_P A {2, 3} ≤
        ∑ A ∈ As, (LA A : ℚ) * mixedDeg5 cs_P A {2, 3} :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun A hA _ => hP_nonneg_each A hA
    have hmix_sub : ∑ A ∈ As_good, (LA A : ℚ) * mixedDeg5 cs_mix (zFreePart5 A) {2, 3, 4} ≤
        ∑ A ∈ As, (LA A : ℚ) * mixedDeg5 cs_mix (zFreePart5 A) {2, 3, 4} :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun A hA _ =>
        mul_nonneg (Nat.cast_nonneg _) (hmix_nonneg_each A hA)
    have hk0 : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
    unfold total5GoodWeighted
    nlinarith
  refine ⟨?_, ⟨Γ_bad, Γ_good, ?_, hbad_le_direct, ?_⟩⟩
  · rw [hsum_eq_LA, hsum_split]
    unfold total5GoodWeighted at hwt_good
    unfold total5Weighted
    linarith
  · ext γ; simp only [Finset.mem_union, Finset.mem_filter, Γ_bad, Γ_good]
    by_cases h : ∃ A ∈ As_bad, A ≤ pointKer5 (staticJetPoint5 M F γ) <;> simp [h]
  · rw [hsum_good_eq_LA]; exact hwt_good

/-- **MASTER THEOREM (Risk #1 Crown Jewel): Order-3 Complete Intersection 2-Cut Bound in `A^4` (`graph_surface2_in_A4_bound`):**
For ANY irreducible `R` (`1 ≤ R.degreeOf 3`) and `S'` (`¬ R ∣ S'`, both `z`-free, chamber caps `P, Q`,
`TrueWeightLT5` at `k`, `MV4 P Q unitCap5 unitCap5 < p7000`) and ANY family `F : FamilyAt T M Γ`
satisfying the parametric incidence margin `n7000 + 2 * k < 3 * T` and `2 * (T - k) ≤ k` (holding
across `70.65`, `70.75`, AND `71.00`!):
`(|Γ_RS| : ℚ) ≤ (34 * k + 9) * MV4 P Q P P + (4 * k + 2) * MV4 P Q (P + Q) P + (k + 1) * k * (3 * MV4 P Q P P + 2 * MV4 P Q ray5 P)`.
**ZERO `k^3`! Handles ALL smooth, tangent, singular, separant, `W`-cylinder, and flow-invariant loci!** -/
theorem graph_surface2_in_A4_bound {h_cap T : ℕ} {u del} (M : P1.ModelAt h_cap u del)
    {Γ : Finset K} (F : P1.FamilyAt T M Γ)
    (hT_lt : n7000 + 2 * (b7000 + M.overhead.toNat) < 3 * T)
    (hkT : b7000 + M.overhead.toNat < T)
    (h2Tk : 2 * (T - (b7000 + M.overhead.toNat)) ≤ b7000 + M.overhead.toNat)
    (hkp : b7000 + M.overhead.toNat < p7000)
    {P Q : Cap5} (hChP : Chamber5 P) (hChQ : Chamber5 Q)
    (hBp : P.1 < p7000) (hL_bound : MV4 P Q unitCap5 unitCap5 < (p7000 : ℚ))
    {R S' : Poly5s} (hRirr : Irreducible R) (hndvd : ¬ R ∣ S')
    (hRcap : HasCap5 R (P, 0)) (hS'cap : HasCap5 S' (Q, 0))
    (hRW : 1 ≤ R.degreeOf 3)
    (hwtR : TrueWeightLT5 R (b7000 + M.overhead.toNat) p7000)
    (hwtS' : TrueWeightLT5 S' (b7000 + M.overhead.toNat) p7000)
    {Γ_RS : Finset K} (hsub : Γ_RS ⊆ Γ)
    (honR : ∀ γ ∈ Γ_RS, MvPolynomial.eval (staticJetPoint5 M F γ) R = 0)
    (honS' : ∀ γ ∈ Γ_RS, MvPolynomial.eval (staticJetPoint5 M F γ) S' = 0) :
    (Γ_RS.card : ℚ) ≤ total5 P Q (b7000 + M.overhead.toNat) :=
  (graph_surface2_in_A4_core M F hT_lt hkT h2Tk hkp hChP hChQ hBp hL_bound
    hRirr hndvd hRcap hS'cap hRW hwtR hwtS' hsub honR honS').1

/-- **Multiplicity-Weighted Complete Intersection 2-Cut Bound in `A^4` (`graph_surface2_in_A4_weighted_bound`):**
Weights each component `A ∈ (staticCI5 R S').minimalPrimesFinset` by its exact local length
`weight5 (staticCI5 R S') A`, keeping the EXACT same `O(k^2)` leading term `(k + 1) * k * mix5 P Q`! -/
theorem graph_surface2_in_A4_weighted_bound {h_cap T : ℕ} {u del} (M : P1.ModelAt h_cap u del)
    {Γ : Finset K} (F : P1.FamilyAt T M Γ)
    (hT_lt : n7000 + 2 * (b7000 + M.overhead.toNat) < 3 * T)
    (hkT : b7000 + M.overhead.toNat < T)
    (h2Tk : 2 * (T - (b7000 + M.overhead.toNat)) ≤ b7000 + M.overhead.toNat)
    (hkp : b7000 + M.overhead.toNat < p7000)
    {P Q : Cap5} (hChP : Chamber5 P) (hChQ : Chamber5 Q)
    (hBp : P.1 < p7000) (hL_bound : MV4 P Q unitCap5 unitCap5 < (p7000 : ℚ))
    {R S' : Poly5s} (hRirr : Irreducible R) (hndvd : ¬ R ∣ S')
    (hRcap : HasCap5 R (P, 0)) (hS'cap : HasCap5 S' (Q, 0))
    (hRW : 1 ≤ R.degreeOf 3)
    (hwtR : TrueWeightLT5 R (b7000 + M.overhead.toNat) p7000)
    (hwtS' : TrueWeightLT5 S' (b7000 + M.overhead.toNat) p7000)
    {Γ_RS : Finset K} (hsub : Γ_RS ⊆ Γ)
    (honR : ∀ γ ∈ Γ_RS, MvPolynomial.eval (staticJetPoint5 M F γ) R = 0)
    (honS' : ∀ γ ∈ Γ_RS, MvPolynomial.eval (staticJetPoint5 M F γ) S' = 0) :
    ∑ A ∈ (staticCI5 R S').minimalPrimesFinset,
      (weight5 (staticCI5 R S') A : ℚ) *
        ((Γ_RS.filter fun γ => A ≤ pointKer5 (staticJetPoint5 M F γ)).card : ℚ) ≤
      total5Weighted P Q (b7000 + M.overhead.toNat) :=
  (graph_surface2_in_A4_core M F hT_lt hkT h2Tk hkp hChP hChQ hBp hL_bound
    hRirr hndvd hRcap hS'cap hRW hwtR hwtS' hsub honR honS').2.1

/-- **Split Multiplicity-Weighted Complete Intersection 2-Cut Bound (`graph_surface2_in_A4_split_weighted`):**
Separates `Γ_RS = Γ_bad ∪ Γ_good` without multiplying `Γ_bad` by `MV4 P Q unitCap5 unitCap5` (`10.7x` tighter
at `rb = 299` than `total5Weighted` when dividing `Γ_good` by `(M + 1) * M`!). -/
theorem graph_surface2_in_A4_split_weighted {h_cap T : ℕ} {u del} (M : P1.ModelAt h_cap u del)
    {Γ : Finset K} (F : P1.FamilyAt T M Γ)
    (hT_lt : n7000 + 2 * (b7000 + M.overhead.toNat) < 3 * T)
    (hkT : b7000 + M.overhead.toNat < T)
    (h2Tk : 2 * (T - (b7000 + M.overhead.toNat)) ≤ b7000 + M.overhead.toNat)
    (hkp : b7000 + M.overhead.toNat < p7000)
    {P Q : Cap5} (hChP : Chamber5 P) (hChQ : Chamber5 Q)
    (hBp : P.1 < p7000) (hL_bound : MV4 P Q unitCap5 unitCap5 < (p7000 : ℚ))
    {R S' : Poly5s} (hRirr : Irreducible R) (hndvd : ¬ R ∣ S')
    (hRcap : HasCap5 R (P, 0)) (hS'cap : HasCap5 S' (Q, 0))
    (hRW : 1 ≤ R.degreeOf 3)
    (hwtR : TrueWeightLT5 R (b7000 + M.overhead.toNat) p7000)
    (hwtS' : TrueWeightLT5 S' (b7000 + M.overhead.toNat) p7000)
    {Γ_RS : Finset K} (hsub : Γ_RS ⊆ Γ)
    (honR : ∀ γ ∈ Γ_RS, MvPolynomial.eval (staticJetPoint5 M F γ) R = 0)
    (honS' : ∀ γ ∈ Γ_RS, MvPolynomial.eval (staticJetPoint5 M F γ) S' = 0) :
    ∃ Γ_bad Γ_good : Finset K,
      Γ_RS = Γ_bad ∪ Γ_good ∧
      (Γ_bad.card : ℚ) ≤ total5Bad P Q (b7000 + M.overhead.toNat) ∧
      ∑ A ∈ (staticCI5 R S').minimalPrimesFinset,
        (weight5 (staticCI5 R S') A : ℚ) *
          ((Γ_good.filter fun γ => A ≤ pointKer5 (staticJetPoint5 M F γ)).card : ℚ) ≤
        total5GoodWeighted P Q (b7000 + M.overhead.toNat) :=
  (graph_surface2_in_A4_core M F hT_lt hkT h2Tk hkp hChP hChQ hBp hL_bound
    hRirr hndvd hRcap hS'cap hRW hwtR hwtS' hsub honR honS').2.2

/-- **4-Simplex Companion Theorem (`graph_surface2_in_A4_simplex_bound`):**
For the `w > d` regime, bounds complete intersection cuts of `staticCI5 R S'` by the exact 4-simplex
mixed volume `I5Simplex d a` (`mixedDeg5Simplex_bot_eq` + `properCut5Simplex_poly5`). -/
theorem graph_surface2_in_A4_simplex_bound (d a : Fin 5 → ℕ)
    {R S' : Poly5s} (hRirr : Irreducible R) (hRZ : IsZFree5 R) (hS'Z : IsZFree5 S') (hndvd : ¬ R ∣ S')
    (hR0 : ∀ m ∈ R.support, m ∈ SupportSimplex5 (d 0) (a 0))
    (hS'1 : ∀ m ∈ S'.support, m ∈ SupportSimplex5 (d 1) (a 1))
    (hG4 : ∀ m ∈ G5.support, m ∈ SupportSimplex5 (d 4) (a 4)) :
    mixedDeg5Simplex d a (staticCI5 R S') {2, 3} ≤ I5Simplex d a := by
  obtain ⟨hdimCI, _, _, _, _⟩ := staticCI5_dim_and_mixedDeg hRirr hRZ hS'Z hndvd
  have hG5_reg : IsLeftRegular (Ideal.Quotient.mk (⊥ : Ideal Poly5s) G5) := fun x y hxy => by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x; obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
    dsimp only at hxy; rw [← map_mul, ← map_mul, Ideal.Quotient.eq] at hxy
    have hpq : p - q = 0 := (mul_eq_zero.mp (by simpa [mul_sub] using hxy)).resolve_left (MvPolynomial.X_ne_zero 4)
    exact Ideal.Quotient.eq.mpr (by simp [hpq])
  have hG5_prime : (Ideal.span {G5} : Ideal Poly5s).IsPrime := by
    have hker : RingHom.ker (MvPolynomial.aeval (R := BaseField)
        ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3, (0 : Poly4_0)]).toRingHom =
        Ideal.span {G5} := by
      let ev4 : Poly5s →ₐ[BaseField] Poly4_0 :=
        MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3, 0]
      apply le_antisymm
      · intro f hf; obtain ⟨hfz, hdG⟩ := forget_G5 f; obtain ⟨f4, hf4⟩ := exists_emb45_of_isZFree5 hfz
        have hev_emb : ∀ u : Poly4_0, ev4 (emb45 u) = u := fun u => by
          induction u using MvPolynomial.induction_on with
          | C c => simp [ev4, emb45] | add u v hu hv => rw [map_add, map_add, hu, hv]
          | mul_X u i hu => rw [map_mul, map_mul, hu]; congr 1; fin_cases i <;> simp [ev4, emb45]
        have ⟨t, ht⟩ := hdG
        have hf0 : ev4 f = 0 := RingHom.mem_ker.mp hf
        have he := congrArg ev4 (show lower5 f = f - G5 * t by rw [← ht]; ring)
        rw [map_sub, map_mul, hf0, show ev4 G5 = 0 by simp [ev4, G5], zero_mul, sub_zero, ← hf4, hev_emb] at he
        have hlow0 : lower5 f = 0 := by rw [← hf4, he, map_zero]
        rw [hlow0, sub_zero] at hdG; exact Ideal.mem_span_singleton.mpr hdG
      · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]; simp [G5]
    rw [← hker]; exact RingHom.ker_isPrime _
  have hR_not_G5 : R ∉ (Ideal.span {G5} : Ideal Poly5s) := fun h => by
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp h
    have hlow := congrArg lower5 hq; rw [lower5_fixed hRZ, map_mul, lower5_G5, zero_mul] at hlow
    exact hRirr.ne_zero hlow
  have hR_reg_G5 : IsLeftRegular (Ideal.Quotient.mk (Ideal.span {G5}) R) := by
    have : IsDomain (Poly5s ⧸ (Ideal.span {G5} : Ideal Poly5s)) := Ideal.Quotient.isDomain _
    intro x y hxy; exact mul_left_cancel₀ (mt Ideal.Quotient.eq_zero_iff_mem.mp hR_not_G5) hxy
  have hRG5_prime : (Ideal.span {R, G5} : Ideal Poly5s).IsPrime := by
    obtain ⟨R4, hR4⟩ := exists_emb45_of_isZFree5 hRZ
    let ev4 : Poly5s →ₐ[BaseField] Poly4_0 :=
      MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3, 0]
    have hev_emb : ∀ u : Poly4_0, ev4 (emb45 u) = u := fun u => by
      induction u using MvPolynomial.induction_on with
      | C c => simp [ev4, emb45] | add u v hu hv => rw [map_add, map_add, hu, hv]
      | mul_X u i hu => rw [map_mul, map_mul, hu]; congr 1; fin_cases i <;> simp [ev4, emb45]
    have hR4_irr : Irreducible R4 := by
      refine ⟨fun hu => hRirr.not_isUnit (hR4 ▸ hu.map emb45), fun u v huv => ?_⟩
      rcases hRirr.isUnit_or_isUnit (show R = emb45 u * emb45 v by rw [← hR4, huv, map_mul]) with ⟨w, hw⟩ | ⟨w, hw⟩
      · left
        refine ⟨⟨u, ev4 w.inv, ?_, ?_⟩, rfl⟩
        · rw [← hev_emb u, ← map_mul, ← hw, Units.val_inv, map_one]
        · rw [← hev_emb u, ← map_mul, ← hw, Units.inv_val, map_one]
      · right
        refine ⟨⟨v, ev4 w.inv, ?_, ?_⟩, rfl⟩
        · rw [← hev_emb v, ← map_mul, ← hw, Units.val_inv, map_one]
        · rw [← hev_emb v, ← map_mul, ← hw, Units.inv_val, map_one]
    have hR4_p : (Ideal.span {R4} : Ideal Poly4_0).IsPrime := (Ideal.span_singleton_prime hR4_irr.ne_zero).mpr hR4_irr.prime
    have hker : RingHom.ker ((Ideal.Quotient.mkₐ BaseField (Ideal.span {R4})).comp ev4).toRingHom = Ideal.span {R, G5} := by
      apply le_antisymm
      · intro f hf; obtain ⟨hfz, hdG⟩ := forget_G5 f; obtain ⟨f4, hf4⟩ := exists_emb45_of_isZFree5 hfz
        have ⟨t, ht⟩ := hdG
        have hfev : ev4 f = f4 := by
          have := congrArg ev4 (show f = emb45 f4 + G5 * t by rw [hf4, ← ht]; ring)
          rw [map_add, map_mul, hev_emb, show ev4 G5 = 0 by simp [ev4, G5], zero_mul, add_zero] at this; exact this
        have hf0 : Ideal.Quotient.mk (Ideal.span {R4}) (ev4 f) = 0 := RingHom.mem_ker.mp hf
        rw [hfev] at hf0
        obtain ⟨q4, hq4⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hf0)
        have hlow_in : lower5 f ∈ Ideal.span {R, G5} := by rw [← hf4, hq4, map_mul, hR4]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
        have := Ideal.add_mem _ (Ideal.mem_of_dvd _ hdG (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))) hlow_in; rwa [sub_add_cancel] at this
      · rw [Ideal.span_le]; rintro x (hx | hx)
        · rw [hx]; change Ideal.Quotient.mk _ (ev4 R) = 0; rw [← hR4, hev_emb, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton_self R4
        · rw [hx]; change Ideal.Quotient.mk _ (ev4 G5) = 0; simp [ev4, G5]
    rw [← hker]; let _ := hR4_p; exact RingHom.ker_isPrime _
  have hS'_not_RG5 : S' ∉ (Ideal.span {R, G5} : Ideal Poly5s) := fun h => by
    rw [Ideal.mem_span_pair] at h; obtain ⟨x, y, hxy⟩ := h
    have hlow := congrArg lower5 hxy
    rw [map_add, map_mul, map_mul, lower5_fixed hS'Z, lower5_fixed hRZ, lower5_G5, mul_zero, add_zero] at hlow
    exact hndvd ⟨lower5 x, by rw [← hlow, mul_comm]⟩
  have hS'_reg_RG5 : IsLeftRegular (Ideal.Quotient.mk (Ideal.span {R, G5}) S') := by
    have : IsDomain (Poly5s ⧸ (Ideal.span {R, G5} : Ideal Poly5s)) := Ideal.Quotient.isDomain _
    intro x y hxy; exact mul_left_cancel₀ (mt Ideal.Quotient.eq_zero_iff_mem.mp hS'_not_RG5) hxy
  have hdim_G5 : DimLE5 (Ideal.span {G5}) 4 := by simpa using dimLE5_after_section hG5_reg dimLE5_bot
  have hdim_RG5 : DimLE5 (Ideal.span {R, G5}) 3 := by
    have h1 := dimLE5_after_section hR_reg_G5 hdim_G5; rwa [← Ideal.span_union, Set.singleton_union, Set.pair_comm] at h1
  have hcut3 := properCut5Simplex_poly5 d a (Ideal.span {R, G5}) {2, 3} 1 (by decide) (by simpa using hdim_RG5) S' hS'1 hS'_reg_RG5
  have hcut2 := properCut5Simplex_poly5 d a (Ideal.span {G5}) {1, 2, 3} 0 (by decide) (by simpa using hdim_G5) R hR0 hR_reg_G5
  have hcut1 := properCut5Simplex_poly5 d a ⊥ {0, 1, 2, 3} 4 (by decide) (by simpa using dimLE5_bot) G5 hG4 hG5_reg
  have heq3 : Ideal.span {R, G5} ⊔ Ideal.span {S'} = staticCI5 R S' := by
    unfold staticCI5; rw [← Ideal.span_union]; congr 1; ext x; simp [or_comm, or_left_comm]
  have heq2 : Ideal.span {G5} ⊔ Ideal.span {R} = Ideal.span {R, G5} := by rw [← Ideal.span_union, Set.singleton_union, Set.pair_comm]
  rw [heq3, show insert (1 : Fin 5) ({2, 3} : Finset (Fin 5)) = {1, 2, 3} by decide] at hcut3
  rw [heq2, show insert (0 : Fin 5) ({1, 2, 3} : Finset (Fin 5)) = {0, 1, 2, 3} by decide] at hcut2
  rw [bot_sup_eq, show insert (4 : Fin 5) ({0, 1, 2, 3} : Finset (Fin 5)) = Finset.univ by decide] at hcut1
  exact (hcut3.trans (hcut2.trans hcut1)).trans (le_of_eq (mixedDeg5Simplex_bot_eq d a))

/-! ### Section 5: `Roof2` Convexity Ladder (`deg_W = 0` and `deg_W >= 1`, `1 / (r + 1)^3`) -/

namespace Roof2

/-! #### Part A: `deg_W = 0` Direct Bridge to `Koala7054.Roof` -/

abbrev degW0_volume := Koala7054.Roof.volume
abbrev degW0_share := Koala7054.Roof.share
abbrev degW0_inner := @Koala7054.Roof.inner
abbrev degW0_share_large := @Koala7054.Roof.share_large
abbrev degW0_Ladder := Koala7054.Roof.Ladder
abbrev degW0_ladder_find := @Koala7054.Roof.Ladder.find

/-! #### Part B: `deg_W >= 1` Order-3 4D Mixed-Volume Convexity Ladder (`volume3`, `share3`, `capBound3`) -/

/-- Order-3 4D chamber volume `volume3 Q d w = 36 * MV4((d, w), Q, (d, w), (d, w))`. -/
def volume3 (Q : Cap5) (d w : ℚ) : ℚ :=
  w ^ 2 * (18 * (Q.2.1 : ℚ) * d + (6 * (Q.1 : ℚ) - 11 * (Q.2.1 : ℚ)) * w)

/-- Linearized tangent slope & rise of `volume3 Q` at total cap `(D, W)`. -/
def slope3 (Q : Cap5) (_D W : ℚ) : ℚ := 6 * (Q.2.1 : ℚ) * W ^ 2

def rise3 (Q : Cap5) (D W : ℚ) : ℚ :=
  W * (12 * (Q.2.1 : ℚ) * D + (6 * (Q.1 : ℚ) - 11 * (Q.2.1 : ℚ)) * W)

def share3 (Q : Cap5) (D W d w : ℚ) : ℚ :=
  slope3 Q D W * d + rise3 Q D W * w

/-- All-regime upper cap `capBound3 Q d w = min (volume3 Q (max d w) w) (36 * Q.1 * d^3)`. -/
def capBound3 (Q : Cap5) (d w : ℚ) : ℚ :=
  min (volume3 Q (max d w) w) (36 * (Q.1 : ℚ) * d ^ 3)

lemma volume3_eq_36_MV4 (Q P : Cap5) :
    volume3 Q (P.1 : ℚ) (P.2.1 : ℚ) = 36 * MV4 P Q P P := by
  unfold volume3 MV4 MV4Z; push_cast; ring

lemma eq_share3 (Q : Cap5) (D W : ℚ) :
    volume3 Q D W = share3 Q D W D W := by
  unfold volume3 share3 slope3 rise3; ring

lemma nonneg3 {Q : Cap5} (hQ : Chamber5 Q) {D W : ℚ} (hW : 0 ≤ W) (hWD : W ≤ D) :
    0 ≤ slope3 Q D W ∧ 0 ≤ rise3 Q D W := by
  have hQle : (Q.2.1 : ℚ) ≤ (Q.1 : ℚ) := by exact_mod_cast hQ
  have hQnn : (0 : ℚ) ≤ (Q.2.1 : ℚ) := Nat.cast_nonneg _
  unfold slope3 rise3
  refine ⟨by positivity, mul_nonneg hW (by nlinarith)⟩

lemma share3_nn {Q : Cap5} (hQ : Chamber5 Q) {D W d w : ℚ}
    (hW : 0 ≤ W) (hWD : W ≤ D) (hd : 0 ≤ d) (hw : 0 ≤ w) :
    0 ≤ share3 Q D W d w := by
  obtain ⟨h1, h2⟩ := nonneg3 hQ hW hWD
  exact add_nonneg (mul_nonneg h1 hd) (mul_nonneg h2 hw)

lemma volume3_pos {Q : Cap5} (hQ : Chamber5 Q) (hQpos : 0 < Q.1) {D W : ℚ}
    (hW : 0 < W) (hWD : W ≤ D) : 0 < volume3 Q D W := by
  have hQle : (Q.2.1 : ℚ) ≤ (Q.1 : ℚ) := by exact_mod_cast hQ
  have hQ1 : (0 : ℚ) < (Q.1 : ℚ) := by exact_mod_cast hQpos
  have hQ2 : (0 : ℚ) ≤ (Q.2.1 : ℚ) := Nat.cast_nonneg _
  unfold volume3
  have hfac : 0 < 18 * (Q.2.1 : ℚ) * D + (6 * (Q.1 : ℚ) - 11 * (Q.2.1 : ℚ)) * W := by nlinarith
  exact mul_pos (sq_pos_of_pos hW) hfac

lemma share3_mono {Q : Cap5} (hQ : Chamber5 Q) {D W d w x y : ℚ}
    (hW : 0 ≤ W) (hWD : W ≤ D) (hx : x ≤ d) (hy : y ≤ w) :
    share3 Q D W x y ≤ share3 Q D W d w := by
  obtain ⟨h1, h2⟩ := nonneg3 hQ hW hWD
  exact add_le_add (mul_le_mul_of_nonneg_left hx h1) (mul_le_mul_of_nonneg_left hy h2)

/-- **Exact `C = 1` AM-GM Convexity on the Chamber (`0 <= w <= d`, `0 <= W <= D`, `Chamber5 Q`):**
`27 * (share3^3 - volume3(D, W)^2 * volume3(d, w)) = W^3 * (W*a - w*A)^2 * (W*a + 8*w*A) >= 0`. -/
theorem inner3 {Q : Cap5} (hQ : Chamber5 Q) {D W d w : ℚ}
    (hW : 0 ≤ W) (hWD : W ≤ D) (hw : 0 ≤ w) (hwd : w ≤ d) :
    volume3 Q D W ^ 2 * volume3 Q d w ≤ share3 Q D W d w ^ 3 := by
  have hQle : (Q.2.1 : ℚ) ≤ (Q.1 : ℚ) := by exact_mod_cast hQ
  have hQ2 : (0 : ℚ) ≤ (Q.2.1 : ℚ) := Nat.cast_nonneg _
  let A := 18 * (Q.2.1 : ℚ) * D + (6 * (Q.1 : ℚ) - 11 * (Q.2.1 : ℚ)) * W
  let a := 18 * (Q.2.1 : ℚ) * d + (6 * (Q.1 : ℚ) - 11 * (Q.2.1 : ℚ)) * w
  have hA : 0 ≤ A := by dsimp only [A]; nlinarith
  have ha : 0 ≤ a := by dsimp only [a]; nlinarith
  have hid : 27 * (share3 Q D W d w ^ 3 - volume3 Q D W ^ 2 * volume3 Q d w) =
      W ^ 3 * (W * a - w * A) ^ 2 * (W * a + 8 * w * A) := by
    dsimp only [A, a, share3, slope3, rise3, volume3]; ring
  have hnn : 0 ≤ W ^ 3 * (W * a - w * A) ^ 2 * (W * a + 8 * w * A) := by
    have h1 : 0 ≤ W * a + 8 * w * A := by nlinarith
    positivity
  linarith

/-- **Universal All-Regime Bound (`C = 9/5`, ALL `0 <= W <= D`, `Chamber5 Q`, ALL `0 <= d, 0 <= w`):**
Covers BOTH `w <= d` (chamber) AND `w > d` (4-simplex) via the exact split at `3 * d` vs `2 * w`! -/
theorem share3_all_universal {Q : Cap5} (hQ : Chamber5 Q) {D W d w : ℚ}
    (hW : 0 ≤ W) (hWD : W ≤ D) (hd : 0 ≤ d) (hw : 0 ≤ w) :
    volume3 Q D W ^ 2 * capBound3 Q d w ≤ (9 / 5 : ℚ) * share3 Q D W d w ^ 3 := by
  rcases le_or_gt w d with hwd | hdw
  · have hcap : capBound3 Q d w ≤ volume3 Q d w := by
      unfold capBound3; rw [max_eq_left hwd]; exact min_le_left _ _
    have h1 := inner3 hQ hW hWD hw hwd
    have hsh : 0 ≤ share3 Q D W d w ^ 3 := pow_nonneg (share3_nn hQ hW hWD hd hw) 3
    nlinarith [mul_le_mul_of_nonneg_left hcap (sq_nonneg (volume3 Q D W))]
  · have hQle : (Q.2.1 : ℚ) ≤ (Q.1 : ℚ) := by exact_mod_cast hQ
    let j : ℚ := (Q.2.1 : ℚ)
    let x : ℚ := D - W
    let u : ℚ := (Q.1 : ℚ) - j
    have hj : 0 ≤ j := Nat.cast_nonneg _
    have hx : 0 ≤ x := by dsimp only [x]; linarith
    have hu : 0 ≤ u := by dsimp only [u, j]; linarith
    rcases le_or_gt (3 * d) (2 * w) with hlo | hhi
    · have hcap : capBound3 Q d w ≤ 36 * (Q.1 : ℚ) * d ^ 3 := min_le_right _ _
      let t : ℚ := 2 * w - 3 * d
      have ht : 0 ≤ t := by dsimp only [t]; linarith
      have hid : 40 * (9 / 5 * share3 Q D W d w ^ 3 - volume3 Q D W ^ 2 * (36 * (Q.1 : ℚ) * d ^ 3)) =
          W ^ 3 * (
            3087 * j ^ 3 * W ^ 3 * t ^ 3 + 43659 * j ^ 3 * W ^ 3 * d * t ^ 2 + 205821 * j ^ 3 * W ^ 3 * d ^ 2 * t + 80073 * j ^ 3 * W ^ 3 * d ^ 3 + 7938 * u * j ^ 2 * W ^ 3 * t ^ 3
          + 98658 * u * j ^ 2 * W ^ 3 * d * t ^ 2 + 400950 * u * j ^ 2 * W ^ 3 * d ^ 2 * t + 61254 * u * j ^ 2 * W ^ 3 * d ^ 3 + 6804 * u ^ 2 * j * W ^ 3 * t ^ 3 + 72900 * u ^ 2 * j * W ^ 3 * d * t ^ 2
          + 253692 * u ^ 2 * j * W ^ 3 * d ^ 2 * t + 12204 * u ^ 2 * j * W ^ 3 * d ^ 3 + 1944 * u ^ 3 * W ^ 3 * t ^ 3 + 17496 * u ^ 3 * W ^ 3 * d * t ^ 2 + 52488 * u ^ 3 * W ^ 3 * d ^ 2 * t
          + 648 * u ^ 3 * W ^ 3 * d ^ 3 + 15876 * x * j ^ 3 * W ^ 2 * t ^ 3 + 197316 * x * j ^ 3 * W ^ 2 * d * t ^ 2 + 801900 * x * j ^ 3 * W ^ 2 * d ^ 2 * t + 384588 * x * j ^ 3 * W ^ 2 * d ^ 3
          + 27216 * x * u * j ^ 2 * W ^ 2 * t ^ 3 + 291600 * x * u * j ^ 2 * W ^ 2 * d * t ^ 2 + 1014768 * x * u * j ^ 2 * W ^ 2 * d ^ 2 * t + 169776 * x * u * j ^ 2 * W ^ 2 * d ^ 3 + 11664 * x * u ^ 2 * j * W ^ 2 * t ^ 3
          + 104976 * x * u ^ 2 * j * W ^ 2 * d * t ^ 2 + 314928 * x * u ^ 2 * j * W ^ 2 * d ^ 2 * t + 3888 * x * u ^ 2 * j * W ^ 2 * d ^ 3 + 27216 * x ^ 2 * j ^ 3 * W * t ^ 3 + 291600 * x ^ 2 * j ^ 3 * W * d * t ^ 2
          + 1014768 * x ^ 2 * j ^ 3 * W * d ^ 2 * t + 688176 * x ^ 2 * j ^ 3 * W * d ^ 3 + 23328 * x ^ 2 * u * j ^ 2 * W * t ^ 3 + 209952 * x ^ 2 * u * j ^ 2 * W * d * t ^ 2 + 629856 * x ^ 2 * u * j ^ 2 * W * d ^ 2 * t
          + 163296 * x ^ 2 * u * j ^ 2 * W * d ^ 3 + 15552 * x ^ 3 * j ^ 3 * t ^ 3 + 139968 * x ^ 3 * j ^ 3 * d * t ^ 2 + 419904 * x ^ 3 * j ^ 3 * d ^ 2 * t + 419904 * x ^ 3 * j ^ 3 * d ^ 3) := by
        dsimp only [j, x, u, t, share3, slope3, rise3, volume3]; ring
      have hnn : 0 ≤ 40 * (9 / 5 * share3 Q D W d w ^ 3 - volume3 Q D W ^ 2 * (36 * (Q.1 : ℚ) * d ^ 3)) := by
        rw [hid]; positivity
      have h1 := mul_le_mul_of_nonneg_left hcap (sq_nonneg (volume3 Q D W))
      linarith
    · have hcap : capBound3 Q d w ≤ volume3 Q w w := by
        unfold capBound3; rw [max_eq_right hdw.le]; exact min_le_left _ _
      let s : ℚ := w - d
      let r : ℚ := 3 * d - 2 * w
      have hs : 0 ≤ s := by dsimp only [s]; linarith
      have hr : 0 ≤ r := by dsimp only [r]; linarith
      have hid : 5 * (9 / 5 * share3 Q D W d w ^ 3 - volume3 Q D W ^ 2 * volume3 Q w w) =
          W ^ 3 * (
            8788 * j ^ 3 * W ^ 3 * r ^ 3 + 51714 * j ^ 3 * W ^ 3 * s * r ^ 2 + 85644 * j ^ 3 * W ^ 3 * s ^ 2 * r + 26838 * j ^ 3 * W ^ 3 * s ^ 3 + 12168 * u * j ^ 2 * W ^ 3 * r ^ 3
          + 84240 * u * j ^ 2 * W ^ 3 * s * r ^ 2 + 182736 * u * j ^ 2 * W ^ 3 * s ^ 2 * r + 118584 * u * j ^ 2 * W ^ 3 * s ^ 3 + 5616 * u ^ 2 * j * W ^ 3 * r ^ 3 + 44712 * u ^ 2 * j * W ^ 3 * s * r ^ 2
          + 116640 * u ^ 2 * j * W ^ 3 * s ^ 2 * r + 99144 * u ^ 2 * j * W ^ 3 * s ^ 3 + 864 * u ^ 3 * W ^ 3 * r ^ 3 + 7776 * u ^ 3 * W ^ 3 * s * r ^ 2 + 23328 * u ^ 3 * W ^ 3 * s ^ 2 * r
          + 23328 * u ^ 3 * W ^ 3 * s ^ 3 + 24336 * x * j ^ 3 * W ^ 2 * r ^ 3 + 168480 * x * j ^ 3 * W ^ 2 * s * r ^ 2 + 365472 * x * j ^ 3 * W ^ 2 * s ^ 2 * r + 237168 * x * j ^ 3 * W ^ 2 * s ^ 3
          + 22464 * x * u * j ^ 2 * W ^ 2 * r ^ 3 + 178848 * x * u * j ^ 2 * W ^ 2 * s * r ^ 2 + 466560 * x * u * j ^ 2 * W ^ 2 * s ^ 2 * r + 396576 * x * u * j ^ 2 * W ^ 2 * s ^ 3 + 5184 * x * u ^ 2 * j * W ^ 2 * r ^ 3
          + 46656 * x * u ^ 2 * j * W ^ 2 * s * r ^ 2 + 139968 * x * u ^ 2 * j * W ^ 2 * s ^ 2 * r + 139968 * x * u ^ 2 * j * W ^ 2 * s ^ 3 + 29484 * x ^ 2 * j ^ 3 * W * r ^ 3 + 242028 * x ^ 2 * j ^ 3 * W * s * r ^ 2
          + 656100 * x ^ 2 * j ^ 3 * W * s ^ 2 * r + 586116 * x ^ 2 * j ^ 3 * W * s ^ 3 + 13608 * x ^ 2 * u * j ^ 2 * W * r ^ 3 + 122472 * x ^ 2 * u * j ^ 2 * W * s * r ^ 2 + 367416 * x ^ 2 * u * j ^ 2 * W * s ^ 2 * r
          + 367416 * x ^ 2 * u * j ^ 2 * W * s ^ 3 + 15552 * x ^ 3 * j ^ 3 * r ^ 3 + 139968 * x ^ 3 * j ^ 3 * s * r ^ 2 + 419904 * x ^ 3 * j ^ 3 * s ^ 2 * r + 419904 * x ^ 3 * j ^ 3 * s ^ 3) := by
        dsimp only [j, x, u, s, r, share3, slope3, rise3, volume3]; ring
      have hnn : 0 ≤ 5 * (9 / 5 * share3 Q D W d w ^ 3 - volume3 Q D W ^ 2 * volume3 Q w w) := by
        rw [hid]; positivity
      have h1 := mul_le_mul_of_nonneg_left hcap (sq_nonneg (volume3 Q D W))
      linarith

/-- **Tight Order-3 All-Regime Bound (`C = 4/3`, `0 <= 2*W <= D`, `0 <= 2*J_Q <= B_Q`, ALL `0 <= d, 0 <= w`):**
Holds across the ENTIRE KoalaBear `70.65..71.00` window (`J/B ~ 0.42 < 0.5`) via the exact split at `5*d` vs `3*w`! -/
theorem share3_all_order3 {Q : Cap5} (hQ2 : 2 * Q.2.1 ≤ Q.1) {D W d w : ℚ}
    (hW : 0 ≤ W) (h2WD : 2 * W ≤ D) (hd : 0 ≤ d) (hw : 0 ≤ w) :
    volume3 Q D W ^ 2 * capBound3 Q d w ≤ (4 / 3 : ℚ) * share3 Q D W d w ^ 3 := by
  have hQ : Chamber5 Q := by unfold Chamber5; omega
  have hWD : W ≤ D := by linarith
  rcases le_or_gt w d with hwd | hdw
  · have hcap : capBound3 Q d w ≤ volume3 Q d w := by
      unfold capBound3; rw [max_eq_left hwd]; exact min_le_left _ _
    have h1 := inner3 hQ hW hWD hw hwd
    have hsh : 0 ≤ share3 Q D W d w ^ 3 := pow_nonneg (share3_nn hQ hW hWD hd hw) 3
    nlinarith [mul_le_mul_of_nonneg_left hcap (sq_nonneg (volume3 Q D W))]
  · have hQ2q : 2 * (Q.2.1 : ℚ) ≤ (Q.1 : ℚ) := by exact_mod_cast hQ2
    let j : ℚ := (Q.2.1 : ℚ)
    let x : ℚ := D - 2 * W
    let u : ℚ := (Q.1 : ℚ) - 2 * j
    have hj : 0 ≤ j := Nat.cast_nonneg _
    have hx : 0 ≤ x := by dsimp only [x]; linarith
    have hu : 0 ≤ u := by dsimp only [u, j]; linarith
    rcases le_or_gt (5 * d) (3 * w) with hlo | hhi
    · have hcap : capBound3 Q d w ≤ 36 * (Q.1 : ℚ) * d ^ 3 := min_le_right _ _
      let t : ℚ := 3 * w - 5 * d
      have ht : 0 ≤ t := by dsimp only [t]; linarith
      have hid : 81 * (4 / 3 * share3 Q D W d w ^ 3 - volume3 Q D W ^ 2 * (36 * (Q.1 : ℚ) * d ^ 3)) =
          W ^ 3 * (
            62500 * j ^ 3 * W ^ 3 * t ^ 3 + 1072500 * j ^ 3 * W ^ 3 * d * t ^ 2 + 6134700 * j ^ 3 * W ^ 3 * d ^ 2 * t + 3712820 * j ^ 3 * W ^ 3 * d ^ 3 + 45000 * u * j ^ 2 * W ^ 3 * t ^ 3
          + 739800 * u * j ^ 2 * W ^ 3 * d * t ^ 2 + 4046328 * u * j ^ 2 * W ^ 3 * d ^ 2 * t + 780228 * u * j ^ 2 * W ^ 3 * d ^ 3 + 10800 * u ^ 2 * j * W ^ 3 * t ^ 3 + 169776 * u ^ 2 * j * W ^ 3 * d * t ^ 2
          + 887760 * u ^ 2 * j * W ^ 3 * d ^ 2 * t + 39744 * u ^ 2 * j * W ^ 3 * d ^ 3 + 864 * u ^ 3 * W ^ 3 * t ^ 3 + 12960 * u ^ 3 * W ^ 3 * d * t ^ 2 + 64800 * u ^ 3 * W ^ 3 * d ^ 2 * t
          + 3024 * u ^ 3 * W ^ 3 * d ^ 3 + 90000 * x * j ^ 3 * W ^ 2 * t ^ 3 + 1479600 * x * j ^ 3 * W ^ 2 * d * t ^ 2 + 8092656 * x * j ^ 3 * W ^ 2 * d ^ 2 * t + 6955056 * x * j ^ 3 * W ^ 2 * d ^ 3
          + 43200 * x * u * j ^ 2 * W ^ 2 * t ^ 3 + 679104 * x * u * j ^ 2 * W ^ 2 * d * t ^ 2 + 3551040 * x * u * j ^ 2 * W ^ 2 * d ^ 2 * t + 1033776 * x * u * j ^ 2 * W ^ 2 * d ^ 3 + 5184 * x * u ^ 2 * j * W ^ 2 * t ^ 3
          + 77760 * x * u ^ 2 * j * W ^ 2 * d * t ^ 2 + 388800 * x * u ^ 2 * j * W ^ 2 * d ^ 2 * t + 18144 * x * u ^ 2 * j * W ^ 2 * d ^ 3 + 43200 * x ^ 2 * j ^ 3 * W * t ^ 3 + 679104 * x ^ 2 * j ^ 3 * W * d * t ^ 2
          + 3551040 * x ^ 2 * j ^ 3 * W * d ^ 2 * t + 4288032 * x ^ 2 * j ^ 3 * W * d ^ 3 + 10368 * x ^ 2 * u * j ^ 2 * W * t ^ 3 + 155520 * x ^ 2 * u * j ^ 2 * W * d * t ^ 2 + 777600 * x ^ 2 * u * j ^ 2 * W * d ^ 2 * t
          + 351216 * x ^ 2 * u * j ^ 2 * W * d ^ 3 + 6912 * x ^ 3 * j ^ 3 * t ^ 3 + 103680 * x ^ 3 * j ^ 3 * d * t ^ 2 + 518400 * x ^ 3 * j ^ 3 * d ^ 2 * t + 864000 * x ^ 3 * j ^ 3 * d ^ 3) := by
        dsimp only [j, x, u, t, share3, slope3, rise3, volume3]; ring
      have hnn : 0 ≤ 81 * (4 / 3 * share3 Q D W d w ^ 3 - volume3 Q D W ^ 2 * (36 * (Q.1 : ℚ) * d ^ 3)) := by
        rw [hid]; positivity
      have h1 := mul_le_mul_of_nonneg_left hcap (sq_nonneg (volume3 Q D W))
      linarith
    · have hcap : capBound3 Q d w ≤ volume3 Q w w := by
        unfold capBound3; rw [max_eq_right hdw.le]; exact min_le_left _ _
      let s : ℚ := w - d
      let r : ℚ := 5 * d - 3 * w
      have hs : 0 ≤ s := by dsimp only [s]; linarith
      have hr : 0 ≤ r := by dsimp only [r]; linarith
      have hid : 24 * (4 / 3 * share3 Q D W d w ^ 3 - volume3 Q D W ^ 2 * volume3 Q w w) =
          W ^ 3 * (
            41131 * j ^ 3 * W ^ 3 * r ^ 3 + 478581 * j ^ 3 * W ^ 3 * s * r ^ 2 + 1754553 * j ^ 3 * W ^ 3 * s ^ 2 * r + 1942703 * j ^ 3 * W ^ 3 * s ^ 3 + 19242 * u * j ^ 2 * W ^ 3 * r ^ 3
          + 235062 * u * j ^ 2 * W ^ 3 * s * r ^ 2 + 917838 * u * j ^ 2 * W ^ 3 * s ^ 2 * r + 1117890 * u * j ^ 2 * W ^ 3 * s ^ 3 + 3348 * u ^ 2 * j * W ^ 3 * r ^ 3 + 45036 * u ^ 2 * j * W ^ 3 * s * r ^ 2
          + 199260 * u ^ 2 * j * W ^ 3 * s ^ 2 * r + 288900 * u ^ 2 * j * W ^ 3 * s ^ 3 + 216 * u ^ 3 * W ^ 3 * r ^ 3 + 3240 * u ^ 3 * W ^ 3 * s * r ^ 2 + 16200 * u ^ 3 * W ^ 3 * s ^ 2 * r
          + 27000 * u ^ 3 * W ^ 3 * s ^ 3 + 62460 * x * j ^ 3 * W ^ 2 * r ^ 3 + 829764 * x * j ^ 3 * W ^ 2 * s * r ^ 2 + 3633876 * x * j ^ 3 * W ^ 2 * s ^ 2 * r + 5232780 * x * j ^ 3 * W ^ 2 * s ^ 3
          + 17280 * x * u * j ^ 2 * W ^ 2 * r ^ 3 + 238464 * x * u * j ^ 2 * W ^ 2 * s * r ^ 2 + 1088640 * x * u * j ^ 2 * W ^ 2 * s ^ 2 * r + 1641600 * x * u * j ^ 2 * W ^ 2 * s ^ 3 + 1296 * x * u ^ 2 * j * W ^ 2 * r ^ 3
          + 19440 * x * u ^ 2 * j * W ^ 2 * s * r ^ 2 + 97200 * x * u ^ 2 * j * W ^ 2 * s ^ 2 * r + 162000 * x * u ^ 2 * j * W ^ 2 * s ^ 3 + 35100 * x ^ 2 * j ^ 3 * W * r ^ 3 + 505764 * x ^ 2 * j ^ 3 * W * s * r ^ 2
          + 2425140 * x ^ 2 * j ^ 3 * W * s ^ 2 * r + 3869100 * x ^ 2 * j ^ 3 * W * s ^ 3 + 4536 * x ^ 2 * u * j ^ 2 * W * r ^ 3 + 68040 * x ^ 2 * u * j ^ 2 * W * s * r ^ 2 + 340200 * x ^ 2 * u * j ^ 2 * W * s ^ 2 * r
          + 567000 * x ^ 2 * u * j ^ 2 * W * s ^ 3 + 6912 * x ^ 3 * j ^ 3 * r ^ 3 + 103680 * x ^ 3 * j ^ 3 * s * r ^ 2 + 518400 * x ^ 3 * j ^ 3 * s ^ 2 * r + 864000 * x ^ 3 * j ^ 3 * s ^ 3) := by
        dsimp only [j, x, u, s, r, share3, slope3, rise3, volume3]; ring
      have hnn : 0 ≤ 24 * (4 / 3 * share3 Q D W d w ^ 3 - volume3 Q D W ^ 2 * volume3 Q w w) := by
        rw [hid]; positivity
      have h1 := mul_le_mul_of_nonneg_left hcap (sq_nonneg (volume3 Q D W))
      linarith

/-- Normalized stake `stake3 Q L P = share3 Q L.1 L.2.1 P.1 P.2.1 / volume3 Q L.1 L.2.1` for the `1 / (r+1)^3` ladder. -/
def stake3 (Q L P : Cap5) : ℚ :=
  share3 Q (L.1 : ℚ) (L.2.1 : ℚ) (P.1 : ℚ) (P.2.1 : ℚ) / volume3 Q (L.1 : ℚ) (L.2.1 : ℚ)

lemma stake3_nonneg {Q L : Cap5} (hQ : Chamber5 Q) (hL : Chamber5 L) (P : Cap5) :
    0 ≤ stake3 Q L P :=
  div_nonneg (share3_nn hQ (Nat.cast_nonneg _) (by exact_mod_cast hL) (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (by
      rw [eq_share3]; exact share3_nn hQ (Nat.cast_nonneg _) (by exact_mod_cast hL) (Nat.cast_nonneg _) (Nat.cast_nonneg _))

lemma stake3_add (Q L x y : Cap5) :
    stake3 Q L (addCap5 x y) = stake3 Q L x + stake3 Q L y := by
  unfold stake3 share3 addCap5; push_cast; ring

lemma stake3_scale (Q L x : Cap5) (m : ℕ) :
    stake3 Q L (scaleCap5 m x) = (m : ℚ) * stake3 Q L x := by
  unfold stake3 share3 scaleCap5; push_cast; ring

lemma stake3_zero (Q L : Cap5) : stake3 Q L zeroCap5 = 0 := by
  simp [stake3, share3, zeroCap5]

/-- Sum of `m p * stake3 Q L (cap p)` is `≤ 1` whenever `∑ m p * cap p ≤ L` in `(B, J)`. -/
lemma stake3_total {ι : Type} {S : Finset ι} {Q L : Cap5} (hQ : Chamber5 Q) (hQpos : 0 < Q.1)
    (hL : Chamber5 L) (hLW : 0 < L.2.1) (m : ι → ℕ) (cap : ι → Cap5)
    (hB : ∑ p ∈ S, m p * (cap p).1 ≤ L.1) (hJ : ∑ p ∈ S, m p * (cap p).2.1 ≤ L.2.1) :
    Koala7054.Roof.mass (fun p => stake3 Q L (cap p)) m S ≤ 1 := by
  have hvol_pos : 0 < volume3 Q (L.1 : ℚ) (L.2.1 : ℚ) :=
    volume3_pos hQ hQpos (by exact_mod_cast hLW) (by exact_mod_cast hL)
  unfold Koala7054.Roof.mass stake3
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div]
  refine (div_le_iff₀ hvol_pos).mpr ?_
  rw [one_mul, eq_share3]
  have hsum : ∑ p ∈ S, (m p : ℚ) * share3 Q (L.1 : ℚ) (L.2.1 : ℚ) ((cap p).1 : ℚ) ((cap p).2.1 : ℚ) =
      share3 Q (L.1 : ℚ) (L.2.1 : ℚ)
        ((∑ p ∈ S, m p * (cap p).1 : ℕ) : ℚ) ((∑ p ∈ S, m p * (cap p).2.1 : ℕ) : ℚ) := by
    unfold share3; push_cast; simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsum]
  exact share3_mono hQ (Nat.cast_nonneg _) (Nat.cast_le.mpr hL) (by exact_mod_cast hB) (by exact_mod_cast hJ)

/-- Exact chamber billing inequality: `36 * MV4 P Q P P ≤ volume3 Q L.1 L.2.1 * (stake3 Q L P)^3`. -/
theorem stake3_bound_inner {Q L P : Cap5} (hQ : Chamber5 Q) (hQpos : 0 < Q.1)
    (hL : Chamber5 L) (hLW : 0 < L.2.1) (hP : Chamber5 P) :
    36 * MV4 P Q P P ≤ volume3 Q (L.1 : ℚ) (L.2.1 : ℚ) * stake3 Q L P ^ 3 := by
  have hv : 0 < volume3 Q (L.1 : ℚ) (L.2.1 : ℚ) :=
    volume3_pos hQ hQpos (by exact_mod_cast hLW) (Nat.cast_le.mpr hL)
  rw [← volume3_eq_36_MV4]
  have h1 := inner3 hQ (Nat.cast_nonneg _) (Nat.cast_le.mpr hL) (Nat.cast_nonneg _) (Nat.cast_le.mpr hP)
  unfold stake3; rw [div_pow, ← mul_div_assoc]
  refine (le_div_iff₀ (pow_pos hv 3)).mpr ?_
  have h2 := mul_le_mul_of_nonneg_left h1 hv.le
  linarith

/-- Universal all-regime billing inequality (`C = 9/5`): `capBound3 Q P.1 P.2.1 ≤ (9/5) * volume3 Q L.1 L.2.1 * (stake3 Q L P)^3`. -/
theorem stake3_bound_all {Q L P : Cap5} (hQ : Chamber5 Q) (hQpos : 0 < Q.1)
    (hL : Chamber5 L) (hLW : 0 < L.2.1) :
    capBound3 Q (P.1 : ℚ) (P.2.1 : ℚ) ≤ (9 / 5 : ℚ) * volume3 Q (L.1 : ℚ) (L.2.1 : ℚ) * stake3 Q L P ^ 3 := by
  have hv : 0 < volume3 Q (L.1 : ℚ) (L.2.1 : ℚ) :=
    volume3_pos hQ hQpos (by exact_mod_cast hLW) (Nat.cast_le.mpr hL)
  have h1 := share3_all_universal hQ (Nat.cast_nonneg _) (Nat.cast_le.mpr hL) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (d := P.1) (w := P.2.1)
  unfold stake3; rw [div_pow, ← mul_div_assoc]
  refine (le_div_iff₀ (pow_pos hv 3)).mpr ?_
  have h2 := mul_le_mul_of_nonneg_left h1 hv.le
  linarith

/-- Tight Order-3 all-regime billing inequality (`C = 4/3`): `capBound3 Q P.1 P.2.1 ≤ (4/3) * volume3 Q L.1 L.2.1 * (stake3 Q L P)^3`. -/
theorem stake3_bound_order3 {Q L P : Cap5} (hQ2 : 2 * Q.2.1 ≤ Q.1) (hQpos : 0 < Q.1)
    (hL2 : 2 * L.2.1 ≤ L.1) (hLW : 0 < L.2.1) :
    capBound3 Q (P.1 : ℚ) (P.2.1 : ℚ) ≤ (4 / 3 : ℚ) * volume3 Q (L.1 : ℚ) (L.2.1 : ℚ) * stake3 Q L P ^ 3 := by
  have hQ : Chamber5 Q := by unfold Chamber5; omega
  have hL : Chamber5 L := by unfold Chamber5; omega
  have hv : 0 < volume3 Q (L.1 : ℚ) (L.2.1 : ℚ) :=
    volume3_pos hQ hQpos (by exact_mod_cast hLW) (Nat.cast_le.mpr hL)
  have hL2q : 2 * (L.2.1 : ℚ) ≤ (L.1 : ℚ) := by exact_mod_cast hL2
  have h1 := share3_all_order3 hQ2 (Nat.cast_nonneg _) hL2q (Nat.cast_nonneg _) (Nat.cast_nonneg _) (d := P.1) (w := P.2.1)
  unfold stake3; rw [div_pow, ← mul_div_assoc]
  refine (le_div_iff₀ (pow_pos hv 3)).mpr ?_
  have h2 := mul_le_mul_of_nonneg_left h1 hv.le
  linarith

/-- **Order-3 `1 / (r + 1)^3` Multiplicity Ladder Wiring (`ladder3_find`):**
Directly feeds `stake3` into `Koala7054.Roof.Ladder.find`! -/
theorem ladder3_find {ι : Type} {S : Finset ι} {Q L : Cap5} {G B : ℚ} {R : ℕ → ℚ → Prop}
    (hQ : Chamber5 Q) (hQpos : 0 < Q.1) (hL : Chamber5 L) (hLW : 0 < L.2.1)
    (hG : 0 ≤ G) (hLad : Koala7054.Roof.Ladder G B R)
    (m : ι → ℕ) (cap : ι → Cap5)
    (hB : ∑ p ∈ S, m p * (cap p).1 ≤ L.1) (hJ : ∑ p ∈ S, m p * (cap p).2.1 ≤ L.2.1) :
    ∃ s c, R s c ∧ Koala7054.Roof.bill G (fun p => stake3 Q L (cap p)) (Koala7054.Roof.above S m s) ≤ c :=
  hLad.find (fun p _ => stake3_nonneg hQ hL (cap p)) (stake3_total hQ hQpos hL hLW m cap hB hJ) hG

end Roof2

/-! ### Section 6: Elementary 2-Variable Truncated Taylor Local Length Lower Bound (`lengthAt5_ge_mul_of_level`) -/

section MultiplicityLowerBound

def level5 (A : Ideal Poly5s) (f : Poly5s) (r : ℕ) : Prop :=
  ∀ l : List (Fin 4), l.length < r →
    (l.foldl (fun p i => MvPolynomial.pderiv i.castSucc p) f) ∈ A

lemma level5_iter_mem {A : Ideal Poly5s} {f : Poly5s} {r : ℕ} (hf : level5 A f r)
    (i₂ i₃ : Fin 4) {u v : ℕ} (huv : u + v < r) :
    (MvPolynomial.pderiv i₂.castSucc)^[u] ((MvPolynomial.pderiv i₃.castSucc)^[v] f) ∈ A := by
  have hfold : ∀ (i : Fin 4) (k : ℕ) (p : Poly5s),
      (List.replicate k i).foldl (fun q j => MvPolynomial.pderiv j.castSucc q) p =
        (MvPolynomial.pderiv i.castSucc)^[k] p := by
    intro i k
    induction k with
    | zero => intro p; rfl
    | succ k ih =>
      intro p
      rw [List.replicate_succ, List.foldl_cons, ih, Function.iterate_succ_apply]
  have hmem := hf (List.replicate v i₃ ++ List.replicate u i₂) (by simp; omega)
  rwa [List.foldl_append, hfold, hfold] at hmem

def idealDegGE2 (F : Type*) [Field F] (n : ℕ) : Ideal (MvPolynomial (Fin 2) F) where
  carrier := {p | ∀ e ∈ p.support, n ≤ e 0 + e 1}
  zero_mem' := fun _ h => by simp at h
  add_mem' := fun {a b} ha hb e he => by
    rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h | h
    · exact ha e h
    · exact hb e h
  smul_mem' := fun q {p} hp e he => by
    change e ∈ (q * p).support at he
    obtain ⟨u, _, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul q p he)
    have := hp v hv
    simp only [Finsupp.add_apply]; omega

abbrev Taylor2 (F : Type*) [Field F] (n : ℕ) : Type _ :=
  MvPolynomial (Fin 2) F ⧸ idealDegGE2 F n

private def degLT2 (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range n) ×ˢ (Finset.range n)).filter fun p => p.1 + p.2 < n

private lemma card_degLT2 (n : ℕ) : (degLT2 n).card = n * (n + 1) / 2 := by
  induction n with
  | zero => simp [degLT2]
  | succ n ih =>
    let edge : Finset (ℕ × ℕ) := (Finset.range (n + 1)).image fun a => (a, n - a)
    have hunion : degLT2 (n + 1) = degLT2 n ∪ edge := by
      ext ⟨a, b⟩
      simp only [degLT2, edge, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hb⟩, hab⟩
        by_cases hlt : a + b < n
        · left; exact ⟨⟨by omega, by omega⟩, hlt⟩
        · right; exact ⟨a, by omega, rfl, by omega⟩
      · rintro (⟨⟨ha, hb⟩, hab⟩ | ⟨a', ha', rfl, rfl⟩)
        · exact ⟨⟨by omega, by omega⟩, by omega⟩
        · exact ⟨⟨by omega, by omega⟩, by omega⟩
    have hdisj : Disjoint (degLT2 n) edge := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      have hab := (Finset.mem_filter.mp h1).2
      obtain ⟨a', ha', hmk⟩ := Finset.mem_image.mp h2
      rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩
      simp only [Finset.mem_range] at ha'
      omega
    have hedge : edge.card = n + 1 := by
      rw [Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1), Finset.card_range]
    rw [hunion, Finset.card_union_of_disjoint hdisj, ih, hedge]
    obtain ⟨k1, hk1⟩ := Nat.even_mul_succ_self n
    obtain ⟨k2, hk2⟩ := Nat.even_mul_succ_self (n + 1)
    have hmul : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
    have h1 : n * (n + 1) / 2 = k1 := by omega
    have h2 : (n + 1) * (n + 1 + 1) / 2 = k2 := by omega
    omega

private lemma mem_idealDegGE2_mul {F : Type*} [Field F] {m n : ℕ} {a b : MvPolynomial (Fin 2) F}
    (ha : a ∈ idealDegGE2 F m) (hb : b ∈ idealDegGE2 F n) :
    a * b ∈ idealDegGE2 F (m + n) := fun e he => by
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul a b he)
  have h1 := ha u hu; have h2 := hb v hv
  simp only [Finsupp.add_apply]; omega

private lemma pow_mem_idealDegGE2 {F : Type*} [Field F] {w : MvPolynomial (Fin 2) F}
    (hw : w ∈ idealDegGE2 F 1) (k : ℕ) : w ^ k ∈ idealDegGE2 F k := by
  induction k with
  | zero => intro e _; exact Nat.zero_le _
  | succ k ih =>
    rw [pow_succ]
    exact mem_idealDegGE2_mul ih hw

private lemma fin2_exp_eq (e : Fin 2 →₀ ℕ) :
    e = Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) := by
  ext i; fin_cases i <;> simp

private def taylor2LinearEquiv (F : Type*) [Field F] (n : ℕ) :
    Taylor2 F n ≃ₗ[F] (degLT2 n → F) := by
  let toFun0 : MvPolynomial (Fin 2) F →ₗ[F] (degLT2 n → F) :=
    { toFun := fun p idx => p.coeff (Finsupp.single 0 idx.1.1 + Finsupp.single 1 idx.1.2)
      map_add' := fun p q => by ext idx; simp [AddMonoidAlgebra.coeff_add]
      map_smul' := fun c p => by ext idx; simp }
  have hker : (idealDegGE2 F n).restrictScalars F ≤ LinearMap.ker toFun0 := fun p hp => by
    rw [LinearMap.mem_ker]; ext idx
    change p.coeff (Finsupp.single 0 idx.1.1 + Finsupp.single 1 idx.1.2) = 0
    by_contra hne
    have hge := hp _ (MvPolynomial.mem_support_iff.mpr hne)
    have hlt := (Finset.mem_filter.mp idx.2).2
    simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, ↓reduceIte,
      zero_ne_one, one_ne_zero, add_zero, zero_add] at hge
    omega
  let fwd : Taylor2 F n →ₗ[F] (degLT2 n → F) :=
    Submodule.liftQ ((idealDegGE2 F n).restrictScalars F) toFun0 hker
  let bwd : (degLT2 n → F) →ₗ[F] Taylor2 F n :=
    { toFun := fun v => Ideal.Quotient.mk (idealDegGE2 F n)
        (∑ idx : degLT2 n, MvPolynomial.monomial (Finsupp.single 0 idx.1.1 + Finsupp.single 1 idx.1.2) (v idx))
      map_add' := fun v w => by
        rw [← map_add]; congr 1; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun idx _ => map_add (MvPolynomial.monomial _) _ _
      map_smul' := fun c v => by
        change (Ideal.Quotient.mkₐ F (idealDegGE2 F n)) _ = c • (Ideal.Quotient.mkₐ F (idealDegGE2 F n)) _
        rw [← map_smul]
        congr 1; rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun idx _ => map_smul (MvPolynomial.monomial _) _ _ }
  refine LinearEquiv.ofLinearMap fwd bwd ?_ ?_
  · apply LinearMap.ext; intro v; ext idx
    change (∑ j : degLT2 n, MvPolynomial.monomial (Finsupp.single 0 j.1.1 + Finsupp.single 1 j.1.2) (v j)).coeff
      (Finsupp.single 0 idx.1.1 + Finsupp.single 1 idx.1.2) = v idx
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single idx]
    · simp [MvPolynomial.coeff_monomial]
    · intro j _ hne
      rw [MvPolynomial.coeff_monomial, ite_eq_right]
      intro heq; apply hne; apply Subtype.ext; apply Prod.ext
      · have h0 := DFunLike.congr_fun heq 0; simpa using h0
      · have h1 := DFunLike.congr_fun heq 1; simpa using h1
    · intro hnot; exact absurd (Finset.mem_univ idx) hnot
  · apply LinearMap.ext; intro q
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    change Ideal.Quotient.mk (idealDegGE2 F n)
      (∑ idx : degLT2 n, MvPolynomial.monomial (Finsupp.single 0 idx.1.1 + Finsupp.single 1 idx.1.2)
        (p.coeff (Finsupp.single 0 idx.1.1 + Finsupp.single 1 idx.1.2))) =
      Ideal.Quotient.mk (idealDegGE2 F n) p
    rw [Ideal.Quotient.eq]
    intro e he
    by_contra hlt
    push Not at hlt
    have hidx : (e 0, e 1) ∈ degLT2 n :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, hlt⟩
    have hc : ((∑ idx : degLT2 n, MvPolynomial.monomial (Finsupp.single 0 idx.1.1 + Finsupp.single 1 idx.1.2)
        (p.coeff (Finsupp.single 0 idx.1.1 + Finsupp.single 1 idx.1.2))) - p).coeff e = 0 := by
      rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sum, Finset.sum_eq_single (⟨(e 0, e 1), hidx⟩ : degLT2 n)]
      · rw [← fin2_exp_eq e, MvPolynomial.coeff_monomial, ite_eq_left rfl, sub_self]
      · intro j _ hne
        rw [MvPolynomial.coeff_monomial, ite_eq_right]
        intro heq; apply hne; apply Subtype.ext; apply Prod.ext
        · have h0 := DFunLike.congr_fun heq 0; simpa using h0
        · have h1 := DFunLike.congr_fun heq 1; simpa using h1
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    exact MvPolynomial.mem_support_iff.mp he hc

private lemma taylor2_finite (F : Type*) [Field F] (n : ℕ) : Module.Finite F (Taylor2 F n) :=
  Module.Finite.of_surjective (taylor2LinearEquiv F n).symm.toLinearMap (taylor2LinearEquiv F n).symm.surjective

private lemma finrank_taylor2 (F : Type*) [Field F] (n : ℕ) :
    Module.finrank F (Taylor2 F n) = n * (n + 1) / 2 := by
  rw [(taylor2LinearEquiv F n).finrank_eq, Module.finrank_pi_fintype]
  simp [card_degLT2]

private lemma taylor2_isUnit_of_coeff_zero_ne_zero {F : Type*} [Field F] {n : ℕ}
    {p : MvPolynomial (Fin 2) F} (hc : p.coeff 0 ≠ 0) :
    IsUnit (Ideal.Quotient.mk (idealDegGE2 F n) p) := by
  let mk := Ideal.Quotient.mk (idealDegGE2 F n)
  let c := p.coeff 0
  let w : MvPolynomial (Fin 2) F := p - MvPolynomial.C c
  have hw1 : w ∈ idealDegGE2 F 1 := fun e he => by
    by_contra hlt
    have he0 : e = 0 := by
      ext i; fin_cases i
      · change e 0 = 0; omega
      · change e 1 = 0; omega
    subst he0
    have h0 : w.coeff 0 = 0 := by simp [w, c, MvPolynomial.coeff_C]
    exact MvPolynomial.mem_support_iff.mp he h0
  let z : Taylor2 F n := -(mk (MvPolynomial.C c⁻¹) * mk w)
  have hzn : z ^ n = 0 := by
    have heq : z ^ n = (-1 : Taylor2 F n) ^ n * (mk (MvPolynomial.C c⁻¹)) ^ n * (mk w) ^ n := by
      dsimp only [z]
      rw [show -(mk (MvPolynomial.C c⁻¹) * mk w) = (-1 : Taylor2 F n) * (mk (MvPolynomial.C c⁻¹) * mk w) by ring,
        mul_pow, mul_pow, mul_assoc]
    have hwn : mk w ^ n = 0 := by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact pow_mem_idealDegGE2 hw1 n
    rw [heq, hwn, mul_zero]
  have hgeom : ∀ m : ℕ, (1 - z) * (∑ k ∈ Finset.range m, z ^ k) = 1 - z ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  have hprod : mk p * (mk (MvPolynomial.C c⁻¹) * ∑ k ∈ Finset.range n, z ^ k) = 1 := by
    have hcc : mk (MvPolynomial.C c) * mk (MvPolynomial.C c⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
    have hp_eq : mk p = mk (MvPolynomial.C c) * (1 - z) := by
      dsimp only [z, w]
      rw [show mk p = mk (MvPolynomial.C c) + mk (p - MvPolynomial.C c) by rw [← map_add]; congr 1; ring]
      calc mk (MvPolynomial.C c) + mk (p - MvPolynomial.C c)
          = mk (MvPolynomial.C c) + (mk (MvPolynomial.C c) * mk (MvPolynomial.C c⁻¹)) * mk (p - MvPolynomial.C c) := by
            rw [hcc, one_mul]
        _ = mk (MvPolynomial.C c) * (1 - -(mk (MvPolynomial.C c⁻¹) * mk (p - MvPolynomial.C c))) := by ring
    calc mk p * (mk (MvPolynomial.C c⁻¹) * ∑ k ∈ Finset.range n, z ^ k)
        = (mk (MvPolynomial.C c) * mk (MvPolynomial.C c⁻¹)) * ((1 - z) * ∑ k ∈ Finset.range n, z ^ k) := by
          rw [hp_eq]; ring
      _ = 1 * (1 - z ^ n) := by rw [hcc, hgeom n]
      _ = 1 := by rw [hzn, sub_zero, one_mul]
  exact isUnit_iff_exists_inv.mpr ⟨_, hprod⟩

private lemma exists_ann_of_nilp {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {t : R} {n : ℕ} (hn : t ^ n = 0) {x : M} (hx : x ≠ 0) :
    ∃ y : M, y ≠ 0 ∧ t • y = 0 ∧ (∀ s : R, s • x = 0 → s • y = 0) := by
  suffices ∀ k : ℕ, ∀ x : M, x ≠ 0 → t ^ k • x = 0 →
      ∃ y : M, y ≠ 0 ∧ t • y = 0 ∧ (∀ s : R, s • x = 0 → s • y = 0) by
    exact this n x hx (by rw [hn, zero_smul])
  intro k
  induction k with
  | zero => intro x hx h0; rw [pow_zero, one_smul] at h0; exact (hx h0).elim
  | succ k ih =>
    intro x hx h0
    by_cases htx : t • x = 0
    · exact ⟨x, hx, htx, fun _ hs => hs⟩
    · have hk0 : t ^ k • (t • x) = 0 := by rwa [← mul_smul, ← pow_succ]
      obtain ⟨y, hy0, hty, hpres⟩ := ih (t • x) htx hk0
      exact ⟨y, hy0, hty, fun s hs => hpres s (by rw [smul_comm, hs, smul_zero])⟩

private lemma taylor2_length_ge_finrank {F : Type*} [Field F] {n : ℕ}
    (M : Type*) [AddCommGroup M] [Module (Taylor2 F n) M] [Module F M]
    [IsScalarTower F (Taylor2 F n) M] [Module.Finite F M] :
    (Module.finrank F M : ℕ∞) ≤ Module.length (Taylor2 F n) M := by
  let R := Taylor2 F n
  let t0 : R := Ideal.Quotient.mk (idealDegGE2 F n) (MvPolynomial.X 0)
  let t1 : R := Ideal.Quotient.mk (idealDegGE2 F n) (MvPolynomial.X 1)
  have ht0n : t0 ^ n = 0 := by
    change Ideal.Quotient.mk (idealDegGE2 F n) (MvPolynomial.X 0) ^ n = 0
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact pow_mem_idealDegGE2 (fun e he => by
      rw [MvPolynomial.support_X, Finset.mem_singleton] at he; subst he; simp) n
  have ht1n : t1 ^ n = 0 := by
    change Ideal.Quotient.mk (idealDegGE2 F n) (MvPolynomial.X 1) ^ n = 0
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact pow_mem_idealDegGE2 (fun e he => by
      rw [MvPolynomial.support_X, Finset.mem_singleton] at he; subst he; simp) n
  suffices hgen : ∀ k : ℕ, ∀ (M : Type _) [AddCommGroup M] [Module R M] [Module F M]
      [IsScalarTower F R M] [Module.Finite F M],
      Module.finrank F M = k → (k : ℕ∞) ≤ Module.length R M by
    exact hgen (Module.finrank F M) M rfl
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _ _; exact bot_le
  | succ k ih =>
    intro M _ _ _ _ _ hfin
    have hnt : Nontrivial M := by
      by_contra hsub
      have : Subsingleton M := not_nontrivial_iff_subsingleton.mp hsub
      have := Module.finrank_zero_of_subsingleton (R := F) (M := M)
      omega
    obtain ⟨x, hx0⟩ := exists_ne (0 : M)
    obtain ⟨y, hy0, ht0y, _⟩ := exists_ann_of_nilp ht0n hx0
    obtain ⟨v, hv0, ht1v, hpres⟩ := exists_ann_of_nilp ht1n hy0
    have ht0v : t0 • v = 0 := hpres t0 ht0y
    let N : Submodule R M := Submodule.span R {v}
    have hN_eq : ∀ z ∈ N, ∃ c : F, z = c • v := fun z hz => by
      rw [Submodule.mem_span_singleton] at hz
      obtain ⟨r, rfl⟩ := hz
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
      refine ⟨p.coeff 0, ?_⟩
      have hsub : p - MvPolynomial.C (p.coeff 0) ∈ Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) F)) := by
        have hrem : p - MvPolynomial.C (p.coeff 0) =
            ∑ e ∈ p.support.erase 0, MvPolynomial.monomial e (p.coeff e) := by
          ext e
          rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C, MvPolynomial.coeff_sum]
          by_cases he0 : e = 0
          · subst he0
            rw [ite_eq_left rfl, sub_self, Finset.sum_eq_zero]
            intro u hu
            rw [MvPolynomial.coeff_monomial, ite_eq_right (Finset.ne_of_mem_erase hu)]
          · rw [ite_eq_right (Ne.symm he0), sub_zero]
            by_cases hmem : e ∈ p.support
            · rw [Finset.sum_eq_single e]
              · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl]
              · intro u _ hne; rw [MvPolynomial.coeff_monomial, ite_eq_right hne]
              · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨he0, hmem⟩) hnot
            · rw [MvPolynomial.notMem_support_iff.mp hmem, Finset.sum_eq_zero]
              intro u hu
              rw [MvPolynomial.coeff_monomial, ite_eq_right]
              intro heq; subst heq; exact hmem (Finset.mem_of_mem_erase hu)
        rw [hrem]
        refine Ideal.sum_mem _ fun e he => ?_
        have hne0 : e ≠ 0 := Finset.ne_of_mem_erase he
        have hex : e 0 ≠ 0 ∨ e 1 ≠ 0 := by
          by_contra hall; push Not at hall
          apply hne0; ext i; fin_cases i <;> [exact hall.1; exact hall.2]
        rcases hex with h0 | h1
        · have heq : MvPolynomial.monomial e (p.coeff e) =
              MvPolynomial.monomial (e - Finsupp.single 0 1) (p.coeff e) * MvPolynomial.X 0 := by
            rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
            refine congrArg (fun d => MvPolynomial.monomial d (p.coeff e)) (Finsupp.ext fun i => ?_)
            fin_cases i
            · change e 0 = ((e - Finsupp.single 0 1 : Fin 2 →₀ ℕ) 0) + (Finsupp.single (0 : Fin 2) 1) 0
              simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
            · change e 1 = ((e - Finsupp.single 0 1 : Fin 2 →₀ ℕ) 1) + (Finsupp.single (0 : Fin 2) 1) 1
              simp only [Finsupp.tsub_apply, Finsupp.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]; omega
          rw [heq]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
        · have heq : MvPolynomial.monomial e (p.coeff e) =
              MvPolynomial.monomial (e - Finsupp.single 1 1) (p.coeff e) * MvPolynomial.X 1 := by
            rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
            refine congrArg (fun d => MvPolynomial.monomial d (p.coeff e)) (Finsupp.ext fun i => ?_)
            fin_cases i
            · change e 0 = ((e - Finsupp.single 1 1 : Fin 2 →₀ ℕ) 0) + (Finsupp.single (1 : Fin 2) 1) 0
              simp only [Finsupp.tsub_apply, Finsupp.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]; omega
            · change e 1 = ((e - Finsupp.single 1 1 : Fin 2 →₀ ℕ) 1) + (Finsupp.single (1 : Fin 2) 1) 1
              simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
          rw [heq]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
      rw [Ideal.mem_span_pair] at hsub
      obtain ⟨q0, q1, hq⟩ := hsub
      have hp_eq : Ideal.Quotient.mk (idealDegGE2 F n) p =
          algebraMap F R (p.coeff 0) + Ideal.Quotient.mk (idealDegGE2 F n) q0 * t0 +
            Ideal.Quotient.mk (idealDegGE2 F n) q1 * t1 := by
        have hp1 : p = MvPolynomial.C (p.coeff 0) + q0 * MvPolynomial.X 0 + q1 * MvPolynomial.X 1 := by
          linear_combination -hq
        conv_lhs => rw [hp1]
        simp only [map_add, map_mul, t0, t1]; rfl
      rw [hp_eq, add_smul, add_smul, algebraMap_smul, mul_smul, ht0v, smul_zero, add_zero,
        mul_smul, ht1v, smul_zero, add_zero]
    have hN_rk1 : Module.finrank F (N.restrictScalars F) = 1 := by
      have hspan : N.restrictScalars F = Submodule.span F {v} := by
        apply le_antisymm
        · intro z hz; obtain ⟨c, rfl⟩ := hN_eq z hz; exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
        · rw [Submodule.span_singleton_le_iff_mem]; exact Submodule.subset_span rfl
      rw [hspan, finrank_span_singleton hv0]
    have hN_len : (1 : ℕ∞) ≤ Module.length R N :=
      Order.one_le_iff_pos.mpr (Module.length_pos_iff.mpr
        ⟨⟨⟨v, Submodule.subset_span rfl⟩, 0, fun h => hv0 (congrArg Subtype.val h)⟩⟩)
    let fQ : M →ₗ[F] (M ⧸ N) := N.mkQ.restrictScalars F
    have : Module.Finite F (M ⧸ N) := Module.Finite.of_surjective fQ N.mkQ_surjective
    have hker : LinearMap.ker fQ = N.restrictScalars F := by
      ext z; exact Submodule.Quotient.mk_eq_zero N
    have hran : LinearMap.range fQ = ⊤ := LinearMap.range_eq_top.mpr N.mkQ_surjective
    have hrk := LinearMap.finrank_range_add_finrank_ker fQ
    rw [hran, finrank_top, hker, hN_rk1, hfin] at hrk
    have hih := ih (M ⧸ N) (by omega)
    have hadd := Module.length_eq_add_of_exact N.subtype N.mkQ
      N.injective_subtype N.mkQ_surjective (LinearMap.exact_subtype_mkQ N)
    rw [hadd]
    calc ((k + 1 : ℕ) : ℕ∞) = 1 + (k : ℕ∞) := by push_cast; rw [add_comm]
      _ ≤ Module.length R N + Module.length R (M ⧸ N) := add_le_add hN_len hih

private lemma coeff_pderiv_iter2 {F : Type*} [Field F] (i : Fin 2) (k : ℕ)
    (q : MvPolynomial (Fin 2) F) (m : Fin 2 →₀ ℕ) :
    ((MvPolynomial.pderiv i)^[k] q).coeff m =
      q.coeff (m + Finsupp.single i k) * ∏ j ∈ Finset.range k, ((m i + 1 + j : ℕ) : F) := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', MvPolynomial.coeff_pderiv, ih, Finset.prod_range_succ']
    have hadd : m + Finsupp.single i 1 + Finsupp.single i k = m + Finsupp.single i (k + 1) := by
      ext u; by_cases hu : u = i
      · subst hu; simp; omega
      · simp [Finsupp.single_eq_of_ne hu]
    have hprod : ∏ j ∈ Finset.range k, ((((m + Finsupp.single i 1 : Fin 2 →₀ ℕ) i) + 1 + j : ℕ) : F) =
        ∏ j ∈ Finset.range k, ((m i + 1 + (j + 1) : ℕ) : F) :=
      Finset.prod_congr rfl fun j _ => by simp only [Finsupp.add_apply, Finsupp.single_eq_same]; congr 1; omega
    rw [hadd, hprod]
    simp only [Nat.add_zero, Nat.cast_add, Nat.cast_one]
    ring

private lemma prod_range_succ_eq_factorial {F : Type*} [Field F] (k : ℕ) :
    ∏ j ∈ Finset.range k, ((1 + j : ℕ) : F) = (k.factorial : F) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    push_cast; ring

private lemma pderiv_iter_coeff_zero2 {F : Type*} [Field F] (q : MvPolynomial (Fin 2) F) (r s : ℕ) :
    ((MvPolynomial.pderiv 0)^[r] ((MvPolynomial.pderiv 1)^[s] q)).coeff 0 =
      ((r.factorial * s.factorial : ℕ) : F) * q.coeff (Finsupp.single 0 r + Finsupp.single 1 s) := by
  rw [coeff_pderiv_iter2, coeff_pderiv_iter2]
  simp only [Finsupp.coe_zero, Pi.zero_apply, zero_add, Finsupp.single_apply,
    Fin.isValue, zero_ne_one, ↓reduceIte, prod_range_succ_eq_factorial, Nat.cast_mul]
  ring

private lemma exists_two_algIndep_coords4_of_G5 {A : Ideal Poly5s} (hAp : A.IsPrime)
    (hG : G5 ∈ A) (hdim : (MvPolynomial.affineHilbertPolynomial A).natDegree = 2) :
    ∃ i₀ i₁ i₂ i₃ : Fin 4, i₀ < i₁ ∧ i₂ < i₃ ∧
      i₂ ≠ i₀ ∧ i₂ ≠ i₁ ∧ i₃ ≠ i₀ ∧ i₃ ≠ i₁ ∧
      let K_A := FractionRing (Poly5s ⧸ A)
      let κ : Poly5s →+* K_A := (algebraMap (Poly5s ⧸ A) K_A).comp (Ideal.Quotient.mk A)
      IsTranscendenceBasis BaseField ![κ (MvPolynomial.X i₀.castSucc), κ (MvPolynomial.X i₁.castSucc)] := by
  let Q := Poly5s ⧸ A
  have : IsDomain Q := Ideal.Quotient.isDomain A
  let K_A := FractionRing Q
  let κ : Poly5s →+* K_A := (algebraMap Q K_A).comp (Ideal.Quotient.mk A)
  let gen : Fin 4 → K_A := fun i => κ (MvPolynomial.X i.castSucc)
  let S : Set K_A := Set.range gen
  have hQ_sub : ∀ f : Poly5s, κ f ∈ Algebra.adjoin BaseField S := fun f => by
    induction f using MvPolynomial.induction_on with
    | C c => exact Subalgebra.algebraMap_mem _ c
    | add a b ha hb => rw [map_add]; exact Subalgebra.add_mem _ ha hb
    | mul_X a k ha =>
      rw [map_mul]
      by_cases hk4 : k = 4
      · subst hk4
        have h0 : κ (MvPolynomial.X 4) = 0 := by
          change algebraMap Q K_A (Ideal.Quotient.mk A G5) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr hG, map_zero]
        rw [h0, mul_zero]; exact Subalgebra.zero_mem _
      · have hlt4 : k.val < 4 := by omega
        have hk : (⟨k.val, hlt4⟩ : Fin 4).castSucc = k := Fin.ext rfl
        exact Subalgebra.mul_mem _ ha (Algebra.subset_adjoin ⟨⟨k.val, hlt4⟩, by simp [gen, hk]⟩)
  have hS_alg : Algebra.IsAlgebraic (Algebra.adjoin BaseField S) K_A := by
    refine ⟨fun x => ?_⟩
    refine Localization.induction_on x fun ⟨a, b⟩ => ?_
    obtain ⟨fa, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨fb, hfb⟩ := Ideal.Quotient.mk_surjective b.1
    have hb_ne : algebraMap Q K_A (Ideal.Quotient.mk A fb) ≠ 0 := by
      rw [hfb]
      exact (map_ne_zero_iff (algebraMap Q K_A) (IsFractionRing.injective Q K_A)).mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp b.2)
    have hmk : Localization.mk (Ideal.Quotient.mk A fa) b = κ fa * (κ fb)⁻¹ := by
      rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one]
      change _ = algebraMap Q K_A (Ideal.Quotient.mk A fa) * (algebraMap Q K_A (Ideal.Quotient.mk A fb))⁻¹
      congr 1; apply mul_left_cancel₀ hb_ne
      rw [mul_inv_cancel₀ hb_ne, ← map_one (algebraMap Q K_A), hfb]
      exact IsLocalization.mk'_spec' K_A (1 : Q) b
    rw [hmk]
    have ha_alg : IsAlgebraic (Algebra.adjoin BaseField S) (κ fa) :=
      (isIntegral_algebraMap (R := Algebra.adjoin BaseField S) (A := K_A) (x := ⟨κ fa, hQ_sub fa⟩)).isAlgebraic
    have hb_alg : IsAlgebraic (Algebra.adjoin BaseField S) (κ fb) :=
      (isIntegral_algebraMap (R := Algebra.adjoin BaseField S) (A := K_A) (x := ⟨κ fb, hQ_sub fb⟩)).isAlgebraic
    exact ha_alg.mul hb_alg.inv
  have hempty : AlgebraicIndepOn BaseField id (∅ : Set K_A) := by
    rw [AlgebraicIndepOn, algebraicIndependent_iff_injective_aeval]
    intro p q hpq
    ext m
    have hm0 : m = 0 := by ext ⟨_, h⟩; exact h.elim
    subst hm0
    have hval : ∀ r : MvPolynomial (∅ : Set K_A) BaseField,
        MvPolynomial.aeval (Subtype.val : (∅ : Set K_A) → K_A) r = algebraMap BaseField K_A (r.coeff 0) := fun r => by
      induction r using MvPolynomial.induction_on with
      | C c => simp
      | add a b ha hb => rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, ha, hb]
      | mul_X a k _ => exact k.2.elim
    change MvPolynomial.aeval (Subtype.val : (∅ : Set K_A) → K_A) p =
      MvPolynomial.aeval (Subtype.val : (∅ : Set K_A) → K_A) q at hpq
    rw [hval p, hval q] at hpq
    exact (algebraMap BaseField K_A).injective hpq
  obtain ⟨u, _, huS, htb⟩ := exists_isTranscendenceBasis_between (∅ : Set K_A) S (Set.empty_subset S) hempty
  have hu_card : Cardinal.mk u = (2 : Cardinal) := by
    rw [htb.cardinalMk_eq_trdeg, trdeg_fractionRing_quotient5 hAp, hdim]
    simp
  have hu_ne_empty : u.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h] at hu_card; simp at hu_card
  obtain ⟨x, hx⟩ := hu_ne_empty
  obtain ⟨a, rfl⟩ := huS hx
  have hex_y : ∃ y ∈ u, y ≠ gen a := by
    by_contra! h
    have heq : u = {gen a} := Set.Subset.antisymm (fun y hy => h y hy) (Set.singleton_subset_iff.mpr hx)
    rw [heq, Cardinal.mk_singleton] at hu_card
    norm_num at hu_card
  obtain ⟨y, hy, hne⟩ := hex_y
  obtain ⟨b, rfl⟩ := huS hy
  have hab_ne : a ≠ b := fun h => hne (by rw [h])
  have hu_eq : u = {gen a, gen b} := by
    apply Set.Subset.antisymm
    · intro z hz
      by_contra hnot
      have hza : z ≠ gen a := fun h => hnot (Or.inl h)
      have hzb : z ≠ gen b := fun h => hnot (Or.inr h)
      have hcard3 : (3 : Cardinal) ≤ Cardinal.mk u := by
        let f3 : Fin 3 → u := fun i => match i with
          | 0 => ⟨gen a, hx⟩
          | 1 => ⟨gen b, hy⟩
          | 2 => ⟨z, hz⟩
        have hf3 : Function.Injective f3 := by
          intro r s hrs
          have he := congrArg Subtype.val hrs
          fin_cases r <;> fin_cases s <;>
            first | rfl | exact (hne he.symm).elim | exact (hne he).elim |
              exact (hza he.symm).elim | exact (hza he).elim |
              exact (hzb he.symm).elim | exact (hzb he).elim
        have h1 := Cardinal.mk_le_of_injective hf3
        simpa [Cardinal.mk_fintype] using h1
      rw [hu_card] at hcard3; norm_num at hcard3
    · rintro w (rfl | rfl) <;> assumption
  have hmk_tb : ∀ (p q : Fin 4), gen p ∈ u → gen q ∈ u → gen p ≠ gen q →
      u = {gen p, gen q} → IsTranscendenceBasis BaseField ![gen p, gen q] := fun p q hp hq hpq hueq => by
    let v : Fin 2 ≃ u :=
      Equiv.ofBijective ![⟨gen p, hp⟩, ⟨gen q, hq⟩]
        ⟨fun r s hrs => by
          have he := congrArg Subtype.val hrs
          fin_cases r <;> fin_cases s <;> first | rfl | exact (hpq he).elim | exact (hpq he.symm).elim,
         fun ⟨w, hw⟩ => by
          rw [hueq] at hw
          rcases hw with rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩⟩
    have hind : AlgebraicIndependent BaseField ![gen p, gen q] := by
      have h := htb.1.comp v v.injective
      have hfun : (Subtype.val ∘ v) = ![gen p, gen q] := by ext r; fin_cases r <;> rfl
      rwa [← hfun]
    refine hind.isTranscendenceBasis_iff_isAlgebraic.mpr ?_
    have hrange : Set.range ![gen p, gen q] = Set.range (Subtype.val : u → K_A) := by
      ext w; simp only [Set.mem_range, Subtype.exists, exists_prop, exists_eq_right, hueq,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨r, rfl⟩; fin_cases r <;> [left; right] <;> rfl
      · rintro (rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩
    rw [hrange]
    exact htb.isAlgebraic
  have hpair : ∀ (i₀ i₁ : Fin 4), i₀ < i₁ →
      ∃ i₂ i₃ : Fin 4, i₂ < i₃ ∧ i₂ ≠ i₀ ∧ i₂ ≠ i₁ ∧ i₃ ≠ i₀ ∧ i₃ ≠ i₁ := fun i₀ i₁ hlt => by
    fin_cases i₀ <;> fin_cases i₁ <;> (try exact absurd hlt (by decide))
    · exact ⟨2, 3, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨1, 3, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨1, 2, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨0, 3, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide, by decide, by decide⟩
  rcases lt_or_gt_of_ne hab_ne with hlt | hgt
  · obtain ⟨i₂, i₃, h23, h20, h21, h30, h31⟩ := hpair a b hlt
    exact ⟨a, b, i₂, i₃, hlt, h23, h20, h21, h30, h31, hmk_tb a b hx hy (Ne.symm hne) hu_eq⟩
  · obtain ⟨i₂, i₃, h23, h20, h21, h30, h31⟩ := hpair b a hgt
    exact ⟨b, a, i₂, i₃, hgt, h23, h20, h21, h30, h31,
      hmk_tb b a hy hx hne (hu_eq.trans (Set.pair_comm _ _))⟩

private lemma exists_minpoly_in_A_not_pderiv {A : Ideal Poly5s} (hAp : A.IsPrime)
    (hdim : (MvPolynomial.affineHilbertPolynomial A).natDegree = 2)
    (hdeg : MvPolynomial.affineDegree A < (p7000 : ℚ))
    {i₀ i₁ i_dep i_other : Fin 4}
    (_h01 : i₀ ≠ i₁) (hd0 : i_dep ≠ i₀) (hd1 : i_dep ≠ i₁)
    (ho0 : i_other ≠ i₀) (ho1 : i_other ≠ i₁) (hod : i_other ≠ i_dep)
    (htb : let K_A := FractionRing (Poly5s ⧸ A)
      let κ : Poly5s →+* K_A := (algebraMap (Poly5s ⧸ A) K_A).comp (Ideal.Quotient.mk A)
      IsTranscendenceBasis BaseField ![κ (MvPolynomial.X i₀.castSucc), κ (MvPolynomial.X i₁.castSucc)]) :
    ∃ F : Poly5s, F ∈ A ∧
      MvPolynomial.pderiv i_dep.castSucc F ∉ A ∧
      MvPolynomial.pderiv i_other.castSucc F = 0 := by
  classical
  let Q := Poly5s ⧸ A
  have : IsDomain Q := Ideal.Quotient.isDomain A
  let K_A := FractionRing Q
  let κ : Poly5s →+* K_A := (algebraMap Q K_A).comp (Ideal.Quotient.mk A)
  have hκ_zero : ∀ p : Poly5s, κ p = 0 ↔ p ∈ A := fun p => by
    change algebraMap Q K_A (Ideal.Quotient.mk A p) = 0 ↔ p ∈ A
    rw [map_eq_zero_iff _ (IsFractionRing.injective Q K_A), Ideal.Quotient.eq_zero_iff_mem]
  let x₀ : K_A := κ (MvPolynomial.X i₀.castSucc)
  let x₁ : K_A := κ (MvPolynomial.X i₁.castSucc)
  let xd : K_A := κ (MvPolynomial.X i_dep.castSucc)
  let Sub01 : Subalgebra BaseField Poly5s :=
    Algebra.adjoin BaseField ({MvPolynomial.X i₀.castSucc, MvPolynomial.X i₁.castSucc} : Set Poly5s)
  have hSub01_pderiv : ∀ (j : Fin 4), j ≠ i₀ → j ≠ i₁ → ∀ p ∈ Sub01, MvPolynomial.pderiv j.castSucc p = 0 := by
    intro j hj0 hj1 p hp
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hp
    · rintro _ (rfl | rfl)
      · exact MvPolynomial.pderiv_X_of_ne (fun h => hj0 (Fin.castSucc_inj.mp h.symm))
      · exact MvPolynomial.pderiv_X_of_ne (fun h => hj1 (Fin.castSucc_inj.mp h.symm))
    · intro c; simp
    · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
    · intro a b _ _ ha hb; rw [MvPolynomial.pderiv_mul, ha, hb]; ring
  let E0 : IntermediateField BaseField K_A := IntermediateField.adjoin BaseField ({x₀, x₁} : Set K_A)
  let Frac01 : IntermediateField BaseField K_A :=
    { carrier := {z | ∃ a b : Poly5s, a ∈ Sub01 ∧ b ∈ Sub01 ∧ b ∉ A ∧ z = κ a / κ b}
      mul_mem' := by
        rintro _ _ ⟨a1, b1, ha1, hb1, hb1n, rfl⟩ ⟨a2, b2, ha2, hb2, hb2n, rfl⟩
        exact ⟨a1 * a2, b1 * b2, Sub01.mul_mem ha1 ha2, Sub01.mul_mem hb1 hb2,
          fun h => (hAp.mem_or_mem h).elim hb1n hb2n, by rw [map_mul, map_mul, div_mul_div_comm]⟩
      one_mem' := ⟨1, 1, Sub01.one_mem, Sub01.one_mem, fun h => hAp.ne_top (Ideal.eq_top_of_isUnit_mem A h isUnit_one),
        by simp⟩
      add_mem' := by
        rintro _ _ ⟨a1, b1, ha1, hb1, hb1n, rfl⟩ ⟨a2, b2, ha2, hb2, hb2n, rfl⟩
        refine ⟨a1 * b2 + a2 * b1, b1 * b2, Sub01.add_mem (Sub01.mul_mem ha1 hb2) (Sub01.mul_mem ha2 hb1),
          Sub01.mul_mem hb1 hb2, fun h => (hAp.mem_or_mem h).elim hb1n hb2n, ?_⟩
        rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ (mt (hκ_zero _).mp hb1n) (mt (hκ_zero _).mp hb2n)]
        ring
      zero_mem' := ⟨0, 1, Sub01.zero_mem, Sub01.one_mem, fun h => hAp.ne_top (Ideal.eq_top_of_isUnit_mem A h isUnit_one),
        by simp⟩
      inv_mem' := by
        rintro _ ⟨a, b, ha, hb, hbn, rfl⟩
        by_cases haA : a ∈ A
        · refine ⟨0, 1, Sub01.zero_mem, Sub01.one_mem, fun h => hAp.ne_top (Ideal.eq_top_of_isUnit_mem A h isUnit_one), ?_⟩
          rw [(hκ_zero a).mpr haA, zero_div, inv_zero, map_zero, zero_div]
        · exact ⟨b, a, hb, ha, haA, by rw [inv_div]⟩
      algebraMap_mem' := fun c => ⟨MvPolynomial.C c, 1, Sub01.algebraMap_mem c, Sub01.one_mem,
        fun h => hAp.ne_top (Ideal.eq_top_of_isUnit_mem A h isUnit_one), by
          change algebraMap BaseField K_A c = κ (MvPolynomial.C c) / κ 1
          rw [map_one, div_one]; rfl⟩ }
  have hE0_le_Frac : E0 ≤ Frac01 := IntermediateField.adjoin_le_iff.mpr (by
    rintro _ (rfl | rfl)
    · exact ⟨MvPolynomial.X i₀.castSucc, 1, Algebra.subset_adjoin (Or.inl rfl), Sub01.one_mem,
        fun h => hAp.ne_top (Ideal.eq_top_of_isUnit_mem A h isUnit_one), by simp [x₀]⟩
    · exact ⟨MvPolynomial.X i₁.castSucc, 1, Algebra.subset_adjoin (Or.inr rfl), Sub01.one_mem,
        fun h => hAp.ne_top (Ideal.eq_top_of_isUnit_mem A h isUnit_one), by simp [x₁]⟩)
  have hxd_int : IsIntegral E0 xd := by
    have halg_ad : IsAlgebraic (Algebra.adjoin BaseField (Set.range ![x₀, x₁])) xd :=
      htb.isAlgebraic.isAlgebraic xd
    obtain ⟨p, hp0, hpv⟩ := halg_ad
    have hrange_le : Algebra.adjoin BaseField (Set.range ![x₀, x₁]) ≤ E0.toSubalgebra := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨r, rfl⟩; fin_cases r
      · exact IntermediateField.subset_adjoin BaseField _ (Or.inl rfl)
      · exact IntermediateField.subset_adjoin BaseField _ (Or.inr rfl)
    let incl : Algebra.adjoin BaseField (Set.range ![x₀, x₁]) →+* E0 :=
      (Subalgebra.inclusion hrange_le).toRingHom
    have hincl_inj : Function.Injective incl := Subalgebra.inclusion_injective hrange_le
    refine (isAlgebraic_iff_isIntegral (K := E0)).mp ⟨p.map incl, ?_, ?_⟩
    · intro h0; apply hp0; exact Polynomial.map_injective incl hincl_inj (h0.trans (Polynomial.map_zero _).symm)
    · have hev : Polynomial.aeval xd (p.map incl) = Polynomial.aeval xd p := by
        rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]; rfl
      rw [hev, hpv]
  let P := minpoly E0 xd
  let d := P.natDegree
  have hd_pos : 1 ≤ d := minpoly.natDegree_pos hxd_int
  have hd_le_deg : (d : ℚ) ≤ MvPolynomial.affineDegree A := by
    obtain ⟨N0, hN0⟩ := MvPolynomial.exists_eval_affineHilbertPolynomial A
    have hH_le : ∀ N : ℕ, d ≤ N → d * ((N - d + 2) * (N - d + 3) / 2) ≤ MvPolynomial.affineHilbertFunction A N := by
      intro N hN
      let S_N := (degLT2 (N - d + 2)) ×ˢ (Finset.range d)
      let vec : S_N → Poly5s ⧸ A := fun idx =>
        Ideal.Quotient.mk A (MvPolynomial.X i₀.castSucc ^ idx.1.1.1 * MvPolynomial.X i₁.castSucc ^ idx.1.1.2 *
          MvPolynomial.X i_dep.castSucc ^ idx.1.2)
      have hmem_deg : ∀ idx : S_N, vec idx ∈ MvPolynomial.quotientDegreeLE A N := fun idx => by
        rw [MvPolynomial.mem_quotientDegreeLE]
        refine ⟨MvPolynomial.X i₀.castSucc ^ idx.1.1.1 * MvPolynomial.X i₁.castSucc ^ idx.1.1.2 *
          MvPolynomial.X i_dep.castSucc ^ idx.1.2, ?_, rfl⟩
        have h1 : idx.1.1.1 + idx.1.1.2 < N - d + 2 := (Finset.mem_filter.mp (Finset.mem_product.mp idx.2).1).2
        have h2 : idx.1.2 < d := Finset.mem_range.mp (Finset.mem_product.mp idx.2).2
        have hd0 : (MvPolynomial.X i₀.castSucc ^ idx.1.1.1 : Poly5s).totalDegree ≤ idx.1.1.1 :=
          (MvPolynomial.totalDegree_pow (MvPolynomial.X i₀.castSucc : Poly5s) idx.1.1.1).trans
            (by simp [MvPolynomial.totalDegree_X])
        have hd1 : (MvPolynomial.X i₁.castSucc ^ idx.1.1.2 : Poly5s).totalDegree ≤ idx.1.1.2 :=
          (MvPolynomial.totalDegree_pow (MvPolynomial.X i₁.castSucc : Poly5s) idx.1.1.2).trans
            (by simp [MvPolynomial.totalDegree_X])
        have hd2 : (MvPolynomial.X i_dep.castSucc ^ idx.1.2 : Poly5s).totalDegree ≤ idx.1.2 :=
          (MvPolynomial.totalDegree_pow (MvPolynomial.X i_dep.castSucc : Poly5s) idx.1.2).trans
            (by simp [MvPolynomial.totalDegree_X])
        have hdt := (MvPolynomial.totalDegree_mul _ _).trans
          (add_le_add ((MvPolynomial.totalDegree_mul _ _).trans (add_le_add hd0 hd1)) hd2)
        exact hdt.trans (by omega)
      have hli : LinearIndependent BaseField vec := by
        rw [Fintype.linearIndependent_iff]
        intro g hg idx0
        have hgK : ∑ idx : S_N, (algebraMap BaseField K_A (g idx)) *
            (x₀ ^ idx.1.1.1 * x₁ ^ idx.1.1.2 * xd ^ idx.1.2) = 0 := by
          have hmap := congrArg (algebraMap Q K_A) hg
          rw [map_zero, map_sum] at hmap
          rw [← hmap]
          refine Finset.sum_congr rfl fun idx _ => ?_
          change algebraMap BaseField K_A (g idx) * _ = (IsScalarTower.toAlgHom BaseField Q K_A) (g idx • vec idx)
          rw [map_smul, Algebra.smul_def]
          congr 1
          change _ = κ _
          simp only [map_mul, map_pow, x₀, x₁, xd]
        let qc : ℕ → K_A := fun c =>
          ∑ ab ∈ degLT2 (N - d + 2),
            (if hc : c < d then
              if hab : ab ∈ degLT2 (N - d + 2) then
                algebraMap BaseField K_A (g ⟨(ab, c), Finset.mem_product.mpr ⟨hab, Finset.mem_range.mpr hc⟩⟩) *
                  (x₀ ^ ab.1 * x₁ ^ ab.2)
              else 0
            else 0)
        have hqc_E0 : ∀ c : ℕ, qc c ∈ E0 := fun c =>
          Subalgebra.sum_mem E0.toSubalgebra fun ab _ => by
            split_ifs
            · exact E0.mul_mem (E0.algebraMap_mem _)
                (E0.mul_mem (Subalgebra.pow_mem E0.toSubalgebra (IntermediateField.subset_adjoin BaseField _ (Or.inl rfl)) ab.1)
                  (Subalgebra.pow_mem E0.toSubalgebra (IntermediateField.subset_adjoin BaseField _ (Or.inr rfl)) ab.2))
            · exact E0.zero_mem
        let polyQ : Polynomial E0 :=
          ∑ c ∈ Finset.range d, Polynomial.monomial c (⟨qc c, hqc_E0 c⟩ : E0)
        have hpolyQ_ev : Polynomial.aeval xd polyQ = 0 := by
          dsimp only [polyQ]
          rw [map_sum]
          have hsum_eq : ∑ c ∈ Finset.range d, Polynomial.aeval xd (Polynomial.monomial c (⟨qc c, hqc_E0 c⟩ : E0)) =
              ∑ idx : S_N, (algebraMap BaseField K_A (g idx)) *
                (x₀ ^ idx.1.1.1 * x₁ ^ idx.1.1.2 * xd ^ idx.1.2) := by
            simp_rw [Polynomial.aeval_monomial]
            change ∑ c ∈ Finset.range d, qc c * xd ^ c = _
            have h1 : ∀ c ∈ Finset.range d, qc c * xd ^ c =
                ∑ ab ∈ degLT2 (N - d + 2),
                  (if h : (ab, c) ∈ S_N then algebraMap BaseField K_A (g ⟨(ab, c), h⟩) * (x₀ ^ ab.1 * x₁ ^ ab.2 * xd ^ c) else 0) :=
              fun c hc => by
                dsimp only [qc]; rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun ab hab => ?_
                have hc' : c < d := Finset.mem_range.mp hc
                rw [dite_eq_left hc', dite_eq_left hab, dite_eq_left (Finset.mem_product.mpr ⟨hab, hc⟩)]
                ring
            rw [Finset.sum_congr rfl h1, Finset.sum_comm, ← Finset.sum_product']
            rw [← Finset.sum_attach (s := S_N)]
            refine Finset.sum_congr rfl fun idx _ => ?_
            rw [dite_eq_left idx.2]
          rw [hsum_eq, hgK]
        have hpolyQ_zero : polyQ = 0 := by
          by_contra hne
          have hdeg_lt : polyQ.natDegree < d := by
            rw [Polynomial.natDegree_lt_iff_degree_lt hne]
            refine (Polynomial.degree_sum_le _ _).trans_lt ?_
            exact (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun c hc =>
              (Polynomial.degree_monomial_le _ _).trans_lt (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hc))
          have hdvd := minpoly.dvd E0 xd hpolyQ_ev
          have hle : d ≤ polyQ.natDegree := Polynomial.natDegree_le_of_dvd hdvd hne
          omega
        have hqc0 : qc idx0.1.2 = 0 := by
          have hc := congrArg (fun r : Polynomial E0 => (r.coeff idx0.1.2 : K_A)) hpolyQ_zero
          rw [Polynomial.coeff_zero, ZeroMemClass.coe_zero] at hc
          have hcoeff_sum : (polyQ.coeff idx0.1.2 : K_A) = qc idx0.1.2 := by
            dsimp only [polyQ]
            rw [← Polynomial.lcoeff_apply, map_sum]
            have hmem : idx0.1.2 ∈ Finset.range d := (Finset.mem_product.mp idx0.2).2
            rw [Finset.sum_eq_single idx0.1.2]
            · simp [Polynomial.coeff_monomial]
            · intro c _ hne; simp [Polynomial.coeff_monomial, hne]
            · intro hnot; exact absurd hmem hnot
          rwa [hcoeff_sum] at hc
        let F2 : MvPolynomial (Fin 2) BaseField :=
          ∑ ab ∈ (degLT2 (N - d + 2)).attach,
            MvPolynomial.monomial (Finsupp.single 0 ab.1.1 + Finsupp.single 1 ab.1.2)
              (g ⟨(ab.1, idx0.1.2), Finset.mem_product.mpr ⟨ab.2, (Finset.mem_product.mp idx0.2).2⟩⟩)
        have hF2_ev : MvPolynomial.aeval ![x₀, x₁] F2 = 0 := by
          dsimp only [F2]; rw [map_sum]
          have hsum2 : ∑ ab ∈ (degLT2 (N - d + 2)).attach,
              MvPolynomial.aeval ![x₀, x₁] (MvPolynomial.monomial (Finsupp.single 0 ab.1.1 + Finsupp.single 1 ab.1.2)
                (g ⟨(ab.1, idx0.1.2), Finset.mem_product.mpr ⟨ab.2, (Finset.mem_product.mp idx0.2).2⟩⟩)) =
              qc idx0.1.2 := by
            dsimp only [qc]
            rw [← Finset.sum_attach (s := degLT2 (N - d + 2))]
            refine Finset.sum_congr rfl fun ab _ => ?_
            have hc' : idx0.1.2 < d := Finset.mem_range.mp (Finset.mem_product.mp idx0.2).2
            rw [dite_eq_left hc', dite_eq_left ab.2, MvPolynomial.aeval_monomial,
              Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
            simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, ↓reduceIte,
              zero_ne_one, one_ne_zero, add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [hsum2, hqc0]
        have hF2_zero : F2 = 0 :=
          (algebraicIndependent_iff_injective_aeval.mp htb.1) (hF2_ev.trans (map_zero _).symm)
        have hc0 := congrArg (fun r : MvPolynomial (Fin 2) BaseField =>
          r.coeff (Finsupp.single 0 idx0.1.1.1 + Finsupp.single 1 idx0.1.1.2)) hF2_zero
        rw [AddMonoidAlgebra.coeff_zero] at hc0
        dsimp only [F2] at hc0
        rw [MvPolynomial.coeff_sum, Finset.sum_eq_single (⟨idx0.1.1, (Finset.mem_product.mp idx0.2).1⟩ : degLT2 (N - d + 2))] at hc0
        · simpa [MvPolynomial.coeff_monomial] using hc0
        · intro ab _ hne
          rw [MvPolynomial.coeff_monomial, ite_eq_right]
          intro heq; apply hne; apply Subtype.ext; apply Prod.ext
          · have h0 := DFunLike.congr_fun heq 0; simpa using h0
          · have h1 := DFunLike.congr_fun heq 1; simpa using h1
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      have hspan_le : Submodule.span BaseField (Set.range vec) ≤ MvPolynomial.quotientDegreeLE A N := by
        rw [Submodule.span_le]; rintro _ ⟨idx, rfl⟩; exact hmem_deg idx
      have hcard : S_N.card = d * ((N - d + 2) * (N - d + 3) / 2) := by
        rw [Finset.card_product, card_degLT2, Finset.card_range, mul_comm]
      have hfin_le := Submodule.finrank_mono hspan_le
      rw [finrank_span_eq_card hli, Fintype.card_coe, hcard] at hfin_le
      exact hfin_le
    by_contra hgt; push Not at hgt
    let H := MvPolynomial.affineHilbertPolynomial A
    have hHdim : H.natDegree = 2 := hdim
    have hdeg_eq : MvPolynomial.affineDegree A = 2 * H.coeff 2 := by
      unfold MvPolynomial.affineDegree
      change ((H.natDegree.factorial : ℚ) * H.leadingCoeff) = 2 * H.coeff 2
      rw [hHdim, Polynomial.leadingCoeff, hHdim]; norm_num
    let ε : ℚ := (d : ℚ) / 2 - H.coeff 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    have hH_eval : ∀ x : ℚ, H.eval x = H.coeff 0 + H.coeff 1 * x + H.coeff 2 * x ^ 2 := fun x => by
      rw [Polynomial.eval_eq_sum_range' (show H.natDegree < 3 by omega)]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
        mul_one, pow_one]
    let B : ℚ := |H.coeff 0| + |H.coeff 1| + (d : ℚ) ^ 3 + 10 * (d : ℚ) ^ 2 + 10 * (d : ℚ) + 1
    have hB_pos : 0 < B := by dsimp only [B]; positivity
    let N : ℕ := max (max N0 d) (Nat.ceil (B / ε) + 2)
    have hNd : d ≤ N := le_trans (le_max_right N0 d) (le_max_left _ _)
    have hN0_le : N0 ≤ N := le_trans (le_max_left N0 d) (le_max_left _ _)
    have hN_ge_B : B / ε + 2 ≤ (N : ℚ) := by
      have h1 : Nat.ceil (B / ε) + 2 ≤ N := le_max_right _ _
      have h2 : B / ε ≤ (Nat.ceil (B / ε) : ℚ) := Nat.le_ceil _
      have h3 : ((Nat.ceil (B / ε) + 2 : ℕ) : ℚ) ≤ (N : ℚ) := by exact_mod_cast h1
      push_cast at h3; linarith
    have hle_q : (d : ℚ) * (((N - d + 2) * (N - d + 3) / 2 : ℕ) : ℚ) ≤ H.eval (N : ℚ) := by
      change _ ≤ (MvPolynomial.affineHilbertPolynomial A).eval (N : ℚ)
      rw [hN0 N hN0_le]
      exact_mod_cast hH_le N hNd
    have heven : 2 * ((N - d + 2) * (N - d + 3) / 2) = (N - d + 2) * (N - d + 3) := by
      obtain ⟨k, hk⟩ := Nat.even_mul_succ_self (N - d + 2)
      have : (N - d + 2) * (N - d + 2 + 1) = (N - d + 2) * (N - d + 3) := rfl
      omega
    have hdiv_q : (((N - d + 2) * (N - d + 3) / 2 : ℕ) : ℚ) =
        (((N : ℚ) - (d : ℚ) + 2) * ((N : ℚ) - (d : ℚ) + 3)) / 2 := by
      have hcast : (2 : ℚ) * (((N - d + 2) * (N - d + 3) / 2 : ℕ) : ℚ) =
          (((N - d + 2 : ℕ) : ℚ) * ((N - d + 3 : ℕ) : ℚ)) := by exact_mod_cast heven
      have hsub : ((N - d + 2 : ℕ) : ℚ) = (N : ℚ) - (d : ℚ) + 2 := by
        rw [Nat.cast_add, Nat.cast_sub hNd]; norm_num
      have hsub3 : ((N - d + 3 : ℕ) : ℚ) = (N : ℚ) - (d : ℚ) + 3 := by
        rw [Nat.cast_add, Nat.cast_sub hNd]; norm_num
      rw [hsub, hsub3] at hcast; linarith
    rw [hdiv_q, hH_eval] at hle_q
    have hN_ge1 : (1 : ℚ) ≤ (N : ℚ) := by
      have : 0 ≤ B / ε := div_nonneg hB_pos.le hε.le; linarith
    have hεN : B ≤ ε * (N : ℚ) := by
      have h1 : B ≤ (N : ℚ) * ε := (div_le_iff₀ hε).mp (by linarith : B / ε ≤ (N : ℚ))
      linarith
    have hεN2 : B * (N : ℚ) ≤ ε * (N : ℚ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hεN (by linarith : (0 : ℚ) ≤ (N : ℚ))
      linarith
    have hc0 : H.coeff 0 ≤ |H.coeff 0| * (N : ℚ) := by
      have h1 : H.coeff 0 ≤ |H.coeff 0| := le_abs_self _
      have h2 : |H.coeff 0| ≤ |H.coeff 0| * (N : ℚ) := le_mul_of_one_le_right (abs_nonneg _) hN_ge1
      linarith
    have hc1 : H.coeff 1 * (N : ℚ) ≤ |H.coeff 1| * (N : ℚ) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    have hd_nn : (0 : ℚ) ≤ (d : ℚ) := Nat.cast_nonneg d
    have hquad_id : (d : ℚ) * (((N : ℚ) - (d : ℚ) + 2) * ((N : ℚ) - (d : ℚ) + 3)) / 2 -
        (H.coeff 0 + H.coeff 1 * (N : ℚ) + H.coeff 2 * (N : ℚ) ^ 2) =
        ε * (N : ℚ) ^ 2 - (H.coeff 1 + (d : ℚ) ^ 2 - 5 / 2 * (d : ℚ)) * (N : ℚ) -
        (H.coeff 0 - (d : ℚ) * ((d : ℚ) - 2) * ((d : ℚ) - 3) / 2) := by
      dsimp only [ε]; ring
    have h1 : (d : ℚ) ^ 2 * (N : ℚ) ≤ (10 * (d : ℚ) ^ 2) * (N : ℚ) := by nlinarith
    have h2 : (d : ℚ) * ((d : ℚ) - 2) * ((d : ℚ) - 3) / 2 ≤ ((d : ℚ) ^ 3 + 10 * (d : ℚ)) * (N : ℚ) := by
      have hle_d : (d : ℚ) * ((d : ℚ) - 2) * ((d : ℚ) - 3) / 2 ≤ (d : ℚ) ^ 3 + 10 * (d : ℚ) := by
        have hsq : 0 ≤ (d : ℚ) ^ 2 := sq_nonneg _
        nlinarith
      exact hle_d.trans (le_mul_of_one_le_right (by positivity) hN_ge1)
    have hcontra : 0 < ε * (N : ℚ) ^ 2 - (H.coeff 1 + (d : ℚ) ^ 2 - 5 / 2 * (d : ℚ)) * (N : ℚ) -
        (H.coeff 0 - (d : ℚ) * ((d : ℚ) - 2) * ((d : ℚ) - 3) / 2) := by
      dsimp only [B] at hεN2
      nlinarith
    linarith
  have hd_lt_p : d < p7000 := by
    have hq : (d : ℚ) < (p7000 : ℚ) := hd_le_deg.trans_lt hdeg
    exact_mod_cast hq
  have hcoeff_frac : ∀ k : ℕ, ∃ a b : Poly5s, a ∈ Sub01 ∧ b ∈ Sub01 ∧ b ∉ A ∧
      ((P.coeff k : E0) : K_A) = κ a / κ b := fun k => hE0_le_Frac (P.coeff k).2
  choose num den hnum hden hden_not hfrac using hcoeff_frac
  let D : Poly5s := ∏ k ∈ Finset.range (d + 1), den k
  have hD_notA : D ∉ A := by
    intro hDA
    have hprod_in : ∀ s : Finset ℕ, (∏ k ∈ s, den k) ∈ A → ∃ k ∈ s, den k ∈ A := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro h1; simp only [Finset.prod_empty] at h1
        exact (hAp.ne_top (Ideal.eq_top_of_isUnit_mem A h1 isUnit_one)).elim
      | insert a s ha ih =>
        intro h1; rw [Finset.prod_insert ha] at h1
        rcases hAp.mem_or_mem h1 with h | h
        · exact ⟨a, Finset.mem_insert_self _ _, h⟩
        · obtain ⟨k, hk, hkA⟩ := ih h; exact ⟨k, Finset.mem_insert_of_mem hk, hkA⟩
    obtain ⟨k, _, hkA⟩ := hprod_in (Finset.range (d + 1)) hDA
    exact hden_not k hkA
  let c : ℕ → Poly5s := fun k => num k * ∏ j ∈ (Finset.range (d + 1)).erase k, den j
  have hc_Sub01 : ∀ k : ℕ, c k ∈ Sub01 := fun k =>
    Sub01.mul_mem (hnum k) (Subalgebra.prod_mem Sub01 fun j _ => hden j)
  have hκc : ∀ k ∈ Finset.range (d + 1), κ (c k) = κ D * ((P.coeff k : E0) : K_A) := fun k hk => by
    have hD_split : D = den k * ∏ j ∈ (Finset.range (d + 1)).erase k, den j :=
      (Finset.mul_prod_erase (Finset.range (d + 1)) den hk).symm
    have hdenk : κ (den k) ≠ 0 := mt (hκ_zero _).mp (hden_not k)
    rw [hfrac k]
    dsimp only [c]; rw [map_mul, hD_split, map_mul]
    field_simp [hdenk]
  let F : Poly5s := ∑ k ∈ Finset.range (d + 1), c k * MvPolynomial.X i_dep.castSucc ^ k
  have hF_mem : F ∈ A := by
    rw [← hκ_zero]
    dsimp only [F]; rw [map_sum]
    have hterm : ∀ k ∈ Finset.range (d + 1),
        κ (c k * MvPolynomial.X i_dep.castSucc ^ k) = κ D * (((P.coeff k : E0) : K_A) * xd ^ k) := fun k hk => by
      rw [map_mul, map_pow, hκc k hk]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hev : ∑ k ∈ Finset.range (d + 1), ((P.coeff k : E0) : K_A) * xd ^ k = Polynomial.aeval xd P := by
      rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self d)]
      exact Finset.sum_congr rfl fun k _ => by simp [Algebra.smul_def]
    rw [hev, minpoly.aeval E0 xd, mul_zero]
  have hF_pderiv_other : MvPolynomial.pderiv i_other.castSucc F = 0 := by
    have hpow : ∀ m : ℕ, MvPolynomial.pderiv i_other.castSucc (MvPolynomial.X i_dep.castSucc ^ m : Poly5s) = 0 := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, MvPolynomial.pderiv_mul, ih, zero_mul, zero_add,
          MvPolynomial.pderiv_X_of_ne (fun h => hod (Fin.castSucc_inj.mp h.symm)), mul_zero]
    dsimp only [F]; rw [map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [MvPolynomial.pderiv_mul, hSub01_pderiv i_other ho0 ho1 (c k) (hc_Sub01 k), zero_mul, zero_add, hpow, mul_zero]
  have hF_pderiv_dep : MvPolynomial.pderiv i_dep.castSucc F ∉ A := by
    rw [← hκ_zero]
    have hpd_pow : ∀ k : ℕ, MvPolynomial.pderiv i_dep.castSucc (MvPolynomial.X i_dep.castSucc ^ k : Poly5s) =
        (k : Poly5s) * MvPolynomial.X i_dep.castSucc ^ (k - 1) := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, mul_one, ih]
        cases k with
        | zero => simp
        | succ m =>
          simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
          rw [pow_succ]; ring
    have hpd_F : MvPolynomial.pderiv i_dep.castSucc F =
        ∑ k ∈ Finset.range (d + 1), c k * ((k : Poly5s) * MvPolynomial.X i_dep.castSucc ^ (k - 1)) := by
      dsimp only [F]; rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [MvPolynomial.pderiv_mul, hSub01_pderiv i_dep hd0 hd1 (c k) (hc_Sub01 k), zero_mul, zero_add, hpd_pow]
    rw [hpd_F, map_sum]
    have hterm : ∀ k ∈ Finset.range (d + 1),
        κ (c k * ((k : Poly5s) * MvPolynomial.X i_dep.castSucc ^ (k - 1))) =
          κ D * (((P.coeff k : E0) : K_A) * (k : K_A) * xd ^ (k - 1)) := fun k hk => by
      rw [map_mul, hκc k hk, map_mul, map_natCast, map_pow]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hPderiv_lt : P.derivative.natDegree < d := by
      have := Polynomial.natDegree_derivative_le (p := P)
      change P.derivative.natDegree ≤ d - 1 at this
      omega
    have hderiv_ev : ∑ k ∈ Finset.range (d + 1), ((P.coeff k : E0) : K_A) * (k : K_A) * xd ^ (k - 1) =
        Polynomial.aeval xd P.derivative := by
      rw [Polynomial.aeval_eq_sum_range' hPderiv_lt, Finset.sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.coeff_derivative, Algebra.smul_def]
      change ((P.coeff (k + 1) : E0) : K_A) * ((k + 1 : ℕ) : K_A) * xd ^ k =
        (((P.coeff (k + 1) * ((k : E0) + 1) : E0) : K_A)) * xd ^ k
      push_cast; ring
    rw [hderiv_ev]
    have hD_ne : κ D ≠ 0 := mt (hκ_zero _).mp hD_notA
    have hcharB : CharP BaseField p7000 := by
      have hK : CharP K p7000 := by unfold p7000; infer_instance
      have hL : CharP L p7000 := charP_of_injective_algebraMap (algebraMap K L).injective p7000
      exact charP_of_injective_algebraMap (IsFractionRing.injective (Polynomial L) BaseField) p7000
    have hcharE0 : CharP E0 p7000 := charP_of_injective_algebraMap (algebraMap BaseField E0).injective p7000
    have hd_ne_E0 : (d : E0) ≠ 0 := by
      intro h0
      have hdvd := (CharP.cast_eq_zero_iff E0 p7000 d).mp h0
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    have hPderiv_ne : P.derivative ≠ 0 := by
      intro h0
      have hc := congrArg (fun r : Polynomial E0 => r.coeff (d - 1)) h0
      rw [Polynomial.coeff_derivative, Polynomial.coeff_zero, Nat.sub_add_cancel hd_pos,
        show P.coeff d = 1 from (minpoly.monic hxd_int).leadingCoeff, one_mul] at hc
      have hc' : (d : E0) = 0 := by
        rw [← Nat.sub_add_cancel hd_pos, Nat.cast_add, Nat.cast_one]
        exact hc
      exact hd_ne_E0 hc'
    have hPderiv_ev_ne : Polynomial.aeval xd P.derivative ≠ 0 := by
      intro h0
      have hdvd := minpoly.dvd E0 xd h0
      have hle : d ≤ P.derivative.natDegree := Polynomial.natDegree_le_of_dvd hdvd hPderiv_ne
      omega
    exact mul_ne_zero hD_ne hPderiv_ev_ne
  exact ⟨F, hF_mem, hF_pderiv_dep, hF_pderiv_other⟩

theorem lengthAt5_ge_mul_of_level {A : Ideal Poly5s} (hAp : A.IsPrime)
    (hG : G5 ∈ A) (hdim : (MvPolynomial.affineHilbertPolynomial A).natDegree = 2)
    (hdeg : MvPolynomial.affineDegree A < (p7000 : ℚ))
    {f g : Poly5s} {a b : ℕ}
    (hf : level5 A f a) (hg : level5 A g b) (hab : a + b < p7000) :
    ((a * b : ℕ) : ℕ∞) ≤ LengthAt5 (Ideal.span {f, g, G5}) A hAp := by
  classical
  by_cases ha0 : a = 0
  · subst ha0; simp
  by_cases hb0 : b = 0
  · subst hb0; simp
  let n := a + b
  have hn_pos : 1 ≤ n := by omega
  obtain ⟨i₀, i₁, i₂, i₃, h01, h23, h20, h21, h30, h31, htb⟩ :=
    exists_two_algIndep_coords4_of_G5 hAp hG hdim
  obtain ⟨F₂, hF2A, hF2_d2, hF2_d3⟩ := exists_minpoly_in_A_not_pderiv hAp hdim hdeg
    (ne_of_lt h01) h20 h21 h30 h31 (ne_of_gt h23) htb
  obtain ⟨F₃, hF3A, hF3_d3, hF3_d2⟩ := exists_minpoly_in_A_not_pderiv hAp hdim hdeg
    (ne_of_lt h01) h30 h31 h20 h21 (ne_of_lt h23) htb
  let Q := Poly5s ⧸ A
  have : IsDomain Q := Ideal.Quotient.isDomain A
  let K_A := FractionRing Q
  let κ : Poly5s →+* K_A := (algebraMap Q K_A).comp (Ideal.Quotient.mk A)
  have hκ_zero : ∀ p : Poly5s, κ p = 0 ↔ p ∈ A := fun p => by
    change algebraMap Q K_A (Ideal.Quotient.mk A p) = 0 ↔ p ∈ A
    rw [map_eq_zero_iff _ (IsFractionRing.injective Q K_A), Ideal.Quotient.eq_zero_iff_mem]
  have hcharB : CharP BaseField p7000 := by
    have hK : CharP K p7000 := by unfold p7000; infer_instance
    have hL : CharP L p7000 := charP_of_injective_algebraMap (algebraMap K L).injective p7000
    exact charP_of_injective_algebraMap (IsFractionRing.injective (Polynomial L) BaseField) p7000
  have hcharKA : CharP K_A p7000 := charP_of_injective_algebraMap (algebraMap BaseField K_A).injective p7000
  -- Construct the exact 2-variable Taylor polynomial ring hom `ψ0 : Poly5s →+* MvPolynomial (Fin 2) K_A`!
  let val : Fin 5 → MvPolynomial (Fin 2) K_A := fun k =>
    if k = i₂.castSucc then MvPolynomial.C (κ (MvPolynomial.X k)) + MvPolynomial.X 0
    else if k = i₃.castSucc then MvPolynomial.C (κ (MvPolynomial.X k)) + MvPolynomial.X 1
    else MvPolynomial.C (κ (MvPolynomial.X k))
  let ψ0 : Poly5s →+* MvPolynomial (Fin 2) K_A :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap BaseField K_A)) val
  have hψ0_coeff0 : ∀ p : Poly5s, (ψ0 p).coeff 0 = κ p := fun p => by
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [show ψ0 (MvPolynomial.C c) = MvPolynomial.C (algebraMap BaseField K_A c) from MvPolynomial.eval₂Hom_C _ _ _,
        MvPolynomial.coeff_C, ite_eq_left rfl]; rfl
    | add p q hp hq => rw [map_add, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
    | mul_X p k hp =>
      rw [map_mul, map_mul]
      have hval_c0 : (ψ0 (MvPolynomial.X k)).coeff 0 = κ (MvPolynomial.X k) := by
        simp only [ψ0, MvPolynomial.eval₂Hom_X', val]
        split_ifs <;> simp [MvPolynomial.coeff_X]
      have hmul0 : (ψ0 p * ψ0 (MvPolynomial.X k)).coeff 0 = (ψ0 p).coeff 0 * (ψ0 (MvPolynomial.X k)).coeff 0 := by
        rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (0, 0)]
        · intro x hx hne
          rw [Finset.mem_antidiagonal] at hx
          exfalso; apply hne; apply Prod.ext <;>
            (ext u; have := DFunLike.congr_fun hx u;
              simp only [Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply] at this ⊢; omega)
        · intro hnot; exact absurd (by simp : ((0, 0) : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ)) ∈ Finset.antidiagonal 0) hnot
      rw [hmul0, hp, hval_c0]
  have hψ0_pderiv0 : ∀ p : Poly5s, MvPolynomial.pderiv 0 (ψ0 p) = ψ0 (MvPolynomial.pderiv i₂.castSucc p) := fun p => by
    induction p using MvPolynomial.induction_on with
    | C c => simp [ψ0]
    | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
    | mul_X p k hp =>
      rw [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hp]
      congr 1; congr 1
      simp only [ψ0, MvPolynomial.eval₂Hom_X', val]
      by_cases hk2 : k = i₂.castSucc
      · subst hk2; rw [ite_eq_left rfl, map_add, MvPolynomial.pderiv_C, zero_add,
          MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_self, map_one]
      · rw [ite_eq_right hk2, MvPolynomial.pderiv_X_of_ne hk2, map_zero]
        split_ifs
        · rw [map_add, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X_of_ne (by decide), add_zero]
        · rw [MvPolynomial.pderiv_C]
  have hψ0_pderiv1 : ∀ p : Poly5s, MvPolynomial.pderiv 1 (ψ0 p) = ψ0 (MvPolynomial.pderiv i₃.castSucc p) := fun p => by
    induction p using MvPolynomial.induction_on with
    | C c => simp [ψ0]
    | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
    | mul_X p k hp =>
      rw [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hp]
      congr 1; congr 1
      simp only [ψ0, MvPolynomial.eval₂Hom_X', val]
      by_cases hk3 : k = i₃.castSucc
      · subst hk3
        have hne23 : i₃.castSucc ≠ i₂.castSucc := fun h => (ne_of_gt h23) (Fin.castSucc_inj.mp h)
        rw [ite_eq_right hne23, ite_eq_left rfl, map_add, MvPolynomial.pderiv_C, zero_add,
          MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_self, map_one]
      · rw [MvPolynomial.pderiv_X_of_ne hk3, map_zero]
        split_ifs
        · rw [map_add, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X_of_ne (by decide), add_zero]
        · rw [MvPolynomial.pderiv_C]
  have hψ0_taylor : ∀ (p : Poly5s) (r s : ℕ),
      ((r.factorial * s.factorial : ℕ) : K_A) * (ψ0 p).coeff (Finsupp.single 0 r + Finsupp.single 1 s) =
        κ ((MvPolynomial.pderiv i₂.castSucc)^[r] ((MvPolynomial.pderiv i₃.castSucc)^[s] p)) := by
    intro p r s
    rw [← pderiv_iter_coeff_zero2]
    have hit0 : ∀ k (q : Poly5s), (MvPolynomial.pderiv 0)^[k] (ψ0 q) = ψ0 ((MvPolynomial.pderiv i₂.castSucc)^[k] q) := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih => intro q; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hψ0_pderiv0]
    have hit1 : ∀ k (q : Poly5s), (MvPolynomial.pderiv 1)^[k] (ψ0 q) = ψ0 ((MvPolynomial.pderiv i₃.castSucc)^[k] q) := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih => intro q; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hψ0_pderiv1]
    rw [hit1, hit0, hψ0_coeff0]
  -- Lift `ψ := mk_n ∘ ψ0 : Poly5s →+* Taylor2 K_A n` to `Φ : Localization.AtPrime A →+* Taylor2 K_A n`!
  let : A.IsPrime := hAp
  let O := Localization.AtPrime A
  let mkN : MvPolynomial (Fin 2) K_A →+* Taylor2 K_A n := Ideal.Quotient.mk (idealDegGE2 K_A n)
  let ψ : Poly5s →+* Taylor2 K_A n := mkN.comp ψ0
  have hψ_unit : ∀ s : A.primeCompl, IsUnit (ψ s.1) := fun s =>
    taylor2_isUnit_of_coeff_zero_ne_zero (by rw [hψ0_coeff0]; exact mt (hκ_zero _).mp s.2)
  let Φ : O →+* Taylor2 K_A n := IsLocalization.lift hψ_unit
  have hΦ_alg : ∀ p : Poly5s, Φ (algebraMap Poly5s O p) = ψ p := fun p => IsLocalization.lift_eq hψ_unit p
  -- Prove `Φ` is SURJECTIVE by reverse induction on `k` from `0` to `n` (`idealDegGE2 K_A (n - k) ⊆ Im Φ`)!
  have hΦ_surj : Function.Surjective Φ := by
    have hcoeff_hit : ∀ c : K_A, ∃ o : O, ∃ r ∈ idealDegGE2 K_A 1, Φ o = mkN (MvPolynomial.C c + r) := by
      intro c
      refine Localization.induction_on c fun ⟨aQ, bQ⟩ => ?_
      obtain ⟨pa, rfl⟩ := Ideal.Quotient.mk_surjective aQ
      obtain ⟨pb, hpb⟩ := Ideal.Quotient.mk_surjective bQ.1
      have hpb_notA : pb ∉ A := fun h =>
        mem_nonZeroDivisors_iff_ne_zero.mp bQ.2 (by rw [← hpb]; exact Ideal.Quotient.eq_zero_iff_mem.mpr h)
      let o : O := IsLocalization.mk' O pa (⟨pb, hpb_notA⟩ : A.primeCompl)
      have hΦo_mul : Φ o * ψ pb = ψ pa := by
        rw [← hΦ_alg, ← hΦ_alg, ← map_mul, mul_comm, IsLocalization.mk'_spec' O pa (⟨pb, hpb_notA⟩ : A.primeCompl)]
      have hval_c : Localization.mk (Ideal.Quotient.mk A pa) bQ = κ pa / κ pb := by
        rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one]
        change _ = algebraMap Q K_A (Ideal.Quotient.mk A pa) / algebraMap Q K_A (Ideal.Quotient.mk A pb)
        rw [div_eq_mul_inv]; congr 1
        have hne : algebraMap Q K_A (Ideal.Quotient.mk A pb) ≠ 0 := mt (hκ_zero _).mp hpb_notA
        apply mul_left_cancel₀ hne
        rw [mul_inv_cancel₀ hne, ← map_one (algebraMap Q K_A), hpb]
        exact IsLocalization.mk'_spec' K_A (1 : Q) bQ
      obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (Φ o)
      have hq0 : q.coeff 0 = Localization.mk (Ideal.Quotient.mk A pa) bQ := by
        rw [hval_c]
        have heq_mk : mkN (q * ψ0 pb) = mkN (ψ0 pa) := by
          change mkN q * ψ pb = ψ pa; rw [hq, hΦo_mul]
        have hdiff_in : q * ψ0 pb - ψ0 pa ∈ idealDegGE2 K_A n := Ideal.Quotient.eq.mp heq_mk
        have h0 : (q * ψ0 pb - ψ0 pa).coeff 0 = 0 := by
          by_contra hne
          have := hdiff_in 0 (MvPolynomial.mem_support_iff.mpr hne)
          simp at this; omega
        have hmul0 : (q * ψ0 pb).coeff 0 = q.coeff 0 * (ψ0 pb).coeff 0 := by
          rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (0, 0)]
          · intro x hx hne
            rw [Finset.mem_antidiagonal] at hx
            exfalso; apply hne; apply Prod.ext <;>
              (ext u; have := DFunLike.congr_fun hx u;
                simp only [Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply] at this ⊢; omega)
          · intro hnot; exact absurd (by simp : ((0, 0) : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ)) ∈ Finset.antidiagonal 0) hnot
        rw [MvPolynomial.coeff_sub, hmul0, hψ0_coeff0, hψ0_coeff0, sub_eq_zero] at h0
        have hpb0 : κ pb ≠ 0 := mt (hκ_zero _).mp hpb_notA
        exact (eq_div_iff hpb0).mpr h0
      refine ⟨o, q - MvPolynomial.C (q.coeff 0), ?_, ?_⟩
      · intro e he
        by_contra hlt
        have he0 : e = 0 := by
          ext i; fin_cases i
          · change e 0 = 0; omega
          · change e 1 = 0; omega
        subst he0
        exact MvPolynomial.mem_support_iff.mp he (by simp [MvPolynomial.coeff_C])
      · rw [hq0, ← hq]; congr 1; ring
    have hF2_form : ψ0 F₂ - MvPolynomial.C (κ (MvPolynomial.pderiv i₂.castSucc F₂)) * MvPolynomial.X 0 ∈ idealDegGE2 K_A 2 := by
      intro e he
      by_contra hlt
      have h012 : (e 0 = 0 ∧ e 1 = 0) ∨ (e 0 = 1 ∧ e 1 = 0) ∨ (e 0 = 0 ∧ e 1 = 1) := by omega
      have hc0 : (ψ0 F₂ - MvPolynomial.C (κ (MvPolynomial.pderiv i₂.castSucc F₂)) * MvPolynomial.X 0).coeff e = 0 := by
        rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
        rcases h012 with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
        · have he0 : e = 0 := by ext i; fin_cases i <;> assumption
          subst he0
          rw [ite_eq_right (Finsupp.single_ne_zero.mpr one_ne_zero), mul_zero, sub_zero,
            hψ0_coeff0, (hκ_zero _).mpr hF2A]
        · have he1 : e = Finsupp.single 0 1 := by ext i; fin_cases i <;> simp [h0, h1]
          subst he1
          have ht := hψ0_taylor F₂ 1 0
          simp only [Nat.factorial_one, Nat.factorial_zero, mul_one, Nat.cast_one, one_mul,
            Finsupp.single_zero, add_zero, Function.iterate_zero_apply, Function.iterate_one] at ht
          rw [ite_eq_left rfl, mul_one, ht, sub_self]
        · have he1 : e = Finsupp.single 1 1 := by ext i; fin_cases i <;> simp [h0, h1]
          subst he1
          have hne : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := fun h => by
            have := DFunLike.congr_fun h 0; simp at this
          have ht := hψ0_taylor F₂ 0 1
          simp only [Nat.factorial_zero, Nat.factorial_one, mul_one, Nat.cast_one, one_mul,
            Finsupp.single_zero, zero_add, Function.iterate_zero_apply, Function.iterate_one] at ht
          rw [ite_eq_right hne, mul_zero, sub_zero, ht, hF2_d3, map_zero]
      exact MvPolynomial.mem_support_iff.mp he hc0
    have hF3_form : ψ0 F₃ - MvPolynomial.C (κ (MvPolynomial.pderiv i₃.castSucc F₃)) * MvPolynomial.X 1 ∈ idealDegGE2 K_A 2 := by
      intro e he
      by_contra hlt
      have h012 : (e 0 = 0 ∧ e 1 = 0) ∨ (e 0 = 1 ∧ e 1 = 0) ∨ (e 0 = 0 ∧ e 1 = 1) := by omega
      have hc0 : (ψ0 F₃ - MvPolynomial.C (κ (MvPolynomial.pderiv i₃.castSucc F₃)) * MvPolynomial.X 1).coeff e = 0 := by
        rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
        rcases h012 with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
        · have he0 : e = 0 := by ext i; fin_cases i <;> assumption
          subst he0
          rw [ite_eq_right (Finsupp.single_ne_zero.mpr one_ne_zero), mul_zero, sub_zero,
            hψ0_coeff0, (hκ_zero _).mpr hF3A]
        · have he1 : e = Finsupp.single 0 1 := by ext i; fin_cases i <;> simp [h0, h1]
          subst he1
          have hne : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 := fun h => by
            have := DFunLike.congr_fun h 1; simp at this
          have ht := hψ0_taylor F₃ 1 0
          simp only [Nat.factorial_one, Nat.factorial_zero, mul_one, Nat.cast_one, one_mul,
            Finsupp.single_zero, add_zero, Function.iterate_zero_apply, Function.iterate_one] at ht
          rw [ite_eq_right hne, mul_zero, sub_zero, ht, hF3_d2, map_zero]
        · have he1 : e = Finsupp.single 1 1 := by ext i; fin_cases i <;> simp [h0, h1]
          subst he1
          have ht := hψ0_taylor F₃ 0 1
          simp only [Nat.factorial_zero, Nat.factorial_one, mul_one, Nat.cast_one, one_mul,
            Finsupp.single_zero, zero_add, Function.iterate_zero_apply, Function.iterate_one] at ht
          rw [ite_eq_left rfl, mul_one, ht, sub_self]
      exact MvPolynomial.mem_support_iff.mp he hc0
    have hF2_deg1 : ψ0 F₂ ∈ idealDegGE2 K_A 1 := by
      have h1 : MvPolynomial.C (κ (MvPolynomial.pderiv i₂.castSucc F₂)) * MvPolynomial.X 0 ∈ idealDegGE2 K_A 1 := by
        exact Ideal.mul_mem_left _ _ (fun e he => by rw [MvPolynomial.support_X, Finset.mem_singleton] at he; subst he; simp)
      have h2 : idealDegGE2 K_A 2 ≤ idealDegGE2 K_A 1 := fun p hp e he => by have := hp e he; omega
      have := Ideal.add_mem _ (h2 hF2_form) h1; rwa [sub_add_cancel] at this
    have hF3_deg1 : ψ0 F₃ ∈ idealDegGE2 K_A 1 := by
      have h1 : MvPolynomial.C (κ (MvPolynomial.pderiv i₃.castSucc F₃)) * MvPolynomial.X 1 ∈ idealDegGE2 K_A 1 := by
        exact Ideal.mul_mem_left _ _ (fun e he => by rw [MvPolynomial.support_X, Finset.mem_singleton] at he; subst he; simp)
      have h2 : idealDegGE2 K_A 2 ≤ idealDegGE2 K_A 1 := fun p hp e he => by have := hp e he; omega
      have := Ideal.add_mem _ (h2 hF3_form) h1; rwa [sub_add_cancel] at this
    have hpow_diff : ∀ (u v : MvPolynomial (Fin 2) K_A), u ∈ idealDegGE2 K_A 1 → v ∈ idealDegGE2 K_A 1 →
        u - v ∈ idealDegGE2 K_A 2 → ∀ k : ℕ, u ^ k - v ^ k ∈ idealDegGE2 K_A (k + 1) := by
      intro u v hu hv hdiff k
      induction k with
      | zero => simp
      | succ k ih =>
        have hid : u ^ (k + 1) - v ^ (k + 1) = (u - v) * u ^ k + v * (u ^ k - v ^ k) := by ring
        rw [hid]
        have h1 : (u - v) * u ^ k ∈ idealDegGE2 K_A (2 + k) := mem_idealDegGE2_mul hdiff (pow_mem_idealDegGE2 hu k)
        have h2 : v * (u ^ k - v ^ k) ∈ idealDegGE2 K_A (1 + (k + 1)) := mem_idealDegGE2_mul hv ih
        have h1' : (u - v) * u ^ k ∈ idealDegGE2 K_A (k + 1 + 1) := fun e he => by have := h1 e he; omega
        have h2' : v * (u ^ k - v ^ k) ∈ idealDegGE2 K_A (k + 1 + 1) := fun e he => by have := h2 e he; omega
        exact Ideal.add_mem _ h1' h2'
    -- Reverse induction: `∀ k ≤ n, ∀ p ∈ idealDegGE2 K_A (n - k), ∃ o : O, Φ o = mkN p`.
    have hhit : ∀ k : ℕ, k ≤ n → ∀ p ∈ idealDegGE2 K_A (n - k), ∃ o : O, Φ o = mkN p := by
      intro k
      induction k with
      | zero =>
        intro _ p hp
        exact ⟨0, by rw [map_zero, (Ideal.Quotient.eq_zero_iff_mem).mpr (by simpa using hp)]⟩
      | succ k ih =>
        intro hk p hp
        let m := n - (k + 1)
        have hm1 : m + 1 = n - k := by omega
        -- Write `p = p_m + p_hi` where `p_m` has homogeneous degree `m` and `p_hi ∈ idealDegGE2 K_A (m + 1)`.
        have hmon_hit : ∀ (r s : ℕ) (c : K_A), r + s = m →
            ∃ o : O, Φ o = mkN (MvPolynomial.monomial (Finsupp.single 0 r + Finsupp.single 1 s) c) := by
          intro r s c hrs
          let u2 := κ (MvPolynomial.pderiv i₂.castSucc F₂)
          let u3 := κ (MvPolynomial.pderiv i₃.castSucc F₃)
          have hu2 : u2 ≠ 0 := mt (hκ_zero _).mp hF2_d2
          have hu3 : u3 ≠ 0 := mt (hκ_zero _).mp hF3_d3
          let c' : K_A := c * (u2 ^ r * u3 ^ s)⁻¹
          obtain ⟨oc, rc, hrc1, hΦoc⟩ := hcoeff_hit c'
          let o0 : O := oc * algebraMap Poly5s O (F₂ ^ r * F₃ ^ s)
          have hΦo0 : Φ o0 = mkN ((MvPolynomial.C c' + rc) * (ψ0 F₂ ^ r * ψ0 F₃ ^ s)) := by
            dsimp only [o0]
            rw [map_mul, hΦoc, hΦ_alg]; simp only [ψ, RingHom.comp_apply, map_mul, map_pow]
          let lin2 : MvPolynomial (Fin 2) K_A := MvPolynomial.C u2 * MvPolynomial.X 0
          let lin3 : MvPolynomial (Fin 2) K_A := MvPolynomial.C u3 * MvPolynomial.X 1
          have hlin2_1 : lin2 ∈ idealDegGE2 K_A 1 := Ideal.mul_mem_left _ _
            (fun e he => by rw [MvPolynomial.support_X, Finset.mem_singleton] at he; subst he; simp)
          have hlin3_1 : lin3 ∈ idealDegGE2 K_A 1 := Ideal.mul_mem_left _ _
            (fun e he => by rw [MvPolynomial.support_X, Finset.mem_singleton] at he; subst he; simp)
          have hdiff_F : (MvPolynomial.C c' + rc) * (ψ0 F₂ ^ r * ψ0 F₃ ^ s) -
              MvPolynomial.C c' * (lin2 ^ r * lin3 ^ s) ∈ idealDegGE2 K_A (n - k) := by
            have hid : (MvPolynomial.C c' + rc) * (ψ0 F₂ ^ r * ψ0 F₃ ^ s) - MvPolynomial.C c' * (lin2 ^ r * lin3 ^ s) =
                rc * (ψ0 F₂ ^ r * ψ0 F₃ ^ s) +
                MvPolynomial.C c' * ((ψ0 F₂ ^ r - lin2 ^ r) * ψ0 F₃ ^ s) +
                MvPolynomial.C c' * (lin2 ^ r * (ψ0 F₃ ^ s - lin3 ^ s)) := by ring
            rw [hid]
            have ha1 : rc * (ψ0 F₂ ^ r * ψ0 F₃ ^ s) ∈ idealDegGE2 K_A (1 + (r + s)) :=
              mem_idealDegGE2_mul hrc1 (mem_idealDegGE2_mul (pow_mem_idealDegGE2 hF2_deg1 r) (pow_mem_idealDegGE2 hF3_deg1 s))
            have ha2 : (ψ0 F₂ ^ r - lin2 ^ r) * ψ0 F₃ ^ s ∈ idealDegGE2 K_A ((r + 1) + s) :=
              mem_idealDegGE2_mul (hpow_diff _ _ hF2_deg1 hlin2_1 hF2_form r) (pow_mem_idealDegGE2 hF3_deg1 s)
            have ha3 : lin2 ^ r * (ψ0 F₃ ^ s - lin3 ^ s) ∈ idealDegGE2 K_A (r + (s + 1)) :=
              mem_idealDegGE2_mul (pow_mem_idealDegGE2 hlin2_1 r) (hpow_diff _ _ hF3_deg1 hlin3_1 hF3_form s)
            refine Ideal.add_mem _ (Ideal.add_mem _ ?_ (Ideal.mul_mem_left _ _ ?_)) (Ideal.mul_mem_left _ _ ?_)
            · exact fun e he => by have := ha1 e he; omega
            · exact fun e he => by have := ha2 e he; omega
            · exact fun e he => by have := ha3 e he; omega
          have hmon_eq : MvPolynomial.C c' * (lin2 ^ r * lin3 ^ s) =
              MvPolynomial.monomial (Finsupp.single 0 r + Finsupp.single 1 s) c := by
            dsimp only [lin2, lin3, c']
            rw [mul_pow, mul_pow, ← MvPolynomial.C_pow, ← MvPolynomial.C_pow,
              MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
              MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial,
              MvPolynomial.monomial_mul_monomial, MvPolynomial.C_mul_monomial]
            congr 1; field_simp [pow_ne_zero r hu2, pow_ne_zero s hu3]
          rw [hmon_eq] at hdiff_F
          obtain ⟨orem, hΦorem⟩ := ih (by omega) _ hdiff_F
          refine ⟨o0 - orem, ?_⟩
          rw [map_sub, hΦo0, hΦorem, ← map_sub]
          congr 1; ring
        let p_m : MvPolynomial (Fin 2) K_A :=
          ∑ e ∈ p.support.filter (fun e => e 0 + e 1 = m), MvPolynomial.monomial e (p.coeff e)
        have hp_rem : p - p_m ∈ idealDegGE2 K_A (n - k) := fun e he => by
          have hge : m ≤ e 0 + e 1 := by
            by_contra hlt
            have hnot1 : e ∉ p.support := fun h => by have := hp e h; omega
            have hnot2 : e ∉ p_m.support := by
              intro h2
              obtain ⟨u, hu, hmu⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum h2)
              have := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmu)
              subst this; have := (Finset.mem_filter.mp hu).2; omega
            exact MvPolynomial.mem_support_iff.mp he (by
              rw [MvPolynomial.coeff_sub, MvPolynomial.notMem_support_iff.mp hnot1,
                MvPolynomial.notMem_support_iff.mp hnot2, sub_zero])
          by_contra hlt
          have heq_m : e 0 + e 1 = m := by omega
          have hc : (p - p_m).coeff e = 0 := by
            rw [MvPolynomial.coeff_sub]
            dsimp only [p_m]; rw [MvPolynomial.coeff_sum]
            by_cases hmem : e ∈ p.support
            · rw [Finset.sum_eq_single e]
              · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl, sub_self]
              · intro u _ hne; rw [MvPolynomial.coeff_monomial, ite_eq_right hne]
              · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hmem, heq_m⟩) hnot
            · rw [MvPolynomial.notMem_support_iff.mp hmem, Finset.sum_eq_zero]
              · simp
              · intro u hu; rw [MvPolynomial.coeff_monomial, ite_eq_right]
                intro heq; subst heq; exact hmem (Finset.mem_filter.mp hu).1
          exact MvPolynomial.mem_support_iff.mp he hc
        have hpm_hit : ∃ o1 : O, Φ o1 = mkN p_m := by
          dsimp only [p_m]
          have : ∀ s : Finset (Fin 2 →₀ ℕ), (∀ e ∈ s, e 0 + e 1 = m) →
              ∃ o1 : O, Φ o1 = mkN (∑ e ∈ s, MvPolynomial.monomial e (p.coeff e)) := by
            intro s
            induction s using Finset.induction_on with
            | empty => intro _; exact ⟨0, by simp⟩
            | insert e s he ihs =>
              intro hall
              obtain ⟨o1, ho1⟩ := ihs fun u hu => hall u (Finset.mem_insert_of_mem hu)
              obtain ⟨oe, hoe⟩ := hmon_hit (e 0) (e 1) (p.coeff e) (hall e (Finset.mem_insert_self _ _))
              refine ⟨oe + o1, ?_⟩
              rw [Finset.sum_insert he, map_add, map_add, hoe, ho1, ← fin2_exp_eq e]
          exact this _ fun e he => (Finset.mem_filter.mp he).2
        obtain ⟨o1, ho1⟩ := hpm_hit
        obtain ⟨o2, ho2⟩ := ih (by omega) _ hp_rem
        refine ⟨o1 + o2, ?_⟩
        rw [map_add, ho1, ho2, ← map_add]; congr 1; ring
    intro y
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact hhit n le_rfl p (fun e _ => by simp)
  -- Show `ψ0 f ∈ idealDegGE2 K_A a`, `ψ0 g ∈ idealDegGE2 K_A b`, and `ψ G5 = 0`!
  have hfac_ne : ∀ r s : ℕ, r + s < p7000 → ((r.factorial * s.factorial : ℕ) : K_A) ≠ 0 := fun r s hrs h0 => by
    have hdvd := (CharP.cast_eq_zero_iff K_A p7000 (r.factorial * s.factorial)).mp h0
    rcases p7000_prime5.dvd_mul.mp hdvd with h1 | h2
    · have := p7000_prime5.dvd_factorial.mp h1; omega
    · have := p7000_prime5.dvd_factorial.mp h2; omega
  have hψf_ge : ψ0 f ∈ idealDegGE2 K_A a := fun e he => by
    by_contra hlt; push Not at hlt
    have ht := hψ0_taylor f (e 0) (e 1)
    rw [← fin2_exp_eq e] at ht
    have hmemA := level5_iter_mem hf i₂ i₃ hlt
    rw [(hκ_zero _).mpr hmemA] at ht
    have hne := hfac_ne (e 0) (e 1) (by omega)
    exact MvPolynomial.mem_support_iff.mp he ((mul_eq_zero.mp ht).resolve_left hne)
  have hψg_ge : ψ0 g ∈ idealDegGE2 K_A b := fun e he => by
    by_contra hlt; push Not at hlt
    have ht := hψ0_taylor g (e 0) (e 1)
    rw [← fin2_exp_eq e] at ht
    have hmemA := level5_iter_mem hg i₂ i₃ hlt
    rw [(hκ_zero _).mpr hmemA] at ht
    have hne := hfac_ne (e 0) (e 1) (by omega)
    exact MvPolynomial.mem_support_iff.mp he ((mul_eq_zero.mp ht).resolve_left hne)
  have hψG5 : ψ G5 = 0 := by
    have h42 : (4 : Fin 5) ≠ i₂.castSucc := fun h => by have := congrArg Fin.val h; simp at this; omega
    have h43 : (4 : Fin 5) ≠ i₃.castSucc := fun h => by have := congrArg Fin.val h; simp at this; omega
    have h0 : ψ0 G5 = 0 := by
      simp only [G5, ψ0, MvPolynomial.eval₂Hom_X', val, ite_eq_right h42, ite_eq_right h43]
      change MvPolynomial.C (κ G5) = 0
      rw [(hκ_zero G5).mpr hG, map_zero]
    change mkN (ψ0 G5) = 0; rw [h0, map_zero]
  -- Compare `LengthAt5` against `Taylor2 K_A n / (ψ f, ψ g)`!
  let J_O : Ideal O := (Ideal.span {f, g, G5}).map (algebraMap Poly5s O)
  let J_T : Ideal (Taylor2 K_A n) := Ideal.span ({ψ f, ψ g} : Set (Taylor2 K_A n))
  have hmap_le : J_O.map Φ ≤ J_T := by
    rw [Ideal.map_map, Ideal.map_span]
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with hx | hx | hx
    · rw [hx]; change Φ (algebraMap Poly5s O f) ∈ J_T; rw [hΦ_alg]; exact Ideal.subset_span (Or.inl rfl)
    · rw [hx]; change Φ (algebraMap Poly5s O g) ∈ J_T; rw [hΦ_alg]; exact Ideal.subset_span (Or.inr rfl)
    · rw [hx]; change Φ (algebraMap Poly5s O G5) ∈ J_T; rw [hΦ_alg, hψG5]; exact J_T.zero_mem
  let : Algebra O (Taylor2 K_A n) := Φ.toAlgebra
  let : Module O (Taylor2 K_A n ⧸ J_T) :=
    Module.compHom (Taylor2 K_A n ⧸ J_T) Φ
  have : IsScalarTower O (Taylor2 K_A n) (Taylor2 K_A n ⧸ J_T) :=
    ⟨fun o r m => by change (Φ o * r) • m = Φ o • (r • m); rw [mul_smul]⟩
  let qRing : O →+* (Taylor2 K_A n ⧸ J_T) := (Ideal.Quotient.mk J_T).comp Φ
  have hqKer : J_O ≤ RingHom.ker qRing := fun x hx => by
    rw [RingHom.mem_ker]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (hmap_le (Ideal.mem_map_of_mem Φ hx))
  let qMod : (O ⧸ J_O) →ₗ[O] (Taylor2 K_A n ⧸ J_T) :=
    { toFun := Ideal.Quotient.lift J_O qRing hqKer
      map_add' := map_add _
      map_smul' := fun o x => by
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Ideal.Quotient.lift J_O qRing hqKer (Ideal.Quotient.mk J_O (o * y)) = _
        rw [Ideal.Quotient.lift_mk, map_mul]; rfl }
  have hqMod_surj : Function.Surjective qMod := fun y => by
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨o, rfl⟩ := hΦ_surj t
    exact ⟨Ideal.Quotient.mk J_O o, rfl⟩
  have hlen1 : Module.length (Taylor2 K_A n) (Taylor2 K_A n ⧸ J_T) ≤ LengthAt5 (Ideal.span {f, g, G5}) A hAp := by
    rw [← Module.length_eq_of_surjective (S := O) (R := Taylor2 K_A n) hΦ_surj]
    exact Module.length_le_of_surjective qMod hqMod_surj
  -- Bound `finrank K_A (Taylor2 K_A n ⧸ J_T) ≥ a * b`!
  have : Module.Finite K_A (Taylor2 K_A n) := taylor2_finite K_A n
  have : Module.Finite K_A (Taylor2 K_A n ⧸ J_T) :=
    Module.Finite.of_surjective (J_T.mkQ.restrictScalars K_A) J_T.mkQ_surjective
  have hlen2 : (Module.finrank K_A (Taylor2 K_A n ⧸ J_T) : ℕ∞) ≤
      Module.length (Taylor2 K_A n) (Taylor2 K_A n ⧸ J_T) :=
    taylor2_length_ge_finrank (Taylor2 K_A n ⧸ J_T)
  -- Bound `finrank K_A (Ideal.span {ψ f})` by `b * (b + 1) / 2` and `finrank K_A (Ideal.span {ψ g})` by `a * (a + 1) / 2`!
  have hmul_rk : ∀ (h : Poly5s) (r s : ℕ), r + s = n → ψ0 h ∈ idealDegGE2 K_A r →
      Module.finrank K_A ((Ideal.span ({ψ h} : Set (Taylor2 K_A n))).restrictScalars K_A) ≤ s * (s + 1) / 2 := by
    intro h r s hrs hh_ge
    have : Module.Finite K_A (Taylor2 K_A s) := taylor2_finite K_A s
    let mul0 : MvPolynomial (Fin 2) K_A →ₗ[K_A] Taylor2 K_A n :=
      { toFun := fun q => ψ h * mkN q
        map_add' := fun p q => by rw [map_add, mul_add]
        map_smul' := fun c q => by
          change ψ h * (Ideal.Quotient.mkₐ K_A (idealDegGE2 K_A n)) (c • q) =
            c • (ψ h * (Ideal.Quotient.mkₐ K_A (idealDegGE2 K_A n)) q)
          rw [map_smul, mul_smul_comm] }
    have hker_s : (idealDegGE2 K_A s).restrictScalars K_A ≤ LinearMap.ker mul0 := fun q hq => by
      rw [LinearMap.mem_ker]
      change mkN (ψ0 h) * mkN q = 0
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      have hm := mem_idealDegGE2_mul hh_ge hq
      rwa [hrs] at hm
    let φs : Taylor2 K_A s →ₗ[K_A] Taylor2 K_A n :=
      Submodule.liftQ ((idealDegGE2 K_A s).restrictScalars K_A) mul0 hker_s
    have hrange_eq : LinearMap.range φs = (Ideal.span ({ψ h} : Set (Taylor2 K_A n))).restrictScalars K_A := by
      ext x; constructor
      · rintro ⟨q, rfl⟩
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
        exact Ideal.mem_span_singleton.mpr ⟨mkN p, rfl⟩
      · intro hx
        obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp hx
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective t
        exact ⟨Ideal.Quotient.mk (idealDegGE2 K_A s) p, rfl⟩
    rw [← hrange_eq]
    exact (LinearMap.finrank_range_le φs).trans (le_of_eq (finrank_taylor2 K_A s))
  have hJT_rk : Module.finrank K_A (J_T.restrictScalars K_A) ≤ b * (b + 1) / 2 + a * (a + 1) / 2 := by
    have hsup : J_T.restrictScalars K_A =
        (Ideal.span ({ψ f} : Set (Taylor2 K_A n))).restrictScalars K_A ⊔
        (Ideal.span ({ψ g} : Set (Taylor2 K_A n))).restrictScalars K_A := by
      have hid : J_T = Ideal.span ({ψ f} : Set (Taylor2 K_A n)) ⊔ Ideal.span ({ψ g} : Set (Taylor2 K_A n)) := by
        apply le_antisymm
        · refine Ideal.span_le.mpr ?_
          rintro x (rfl | rfl)
          · exact Ideal.mem_sup_left (Ideal.subset_span rfl)
          · exact Ideal.mem_sup_right (Ideal.subset_span rfl)
        · exact sup_le (Ideal.span_mono (Set.singleton_subset_iff.mpr (Or.inl rfl)))
            (Ideal.span_mono (Set.singleton_subset_iff.mpr (Or.inr rfl)))
      ext x; change x ∈ J_T ↔ _
      rw [hid, Submodule.mem_sup, Submodule.mem_sup]
      rfl
    rw [hsup]
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq
      ((Ideal.span ({ψ f} : Set (Taylor2 K_A n))).restrictScalars K_A)
      ((Ideal.span ({ψ g} : Set (Taylor2 K_A n))).restrictScalars K_A)
    have hf_rk := hmul_rk f a b rfl hψf_ge
    have hg_rk := hmul_rk g b a (add_comm b a) hψg_ge
    omega
  have htot : Module.finrank K_A (Taylor2 K_A n ⧸ J_T) + Module.finrank K_A (J_T.restrictScalars K_A) =
      n * (n + 1) / 2 := by
    let fQ := J_T.mkQ.restrictScalars K_A
    have hker : LinearMap.ker fQ = J_T.restrictScalars K_A := by ext z; exact Submodule.Quotient.mk_eq_zero J_T
    have hran : LinearMap.range fQ = ⊤ := LinearMap.range_eq_top.mpr J_T.mkQ_surjective
    have hrk := LinearMap.finrank_range_add_finrank_ker fQ
    rw [hran, finrank_top, hker, finrank_taylor2] at hrk
    exact hrk
  have hab_tri : n * (n + 1) / 2 = a * (a + 1) / 2 + b * (b + 1) / 2 + a * b := by
    obtain ⟨kn, hkn⟩ := Nat.even_mul_succ_self n
    obtain ⟨ka, hka⟩ := Nat.even_mul_succ_self a
    obtain ⟨kb, hkb⟩ := Nat.even_mul_succ_self b
    have hid : n * (n + 1) = a * (a + 1) + b * (b + 1) + 2 * (a * b) := by dsimp only [n]; ring
    omega
  have hab_le_rk : a * b ≤ Module.finrank K_A (Taylor2 K_A n ⧸ J_T) := by omega
  exact (Nat.cast_le.mpr hab_le_rk).trans (hlen2.trans hlen1)

end MultiplicityLowerBound

/-! ### Section 7: Generic Pencil GCD Lemma over Any Infinite Field and UFD (`exists_generic_pencil_coprime`, `exists_pencil_exact_static_gcd`) -/

section GenericPencilGCD

theorem exists_generic_pencil_coprime {F R σ : Type*} [Field F] [Infinite F]
    [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [Algebra F R]
    {F₁ F₂ : MvPolynomial σ R}
    (hcop : ∀ p : R, Prime p → ¬ ((∀ m, p ∣ F₁.coeff m) ∧ (∀ m, p ∣ F₂.coeff m)))
    {α β : σ →₀ ℕ} (hdet : F₁.coeff α * F₂.coeff β - F₁.coeff β * F₂.coeff α ≠ 0) :
    ∃ t : F, ∀ p : R, Prime p →
      ¬ ∀ m, p ∣ (F₁ + MvPolynomial.C (algebraMap F R t) * F₂).coeff m := by
  classical
  let : NormalizationMonoid R := (UniqueFactorizationMonoid.strongNormalizationMonoid (α := R)).toNormalizationMonoid
  let D : R := F₁.coeff α * F₂.coeff β - F₁.coeff β * F₂.coeff α
  let S : Finset R := (UniqueFactorizationMonoid.normalizedFactors D).toFinset
  let hits (q : R) (t : F) : Prop :=
    ∀ m, q ∣ (F₁ + MvPolynomial.C (algebraMap F R t) * F₂).coeff m
  have huniq : ∀ q ∈ S, ∀ t₁ t₂ : F, hits q t₁ → hits q t₂ → t₁ = t₂ := fun q hq t₁ t₂ h1 h2 => by
    by_contra hne
    have hq_prime : Prime q :=
      UniqueFactorizationMonoid.irreducible_iff_prime.mp
        (UniqueFactorizationMonoid.irreducible_of_normalized_factor q (Multiset.mem_toFinset.mp hq))
    have hF2 : ∀ m, q ∣ F₂.coeff m := fun m => by
      have hm1 := h1 m; have hm2 := h2 m
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul] at hm1 hm2
      have hsub : q ∣ algebraMap F R (t₁ - t₂) * F₂.coeff m := by
        have hid : algebraMap F R (t₁ - t₂) * F₂.coeff m =
            (F₁.coeff m + algebraMap F R t₁ * F₂.coeff m) - (F₁.coeff m + algebraMap F R t₂ * F₂.coeff m) := by
          rw [map_sub]; ring
        rw [hid]; exact dvd_sub hm1 hm2
      have hu : IsUnit (algebraMap F R (t₁ - t₂)) :=
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)).map (algebraMap F R)
      exact (hu.dvd_mul_left).mp hsub
    have hF1 : ∀ m, q ∣ F₁.coeff m := fun m => by
      have hm1 := h1 m
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul] at hm1
      have hid : F₁.coeff m = (F₁.coeff m + algebraMap F R t₁ * F₂.coeff m) - algebraMap F R t₁ * F₂.coeff m := by ring
      rw [hid]; exact dvd_sub hm1 (dvd_mul_of_dvd_right (hF2 m) _)
    exact hcop q hq_prime ⟨hF1, hF2⟩
  let bad : Finset F := S.biUnion fun q =>
    if h : ∃ t : F, hits q t then {Classical.choose h} else ∅
  obtain ⟨t, ht_not⟩ := Infinite.exists_notMem_finset bad
  refine ⟨t, fun p hp hall => ?_⟩
  have hp_dvd_D : p ∣ D := by
    have hα := hall α; have hβ := hall β
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul] at hα hβ
    have hid : D = (F₁.coeff α + algebraMap F R t * F₂.coeff α) * F₂.coeff β -
        (F₁.coeff β + algebraMap F R t * F₂.coeff β) * F₂.coeff α := by dsimp only [D]; ring
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_left hα _) (dvd_mul_of_dvd_left hβ _)
  obtain ⟨q, hq_nf, hassoc⟩ :=
    UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hdet hp.irreducible hp_dvd_D
  have hqS : q ∈ S := Multiset.mem_toFinset.mpr hq_nf
  have hqt : hits q t := fun m => (hassoc.dvd_iff_dvd_left).mp (hall m)
  have hex : ∃ t' : F, hits q t' := ⟨t, hqt⟩
  have ht_eq : t = Classical.choose hex := huniq q hqS t (Classical.choose hex) hqt (Classical.choose_spec hex)
  apply ht_not
  refine Finset.mem_biUnion.mpr ⟨q, hqS, ?_⟩
  rw [dite_eq_left hex, Finset.mem_singleton]
  exact ht_eq

theorem exists_pencil_exact_static_gcd {F R σ : Type*} [Field F] [Infinite F]
    [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [Algebra F R]
    {K₀ : Submodule F (MvPolynomial σ R)} {G₀ : R} (hG₀ : G₀ ≠ 0)
    (hdvd_all : ∀ Q ∈ K₀, ∀ m, G₀ ∣ Q.coeff m)
    (hgcd : ∀ p : R, Prime p → ¬ ∀ Q ∈ K₀, ∀ m, G₀ * p ∣ Q.coeff m)
    {Q₁ Q₂ : MvPolynomial σ R} (hQ₁ : Q₁ ∈ K₀) (hQ₂ : Q₂ ∈ K₀)
    {α β : σ →₀ ℕ} (hdet : Q₁.coeff α * Q₂.coeff β - Q₁.coeff β * Q₂.coeff α ≠ 0) :
    ∃ Q ∈ K₀, ∀ p : R, Prime p → ¬ ∀ m, G₀ * p ∣ Q.coeff m := by
  classical
  let : NormalizationMonoid R := (UniqueFactorizationMonoid.strongNormalizationMonoid (α := R)).toNormalizationMonoid
  have hex_div : ∀ Q ∈ K₀, ∃ F0 : MvPolynomial σ R, Q = MvPolynomial.C G₀ * F0 := fun Q hQ => by
    have hcoeff : ∀ m ∈ Q.support, ∃ c : R, Q.coeff m = G₀ * c := fun m _ => hdvd_all Q hQ m
    choose! c hc using hcoeff
    refine ⟨∑ m ∈ Q.support, MvPolynomial.monomial m (c m), ?_⟩
    rw [Finset.mul_sum]
    conv_lhs => rw [MvPolynomial.as_sum Q]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [MvPolynomial.C_mul_monomial, ← hc m hm]
  obtain ⟨F₁, hQ₁_eq⟩ := hex_div Q₁ hQ₁
  obtain ⟨F₂, hQ₂_eq⟩ := hex_div Q₂ hQ₂
  have hdetF : F₁.coeff α * F₂.coeff β - F₁.coeff β * F₂.coeff α ≠ 0 := fun h0 => by
    apply hdet
    rw [hQ₁_eq, hQ₂_eq, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul]
    have hid : G₀ * F₁.coeff α * (G₀ * F₂.coeff β) - G₀ * F₁.coeff β * (G₀ * F₂.coeff α) =
        G₀ ^ 2 * (F₁.coeff α * F₂.coeff β - F₁.coeff β * F₂.coeff α) := by ring
    rw [hid, h0, mul_zero]
  have hF1_ne : F₁.coeff α ≠ 0 ∨ F₁.coeff β ≠ 0 := by
    by_contra h; push Not at h
    exact hdetF (by rw [h.1, h.2]; ring)
  obtain ⟨γ, hγ_ne⟩ : ∃ γ : σ →₀ ℕ, F₁.coeff γ ≠ 0 := hF1_ne.elim (fun h => ⟨α, h⟩) (fun h => ⟨β, h⟩)
  let S1 : Finset R := (UniqueFactorizationMonoid.normalizedFactors (F₁.coeff γ)).toFinset
  let W_dep : Submodule F K₀ :=
    { carrier := {Q | Q₁.coeff α * Q.1.coeff β - Q₁.coeff β * Q.1.coeff α = 0}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        change Q₁.coeff α * a.1.coeff β - Q₁.coeff β * a.1.coeff α = 0 at ha
        change Q₁.coeff α * b.1.coeff β - Q₁.coeff β * b.1.coeff α = 0 at hb
        change Q₁.coeff α * (a.1 + b.1).coeff β - Q₁.coeff β * (a.1 + b.1).coeff α = 0
        simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        linear_combination ha + hb
      smul_mem' := fun c {a} ha => by
        change Q₁.coeff α * a.1.coeff β - Q₁.coeff β * a.1.coeff α = 0 at ha
        change Q₁.coeff α * (c • a.1).coeff β - Q₁.coeff β * (c • a.1).coeff α = 0
        have hsc : ∀ m, (c • a.1).coeff m = algebraMap F R c * a.1.coeff m := fun m => by
          rw [MvPolynomial.coeff_smul, Algebra.smul_def]
        rw [hsc β, hsc α]
        linear_combination algebraMap F R c * ha }
  let W_fac (q : R) : Submodule F K₀ :=
    { carrier := {Q | ∀ m, G₀ * q ∣ Q.1.coeff m}
      zero_mem' := fun _ => by simp
      add_mem' := fun {a b} ha hb m => by
        change G₀ * q ∣ (a.1 + b.1).coeff m
        simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        exact dvd_add (ha m) (hb m)
      smul_mem' := fun c {a} ha m => by
        change G₀ * q ∣ (c • a.1).coeff m
        rw [MvPolynomial.coeff_smul, Algebra.smul_def]
        exact dvd_mul_of_dvd_right (ha m) _ }
  let T : Finset (Option R) := insert none (S1.image some)
  let W : Option R → Submodule F K₀ := fun o => match o with
    | none => W_dep
    | some q => W_fac q
  have hW_ne : ∀ o ∈ T, W o ≠ ⊤ := fun o ho htop => by
    rcases Finset.mem_insert.mp ho with rfl | hmem
    · have h2 : (⟨Q₂, hQ₂⟩ : K₀) ∈ W none := by rw [htop]; trivial
      exact hdet h2
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hmem
      have hq_prime : Prime q :=
        UniqueFactorizationMonoid.irreducible_iff_prime.mp
          (UniqueFactorizationMonoid.irreducible_of_normalized_factor q (Multiset.mem_toFinset.mp hq))
      apply hgcd q hq_prime
      intro Q hQ m
      have hQmem : (⟨Q, hQ⟩ : K₀) ∈ W (some q) := by rw [htop]; trivial
      exact hQmem m
  obtain ⟨⟨Q₂', hQ₂'⟩, havoid⟩ := Koala7000.FloorBeforeFrob.exists_not_mem_finset_proper_subspace T W hW_ne
  obtain ⟨F₂', hQ₂'_eq⟩ := hex_div Q₂' hQ₂'
  have hdetF' : F₁.coeff α * F₂'.coeff β - F₁.coeff β * F₂'.coeff α ≠ 0 := fun h0 => by
    apply havoid none (Finset.mem_insert_self _ _)
    change Q₁.coeff α * Q₂'.coeff β - Q₁.coeff β * Q₂'.coeff α = 0
    rw [hQ₁_eq, hQ₂'_eq, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul]
    have hid : G₀ * F₁.coeff α * (G₀ * F₂'.coeff β) - G₀ * F₁.coeff β * (G₀ * F₂'.coeff α) =
        G₀ ^ 2 * (F₁.coeff α * F₂'.coeff β - F₁.coeff β * F₂'.coeff α) := by ring
    rw [hid, h0, mul_zero]
  have hcop' : ∀ p : R, Prime p → ¬ ((∀ m, p ∣ F₁.coeff m) ∧ (∀ m, p ∣ F₂'.coeff m)) := fun p hp ⟨h1, h2⟩ => by
    obtain ⟨q, hq_nf, hassoc⟩ :=
      UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hγ_ne hp.irreducible (h1 γ)
    have hqS1 : q ∈ S1 := Multiset.mem_toFinset.mpr hq_nf
    apply havoid (some q) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hqS1))
    intro m
    change G₀ * q ∣ Q₂'.coeff m
    rw [hQ₂'_eq, MvPolynomial.coeff_C_mul]
    exact mul_dvd_mul_left G₀ ((hassoc.dvd_iff_dvd_left).mp (h2 m))
  obtain ⟨t, ht⟩ := exists_generic_pencil_coprime (F := F) hcop' hdetF'
  refine ⟨Q₁ + t • Q₂', K₀.add_mem hQ₁ (K₀.smul_mem t hQ₂'), fun p hp hall => ht p hp fun m => ?_⟩
  have hm := hall m
  have hQ_eq : Q₁ + t • Q₂' = MvPolynomial.C G₀ * (F₁ + MvPolynomial.C (algebraMap F R t) * F₂') := by
    have hsm : ∀ (a : MvPolynomial σ R) (u : σ →₀ ℕ), (t • a).coeff u = algebraMap F R t * a.coeff u := fun a u => by
      rw [MvPolynomial.coeff_smul, Algebra.smul_def (R := F) (A := R)]
    ext u
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hsm, hQ₁_eq, hQ₂'_eq,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul]
    ring
  rw [hQ_eq, MvPolynomial.coeff_C_mul] at hm
  exact (mul_dvd_mul_iff_left hG₀).mp hm

end GenericPencilGCD

end
end Koala7065.GraphSurface2InA4

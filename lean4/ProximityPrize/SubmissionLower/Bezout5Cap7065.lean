import ProximityPrize.SubmissionLower.QuadJetBase7065
import ProximityPrize.SubmissionLower.Low48BentCycle

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

/-!
# Five-Cap Order-3 Multigraded Intersection Engine (`Bezout5Cap7065.lean`)

Formalizes the Order-3 multigraded intersection theory over
`Poly5s = MvPolynomial (Fin 5) BaseField` (`0 = Y, 1 = Z, 2 = E, 3 = W, 4 = z`)
and `Poly6 = Polynomial Poly5s` (`v = Polynomial.X`):

1. Exact 4D mixed volume `MV4Z`, `MV4`, `J5`, `I5`, `I6`, and 4-simplex mixed volume
   `I5_simplex`, with full symmetry, multilinearity, coordinatewise monotonicity on
   `Chamber5`, and `J5` superadditivity.
2. Exact 6-scaled Minkowski additivity for the 4D Order-3 polytope `Support5BJ4`
   (`6 ∣ J` eliminates all divisibility restrictions on `Chamber5` via 6-scaling),
   plus exact closed-form Ehrhart lattice count `card_Support5BJ4_eq_mul6` and
   4-simplex lattice count `card_SupportSimplex4_eq`.
3. Six-variable geometric ambient ring `GeoJets6 = MvPolynomial (Fin 6) GeoField`,
   `ext6`, Krull dimension (`DimLE5`, `OfDim5`), local length (`LengthAt5`), and
   `pointKer5`.
4. General `s`-scaled 6-slot multigraded cycle engine (`mixedDegree6 s B P I`)
   reusing `K1_13_6_2_3_2_1.proof`, `K1_13_6_2_4_2.hilbert_degree_le`,
   `K1_13_6_2_4_2_1.proof`, and `K1_13_7_6_1` (`exists_prime_factor`,
   `hilbertCoeff_step`, `length_factor`), with `properCut6`, `mixedDegree6_nonneg`,
   `cycleComparison6`, and `divisorBound6`.
5. `Poly5s` intersection engine (`mixedDeg5`, `mixedDeg5_bot_eq_I5`,
   `properCut5_poly5`, `cycleComparison5_poly5`, `divisorBound5_poly5`,
   `mixedDeg5_pointKer5`, `curveDeg5` additivity/monotonicity, `deg5Cap_eq_curveDeg5`)
   plus 4-simplex `mixedDeg5Simplex` (`s = 1`) for the `w > d` Roof2 bound.
6. Six-variable `Poly6` intersection engine (`up6`, `Size6`, `layers6`, `md6`,
   `md6_bot_eq_I6`, `md6_properCut_poly6`, `md6_divisor_poly6`).
-/

namespace Koala7065.Bezout5Cap

open Polynomial MvPolynomial Finset
open K1_13_6 (GeoField)
open Koala7000.IsolatedJet22J (BaseField p7000)
open Koala7065.QuadJetBase
open scoped BigOperators Pointwise

noncomputable section

noncomputable local instance : CommRing Poly5s := inferInstance

/-! ### Section 1: Exact 4D Mixed Volume `MV4`, `J5`, `I5`, `I6`, and 4-Simplex Volume -/

/-- Integer-scaled 4D mixed volume `36 * MV4(x1, x2, x3, x4)` of four `Cap5` classes:
`6 * (B1*J2*J3*J4 + B2*J1*J3*J4 + B3*J1*J2*J4 + B4*J1*J2*J3) - 11 * J1*J2*J3*J4`. -/
def MV4Z (x1 x2 x3 x4 : Cap5) : ℤ :=
  let b1 : ℤ := x1.1; let j1 : ℤ := x1.2.1
  let b2 : ℤ := x2.1; let j2 : ℤ := x2.2.1
  let b3 : ℤ := x3.1; let j3 : ℤ := x3.2.1
  let b4 : ℤ := x4.1; let j4 : ℤ := x4.2.1
  6 * (b1 * j2 * j3 * j4 + b2 * j1 * j3 * j4 + b3 * j1 * j2 * j4 + b4 * j1 * j2 * j3) -
    11 * j1 * j2 * j3 * j4

/-- Exact rational 4D mixed volume `MV4(x1, x2, x3, x4) = MV4Z / 36`. -/
def MV4 (x1 x2 x3 x4 : Cap5) : ℚ := (MV4Z x1 x2 x3 x4 : ℚ) / 36

/-- Integer-scaled diagonal 4D volume `36 * J5(x) = 24 * B * J^3 - 11 * J^4`. -/
def J5Z (x : Cap5) : ℤ := MV4Z x x x x

/-- Rational diagonal 4D volume `J5(x) = MV4(x, x, x, x) = (24 * B * J^3 - 11 * J^4) / 36`. -/
def J5 (x : Cap5) : ℚ := MV4 x x x x

/-- Symmetric 5-slot intersection form `I5` on `Class5 = Cap5 x Nat`. -/
def I5 (c0 c1 c2 c3 c4 : Class5) : ℚ :=
  (c0.2 : ℚ) * MV4 c1.1 c2.1 c3.1 c4.1 +
  (c1.2 : ℚ) * MV4 c0.1 c2.1 c3.1 c4.1 +
  (c2.2 : ℚ) * MV4 c0.1 c1.1 c3.1 c4.1 +
  (c3.2 : ℚ) * MV4 c0.1 c1.1 c2.1 c4.1 +
  (c4.2 : ℚ) * MV4 c0.1 c1.1 c2.1 c3.1

/-- Symmetric 5-slot intersection form evaluated on a `Fin 5 → Class5` tuple. -/
def I5Tuple (cs : Fin 5 → Class5) : ℚ := I5 (cs 0) (cs 1) (cs 2) (cs 3) (cs 4)

/-- Symmetric 6-slot intersection form `I6` on `Poly6` classes `(cs : Fin 6 → Class5, h : Fin 6 → ℕ)`. -/
def I6 (cs : Fin 6 → Class5) (h : Fin 6 → ℕ) : ℚ :=
  ∑ i : Fin 6, (h i : ℚ) * I5Tuple (fun j : Fin 5 => cs (i.succAbove j))

/-- Total-degree 4-simplex 5-slot intersection form `∑_i a_i * ∏_{j ≠ i} d_j`. -/
def I5Simplex (d a : Fin 5 → ℕ) : ℚ :=
  ∑ i : Fin 5, (a i : ℚ) * ∏ j ∈ Finset.univ.erase i, (d j : ℚ)

lemma J5Z_eq (x : Cap5) : J5Z x = 24 * (x.1 : ℤ) * (x.2.1 : ℤ) ^ 3 - 11 * (x.2.1 : ℤ) ^ 4 := by
  unfold J5Z MV4Z; ring

lemma J5_eq (x : Cap5) :
    J5 x = (24 * (x.1 : ℚ) * (x.2.1 : ℚ) ^ 3 - 11 * (x.2.1 : ℚ) ^ 4) / 36 := by
  unfold J5 MV4
  rw [show MV4Z x x x x = J5Z x from rfl, J5Z_eq]
  push_cast; ring

lemma MV4Z_swap12 (x1 x2 x3 x4 : Cap5) : MV4Z x1 x2 x3 x4 = MV4Z x2 x1 x3 x4 := by
  unfold MV4Z; ring

lemma MV4Z_swap23 (x1 x2 x3 x4 : Cap5) : MV4Z x1 x2 x3 x4 = MV4Z x1 x3 x2 x4 := by
  unfold MV4Z; ring

lemma MV4Z_swap34 (x1 x2 x3 x4 : Cap5) : MV4Z x1 x2 x3 x4 = MV4Z x1 x2 x4 x3 := by
  unfold MV4Z; ring

lemma MV4_swap12 (x1 x2 x3 x4 : Cap5) : MV4 x1 x2 x3 x4 = MV4 x2 x1 x3 x4 := by
  unfold MV4; rw [MV4Z_swap12]

lemma MV4_swap23 (x1 x2 x3 x4 : Cap5) : MV4 x1 x2 x3 x4 = MV4 x1 x3 x2 x4 := by
  unfold MV4; rw [MV4Z_swap23]

lemma MV4_swap34 (x1 x2 x3 x4 : Cap5) : MV4 x1 x2 x3 x4 = MV4 x1 x2 x4 x3 := by
  unfold MV4; rw [MV4Z_swap34]

lemma MV4Z_add_left (x y x2 x3 x4 : Cap5) :
    MV4Z (addCap5 x y) x2 x3 x4 = MV4Z x x2 x3 x4 + MV4Z y x2 x3 x4 := by
  unfold MV4Z addCap5; push_cast; ring

lemma MV4Z_scale_left (n : ℕ) (x1 x2 x3 x4 : Cap5) :
    MV4Z (scaleCap5 n x1) x2 x3 x4 = (n : ℤ) * MV4Z x1 x2 x3 x4 := by
  unfold MV4Z scaleCap5; push_cast; ring

lemma MV4_add_left (x y x2 x3 x4 : Cap5) :
    MV4 (addCap5 x y) x2 x3 x4 = MV4 x x2 x3 x4 + MV4 y x2 x3 x4 := by
  unfold MV4; rw [MV4Z_add_left]; push_cast; ring

lemma MV4_scale_left (n : ℕ) (x1 x2 x3 x4 : Cap5) :
    MV4 (scaleCap5 n x1) x2 x3 x4 = (n : ℚ) * MV4 x1 x2 x3 x4 := by
  unfold MV4; rw [MV4Z_scale_left]; push_cast; ring

lemma MV4Z_nonneg {x1 x2 x3 x4 : Cap5}
    (h1 : Chamber5 x1) (h2 : Chamber5 x2) (h3 : Chamber5 x3) (h4 : Chamber5 x4) :
    0 ≤ MV4Z x1 x2 x3 x4 := by
  unfold MV4Z
  have hb1 : (x1.2.1 : ℤ) ≤ x1.1 := Int.ofNat_le.mpr h1
  have hb2 : (x2.2.1 : ℤ) ≤ x2.1 := Int.ofNat_le.mpr h2
  have hb3 : (x3.2.1 : ℤ) ≤ x3.1 := Int.ofNat_le.mpr h3
  have hb4 : (x4.2.1 : ℤ) ≤ x4.1 := Int.ofNat_le.mpr h4
  have hj1 : (0 : ℤ) ≤ x1.2.1 := Int.natCast_nonneg _
  have hj2 : (0 : ℤ) ≤ x2.2.1 := Int.natCast_nonneg _
  have hj3 : (0 : ℤ) ≤ x3.2.1 := Int.natCast_nonneg _
  have hj4 : (0 : ℤ) ≤ x4.2.1 := Int.natCast_nonneg _
  have h12 : 0 ≤ (x1.1 - x1.2.1 : ℤ) * x2.2.1 * x3.2.1 * x4.2.1 := by positivity
  have h22 : 0 ≤ (x2.1 - x2.2.1 : ℤ) * x1.2.1 * x3.2.1 * x4.2.1 := by positivity
  have h32 : 0 ≤ (x3.1 - x3.2.1 : ℤ) * x1.2.1 * x2.2.1 * x4.2.1 := by positivity
  have h42 : 0 ≤ (x4.1 - x4.2.1 : ℤ) * x1.2.1 * x2.2.1 * x3.2.1 := by positivity
  have hjj : 0 ≤ (x1.2.1 : ℤ) * x2.2.1 * x3.2.1 * x4.2.1 := by positivity
  linarith

lemma MV4_nonneg {x1 x2 x3 x4 : Cap5}
    (h1 : Chamber5 x1) (h2 : Chamber5 x2) (h3 : Chamber5 x3) (h4 : Chamber5 x4) :
    0 ≤ MV4 x1 x2 x3 x4 := by
  unfold MV4
  have h := MV4Z_nonneg h1 h2 h3 h4
  have hq : (0 : ℚ) ≤ (MV4Z x1 x2 x3 x4 : ℚ) := by exact_mod_cast h
  linarith

lemma MV4Z_mono_left {x y x2 x3 x4 : Cap5}
    (hx : Chamber5 x) (hy : Chamber5 y)
    (h2 : Chamber5 x2) (h3 : Chamber5 x3) (h4 : Chamber5 x4) (hle : leCap5 x y) :
    MV4Z x x2 x3 x4 ≤ MV4Z y x2 x3 x4 := by
  unfold MV4Z
  have hdb : (0 : ℤ) ≤ (y.1 : ℤ) - x.1 := Int.sub_nonneg.mpr (Int.ofNat_le.mpr hle.1)
  have hdj : (0 : ℤ) ≤ (y.2.1 : ℤ) - x.2.1 := Int.sub_nonneg.mpr (Int.ofNat_le.mpr hle.2.1)
  have ha2 : (0 : ℤ) ≤ (x2.1 : ℤ) - x2.2.1 := by unfold Chamber5 at h2; omega
  have ha3 : (0 : ℤ) ≤ (x3.1 : ℤ) - x3.2.1 := by unfold Chamber5 at h3; omega
  have ha4 : (0 : ℤ) ≤ (x4.1 : ℤ) - x4.2.1 := by unfold Chamber5 at h4; omega
  have hj2 : (0 : ℤ) ≤ x2.2.1 := Int.natCast_nonneg _
  have hj3 : (0 : ℤ) ≤ x3.2.1 := Int.natCast_nonneg _
  have hj4 : (0 : ℤ) ≤ x4.2.1 := Int.natCast_nonneg _
  have h_id :
      (6 * ((y.1 : ℤ) * x2.2.1 * x3.2.1 * x4.2.1 + x2.1 * y.2.1 * x3.2.1 * x4.2.1 +
            x3.1 * y.2.1 * x2.2.1 * x4.2.1 + x4.1 * y.2.1 * x2.2.1 * x3.2.1) -
        11 * y.2.1 * x2.2.1 * x3.2.1 * x4.2.1) -
      (6 * ((x.1 : ℤ) * x2.2.1 * x3.2.1 * x4.2.1 + x2.1 * x.2.1 * x3.2.1 * x4.2.1 +
            x3.1 * x.2.1 * x2.2.1 * x4.2.1 + x4.1 * x.2.1 * x2.2.1 * x3.2.1) -
        11 * x.2.1 * x2.2.1 * x3.2.1 * x4.2.1) =
      6 * ((y.1 : ℤ) - x.1) * x2.2.1 * x3.2.1 * x4.2.1 +
      ((y.2.1 : ℤ) - x.2.1) * (
        6 * ((x2.1 : ℤ) - x2.2.1) * x3.2.1 * x4.2.1 +
        6 * ((x3.1 : ℤ) - x3.2.1) * x2.2.1 * x4.2.1 +
        6 * ((x4.1 : ℤ) - x4.2.1) * x2.2.1 * x3.2.1 +
        7 * (x2.2.1 : ℤ) * x3.2.1 * x4.2.1) := by ring
  have hpos : 0 ≤
      6 * ((y.1 : ℤ) - x.1) * x2.2.1 * x3.2.1 * x4.2.1 +
      ((y.2.1 : ℤ) - x.2.1) * (
        6 * ((x2.1 : ℤ) - x2.2.1) * x3.2.1 * x4.2.1 +
        6 * ((x3.1 : ℤ) - x3.2.1) * x2.2.1 * x4.2.1 +
        6 * ((x4.1 : ℤ) - x4.2.1) * x2.2.1 * x3.2.1 +
        7 * (x2.2.1 : ℤ) * x3.2.1 * x4.2.1) := by positivity
  have _ := hx; have _ := hy
  linarith

lemma MV4_mono_left {x y x2 x3 x4 : Cap5}
    (hx : Chamber5 x) (hy : Chamber5 y)
    (h2 : Chamber5 x2) (h3 : Chamber5 x3) (h4 : Chamber5 x4) (hle : leCap5 x y) :
    MV4 x x2 x3 x4 ≤ MV4 y x2 x3 x4 := by
  unfold MV4
  have h := MV4Z_mono_left hx hy h2 h3 h4 hle
  have hq : (MV4Z x x2 x3 x4 : ℚ) ≤ (MV4Z y x2 x3 x4 : ℚ) := by exact_mod_cast h
  linarith

lemma MV4_mono {x1 x2 x3 x4 y1 y2 y3 y4 : Cap5}
    (hx1 : Chamber5 x1) (hx2 : Chamber5 x2) (hx3 : Chamber5 x3) (hx4 : Chamber5 x4)
    (hy1 : Chamber5 y1) (hy2 : Chamber5 y2) (hy3 : Chamber5 y3) (hy4 : Chamber5 y4)
    (h1 : leCap5 x1 y1) (h2 : leCap5 x2 y2) (h3 : leCap5 x3 y3) (h4 : leCap5 x4 y4) :
    MV4 x1 x2 x3 x4 ≤ MV4 y1 y2 y3 y4 := by
  have s1 := MV4_mono_left hx1 hy1 hx2 hx3 hx4 h1
  have s2 : MV4 y1 x2 x3 x4 ≤ MV4 y1 y2 x3 x4 := by
    rw [MV4_swap12 y1 x2, MV4_swap12 y1 y2]; exact MV4_mono_left hx2 hy2 hy1 hx3 hx4 h2
  have s3 : MV4 y1 y2 x3 x4 ≤ MV4 y1 y2 y3 x4 := by
    rw [MV4_swap23 y1 y2 x3, MV4_swap12 y1 x3, MV4_swap23 y1 y2 y3, MV4_swap12 y1 y3]
    exact MV4_mono_left hx3 hy3 hy1 hy2 hx4 h3
  have s4 : MV4 y1 y2 y3 x4 ≤ MV4 y1 y2 y3 y4 := by
    rw [MV4_swap34 y1 y2 y3 x4, MV4_swap23 y1 y2 x4, MV4_swap12 y1 x4,
        MV4_swap34 y1 y2 y3 y4, MV4_swap23 y1 y2 y4, MV4_swap12 y1 y4]
    exact MV4_mono_left hx4 hy4 hy1 hy2 hy3 h4
  linarith

lemma J5_nonneg {x : Cap5} (hx : Chamber5 x) : 0 ≤ J5 x :=
  MV4_nonneg hx hx hx hx

lemma J5_mono {x y : Cap5} (hx : Chamber5 x) (hy : Chamber5 y) (hle : leCap5 x y) :
    J5 x ≤ J5 y :=
  MV4_mono hx hx hx hx hy hy hy hy hle hle hle hle

lemma J5_superadd {x y : Cap5} (hx : Chamber5 x) (hy : Chamber5 y) :
    J5 x + J5 y ≤ J5 (addCap5 x y) := by
  have h1 : MV4 (addCap5 x y) (addCap5 x y) (addCap5 x y) (addCap5 x y) =
      MV4 x (addCap5 x y) (addCap5 x y) (addCap5 x y) +
      MV4 y (addCap5 x y) (addCap5 x y) (addCap5 x y) := MV4_add_left _ _ _ _ _
  have hxy := chamber5_add hx hy
  have hlx : leCap5 x (addCap5 x y) := by
    unfold leCap5 addCap5; exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  have hly : leCap5 y (addCap5 x y) := by
    unfold leCap5 addCap5; exact ⟨Nat.le_add_left _ _, Nat.le_add_left _ _, Nat.le_add_left _ _, Nat.le_add_left _ _⟩
  have mx := MV4_mono hx hx hx hx hx hxy hxy hxy (leCap5_refl x) hlx hlx hlx
  have my := MV4_mono hy hy hy hy hy hxy hxy hxy (leCap5_refl y) hly hly hly
  unfold J5; linarith

lemma I5_nonneg {c0 c1 c2 c3 c4 : Class5}
    (h0 : Chamber5 c0.1) (h1 : Chamber5 c1.1) (h2 : Chamber5 c2.1)
    (h3 : Chamber5 c3.1) (h4 : Chamber5 c4.1) :
    0 ≤ I5 c0 c1 c2 c3 c4 := by
  unfold I5
  have m0 := MV4_nonneg h1 h2 h3 h4
  have m1 := MV4_nonneg h0 h2 h3 h4
  have m2 := MV4_nonneg h0 h1 h3 h4
  have m3 := MV4_nonneg h0 h1 h2 h4
  have m4 := MV4_nonneg h0 h1 h2 h3
  positivity

/-! ### Section 2: 6-Scaled Greedy Minkowski Additivity and Exact Ehrhart Polynomial -/

/-- Exact Minkowski additivity of `Support5BJ4` whenever `6 ∣ J1` and `6 ∣ J2` and `J_i ≤ B_i`. -/
lemma Support5BJ4_add_of_dvd6 {B1 B2 k1 k2 : ℕ} (h1 : 6 * k1 ≤ B1) (h2 : 6 * k2 ≤ B2) :
    Support5BJ4 B1 (6 * k1) + Support5BJ4 B2 (6 * k2) =
      Support5BJ4 (B1 + B2) (6 * (k1 + k2)) := by
  ext m
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    simp only [Support5BJ4, Set.mem_ofPred_eq, Finsupp.add_apply] at hx hy ⊢
    omega
  · intro hm
    simp only [Support5BJ4, Set.mem_ofPred_eq] at hm
    let d1 := min (m 3) (2 * k1)
    let d2 := m 3 - d1
    let w1 := 6 * k1 - 3 * d1
    let w2 := 6 * k2 - 3 * d2
    have hd : d1 + d2 = m 3 ∧ 3 * d1 ≤ 6 * k1 ∧ 3 * d2 ≤ 6 * k2 := by
      dsimp only [d1, d2]; omega
    have hpar : w1 % 2 = 0 ∨ w2 % 2 = 0 := by
      dsimp only [w1, w2, d1, d2]; omega
    have hc_le : m 2 ≤ w1 / 2 + w2 / 2 := by
      dsimp only [w1, w2] at hpar ⊢; omega
    let c1 := min (m 2) (w1 / 2)
    let c2 := m 2 - c1
    have hc : c1 + c2 = m 2 ∧ 2 * c1 ≤ w1 ∧ 2 * c2 ≤ w2 := by
      dsimp only [c1, c2]; omega
    let b1 := min (m 1) (w1 - 2 * c1)
    let b2 := m 1 - b1
    have hb : b1 + b2 = m 1 ∧ b1 + 2 * c1 ≤ w1 ∧ b2 + 2 * c2 ≤ w2 := by
      dsimp only [b1, b2, w1, w2] at *; omega
    have ha_le : m 0 ≤ (B1 - (b1 + c1 + d1)) + (B2 - (b2 + c2 + d2)) := by
      dsimp only [w1, w2] at *; omega
    let a1 := min (m 0) (B1 - (b1 + c1 + d1))
    let a2 := m 0 - a1
    let v1 : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![a1, b1, c1, d1]
    let v2 : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![a2, b2, c2, d2]
    refine ⟨v1, ?_, v2, ?_, ?_⟩
    · change a1 + b1 + c1 + d1 ≤ B1 ∧ b1 + 2 * c1 + 3 * d1 ≤ 6 * k1
      dsimp only [a1, w1] at *; omega
    · change a2 + b2 + c2 + d2 ≤ B2 ∧ b2 + 2 * c2 + 3 * d2 ≤ 6 * k2
      dsimp only [a2, a1, w2] at *; omega
    · ext i
      fin_cases i
      · change a1 + a2 = m 0; dsimp only [a1, a2]; omega
      · change b1 + b2 = m 1; dsimp only [b1, b2]; omega
      · change c1 + c2 = m 2; dsimp only [c1, c2]; omega
      · change d1 + d2 = m 3; dsimp only [d1, d2]; omega

lemma Support5BJ_add_of_dvd6 {B1 B2 k1 k2 A1 A2 : ℕ} (h1 : 6 * k1 ≤ B1) (h2 : 6 * k2 ≤ B2) :
    Support5BJ B1 (6 * k1) A1 + Support5BJ B2 (6 * k2) A2 =
      Support5BJ (B1 + B2) (6 * (k1 + k2)) (A1 + A2) := by
  ext m
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    simp only [Support5BJ, Set.mem_ofPred_eq, Finsupp.add_apply] at hx hy ⊢
    omega
  · intro hm
    simp only [Support5BJ, Set.mem_ofPred_eq] at hm
    let m4 : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => m i.castSucc
    have hm4 : m4 ∈ Support5BJ4 (B1 + B2) (6 * (k1 + k2)) := by
      simpa [Support5BJ4, m4] using hm.2
    rw [← Support5BJ4_add_of_dvd6 h1 h2] at hm4
    obtain ⟨x4, hx4, y4, hy4, hxy4⟩ := hm4
    let e1 := min (m 4) A1
    let e2 := m 4 - e1
    let x : Fin 5 →₀ ℕ := Finsupp.equivFunOnFinite.symm (Fin.snoc (fun i => x4 i) e1)
    let y : Fin 5 →₀ ℕ := Finsupp.equivFunOnFinite.symm (Fin.snoc (fun i => y4 i) e2)
    refine ⟨x, ?_, y, ?_, ?_⟩
    · exact ⟨by change e1 ≤ A1; simp [e1],
        by change x4 0 + x4 1 + x4 2 + x4 3 ≤ B1; exact hx4.1,
        by change x4 1 + 2 * x4 2 + 3 * x4 3 ≤ 6 * k1; exact hx4.2⟩
    · exact ⟨by change e2 ≤ A2; dsimp only [e1, e2]; omega,
        by change y4 0 + y4 1 + y4 2 + y4 3 ≤ B2; exact hy4.1,
        by change y4 1 + 2 * y4 2 + 3 * y4 3 ≤ 6 * k2; exact hy4.2⟩
    · ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · change e1 + e2 = m (Fin.last 4); have hm4 : m (Fin.last 4) = m 4 := rfl; rw [hm4]; dsimp only [e1, e2]; omega
      · have hj := congrArg (fun s : Fin 4 →₀ ℕ => s j) hxy4
        simpa [x, y, m4] using hj

lemma Support5BJ_zero : Support5BJ 0 0 0 = 0 := by
  ext m; rw [Set.mem_zero]
  constructor
  · intro hm
    ext i; fin_cases i <;> (simp only [Support5BJ, Set.mem_ofPred_eq] at hm; simp; omega)
  · rintro rfl; simp [Support5BJ]

lemma Support5BJ_nsmul_of_dvd6 {B k A : ℕ} (h : 6 * k ≤ B) (n : ℕ) :
    n • Support5BJ B (6 * k) A = Support5BJ (n * B) (6 * (n * k)) (n * A) := by
  induction n with
  | zero => simpa using Support5BJ_zero.symm
  | succ n ih =>
    rw [succ_nsmul, ih, Support5BJ_add_of_dvd6 (by linarith [Nat.mul_le_mul_left n h]) h]
    congr 1 <;> ring

/-! #### Exact Ehrhart Lattice Count of `Support5BJ4 B (6 * k)` -/

private def D0Count (m : ℕ) : ℕ := ∑ c ∈ Finset.range (m / 2 + 1), (m - 2 * c + 1)
private def D1Sum (m : ℕ) : ℕ :=
  ∑ c ∈ Finset.range (m / 2 + 1), ((m - 2 * c + 1) * (m - 2 * c) / 2 + c * (m - 2 * c + 1))

private lemma D0Count_even (m : ℕ) : D0Count (2 * m) = (m + 1) ^ 2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hdiv : 2 * (m + 1) / 2 = m + 1 := by omega
    unfold D0Count at ih ⊢
    rw [hdiv, Finset.sum_range_succ']
    have hdiv0 : 2 * m / 2 = m := by omega
    rw [hdiv0] at ih
    have hshift : ∑ c ∈ Finset.range (m + 1), (2 * (m + 1) - 2 * (c + 1) + 1) =
        ∑ c ∈ Finset.range (m + 1), (2 * m - 2 * c + 1) :=
      Finset.sum_congr rfl fun c _ => by omega
    rw [hshift, ih]; simp only [mul_zero, Nat.sub_zero]; ring

private lemma D0Count_odd (m : ℕ) : D0Count (2 * m + 1) = (m + 1) * (m + 2) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hdiv : (2 * (m + 1) + 1) / 2 = m + 1 := by omega
    unfold D0Count at ih ⊢
    rw [hdiv, Finset.sum_range_succ']
    have hdiv0 : (2 * m + 1) / 2 = m := by omega
    rw [hdiv0] at ih
    have hshift : ∑ c ∈ Finset.range (m + 1), (2 * (m + 1) + 1 - 2 * (c + 1) + 1) =
        ∑ c ∈ Finset.range (m + 1), (2 * m + 1 - 2 * c + 1) :=
      Finset.sum_congr rfl fun c _ => by omega
    rw [hshift, ih]; simp only [mul_zero, Nat.sub_zero]; ring

private lemma two_mul_D1Sum_term (M c : ℕ) :
    2 * ((M + 1) * M / 2 + c * (M + 1)) = (M + 1) * (M + 2 * c) := by
  have hev : 2 ∣ (M + 1) * M := by
    rcases Nat.even_or_odd M with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨(M + 1) * t, by rw [ht]; ring⟩
    · exact ⟨(t + 1) * M, by rw [ht]; ring⟩
  rw [mul_add, Nat.mul_div_cancel' hev]; ring

private lemma D1Sum_even (m : ℕ) : 2 * D1Sum (2 * m) = 2 * m * (m + 1) ^ 2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    unfold D1Sum at ih ⊢
    rw [show 2 * (m + 1) / 2 = m + 1 by omega, Finset.mul_sum]
    simp_rw [two_mul_D1Sum_term]
    rw [Finset.sum_range_succ']
    rw [show 2 * m / 2 = m by omega, Finset.mul_sum] at ih
    simp_rw [two_mul_D1Sum_term] at ih
    have hshift : ∑ c ∈ Finset.range (m + 1),
        (2 * (m + 1) - 2 * (c + 1) + 1) * (2 * (m + 1) - 2 * (c + 1) + 2 * (c + 1)) =
        (∑ c ∈ Finset.range (m + 1), (2 * m - 2 * c + 1) * (2 * m - 2 * c + 2 * c)) +
        2 * D0Count (2 * m) := by
      unfold D0Count
      rw [show 2 * m / 2 = m by omega, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hcm : c ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
      have h1 : 2 * (m + 1) - 2 * (c + 1) = 2 * m - 2 * c := by omega
      rw [h1]; ring
    rw [hshift, ih, D0Count_even]; simp only [mul_zero, Nat.sub_zero, add_zero]; ring

private lemma D1Sum_odd (m : ℕ) : 2 * D1Sum (2 * m + 1) = (m + 1) * (m + 2) * (2 * m + 1) := by
  induction m with
  | zero => decide
  | succ m ih =>
    unfold D1Sum at ih ⊢
    rw [show (2 * (m + 1) + 1) / 2 = m + 1 by omega, Finset.mul_sum]
    simp_rw [two_mul_D1Sum_term]
    rw [Finset.sum_range_succ']
    rw [show (2 * m + 1) / 2 = m by omega, Finset.mul_sum] at ih
    simp_rw [two_mul_D1Sum_term] at ih
    have hshift : ∑ c ∈ Finset.range (m + 1),
        (2 * (m + 1) + 1 - 2 * (c + 1) + 1) * (2 * (m + 1) + 1 - 2 * (c + 1) + 2 * (c + 1)) =
        (∑ c ∈ Finset.range (m + 1), (2 * m + 1 - 2 * c + 1) * (2 * m + 1 - 2 * c + 2 * c)) +
        2 * D0Count (2 * m + 1) := by
      unfold D0Count
      rw [show (2 * m + 1) / 2 = m by omega, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hcm : c ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
      have h1 : 2 * (m + 1) + 1 - 2 * (c + 1) = 2 * m + 1 - 2 * c := by omega
      rw [h1]; ring
    rw [hshift, ih, D0Count_odd]; simp only [mul_zero, Nat.sub_zero, add_zero]; ring

private def S0Count (n : ℕ) : ℕ :=
  ∑ d ∈ Finset.range (n / 3 + 1), D0Count (n - 3 * d)

private def S1Sum (n : ℕ) : ℕ :=
  ∑ d ∈ Finset.range (n / 3 + 1), (D1Sum (n - 3 * d) + d * D0Count (n - 3 * d))

private lemma S0Count_add6 (n : ℕ) : S0Count (n + 6) = S0Count n + D0Count (n + 6) + D0Count (n + 3) := by
  unfold S0Count
  rw [show (n + 6) / 3 = n / 3 + 2 by omega, Finset.sum_range_succ', Finset.sum_range_succ']
  have hshift : ∑ d ∈ Finset.range (n / 3 + 1), D0Count (n + 6 - 3 * (d + 1 + 1)) =
      ∑ d ∈ Finset.range (n / 3 + 1), D0Count (n - 3 * d) :=
    Finset.sum_congr rfl fun d _ => by congr 1; omega
  rw [hshift]
  have h0 : n + 6 - 3 * 0 = n + 6 := by omega
  have h1 : n + 6 - 3 * 1 = n + 3 := by omega
  rw [h0, h1]; ring

private lemma S1Sum_add6 (n : ℕ) :
    S1Sum (n + 6) = S1Sum n + 2 * S0Count n + D1Sum (n + 6) + D1Sum (n + 3) + D0Count (n + 3) := by
  unfold S1Sum S0Count
  rw [show (n + 6) / 3 = n / 3 + 2 by omega, Finset.sum_range_succ', Finset.sum_range_succ']
  have hshift : ∑ d ∈ Finset.range (n / 3 + 1),
      (D1Sum (n + 6 - 3 * (d + 1 + 1)) + (d + 1 + 1) * D0Count (n + 6 - 3 * (d + 1 + 1))) =
      (∑ d ∈ Finset.range (n / 3 + 1), (D1Sum (n - 3 * d) + d * D0Count (n - 3 * d))) +
      2 * (∑ d ∈ Finset.range (n / 3 + 1), D0Count (n - 3 * d)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hsub : n + 6 - 3 * (d + 1 + 1) = n - 3 * d := by omega
    rw [hsub]; ring
  rw [hshift]
  have h0 : n + 6 - 3 * 0 = n + 6 := by omega
  have h1 : n + 6 - 3 * 1 = n + 3 := by omega
  rw [h0, h1]; ring

private lemma S0_S1_closed (k : ℕ) :
    2 * S0Count (6 * k) = 12 * k ^ 3 + 21 * k ^ 2 + 11 * k + 2 ∧
    2 * S1Sum (6 * k) = 33 * k ^ 4 + 59 * k ^ 3 + 32 * k ^ 2 + 6 * k := by
  induction k with
  | zero => exact ⟨by decide, by decide⟩
  | succ k ih =>
    have h6 : 6 * (k + 1) = 6 * k + 6 := by ring
    rw [h6, S0Count_add6, S1Sum_add6]
    have hd0a : D0Count (6 * k + 6) = (3 * k + 4) ^ 2 := by
      simpa [show 2 * (3 * k + 3) = 6 * k + 6 by ring] using D0Count_even (3 * k + 3)
    have hd0b : D0Count (6 * k + 3) = (3 * k + 2) * (3 * k + 3) := by
      simpa [show 2 * (3 * k + 1) + 1 = 6 * k + 3 by ring] using D0Count_odd (3 * k + 1)
    have hd1a : 2 * D1Sum (6 * k + 6) = 2 * (3 * k + 3) * (3 * k + 4) ^ 2 := by
      simpa [show 2 * (3 * k + 3) = 6 * k + 6 by ring] using D1Sum_even (3 * k + 3)
    have hd1b : 2 * D1Sum (6 * k + 3) = (3 * k + 2) * (3 * k + 3) * (6 * k + 3) := by
      simpa [show 2 * (3 * k + 1) + 1 = 6 * k + 3 by ring] using D1Sum_odd (3 * k + 1)
    constructor <;> linarith [ih.1, ih.2, hd0a, hd0b, hd1a, hd1b]

private lemma card_Support5BJ4_eq_S0_S1 {B n : ℕ} (h : n ≤ B) :
    (Support5BJ4 B n).ncard + S1Sum n = (B + 1) * S0Count n := by
  classical
  let T : Finset (ℕ × ℕ × ℕ) :=
    (Finset.range (n / 3 + 1)).biUnion fun d =>
      (Finset.range ((n - 3 * d) / 2 + 1)).biUnion fun c =>
        (Finset.range (n - 3 * d - 2 * c + 1)).image fun b => (b, c, d)
  let F : Finset (Fin 4 →₀ ℕ) :=
    T.biUnion fun p =>
      (Finset.range (B + 1 - (p.1 + p.2.1 + p.2.2))).image fun a =>
        Finsupp.equivFunOnFinite.symm ![a, p.1, p.2.1, p.2.2]
  have hT_mem : ∀ p : ℕ × ℕ × ℕ, p ∈ T ↔ p.1 + 2 * p.2.1 + 3 * p.2.2 ≤ n := by
    rintro ⟨b, c, d⟩
    simp only [T, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨d', hd', c', hc', b', hb', rfl, rfl, rfl⟩; omega
    · intro hle
      exact ⟨d, by omega, c, by omega, b, by omega, rfl, rfl, rfl⟩
  have hF_eq : Support5BJ4 B n = (F : Set (Fin 4 →₀ ℕ)) := by
    ext m
    simp only [Support5BJ4, Set.mem_ofPred_eq, Finset.mem_coe, F, Finset.mem_biUnion,
      Finset.mem_image, Finset.mem_range, hT_mem]
    constructor
    · rintro ⟨hmB, hmn⟩
      refine ⟨(m 1, m 2, m 3), hmn, m 0, by dsimp only; omega, ?_⟩
      ext i; fin_cases i <;> simp
    · rintro ⟨⟨b, c, d⟩, hle, a, ha, rfl⟩
      dsimp only at hle ha
      change a + b + c + d ≤ B ∧ b + 2 * c + 3 * d ≤ n
      omega
  have hF_card : F.card = ∑ p ∈ T, (B + 1 - (p.1 + p.2.1 + p.2.2)) := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.card_image_of_injective, Finset.card_range]
      intro a1 a2 heq
      have := congrArg (fun s : Fin 4 →₀ ℕ => s 0) heq
      simpa using this
    · intro p _ q _ hpq
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      obtain ⟨a1, _, rfl⟩ := Finset.mem_image.mp hm1
      obtain ⟨a2, _, heq⟩ := Finset.mem_image.mp hm2
      apply hpq
      have h1 : q.1 = p.1 := congrArg (fun s : Fin 4 →₀ ℕ => s 1) heq
      have h2 : q.2.1 = p.2.1 := congrArg (fun s : Fin 4 →₀ ℕ => s 2) heq
      have h3 : q.2.2 = p.2.2 := congrArg (fun s : Fin 4 →₀ ℕ => s 3) heq
      exact Prod.ext h1.symm (Prod.ext h2.symm h3.symm)
  have hT_card : T.card = S0Count n := by
    unfold S0Count D0Count
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h' => (Prod.mk.inj h').1), Finset.card_range]
      · intro c1 _ c2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
        obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp2
        exact hne (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
    · intro d1 _ d2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨c1, _, hp1'⟩ := Finset.mem_biUnion.mp hp1
      obtain ⟨b1, _, rfl⟩ := Finset.mem_image.mp hp1'
      obtain ⟨c2, _, hp2'⟩ := Finset.mem_biUnion.mp hp2
      obtain ⟨b2, _, heq⟩ := Finset.mem_image.mp hp2'
      exact hne (Prod.mk.inj (Prod.mk.inj heq).2).2.symm
  have hT_sum : ∑ p ∈ T, (p.1 + p.2.1 + p.2.2) = S1Sum n := by
    unfold S1Sum D1Sum D0Count
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_biUnion]
      · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_image (fun _ _ _ _ h' => (Prod.mk.inj h').1)]
        let M := n - 3 * d - 2 * c
        have hsum_b : ∑ b ∈ Finset.range (M + 1), (b + c + d) =
            (M + 1) * M / 2 + c * (M + 1) + d * (M + 1) := by
          have hs : ∑ b ∈ Finset.range (M + 1), (b + c + d) =
              (∑ b ∈ Finset.range (M + 1), b) + ∑ _b ∈ Finset.range (M + 1), (c + d) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun b _ => by ring
          rw [hs, Finset.sum_range_id, Nat.add_sub_cancel, Finset.sum_const, Finset.card_range, smul_eq_mul]
          ring
        simpa [M] using hsum_b
      · intro c1 _ c2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
        obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp2
        exact hne (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
    · intro d1 _ d2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨c1, _, hp1'⟩ := Finset.mem_biUnion.mp hp1
      obtain ⟨b1, _, rfl⟩ := Finset.mem_image.mp hp1'
      obtain ⟨c2, _, hp2'⟩ := Finset.mem_biUnion.mp hp2
      obtain ⟨b2, _, heq⟩ := Finset.mem_image.mp hp2'
      exact hne (Prod.mk.inj (Prod.mk.inj heq).2).2.symm
  rw [hF_eq, Set.ncard_coe_finset, hF_card, ← hT_sum, ← hT_card, ← Finset.sum_add_distrib]
  calc ∑ p ∈ T, ((B + 1 - (p.1 + p.2.1 + p.2.2)) + (p.1 + p.2.1 + p.2.2))
      = ∑ _p ∈ T, (B + 1) := Finset.sum_congr rfl fun p hp => by
          have hle := (hT_mem p).mp hp; omega
    _ = (B + 1) * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Exact closed-form Ehrhart lattice count of `Support5BJ4 B (6 * k)` for `6 * k ≤ B`. -/
theorem card_Support5BJ4_eq_mul6 {B k : ℕ} (h : 6 * k ≤ B) :
    (2 * (Support5BJ4 B (6 * k)).ncard : ℚ) =
      (12 * (k : ℚ) ^ 3 + 21 * (k : ℚ) ^ 2 + 11 * (k : ℚ) + 2) * (B : ℚ) -
        33 * (k : ℚ) ^ 4 - 47 * (k : ℚ) ^ 3 - 11 * (k : ℚ) ^ 2 + 5 * (k : ℚ) + 2 := by
  have hcard := card_Support5BJ4_eq_S0_S1 h
  have ⟨h0, h1⟩ := S0_S1_closed k
  have hq : (2 * (Support5BJ4 B (6 * k)).ncard : ℚ) + (2 * S1Sum (6 * k) : ℚ) =
      ((B : ℚ) + 1) * (2 * S0Count (6 * k) : ℚ) := by
    have : 2 * (Support5BJ4 B (6 * k)).ncard + 2 * S1Sum (6 * k) =
        (B + 1) * (2 * S0Count (6 * k)) := by linarith
    exact_mod_cast this
  have h0q : (2 * S0Count (6 * k) : ℚ) =
      12 * (k : ℚ) ^ 3 + 21 * (k : ℚ) ^ 2 + 11 * (k : ℚ) + 2 := by exact_mod_cast h0
  have h1q : (2 * S1Sum (6 * k) : ℚ) =
      33 * (k : ℚ) ^ 4 + 59 * (k : ℚ) ^ 3 + 32 * (k : ℚ) ^ 2 + 6 * (k : ℚ) := by exact_mod_cast h1
  rw [h0q, h1q] at hq
  linarith

/-- Product count for `Support5BJ`: `|(Support5BJ B J A)| = (A + 1) * |(Support5BJ4 B J)|`. -/
lemma card_Support5BJ_eq (B J A : ℕ) :
    (Support5BJ B J A).ncard = (A + 1) * (Support5BJ4 B J).ncard := by
  classical
  let e : (Support5BJ4 B J × Fin (A + 1)) ≃ Support5BJ B J A :=
    { toFun := fun p =>
        ⟨Finsupp.equivFunOnFinite.symm (Fin.snoc (fun i => p.1.1 i) p.2.1),
          ⟨by change p.2.1 ≤ A; exact Nat.le_of_lt_succ p.2.2,
           by change p.1.1 0 + p.1.1 1 + p.1.1 2 + p.1.1 3 ≤ B; exact p.1.2.1,
           by change p.1.1 1 + 2 * p.1.1 2 + 3 * p.1.1 3 ≤ J; exact p.1.2.2⟩⟩
      invFun := fun m =>
        (⟨Finsupp.equivFunOnFinite.symm fun i => m.1 i.castSucc, by
            simpa [Support5BJ4] using m.2.2⟩,
         ⟨m.1 4, Nat.lt_succ_of_le m.2.1⟩)
      left_inv := fun ⟨⟨m4, hm4⟩, ⟨a, ha⟩⟩ => by
        apply Prod.ext
        · apply Subtype.ext; ext i; simp
        · apply Fin.ext
          exact Fin.snoc_last (α := fun _ => ℕ) a (fun i => m4 i)
      right_inv := fun ⟨m, hm⟩ => by
        apply Subtype.ext; ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · exact Fin.snoc_last (α := fun _ => ℕ) (m 4) (fun i => m i.castSucc)
        · simp }
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_congr e, Nat.card_prod,
    Nat.card_fin, mul_comm]

/-! #### 4-Simplex Support `SupportSimplex4` / `SupportSimplex5` (for `w > d` Roof2) -/

/-- Total-degree 4-simplex monomial support `{m : Fin 4 →₀ ℕ | m 0 + m 1 + m 2 + m 3 ≤ d}`. -/
def SupportSimplex4 (d : ℕ) : Set (Fin 4 →₀ ℕ) :=
  {m | m 0 + m 1 + m 2 + m 3 ≤ d}

/-- Total-degree 5-variable support `{m : Fin 5 →₀ ℕ | m 4 ≤ A ∧ m 0 + m 1 + m 2 + m 3 ≤ d}`. -/
def SupportSimplex5 (d A : ℕ) : Set (Fin 5 →₀ ℕ) :=
  {m | m 4 ≤ A ∧ m 0 + m 1 + m 2 + m 3 ≤ d}

lemma SupportSimplex4_finite (d : ℕ) : (SupportSimplex4 d).Finite := by
  refine (Finsupp.finite_of_degree_le d).subset fun m hm => ?_
  change m.degree ≤ d; rw [Finsupp.degree_eq_sum, Fin.sum_univ_four]; exact hm

lemma SupportSimplex5_finite (d A : ℕ) : (SupportSimplex5 d A).Finite := by
  refine (Finsupp.finite_of_degree_le (d + A)).subset fun m hm => ?_
  change m.degree ≤ d + A; rw [Finsupp.degree_eq_sum, Fin.sum_univ_five]
  have h1 := hm.1; have h2 := hm.2; omega

instance instFiniteSupportSimplex4 (d : ℕ) : Finite (SupportSimplex4 d) :=
  (SupportSimplex4_finite d).to_subtype
instance instFiniteSupportSimplex5 (d A : ℕ) : Finite (SupportSimplex5 d A) :=
  (SupportSimplex5_finite d A).to_subtype

lemma Support5Cap_subset_Simplex5 (B J C D A : ℕ) :
    Support5Cap B J C D A ⊆ SupportSimplex5 B A :=
  fun _ hm => ⟨hm.1, hm.2.1⟩

lemma SupportSimplex5_add (d1 d2 A1 A2 : ℕ) :
    SupportSimplex5 d1 A1 + SupportSimplex5 d2 A2 = SupportSimplex5 (d1 + d2) (A1 + A2) := by
  ext m
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    simp only [SupportSimplex5, Set.mem_ofPred_eq, Finsupp.add_apply] at hx hy ⊢; omega
  · intro hm
    simp only [SupportSimplex5, Set.mem_ofPred_eq] at hm
    let a1 := min (m 0) d1; let a2 := m 0 - a1
    let b1 := min (m 1) (d1 - a1); let b2 := m 1 - b1
    let c1 := min (m 2) (d1 - a1 - b1); let c2 := m 2 - c1
    let w1 := min (m 3) (d1 - a1 - b1 - c1); let w2 := m 3 - w1
    let e1 := min (m 4) A1; let e2 := m 4 - e1
    refine ⟨Finsupp.equivFunOnFinite.symm ![a1, b1, c1, w1, e1], ?_,
      Finsupp.equivFunOnFinite.symm ![a2, b2, c2, w2, e2], ?_, ?_⟩
    · change e1 ≤ A1 ∧ a1 + b1 + c1 + w1 ≤ d1
      dsimp only [a1, b1, c1, w1, e1]; omega
    · change e2 ≤ A2 ∧ a2 + b2 + c2 + w2 ≤ d2
      dsimp only [a1, a2, b1, b2, c1, c2, w1, w2, e1, e2]; omega
    · ext i; fin_cases i
      · change a1 + a2 = m 0; dsimp only [a1, a2]; omega
      · change b1 + b2 = m 1; dsimp only [b1, b2]; omega
      · change c1 + c2 = m 2; dsimp only [c1, c2]; omega
      · change w1 + w2 = m 3; dsimp only [w1, w2]; omega
      · change e1 + e2 = m 4; dsimp only [e1, e2]; omega

lemma SupportSimplex5_zero : SupportSimplex5 0 0 = 0 := by
  ext m; rw [Set.mem_zero]
  constructor
  · intro hm; ext i; fin_cases i <;> (simp only [SupportSimplex5, Set.mem_ofPred_eq] at hm; simp; omega)
  · rintro rfl; simp [SupportSimplex5]

lemma SupportSimplex5_nsmul (d A n : ℕ) :
    n • SupportSimplex5 d A = SupportSimplex5 (n * d) (n * A) := by
  induction n with
  | zero => simpa using SupportSimplex5_zero.symm
  | succ n ih =>
    rw [succ_nsmul, ih, SupportSimplex5_add]; congr 1 <;> ring

lemma card_SupportSimplex4_eq (d : ℕ) :
    (24 * (SupportSimplex4 d).ncard : ℚ) =
      ((d : ℚ) + 4) * ((d : ℚ) + 3) * ((d : ℚ) + 2) * ((d : ℚ) + 1) := by
  have hcnt : ∀ n : ℕ, 24 * (SupportSimplex4 n).ncard = (n + 4) * (n + 3) * (n + 2) * (n + 1) := by
    intro n
    have hbij : (SupportSimplex4 n).ncard = (n + 4).choose 4 := by
      have hcard_antidiag : ∀ (k m : ℕ),
          ({f : Fin k →₀ ℕ | f.degree ≤ m} : Set (Fin k →₀ ℕ)).ncard = (m + k).choose k := by
        intro k
        induction k with
        | zero =>
          intro m
          have h1 : ({f : Fin 0 →₀ ℕ | f.degree ≤ m} : Set (Fin 0 →₀ ℕ)) = {0} := by
            ext f; simp [Subsingleton.elim f 0]
          rw [h1]; simp
        | succ k ih =>
          intro m
          classical
          let S : Set (Fin (k + 1) →₀ ℕ) := {f | f.degree ≤ m}
          let P : ℕ → Set (Fin (k + 1) →₀ ℕ) := fun j => {f ∈ S | f (Fin.last k) = j}
          have hU : S = ⋃ j ∈ (Finset.range (m + 1) : Set ℕ), P j := by
            ext f; simp only [S, P, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_coe,
              Finset.mem_range]
            constructor
            · intro hf
              have hj : f (Fin.last k) ≤ m := by
                rw [Finsupp.degree_eq_sum] at hf
                exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)).trans hf
              exact ⟨f (Fin.last k), Nat.lt_succ_of_le hj, hf, rfl⟩
            · rintro ⟨_, _, hf, _⟩; exact hf
          have hfin (j : ℕ) : (P j).Finite :=
            (Finsupp.finite_of_degree_le m).subset fun _ hf => hf.1
          have hdisj : (Finset.range (m + 1) : Set ℕ).PairwiseDisjoint P := by
            intro i _ j _ hij
            exact Set.disjoint_left.mpr fun f hi hj => hij (hi.2.symm.trans hj.2)
          have hPj (j : ℕ) (hj : j ≤ m) : (P j).ncard = (m - j + k).choose k := by
            let e : {g : Fin k →₀ ℕ | g.degree ≤ m - j} ≃ P j :=
              { toFun := fun g =>
                  ⟨Finsupp.equivFunOnFinite.symm (Fin.snoc (fun i => g.1 i) j), by
                    have hd : (Finsupp.equivFunOnFinite.symm (Fin.snoc (fun i => g.1 i) j) :
                        Fin (k + 1) →₀ ℕ).degree = g.1.degree + j := by
                      rw [Finsupp.degree_eq_sum, Fin.sum_univ_castSucc, Finsupp.degree_eq_sum]
                      simp
                    exact ⟨by
                        change (Finsupp.equivFunOnFinite.symm (Fin.snoc (fun i => g.1 i) j) :
                            Fin (k + 1) →₀ ℕ).degree ≤ m
                        rw [hd]; have hg : g.1.degree ≤ m - j := g.2; omega,
                      by simp⟩⟩
                invFun := fun f =>
                  ⟨Finsupp.equivFunOnFinite.symm fun i => f.1 i.castSucc, by
                    have hd : f.1.degree =
                        (Finsupp.equivFunOnFinite.symm fun i => f.1 i.castSucc : Fin k →₀ ℕ).degree +
                          f.1 (Fin.last k) := by
                      rw [Finsupp.degree_eq_sum, Fin.sum_univ_castSucc, Finsupp.degree_eq_sum]; rfl
                    have h1 : f.1.degree ≤ m := f.2.1
                    have h2 : f.1 (Fin.last k) = j := f.2.2
                    change (Finsupp.equivFunOnFinite.symm fun i => f.1 i.castSucc : Fin k →₀ ℕ).degree ≤ m - j
                    omega⟩
                left_inv := fun g => by apply Subtype.ext; ext i; simp
                right_inv := fun f => by
                  apply Subtype.ext; ext i
                  refine Fin.lastCases ?_ (fun i' => ?_) i
                  · simp [f.2.2]
                  · simp }
            rw [← Nat.card_coe_set_eq, ← Nat.card_congr e, Nat.card_coe_set_eq, ih (m - j)]
          have hto : (Finset.finite_toSet (Finset.range (m + 1))).toFinset = Finset.range (m + 1) := by
            ext x; simp
          change S.ncard = _
          rw [hU, (Finset.finite_toSet _).ncard_biUnion (fun j _ => hfin j) hdisj,
            finsum_mem_eq_finite_toFinset_sum _ (Finset.finite_toSet _), hto]
          calc ∑ j ∈ Finset.range (m + 1), (P j).ncard
              = ∑ j ∈ Finset.range (m + 1), (m - j + k).choose k :=
                Finset.sum_congr rfl fun j hj => hPj j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
            _ = ∑ t ∈ Finset.range (m + 1), (t + k).choose k := by
                rw [← Finset.sum_range_reflect (fun t => (t + k).choose k) (m + 1)]
                exact Finset.sum_congr rfl fun j _ => by congr 1
            _ = (m + (k + 1)).choose (k + 1) := by
                have hockey : ∀ r : ℕ, ∑ t ∈ Finset.range (r + 1), (t + k).choose k =
                    (r + (k + 1)).choose (k + 1) := by
                  intro r; induction r with
                  | zero => simp
                  | succ r ihr =>
                    rw [Finset.sum_range_succ, ihr,
                      show r + (k + 1) = r + k + 1 by omega,
                      show r + 1 + k = r + k + 1 by omega,
                      show r + 1 + (k + 1) = r + k + 2 by omega,
                      add_comm ((r + k + 1).choose (k + 1)),
                      Nat.choose_succ_succ (r + k + 1) k]
                exact hockey m
      have hset : SupportSimplex4 n = {f : Fin 4 →₀ ℕ | f.degree ≤ n} := by
        ext f; simp only [SupportSimplex4, Set.mem_ofPred_eq, Finsupp.degree_eq_sum, Fin.sum_univ_four]
      rw [hset, hcard_antidiag 4 n]
    rw [hbij]
    have h4 : (4 : ℕ).factorial = 24 := by decide
    have hdesc := Nat.descFactorial_eq_factorial_mul_choose (n + 4) 4
    rw [h4] at hdesc
    rw [← hdesc]
    simp [Nat.descFactorial_succ]
    ring
  exact_mod_cast hcnt d

lemma card_SupportSimplex5_eq (d A : ℕ) :
    (SupportSimplex5 d A).ncard = (A + 1) * (SupportSimplex4 d).ncard := by
  classical
  let e : (SupportSimplex4 d × Fin (A + 1)) ≃ SupportSimplex5 d A :=
    { toFun := fun p =>
        ⟨Finsupp.equivFunOnFinite.symm (Fin.snoc (fun i => p.1.1 i) p.2.1),
          ⟨by change p.2.1 ≤ A; exact Nat.le_of_lt_succ p.2.2,
           by change p.1.1 0 + p.1.1 1 + p.1.1 2 + p.1.1 3 ≤ d; exact p.1.2⟩⟩
      invFun := fun m =>
        (⟨Finsupp.equivFunOnFinite.symm fun i => m.1 i.castSucc, by
            simpa [SupportSimplex4] using m.2.2⟩,
         ⟨m.1 4, Nat.lt_succ_of_le m.2.1⟩)
      left_inv := fun ⟨⟨m4, _⟩, ⟨a, _⟩⟩ => by
        apply Prod.ext
        · apply Subtype.ext; ext i; simp
        · apply Fin.ext
          exact Fin.snoc_last (α := fun _ => ℕ) a (fun i => m4 i)
      right_inv := fun ⟨m, _⟩ => by
        apply Subtype.ext; ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · exact Fin.snoc_last (α := fun _ => ℕ) (m 4) (fun i => m i.castSucc)
        · simp }
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_congr e, Nat.card_prod,
    Nat.card_fin, mul_comm]

/-! ### Section 3: Six-Variable Geometric Ring `GeoJets6`, `ext6`, `DimLE5`, `LengthAt5`, `pointKer5` -/

/-- Six-variable exponent `Fin 6 →₀ ℕ`. -/
abbrev Exponent6 := Fin 6 →₀ ℕ

/-- Six-variable geometric polynomial ring `GeoField[Y, Z, E, W, z, v]`. -/
abbrev GeoJets6 := MvPolynomial (Fin 6) GeoField

/-- Embed 5-variable exponents into `Exponent6` with 6th slot `5` equal to `0`. -/
def emb56Exp : (Fin 5 →₀ ℕ) →+ Exponent6 :=
  Finsupp.mapDomain.addMonoidHom Fin.castSucc

@[simp] lemma emb56Exp_apply_castSucc (m : Fin 5 →₀ ℕ) (i : Fin 5) :
    emb56Exp m i.castSucc = m i := by
  classical
  change (Finsupp.mapDomain Fin.castSucc m) i.castSucc = m i
  rw [Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply, Fin.castSucc_inj]
  by_cases hi : i ∈ m.support
  · rw [Finset.sum_eq_single i (fun b _ hbi => ite_eq_right hbi) (fun h => (h hi).elim),
      ite_eq_left rfl]
  · rw [Finsupp.notMem_support_iff.mp hi]
    exact Finset.sum_eq_zero fun b hb => ite_eq_right (fun (hbi : b = i) => hi (hbi ▸ hb))

@[simp] lemma emb56Exp_apply_last (m : Fin 5 →₀ ℕ) :
    emb56Exp m (Fin.last 5) = 0 := by
  classical
  change (Finsupp.mapDomain Fin.castSucc m) (Fin.last 5) = 0
  exact Finsupp.mapDomain_of_notMem_range m (Fin.last 5) (by
    rintro ⟨i, hi⟩; exact Fin.castSucc_ne_last i hi)

lemma emb56Exp_injective : Function.Injective emb56Exp :=
  Finsupp.mapDomain_injective (Fin.castSucc_injective 5)

lemma emb56Exp_single (i : Fin 5) (n : ℕ) :
    emb56Exp (Finsupp.single i n) = Finsupp.single i.castSucc n :=
  Finsupp.mapDomain_single

/-- Ring homomorphism `Poly5s →+* GeoJets6` extending scalars and renaming `Fin 5 ↪ Fin 6`. -/
def toGeo6 : Poly5s →+* GeoJets6 :=
  (MvPolynomial.rename Fin.castSucc).toRingHom.comp
    (MvPolynomial.map (algebraMap BaseField GeoField))

/-- Projection `GeoJets6 →ₐ[GeoField] MvPolynomial (Fin 5) GeoField` killing `X 5`. -/
def proj65 : GeoJets6 →ₐ[GeoField] MvPolynomial (Fin 5) GeoField :=
  MvPolynomial.aeval (Fin.lastCases (0 : MvPolynomial (Fin 5) GeoField) MvPolynomial.X)

/-- Extension of an ideal of `Poly5s` to `GeoJets6`, killing the dummy 6th slot `X 5`. -/
def ext6 (I : Ideal Poly5s) : Ideal GeoJets6 :=
  I.map toGeo6 ⊔ Ideal.span {MvPolynomial.X (5 : Fin 6)}

lemma proj65_toGeo6 (f : Poly5s) :
    proj65 (toGeo6 f) = MvPolynomial.map (algebraMap BaseField GeoField) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [proj65, toGeo6]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]; congr 1
    simp [toGeo6, proj65, Fin.lastCases_castSucc]

lemma proj65_X_last : proj65 (MvPolynomial.X (5 : Fin 6)) = 0 := by
  change proj65 (MvPolynomial.X (Fin.last 5)) = 0
  rw [proj65, MvPolynomial.aeval_X, Fin.lastCases_last]

lemma proj65_rename (g : MvPolynomial (Fin 5) GeoField) :
    proj65 (MvPolynomial.rename Fin.castSucc g) = g := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [proj65]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp]; congr 1
    simp [proj65, Fin.lastCases_castSucc]

lemma ker_proj65 : RingHom.ker proj65.toRingHom = Ideal.span {MvPolynomial.X (5 : Fin 6)} := by
  apply le_antisymm
  · intro f hf
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hf
    have hsplit : f - MvPolynomial.rename Fin.castSucc (proj65 f) ∈
        Ideal.span {MvPolynomial.X (5 : Fin 6)} := by
      rw [← f.support_sum_monomial_coeff, map_sum, map_sum, ← Finset.sum_sub_distrib]
      refine Ideal.sum_mem _ fun m _ => ?_
      by_cases hm5 : m 5 = 0
      · let m5 : Fin 5 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => m i.castSucc
        have hm_eq : m = emb56Exp m5 := by
          ext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · change m 5 = emb56Exp m5 (Fin.last 5); rw [emb56Exp_apply_last, hm5]
          · simp [m5]
        have hren : MvPolynomial.monomial m (f.coeff m) =
            MvPolynomial.rename Fin.castSucc (MvPolynomial.monomial m5 (f.coeff m)) := by
          rw [MvPolynomial.rename_monomial]
          change MvPolynomial.monomial m (f.coeff m) = MvPolynomial.monomial (emb56Exp m5) (f.coeff m)
          rw [hm_eq]
        rw [hren, proj65_rename, sub_self]; exact Ideal.zero_mem _
      · have hsplitm : m = (m - Finsupp.single (5 : Fin 6) 1) + Finsupp.single (5 : Fin 6) 1 := by
          ext i; by_cases hi : i = 5
          · subst hi; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
          · simp [hi]
        have hmul : MvPolynomial.monomial m (f.coeff m) =
            MvPolynomial.monomial (m - Finsupp.single (5 : Fin 6) 1) (f.coeff m) *
              MvPolynomial.X (5 : Fin 6) := by
          have hX5 : (MvPolynomial.X (5 : Fin 6) : GeoJets6) = MvPolynomial.monomial (Finsupp.single 5 1) 1 := rfl
          rw [hX5, MvPolynomial.monomial_mul_monomial, mul_one, ← hsplitm]
        rw [hmul, map_mul, proj65_X_last, mul_zero, map_zero, sub_zero]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    rwa [hf, map_zero, sub_zero] at hsplit
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact proj65_X_last

lemma mem_ext6_iff (I : Ideal Poly5s) (f : GeoJets6) :
    f ∈ ext6 I ↔ proj65 f ∈ I.map (MvPolynomial.map (algebraMap BaseField GeoField)) := by
  constructor
  · intro hf
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hf
    rw [map_add]
    have hb0 : proj65 b = 0 := RingHom.mem_ker.mp (ker_proj65.symm ▸ hb)
    rw [hb0, add_zero]
    have hmap : (I.map toGeo6).map proj65.toRingHom =
        I.map (MvPolynomial.map (algebraMap BaseField GeoField)) := by
      rw [Ideal.map_map]
      congr 1
      apply MvPolynomial.ringHom_ext
      · intro c; exact proj65_toGeo6 (MvPolynomial.C c)
      · intro i; exact proj65_toGeo6 (MvPolynomial.X i)
    rw [← hmap]; exact Ideal.mem_map_of_mem _ ha
  · intro hf
    let g := MvPolynomial.rename Fin.castSucc (proj65 f)
    have hfg : f - g ∈ Ideal.span {MvPolynomial.X (5 : Fin 6)} := by
      rw [← ker_proj65, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        map_sub, proj65_rename, sub_self]
    have hg : g ∈ I.map toGeo6 := by
      have hmap : (I.map (MvPolynomial.map (algebraMap BaseField GeoField))).map
          (MvPolynomial.rename Fin.castSucc).toRingHom = I.map toGeo6 := by
        rw [Ideal.map_map]; rfl
      rw [← hmap]; exact Ideal.mem_map_of_mem _ hf
    have hfeq : f = g + (f - g) := by ring
    rw [hfeq]; exact Submodule.add_mem_sup hg hfg

lemma ext6_bot : ext6 (⊥ : Ideal Poly5s) = Ideal.span {MvPolynomial.X (5 : Fin 6)} := by
  simp [ext6]

lemma ext6_sup_span (I : Ideal Poly5s) (D : Poly5s) :
    ext6 (I ⊔ Ideal.span {D}) = ext6 I ⊔ Ideal.span {toGeo6 D} := by
  unfold ext6
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, sup_right_comm]

/-- Section ideal `P ⊔ ⟨D⟩` in `GeoJets6`. -/
def sectionIdeal6 (P : Ideal GeoJets6) (D : GeoJets6) : Ideal GeoJets6 :=
  P ⊔ Ideal.span {D}

/-- Krull dimension `≤ d` in `GeoJets6`. -/
def DimLE6 (P : Ideal GeoJets6) (d : ℕ) : Prop :=
  ringKrullDim (GeoJets6 ⧸ P) ≤ ((d : ℕ∞) : WithBot ℕ∞)

/-- Exact Krull dimension `= d` in `GeoJets6`. -/
def OfDim6 (P : Ideal GeoJets6) (d : ℕ) : Prop :=
  ringKrullDim (GeoJets6 ⧸ P) = ((d : ℕ∞) : WithBot ℕ∞)

/-- Local length at a prime ideal in `GeoJets6`. -/
def LengthAt6 (J P : Ideal GeoJets6) (hP : P.IsPrime) : ℕ∞ := by
  let _ := hP
  exact Module.length (Localization.AtPrime P)
    (Localization.AtPrime P ⧸ J.map (algebraMap GeoJets6 (Localization.AtPrime P)))

/-- Component witness for cutting `P` by `D` in `GeoJets6`. -/
structure Component6 (P : Ideal GeoJets6) (D : GeoJets6) (Q : Ideal GeoJets6) (w : ℕ) : Prop where
  minimal : (sectionIdeal6 P D).IsMinimalPrime Q
  length_le : (w : ℕ∞) ≤ LengthAt6 (sectionIdeal6 P D) Q minimal.isPrime

lemma dimLE6_mono {P Q : Ideal GeoJets6} (hPQ : P ≤ Q) {d : ℕ} (h : DimLE6 P d) : DimLE6 Q d :=
  (ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hPQ)).trans h

lemma dimLE6_after_section {P : Ideal GeoJets6} {D : GeoJets6} {d : ℕ}
    (hr : IsLeftRegular (Ideal.Quotient.mk P D)) (h : DimLE6 P (d + 1)) :
    DimLE6 (sectionIdeal6 P D) d := by
  have hle : P ≤ sectionIdeal6 P D := le_sup_left
  let π := Ideal.Quotient.factor hle
  have hπ : π (Ideal.Quotient.mk P D) = 0 := by
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self D)
  have hnd : Ideal.Quotient.mk P D ∈ nonZeroDivisors (GeoJets6 ⧸ P) :=
    mem_nonZeroDivisors_iff_left.mpr fun a ha => hr (ha.trans (mul_zero _).symm)
  have hdrop := ringKrullDim_succ_le_of_surjective π (Ideal.Quotient.factor_surjective hle) hnd hπ
  unfold DimLE6 at h ⊢
  apply ENat.WithBot.add_le_add_one_right_iff.mp
  exact hdrop.trans (by simpa only [Nat.cast_add, Nat.cast_one, WithBot.coe_add, WithBot.coe_one] using h)

lemma local_step6 {H J Q P : Ideal GeoJets6} (hHJ : H ≤ J) (hQ : Q.IsPrime)
    {a : GeoJets6} (ha : ∀ x, x * a ∈ J ↔ x ∈ Q) (hP : H.IsMinimalPrime P) :
    LengthAt6 J P hP.isPrime =
      (if Q = P then 1 else 0) + LengthAt6 (sectionIdeal6 J a) P hP.isPrime := by
  classical
  let _ := hP.isPrime
  let A := Localization.AtPrime P
  let f : GeoJets6 →+* A := algebraMap GeoJets6 A
  have hf := K1_13_7_6_1.length_factor (K1_13_7_6_1.factor_localizes (S := A) P.primeCompl ha)
  change Module.length A (A ⧸ J.map f) = _ + Module.length A (A ⧸ (J ⊔ Ideal.span {a}).map f)
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, hf]
  congr 1
  by_cases h : Q = P
  · subst Q
    rw [ite_eq_left rfl, Localization.AtPrime.map_eq_maximalIdeal]
    have : IsSimpleModule A (A ⧸ IsLocalRing.maximalIdeal A) :=
      isSimpleModule_iff_isCoatom.mpr (IsLocalRing.maximalIdeal.isMaximal A).1
    exact Module.length_eq_one A _
  · rw [ite_eq_right h]
    have hHQ : H ≤ Q := fun x hx => (ha x).mp (J.mul_mem_right _ (hHJ hx))
    have hnot : ¬ Q ≤ P := fun hle => h (hle.antisymm (hP.2 ⟨hQ, hHQ⟩ hle))
    obtain ⟨s, hs, hsp⟩ := Set.not_subset.mp hnot
    have he : Q.map f = ⊤ :=
      (Q.map f).eq_top_of_isUnit_mem (Ideal.mem_map_of_mem f hs)
        (IsLocalization.map_units A (⟨s, hsp⟩ : P.primeCompl))
    rw [he]; exact Module.length_eq_zero

lemma lengthAt6_top (P : Ideal GeoJets6) (hP : P.IsPrime) : LengthAt6 ⊤ P hP = 0 := by
  let _ := hP
  let A := Localization.AtPrime P
  change Module.length A (A ⧸ (⊤ : Ideal GeoJets6).map (algebraMap GeoJets6 A)) = 0
  rw [Ideal.map_top]; exact Module.length_eq_zero

def weight6 (J P : Ideal GeoJets6) : ℕ := by
  classical
  exact if h : P.IsPrime then (LengthAt6 J P h).toNat else 0

lemma weight6_eq {J P : Ideal GeoJets6} (h : P.IsPrime) : weight6 J P = (LengthAt6 J P h).toNat := by
  rw [weight6, dite_eq_left h]

/-- Krull dimension `≤ d` for ideals of `Poly5s` via `ext6`. -/
def DimLE5 (I : Ideal Poly5s) (d : ℕ) : Prop := DimLE6 (ext6 I) d

/-- Exact Krull dimension `= d` for ideals of `Poly5s` via `ext6`. -/
def OfDim5 (I : Ideal Poly5s) (d : ℕ) : Prop := OfDim6 (ext6 I) d

/-- Local length at a prime ideal `P` of `Poly5s`. -/
def LengthAt5 (J P : Ideal Poly5s) (hP : P.IsPrime) : ℕ∞ :=
  let _ := hP
  let A := Localization.AtPrime P
  Module.length A (A ⧸ J.map (algebraMap Poly5s A))

private lemma local_step_poly5 {H J Q P : Ideal Poly5s} (hHJ : H ≤ J) (hQ : Q.IsPrime)
    {a : Poly5s} (ha : ∀ x : Poly5s, x * a ∈ J ↔ x ∈ Q) (hP : H.IsMinimalPrime P) :
    LengthAt5 J P hP.isPrime =
      (if Q = P then 1 else 0) + LengthAt5 (J ⊔ Ideal.span {a}) P hP.isPrime := by
  classical
  let _ := hP.isPrime
  let A := Localization.AtPrime P
  let f : Poly5s →+* A := algebraMap Poly5s A
  have hf := K1_13_7_6_1.length_factor (K1_13_7_6_1.factor_localizes (S := A) P.primeCompl ha)
  change Module.length A (A ⧸ J.map f) = _ + Module.length A (A ⧸ (J ⊔ Ideal.span {a}).map f)
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, hf]
  congr 1
  by_cases h : Q = P
  · subst Q
    rw [ite_eq_left rfl, Localization.AtPrime.map_eq_maximalIdeal]
    have : IsSimpleModule A (A ⧸ IsLocalRing.maximalIdeal A) :=
      isSimpleModule_iff_isCoatom.mpr (IsLocalRing.maximalIdeal.isMaximal A).1
    exact Module.length_eq_one A _
  · rw [ite_eq_right h]
    have hHQ : H ≤ Q := fun x hx => (ha x).mp (J.mul_mem_right _ (hHJ hx))
    have hnot : ¬ Q ≤ P := fun hle => h (hle.antisymm (hP.2 ⟨hQ, hHQ⟩ hle))
    obtain ⟨s, hs, hsp⟩ := Set.not_subset.mp hnot
    have he : Q.map f = ⊤ :=
      (Q.map f).eq_top_of_isUnit_mem (Ideal.mem_map_of_mem f hs)
        (IsLocalization.map_units A (⟨s, hsp⟩ : P.primeCompl))
    rw [he]; exact Module.length_eq_zero

private lemma lengthAt5_top (P : Ideal Poly5s) (hP : P.IsPrime) : LengthAt5 ⊤ P hP = 0 := by
  let _ := hP
  let A := Localization.AtPrime P
  change Module.length A (A ⧸ (⊤ : Ideal Poly5s).map (algebraMap Poly5s A)) = 0
  rw [Ideal.map_top]; exact Module.length_eq_zero

def weight5 (J P : Ideal Poly5s) : ℕ := by
  classical
  exact if h : P.IsPrime then (LengthAt5 J P h).toNat else 0

lemma weight5_eq {J P : Ideal Poly5s} (h : P.IsPrime) :
    weight5 J P = (LengthAt5 J P h).toNat := dite_eq_left h

private noncomputable def basisCoord5 {ιB : Type*} (b : Module.Basis ιB BaseField GeoField)
    (α : ιB) : MvPolynomial (Fin 5) GeoField →ₗ[BaseField] Poly5s where
  toFun p := ∑ m ∈ p.support, MvPolynomial.monomial m (b.repr (p.coeff m) α)
  map_add' p q := by
    classical
    ext m
    have hc (r : MvPolynomial (Fin 5) GeoField) :
        (∑ k ∈ r.support, MvPolynomial.monomial k (b.repr (r.coeff k) α)).coeff m =
          b.repr (r.coeff m) α := by
      rw [MvPolynomial.coeff_sum]; simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
      split_ifs with hm
      · rfl
      · rw [MvPolynomial.notMem_support_iff.mp hm, map_zero, Finsupp.zero_apply]
    have hadd : (p + q).coeff m = p.coeff m + q.coeff m := by rw [AddMonoidAlgebra.coeff_add]; rfl
    change (∑ k ∈ (p + q).support, MvPolynomial.monomial k (b.repr ((p + q).coeff k) α)).coeff m =
      ((∑ k ∈ p.support, MvPolynomial.monomial k (b.repr (p.coeff k) α)) +
        ∑ k ∈ q.support, MvPolynomial.monomial k (b.repr (q.coeff k) α)).coeff m
    rw [hc (p + q), hadd, map_add, Finsupp.add_apply, ← hc p, ← hc q, ← Finsupp.add_apply,
      ← AddMonoidAlgebra.coeff_add]
  map_smul' c p := by
    classical
    ext m
    have hc (r : MvPolynomial (Fin 5) GeoField) :
        (∑ k ∈ r.support, MvPolynomial.monomial k (b.repr (r.coeff k) α)).coeff m =
          b.repr (r.coeff m) α := by
      rw [MvPolynomial.coeff_sum]; simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
      split_ifs with hm
      · rfl
      · rw [MvPolynomial.notMem_support_iff.mp hm, map_zero, Finsupp.zero_apply]
    change (∑ k ∈ (c • p).support, MvPolynomial.monomial k (b.repr ((c • p).coeff k) α)).coeff m =
      (c • ∑ k ∈ p.support, MvPolynomial.monomial k (b.repr (p.coeff k) α)).coeff m
    rw [hc (c • p), MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, hc p, map_smul,
      Finsupp.smul_apply]

private lemma basisCoord5_coeff {ιB : Type*} (b : Module.Basis ιB BaseField GeoField)
    (α : ιB) (p : MvPolynomial (Fin 5) GeoField) (m : Fin 5 →₀ ℕ) :
    (basisCoord5 b α p).coeff m = b.repr (p.coeff m) α := by
  classical
  simp only [basisCoord5, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp hm, map_zero, Finsupp.zero_apply]

private lemma basisCoord5_mul_map {ιB : Type*} (b : Module.Basis ιB BaseField GeoField)
    (α : ιB) (p : MvPolynomial (Fin 5) GeoField) (a : Poly5s) :
    basisCoord5 b α (p * MvPolynomial.map (algebraMap BaseField GeoField) a) =
      basisCoord5 b α p * a := by
  classical
  ext m
  rw [basisCoord5_coeff, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, map_sum,
    Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun xy _ => ?_
  rw [MvPolynomial.coeff_map, mul_comm (p.coeff xy.1), ← Algebra.smul_def, map_smul,
    Finsupp.smul_apply, smul_eq_mul, mul_comm, basisCoord5_coeff]

private lemma basisCoord5_reconstruct {ιB : Type*} (b : Module.Basis ιB BaseField GeoField)
    (p : MvPolynomial (Fin 5) GeoField) :
    ∃ S : Finset ιB,
      p = ∑ α ∈ S, MvPolynomial.C (b α) *
        MvPolynomial.map (algebraMap BaseField GeoField) (basisCoord5 b α p) := by
  classical
  let S : Finset ιB := p.support.biUnion fun m => (b.repr (p.coeff m)).support
  refine ⟨S, ?_⟩
  ext m
  rw [MvPolynomial.coeff_sum]
  have hsum : ∑ α ∈ S, (MvPolynomial.C (b α) *
      MvPolynomial.map (algebraMap BaseField GeoField) (basisCoord5 b α p)).coeff m =
      ∑ α ∈ S, (b.repr (p.coeff m) α) • b α :=
    Finset.sum_congr rfl fun α _ => by
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, basisCoord5_coeff,
        Algebra.smul_def, mul_comm]
  rw [hsum]
  by_cases hm : m ∈ p.support
  · have hsub : (b.repr (p.coeff m)).support ⊆ S :=
      Finset.subset_biUnion_of_mem (fun m => (b.repr (p.coeff m)).support) hm
    rw [← Finset.sum_subset hsub (fun α _ hα => by rw [Finsupp.notMem_support_iff.mp hα, zero_smul])]
    have hrep := b.linearCombination_repr (p.coeff m)
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hrep
    exact hrep.symm
  · rw [MvPolynomial.notMem_support_iff.mp hm, map_zero]; simp

lemma mem_map5_iff_basisCoord5 {ιB : Type*} (b : Module.Basis ιB BaseField GeoField)
    (I : Ideal Poly5s) (p : MvPolynomial (Fin 5) GeoField) :
    p ∈ I.map (MvPolynomial.map (algebraMap BaseField GeoField)) ↔
      ∀ α, basisCoord5 b α p ∈ I := by
  let ι := algebraMap BaseField GeoField
  let Jb : Ideal (MvPolynomial (Fin 5) GeoField) :=
    { carrier := {q | ∀ α, basisCoord5 b α q ∈ I}
      add_mem' := fun {x y} hx hy α => by rw [map_add]; exact I.add_mem (hx α) (hy α)
      zero_mem' := fun α => by simp [map_zero]
      smul_mem' := fun g {x} hx α => by
        obtain ⟨S, hS⟩ := basisCoord5_reconstruct b x
        have hmul : g * x = ∑ β ∈ S, (g * MvPolynomial.C (b β)) *
            MvPolynomial.map ι (basisCoord5 b β x) := by
          conv_lhs => rw [hS]; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun β _ => by ring
        change basisCoord5 b α (g * x) ∈ I
        rw [hmul, map_sum]
        refine I.sum_mem fun β _ => ?_
        rw [basisCoord5_mul_map]; exact I.mul_mem_left _ (hx β) }
  constructor
  · intro hp
    have hle : I.map (MvPolynomial.map ι) ≤ Jb := by
      rw [Ideal.map_le_iff_le_comap]
      intro f hf α
      have h1 := basisCoord5_mul_map b α 1 f; rw [one_mul] at h1
      change basisCoord5 b α (MvPolynomial.map ι f) ∈ I
      rw [h1]; exact I.mul_mem_left _ hf
    exact hle hp
  · intro hα
    obtain ⟨S, hS⟩ := basisCoord5_reconstruct b p
    rw [hS]
    exact Ideal.sum_mem _ fun α _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hα α))

lemma mem_ext6_toGeo6_iff (I : Ideal Poly5s) (f : Poly5s) : toGeo6 f ∈ ext6 I ↔ f ∈ I := by
  rw [mem_ext6_iff, proj65_toGeo6]
  let b := Module.Basis.ofVectorSpace BaseField GeoField
  rw [mem_map5_iff_basisCoord5 b]
  constructor
  · intro h
    have hsupp : (b.repr 1).support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp
      have hrep := b.linearCombination_repr (1 : GeoField)
      rw [Finsupp.linearCombination_apply, Finsupp.sum, hemp, Finset.sum_empty] at hrep
      exact one_ne_zero hrep.symm
    obtain ⟨α, hα⟩ := hsupp
    have hc : b.repr 1 α ≠ 0 := Finsupp.mem_support_iff.mp hα
    have hmem := h α
    have h1 := basisCoord5_mul_map b α 1 f; rw [one_mul] at h1; rw [h1] at hmem
    have hbase : basisCoord5 b α (1 : MvPolynomial (Fin 5) GeoField) = MvPolynomial.C (b.repr 1 α) := by
      ext m; rw [basisCoord5_coeff, MvPolynomial.coeff_one, MvPolynomial.coeff_C]; split_ifs <;> simp
    rw [hbase] at hmem
    have hinv : MvPolynomial.C (b.repr 1 α)⁻¹ * (MvPolynomial.C (b.repr 1 α) * f) = f := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
    rw [← hinv]; exact I.mul_mem_left _ hmem
  · intro hf α
    have h1 := basisCoord5_mul_map b α 1 f; rw [one_mul] at h1; rw [h1]; exact I.mul_mem_left _ hf

lemma ext6_colon {J Q : Ideal Poly5s} {a : Poly5s} (ha : ∀ x : Poly5s, x * a ∈ J ↔ x ∈ Q) :
    ∀ x : GeoJets6, x * toGeo6 a ∈ ext6 J ↔ x ∈ ext6 Q := by
  let b := Module.Basis.ofVectorSpace BaseField GeoField
  intro x
  rw [mem_ext6_iff, mem_ext6_iff, map_mul, proj65_toGeo6,
    mem_map5_iff_basisCoord5 b, mem_map5_iff_basisCoord5 b]
  exact forall_congr' fun α => by rw [basisCoord5_mul_map, ha]

lemma ext6_isLeftRegular {I : Ideal Poly5s} {D : Poly5s}
    (hreg : IsLeftRegular (Ideal.Quotient.mk I D)) :
    IsLeftRegular (Ideal.Quotient.mk (ext6 I) (toGeo6 D)) := by
  have ha : ∀ x : Poly5s, x * D ∈ I ↔ x ∈ I := fun x =>
    ⟨fun h => Ideal.Quotient.eq_zero_iff_mem.mp (hreg (by
      have h0 : Ideal.Quotient.mk I D * Ideal.Quotient.mk I x = 0 := by
        rw [← map_mul, mul_comm, Ideal.Quotient.eq_zero_iff_mem]; exact h
      change Ideal.Quotient.mk I D * Ideal.Quotient.mk I x = Ideal.Quotient.mk I D * 0
      rw [h0, mul_zero])),
     fun hx => I.mul_mem_right D hx⟩
  intro y1 y2 hy
  obtain ⟨x1, rfl⟩ := Ideal.Quotient.mk_surjective y1
  obtain ⟨x2, rfl⟩ := Ideal.Quotient.mk_surjective y2
  have hsub : (x1 - x2) * toGeo6 D ∈ ext6 I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_sub, mul_comm]
    change Ideal.Quotient.mk (ext6 I) (toGeo6 D) *
      (Ideal.Quotient.mk (ext6 I) x1 - Ideal.Quotient.mk (ext6 I) x2) = 0
    rw [mul_sub, sub_eq_zero]; exact hy
  exact sub_eq_zero.mp (by
    rw [← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((ext6_colon ha (x1 - x2)).mp hsub))

lemma dimLE5_bot : DimLE5 (⊥ : Ideal Poly5s) 5 := by
  unfold DimLE5 DimLE6
  let e : (GeoJets6 ⧸ ext6 (⊥ : Ideal Poly5s)) ≃+* MvPolynomial (Fin 5) GeoField :=
    (Ideal.quotientEquivAlgOfEq GeoField (by rw [ext6_bot, ← ker_proj65])).toRingEquiv.trans
      (RingHom.quotientKerEquivOfSurjective (f := proj65.toRingHom)
        (fun g => ⟨MvPolynomial.rename Fin.castSucc g, proj65_rename g⟩))
  rw [e.ringKrullDim]
  simp [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite]

lemma dimLE5_of_le {I J : Ideal Poly5s} (h : I ≤ J) {d : ℕ} (hd : DimLE5 I d) : DimLE5 J d :=
  dimLE6_mono (sup_le_sup_right (Ideal.map_mono h) _) hd

lemma dimLE5_after_section {I : Ideal Poly5s} {D : Poly5s} {d : ℕ}
    (hreg : IsLeftRegular (Ideal.Quotient.mk I D)) (h : DimLE5 I (d + 1)) :
    DimLE5 (I ⊔ Ideal.span {D}) d := by
  unfold DimLE5; rw [ext6_sup_span]
  exact dimLE6_after_section (ext6_isLeftRegular hreg) h

lemma one_le_lengthAt6 {J P : Ideal GeoJets6} (hP : P.IsPrime) (hJP : J ≤ P) :
    (1 : ℕ∞) ≤ LengthAt6 J P hP := by
  let _ := hP
  let A := Localization.AtPrime P
  let f : GeoJets6 →+* A := algebraMap GeoJets6 A
  have hle : J.map f ≤ IsLocalRing.maximalIdeal A := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.map_mono hJP
  let π := Ideal.Quotient.factorₐ A hle
  have hsurj : Function.Surjective π.toLinearMap := Ideal.Quotient.factor_surjective hle
  have hsimp : IsSimpleModule A (A ⧸ IsLocalRing.maximalIdeal A) :=
    isSimpleModule_iff_isCoatom.mpr (IsLocalRing.maximalIdeal.isMaximal A).1
  calc (1 : ℕ∞) = Module.length A (A ⧸ IsLocalRing.maximalIdeal A) := (Module.length_eq_one A _).symm
    _ ≤ Module.length A (A ⧸ J.map f) := Module.length_le_of_surjective π.toLinearMap hsurj

lemma one_le_lengthAt5 {J P : Ideal Poly5s} (hP : P.IsPrime) (hJP : J ≤ P) :
    (1 : ℕ∞) ≤ LengthAt5 J P hP := by
  let _ := hP
  let A := Localization.AtPrime P
  let f : Poly5s →+* A := algebraMap Poly5s A
  have hle : J.map f ≤ IsLocalRing.maximalIdeal A := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.map_mono hJP
  let π := Ideal.Quotient.factorₐ A hle
  have hsurj : Function.Surjective π.toLinearMap := Ideal.Quotient.factor_surjective hle
  have hsimp : IsSimpleModule A (A ⧸ IsLocalRing.maximalIdeal A) :=
    isSimpleModule_iff_isCoatom.mpr (IsLocalRing.maximalIdeal.isMaximal A).1
  calc (1 : ℕ∞) = Module.length A (A ⧸ IsLocalRing.maximalIdeal A) := (Module.length_eq_one A _).symm
    _ ≤ Module.length A (A ⧸ J.map f) := Module.length_le_of_surjective π.toLinearMap hsurj

/-- Point maximal ideal `ker (aeval pt)` in `Poly5s`. -/
def pointKer5 (pt : Fin 5 → BaseField) : Ideal Poly5s :=
  RingHom.ker (MvPolynomial.aeval pt).toRingHom

lemma pointKer5_injective : Function.Injective pointKer5 := by
  intro p1 p2 h
  funext i
  have hmem : MvPolynomial.X i - MvPolynomial.C (p1 i) ∈ pointKer5 p1 := by
    simp [pointKer5]
  rw [h] at hmem
  exact (sub_eq_zero.mp (by simpa [pointKer5] using hmem)).symm

lemma pointKer5_isMaximal (pt : Fin 5 → BaseField) : (pointKer5 pt).IsMaximal := by
  have hsurj : Function.Surjective (MvPolynomial.aeval pt : Poly5s →ₐ[BaseField] BaseField).toRingHom :=
    fun c => ⟨MvPolynomial.C c, by simp⟩
  exact RingHom.ker_isMaximal_of_surjective _ hsurj

/-- Evaluation kernel of a `BaseField^5` point lifted into `GeoJets6` (with `X 5 = 0`). -/
def geoPointKer6 (pt : Fin 5 → BaseField) : Ideal GeoJets6 :=
  RingHom.ker (MvPolynomial.aeval (Fin.lastCases (0 : GeoField) (fun i => algebraMap BaseField GeoField (pt i)))).toRingHom

lemma ext6_pointKer5 (pt : Fin 5 → BaseField) : ext6 (pointKer5 pt) = geoPointKer6 pt := by
  let ev6 : GeoJets6 →ₐ[GeoField] GeoField :=
    MvPolynomial.aeval (Fin.lastCases (0 : GeoField) (fun i => algebraMap BaseField GeoField (pt i)))
  have hgen : pointKer5 pt = Ideal.span (Set.range fun i : Fin 5 => MvPolynomial.X i - MvPolynomial.C (pt i)) := by
    apply le_antisymm
    · intro f hf
      have hsub : ∀ q : Poly5s, q - MvPolynomial.C (MvPolynomial.aeval pt q) ∈
          Ideal.span (Set.range fun i : Fin 5 => MvPolynomial.X i - MvPolynomial.C (pt i)) := by
        intro q
        induction q using MvPolynomial.induction_on with
        | C c => simp
        | add a b ha hb =>
          rw [map_add, map_add, add_sub_add_comm]; exact Ideal.add_mem _ ha hb
        | mul_X a i ha =>
          have hid : a * MvPolynomial.X i - MvPolynomial.C (MvPolynomial.aeval pt (a * MvPolynomial.X i)) =
              (a - MvPolynomial.C (MvPolynomial.aeval pt a)) * MvPolynomial.X i +
              MvPolynomial.C (MvPolynomial.aeval pt a) * (MvPolynomial.X i - MvPolynomial.C (pt i)) := by
            simp only [map_mul, MvPolynomial.aeval_X]; ring
          rw [hid]
          exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha)
            (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
      have hf0 : MvPolynomial.aeval pt f = 0 := hf
      have h1 := hsub f; rwa [hf0, map_zero, sub_zero] at h1
    · rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; simp [pointKer5]
  have hgen6 : geoPointKer6 pt = Ideal.span (Set.range fun i : Fin 5 =>
      MvPolynomial.X i.castSucc - MvPolynomial.C (algebraMap BaseField GeoField (pt i))) ⊔
      Ideal.span {MvPolynomial.X (5 : Fin 6)} := by
    apply le_antisymm
    · intro f hf
      have hsub : ∀ q : GeoJets6, q - MvPolynomial.C (ev6 q) ∈
          Ideal.span (Set.range fun i : Fin 5 =>
            MvPolynomial.X i.castSucc - MvPolynomial.C (algebraMap BaseField GeoField (pt i))) ⊔
          Ideal.span {MvPolynomial.X (5 : Fin 6)} := by
        intro q
        induction q using MvPolynomial.induction_on with
        | C c => simp [ev6]
        | add a b ha hb => rw [map_add, map_add, add_sub_add_comm]; exact Ideal.add_mem _ ha hb
        | mul_X a i ha =>
          refine Fin.lastCases ?_ (fun j => ?_) i
          · have hX5 : ev6 (a * MvPolynomial.X (Fin.last 5)) = 0 := by
              rw [map_mul, show ev6 (MvPolynomial.X (Fin.last 5)) = 0 from by
                simp only [ev6, MvPolynomial.aeval_X]; exact Fin.lastCases_last, mul_zero]
            rw [hX5, map_zero, sub_zero]
            exact Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
          · have hid : a * MvPolynomial.X j.castSucc - MvPolynomial.C (ev6 (a * MvPolynomial.X j.castSucc)) =
                (a - MvPolynomial.C (ev6 a)) * MvPolynomial.X j.castSucc +
                MvPolynomial.C (ev6 a) * (MvPolynomial.X j.castSucc - MvPolynomial.C (algebraMap BaseField GeoField (pt j))) := by
              simp only [map_mul, ev6, MvPolynomial.aeval_X, Fin.lastCases_castSucc]; ring
            rw [hid]
            exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha)
              (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)))
      have hf0 : ev6 f = 0 := hf
      have h1 := hsub f; rwa [hf0, map_zero, sub_zero] at h1
    · refine sup_le (Ideal.span_le.mpr ?_) ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
      · rintro _ ⟨i, rfl⟩; simp [geoPointKer6, Fin.lastCases_castSucc]
      · change ev6 (MvPolynomial.X (Fin.last 5)) = 0
        simp only [ev6, MvPolynomial.aeval_X]; exact Fin.lastCases_last
  rw [ext6, hgen, Ideal.map_span, hgen6]
  congr 1
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, by simp [toGeo6]⟩
  · rintro ⟨i, rfl⟩; exact ⟨MvPolynomial.X i - MvPolynomial.C (pt i), ⟨i, rfl⟩, by simp [toGeo6]⟩

lemma ext6_pointKer5_isMaximal (pt : Fin 5 → BaseField) : (ext6 (pointKer5 pt)).IsMaximal := by
  rw [ext6_pointKer5]
  let ev6 : GeoJets6 →ₐ[GeoField] GeoField :=
    MvPolynomial.aeval (Fin.lastCases (0 : GeoField) (fun i => algebraMap BaseField GeoField (pt i)))
  have hsurj : Function.Surjective ev6.toRingHom := fun c => ⟨MvPolynomial.C c, by simp [ev6]⟩
  exact RingHom.ker_isMaximal_of_surjective _ hsurj

/-- Base-change invariance of `affineHilbertPolynomial` from `Poly5s` to `ext6` in `GeoJets6`. -/
private lemma finrank_quotient_restrictSupport5_baseChange (I : Ideal Poly5s)
    (T : Set (Fin 5 →₀ ℕ)) [Finite T] :
    Module.finrank GeoField
      ((MvPolynomial.restrictSupport GeoField T).map
        (Ideal.Quotient.mkₐ GeoField (I.map (MvPolynomial.map (algebraMap BaseField GeoField)))).toLinearMap) =
    Module.finrank BaseField
      ((MvPolynomial.restrictSupport BaseField T).map
        (Ideal.Quotient.mkₐ BaseField I).toLinearMap) := by
  classical
  let ι := algebraMap BaseField GeoField
  let b := Module.Basis.ofVectorSpace BaseField GeoField
  let V := MvPolynomial.restrictSupport BaseField T
  let Vg := MvPolynomial.restrictSupport GeoField T
  let W : Submodule BaseField V := Submodule.comap V.subtype (I.restrictScalars BaseField)
  obtain ⟨Comp, hC⟩ := Submodule.exists_isCompl W
  let qK : V →ₗ[BaseField] (Poly5s ⧸ I) := (Ideal.Quotient.mkₐ BaseField I).toLinearMap.comp V.subtype
  have hkerK : LinearMap.ker qK = W := by ext x; simp [qK, W, Ideal.Quotient.eq_zero_iff_mem]
  have hinjC : Function.Injective (qK.domRestrict Comp) := by
    intro x y hxy
    have hsub : x.1 - y.1 ∈ LinearMap.ker qK := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]; exact hxy
    rw [hkerK] at hsub
    have hbot : x.1 - y.1 ∈ W ⊓ Comp := ⟨hsub, Comp.sub_mem x.2 y.2⟩
    rw [hC.inf_eq_bot] at hbot
    exact Subtype.ext (sub_eq_zero.mp hbot)
  have hfinV : Module.Finite BaseField V := Module.Finite.of_basis (MvPolynomial.basisRestrictSupport BaseField T)
  have : Module.Finite BaseField Comp := Module.Finite.of_injective Comp.subtype Subtype.val_injective
  let eC := Module.Basis.ofVectorSpace BaseField Comp
  have hdimK : Module.finrank BaseField (V.map (Ideal.Quotient.mkₐ BaseField I).toLinearMap) =
      Module.finrank BaseField Comp := by
    have hrange : LinearMap.range (qK.domRestrict Comp) = V.map (Ideal.Quotient.mkₐ BaseField I).toLinearMap := by
      ext y; constructor
      · rintro ⟨⟨c, hc⟩, rfl⟩; exact ⟨c.1, c.2, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨w, hw, c, hc, hwc⟩ := Submodule.mem_sup.mp (show (⟨x, hx⟩ : V) ∈ W ⊔ Comp by rw [hC.sup_eq_top]; trivial)
        refine ⟨⟨c, hc⟩, ?_⟩
        change qK c = qK ⟨x, hx⟩
        rw [← hwc, map_add, show qK w = 0 from LinearMap.mem_ker.mp (hkerK ▸ hw), zero_add]
    rw [← hrange]
    exact (LinearEquiv.ofInjective (qK.domRestrict Comp) hinjC).finrank_eq.symm
  let Ig := I.map (MvPolynomial.map ι)
  let Qtarget := Vg.map (Ideal.Quotient.mkₐ GeoField Ig).toLinearMap
  let img (j : Module.Basis.ofVectorSpaceIndex BaseField Comp) : Qtarget :=
    ⟨Ideal.Quotient.mk Ig (MvPolynomial.map ι (eC j).1.1),
      ⟨MvPolynomial.map ι (eC j).1.1, by
        rw [SetLike.mem_coe, MvPolynomial.mem_restrictSupport_iff]
        intro m hm
        exact ((MvPolynomial.mem_restrictSupport_iff BaseField).mp (eC j).1.2)
          (MvPolynomial.support_map_subset ι _ hm), rfl⟩⟩
  have hli : LinearIndependent GeoField img := by
    rw [linearIndependent_iff']; intro s g hsum j hj
    have hmem : (∑ i ∈ s, MvPolynomial.C (g i) * MvPolynomial.map ι (eC i).1.1) ∈ Ig := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      have hval := congrArg Subtype.val hsum
      rw [Submodule.coe_sum] at hval
      simp only [SetLike.val_smul, img, Algebra.smul_def, ZeroMemClass.coe_zero] at hval
      rw [map_sum]
      convert hval using 1
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul]; rfl
    rw [mem_map5_iff_basisCoord5 b] at hmem
    have hzero_α : ∀ α, b.repr (g j) α = 0 := by
      intro α
      have hα := hmem α
      rw [map_sum] at hα
      have heq : (∑ i ∈ s, basisCoord5 b α (MvPolynomial.C (g i) * MvPolynomial.map ι (eC i).1.1)) =
          ∑ i ∈ s, b.repr (g i) α • (eC i).1.1 :=
        Finset.sum_congr rfl fun i _ => by
          rw [basisCoord5_mul_map, show basisCoord5 b α (MvPolynomial.C (g i)) = MvPolynomial.C (b.repr (g i) α) by
            ext m; rw [basisCoord5_coeff, MvPolynomial.coeff_C, MvPolynomial.coeff_C]; split_ifs <;> simp,
            MvPolynomial.smul_eq_C_mul]
      rw [heq] at hα
      have hW : (⟨∑ i ∈ s, b.repr (g i) α • (eC i).1.1, V.sum_mem fun i _ => V.smul_mem _ (eC i).1.2⟩ : V) ∈ W := hα
      have hCmem : (⟨∑ i ∈ s, b.repr (g i) α • (eC i).1.1, V.sum_mem fun i _ => V.smul_mem _ (eC i).1.2⟩ : V) ∈ Comp := by
        have hthis : (∑ i ∈ s, b.repr (g i) α • (eC i).1 : V) ∈ Comp :=
          Comp.sum_mem fun i _ => Comp.smul_mem _ (eC i).2
        convert hthis using 1
        apply Subtype.ext; simp
      have hbot : (⟨∑ i ∈ s, b.repr (g i) α • (eC i).1.1, V.sum_mem fun i _ => V.smul_mem _ (eC i).1.2⟩ : V) ∈ W ⊓ Comp := ⟨hW, hCmem⟩
      rw [hC.inf_eq_bot] at hbot
      have hsumC : ∑ i ∈ s, b.repr (g i) α • eC i = 0 := by
        apply Subtype.ext; apply Subtype.ext; simpa using congrArg Subtype.val hbot
      exact (linearIndependent_iff'.mp eC.linearIndependent s (fun i => b.repr (g i) α) hsumC) j hj
    have hrep := b.linearCombination_repr (g j)
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hrep
    rw [← hrep]; exact Finset.sum_eq_zero fun α _ => by rw [hzero_α α, zero_smul]
  have hsp : ⊤ ≤ Submodule.span GeoField (Set.range img) := by
    rintro ⟨y, ⟨p, hp, rfl⟩⟩ _
    obtain ⟨S, hS⟩ := basisCoord5_reconstruct b p
    have hcoord_mem : ∀ α ∈ S, basisCoord5 b α p ∈ V := fun α _ => by
      rw [MvPolynomial.mem_restrictSupport_iff]; intro m hm
      rw [Finset.mem_coe, MvPolynomial.mem_support_iff, basisCoord5_coeff] at hm
      exact ((MvPolynomial.mem_restrictSupport_iff GeoField).mp (SetLike.mem_coe.mp hp))
        (MvPolynomial.mem_support_iff.mpr fun h0 => hm (by rw [h0, map_zero, Finsupp.zero_apply]))
    have hdecomp : ∀ α (hα : α ∈ S),
        ∃ (w : Poly5s) (f : Module.Basis.ofVectorSpaceIndex BaseField Comp →₀ BaseField),
          w ∈ I ∧ basisCoord5 b α p = w + ∑ i ∈ f.support, f i • (eC i).1.1 := by
      intro α hα
      obtain ⟨w, hw, c, hc, hwc⟩ := Submodule.mem_sup.mp
        (show (⟨basisCoord5 b α p, hcoord_mem α hα⟩ : V) ∈ W ⊔ Comp by rw [hC.sup_eq_top]; trivial)
      refine ⟨w.1, eC.repr ⟨c, hc⟩, hw, ?_⟩
      have hc_eq : c = (∑ i ∈ (eC.repr ⟨c, hc⟩).support, (eC.repr ⟨c, hc⟩ i) • eC i).1 := by
        have hrep := eC.linearCombination_repr ⟨c, hc⟩
        rw [Finsupp.linearCombination_apply, Finsupp.sum] at hrep
        exact congrArg Subtype.val hrep.symm
      have hval : basisCoord5 b α p = w.1 + c.1 := (congrArg Subtype.val hwc).symm
      rw [hval]; conv_lhs => rw [hc_eq]; simp only [Submodule.coe_sum, SetLike.val_smul]
    choose w_of f_of hw_of hdecomp_eq using hdecomp
    have hmk_eq : (⟨(Ideal.Quotient.mkₐ GeoField Ig).toLinearMap p, ⟨p, hp, rfl⟩⟩ : Qtarget) =
        ∑ α ∈ S.attach, ∑ i ∈ (f_of α.1 α.2).support,
          (b α.1 * ι (f_of α.1 α.2 i)) • img i := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, SetLike.val_smul, img]
      change Ideal.Quotient.mk Ig p = _
      conv_lhs => rw [hS]
      rw [← Finset.sum_attach S, map_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [hdecomp_eq α.1 α.2, map_add, mul_add, map_add,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hw_of α.1 α.2))),
        zero_add, map_sum, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [MvPolynomial.smul_eq_C_mul, map_mul, map_mul, MvPolynomial.map_C, map_mul,
        ← mul_assoc, ← map_mul (Ideal.Quotient.mk Ig), ← map_mul MvPolynomial.C]
      exact (Algebra.smul_def (R := GeoField) (A := MvPolynomial (Fin 5) GeoField ⧸ Ig)
        (b α.1 * ι (f_of α.1 α.2 i)) _).symm
    rw [hmk_eq]
    exact Submodule.sum_mem _ fun α _ => Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let eQ := Module.Basis.mk hli hsp
  rw [hdimK, Module.finrank_eq_card_basis eQ, Module.finrank_eq_card_basis eC]

private lemma quotient_image_finrank6 {F R S : Type*} [Field F] [CommRing R] [CommRing S]
    [Algebra F R] [Algebra F S] (V : Submodule F R) (I : Ideal R) (J : Ideal S)
    (φ : R →ₐ[F] S) (hle : I ≤ J.comap φ) (hmem : ∀ x ∈ V, φ x ∈ J → x ∈ I) :
    Module.finrank F (V.map (Ideal.Quotient.mkₐ F I).toLinearMap) =
    Module.finrank F ((V.map φ.toLinearMap).map (Ideal.Quotient.mkₐ F J).toLinearMap) := by
  let ψ : (R ⧸ I) →ₐ[F] (S ⧸ J) := Ideal.quotientMapₐ J φ hle
  have hmap : (V.map (Ideal.Quotient.mkₐ F I).toLinearMap).map ψ.toLinearMap =
      (V.map φ.toLinearMap).map (Ideal.Quotient.mkₐ F J).toLinearMap := by
    ext y; simp [Submodule.mem_map, ψ]
  rw [← hmap]
  have hinj : Function.Injective (ψ.toLinearMap.domRestrict (V.map (Ideal.Quotient.mkₐ F I).toLinearMap)) := by
    rintro ⟨_, ⟨x1, hx1, rfl⟩⟩ ⟨_, ⟨x2, hx2, rfl⟩⟩ heq
    apply Subtype.ext
    change Ideal.Quotient.mk I x1 = Ideal.Quotient.mk I x2
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    apply hmem (x1 - x2) (V.sub_mem hx1 hx2)
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub, sub_eq_zero]
    exact heq
  rw [← LinearMap.range_domRestrict (V.map (Ideal.Quotient.mkₐ F I).toLinearMap) ψ.toLinearMap]
  exact (LinearEquiv.ofInjective _ hinj).finrank_eq

private lemma affine_image_gen {F σ : Type*} [Field F] (S : Set (σ →₀ ℕ)) (h0 : 0 ∈ S) (n : ℕ) :
    (MvPolynomial.restrictTotalDegree S F n).map (MvPolynomial.monomialMap F S).toLinearMap =
      MvPolynomial.restrictSupport F (n • S) := by
  apply le_antisymm
  · rintro _ ⟨a, ha, rfl⟩
    exact MvPolynomial.monomialMap_mem_restrictSupport_nsmul h0 ((MvPolynomial.mem_restrictTotalDegree S n a).mp ha)
  · rw [MvPolynomial.restrictSupport_eq_span, Submodule.span_le]
    rintro _ ⟨m, hm, rfl⟩
    have hex : ∀ (k : ℕ) {m : σ →₀ ℕ}, m ∈ k • S →
        ∃ a : MvPolynomial S F, a.totalDegree ≤ k ∧
          MvPolynomial.monomialMap F S a = MvPolynomial.monomial m 1 := by
      intro k; induction k with
      | zero => intro m hm; rw [zero_smul, Set.mem_zero] at hm; subst hm; exact ⟨1, by simp, by simp⟩
      | succ k ih =>
        intro m hm; rw [succ_nsmul] at hm; rcases hm with ⟨a, ha, b, hb, rfl⟩
        obtain ⟨p, hp, hpm⟩ := ih ha
        refine ⟨p * MvPolynomial.X ⟨b, hb⟩, (MvPolynomial.totalDegree_mul _ _).trans
          (by simpa using Nat.add_le_add_right hp 1), ?_⟩
        rw [map_mul, hpm, MvPolynomial.monomialMap_X, MvPolynomial.monomial_mul_monomial, one_mul]
    obtain ⟨a, ha, ham⟩ := hex n hm
    exact ⟨a, (MvPolynomial.mem_restrictTotalDegree S n a).mpr ha, ham⟩

lemma affineHilbertPolynomial_ext6_eq (I : Ideal Poly5s) (S : Set (Fin 5 →₀ ℕ)) [Finite S]
    (h0 : 0 ∈ S) :
    MvPolynomial.affineHilbertPolynomial ((ext6 I).comap (MvPolynomial.monomialMap GeoField (emb56Exp '' S))) =
      MvPolynomial.affineHilbertPolynomial (I.comap (MvPolynomial.monomialMap BaseField S)) := by
  classical
  have hS_nsmul_fin : ∀ N : ℕ, (N • S).Finite := fun N => by
    induction N with
    | zero => simp
    | succ k ih => rw [succ_nsmul]; exact ih.add (Set.toFinite S)
  have himg_nsmul : ∀ N : ℕ, N • (emb56Exp '' S) = emb56Exp '' (N • S) := fun N => by
    induction N with
    | zero => ext m; simp
    | succ k ih =>
      rw [succ_nsmul, succ_nsmul, ih]
      ext m; constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
        exact ⟨a + b, Set.add_mem_add ha hb, map_add emb56Exp a b⟩
      · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
        exact ⟨emb56Exp a, ⟨a, ha, rfl⟩, emb56Exp b, ⟨b, hb, rfl⟩, (map_add emb56Exp a b).symm⟩
  have hfn : ∀ N, MvPolynomial.affineHilbertFunction
      ((ext6 I).comap (MvPolynomial.monomialMap GeoField (emb56Exp '' S))) N =
      MvPolynomial.affineHilbertFunction (I.comap (MvPolynomial.monomialMap BaseField S)) N := by
    intro N
    have hq1 : MvPolynomial.affineHilbertFunction
        ((ext6 I).comap (MvPolynomial.monomialMap GeoField (emb56Exp '' S))) N =
        Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField (N • (emb56Exp '' S))).map
          (Ideal.Quotient.mkₐ GeoField (ext6 I)).toLinearMap) := by
      change Module.finrank GeoField ((MvPolynomial.restrictTotalDegree (emb56Exp '' S) GeoField N).map
        (Ideal.Quotient.mkₐ GeoField _).toLinearMap) = _
      rw [quotient_image_finrank6 _ _ (ext6 I) (MvPolynomial.monomialMap GeoField (emb56Exp '' S)) le_rfl (fun _ _ h => h),
        affine_image_gen (emb56Exp '' S) ⟨0, h0, map_zero emb56Exp⟩ N]
    have hq2 : MvPolynomial.affineHilbertFunction (I.comap (MvPolynomial.monomialMap BaseField S)) N =
        Module.finrank BaseField ((MvPolynomial.restrictSupport BaseField (N • S)).map
          (Ideal.Quotient.mkₐ BaseField I).toLinearMap) := by
      change Module.finrank BaseField ((MvPolynomial.restrictTotalDegree S BaseField N).map
        (Ideal.Quotient.mkₐ BaseField _).toLinearMap) = _
      rw [quotient_image_finrank6 _ _ I (MvPolynomial.monomialMap BaseField S) le_rfl (fun _ _ h => h),
        affine_image_gen S h0 N]
    have hproj_eq : Module.finrank GeoField
        ((MvPolynomial.restrictSupport GeoField (emb56Exp '' (N • S))).map
          (Ideal.Quotient.mkₐ GeoField (ext6 I)).toLinearMap) =
        Module.finrank GeoField
        ((MvPolynomial.restrictSupport GeoField (N • S)).map
          (Ideal.Quotient.mkₐ GeoField (I.map (MvPolynomial.map (algebraMap BaseField GeoField)))).toLinearMap) := by
      let Ig := I.map (MvPolynomial.map (algebraMap BaseField GeoField))
      let e : (GeoJets6 ⧸ ext6 I) ≃ₐ[GeoField] (MvPolynomial (Fin 5) GeoField ⧸ Ig) :=
        (Ideal.quotientEquivAlgOfEq GeoField (show ext6 I = Ig.comap proj65.toRingHom by
          ext x; exact mem_ext6_iff I x)).trans
          (AlgEquiv.ofBijective (Ideal.quotientMapₐ Ig proj65 le_rfl)
            ⟨Ideal.quotientMap_injective, fun y => by
              obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
              exact ⟨Ideal.Quotient.mk _ (MvPolynomial.rename Fin.castSucc g), by
                change Ideal.Quotient.mk Ig (proj65 (MvPolynomial.rename Fin.castSucc g)) = _
                rw [proj65_rename]⟩⟩)
      have hmap : ((MvPolynomial.restrictSupport GeoField (emb56Exp '' (N • S))).map
          (Ideal.Quotient.mkₐ GeoField (ext6 I)).toLinearMap).map e.toLinearMap =
          (MvPolynomial.restrictSupport GeoField (N • S)).map (Ideal.Quotient.mkₐ GeoField Ig).toLinearMap := by
        rw [← Submodule.map_comp]
        have hren : (MvPolynomial.restrictSupport GeoField (N • S)).map
            (MvPolynomial.rename Fin.castSucc : MvPolynomial (Fin 5) GeoField →ₐ[GeoField] GeoJets6).toLinearMap =
            MvPolynomial.restrictSupport GeoField (emb56Exp '' (N • S)) := by
          apply le_antisymm
          · rw [Submodule.map_le_iff_le_comap, MvPolynomial.restrictSupport_eq_span, Submodule.span_le]
            rintro _ ⟨m, hm, rfl⟩
            change MvPolynomial.rename Fin.castSucc (MvPolynomial.monomial m 1) ∈
              MvPolynomial.restrictSupport GeoField (emb56Exp '' (N • S))
            rw [MvPolynomial.rename_monomial, MvPolynomial.monomial_mem_restrictSupport]
            exact Or.inl ⟨m, hm, rfl⟩
          · rw [MvPolynomial.restrictSupport_eq_span, Submodule.span_le]
            rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
            exact ⟨MvPolynomial.monomial m 1,
              (MvPolynomial.monomial_mem_restrictSupport GeoField).mpr (Or.inl hm),
              MvPolynomial.rename_monomial _ _ _⟩
        rw [← hren, ← Submodule.map_comp]
        congr 1; ext m
        change Ideal.Quotient.mk Ig (proj65 (MvPolynomial.rename Fin.castSucc (MvPolynomial.monomial m 1))) =
          Ideal.Quotient.mk Ig (MvPolynomial.monomial m 1)
        rw [proj65_rename]
      have heq := (e.toLinearEquiv.submoduleMap
        ((MvPolynomial.restrictSupport GeoField (emb56Exp '' (N • S))).map
          (Ideal.Quotient.mkₐ GeoField (ext6 I)).toLinearMap)).finrank_eq
      rw [← hmap]; exact heq
    have : Finite ↥(N • S) := (hS_nsmul_fin N).to_subtype
    rw [hq1, hq2, himg_nsmul N, hproj_eq, finrank_quotient_restrictSupport5_baseChange]
  obtain ⟨N0, hN0⟩ := MvPolynomial.exists_eval_affineHilbertPolynomial
    (I.comap (MvPolynomial.monomialMap BaseField S))
  symm
  refine MvPolynomial.eq_affineHilbertPolynomial_of_eval_eq (N₀ := N0) fun N hN => ?_
  rw [hN0 N hN, hfn N]

/-- Direct Hilbert polynomial equality `affineHilbertPolynomial (ext6 I) = affineHilbertPolynomial I`. -/
lemma affineHilbertPolynomial_ext6_direct_eq (I : Ideal Poly5s) :
    MvPolynomial.affineHilbertPolynomial (ext6 I) = MvPolynomial.affineHilbertPolynomial I := by
  classical
  let Ig := I.map (MvPolynomial.map (algebraMap BaseField GeoField))
  let e : (GeoJets6 ⧸ ext6 I) ≃ₐ[GeoField] (MvPolynomial (Fin 5) GeoField ⧸ Ig) :=
    (Ideal.quotientEquivAlgOfEq GeoField (show ext6 I = Ig.comap proj65.toRingHom by
      ext x; exact mem_ext6_iff I x)).trans
      (AlgEquiv.ofBijective (Ideal.quotientMapₐ Ig proj65 le_rfl)
        ⟨Ideal.quotientMap_injective, fun y => by
          obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
          exact ⟨Ideal.Quotient.mk _ (MvPolynomial.rename Fin.castSucc g), by
            change Ideal.Quotient.mk Ig (proj65 (MvPolynomial.rename Fin.castSucc g)) = _
            rw [proj65_rename]⟩⟩)
  have hfn : ∀ N : ℕ, MvPolynomial.affineHilbertFunction (ext6 I) N = MvPolynomial.affineHilbertFunction I N := fun N => by
    change Module.finrank GeoField ((MvPolynomial.restrictTotalDegree (Fin 6) GeoField N).map
      (Ideal.Quotient.mkₐ GeoField (ext6 I)).toLinearMap) =
      Module.finrank BaseField ((MvPolynomial.restrictTotalDegree (Fin 5) BaseField N).map
      (Ideal.Quotient.mkₐ BaseField I).toLinearMap)
    have hmap : ((MvPolynomial.restrictTotalDegree (Fin 6) GeoField N).map
        (Ideal.Quotient.mkₐ GeoField (ext6 I)).toLinearMap).map e.toLinearMap =
        (MvPolynomial.restrictTotalDegree (Fin 5) GeoField N).map (Ideal.Quotient.mkₐ GeoField Ig).toLinearMap := by
      ext y; simp only [Submodule.mem_map]
      constructor
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        refine ⟨proj65 p, ?_, rfl⟩
        rw [MvPolynomial.mem_restrictTotalDegree] at hp ⊢
        rw [← p.support_sum_monomial_coeff, map_sum]
        have hsum_td : ∀ (s : Finset (Fin 6 →₀ ℕ)) (g : (Fin 6 →₀ ℕ) → MvPolynomial (Fin 5) GeoField),
            (∀ k ∈ s, (g k).totalDegree ≤ N) → (∑ k ∈ s, g k).totalDegree ≤ N := by
          intro s g hg; induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha]
            exact (MvPolynomial.totalDegree_add _ _).trans
              (max_le (hg a (Finset.mem_insert_self _ _)) (ih fun k hk => hg k (Finset.mem_insert_of_mem hk)))
        refine hsum_td p.support _ fun k hk => ?_
        have hkd : k.degree ≤ N := (MvPolynomial.le_totalDegree hk).trans hp
        by_cases hk5 : k (Fin.last 5) = 0
        · have hp_mon : proj65 (MvPolynomial.monomial k (p.coeff k)) =
              MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i => k i.castSucc) (p.coeff k) := by
            rw [MvPolynomial.monomial_eq, map_mul, proj65, MvPolynomial.aeval_C, MvPolynomial.monomial_eq]
            congr 1
            rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
              Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
              Fin.prod_univ_castSucc, map_mul, map_pow, MvPolynomial.aeval_X, Fin.lastCases_last,
              hk5, pow_zero, mul_one, map_prod]
            exact Finset.prod_congr rfl fun i _ => by simp [Fin.lastCases_castSucc]
          rw [hp_mon]
          refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
          change (Finsupp.equivFunOnFinite.symm fun i : Fin 5 => k i.castSucc).degree ≤ N
          rw [Finsupp.degree_eq_sum] at hkd ⊢
          rw [Fin.sum_univ_castSucc, hk5, add_zero] at hkd
          simpa [Finsupp.sum_fintype] using hkd
        · have hp_mon : proj65 (MvPolynomial.monomial k (p.coeff k)) = 0 := by
            rw [MvPolynomial.monomial_eq, map_mul,
              Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
              Fin.prod_univ_castSucc, map_mul, map_pow]
            have hX5 : proj65 (MvPolynomial.X (Fin.last 5)) = 0 := by
              unfold proj65; rw [MvPolynomial.aeval_X, Fin.lastCases_last]
            rw [hX5, zero_pow hk5, mul_zero, mul_zero]
          rw [hp_mon, MvPolynomial.totalDegree_zero]; exact Nat.zero_le N
      · rintro ⟨q, hq, rfl⟩
        refine ⟨Ideal.Quotient.mk (ext6 I) (MvPolynomial.rename Fin.castSucc q),
          ⟨MvPolynomial.rename Fin.castSucc q, ?_, rfl⟩, ?_⟩
        · rw [MvPolynomial.mem_restrictTotalDegree] at hq ⊢
          exact (MvPolynomial.totalDegree_rename_le Fin.castSucc q).trans hq
        · change Ideal.Quotient.mk Ig (proj65 (MvPolynomial.rename Fin.castSucc q)) = Ideal.Quotient.mk Ig q
          rw [proj65_rename]
    have hfr := (e.toLinearEquiv.submoduleMap ((MvPolynomial.restrictTotalDegree (Fin 6) GeoField N).map
      (Ideal.Quotient.mkₐ GeoField (ext6 I)).toLinearMap)).finrank_eq
    rw [hmap] at hfr
    rw [hfr]
    let SN : Set (Fin 5 →₀ ℕ) := {m | m.degree ≤ N}
    have hSN_fin : SN.Finite := by
      refine Set.Finite.subset (Set.Finite.image (Finsupp.equivFunOnFinite.symm)
        (Set.Finite.pi fun _ : Fin 5 => Set.finite_Iic N)) ?_
      intro m hm
      refine ⟨fun i => m i, fun i _ => ?_, by ext i; rfl⟩
      have hle : m i ≤ m.degree := by
        rw [Finsupp.degree_eq_sum]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      exact hle.trans hm
    have : Finite SN := hSN_fin.to_subtype
    have hres_eq : ∀ (F : Type) [Field F],
        MvPolynomial.restrictTotalDegree (Fin 5) F N = MvPolynomial.restrictSupport F SN := fun F _ => by
      ext p; rw [MvPolynomial.mem_restrictTotalDegree, MvPolynomial.mem_restrictSupport_iff]
      constructor
      · intro hp m hm; exact (MvPolynomial.le_totalDegree hm).trans hp
      · intro hp; rw [MvPolynomial.totalDegree]; exact Finset.sup_le fun m hm => hp hm
    rw [hres_eq GeoField, hres_eq BaseField]
    exact finrank_quotient_restrictSupport5_baseChange I SN
  obtain ⟨N0, hN0⟩ := MvPolynomial.exists_eval_affineHilbertPolynomial I
  symm
  refine MvPolynomial.eq_affineHilbertPolynomial_of_eval_eq (N₀ := N0) fun N hN => ?_
  rw [hN0 N hN, hfn N]

lemma dimLE5_iff_hilbert_le {P : Ideal Poly5s} (hP : P ≠ ⊤) (d : ℕ) :
    DimLE5 P d ↔ (MvPolynomial.affineHilbertPolynomial P).natDegree ≤ d := by
  rw [← affineHilbertPolynomial_ext6_direct_eq P]
  constructor
  · exact K1_13_6_2_4_2.hilbert_degree_le
  · intro hdeg
    have hP6 : ext6 P ≠ ⊤ := fun htop => hP (by
      rw [Ideal.eq_top_iff_one, ← mem_ext6_toGeo6_iff P 1, map_one, htop]; trivial)
    have : Nontrivial (GeoJets6 ⧸ ext6 P) := Ideal.Quotient.nontrivial_iff.mpr hP6
    obtain ⟨s, g, hg_inj, hg_fin⟩ := exists_finite_inj_algHom_of_fg GeoField (GeoJets6 ⧸ ext6 P)
    have hdeg_s := MvPolynomial.natDegree_affineHilbertPolynomial_eq_card_of_finite_of_injective g hg_fin hg_inj
    rw [Nat.card_fin] at hdeg_s
    let _ : Algebra (MvPolynomial (Fin s) GeoField) (GeoJets6 ⧸ ext6 P) := g.toRingHom.toAlgebra
    have : Module.Finite (MvPolynomial (Fin s) GeoField) (GeoJets6 ⧸ ext6 P) := hg_fin
    have : Algebra.IsIntegral (MvPolynomial (Fin s) GeoField) (GeoJets6 ⧸ ext6 P) :=
      Algebra.IsIntegral.of_finite _ _
    have hle_s : ringKrullDim (GeoJets6 ⧸ ext6 P) ≤ ringKrullDim (MvPolynomial (Fin s) GeoField) := by
      apply Order.krullDim_le_of_strictMono
        (PrimeSpectrum.comap (algebraMap (MvPolynomial (Fin s) GeoField) (GeoJets6 ⧸ ext6 P)))
      intro a b hab
      exact Ideal.IsIntegral.under_lt_under (R := MvPolynomial (Fin s) GeoField)
        (show a.asIdeal < b.asIdeal from hab)
    have hkd : ringKrullDim (MvPolynomial (Fin s) GeoField) = ((s : ℕ∞) : WithBot ℕ∞) := by
      simp [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
    have hsd : s ≤ d := by omega
    exact hle_s.trans (hkd.le.trans (by exact_mod_cast hsd))

/-- Last-slot unit support `{0, single 5 1}` in `Exponent6`. -/
def lastSlotSet6 : Set Exponent6 := {0, Finsupp.single (5 : Fin 6) 1}

lemma lastSlotSet6_finite : lastSlotSet6.Finite :=
  (Set.finite_singleton _).insert _

instance instFiniteLastSlotSet6 : Finite lastSlotSet6 := lastSlotSet6_finite.to_subtype

lemma lastSlotSet6_nsmul_finite (k : ℕ) : (k • lastSlotSet6).Finite := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul]; exact ih.add lastSlotSet6_finite

lemma zero_mem_nsmul_lastSlotSet6 (k : ℕ) : (0 : Exponent6) ∈ k • lastSlotSet6 := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul]; simpa using Set.add_mem_add ih (Or.inl rfl : (0 : Exponent6) ∈ lastSlotSet6)

lemma mem_nsmul_lastSlotSet6_iff (k : ℕ) (m : Exponent6) :
    m ∈ k • lastSlotSet6 ↔ ∃ j ≤ k, m = Finsupp.single (5 : Fin 6) j := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      obtain ⟨j, hj, rfl⟩ := (ih a).mp ha
      rcases hb with rfl | hb
      · exact ⟨j, by omega, add_zero _⟩
      · change b = Finsupp.single (5 : Fin 6) 1 at hb; subst hb
        exact ⟨j + 1, by omega, (Finsupp.single_add _ _ _).symm⟩
    · rintro ⟨j, hj, rfl⟩
      cases j with
      | zero => simpa only [Finsupp.single_zero, succ_nsmul] using zero_mem_nsmul_lastSlotSet6 (k + 1)
      | succ j => exact ⟨_, (ih _).mpr ⟨j, by omega, rfl⟩, _, Or.inr rfl, (Finsupp.single_add _ _ _).symm⟩


/-! ### Section 4: Six-Slot `s`-Scaled Multigraded Cycle Engine (`mixedDegree6`) -/

/-- Six-slot multigrade `Fin 6 →₀ ℕ`. -/
abbrev Grade6 := Exponent6

/-- Six-variable rational Hilbert form `ℚ[t_0, ..., t_5]`. -/
abbrev Form6 := MvPolynomial (Fin 6) ℚ

/-- Six-slot exponent family `Fin 6 → Set Exponent6`. -/
abbrev Family6 := Fin 6 → Set Exponent6

def unitGrade6 (i : Fin 6) : Grade6 := Finsupp.single i 1
def squarefree6 (I : Finset (Fin 6)) : Grade6 := ∑ i ∈ I, unitGrade6 i
def slotWeight6 {σ : Type} (s : σ → Fin 6) (v : σ) : Grade6 := unitGrade6 (s v)

abbrev piece6 {σ : Type} (s : σ → Fin 6) :=
  MvPolynomial.weightedHomogeneousSubmodule GeoField (slotWeight6 s)

attribute [local instance] MvPolynomial.weightedGradedAlgebra

def gradedHilbert6 {σ : Type} (s : σ → Fin 6) (J : Ideal (MvPolynomial σ GeoField))
    (t : Grade6) : ℕ :=
  Module.finrank GeoField ((piece6 s t).map (Ideal.Quotient.mkₐ GeoField J).toLinearMap)

def Represents6 (p : Form6) (h : Grade6 → ℚ) : Prop :=
  ∃ N : ℕ, ∀ t : Grade6, (∀ j, N ≤ t j) → MvPolynomial.eval (fun j => (t j : ℚ)) p = h t

def TopNonnegative6 (p : Form6) : Prop :=
  ∀ a : Grade6, p.totalDegree ≤ a.degree → 0 ≤ p.coeff a

def line6 (t : Grade6) : Form6 →+* Polynomial ℚ :=
  MvPolynomial.eval₂Hom Polynomial.C (fun j => Polynomial.C (t j : ℚ) * Polynomial.X)

def positiveDiagonal6 (J : Finset (Fin 6)) : Grade6 :=
  Finsupp.equivFunOnFinite.symm fun i => if i ∈ J then 2 else 1

def diagonalExponents6 (B : Family6) (t : Grade6) : Set Exponent6 :=
  {m | ∃ u : (i : Fin 6) → Fin (t i) → Exponent6, (∀ i j, u i j ∈ B i) ∧ m = ∑ i, ∑ j, u i j}

instance diagonalExponents6_finite (B : Family6) [∀ i, Finite (B i)] (t : Grade6) :
    Finite (diagonalExponents6 B t) := by
  let addE (u : (i : Fin 6) → Fin (t i) → B i) : Exponent6 := ∑ i, ∑ j, (u i j).val
  have heq : diagonalExponents6 B t = Set.range addE := by
    ext m; constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨fun i j => ⟨u i j, hu i j⟩, rfl⟩
    · rintro ⟨u, rfl⟩; exact ⟨fun i j => (u i j).val, fun i j => (u i j).property, rfl⟩
  rw [heq]; exact (Set.finite_range _).to_subtype

/-- `s`-scaled 6-slot mixed degree (`s = 6` for `Support5BJ6`, `s = 1` for 4-simplex). -/
def mixedDegree6 (s : ℕ) (B : Family6) [∀ i, Finite (B i)] (P : Ideal GeoJets6)
    (I : Finset (Fin 6)) : ℚ :=
  (∑ J ∈ I.powerset, (-1 : ℚ) ^ (I.card - J.card) *
    (MvPolynomial.affineHilbertPolynomial (Ideal.comap
      (MvPolynomial.monomialMap GeoField (diagonalExponents6 B (positiveDiagonal6 J))) P)).coeff I.card) /
    (s : ℚ) ^ I.card

abbrev Generator6 (B : Family6) := (i : Fin 6) × B i
abbrev SlotRing6 (B : Family6) := MvPolynomial (Generator6 B) GeoField

instance instFiniteGenerator6 (B : Family6) [∀ i, Finite (B i)] : Finite (Generator6 B) :=
  inferInstance

def slot6 (B : Family6) : Generator6 B → Fin 6 := Sigma.fst
def taggedMap6 (B : Family6) : SlotRing6 B →ₐ[GeoField] GeoJets6 :=
  MvPolynomial.aeval fun v => MvPolynomial.monomial v.2.val 1
def gradedIdeal6 (B : Family6) (P : Ideal GeoJets6) : Ideal (SlotRing6 B) :=
  ((P.comap (taggedMap6 B)).homogeneousCore (piece6 (slot6 B))).toIdeal
def diagonalIdeal6 (B : Family6) [∀ i, Finite (B i)] (P : Ideal GeoJets6) (t : Grade6) :=
  P.comap (MvPolynomial.monomialMap GeoField (diagonalExponents6 B t))

private lemma eq_of_grid6 {p q : Form6} {N : ℕ}
    (h : ∀ t : Grade6, (∀ j, N ≤ t j) →
      MvPolynomial.eval (fun j => (t j : ℚ)) p = MvPolynomial.eval (fun j => (t j : ℚ)) q) :
    p = q := by
  let s : Fin 6 → Set ℚ := fun _ => Set.range fun n : ℕ => ((N + n : ℕ) : ℚ)
  refine MvPolynomial.funext_set s (fun _ => Set.infinite_range_of_injective fun a b hab =>
    Nat.add_left_cancel (Nat.cast_injective hab)) ?_
  intro x hx
  choose n hn using fun j => hx j (Set.mem_univ j)
  let t : Grade6 := Finsupp.equivFunOnFinite.symm fun j => N + n j
  have hx' : (fun j => (t j : ℚ)) = x := funext hn
  rw [← hx']; exact h t fun j => Nat.le_add_right N (n j)

private lemma squarefree6_apply (I : Finset (Fin 6)) (i : Fin 6) :
    squarefree6 I i = if i ∈ I then 1 else 0 := by
  classical
  simp [squarefree6, unitGrade6, Finsupp.finsetSum_apply, Finsupp.single_apply, eq_comm]

private lemma squarefree6_degree (I : Finset (Fin 6)) : (squarefree6 I).degree = I.card := by
  classical
  simp [Finsupp.degree_eq_sum, squarefree6_apply]

private lemma squarefree6_insert {I : Finset (Fin 6)} {i : Fin 6} (hi : i ∉ I) :
    squarefree6 (insert i I) = squarefree6 I + unitGrade6 i := by
  simp [squarefree6, Finset.sum_insert hi, add_comm]

private lemma positiveDiagonal6_apply (J : Finset (Fin 6)) (j : Fin 6) :
    positiveDiagonal6 J j = if j ∈ J then 2 else 1 := rfl

private lemma line6_eval (p : Form6) (t : Grade6) (N : ℕ) :
    (line6 t p).eval (N : ℚ) = MvPolynomial.eval (fun j => ((N • t) j : ℚ)) p := by
  let L := (Polynomial.evalRingHom (N : ℚ)).comp (line6 t)
  let R := MvPolynomial.eval (fun j => ((N • t) j : ℚ))
  have h : L = R := by
    ext j
    · simp [L, R, line6]
    · simp [L, R, line6, Finsupp.smul_apply, Nat.cast_mul, mul_comm]
  exact DFunLike.congr_fun h p

private lemma line6_monomial (t a : Grade6) (r : ℚ) :
    line6 t (MvPolynomial.monomial a r) =
      Polynomial.C (MvPolynomial.eval (fun j => (t j : ℚ)) (MvPolynomial.monomial a r)) *
        Polynomial.X ^ a.degree := by
  simp only [line6, MvPolynomial.eval₂Hom_monomial, MvPolynomial.eval_monomial, Finsupp.prod,
    mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, Finset.prod_pow_eq_pow_sum,
    Finsupp.degree_apply]
  rw [← mul_assoc, ← map_mul]

private lemma line6_coeff (p : Form6) (t : Grade6) (d : ℕ) :
    (line6 t p).coeff d = MvPolynomial.eval (fun j => (t j : ℚ)) (MvPolynomial.homogeneousComponent d p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial a r =>
    rw [line6_monomial, Polynomial.coeff_C_mul_X_pow]
    by_cases h : a.degree = d
    · subst d; simp [MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_monomial r rfl)]
    · simp [Ne.symm h, MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_monomial r rfl)]
  | add p q hp hq => simp [map_add, hp, hq]

private lemma totalDegree_le_of_lines6 {p : Form6} {d : ℕ}
    (h : ∀ t : Grade6, (∀ j, 0 < t j) → (line6 t p).natDegree ≤ d) :
    p.totalDegree ≤ d := by
  refine Finset.sup_le fun a ha => ?_
  by_contra! hda
  have hh : MvPolynomial.homogeneousComponent a.degree p = 0 := by
    refine eq_of_grid6 (N := 1) fun t ht => ?_
    rw [map_zero, ← line6_coeff]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt ((h t ht).trans_lt hda)
  have hcoeff := congrArg (fun q : Form6 => q.coeff a) hh
  simp [MvPolynomial.coeff_homogeneousComponent, Finsupp.degree_apply] at hcoeff
  exact (MvPolynomial.mem_support_iff.mp ha) hcoeff

private lemma cube_extract6 (I : Finset (Fin 6)) (p : Form6) :
    (∑ J ∈ I.powerset, (-1 : ℚ) ^ (I.card - J.card) *
      (line6 (positiveDiagonal6 J) p).coeff I.card) = p.coeff (squarefree6 I) := by
  classical
  have hprod (f : Fin 6 → ℚ) :
      (∑ J ∈ I.powerset, (-1 : ℚ) ^ (I.card - J.card) * ∏ j ∈ J, f j) = ∏ j ∈ I, (f j - 1) := by
    rw [Finset.prod_sub f (fun _ => (1 : ℚ))]
    refine Finset.sum_bij (fun J _ => I \ J) (fun _ _ => Finset.mem_powerset.mpr Finset.sdiff_subset)
      (fun J hJ K hK h => by
        simpa [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hJ),
          Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hK)] using congrArg (fun U => I \ U) h)
      (fun J hJ => ⟨I \ J, Finset.mem_powerset.mpr Finset.sdiff_subset,
        Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hJ)⟩)
      (fun J hJ => by
        simp [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hJ),
          Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hJ)])
  induction p using MvPolynomial.induction_on' with
  | monomial a r =>
    simp_rw [line6_coeff, MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_monomial r rfl)]
    by_cases h : I.card = a.degree
    · simp only [ite_eq_left h]
      have hcm : (∑ J ∈ I.powerset, (-1 : ℚ) ^ (I.card - J.card) *
          MvPolynomial.eval (fun j => (positiveDiagonal6 J j : ℚ)) (MvPolynomial.monomial a r)) =
          r * ∏ j ∈ I, ((2 : ℚ) ^ a j - 1) := by
        rw [← hprod, Finset.mul_sum]
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [MvPolynomial.eval_monomial, Finsupp.prod_pow]
        have he (j : Fin 6) : ((positiveDiagonal6 J j : ℕ) : ℚ) ^ a j =
            if j ∈ J then (2 : ℚ) ^ a j else 1 := by
          by_cases hj : j ∈ J <;> simp [positiveDiagonal6_apply, hj]
        simp_rw [he]; rw [Finset.prod_ite_mem, Finset.univ_inter]; ring
      rw [hcm]
      by_cases hle : squarefree6 I ≤ a
      · have he : squarefree6 I = a := by
          obtain ⟨b, hab⟩ := le_iff_exists_add.mp hle
          have hd := congrArg Finsupp.degree hab
          rw [← h, map_add, squarefree6_degree] at hd
          have hb : b.degree = 0 := by omega
          rw [hab, (Finsupp.degree_eq_zero_iff _).mp hb, add_zero]
        subst a
        rw [Finset.prod_eq_one (fun j hj => by norm_num [squarefree6_apply, hj])]; simp
      · obtain ⟨j, hj⟩ := not_forall.mp hle
        have hm : j ∈ I ∧ a j = 0 := by
          by_cases hi : j ∈ I <;> simp [squarefree6_apply, hi] at hj ⊢; exact hj
        rw [Finset.prod_eq_zero hm.1 (by simp [hm.2]), mul_zero, MvPolynomial.coeff_monomial]
        exact (ite_eq_right fun he => hle he.ge).symm
    · have hne : a ≠ squarefree6 I := fun h' => h (by rw [h', squarefree6_degree])
      simp [h, MvPolynomial.coeff_monomial, hne]
  | add p q hp hq => simp [map_add, mul_add, Finset.sum_add_distrib, hp, hq]

/-- Polynomial forward difference along coordinate `i : Fin 6` (used to extract `TopNonnegative6`
directly from `K1_13_6_2_3_2_1.proof`). -/
private def forwardShift6 (i : Fin 6) : Form6 →+* Form6 :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun j => MvPolynomial.X j + MvPolynomial.C (if j = i then 1 else 0))

private def polyDeltas6 : List (Fin 6) → Form6 → Form6
  | [], p => p
  | i :: rest, p => forwardShift6 i (polyDeltas6 rest p) - polyDeltas6 rest p

private def listCount6 (used : List (Fin 6)) : Grade6 :=
  Finsupp.equivFunOnFinite.symm fun i => used.count i

private lemma eval_polyDeltas6 (used : List (Fin 6)) (p : Form6) (a : Fin 6 → ℕ) :
    MvPolynomial.eval (fun j => (a j : ℚ)) (polyDeltas6 used p) =
      K1_13_6_2_3_2.deltas used (fun b => MvPolynomial.eval (fun j => (b j : ℚ)) p) a := by
  induction used generalizing a with
  | nil => rfl
  | cons i rest ih =>
    simp only [polyDeltas6, K1_13_6_2_3_2.deltas, map_sub, ← ih]
    congr 1
    let L := (MvPolynomial.eval (fun j => (a j : ℚ))).comp (forwardShift6 i)
    let R := MvPolynomial.eval (fun j => ((a + K1_13_6_2_3_2.step i) j : ℚ))
    have hLR : L = R := by
      ext j
      · simp [L, R, forwardShift6]
      · by_cases hj : j = i
        · subst hj; simp [L, R, forwardShift6, K1_13_6_2_3_2.step]
        · simp [L, R, forwardShift6, K1_13_6_2_3_2.step, hj]
    exact DFunLike.congr_fun hLR (polyDeltas6 rest p)

private lemma polyDeltas6_add (used : List (Fin 6)) (p q : Form6) :
    polyDeltas6 used (p + q) = polyDeltas6 used p + polyDeltas6 used q := by
  induction used with
  | nil => rfl
  | cons i rest ih => simp only [polyDeltas6, ih, map_add]; ring

private lemma polyDeltas6_monomial_top (used : List (Fin 6)) (b : Grade6) (r : ℚ)
    (hb : b.degree ≤ used.length) :
    polyDeltas6 used (MvPolynomial.monomial b r) =
      if b = listCount6 used then MvPolynomial.C (r * ∏ j : Fin 6, ((b j).factorial : ℚ)) else 0 := by
  induction used generalizing b r with
  | nil =>
    have hb0 : b = 0 := (Finsupp.degree_eq_zero_iff b).mp (Nat.le_zero.mp hb)
    subst hb0
    have hl0 : listCount6 [] = 0 := by ext j; simp [listCount6]
    rw [hl0, ite_eq_left rfl]; simp [polyDeltas6, MvPolynomial.monomial_zero']
  | cons i rest ih =>
    have hshift : forwardShift6 i (MvPolynomial.monomial b r) - MvPolynomial.monomial b r =
        ∑ k ∈ Finset.range (b i),
          MvPolynomial.monomial (b.erase i + Finsupp.single i k)
            (r * ((b i).choose k : ℚ)) := by
      have hm : MvPolynomial.monomial b r = MvPolynomial.X i ^ b i * MvPolynomial.monomial (b.erase i) r := by
        conv_lhs => rw [← Finsupp.erase_add_single i b, add_comm]
        exact MvPolynomial.monomial_single_add
      have her : forwardShift6 i (MvPolynomial.monomial (b.erase i) r) = MvPolynomial.monomial (b.erase i) r := by
        rw [forwardShift6, MvPolynomial.eval₂Hom_monomial, MvPolynomial.monomial_eq]
        congr 1; refine Finsupp.prod_congr fun j hj => ?_
        have hji : j ≠ i := fun h => (Finsupp.mem_support_iff.mp hj) (by simp [h])
        simp [hji]
      rw [hm, map_mul, map_pow, her, show forwardShift6 i (MvPolynomial.X i) = MvPolynomial.X i + MvPolynomial.C 1 by
        simp [forwardShift6], add_pow, Finset.sum_mul, Finset.sum_range_succ]
      simp only [map_one, one_pow, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← map_natCast (MvPolynomial.C : ℚ →+* Form6) ((b i).choose k)]
      calc MvPolynomial.X i ^ k * MvPolynomial.C ((b i).choose k : ℚ) * MvPolynomial.monomial (b.erase i) r
          = MvPolynomial.C ((b i).choose k : ℚ) * (MvPolynomial.X i ^ k * MvPolynomial.monomial (b.erase i) r) := by ring
        _ = _ := by
            rw [← MvPolynomial.monomial_single_add, MvPolynomial.C_mul_monomial,
              add_comm (Finsupp.single i k) (b.erase i), mul_comm _ r]
    -- Commute `forwardShift6 i - id` inside `polyDeltas6 rest`
    have hcomm : ∀ (l : List (Fin 6)) (q : Form6),
        forwardShift6 i (polyDeltas6 l q) - polyDeltas6 l q =
          polyDeltas6 l (forwardShift6 i q - q) := by
      intro l; induction l with
      | nil => intro q; rfl
      | cons j l' ihl =>
        intro q
        simp only [polyDeltas6, ← ihl]
        have hswap : ∀ p : Form6, forwardShift6 i (forwardShift6 j p) = forwardShift6 j (forwardShift6 i p) := by
          intro p
          have hcomp : (forwardShift6 i).comp (forwardShift6 j) = (forwardShift6 j).comp (forwardShift6 i) := by
            apply MvPolynomial.ringHom_ext
            · intro c; simp [forwardShift6]
            · intro k; simp only [RingHom.comp_apply, forwardShift6, MvPolynomial.eval₂Hom_X',
                map_add, MvPolynomial.eval₂Hom_C]; ring
          exact RingHom.congr_fun hcomp p
        rw [map_sub, map_sub, hswap]; ring
    have hpd_sum : ∀ {α : Type} (s : Finset α) (f : α → Form6),
        polyDeltas6 rest (∑ x ∈ s, f x) = ∑ x ∈ s, polyDeltas6 rest (f x) := by
      intro α s f; classical
      induction s using Finset.induction_on with
      | empty =>
        have hz : ∀ l : List (Fin 6), polyDeltas6 l 0 = 0 := by
          intro l; induction l with | nil => rfl | cons _ _ ih0 => simp [polyDeltas6, ih0]
        simpa using hz rest
      | insert a s ha ihs => rw [Finset.sum_insert ha, Finset.sum_insert ha, polyDeltas6_add, ihs]
    change forwardShift6 i (polyDeltas6 rest (MvPolynomial.monomial b r)) -
        polyDeltas6 rest (MvPolynomial.monomial b r) = _
    rw [hcomm, hshift, hpd_sum (Finset.range (b i))]
    have her_deg : (b.erase i).degree + b i = b.degree := by
      simpa using congrArg Finsupp.degree (Finsupp.erase_add_single i b)
    have hterm : ∀ k ∈ Finset.range (b i),
        polyDeltas6 rest (MvPolynomial.monomial (b.erase i + Finsupp.single i k) (r * ((b i).choose k : ℚ))) =
          if b.erase i + Finsupp.single i k = listCount6 rest then
            MvPolynomial.C (r * ((b i).choose k : ℚ) * ∏ j : Fin 6, (((b.erase i + Finsupp.single i k) j).factorial : ℚ))
          else 0 := fun k hk =>
      ih _ _ (by
        have hlt := Finset.mem_range.mp hk
        rw [map_add, Finsupp.degree_single]
        simp only [List.length_cons] at hb; omega)
    rw [Finset.sum_congr rfl hterm]
    have hlc : listCount6 (i :: rest) = listCount6 rest + unitGrade6 i := by
      ext j; by_cases hj : j = i
      · subst hj; simp [listCount6, unitGrade6]
      · simp [listCount6, unitGrade6, hj, Ne.symm hj]
    by_cases hbeq : b = listCount6 (i :: rest)
    · subst hbeq
      rw [ite_eq_left rfl, hlc]
      have hbi : (listCount6 rest + unitGrade6 i) i = listCount6 rest i + 1 := by
        simp [unitGrade6]
      have hmem : listCount6 rest i ∈ Finset.range ((listCount6 rest + unitGrade6 i) i) := by
        rw [hbi]; exact Finset.mem_range.mpr (Nat.lt_succ_self _)
      rw [Finset.sum_eq_single (listCount6 rest i)]
      · have heq : (listCount6 rest + unitGrade6 i).erase i + Finsupp.single i (listCount6 rest i) = listCount6 rest := by
          ext j; by_cases hj : j = i
          · subst hj; simp
          · simp [unitGrade6, hj]
        rw [heq, ite_eq_left rfl, hbi]
        congr 1
        have hch : ((listCount6 rest i + 1).choose (listCount6 rest i) : ℚ) = (listCount6 rest i + 1 : ℚ) := by
          rw [Nat.choose_succ_self_right]; push_cast; rfl
        rw [hch]
        have hprod_eq : (∏ j : Fin 6, (((listCount6 rest + unitGrade6 i) j).factorial : ℚ)) =
            ((listCount6 rest i + 1 : ℚ)) * (∏ j : Fin 6, (((listCount6 rest) j).factorial : ℚ)) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hbi, Nat.factorial_succ,
            Nat.cast_mul, mul_assoc]
          push_cast
          congr 2
          refine Finset.prod_congr rfl fun j hj => ?_
          have hji := (Finset.mem_erase.mp hj).1
          simp [unitGrade6, hji]
        rw [hprod_eq]; ring
      · intro k _ hkne
        refine ite_eq_right fun heq => hkne ?_
        have := congrArg (fun g : Grade6 => g i) heq; simpa using this
      · intro hnot; exact (hnot hmem).elim
    · rw [ite_eq_right hbeq]
      refine Finset.sum_eq_zero fun k hk => ite_eq_right fun heq => hbeq ?_
      have hlt := Finset.mem_range.mp hk
      have hdeg := congrArg Finsupp.degree heq
      rw [map_add, Finsupp.degree_single] at hdeg
      have hlc_deg : (listCount6 rest).degree = rest.length := by
        rw [Finsupp.degree_eq_sum]
        have : ∀ l : List (Fin 6), ∑ j : Fin 6, l.count j = l.length := by
          intro l; induction l with
          | nil => simp
          | cons a l ihl =>
            simp only [List.count_cons, List.length_cons, beq_iff_eq, Finset.sum_add_distrib, ihl]
            have h1 : ∑ j : Fin 6, (if a = j then 1 else 0) = 1 := by simp
            omega
        exact this rest
      simp only [List.length_cons] at hb
      have hki : k + 1 = b i := by omega
      rw [hlc, ← heq, add_assoc, unitGrade6, ← Finsupp.single_add, hki, Finsupp.erase_add_single]

private lemma forms_of_counts6 (σ : Type) [Finite σ] (s : σ → Fin 6)
    (J K : Ideal (MvPolynomial σ GeoField))
    (hJ : J.IsHomogeneous (piece6 s)) (hK : K.IsHomogeneous (piece6 s)) (hJK : J ≤ K) :
    ∃ p q : Form6, Represents6 p (fun t => gradedHilbert6 s J t) ∧
      Represents6 q (fun t => gradedHilbert6 s K t) ∧ TopNonnegative6 (p - q) := by
  classical
  let _ := Fintype.ofFinite σ
  let _ : LinearOrder σ := LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  let m : MonomialOrder σ := MonomialOrder.degLex
  have hrank : ∀ (I : Ideal (MvPolynomial σ GeoField)), I.IsHomogeneous (piece6 s) →
      ∀ (A : Finset (σ →₀ ℕ)), (∀ a, a ∈ m.standardExponents I ↔ a ∈ K1_13_6_2_3_2.outside A) →
      ∀ t : Grade6, (gradedHilbert6 s I t : ℚ) = K1_13_6_2_3_2.sliceCount s A (fun j => t j) := by
    intro I hI A hIA t
    have hw_eq : ∀ a : σ →₀ ℕ,
        Finsupp.weight (K1_13_6_2_3_2.step ∘ s) a = (fun j => t j) ↔
        Finsupp.weight (slotWeight6 s) a = t := by
      intro a
      constructor
      · intro h; ext j
        have hj := congrFun h j
        simpa [Finsupp.weight_apply, Finsupp.sum, Finsupp.finsetSum_apply, slotWeight6, unitGrade6,
          K1_13_6_2_3_2.step, Pi.single_apply, Finsupp.single_apply, eq_comm] using hj
      · intro h; funext j
        have hj := congrArg (fun g : Grade6 => g j) h
        simpa [Finsupp.weight_apply, Finsupp.sum, Finsupp.finsetSum_apply, slotWeight6, unitGrade6,
          K1_13_6_2_3_2.step, Pi.single_apply, Finsupp.single_apply, eq_comm] using hj
    have hset : {a | a ∈ K1_13_6_2_3_2.outside A ∧ Finsupp.weight (K1_13_6_2_3_2.step ∘ s) a = (fun j => t j)} =
        {a ∈ m.standardExponents I | Finsupp.weight (slotWeight6 s) a = t} := by
      ext a; simp only [Set.mem_ofPred_eq, hIA, hw_eq]
    rw [K1_13_6_2_3_2.sliceCount, hset]
    congr 1
    let S := MvPolynomial.restrictSupport GeoField {a ∈ m.standardExponents I | Finsupp.weight (slotWeight6 s) a = t}
    let T := (piece6 s t).map (Ideal.Quotient.mkₐ GeoField I).toLinearMap
    let L : S →ₗ[GeoField] T :=
      ((Ideal.Quotient.mkₐ GeoField I).toLinearMap.domRestrict S).codRestrict T fun z =>
        ⟨z.val, fun _ he => (z.property (MvPolynomial.mem_support_iff.mpr he)).2, rfl⟩
    have hinj : Function.Injective L := fun x y h => Subtype.ext <|
      m.eq_of_mem_standardSpace_of_sub_mem (fun _ ha => (x.property ha).1)
        (fun _ ha => (y.property ha).1) (Ideal.Quotient.eq.mp (congrArg Subtype.val h))
    have hsurj : Function.Surjective L := fun y => by
      obtain ⟨b, hb, hby⟩ := y.property
      obtain ⟨q, hq, hbq, _⟩ := m.exists_mem_standardSpace_sub_mem I b
      let r := MvPolynomial.weightedHomogeneousComponent (slotWeight6 s) t q
      have hr : r ∈ S := fun a ha => by
        have hw := MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous (R := GeoField) (w := slotWeight6 s) t q
        refine ⟨hq ?_, hw (MvPolynomial.mem_support_iff.mp ha)⟩
        change a ∈ (MvPolynomial.weightedHomogeneousComponent (slotWeight6 s) t q).support at ha
        rw [MvPolynomial.support_weightedHomogeneousComponent] at ha
        exact (Finset.mem_filter.mp ha).1
      have hbr : b - r ∈ I := by
        have hc := MvPolynomial.weightedHomogeneousComponent_mem_of_mem _ _ hI hbq t
        rwa [map_sub, MvPolynomial.weightedHomogeneousComponent_eq_self (show b.IsWeightedHomogeneous (slotWeight6 s) t from hb)] at hc
      exact ⟨⟨r, hr⟩, Subtype.ext ((Ideal.Quotient.eq.mpr hbr).symm.trans hby)⟩
    let e := LinearEquiv.ofBijective L ⟨hinj, hsurj⟩
    change Module.finrank GeoField T = _
    rw [← e.finrank_eq, Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport GeoField _),
      Nat.card_coe_set_eq]
  obtain ⟨A, hA⟩ := m.exists_finset_standardExponents_iff J
  obtain ⟨C, hC⟩ := m.exists_finset_standardExponents_iff K
  have hsub : K1_13_6_2_3_2.outside C ⊆ K1_13_6_2_3_2.outside A := fun a ha =>
    (hA a).mp fun p hp => ((hC a).mpr ha) p (hJK hp)
  have hrep_one : ∀ (E : Finset (σ →₀ ℕ)), ∃ p : Form6,
      ∀ᶠ a in Filter.atTop, MvPolynomial.eval (fun j => (a j : ℚ)) p = K1_13_6_2_3_2.sliceCount s E a := by
    intro E
    have h0sub : K1_13_6_2_3_2.outside ({0} : Finset (σ →₀ ℕ)) ⊆ K1_13_6_2_3_2.outside E := fun a ha =>
      (ha 0 (Finset.mem_singleton_self 0) (zero_le (a := a))).elim
    have hz0 : ∀ a, K1_13_6_2_3_2.sliceCount s ({0} : Finset (σ →₀ ℕ)) a = 0 := fun a => by
      have hemp : {e : σ →₀ ℕ | e ∈ K1_13_6_2_3_2.outside ({0} : Finset (σ →₀ ℕ)) ∧
          Finsupp.weight (K1_13_6_2_3_2.step ∘ s) e = a} = ∅ := by
        ext e; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro he; exact (he 0 (Finset.mem_singleton_self 0) (zero_le (a := e))).elim
      simp [K1_13_6_2_3_2.sliceCount, hemp]
    obtain ⟨⟨p, hp⟩, _⟩ := K1_13_6_2_3_2_1.proof s E {0} h0sub
    exact ⟨p, hp.mono fun a ha => by simpa [hz0 a] using ha⟩
  obtain ⟨p, hp_ev⟩ := hrep_one A
  obtain ⟨q, hq_ev⟩ := hrep_one C
  obtain ⟨⟨_, _⟩, hdel⟩ := K1_13_6_2_3_2_1.proof s A C hsub
  have hp_rep : Represents6 p (fun t => gradedHilbert6 s J t) := by
    obtain ⟨a0, ha0⟩ := Filter.eventually_atTop.mp hp_ev
    refine ⟨Finset.univ.sup a0, fun t ht => ?_⟩
    dsimp only
    rw [hrank J hJ A hA t]
    exact ha0 (fun j => t j) fun j => (Finset.le_sup (Finset.mem_univ j)).trans (ht j)
  have hq_rep : Represents6 q (fun t => gradedHilbert6 s K t) := by
    obtain ⟨a0, ha0⟩ := Filter.eventually_atTop.mp hq_ev
    refine ⟨Finset.univ.sup a0, fun t ht => ?_⟩
    dsimp only
    rw [hrank K hK C hC t]
    exact ha0 (fun j => t j) fun j => (Finset.le_sup (Finset.mem_univ j)).trans (ht j)
  refine ⟨p, q, hp_rep, hq_rep, ?_⟩
  intro m0 hm0
  let used : List (Fin 6) := (List.finRange 6).flatMap fun i => List.replicate (m0 i) i
  have hlc_m0 : listCount6 used = m0 := by
    ext j
    have hcount_flat : ∀ (l : List (Fin 6)), l.Nodup → j ∈ l →
        (l.flatMap fun i => List.replicate (m0 i) i).count j = m0 j := by
      intro l; induction l with
      | nil => intro _ hj; simp at hj
      | cons a l ihl =>
        intro hnd hj
        rw [List.nodup_cons] at hnd
        rw [List.flatMap_cons, List.count_append, List.count_replicate]
        rcases List.mem_cons.mp hj with rfl | hjl
        · have h0 : (l.flatMap fun i => List.replicate (m0 i) i).count j = 0 := by
            rw [List.count_eq_zero]; intro hmem
            obtain ⟨i, hil, hrep⟩ := List.mem_flatMap.mp hmem
            exact hnd.1 ((List.eq_of_mem_replicate hrep) ▸ hil)
          simp [h0]
        · have hne : j ≠ a := fun h => hnd.1 (h ▸ hjl)
          simp [hne.symm, ihl hnd.2 hjl]
    exact hcount_flat (List.finRange 6) (List.nodup_finRange 6) (List.mem_finRange j)
  have hlen : used.length = m0.degree := by
    rw [Finsupp.degree_eq_sum]
    have hsum : ∀ (l : List (Fin 6)), (l.flatMap fun i => List.replicate (m0 i) i).length =
        (l.map fun i => m0 i).sum := by
      intro l; induction l with
      | nil => simp
      | cons a l ihl => simp [List.flatMap_cons, List.length_append, ihl]
    rw [hsum]
    simp [Fin.sum_univ_six, List.finRange]
    omega
  have hpd : polyDeltas6 used (p - q) =
      MvPolynomial.C ((p - q).coeff m0 * ∏ j : Fin 6, ((m0 j).factorial : ℚ)) := by
    have hpd_sum : ∀ {α : Type} (S : Finset α) (f : α → Form6),
        polyDeltas6 used (∑ x ∈ S, f x) = ∑ x ∈ S, polyDeltas6 used (f x) := by
      intro α S f; induction S using Finset.induction_on with
      | empty =>
        have hz : ∀ l : List (Fin 6), polyDeltas6 l 0 = 0 := by
          intro l; induction l with | nil => rfl | cons _ _ ih0 => simp [polyDeltas6, ih0]
        simpa using hz used
      | insert a S ha ihS => rw [Finset.sum_insert ha, Finset.sum_insert ha, polyDeltas6_add, ihS]
    conv_lhs => rw [← (p - q).support_sum_monomial_coeff]
    rw [hpd_sum (p - q).support]
    by_cases hm_sup : m0 ∈ (p - q).support
    · rw [Finset.sum_eq_single m0]
      · rw [polyDeltas6_monomial_top used m0 _ (by rw [hlen]),
          hlc_m0, ite_eq_left rfl]
      · intro b hb hne
        rw [polyDeltas6_monomial_top used b _ (by rw [hlen]; exact (MvPolynomial.le_totalDegree hb).trans hm0),
          hlc_m0, ite_eq_right hne]
      · intro hnot; exact (hnot hm_sup).elim
    · rw [MvPolynomial.notMem_support_iff.mp hm_sup, zero_mul, map_zero]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hne : b ≠ m0 := fun h => hm_sup (h ▸ hb)
      rw [polyDeltas6_monomial_top used b _ (by rw [hlen]; exact (MvPolynomial.le_totalDegree hb).trans hm0),
        hlc_m0, ite_eq_right hne]
  have hdiff_ev : (fun a => MvPolynomial.eval (fun j => (a j : ℚ)) (p - q)) =ᶠ[Filter.atTop]
      (fun a => K1_13_6_2_3_2.sliceCount s A a - K1_13_6_2_3_2.sliceCount s C a) := by
    filter_upwards [hp_ev, hq_ev] with a ha hb
    rw [map_sub, ha, hb]
  have hdel_congr : ∀ (l : List (Fin 6)) {H G : (Fin 6 → ℕ) → ℚ},
      H =ᶠ[Filter.atTop] G → K1_13_6_2_3_2.deltas l H =ᶠ[Filter.atTop] K1_13_6_2_3_2.deltas l G := by
    intro l; induction l with
    | nil => intro _ _ h; exact h
    | cons i l ihl =>
      intro H G h
      have hih := ihl h
      have hsh : (fun a => K1_13_6_2_3_2.deltas l H (a + K1_13_6_2_3_2.step i)) =ᶠ[Filter.atTop]
          (fun a => K1_13_6_2_3_2.deltas l G (a + K1_13_6_2_3_2.step i)) := by
        obtain ⟨a0, ha0⟩ := Filter.eventually_atTop.mp hih
        exact Filter.eventually_atTop.mpr ⟨a0, fun b hb => ha0 _ (hb.trans fun j => Nat.le_add_right _ _)⟩
      filter_upwards [hsh, hih] with a h1 h2; exact congrArg₂ (· - ·) h1 h2
  have hnonneg_ev : ∀ᶠ (a : Fin 6 → ℕ) in Filter.atTop,
      0 ≤ (p - q).coeff m0 * ∏ j : Fin 6, ((m0 j).factorial : ℚ) := by
    filter_upwards [hdel_congr used hdiff_ev, hdel used] with a heq hpos
    have hval := eval_polyDeltas6 used (p - q) a
    rw [hpd, MvPolynomial.eval_C] at hval
    linarith
  obtain ⟨a, ha⟩ := hnonneg_ev.exists
  have hfac_pos : (0 : ℚ) < ∏ j : Fin 6, ((m0 j).factorial : ℚ) :=
    Finset.prod_pos fun j _ => Nat.cast_pos.mpr (Nat.factorial_pos (m0 j))
  exact nonneg_of_mul_nonneg_left ha hfac_pos

private def previous6 (i : Fin 6) : Form6 →+* Form6 :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun j => MvPolynomial.X j + MvPolynomial.C (if j = i then -1 else 0))

private def backwardDiff6 (i : Fin 6) : Form6 →+ Form6 :=
  AddMonoidHom.id Form6 - (previous6 i).toAddMonoidHom

private lemma previous6_eval (i : Fin 6) (p : Form6) (t : Grade6) :
    MvPolynomial.eval (fun j => ((t + unitGrade6 i) j : ℚ)) (previous6 i p) =
      MvPolynomial.eval (fun j => (t j : ℚ)) p := by
  let L := (MvPolynomial.eval (fun j => ((t + unitGrade6 i) j : ℚ))).comp (previous6 i)
  let R := MvPolynomial.eval (fun j => (t j : ℚ))
  have h : L = R := by
    ext j
    · simp [L, R, previous6]
    · by_cases hij : i = j
      · subst j; simp [L, R, previous6, unitGrade6]
      · simp [L, R, previous6, unitGrade6, Finsupp.single_apply, hij, Ne.symm hij]
  exact DFunLike.congr_fun h p

private lemma eq_sub_previous6 (i : Fin 6) {f g h : Grade6 → ℕ} {p q r : Form6}
    (hp : Represents6 p (fun t => f t)) (hq : Represents6 q (fun t => g t))
    (hr : Represents6 r (fun t => h t))
    (hex : ∀ t, f (t + unitGrade6 i) + h t = g (t + unitGrade6 i)) :
    p = q - previous6 i r := by
  obtain ⟨N, hN⟩ := hp; obtain ⟨M, hM⟩ := hq; obtain ⟨L, hL⟩ := hr
  refine eq_of_grid6 (N := max (max N M) L + 1) fun u hu => ?_
  have he (j : Fin 6) : unitGrade6 i j ≤ 1 := by simp only [unitGrade6, Finsupp.single_apply]; split <;> omega
  let t : Grade6 := Finsupp.equivFunOnFinite.symm fun j => u j - unitGrade6 i j
  have hut : t + unitGrade6 i = u := by
    ext j; have := hu j; have := he j; change u j - unitGrade6 i j + unitGrade6 i j = u j; omega
  have hprev : MvPolynomial.eval (fun j => (u j : ℚ)) (previous6 i r) = MvPolynomial.eval (fun j => (t j : ℚ)) r := by
    rw [← hut, previous6_eval]
  rw [map_sub, hprev, hN _ (fun j => by have := hu j; omega), hM _ (fun j => by have := hu j; omega),
    hL _ (fun j => by have := hu j; have := he j; change L ≤ u j - unitGrade6 i j; omega), eq_sub_iff_add_eq]
  change (f u : ℚ) + (h t : ℚ) = (g u : ℚ)
  exact_mod_cast (hut ▸ hex t)

private lemma backwardDiff6_monomial (i : Fin 6) (a : Grade6) (r : ℚ) :
    backwardDiff6 i (MvPolynomial.monomial a r) =
      ∑ k ∈ Finset.range (a i),
        MvPolynomial.monomial (a.erase i + Finsupp.single i k)
          (-(r * ((-1 : ℚ) ^ (a i - k) * ((a i).choose k : ℚ)))) := by
  have her : previous6 i (MvPolynomial.monomial (a.erase i) r) = MvPolynomial.monomial (a.erase i) r := by
    rw [previous6, MvPolynomial.eval₂Hom_monomial, MvPolynomial.monomial_eq]
    congr 1; refine Finsupp.prod_congr fun j hj => ?_
    have hji : j ≠ i := fun h => (Finsupp.mem_support_iff.mp hj) (by simp [h])
    simp [hji]
  have hm : MvPolynomial.monomial a r = MvPolynomial.X i ^ a i * MvPolynomial.monomial (a.erase i) r := by
    conv_lhs => rw [← Finsupp.erase_add_single i a, add_comm]
    exact MvPolynomial.monomial_single_add
  have hsh : previous6 i (MvPolynomial.monomial a r) =
      ∑ k ∈ Finset.range (a i + 1),
        MvPolynomial.monomial (a.erase i + Finsupp.single i k)
          (r * ((-1 : ℚ) ^ (a i - k) * ((a i).choose k : ℚ))) := by
    rw [hm, map_mul, map_pow, her, show previous6 i (MvPolynomial.X i) = MvPolynomial.X i + MvPolynomial.C (-1) by
      simp [previous6], add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← map_pow, ← map_natCast (MvPolynomial.C : ℚ →+* Form6) ((a i).choose k)]
    calc _ = (MvPolynomial.C ((-1 : ℚ) ^ (a i - k)) * MvPolynomial.C ((a i).choose k : ℚ)) *
            (MvPolynomial.X i ^ k * MvPolynomial.monomial (a.erase i) r) := by ring
      _ = _ := by
          rw [← map_mul, ← MvPolynomial.monomial_single_add, MvPolynomial.C_mul_monomial,
            add_comm (Finsupp.single i k) (a.erase i), mul_comm _ r]
  change MvPolynomial.monomial a r - previous6 i (MvPolynomial.monomial a r) = _
  rw [hsh, Finset.sum_range_succ]; simp [Finsupp.erase_add_single, ← Finset.sum_neg_distrib]

private lemma backwardDiff6_coeff_eq_zero (i : Fin 6) {p : Form6} (a : Grade6)
    (h : p.totalDegree ≤ a.degree) : (backwardDiff6 i p).coeff a = 0 := by
  classical
  rw [← p.support_sum_monomial_coeff, map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun b hb => ?_
  have hb' : b.degree ≤ a.degree := (MvPolynomial.le_totalDegree hb).trans h
  rw [backwardDiff6_monomial, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun k hk => MvPolynomial.coeff_eq_zero_of_totalDegree_lt ?_
  have hd : (b.erase i).degree + b i = b.degree := by simpa using congrArg Finsupp.degree (Finsupp.erase_add_single i b)
  have hk' := Finset.mem_range.mp hk
  have hlt : (b.erase i + Finsupp.single i k).degree < a.degree := by
    rw [map_add, Finsupp.degree_single]; omega
  exact (MvPolynomial.totalDegree_monomial_le _ _).trans_lt hlt

private lemma backwardDiff6_degree_le (i : Fin 6) {p : Form6} {d : ℕ}
    (h : p.totalDegree ≤ d + 1) : (backwardDiff6 i p).totalDegree ≤ d := by
  refine Finset.sup_le fun a ha => ?_; by_contra! hda
  exact (MvPolynomial.mem_support_iff.mp ha) (backwardDiff6_coeff_eq_zero i a (h.trans hda))

private lemma previous6_coeff (i : Fin 6) {p : Form6} (a : Grade6) (h : p.totalDegree ≤ a.degree) :
    (previous6 i p).coeff a = p.coeff a := by
  have hz := backwardDiff6_coeff_eq_zero i a h
  change (p - previous6 i p).coeff a = 0 at hz
  rw [MvPolynomial.coeff_sub] at hz; exact (sub_eq_zero.mp hz).symm

private lemma previous6_degree_le (i : Fin 6) {p : Form6} {d : ℕ} (h : p.totalDegree ≤ d) :
    (previous6 i p).totalDegree ≤ d := by
  refine Finset.sup_le fun a ha => ?_; by_contra! hda
  exact (MvPolynomial.mem_support_iff.mp ha)
    ((previous6_coeff i a (h.trans hda.le)).trans (MvPolynomial.coeff_eq_zero_of_totalDegree_lt (h.trans_lt hda)))

private lemma backwardDiff6_coeff_squarefree (i : Fin 6) {I : Finset (Fin 6)} (hi : i ∉ I)
    {p : Form6} (h : p.totalDegree ≤ I.card + 1) :
    (backwardDiff6 i p).coeff (squarefree6 I) = p.coeff (squarefree6 (insert i I)) := by
  classical
  have ha : squarefree6 I i = 0 := by simp [squarefree6_apply, hi]
  rw [squarefree6_insert hi, ← p.support_sum_monomial_coeff, map_sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hbd : b.degree ≤ (squarefree6 I).degree + 1 := by
    rw [squarefree6_degree]; exact (MvPolynomial.le_totalDegree hb).trans h
  rw [backwardDiff6_monomial, MvPolynomial.coeff_sum]
  by_cases he : b = squarefree6 I + unitGrade6 i
  · subst b
    have hv : (squarefree6 I + unitGrade6 i) i = 1 := by simp [unitGrade6, ha]
    have herr : (squarefree6 I + unitGrade6 i).erase i + Finsupp.single i 0 = squarefree6 I := by
      ext j; by_cases hj : j = i <;> simp [unitGrade6, hj, ha]
    rw [hv, Finset.sum_range_one, herr]; norm_num
  · rw [MvPolynomial.coeff_monomial, ite_eq_right he]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [MvPolynomial.coeff_monomial, ite_eq_right]
    intro heq
    have hk0 : k = 0 := by simpa [ha] using congrArg (fun t : Grade6 => t i) heq
    subst k
    have heq' : squarefree6 I = b.erase i := by simpa using heq.symm
    have hd : (b.erase i).degree + b i = b.degree := by simpa using congrArg Finsupp.degree (Finsupp.erase_add_single i b)
    have hk' := Finset.mem_range.mp hk
    rw [← heq'] at hd
    have hbi : b i = 1 := by omega
    exact he (by rw [heq', unitGrade6, ← hbi, Finsupp.erase_add_single])

private lemma homogeneous_cut_exact6 {σ : Type} [Finite σ] (s : σ → Fin 6)
    (J : Ideal (MvPolynomial σ GeoField)) (hJ : J.IsHomogeneous (piece6 s))
    (i : Fin 6) (g : MvPolynomial σ GeoField) (hg : g ∈ piece6 s (unitGrade6 i)) :
    (J ⊔ Ideal.span {g}).IsHomogeneous (piece6 s) ∧
      ∀ t : Grade6, gradedHilbert6 s (J ⊔ Ideal.span {g}) (t + unitGrade6 i) +
        gradedHilbert6 s (J.colon {g}) t = gradedHilbert6 s J (t + unitGrade6 i) := by
  have hcmul : ∀ (a : MvPolynomial σ GeoField) (t : Grade6),
      MvPolynomial.weightedHomogeneousComponent (slotWeight6 s) (t + unitGrade6 i) (a * g) =
        MvPolynomial.weightedHomogeneousComponent (slotWeight6 s) t a * g := by
    intro a t
    induction a using MvPolynomial.induction_on' with
    | monomial b r =>
      have hb := MvPolynomial.isWeightedHomogeneous_monomial (slotWeight6 s) b r rfl
      have hg' : g.IsWeightedHomogeneous (slotWeight6 s) (unitGrade6 i) := hg
      simp only [MvPolynomial.weightedHomogeneousComponent_of_mem (hb.mul hg'),
        MvPolynomial.weightedHomogeneousComponent_of_mem hb, add_right_cancel_iff]
      split <;> simp_all
    | add a b ha hb => simp [add_mul, ha, hb]
  have hspan : (Ideal.span {g}).IsHomogeneous (piece6 s) :=
    Ideal.homogeneous_span _ _ fun x hx => by obtain rfl : x = g := hx; exact ⟨unitGrade6 i, hg⟩
  refine ⟨hJ.sup hspan, fun t => ?_⟩
  let K := J ⊔ Ideal.span {g}
  let A := J.colon {g}
  let q := Ideal.Quotient.factorₐ GeoField (show J ≤ K from le_sup_left)
  let QP (I : Ideal (MvPolynomial σ GeoField)) (u : Grade6) :=
    (piece6 s u).map (Ideal.Quotient.mkₐ GeoField I).toLinearMap
  let cut : QP J (t + unitGrade6 i) →ₗ[GeoField] QP K (t + unitGrade6 i) :=
    (q.toLinearMap.domRestrict _).codRestrict _ fun y => by
      obtain ⟨b, hb, hby⟩ := y.property; exact ⟨b, hb, by simpa [q] using congrArg q hby⟩
  have hsurj : Function.Surjective cut := fun y => by
    obtain ⟨b, hb, hby⟩ := y.property
    exact ⟨⟨Ideal.Quotient.mk J b, ⟨b, hb, rfl⟩⟩, Subtype.ext (by simpa [cut, q] using hby)⟩
  let mu : (MvPolynomial σ GeoField ⧸ A) →ₗ[GeoField] (MvPolynomial σ GeoField ⧸ J) :=
    Submodule.liftQ (A.restrictScalars GeoField)
      (((Ideal.Quotient.mkₐ GeoField J).toLinearMap).comp (LinearMap.mulRight GeoField g))
      (fun a ha => by
        change Ideal.Quotient.mk J (a * g) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.mem_colon_singleton.mp ha))
  have hmu_inj : Function.Injective mu := by
    rw [← LinearMap.ker_eq_bot]; apply LinearMap.ker_eq_bot'.mpr
    intro y hy; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    change Ideal.Quotient.mk J (a * g) = 0 at hy
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.mem_colon_singleton.mpr
      (Ideal.Quotient.eq_zero_iff_mem.mp hy))
  let emb : QP A t →ₗ[GeoField] QP J (t + unitGrade6 i) :=
    (mu.domRestrict _).codRestrict _ fun y => by
      obtain ⟨b, hb, hby⟩ := y.property
      refine ⟨b * g, MvPolynomial.IsWeightedHomogeneous.mul hb hg, ?_⟩
      change Ideal.Quotient.mk J (b * g) = mu y.val
      rw [← hby]; rfl
  have hinj : Function.Injective emb := fun y z h => Subtype.ext (hmu_inj (congrArg Subtype.val h))
  have hker : LinearMap.ker cut = LinearMap.range emb := by
    ext y; obtain ⟨b, hb, hby⟩ := y.property
    have hy : y = ⟨Ideal.Quotient.mk J b, ⟨b, hb, rfl⟩⟩ := Subtype.ext hby.symm
    rw [hy, LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hz
      have hkb : b ∈ K := Ideal.Quotient.eq_zero_iff_mem.mp (by simpa [cut, q] using congrArg Subtype.val hz)
      obtain ⟨a, ha, c, hc, hac⟩ := Submodule.mem_sup.mp hkb
      obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp hc
      let dm := MvPolynomial.weightedHomogeneousComponent (slotWeight6 s) t d
      have hdm : dm ∈ piece6 s t := MvPolynomial.weightedHomogeneousComponent_mem _ _ _
      have ha' := MvPolynomial.weightedHomogeneousComponent_mem_of_mem _ _ hJ ha (t + unitGrade6 i)
      have hdecomp := congrArg (MvPolynomial.weightedHomogeneousComponent (slotWeight6 s) (t + unitGrade6 i)) hac
      rw [map_add, hcmul, MvPolynomial.weightedHomogeneousComponent_eq_self (show b.IsWeightedHomogeneous _ _ from hb)] at hdecomp
      refine ⟨⟨Ideal.Quotient.mk A dm, ⟨dm, hdm, rfl⟩⟩, Subtype.ext ?_⟩
      change Ideal.Quotient.mk J (dm * g) = Ideal.Quotient.mk J b
      rw [← hdecomp, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha', zero_add]
    · rintro ⟨z, hz⟩; obtain ⟨a, _, haz⟩ := z.property
      apply Subtype.ext; change Ideal.Quotient.mk K b = 0
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      have he := congrArg Subtype.val hz
      change mu z.val = Ideal.Quotient.mk J b at he
      rw [← haz] at he; change Ideal.Quotient.mk J (a * g) = Ideal.Quotient.mk J b at he
      rw [Ideal.Quotient.eq] at he
      have hb_eq : b = a * g - (a * g - b) := by ring
      rw [hb_eq]; exact K.sub_mem (Ideal.mem_sup_right (Ideal.mem_span_singleton'.mpr ⟨a, rfl⟩))
        (Ideal.mem_sup_left he)
  have hfin_piece (u : Grade6) : Finite {a : σ →₀ ℕ | Finsupp.weight (slotWeight6 s) a = u} := by
    classical
    let _ := Fintype.ofFinite σ
    have hsub : {a : σ →₀ ℕ | Finsupp.weight (slotWeight6 s) a = u} ⊆
        {a : σ →₀ ℕ | a.degree ≤ ∑ x : σ, u (s x)} := fun a ha => by
      change a.degree ≤ _; rw [Finsupp.degree_eq_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have hx := congrArg (fun g : Grade6 => g (s x)) ha
      rw [← hx, Finsupp.weight_eq_sum, Finsupp.finsetSum_apply]
      have hterm : a x ≤ ∑ y : σ, a y * (slotWeight6 s y) (s x) := by
        calc a x = a x * (slotWeight6 s x) (s x) := by simp [slotWeight6, unitGrade6]
          _ ≤ ∑ y : σ, a y * (slotWeight6 s y) (s x) :=
            Finset.single_le_sum (f := fun y : σ => a y * (slotWeight6 s y) (s x))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
      simpa using hterm
    exact ((Finsupp.finite_of_degree_le _).subset hsub).to_subtype
  have hfin_J : Module.Finite GeoField (QP J (t + unitGrade6 i)) := by
    have hfin_p : Module.Finite GeoField (piece6 s (t + unitGrade6 i)) := by
      rw [piece6, MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported]
      have := hfin_piece (t + unitGrade6 i)
      exact Module.Finite.of_basis (MvPolynomial.basisRestrictSupport GeoField _)
    exact Module.Finite.map _ _
  have hrk := LinearMap.finrank_range_add_finrank_ker cut
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker,
    ← (LinearEquiv.ofInjective emb hinj).finrank_eq] at hrk
  exact hrk

lemma gradedIdeal6_homogeneous (B : Family6) (P : Ideal GeoJets6) :
    (gradedIdeal6 B P).IsHomogeneous (piece6 (slot6 B)) :=
  ((P.comap (taggedMap6 B)).homogeneousCore (piece6 (slot6 B))).isHomogeneous

lemma mem_gradedIdeal6_of_grade {B : Family6} {P : Ideal GeoJets6} {a : SlotRing6 B} {t : Grade6}
    (ha : a ∈ piece6 (slot6 B) t) : a ∈ gradedIdeal6 B P ↔ taggedMap6 B a ∈ P :=
  ⟨fun h => Ideal.toIdeal_homogeneousCore_le (piece6 (slot6 B)) (P.comap (taggedMap6 B)) h,
   fun h => Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨t, ha⟩ h⟩

lemma diagonal_sum6 (B : Family6) (t : Grade6) :
    diagonalExponents6 B t = ∑ i : Fin 6, (t i) • B i := by
  have hstep : ∀ (S : Set Exponent6) (k : ℕ),
      {m | ∃ f : Fin k → Exponent6, (∀ j, f j ∈ S) ∧ m = ∑ j, f j} = k • S := by
    intro S k; induction k with
    | zero =>
      ext m; simp only [Set.mem_ofPred_eq, zero_smul, Set.mem_zero]
      exact ⟨fun ⟨_, _, h⟩ => by simp [h], fun h => ⟨fun j => j.elim0, fun j => j.elim0, by simp [h]⟩⟩
    | succ k ih =>
      ext m; rw [succ_nsmul]; simp only [Set.mem_ofPred_eq]; constructor
      · rintro ⟨f, hf, rfl⟩; rw [Fin.sum_univ_castSucc]
        exact Set.add_mem_add (ih ▸ ⟨fun j => f j.castSucc, fun j => hf j.castSucc, rfl⟩) (hf (Fin.last k))
      · rintro ⟨a, ha, b, hb, rfl⟩; rw [← ih] at ha; rcases ha with ⟨f, hf, rfl⟩
        exact ⟨Fin.snoc f b, fun j => Fin.lastCases (by simpa using hb) (fun j' => by simpa using hf j') j,
          by rw [Fin.sum_univ_castSucc]; simp⟩
  have hmem_sum : ∀ (S : Finset (Fin 6)) (f : Fin 6 → Exponent6) (T : Fin 6 → Set Exponent6),
      (∀ i ∈ S, f i ∈ T i) → (∑ i ∈ S, f i) ∈ ∑ i ∈ S, T i := by
    intro S f T h; induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact Set.add_mem_add (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
  ext m; constructor
  · rintro ⟨u, hu, rfl⟩
    exact hmem_sum Finset.univ _ _ fun i _ => (hstep (B i) (t i)) ▸ ⟨u i, hu i, rfl⟩
  · intro hm
    rw [Fin.sum_univ_six] at hm
    rcases hm with ⟨_, ⟨_, ⟨_, ⟨_, ⟨a0, ha0, a1, ha1, rfl⟩, a2, ha2, rfl⟩, a3, ha3, rfl⟩, a4, ha4, rfl⟩, a5, ha5, rfl⟩
    rw [← hstep] at ha0 ha1 ha2 ha3 ha4 ha5
    rcases ha0 with ⟨u0, hu0, rfl⟩; rcases ha1 with ⟨u1, hu1, rfl⟩; rcases ha2 with ⟨u2, hu2, rfl⟩
    rcases ha3 with ⟨u3, hu3, rfl⟩; rcases ha4 with ⟨u4, hu4, rfl⟩; rcases ha5 with ⟨u5, hu5, rfl⟩
    refine ⟨fun i => match i with
      | ⟨0, _⟩ => u0 | ⟨1, _⟩ => u1 | ⟨2, _⟩ => u2 | ⟨3, _⟩ => u3 | ⟨4, _⟩ => u4 | ⟨5, _⟩ => u5,
      fun i => by fin_cases i <;> [exact hu0; exact hu1; exact hu2; exact hu3; exact hu4; exact hu5], ?_⟩
    rw [Fin.sum_univ_six]

lemma diagonal_nsmul6 (B : Family6) (t : Grade6) (n : ℕ) :
    diagonalExponents6 B (n • t) = n • diagonalExponents6 B t := by
  rw [diagonal_sum6, diagonal_sum6]
  induction n with
  | zero => simp
  | succ k ih =>
    have hstep : (∑ i : Fin 6, ((k + 1) • t) i • B i) =
        (∑ i : Fin 6, (k • t) i • B i) + (∑ i : Fin 6, (t i) • B i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Finsupp.smul_apply, smul_eq_mul]
      rw [Nat.succ_mul, add_nsmul]
    rw [hstep, ih, succ_nsmul]

lemma diagonal_hilbert6 (B : Family6) [∀ i, Finite (B i)] (h0 : ∀ i, 0 ∈ B i)
    (P : Ideal GeoJets6) (t : Grade6) (n : ℕ) :
    gradedHilbert6 (slot6 B) (gradedIdeal6 B P) (n • t) =
      MvPolynomial.affineHilbertFunction (diagonalIdeal6 B P t) n := by
  let S := diagonalExponents6 B t
  have h0S : (0 : Exponent6) ∈ S := ⟨fun _ _ => 0, fun i _ => h0 i, by simp⟩
  have htag : (piece6 (slot6 B) (n • t)).map (taggedMap6 B).toLinearMap =
      MvPolynomial.restrictSupport GeoField (diagonalExponents6 B (n • t)) := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap, piece6, MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported]
      change MvPolynomial.restrictSupport GeoField {d : Generator6 B →₀ ℕ | Finsupp.weight (slotWeight6 (slot6 B)) d = n • t} ≤ _
      rw [MvPolynomial.restrictSupport_eq_span, Submodule.span_le]
      rintro _ ⟨d, hd, rfl⟩
      change taggedMap6 B (MvPolynomial.monomial d 1) ∈
        MvPolynomial.restrictSupport GeoField (diagonalExponents6 B (n • t))
      have hmon : taggedMap6 B (MvPolynomial.monomial d 1) =
          MvPolynomial.monomial (Finsupp.weight (fun v : Generator6 B => v.2.val) d) 1 := by
        rw [taggedMap6, MvPolynomial.aeval_monomial, Finsupp.prod, Finsupp.weight_apply, Finsupp.sum]
        simp only [MvPolynomial.monomial_pow, one_pow, ← MvPolynomial.monomial_sum_one,
          MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_monomial, mul_one]
      rw [hmon, MvPolynomial.monomial_mem_restrictSupport]
      left
      have hexp : ∀ e : Generator6 B →₀ ℕ, Finsupp.weight (fun v : Generator6 B => v.2.val) e ∈
          diagonalExponents6 B (Finsupp.weight (slotWeight6 (slot6 B)) e) := by
        intro e; induction e using Finsupp.induction_linear with
        | zero => simp only [map_zero]; exact ⟨fun _ _ => 0, fun i _ => h0 i, by simp⟩
        | add a b ha hb =>
          rw [map_add, map_add, diagonal_sum6]
          rw [diagonal_sum6] at ha hb
          have hadd_set : (∑ i : Fin 6, (Finsupp.weight (slotWeight6 (slot6 B)) a i) • B i) +
              (∑ i : Fin 6, (Finsupp.weight (slotWeight6 (slot6 B)) b i) • B i) =
              ∑ i : Fin 6, ((Finsupp.weight (slotWeight6 (slot6 B)) a i) • B i +
                (Finsupp.weight (slotWeight6 (slot6 B)) b i) • B i) := by
            clear * -; simp only [Fin.sum_univ_six]; ac_rfl
          have heq_sum : (∑ i : Fin 6, ((Finsupp.weight (slotWeight6 (slot6 B)) a +
              Finsupp.weight (slotWeight6 (slot6 B)) b) i) • B i) =
              ∑ i : Fin 6, ((Finsupp.weight (slotWeight6 (slot6 B)) a i) • B i +
                (Finsupp.weight (slotWeight6 (slot6 B)) b i) • B i) :=
            Finset.sum_congr rfl fun i _ => by rw [Finsupp.add_apply, add_nsmul]
          rw [heq_sum, ← hadd_set]; exact Set.add_mem_add ha hb
        | single v k =>
          rw [Finsupp.weight_single, Finsupp.weight_single, diagonal_nsmul6]
          have hv : v.2.val ∈ diagonalExponents6 B (slotWeight6 (slot6 B) v) := by
            rw [diagonal_sum6]
            have : (∑ i : Fin 6, (slotWeight6 (slot6 B) v i) • B i) = B v.1 := by
              rw [Finset.sum_eq_single v.1]
              · simp [slotWeight6, slot6, unitGrade6]
              · intro j _ hj; simp [slotWeight6, slot6, unitGrade6, Ne.symm hj]
              · intro h; exact (h (Finset.mem_univ _)).elim
            rw [this]; exact v.2.property
          induction k with
          | zero => simp
          | succ k ih => rw [succ_nsmul, succ_nsmul]; exact Set.add_mem_add ih hv
      have hhd : Finsupp.weight (slotWeight6 (slot6 B)) d = n • t := hd
      rw [← hhd]; exact hexp d
    · rw [MvPolynomial.restrictSupport_eq_span, Submodule.span_le]
      rintro _ ⟨m, ⟨u, hu, rfl⟩, rfl⟩
      classical
      let v (i : Fin 6) (j : Fin ((n • t) i)) : Generator6 B := ⟨i, ⟨u i j, hu i j⟩⟩
      let d : Generator6 B →₀ ℕ := ∑ i, ∑ j, Finsupp.single (v i j) 1
      have hg : Finsupp.weight (slotWeight6 (slot6 B)) d = n • t := by
        simp only [d, map_sum, Finsupp.weight_single, one_smul, slotWeight6, slot6, v, Fin.sum_const]
        ext i; rw [Finsupp.finsetSum_apply]; simp [unitGrade6, Finsupp.single_apply]
      refine ⟨MvPolynomial.monomial d 1, MvPolynomial.isWeightedHomogeneous_monomial _ _ _ hg, ?_⟩
      change taggedMap6 B (MvPolynomial.monomial d 1) = _
      rw [taggedMap6, MvPolynomial.aeval_monomial]
      have h1 : ∀ x : Generator6 B →₀ ℕ,
          (x.prod fun k e => (MvPolynomial.monomial k.2.val (1 : GeoField)) ^ e) =
            MvPolynomial.monomial (Finsupp.weight (fun v : Generator6 B => v.2.val) x) 1 := fun x => by
        rw [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum]
        simp only [MvPolynomial.monomial_pow, one_pow, ← MvPolynomial.monomial_sum_one]
      rw [h1]; simp only [MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_monomial, mul_one, d,
        map_sum, Finsupp.weight_single, one_smul, v]
  have hle : gradedIdeal6 B P ≤ P.comap (taggedMap6 B) :=
    Ideal.toIdeal_homogeneousCore_le (piece6 (slot6 B)) _
  have hgr := quotient_image_finrank6 (piece6 (slot6 B) (n • t)) (gradedIdeal6 B P) P
    (taggedMap6 B) hle (fun _ ha => (mem_gradedIdeal6_of_grade ha).mpr)
  have haff := quotient_image_finrank6 (MvPolynomial.restrictTotalDegree S GeoField n)
    (diagonalIdeal6 B P t) P (MvPolynomial.monomialMap GeoField S) le_rfl (fun _ _ h => h)
  change Module.finrank GeoField ((piece6 (slot6 B) (n • t)).map
      (Ideal.Quotient.mkₐ GeoField (gradedIdeal6 B P)).toLinearMap) =
    Module.finrank GeoField ((MvPolynomial.restrictTotalDegree S GeoField n).map
      (Ideal.Quotient.mkₐ GeoField (diagonalIdeal6 B P t)).toLinearMap)
  rw [hgr, haff, htag, affine_image_gen S h0S n, diagonal_nsmul6]

private lemma line_of_diagonal6 (B : Family6) [∀ i, Finite (B i)] (h0 : ∀ i, 0 ∈ B i)
    (P : Ideal GeoJets6) {p : Form6}
    (hp : Represents6 p (fun t => gradedHilbert6 (slot6 B) (gradedIdeal6 B P) t))
    (t : Grade6) (ht : ∀ j, 0 < t j) :
    line6 t p = MvPolynomial.affineHilbertPolynomial (diagonalIdeal6 B P t) := by
  obtain ⟨N0, hN0⟩ := hp
  refine MvPolynomial.eq_affineHilbertPolynomial_of_eval_eq (N₀ := N0) fun N hN => ?_
  rw [line6_eval, hN0 _ (fun j => hN.trans (Nat.le_mul_of_pos_right N (ht j)))]
  dsimp only
  rw [diagonal_hilbert6 B h0]

private lemma diagonal_degree_le6 (B : Family6) [∀ i, Finite (B i)] (P : Ideal GeoJets6)
    (t : Grade6) {d : ℕ} (hd : DimLE6 P d) :
    (MvPolynomial.affineHilbertPolynomial (diagonalIdeal6 B P t)).natDegree ≤ d := by
  let f := MvPolynomial.monomialMap GeoField (diagonalExponents6 B t)
  let φ := Ideal.quotientMapₐ P f le_rfl
  exact (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_injective φ Ideal.quotientMap_injective).trans
    (K1_13_6_2_4_2.hilbert_degree_le hd)

private lemma gradedIdeal6_degree_le (B : Family6) [∀ i, Finite (B i)] (h0 : ∀ i, 0 ∈ B i)
    (P : Ideal GeoJets6) {d : ℕ} (hd : DimLE6 P d) {p : Form6}
    (hp : Represents6 p (fun t => gradedHilbert6 (slot6 B) (gradedIdeal6 B P) t)) :
    p.totalDegree ≤ d :=
  totalDegree_le_of_lines6 fun t ht => by
    rw [line_of_diagonal6 B h0 P hp t ht]; exact diagonal_degree_le6 B P t hd

lemma mixedDegree6_eq (s : ℕ) (B : Family6) [∀ i, Finite (B i)] (h0 : ∀ i, 0 ∈ B i)
    (P : Ideal GeoJets6) (I : Finset (Fin 6)) {p : Form6}
    (hp : Represents6 p (fun t => gradedHilbert6 (slot6 B) (gradedIdeal6 B P) t)) :
    mixedDegree6 s B P I = p.coeff (squarefree6 I) / (s : ℚ) ^ I.card := by
  unfold mixedDegree6
  rw [← cube_extract6 I p]
  congr 1; refine Finset.sum_congr rfl fun J _ => ?_
  have ht (j : Fin 6) : 0 < positiveDiagonal6 J j := by rw [positiveDiagonal6_apply]; split <;> decide
  rw [line_of_diagonal6 B h0 P hp (positiveDiagonal6 J) ht]; rfl

/-- Parametric `s`-scaled proper cut inequality (`1 ≤ s`, needs ONLY `D ∈ B i` and `D^s ∈ B i`!). -/
theorem properCut6 {s : ℕ} (hs : 1 ≤ s) (B : Family6) [∀ i, Finite (B i)] (h0 : ∀ i, 0 ∈ B i)
    (P : Ideal GeoJets6) (I : Finset (Fin 6)) (i : Fin 6)
    (hi : i ∉ I) (hdim : DimLE6 P (I.card + 1)) (D : GeoJets6)
    (hD : ∀ m ∈ D.support, m ∈ B i) (hDs : ∀ m ∈ (D ^ s).support, m ∈ B i)
    (hreg : IsLeftRegular (Ideal.Quotient.mk P D)) :
    mixedDegree6 s B (sectionIdeal6 P D) I ≤ mixedDegree6 s B P (insert i I) := by
  classical
  have hlift (F : GeoJets6) (hF : ∀ m ∈ F.support, m ∈ B i) :
      ∃ g : SlotRing6 B, g ∈ piece6 (slot6 B) (unitGrade6 i) ∧ taggedMap6 B g = F := by
    let gen (m : F.support) : Generator6 B := ⟨i, ⟨m, hF m m.property⟩⟩
    refine ⟨∑ m : F.support, MvPolynomial.C (F.coeff m) * MvPolynomial.X (gen m), ?_, ?_⟩
    · refine Submodule.sum_mem _ fun m _ => ?_
      rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
      simpa only [zero_add, slotWeight6, slot6, gen] using (MvPolynomial.isWeightedHomogeneous_C _ _).mul
        (MvPolynomial.isWeightedHomogeneous_X GeoField (slotWeight6 (slot6 B)) (gen m))
    · simp only [map_sum, map_mul, taggedMap6, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        MvPolynomial.aeval_X, MvPolynomial.C_mul_monomial, mul_one, gen]
      rw [Finset.sum_coe_sort F.support (fun m => MvPolynomial.monomial m (F.coeff m))]
      exact F.support_sum_monomial_coeff
  have hcolon_graded {Q1 Q2 : Ideal GeoJets6} {g : SlotRing6 B} (hg : g ∈ piece6 (slot6 B) (unitGrade6 i))
      (h : ∀ a : GeoJets6, a * taggedMap6 B g ∈ Q1 ↔ a ∈ Q2) :
      (gradedIdeal6 B Q1).colon {g} = gradedIdeal6 B Q2 := by
    have hchom : ((gradedIdeal6 B Q1).colon {g}).IsHomogeneous (piece6 (slot6 B)) := by
      intro t a ha
      rw [Submodule.mem_colon_singleton, smul_eq_mul] at ha ⊢
      have hcmul : ∀ (x : SlotRing6 B),
          MvPolynomial.weightedHomogeneousComponent (slotWeight6 (slot6 B)) (t + unitGrade6 i) (x * g) =
            MvPolynomial.weightedHomogeneousComponent (slotWeight6 (slot6 B)) t x * g := by
        intro x; induction x using MvPolynomial.induction_on' with
        | monomial b r =>
          have hb := MvPolynomial.isWeightedHomogeneous_monomial (slotWeight6 (slot6 B)) b r rfl
          simp only [MvPolynomial.weightedHomogeneousComponent_of_mem (hb.mul (show g.IsWeightedHomogeneous _ _ from hg)),
            MvPolynomial.weightedHomogeneousComponent_of_mem hb, add_right_cancel_iff]
          split <;> simp_all
        | add x y hx hy => simp [add_mul, hx, hy]
      have hp : (DirectSum.decompose (piece6 (slot6 B)) a t : SlotRing6 B) =
          MvPolynomial.weightedHomogeneousComponent (slotWeight6 (slot6 B)) t a :=
        MvPolynomial.weightedDecomposition.decompose'_apply GeoField (slotWeight6 (slot6 B)) a t
      rw [hp, ← hcmul a]
      exact MvPolynomial.weightedHomogeneousComponent_mem_of_mem _ _ (gradedIdeal6_homogeneous B Q1) ha _
    ext a
    rw [MvPolynomial.mem_iff_weightedHomogeneousComponent_mem _ _ hchom,
      MvPolynomial.mem_iff_weightedHomogeneousComponent_mem _ _ (gradedIdeal6_homogeneous B Q2)]
    refine forall_congr' fun t => ?_
    let z := MvPolynomial.weightedHomogeneousComponent (slotWeight6 (slot6 B)) t a
    have hz : z ∈ piece6 (slot6 B) t := MvPolynomial.weightedHomogeneousComponent_mem _ _ _
    have hzg : z * g ∈ piece6 (slot6 B) (t + unitGrade6 i) :=
      (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous t a).mul hg
    change z ∈ (gradedIdeal6 B Q1).colon {g} ↔ z ∈ gradedIdeal6 B Q2
    rw [Submodule.mem_colon_singleton, smul_eq_mul, mem_gradedIdeal6_of_grade hzg,
      mem_gradedIdeal6_of_grade hz, map_mul, h]
  have hreg_colon (k : ℕ) (a : GeoJets6) : a * D ^ k ∈ P ↔ a ∈ P := by
    have hk : IsLeftRegular (Ideal.Quotient.mk P (D ^ k)) := by rw [map_pow]; exact IsLeftRegular.pow k hreg
    exact ⟨fun ha => Ideal.Quotient.eq_zero_iff_mem.mp (hk (by
      have h0 : Ideal.Quotient.mk P (D ^ k) * Ideal.Quotient.mk P a = 0 := by
        rw [← map_mul, mul_comm, Ideal.Quotient.eq_zero_iff_mem]; exact ha
      change Ideal.Quotient.mk P (D ^ k) * Ideal.Quotient.mk P a = Ideal.Quotient.mk P (D ^ k) * 0
      rw [h0, mul_zero])), fun ha => P.mul_mem_right _ ha⟩
  have hpow_colon (m : ℕ) (a : GeoJets6) :
      a * D ∈ sectionIdeal6 P (D ^ (m + 1)) ↔ a ∈ sectionIdeal6 P (D ^ m) := by
    constructor
    · intro ha
      obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp ha
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hy
      have he : (a - c * D ^ m) * D = x := by rw [sub_mul, ← hxy, ← hc, pow_succ]; ring
      have hm : a - c * D ^ m ∈ P := (hreg_colon 1 _).mp (by rw [pow_one, he]; exact hx)
      exact Submodule.mem_sup.mpr ⟨a - c * D ^ m, hm, c * D ^ m,
        Ideal.mem_span_singleton'.mpr ⟨c, rfl⟩, sub_add_cancel _ _⟩
    · intro ha
      obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp ha
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hy
      refine Submodule.mem_sup.mpr ⟨x * D, P.mul_mem_right D hx, c * D ^ (m + 1),
        Ideal.mem_span_singleton'.mpr ⟨c, rfl⟩, ?_⟩
      rw [← hxy, add_mul, pow_succ]; ring
  obtain ⟨f, hf, hfmap⟩ := hlift (D ^ s) hDs
  obtain ⟨g, hg, hgmap⟩ := hlift D hD
  have hcf : (gradedIdeal6 B P).colon {f} = gradedIdeal6 B P :=
    hcolon_graded hf fun a => by rw [hfmap]; exact hreg_colon s a
  have hle_s : gradedIdeal6 B P ⊔ Ideal.span {f} ≤ gradedIdeal6 B (sectionIdeal6 P (D ^ s)) :=
    sup_le (Ideal.homogeneousCore_mono _ (Ideal.comap_mono le_sup_left))
      ((Ideal.span_singleton_le_iff_mem _).mpr ((mem_gradedIdeal6_of_grade hf).mpr
        (by rw [hfmap]; exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))))
  have htop_mono {p q : Form6} {a : Grade6} (hp : p.totalDegree ≤ a.degree)
      (hq : q.totalDegree ≤ a.degree) (h : TopNonnegative6 (p - q)) : q.coeff a ≤ p.coeff a :=
    sub_nonneg.mp (by simpa only [MvPolynomial.coeff_sub] using h a ((MvPolynomial.totalDegree_sub p q).trans (max_le hp hq)))
  have hform_of (Q : Ideal GeoJets6) : ∃ pQ : Form6,
      Represents6 pQ (fun t => gradedHilbert6 (slot6 B) (gradedIdeal6 B Q) t) := by
    obtain ⟨pQ, _, hpQ, _, _⟩ := forms_of_counts6 (Generator6 B) (slot6 B) (gradedIdeal6 B Q)
      (gradedIdeal6 B Q) (gradedIdeal6_homogeneous B Q) (gradedIdeal6_homogeneous B Q) le_rfl
    exact ⟨pQ, hpQ⟩
  obtain ⟨p, hp⟩ := hform_of P
  obtain ⟨p1, hp1⟩ := hform_of (sectionIdeal6 P D)
  have hdp := gradedIdeal6_degree_le B h0 P hdim hp
  have hdp1 := gradedIdeal6_degree_le B h0 (sectionIdeal6 P D) (dimLE6_after_section hreg hdim) hp1
  have hdeg := squarefree6_degree I
  have hstep_m : ∀ (m : ℕ) (hm : 1 ≤ m),
      ∀ (pm : Form6), Represents6 pm (fun t => gradedHilbert6 (slot6 B) (gradedIdeal6 B (sectionIdeal6 P (D ^ m))) t) →
      (m : ℚ) * p1.coeff (squarefree6 I) ≤ pm.coeff (squarefree6 I) := by
    intro m; induction m with
    | zero => intro hm; omega
    | succ m ih =>
      intro _ pm1 hpm1
      by_cases hm0 : m = 0
      · subst hm0
        have heq1 : pm1 = p1 := by
          obtain ⟨N1, hN1⟩ := hpm1; obtain ⟨N2, hN2⟩ := hp1
          refine eq_of_grid6 (N := max N1 N2) fun t ht => ?_
          rw [hN1 t fun j => (le_max_left _ _).trans (ht j), hN2 t fun j => (le_max_right _ _).trans (ht j)]
          simp [pow_one]
        rw [heq1]; simp
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        obtain ⟨pm, hpm⟩ := hform_of (sectionIdeal6 P (D ^ m))
        have hih := ih hm1 pm hpm
        have hcg : (gradedIdeal6 B (sectionIdeal6 P (D ^ (m + 1)))).colon {g} =
            gradedIdeal6 B (sectionIdeal6 P (D ^ m)) :=
          hcolon_graded hg fun a => by rw [hgmap]; exact hpow_colon m a
        have hle_1 : gradedIdeal6 B (sectionIdeal6 P (D ^ (m + 1))) ⊔ Ideal.span {g} ≤
            gradedIdeal6 B (sectionIdeal6 P D) := by
          refine sup_le (Ideal.homogeneousCore_mono _ (Ideal.comap_mono (sup_le le_sup_left ?_)))
            ((Ideal.span_singleton_le_iff_mem _).mpr ((mem_gradedIdeal6_of_grade hg).mpr
              (by rw [hgmap]; exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))))
          exact ((Ideal.span_singleton_le_iff_mem _).mpr
            (Ideal.mem_span_singleton'.mpr ⟨D ^ m, (pow_succ D m).symm⟩)).trans le_sup_right
        obtain ⟨hhom, hex⟩ := homogeneous_cut_exact6 (slot6 B) (gradedIdeal6 B (sectionIdeal6 P (D ^ (m + 1))))
          (gradedIdeal6_homogeneous B _) i g hg
        rw [hcg] at hex
        obtain ⟨r, p1', hr, hp1', hpos⟩ := forms_of_counts6 (Generator6 B) (slot6 B)
          (gradedIdeal6 B (sectionIdeal6 P (D ^ (m + 1))) ⊔ Ideal.span {g})
          (gradedIdeal6 B (sectionIdeal6 P D)) hhom (gradedIdeal6_homogeneous B _) hle_1
        have hp1_eq : p1' = p1 := by
          obtain ⟨N1, hN1⟩ := hp1'; obtain ⟨N2, hN2⟩ := hp1
          exact eq_of_grid6 (N := max N1 N2) fun t ht => by
            rw [hN1 t fun j => (le_max_left _ _).trans (ht j), hN2 t fun j => (le_max_right _ _).trans (ht j)]
        rw [hp1_eq] at hpos
        have hreq : r = pm1 - previous6 i pm := eq_sub_previous6 i hr hpm1 hpm hex
        have hregm : IsLeftRegular (Ideal.Quotient.mk P (D ^ m)) := by rw [map_pow]; exact IsLeftRegular.pow m hreg
        have hregm1 : IsLeftRegular (Ideal.Quotient.mk P (D ^ (m + 1))) := by rw [map_pow]; exact IsLeftRegular.pow (m + 1) hreg
        have hdpm := gradedIdeal6_degree_le B h0 _ (dimLE6_after_section hregm hdim) hpm
        have hdpm1 := gradedIdeal6_degree_le B h0 _ (dimLE6_after_section hregm1 hdim) hpm1
        have hdr : r.totalDegree ≤ I.card := by
          rw [hreq]; exact (MvPolynomial.totalDegree_sub _ _).trans (max_le hdpm1 (previous6_degree_le i hdpm))
        have hmon := htop_mono (hdr.trans_eq hdeg.symm) (hdp1.trans_eq hdeg.symm) hpos
        rw [hreq, MvPolynomial.coeff_sub, previous6_coeff i (squarefree6 I) (hdpm.trans_eq hdeg.symm)] at hmon
        push_cast; linarith
  obtain ⟨hhom_s, hex_s⟩ := homogeneous_cut_exact6 (slot6 B) (gradedIdeal6 B P)
    (gradedIdeal6_homogeneous B P) i f hf
  rw [hcf] at hex_s
  obtain ⟨q, ps, hq, hps, hpos_s⟩ := forms_of_counts6 (Generator6 B) (slot6 B)
    (gradedIdeal6 B P ⊔ Ideal.span {f}) (gradedIdeal6 B (sectionIdeal6 P (D ^ s)))
    hhom_s (gradedIdeal6_homogeneous B _) hle_s
  have hqeq : q = backwardDiff6 i p := eq_sub_previous6 i hq hp hp hex_s
  have hregs : IsLeftRegular (Ideal.Quotient.mk P (D ^ s)) := by rw [map_pow]; exact IsLeftRegular.pow s hreg
  have hdps := gradedIdeal6_degree_le B h0 _ (dimLE6_after_section hregs hdim) hps
  have hdq : q.totalDegree ≤ I.card := by rw [hqeq]; exact backwardDiff6_degree_le i hdp
  have hms := htop_mono (hdq.trans_eq hdeg.symm) (hdps.trans_eq hdeg.symm) hpos_s
  rw [hqeq, backwardDiff6_coeff_squarefree i hi hdp] at hms
  have hscaled : (s : ℚ) * p1.coeff (squarefree6 I) ≤ p.coeff (squarefree6 (insert i I)) :=
    (hstep_m s hs ps hps).trans hms
  rw [mixedDegree6_eq s B h0 (sectionIdeal6 P D) I hp1, mixedDegree6_eq s B h0 P (insert i I) hp,
    Finset.card_insert_of_notMem hi, pow_succ]
  have hspos : (0 : ℚ) < s := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  refine (div_le_div_iff₀ (pow_pos hspos I.card) (mul_pos (pow_pos hspos I.card) hspos)).mpr ?_
  convert mul_le_mul_of_nonneg_right hscaled (pow_nonneg hspos.le I.card) using 1; ring

lemma diagonal_surjective6 {B : Family6} (h0 : ∀ i, 0 ∈ B i)
    (hcoords : ∀ v : Fin 6, ∃ i, Finsupp.single v 1 ∈ B i) {t : Grade6} (ht : ∀ i, 0 < t i) :
    Function.Surjective (MvPolynomial.monomialMap GeoField (diagonalExponents6 B t)) := by
  classical
  apply MvPolynomial.monomialMap_surjective
  intro v; obtain ⟨i, hi⟩ := hcoords v
  let j0 : Fin (t i) := ⟨0, ht i⟩
  let u (k : Fin 6) (j : Fin (t k)) : Exponent6 :=
    if h : k = i then if h ▸ j = j0 then Finsupp.single v 1 else 0 else 0
  refine ⟨u, fun k j => ?_, ?_⟩
  · by_cases hk : k = i
    · subst k; by_cases hj : j = j0
      · simpa [u, hj] using hi
      · simpa [u, hj] using h0 i
    · simpa [u, hk] using h0 k
  · rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j0]
      · simp [u]
      · intro j _ hj; simp [u, hj]
      · simp
    · intro k _ hk; simp [u, hk]
    · simp

theorem mixedDegree6_nonneg {s : ℕ} (hs : 1 ≤ s) (B : Family6) [∀ i, Finite (B i)]
    (h0 : ∀ i, 0 ∈ B i) (P : Ideal GeoJets6) (I : Finset (Fin 6)) (hdim : DimLE6 P I.card) :
    0 ≤ mixedDegree6 s B P I := by
  have htop : (⊤ : Ideal (SlotRing6 B)).IsHomogeneous (piece6 (slot6 B)) := fun _ _ _ => trivial
  obtain ⟨p, q, hp, hq, hpos⟩ := forms_of_counts6 (Generator6 B) (slot6 B)
    (gradedIdeal6 B P) ⊤ (gradedIdeal6_homogeneous B P) htop le_top
  have hq0 : q = 0 := by
    obtain ⟨N, hN⟩ := hq
    refine eq_of_grid6 (N := N) fun t ht => ?_
    rw [hN t ht, map_zero]
    have hmap : (piece6 (slot6 B) t).map (Ideal.Quotient.mkₐ GeoField (⊤ : Ideal (SlotRing6 B))).toLinearMap = ⊥ :=
      (Submodule.eq_bot_iff _).mpr fun _ ⟨a, _, ha⟩ => ha ▸ Ideal.Quotient.eq_zero_iff_mem.mpr trivial
    simp [gradedHilbert6, hmap]
  have hd := gradedIdeal6_degree_le B h0 P hdim hp
  rw [hq0, sub_zero] at hpos
  rw [mixedDegree6_eq s B h0 P I hp]
  exact div_nonneg (hpos _ (hd.trans_eq (squarefree6_degree I).symm)) (by positivity)

private lemma mixed_step6 {s : ℕ} {B : Family6} [∀ i, Finite (B i)] (h0 : ∀ i, 0 ∈ B i)
    (hcoords : ∀ v : Fin 6, ∃ i, Finsupp.single v 1 ∈ B i) {I : Finset (Fin 6)}
    {J Q : Ideal GeoJets6} (hJ : DimLE6 J I.card) {a : GeoJets6}
    (ha : ∀ x, x * a ∈ J ↔ x ∈ Q) :
    mixedDegree6 s B J I = mixedDegree6 s B (sectionIdeal6 J a) I + mixedDegree6 s B Q I := by
  classical
  have hdiag (U : Finset (Fin 6)) :
      let f := MvPolynomial.monomialMap GeoField (diagonalExponents6 B (positiveDiagonal6 U))
      (MvPolynomial.affineHilbertPolynomial (J.comap f)).coeff I.card =
        (MvPolynomial.affineHilbertPolynomial ((sectionIdeal6 J a).comap f)).coeff I.card +
          (MvPolynomial.affineHilbertPolynomial (Q.comap f)).coeff I.card := by
    let t := positiveDiagonal6 U
    have ht : ∀ i, 0 < t i := fun i => by rw [positiveDiagonal6_apply]; split <;> decide
    let f := MvPolynomial.monomialMap GeoField (diagonalExponents6 B t)
    have hf : Function.Surjective f := diagonal_surjective6 h0 hcoords ht
    obtain ⟨A, hA⟩ := hf a
    have hsec : (sectionIdeal6 J a).comap f = J.comap f ⊔ Ideal.span {A} := by
      have hk : J.comap f ⊔ Ideal.span {A} = (J.comap f ⊔ Ideal.span {A}) ⊔ Ideal.comap f ⊥ :=
        (sup_eq_left.mpr ((Ideal.comap_mono bot_le).trans le_sup_left)).symm
      calc (sectionIdeal6 J a).comap f = ((J.comap f ⊔ Ideal.span {A}).map f).comap f := by
            rw [Ideal.map_sup, Ideal.map_comap_of_surjective f hf, Ideal.map_span,
              Set.image_singleton, hA, sectionIdeal6]
        _ = J.comap f ⊔ Ideal.span {A} := (Ideal.comap_map_of_surjective f hf _).trans hk.symm
    have hAann (x : MvPolynomial (diagonalExponents6 B t) GeoField) :
        x * A ∈ J.comap f ↔ x ∈ Q.comap f := by simp only [Ideal.mem_comap, map_mul, hA, ha]
    have hd := diagonal_degree_le6 B J t hJ
    have hlow := K1_13_7_6_1.hilbertCoeff_step (J := J.comap f) (K := J.comap f ⊔ Ideal.span {A})
      le_sup_left (Ideal.mem_sup_right (Ideal.mem_span_singleton_self A)) hAann hd
    change (MvPolynomial.affineHilbertPolynomial (J.comap f)).coeff I.card = _
    rw [hsec]; exact le_antisymm (K1_13_6_2_4_2_1.proof _ _ A hAann _ hd) hlow
  unfold mixedDegree6
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun U _ => by rw [hdiag U, mul_add]

theorem cycleComparison6 {s : ℕ} (hs : 1 ≤ s) (B : Family6) [∀ i, Finite (B i)]
    (h0 : ∀ i, 0 ∈ B i) (hcoords : ∀ v : Fin 6, ∃ i, Finsupp.single v 1 ∈ B i)
    (J : Ideal GeoJets6) (I : Finset (Fin 6)) (hJ : DimLE6 J I.card)
    {ι : Type} (S : Finset ι) (C : ι → Ideal GeoJets6) (w : ι → ℕ)
    (hinj : Set.InjOn C (S : Set ι))
    (h : ∀ a ∈ S, ∃ h : J.IsMinimalPrime (C a), (w a : ℕ∞) ≤ LengthAt6 J (C a) h.isPrime) :
    (∑ a ∈ S, (w a : ℚ) * mixedDegree6 s B (C a) I) ≤ mixedDegree6 s B J I := by
  classical
  have hp (a : ι) (ha : a ∈ S) : J.IsMinimalPrime (C a) := Exists.choose (h a ha)
  have hbudget : ∀ (K : Ideal GeoJets6), J ≤ K →
      (∀ a (ha : a ∈ S), LengthAt6 K (C a) (hp a ha).isPrime ≠ ⊤) ∧
      (∑ a ∈ S, (weight6 K (C a) : ℚ) * mixedDegree6 s B (C a) I) ≤ mixedDegree6 s B K I := by
    intro K hJK
    revert hJK
    induction K using WellFounded.induction (wellFounded_gt (α := Ideal GeoJets6)) with
    | h K ih =>
      intro hJK
      by_cases hK : K = ⊤
      · subst K
        refine ⟨fun a ha => by simp [lengthAt6_top _ (hp a ha).isPrime], ?_⟩
        rw [Finset.sum_eq_zero fun a ha => by simp [weight6_eq (hp a ha).isPrime, lengthAt6_top _ (hp a ha).isPrime]]
        simp [mixedDegree6, MvPolynomial.affineHilbertPolynomial_top]
      obtain ⟨a, Q, haK, hQ, hann⟩ := K1_13_7_6_1.exists_prime_factor hK
      let K' := sectionIdeal6 K a
      have hlt : K < K' := lt_of_le_of_ne le_sup_left fun he => haK (he ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self a))
      have hJQ : J ≤ Q := fun x hx => (hann x).mp (K.mul_mem_right _ (hJK hx))
      obtain ⟨hfinK', hbdK'⟩ := ih K' hlt (hJK.trans le_sup_left)
      have hstep (i : ι) (hi : i ∈ S) := local_step6 hJK hQ hann (hp i hi)
      have hDQ : 0 ≤ mixedDegree6 s B Q I := mixedDegree6_nonneg hs B h0 Q I (dimLE6_mono hJQ hJ)
      have hwt (i : ι) (hi : i ∈ S) :
          (weight6 K (C i) : ℚ) = (weight6 K' (C i) : ℚ) + (if Q = C i then 1 else 0) := by
        rw [weight6_eq (hp i hi).isPrime, weight6_eq (J := K') (hp i hi).isPrime, hstep i hi]
        split_ifs with hEq
        · rw [ENat.toNat_add (by simp) (hfinK' i hi)]; simp [K', add_comm]
        · simp [K']
      refine ⟨fun i hi => by
        rw [hstep i hi]
        split_ifs
        · exact WithTop.add_ne_top.mpr ⟨WithTop.coe_ne_top, hfinK' i hi⟩
        · simpa [K'] using hfinK' i hi, ?_⟩
      have hind : (∑ i ∈ S, if Q = C i then mixedDegree6 s B Q I else 0) ≤ mixedDegree6 s B Q I := by
        by_cases hex : ∃ i ∈ S, Q = C i
        · obtain ⟨i, hi, he⟩ := hex
          rw [Finset.sum_eq_single_of_mem i hi, ite_eq_left he]
          intro j hj hji; exact ite_eq_right fun hjQ => hji (hinj hj hi (hjQ.symm.trans he))
        · rw [Finset.sum_eq_zero fun i hi => ite_eq_right fun h => hex ⟨i, hi, h⟩]; exact hDQ
      calc _ = (∑ i ∈ S, (weight6 K' (C i) : ℚ) * mixedDegree6 s B (C i) I) +
              (∑ i ∈ S, if Q = C i then mixedDegree6 s B Q I else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [hwt i hi, add_mul]; split_ifs with he
            · rw [← he, one_mul]
            · rw [zero_mul]
        _ ≤ mixedDegree6 s B K' I + mixedDegree6 s B Q I := add_le_add hbdK' hind
        _ = mixedDegree6 s B K I := (mixed_step6 h0 hcoords (dimLE6_mono hJK hJ) hann).symm
  obtain ⟨hfin, hbd⟩ := hbudget J le_rfl
  refine le_trans (Finset.sum_le_sum fun a ha => ?_) hbd
  have hw : w a ≤ weight6 J (C a) := by
    rw [weight6_eq (hp a ha).isPrime]
    exact ENat.toNat_le_toNat (Exists.choose_spec (h a ha)) (hfin a ha)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hw)
    (mixedDegree6_nonneg hs B h0 (C a) I (dimLE6_mono (hp a ha).le hJ))

theorem divisorBound6 {s : ℕ} (hs : 1 ≤ s) (B : Family6) [∀ i, Finite (B i)]
    (h0 : ∀ i, 0 ∈ B i) (hcoords : ∀ v : Fin 6, ∃ i, Finsupp.single v 1 ∈ B i)
    (P : Ideal GeoJets6) (I : Finset (Fin 6)) (i : Fin 6)
    (hP : P.IsPrime) (hi : i ∉ I) (hd : OfDim6 P (I.card + 1))
    (D : GeoJets6) (hD : ∀ m ∈ D.support, m ∈ B i) (hDs : ∀ m ∈ (D ^ s).support, m ∈ B i)
    (hprop : D ∉ P) {ι : Type} (S : Finset ι) (C : ι → Ideal GeoJets6) (w : ι → ℕ)
    (hinj : Set.InjOn C (S : Set ι)) (hcomp : ∀ a ∈ S, Component6 P D (C a) (w a)) :
    (∑ a ∈ S, (w a : ℚ) * mixedDegree6 s B (C a) I) ≤ mixedDegree6 s B P (insert i I) := by
  let _ := hP
  have hr : IsLeftRegular (Ideal.Quotient.mk P D) :=
    IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hprop)
  exact (cycleComparison6 hs B h0 hcoords (sectionIdeal6 P D) I
    (dimLE6_after_section hr (le_of_eq hd)) S C w hinj
    (fun a ha => ⟨(hcomp a ha).minimal, (hcomp a ha).length_le⟩)).trans
    (properCut6 hs B h0 P I i hi (le_of_eq hd) D hD hDs hr)

/-! ### Section 5: `Poly5s` Mixed Intersection Theory (`mixedDeg5`, `curveDeg5`, `deg5Cap`, `mixedDeg5Simplex`) -/

/-- Image of `Support5BJ c.1.1 c.1.2.1 c.2` inside `Exponent6` (`m 5 = 0`). -/
def Support5BJ6 (c : Class5) : Set Exponent6 :=
  emb56Exp '' Support5BJ c.1.1 c.1.2.1 c.2

lemma Support5BJ6_finite (c : Class5) : (Support5BJ6 c).Finite :=
  (Support5BJ_finite c.1.1 c.1.2.1 c.2).image emb56Exp

instance instFiniteSupport5BJ6 (c : Class5) : Finite (Support5BJ6 c) :=
  (Support5BJ6_finite c).to_subtype

lemma zero_mem_Support5BJ6 (c : Class5) : (0 : Exponent6) ∈ Support5BJ6 c :=
  ⟨0, zero_mem_Support5BJ _ _ _, map_zero emb56Exp⟩

lemma Support5BJ6_mono {c1 c2 : Class5} (h : leClass5 c1 c2) :
    Support5BJ6 c1 ⊆ Support5BJ6 c2 := by
  rintro _ ⟨m, hm, rfl⟩
  exact ⟨m, Support5BJ_mono h.1.1 h.1.2.1 h.2 hm, rfl⟩

lemma Support5BJ6_add_scale6 {c1 c2 : Class5} (h1 : Chamber5 c1.1) (h2 : Chamber5 c2.1) :
    Support5BJ6 (scaleClass5 6 c1) + Support5BJ6 (scaleClass5 6 c2) =
      Support5BJ6 (scaleClass5 6 (addClass5 c1 c2)) := by
  have hle1 : 6 * c1.1.2.1 ≤ 6 * c1.1.1 := Nat.mul_le_mul_left 6 h1
  have hle2 : 6 * c2.1.2.1 ≤ 6 * c2.1.1 := Nat.mul_le_mul_left 6 h2
  have hadd := Support5BJ_add_of_dvd6 (A1 := 6 * c1.2) (A2 := 6 * c2.2) hle1 hle2
  ext m; constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨a + b, ?_, map_add emb56Exp a b⟩
    have hab : a + b ∈ Support5BJ (6 * c1.1.1 + 6 * c2.1.1) (6 * (c1.1.2.1 + c2.1.2.1)) (6 * c1.2 + 6 * c2.2) :=
      hadd ▸ Set.add_mem_add ha hb
    simpa [scaleClass5, scaleCap5, addClass5, addCap5, mul_add] using hab
  · rintro ⟨x, hx, rfl⟩
    have hx' : x ∈ Support5BJ (6 * c1.1.1 + 6 * c2.1.1) (6 * (c1.1.2.1 + c2.1.2.1)) (6 * c1.2 + 6 * c2.2) := by
      simpa [scaleClass5, scaleCap5, addClass5, addCap5, mul_add] using hx
    rw [← hadd] at hx'
    obtain ⟨a, ha, b, hb, rfl⟩ := hx'
    exact ⟨emb56Exp a, ⟨a, ha, rfl⟩, emb56Exp b, ⟨b, hb, rfl⟩, (map_add emb56Exp a b).symm⟩

lemma Support5BJ6_nsmul_scale6 {c : Class5} (hc : Chamber5 c.1) (n : ℕ) :
    n • Support5BJ6 (scaleClass5 6 c) = Support5BJ6 (scaleClass5 6 (scaleClass5 n c)) := by
  induction n with
  | zero =>
    ext m; simp only [zero_smul, Set.mem_zero, Support5BJ6, scaleClass5, scaleCap5, zero_mul, mul_zero]
    rw [Support5BJ_zero]; constructor
    · rintro rfl; exact ⟨0, rfl, map_zero emb56Exp⟩
    · rintro ⟨a, rfl, rfl⟩; exact map_zero emb56Exp
  | succ k ih =>
    rw [succ_nsmul, ih, Support5BJ6_add_scale6 (chamber5_scale hc k) hc]
    congr 2; rcases c with ⟨⟨b, j, c', d⟩, a⟩
    simp [scaleClass5, scaleCap5, addClass5, addCap5, Nat.succ_mul]

/-- Sum of `t i • cs i` over `Fin 5`. -/
def sumClass5 (cs : Fin 5 → Class5) (t : Fin 5 → ℕ) : Class5 :=
  ((∑ i : Fin 5, t i * (cs i).1.1,
    ∑ i : Fin 5, t i * (cs i).1.2.1,
    ∑ i : Fin 5, t i * (cs i).1.2.2.1,
    ∑ i : Fin 5, t i * (cs i).1.2.2.2),
   ∑ i : Fin 5, t i * (cs i).2)

lemma chamber5_sumClass5 {cs : Fin 5 → Class5} (hc : ∀ i, Chamber5 (cs i).1) (t : Fin 5 → ℕ) :
    Chamber5 (sumClass5 cs t).1 := by
  dsimp only [Chamber5, sumClass5]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left (t i) (hc i)

/-- 6-scaled Order-3 family in `Exponent6` for `Poly5s`: slots `0..4` hold `Support5BJ6 (6 * cs i)`,
and slot `5` holds `lastSlotSet6`. -/
def family5 (cs : Fin 5 → Class5) : Family6 :=
  Fin.lastCases lastSlotSet6 (fun i => Support5BJ6 (scaleClass5 6 (cs i)))

@[simp] lemma family5_castSucc (cs : Fin 5 → Class5) (i : Fin 5) :
    family5 cs i.castSucc = Support5BJ6 (scaleClass5 6 (cs i)) := Fin.lastCases_castSucc _

@[simp] lemma family5_last (cs : Fin 5 → Class5) :
    family5 cs (Fin.last 5) = lastSlotSet6 := Fin.lastCases_last

instance instFiniteFamily5 (cs : Fin 5 → Class5) (i : Fin 6) : Finite (family5 cs i) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [family5_last]; infer_instance
  · rw [family5_castSucc]; infer_instance

lemma zero_mem_family5 (cs : Fin 5 → Class5) (i : Fin 6) : (0 : Exponent6) ∈ family5 cs i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [family5_last]; exact Or.inl rfl
  · rw [family5_castSucc]; exact zero_mem_Support5BJ6 _

/-- Coordinate coverage condition on `cs : Fin 5 → Class5`. -/
def CoversCoords5 (cs : Fin 5 → Class5) : Prop :=
  (∃ i, 1 ≤ (cs i).1.1) ∧ (∃ i, 1 ≤ (cs i).1.1 ∧ 1 ≤ (cs i).1.2.1) ∧
  (∃ i, 1 ≤ (cs i).1.1 ∧ 2 ≤ (cs i).1.2.1) ∧ (∃ i, 1 ≤ (cs i).1.1 ∧ 3 ≤ (cs i).1.2.1) ∧
  (∃ i, 1 ≤ (cs i).2)

lemma coords_family5 {cs : Fin 5 → Class5} (hcov : CoversCoords5 cs) (v : Fin 6) :
    ∃ i : Fin 6, Finsupp.single v 1 ∈ family5 cs i := by
  fin_cases v
  · obtain ⟨i, hi⟩ := hcov.1
    refine ⟨i.castSucc, ?_⟩; rw [family5_castSucc]
    exact ⟨Finsupp.single 0 1, by simp only [Support5BJ, scaleClass5, scaleCap5, Set.mem_ofPred_eq]; simp; omega,
      emb56Exp_single 0 1⟩
  · obtain ⟨i, h1, h2⟩ := hcov.2.1
    refine ⟨i.castSucc, ?_⟩; rw [family5_castSucc]
    exact ⟨Finsupp.single 1 1, by simp only [Support5BJ, scaleClass5, scaleCap5, Set.mem_ofPred_eq]; simp; omega,
      emb56Exp_single 1 1⟩
  · obtain ⟨i, h1, h2⟩ := hcov.2.2.1
    refine ⟨i.castSucc, ?_⟩; rw [family5_castSucc]
    exact ⟨Finsupp.single 2 1, by simp only [Support5BJ, scaleClass5, scaleCap5, Set.mem_ofPred_eq]; simp; omega,
      emb56Exp_single 2 1⟩
  · obtain ⟨i, h1, h2⟩ := hcov.2.2.2.1
    refine ⟨i.castSucc, ?_⟩; rw [family5_castSucc]
    exact ⟨Finsupp.single 3 1, by simp only [Support5BJ, scaleClass5, scaleCap5, Set.mem_ofPred_eq]; simp; omega,
      emb56Exp_single 3 1⟩
  · obtain ⟨i, hi⟩ := hcov.2.2.2.2
    refine ⟨i.castSucc, ?_⟩; rw [family5_castSucc]
    exact ⟨Finsupp.single 4 1, by simp only [Support5BJ, scaleClass5, scaleCap5, Set.mem_ofPred_eq]; simp; omega,
      emb56Exp_single 4 1⟩
  · exact ⟨Fin.last 5, by rw [family5_last]; exact Or.inr rfl⟩

lemma diagonalExponents6_family5 (cs : Fin 5 → Class5) (hc : ∀ i, Chamber5 (cs i).1) (t : Grade6) :
    diagonalExponents6 (family5 cs) t =
      Support5BJ6 (scaleClass5 6 (sumClass5 cs (fun i => t i.castSucc))) +
        (t (Fin.last 5)) • lastSlotSet6 := by
  rw [diagonal_sum6, Fin.sum_univ_castSucc, family5_last]
  congr 1
  have hsum : ∀ s : Finset (Fin 5),
      (∑ i ∈ s, (t i.castSucc) • Support5BJ6 (scaleClass5 6 (cs i))) =
      Support5BJ6 (scaleClass5 6
        ((∑ i ∈ s, t i.castSucc * (cs i).1.1,
          ∑ i ∈ s, t i.castSucc * (cs i).1.2.1,
          ∑ i ∈ s, t i.castSucc * (cs i).1.2.2.1,
          ∑ i ∈ s, t i.castSucc * (cs i).1.2.2.2),
         ∑ i ∈ s, t i.castSucc * (cs i).2)) := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      ext m; simp only [Set.mem_zero, Support5BJ6, scaleClass5, scaleCap5, mul_zero]
      rw [Support5BJ_zero]; constructor
      · rintro rfl; exact ⟨0, rfl, map_zero emb56Exp⟩
      · rintro ⟨a, rfl, rfl⟩; exact map_zero emb56Exp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, ih, Support5BJ6_nsmul_scale6 (hc i)]
      have hcs : Chamber5 (∑ j ∈ s, t j.castSucc * (cs j).1.1,
          ∑ j ∈ s, t j.castSucc * (cs j).1.2.1,
          ∑ j ∈ s, t j.castSucc * (cs j).1.2.2.1,
          ∑ j ∈ s, t j.castSucc * (cs j).1.2.2.2) :=
        Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (hc j)
      rw [Support5BJ6_add_scale6 (chamber5_scale (hc i) _) hcs]
      congr 2; simp only [addClass5, addCap5, scaleClass5, scaleCap5, Finset.sum_insert hi]
  simpa only [family5_castSucc, sumClass5] using hsum Finset.univ

lemma toGeo6_support_mem_family5_BJ {cs : Fin 5 → Class5} {i : Fin 5} {D : Poly5s}
    (hD : HasCap5BJ D (cs i).1.1 (cs i).1.2.1 (cs i).2) :
    (∀ m ∈ (toGeo6 D).support, m ∈ family5 cs i.castSucc) ∧
    (∀ m ∈ ((toGeo6 D) ^ 6).support, m ∈ family5 cs i.castSucc) := by
  have h1 : ∀ m ∈ (toGeo6 D).support, m ∈ Support5BJ6 (cs i) := fun m hm => by
    have hm' : m ∈ (MvPolynomial.rename Fin.castSucc (MvPolynomial.map (algebraMap BaseField GeoField) D)).support := hm
    rw [MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 5)] at hm'
    obtain ⟨m5, hm5, rfl⟩ := Finset.mem_image.mp hm'
    exact ⟨m5, hD m5 (MvPolynomial.support_map_subset _ D hm5), rfl⟩
  have hpow (k : ℕ) : ∀ m ∈ ((toGeo6 D) ^ k).support, m ∈ Support5BJ6 (scaleClass5 k (cs i)) := by
    induction k with
    | zero =>
      intro m hm; simp only [pow_zero] at hm
      have hm0 : m = 0 := Finset.mem_singleton.mp (MvPolynomial.support_C_subset hm)
      subst hm0; exact zero_mem_Support5BJ6 _
    | succ k ih =>
      intro m hm; rw [pow_succ] at hm
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
      obtain ⟨a5, ha5, rfl⟩ := ih a ha
      obtain ⟨b5, hb5, rfl⟩ := h1 b hb
      refine ⟨a5 + b5, ?_, map_add emb56Exp a5 b5⟩
      simp only [Support5BJ, scaleClass5, scaleCap5, Set.mem_ofPred_eq, Finsupp.add_apply] at ha5 hb5 ⊢
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  refine ⟨fun m hm => ?_, fun m hm => by rw [family5_castSucc]; exact hpow 6 m hm⟩
  rw [family5_castSucc]
  exact Support5BJ6_mono (by
    rcases cs i with ⟨⟨b, j, c', d⟩, a⟩
    simp only [leClass5, leCap5, scaleClass5, scaleCap5]
    exact ⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩) (h1 m hm)

lemma toGeo6_support_mem_family5 {cs : Fin 5 → Class5} {i : Fin 5} {D : Poly5s}
    (hD : HasCap5 D (cs i)) :
    (∀ m ∈ (toGeo6 D).support, m ∈ family5 cs i.castSucc) ∧
    (∀ m ∈ ((toGeo6 D) ^ 6).support, m ∈ family5 cs i.castSucc) :=
  toGeo6_support_mem_family5_BJ fun m hm => Support5Cap_subset_BJ _ _ _ _ _ (hD m hm)

/-- Five-cap Order-3 mixed degree of a `Poly5s` ideal `P` on slots `I : Finset (Fin 5)`. -/
def mixedDeg5 (cs : Fin 5 → Class5) (P : Ideal Poly5s) (I : Finset (Fin 5)) : ℚ :=
  mixedDegree6 6 (family5 cs) (ext6 P) (I.image Fin.castSucc)

/-- Auxiliary lemma: quotient finrank of `restrictSupport (S + k • lastSlotSet6)` mod `ext6 ⊥` equals `S.ncard`. -/
private lemma finrank_ext6_bot_add_last (S : Set (Fin 5 →₀ ℕ)) [Finite S] (k : ℕ) :
    Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField (emb56Exp '' S + k • lastSlotSet6)).map
      (Ideal.Quotient.mkₐ GeoField (ext6 (⊥ : Ideal Poly5s))).toLinearMap) = S.ncard := by
  classical
  have hproj_img : (MvPolynomial.restrictSupport GeoField (emb56Exp '' S + k • lastSlotSet6)).map
      proj65.toLinearMap = MvPolynomial.restrictSupport GeoField S := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap, MvPolynomial.restrictSupport_eq_span, Submodule.span_le]
      rintro _ ⟨m, ⟨_, ⟨a, ha, rfl⟩, b, hb, rfl⟩, rfl⟩
      obtain ⟨j, _, rfl⟩ := (mem_nsmul_lastSlotSet6_iff k b).mp hb
      change proj65 (MvPolynomial.monomial (emb56Exp a + Finsupp.single (5 : Fin 6) j) 1) ∈
        MvPolynomial.restrictSupport GeoField S
      cases j with
      | zero =>
        simp only [Finsupp.single_zero, add_zero]
        have hren : MvPolynomial.monomial (emb56Exp a) (1 : GeoField) =
            MvPolynomial.rename Fin.castSucc (MvPolynomial.monomial a 1) := by
          rw [MvPolynomial.rename_monomial]; rfl
        rw [hren, proj65_rename, MvPolynomial.monomial_mem_restrictSupport]; exact Or.inl ha
      | succ j =>
        have hmul : MvPolynomial.monomial (emb56Exp a + Finsupp.single (5 : Fin 6) (j + 1)) (1 : GeoField) =
            MvPolynomial.monomial (emb56Exp a + Finsupp.single (5 : Fin 6) j) 1 * MvPolynomial.X (5 : Fin 6) := by
          have hX5 : (MvPolynomial.X (5 : Fin 6) : GeoJets6) = MvPolynomial.monomial (Finsupp.single 5 1) 1 := rfl
          rw [hX5, MvPolynomial.monomial_mul_monomial, mul_one, add_assoc, ← Finsupp.single_add]
        rw [hmul, map_mul, proj65_X_last, mul_zero]; exact Submodule.zero_mem _
    · rw [MvPolynomial.restrictSupport_eq_span, Submodule.span_le]
      rintro _ ⟨a, ha, rfl⟩
      refine ⟨MvPolynomial.monomial (emb56Exp a) 1,
        (MvPolynomial.monomial_mem_restrictSupport GeoField).mpr (Or.inl ?_), ?_⟩
      · simpa using Set.add_mem_add (show emb56Exp a ∈ emb56Exp '' S from ⟨a, ha, rfl⟩) (zero_mem_nsmul_lastSlotSet6 k)
      · change proj65 (MvPolynomial.monomial (emb56Exp a) 1) = MvPolynomial.monomial a 1
        have hren : MvPolynomial.monomial (emb56Exp a) (1 : GeoField) =
            MvPolynomial.rename Fin.castSucc (MvPolynomial.monomial a 1) := by
          rw [MvPolynomial.rename_monomial]; rfl
        rw [hren, proj65_rename]
  have hcomp : Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField (emb56Exp '' S + k • lastSlotSet6)).map
      (Ideal.Quotient.mkₐ GeoField (ext6 (⊥ : Ideal Poly5s))).toLinearMap) =
      Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField (emb56Exp '' S + k • lastSlotSet6)).map
        proj65.toLinearMap) := by
    let ψ : (GeoJets6 ⧸ ext6 (⊥ : Ideal Poly5s)) →ₗ[GeoField] MvPolynomial (Fin 5) GeoField :=
      Submodule.liftQ ((ext6 (⊥ : Ideal Poly5s)).restrictScalars GeoField) proj65.toLinearMap
        (fun x hx => by rw [ext6_bot, ← ker_proj65] at hx; exact hx)
    have hψ_inj : Function.Injective ψ := by
      rw [← LinearMap.ker_eq_bot]; apply LinearMap.ker_eq_bot'.mpr
      intro y hy; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [ext6_bot, ← ker_proj65]; exact hy)
    let W := (MvPolynomial.restrictSupport GeoField (emb56Exp '' S + k • lastSlotSet6)).map
        (Ideal.Quotient.mkₐ GeoField (ext6 (⊥ : Ideal Poly5s))).toLinearMap
    have hmap : W.map ψ =
        (MvPolynomial.restrictSupport GeoField (emb56Exp '' S + k • lastSlotSet6)).map proj65.toLinearMap := by
      rw [← Submodule.map_comp]; rfl
    rw [← hmap, ← LinearMap.range_domRestrict W ψ]
    exact (LinearEquiv.ofInjective (ψ.domRestrict W) (hψ_inj.comp Subtype.val_injective)).finrank_eq
  rw [hcomp, hproj_img, Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport GeoField S),
    Nat.card_coe_set_eq]

/-! #### Fast Algebraic Helpers for Squarefree Top-Coefficient Extraction on `Form6` -/

private lemma totalDegree_sum_le6 {α : Type*} (s : Finset α) (f : α → Form6) (d : ℕ)
    (h : ∀ i ∈ s, (f i).totalDegree ≤ d) : (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma totalDegree_C_mul_le6 (c : ℚ) (p : Form6) :
    (MvPolynomial.C c * p).totalDegree ≤ p.totalDegree :=
  (MvPolynomial.totalDegree_mul _ _).trans (by simp)

private lemma totalDegree_lin5_le (f : Fin 5 → ℚ) :
    (∑ i : Fin 5, MvPolynomial.C (f i) * MvPolynomial.X i.castSucc : Form6).totalDegree ≤ 1 :=
  totalDegree_sum_le6 _ _ 1 fun i _ => (totalDegree_C_mul_le6 _ _).trans (by simp)

private lemma totalDegree_lin6_le (f : Fin 6 → ℚ) :
    (∑ i : Fin 6, MvPolynomial.C (f i) * MvPolynomial.X i : Form6).totalDegree ≤ 1 :=
  totalDegree_sum_le6 _ _ 1 fun i _ => (totalDegree_C_mul_le6 _ _).trans (by simp)

private lemma totalDegree_pow_le_of_le_one {p : Form6} (hp : p.totalDegree ≤ 1) (k : ℕ) :
    (p ^ k).totalDegree ≤ k :=
  (MvPolynomial.totalDegree_pow p k).trans (by simpa using Nat.mul_le_mul_left k hp)

private lemma totalDegree_natCast_mul_le6 (n : ℕ) {p : Form6} {a : ℕ} (hp : p.totalDegree ≤ a) :
    ((n : Form6) * p).totalDegree ≤ a := by
  rw [← MvPolynomial.C_eq_natCast]
  exact (totalDegree_C_mul_le6 _ _).trans hp

private lemma coeff_lin5_mul_squarefree (f : Fin 5 → ℚ) (q : Form6) (S : Finset (Fin 5)) :
    ((∑ i : Fin 5, MvPolynomial.C (f i) * MvPolynomial.X i.castSucc : Form6) * q).coeff
      (squarefree6 (S.image Fin.castSucc)) =
    ∑ i ∈ S, f i * q.coeff (squarefree6 ((S.erase i).image Fin.castSucc)) := by
  classical
  rw [Finset.sum_mul, MvPolynomial.coeff_sum]
  have hterm (i : Fin 5) :
      (MvPolynomial.C (f i) * MvPolynomial.X i.castSucc * q).coeff (squarefree6 (S.image Fin.castSucc)) =
        if i ∈ S then f i * q.coeff (squarefree6 ((S.erase i).image Fin.castSucc)) else 0 := by
    rw [mul_assoc, MvPolynomial.coeff_C_mul, mul_comm (MvPolynomial.X i.castSucc)]
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi]
      have hsf : squarefree6 (S.image Fin.castSucc) =
          squarefree6 ((S.erase i).image Fin.castSucc) + Finsupp.single i.castSucc 1 := by
        have hnot : i.castSucc ∉ (S.erase i).image Fin.castSucc := by
          simp only [Finset.mem_image, Finset.mem_erase, Fin.castSucc_inj]
          rintro ⟨j, ⟨hne, _⟩, rfl⟩; exact hne rfl
        rw [show Finsupp.single i.castSucc 1 = unitGrade6 i.castSucc from rfl,
          ← squarefree6_insert hnot, ← Finset.image_insert, Finset.insert_erase hi]
      rw [hsf, MvPolynomial.coeff_mul_X]
    · rw [ite_eq_right hi]
      have h0 : squarefree6 (S.image Fin.castSucc) i.castSucc = 0 := by
        simp [squarefree6_apply, hi]
      have hzero : (q * MvPolynomial.X i.castSucc).coeff (squarefree6 (S.image Fin.castSucc)) = 0 := by
        rw [MvPolynomial.coeff_mul_X']
        simp [Finsupp.mem_support_iff, h0]
      rw [hzero, mul_zero]
  simp_rw [hterm]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

private lemma coeff_lin5_pow_squarefree (c : Fin 5 → ℚ) :
    ∀ (k : ℕ) (S : Finset (Fin 5)), S.card = k →
      ((∑ i : Fin 5, MvPolynomial.C (c i) * MvPolynomial.X i.castSucc : Form6) ^ k).coeff
        (squarefree6 (S.image Fin.castSucc)) = (k.factorial : ℚ) * ∏ i ∈ S, c i := by
  intro k; induction k with
  | zero =>
    intro S hS
    have hSe : S = ∅ := Finset.card_eq_zero.mp hS
    subst hSe
    simp [squarefree6]
  | succ k ih =>
    intro S hS
    rw [pow_succ', coeff_lin5_mul_squarefree]
    have hterm : ∀ i ∈ S,
        c i * ((∑ j : Fin 5, MvPolynomial.C (c j) * MvPolynomial.X j.castSucc : Form6) ^ k).coeff
          (squarefree6 ((S.erase i).image Fin.castSucc)) =
        (k.factorial : ℚ) * ∏ j ∈ S, c j := fun i hi => by
      have hc : (S.erase i).card = k := by rw [Finset.card_erase_of_mem hi, hS]; omega
      rw [ih (S.erase i) hc]
      have hp := Finset.mul_prod_erase S c hi
      calc c i * ((k.factorial : ℚ) * ∏ j ∈ S.erase i, c j)
          = (k.factorial : ℚ) * (c i * ∏ j ∈ S.erase i, c j) := by ring
        _ = (k.factorial : ℚ) * ∏ j ∈ S, c j := by rw [hp]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hS, nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul]
    ring

private lemma coeff_Ptop5_eq_I5Tuple (cs : Fin 5 → Class5) :
    let Bt : Form6 := ∑ i : Fin 5, MvPolynomial.C ((cs i).1.1 : ℚ) * MvPolynomial.X i.castSucc
    let Jt : Form6 := ∑ i : Fin 5, MvPolynomial.C ((cs i).1.2.1 : ℚ) * MvPolynomial.X i.castSucc
    let At : Form6 := ∑ i : Fin 5, MvPolynomial.C ((cs i).2 : ℚ) * MvPolynomial.X i.castSucc
    (3 * At * (72 * Bt * Jt ^ 3 - 33 * Jt ^ 4)).coeff (squarefree6 (Finset.univ.image Fin.castSucc)) =
      (6 : ℚ) ^ 5 * I5Tuple cs := by
  intro Bt Jt At
  have h1 : (At * (Bt * Jt ^ 3)).coeff (squarefree6 (Finset.univ.image Fin.castSucc)) =
      6 * ∑ i : Fin 5, ((cs i).2 : ℚ) * ∑ j ∈ Finset.univ.erase i,
        ((cs j).1.1 : ℚ) * ∏ k ∈ (Finset.univ.erase i).erase j, ((cs k).1.2.1 : ℚ) := by
    rw [coeff_lin5_mul_squarefree, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_lin5_mul_squarefree, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hc : ((Finset.univ.erase i).erase j).card = 3 := by
      rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rw [coeff_lin5_pow_squarefree _ 3 _ hc]; norm_num; ring
  have h2 : (At * Jt ^ 4).coeff (squarefree6 (Finset.univ.image Fin.castSucc)) =
      24 * ∑ i : Fin 5, ((cs i).2 : ℚ) * ∏ k ∈ Finset.univ.erase i, ((cs k).1.2.1 : ℚ) := by
    rw [coeff_lin5_mul_squarefree, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc : (Finset.univ.erase i).card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rw [coeff_lin5_pow_squarefree _ 4 _ hc]; norm_num; ring
  have hsplit : (3 * At * (72 * Bt * Jt ^ 3 - 33 * Jt ^ 4) : Form6) =
      MvPolynomial.C (216 : ℚ) * (At * (Bt * Jt ^ 3)) - MvPolynomial.C (99 : ℚ) * (At * Jt ^ 4) := by
    simp only [map_ofNat]; ring
  rw [hsplit, MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, h1, h2]
  have he1 (i : Fin 5) : (Finset.univ.erase i : Finset (Fin 5)) = Finset.univ.filter (· ≠ i) := by ext x; simp
  have he2 (i j : Fin 5) : ((Finset.univ.erase i).erase j : Finset (Fin 5)) =
      Finset.univ.filter (fun x => x ≠ j ∧ x ≠ i) := by ext x; simp
  simp_rw [he2]
  simp_rw [he1]
  simp only [Finset.sum_filter, Finset.prod_filter, Fin.sum_univ_five, Fin.prod_univ_five]
  norm_num
  unfold I5Tuple I5 MV4 MV4Z
  push_cast
  ring

/-- **Exact Ambient 5-Cap Intersection Formula (`mixedDeg5_bot_eq_I5`):**
`mixedDeg5 cs ⊥ Finset.univ = I5 (cs 0) (cs 1) (cs 2) (cs 3) (cs 4)` for EVERY `Chamber5` tuple `cs`! -/
theorem mixedDeg5_bot_eq_I5 (cs : Fin 5 → Class5) (hc : ∀ i, Chamber5 (cs i).1) :
    mixedDeg5 cs (⊥ : Ideal Poly5s) Finset.univ = I5Tuple cs := by
  classical
  let Bt : Form6 := ∑ i : Fin 5, MvPolynomial.C ((cs i).1.1 : ℚ) * MvPolynomial.X i.castSucc
  let Jt : Form6 := ∑ i : Fin 5, MvPolynomial.C ((cs i).1.2.1 : ℚ) * MvPolynomial.X i.castSucc
  let At : Form6 := ∑ i : Fin 5, MvPolynomial.C ((cs i).2 : ℚ) * MvPolynomial.X i.castSucc
  let Pamb : Form6 :=
    (6 * At + 1) * ((12 * Jt ^ 3 + 21 * Jt ^ 2 + 11 * Jt + 2) * (6 * Bt) -
      33 * Jt ^ 4 - 47 * Jt ^ 3 - 11 * Jt ^ 2 + 5 * Jt + 2) * MvPolynomial.C (1 / 2 : ℚ)
  have hline : ∀ U : Finset (Fin 6),
      MvPolynomial.affineHilbertPolynomial (diagonalIdeal6 (family5 cs) (ext6 (⊥ : Ideal Poly5s)) (positiveDiagonal6 U)) =
        line6 (positiveDiagonal6 U) Pamb := by
    intro U
    set t := positiveDiagonal6 U
    symm
    refine MvPolynomial.eq_affineHilbertPolynomial_of_eval_eq (N₀ := 0) fun N _ => ?_
    have hq := quotient_image_finrank6
      (MvPolynomial.restrictTotalDegree (diagonalExponents6 (family5 cs) t) GeoField N)
      (diagonalIdeal6 (family5 cs) (ext6 (⊥ : Ideal Poly5s)) t) (ext6 (⊥ : Ideal Poly5s))
      (MvPolynomial.monomialMap GeoField (diagonalExponents6 (family5 cs) t)) le_rfl (fun _ _ h => h)
    have haff := affine_image_gen (F := GeoField) (diagonalExponents6 (family5 cs) t)
      ⟨fun _ _ => 0, fun i _ => zero_mem_family5 cs i, by simp⟩ N
    have hfin : MvPolynomial.affineHilbertFunction (diagonalIdeal6 (family5 cs) (ext6 (⊥ : Ideal Poly5s)) t) N =
        (Support5BJ (6 * (sumClass5 cs fun i => (N • t) i.castSucc).1.1)
          (6 * (sumClass5 cs fun i => (N • t) i.castSucc).1.2.1)
          (6 * (sumClass5 cs fun i => (N • t) i.castSucc).2)).ncard := by
      change Module.finrank GeoField ((MvPolynomial.restrictTotalDegree _ GeoField N).map
        (Ideal.Quotient.mkₐ GeoField _).toLinearMap) = _
      rw [hq, haff, ← diagonal_nsmul6, diagonalExponents6_family5 cs hc (N • t)]
      exact finrank_ext6_bot_add_last _ _
    rw [hfin, card_Support5BJ_eq, Nat.cast_mul]
    set sB : ℕ := (sumClass5 cs fun i => (N • t) i.castSucc).1.1
    set sJ : ℕ := (sumClass5 cs fun i => (N • t) i.castSucc).1.2.1
    set sA : ℕ := (sumClass5 cs fun i => (N • t) i.castSucc).2
    have hch : sJ ≤ sB := chamber5_sumClass5 hc (fun i => (N • t) i.castSucc)
    have hehr := card_Support5BJ4_eq_mul6 (B := 6 * sB) (k := sJ) (Nat.mul_le_mul_left 6 hch)
    rw [line6_eval]
    have hB : MvPolynomial.eval (fun j => ((N • t) j : ℚ)) Bt = (sB : ℚ) := by
      simp [Bt, sB, sumClass5, map_sum, mul_comm]
    have hJ : MvPolynomial.eval (fun j => ((N • t) j : ℚ)) Jt = (sJ : ℚ) := by
      simp [Jt, sJ, sumClass5, map_sum, mul_comm]
    have hA : MvPolynomial.eval (fun j => ((N • t) j : ℚ)) At = (sA : ℚ) := by
      simp [At, sA, sumClass5, map_sum, mul_comm]
    simp only [Pamb, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, MvPolynomial.eval_C,
      hB, hJ, hA]
    have hehrQ : (2 : ℚ) * ((Support5BJ4 (6 * sB) (6 * sJ)).ncard : ℚ) =
        (12 * (sJ : ℚ) ^ 3 + 21 * (sJ : ℚ) ^ 2 + 11 * (sJ : ℚ) + 2) * (6 * (sB : ℚ)) -
        33 * (sJ : ℚ) ^ 4 - 47 * (sJ : ℚ) ^ 3 - 11 * (sJ : ℚ) ^ 2 + 5 * (sJ : ℚ) + 2 := by
      simpa [Nat.cast_mul] using hehr
    have hcastA : ((6 * sA + 1 : ℕ) : ℚ) = 6 * (sA : ℚ) + 1 := by push_cast; rfl
    rw [hcastA]
    linear_combination -(6 * (sA : ℚ) + 1) * (1 / 2 : ℚ) * hehrQ
  let I5s : Finset (Fin 6) := Finset.univ.image Fin.castSucc
  have hcard5 : I5s.card = 5 := by
    rw [Finset.card_image_of_injective _ (Fin.castSucc_injective 5), Finset.card_univ, Fintype.card_fin]
  have hmix : mixedDeg5 cs (⊥ : Ideal Poly5s) Finset.univ = Pamb.coeff (squarefree6 I5s) / (6 : ℚ) ^ 5 := by
    unfold mixedDeg5 mixedDegree6
    change (∑ J ∈ I5s.powerset, (-1 : ℚ) ^ (I5s.card - J.card) *
      (MvPolynomial.affineHilbertPolynomial (diagonalIdeal6 (family5 cs) (ext6 ⊥) (positiveDiagonal6 J))).coeff I5s.card) /
      (6 : ℚ) ^ I5s.card = _
    simp_rw [hline]
    rw [cube_extract6, hcard5]
  rw [hmix]
  let Ptop : Form6 := 3 * At * (72 * Bt * Jt ^ 3 - 33 * Jt ^ 4)
  have hPamb_split : Pamb - Ptop =
      MvPolynomial.C (1 / 2 : ℚ) *
        (At * (756 * Bt * Jt ^ 2 + 396 * Bt * Jt + 72 * Bt - 282 * Jt ^ 3 - 66 * Jt ^ 2 + 30 * Jt + 12) +
          (72 * Bt * Jt ^ 3 + 126 * Bt * Jt ^ 2 + 66 * Bt * Jt + 12 * Bt -
            33 * Jt ^ 4 - 47 * Jt ^ 3 - 11 * Jt ^ 2 + 5 * Jt + 2)) := by
    have hpoly (a b j : Form6) :
        (6 * a + 1) * ((12 * j ^ 3 + 21 * j ^ 2 + 11 * j + 2) * (6 * b) -
          33 * j ^ 4 - 47 * j ^ 3 - 11 * j ^ 2 + 5 * j + 2) * MvPolynomial.C (1 / 2 : ℚ) -
        3 * a * (72 * b * j ^ 3 - 33 * j ^ 4) =
        MvPolynomial.C (1 / 2 : ℚ) *
          (a * (756 * b * j ^ 2 + 396 * b * j + 72 * b - 282 * j ^ 3 - 66 * j ^ 2 + 30 * j + 12) +
            (72 * b * j ^ 3 + 126 * b * j ^ 2 + 66 * b * j + 12 * b -
              33 * j ^ 4 - 47 * j ^ 3 - 11 * j ^ 2 + 5 * j + 2)) := by
      have h2 : (MvPolynomial.C (1 / 2 : ℚ) : Form6) * 2 = 1 := by
        rw [(map_ofNat (MvPolynomial.C : ℚ →+* Form6) 2).symm, ← map_mul]; norm_num
      linear_combination 3 * a * (72 * b * j ^ 3 - 33 * j ^ 4) * h2
    exact hpoly At Bt Jt
  have hBt1 : Bt.totalDegree ≤ 1 := totalDegree_lin5_le _
  have hJt1 : Jt.totalDegree ≤ 1 := totalDegree_lin5_le _
  have hAt1 : At.totalDegree ≤ 1 := totalDegree_lin5_le _
  have hmul_le {p q : Form6} {a b : ℕ} (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ b) :
      (p * q).totalDegree ≤ a + b := (MvPolynomial.totalDegree_mul p q).trans (Nat.add_le_add hp hq)
  have hadd_le {p q : Form6} {a : ℕ} (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ a) :
      (p + q).totalDegree ≤ a := (MvPolynomial.totalDegree_add p q).trans (max_le hp hq)
  have hsub_le {p q : Form6} {a : ℕ} (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ a) :
      (p - q).totalDegree ≤ a := (MvPolynomial.totalDegree_sub p q).trans (max_le hp hq)
  have hnat0 (n : ℕ) : (n : Form6).totalDegree ≤ 0 := by
    rw [← MvPolynomial.C_eq_natCast, MvPolynomial.totalDegree_C]
  have hlo_deg : (Pamb - Ptop).totalDegree ≤ 4 := by
    rw [hPamb_split]
    refine (totalDegree_C_mul_le6 _ _).trans (hadd_le ?_ ?_)
    · refine (hmul_le (a := 1) (b := 3) hAt1 ?_).trans (by omega)
      refine hadd_le (hadd_le (hsub_le (hsub_le (hadd_le (hadd_le ?_ ?_) ?_) ?_) ?_) ?_)
        ((hnat0 12).trans (by omega))
      · exact (hmul_le (a := 1) (b := 2) (totalDegree_natCast_mul_le6 756 hBt1) (totalDegree_pow_le_of_le_one hJt1 2)).trans (by omega)
      · exact (hmul_le (a := 1) (b := 1) (totalDegree_natCast_mul_le6 396 hBt1) hJt1).trans (by omega)
      · exact (totalDegree_natCast_mul_le6 72 hBt1).trans (by omega)
      · exact (totalDegree_natCast_mul_le6 282 (totalDegree_pow_le_of_le_one hJt1 3)).trans (by omega)
      · exact (totalDegree_natCast_mul_le6 66 (totalDegree_pow_le_of_le_one hJt1 2)).trans (by omega)
      · exact (totalDegree_natCast_mul_le6 30 hJt1).trans (by omega)
    · refine hadd_le (hadd_le (hsub_le (hsub_le (hsub_le (hadd_le (hadd_le (hadd_le ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_)
        ((hnat0 2).trans (by omega))
      · exact (hmul_le (a := 1) (b := 3) (totalDegree_natCast_mul_le6 72 hBt1) (totalDegree_pow_le_of_le_one hJt1 3)).trans (by omega)
      · exact (hmul_le (a := 1) (b := 2) (totalDegree_natCast_mul_le6 126 hBt1) (totalDegree_pow_le_of_le_one hJt1 2)).trans (by omega)
      · exact (hmul_le (a := 1) (b := 1) (totalDegree_natCast_mul_le6 66 hBt1) hJt1).trans (by omega)
      · exact (totalDegree_natCast_mul_le6 12 hBt1).trans (by omega)
      · exact totalDegree_natCast_mul_le6 33 (totalDegree_pow_le_of_le_one hJt1 4)
      · exact (totalDegree_natCast_mul_le6 47 (totalDegree_pow_le_of_le_one hJt1 3)).trans (by omega)
      · exact (totalDegree_natCast_mul_le6 11 (totalDegree_pow_le_of_le_one hJt1 2)).trans (by omega)
      · exact (totalDegree_natCast_mul_le6 5 hJt1).trans (by omega)
  have hcoeff_eq : Pamb.coeff (squarefree6 I5s) = Ptop.coeff (squarefree6 I5s) := by
    have hlt : (Pamb - Ptop).totalDegree < (squarefree6 I5s).degree := by
      rw [squarefree6_degree, hcard5]; omega
    have h0 : (Pamb - Ptop).coeff (squarefree6 I5s) = 0 :=
      MvPolynomial.coeff_eq_zero_of_totalDegree_lt hlt
    rw [MvPolynomial.coeff_sub, sub_eq_zero] at h0; exact h0
  rw [hcoeff_eq, coeff_Ptop5_eq_I5Tuple cs]
  field_simp

lemma mixedDeg5_nonneg (cs : Fin 5 → Class5) (P : Ideal Poly5s) (I : Finset (Fin 5))
    (hdim : DimLE5 P I.card) : 0 ≤ mixedDeg5 cs P I := by
  unfold mixedDeg5
  have hcard : (I.image Fin.castSucc).card = I.card := Finset.card_image_of_injective _ (Fin.castSucc_injective 5)
  exact mixedDegree6_nonneg (by decide) (family5 cs) (zero_mem_family5 cs) (ext6 P) _ (by rwa [hcard])

theorem properCut5_poly5_BJ (cs : Fin 5 → Class5) (P : Ideal Poly5s) (I : Finset (Fin 5)) (i : Fin 5)
    (hi : i ∉ I) (hdim : DimLE5 P (I.card + 1)) (D : Poly5s)
    (hD : HasCap5BJ D (cs i).1.1 (cs i).1.2.1 (cs i).2)
    (hreg : IsLeftRegular (Ideal.Quotient.mk P D)) :
    mixedDeg5 cs (P ⊔ Ideal.span {D}) I ≤ mixedDeg5 cs P (insert i I) := by
  unfold mixedDeg5
  rw [ext6_sup_span, Finset.image_insert]
  have hi' : i.castSucc ∉ I.image Fin.castSucc := fun h => by
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp h
    exact hi (Fin.castSucc_injective 5 heq ▸ hj)
  have hcard : (I.image Fin.castSucc).card = I.card := Finset.card_image_of_injective _ (Fin.castSucc_injective 5)
  obtain ⟨h1, h6⟩ := toGeo6_support_mem_family5_BJ (cs := cs) hD
  exact properCut6 (by decide) (family5 cs) (zero_mem_family5 cs) (ext6 P) (I.image Fin.castSucc)
    i.castSucc hi' (by rwa [hcard]) (toGeo6 D) h1 h6 (ext6_isLeftRegular hreg)

theorem properCut5_poly5 (cs : Fin 5 → Class5) (P : Ideal Poly5s) (I : Finset (Fin 5)) (i : Fin 5)
    (hi : i ∉ I) (hdim : DimLE5 P (I.card + 1)) (D : Poly5s) (hD : HasCap5 D (cs i))
    (hreg : IsLeftRegular (Ideal.Quotient.mk P D)) :
    mixedDeg5 cs (P ⊔ Ideal.span {D}) I ≤ mixedDeg5 cs P (insert i I) :=
  properCut5_poly5_BJ cs P I i hi hdim D (fun m hm => Support5Cap_subset_BJ _ _ _ _ _ (hD m hm)) hreg

/-- Polymorphic cycle comparison directly over `Poly5s` primes (works for both `mixedDeg5` and `mixedDeg5Simplex`). -/
private theorem cycleComparison_poly5_gen {s : ℕ} (hs : 1 ≤ s) (B : Family6) [∀ i, Finite (B i)]
    (h0 : ∀ i, 0 ∈ B i) (hcoords : ∀ v : Fin 6, ∃ i, Finsupp.single v 1 ∈ B i)
    (J : Ideal Poly5s) (I : Finset (Fin 5)) (hdim : DimLE5 J I.card)
    {ι : Type} (S : Finset ι) (C : ι → Ideal Poly5s) (w : ι → ℕ)
    (hinj : Set.InjOn C (S : Set ι))
    (h : ∀ a ∈ S, ∃ hm : J.IsMinimalPrime (C a), (w a : ℕ∞) ≤ LengthAt5 J (C a) hm.isPrime) :
    (∑ a ∈ S, (w a : ℚ) * mixedDegree6 s B (ext6 (C a)) (I.image Fin.castSucc)) ≤
      mixedDegree6 s B (ext6 J) (I.image Fin.castSucc) := by
  classical
  have hcard : (I.image Fin.castSucc).card = I.card := Finset.card_image_of_injective _ (Fin.castSucc_injective 5)
  have hp (a : ι) (ha : a ∈ S) : J.IsMinimalPrime (C a) := Exists.choose (h a ha)
  have hbudget : ∀ (K : Ideal Poly5s), J ≤ K →
      (∀ a (ha : a ∈ S), LengthAt5 K (C a) (hp a ha).isPrime ≠ ⊤) ∧
      (∑ a ∈ S, (weight5 K (C a) : ℚ) * mixedDegree6 s B (ext6 (C a)) (I.image Fin.castSucc)) ≤
        mixedDegree6 s B (ext6 K) (I.image Fin.castSucc) := by
    intro K hJK
    revert hJK
    induction K using WellFounded.induction (wellFounded_gt (α := Ideal Poly5s)) with
    | h K ih =>
      intro hJK
      by_cases hK : K = ⊤
      · subst K
        refine ⟨fun a ha => by simp [lengthAt5_top _ (hp a ha).isPrime], ?_⟩
        rw [Finset.sum_eq_zero fun a ha => by simp [weight5_eq (hp a ha).isPrime, lengthAt5_top _ (hp a ha).isPrime]]
        have htop : ext6 (⊤ : Ideal Poly5s) = ⊤ := by unfold ext6; rw [Ideal.map_top, top_sup_eq]
        rw [htop]
        unfold mixedDegree6
        simp only [Ideal.comap_top, MvPolynomial.affineHilbertPolynomial_top, Polynomial.coeff_zero,
          mul_zero, Finset.sum_const_zero, zero_div, le_refl]
      obtain ⟨a, Q, haK, hQ, hann⟩ := K1_13_7_6_1.exists_prime_factor hK
      let K' := K ⊔ Ideal.span {a}
      have hlt : K < K' := lt_of_le_of_ne le_sup_left fun he => haK (he ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self a))
      have hJQ : J ≤ Q := fun x hx => (hann x).mp (K.mul_mem_right _ (hJK hx))
      obtain ⟨hfinK', hbdK'⟩ := ih K' hlt (hJK.trans le_sup_left)
      have hstep (i : ι) (hi : i ∈ S) := local_step_poly5 hJK hQ hann (hp i hi)
      have hDQ : 0 ≤ mixedDegree6 s B (ext6 Q) (I.image Fin.castSucc) :=
        mixedDegree6_nonneg hs B h0 (ext6 Q) (I.image Fin.castSucc) (by rw [hcard]; exact dimLE5_of_le hJQ hdim)
      have hwt (i : ι) (hi : i ∈ S) :
          (weight5 K (C i) : ℚ) = (weight5 K' (C i) : ℚ) + (if Q = C i then 1 else 0) := by
        rw [weight5_eq (hp i hi).isPrime, weight5_eq (J := K') (hp i hi).isPrime, hstep i hi]
        split_ifs with hEq
        · dsimp only [K'] at hfinK' ⊢
          rw [ENat.toNat_add (by simp : (1 : ℕ∞) ≠ ⊤) (hfinK' i hi), ENat.toNat_one, Nat.cast_add, Nat.cast_one, add_comm]
        · simp only [K', zero_add, add_zero]
      refine ⟨fun i hi => by
        rw [hstep i hi]
        split_ifs
        · exact WithTop.add_ne_top.mpr ⟨WithTop.coe_ne_top, hfinK' i hi⟩
        · simpa only [K', zero_add] using hfinK' i hi, ?_⟩
      have hind : (∑ i ∈ S, if Q = C i then mixedDegree6 s B (ext6 Q) (I.image Fin.castSucc) else 0) ≤
          mixedDegree6 s B (ext6 Q) (I.image Fin.castSucc) := by
        by_cases hex : ∃ i ∈ S, Q = C i
        · obtain ⟨i, hi, he⟩ := hex
          rw [Finset.sum_eq_single_of_mem i hi, ite_eq_left he]
          intro j hj hji; exact ite_eq_right fun hjQ => hji (hinj hj hi (hjQ.symm.trans he))
        · rw [Finset.sum_eq_zero fun i hi => ite_eq_right fun h => hex ⟨i, hi, h⟩]; exact hDQ
      have hms := mixed_step6 (s := s) h0 hcoords (I := I.image Fin.castSucc)
        (by rw [hcard]; exact dimLE5_of_le hJK hdim) (ext6_colon hann)
      dsimp only [sectionIdeal6] at hms
      rw [← ext6_sup_span] at hms
      calc _ = (∑ i ∈ S, (weight5 K' (C i) : ℚ) * mixedDegree6 s B (ext6 (C i)) (I.image Fin.castSucc)) +
              (∑ i ∈ S, if Q = C i then mixedDegree6 s B (ext6 Q) (I.image Fin.castSucc) else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [hwt i hi, add_mul]; split_ifs with he
            · rw [← he, one_mul]
            · rw [zero_mul]
        _ ≤ mixedDegree6 s B (ext6 K') (I.image Fin.castSucc) +
            mixedDegree6 s B (ext6 Q) (I.image Fin.castSucc) := add_le_add hbdK' hind
        _ = mixedDegree6 s B (ext6 K) (I.image Fin.castSucc) := hms.symm
  obtain ⟨hfin, hbd⟩ := hbudget J le_rfl
  refine le_trans (Finset.sum_le_sum fun a ha => ?_) hbd
  have hw : w a ≤ weight5 J (C a) := by
    rw [weight5_eq (hp a ha).isPrime]
    exact ENat.toNat_le_toNat (Exists.choose_spec (h a ha)) (hfin a ha)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hw)
    (mixedDegree6_nonneg hs B h0 (ext6 (C a)) (I.image Fin.castSucc) (by rw [hcard]; exact dimLE5_of_le (hp a ha).le hdim))

theorem cycleComparison5_poly5 (cs : Fin 5 → Class5) (hcov : CoversCoords5 cs)
    (J : Ideal Poly5s) (I : Finset (Fin 5)) (hdim : DimLE5 J I.card)
    {ι : Type} (S : Finset ι) (C : ι → Ideal Poly5s) (w : ι → ℕ)
    (hinj : Set.InjOn C (S : Set ι))
    (h : ∀ a ∈ S, ∃ hm : J.IsMinimalPrime (C a),
      (w a : ℕ∞) ≤ LengthAt5 J (C a) hm.isPrime) :
    (∑ a ∈ S, (w a : ℚ) * mixedDeg5 cs (C a) I) ≤ mixedDeg5 cs J I :=
  cycleComparison_poly5_gen (by decide) (family5 cs) (zero_mem_family5 cs) (coords_family5 hcov)
    J I hdim S C w hinj h

theorem divisorBound5_poly5_BJ (cs : Fin 5 → Class5) (hcov : CoversCoords5 cs)
    (P : Ideal Poly5s) (I : Finset (Fin 5)) (i : Fin 5)
    (hP : P.IsPrime) (hi : i ∉ I) (hdim : DimLE5 P (I.card + 1))
    (D : Poly5s) (hD : HasCap5BJ D (cs i).1.1 (cs i).1.2.1 (cs i).2) (hprop : D ∉ P)
    {ι : Type} (S : Finset ι) (C : ι → Ideal Poly5s) (w : ι → ℕ)
    (hinj : Set.InjOn C (S : Set ι))
    (hcomp : ∀ a ∈ S, ∃ hm : (P ⊔ Ideal.span {D}).IsMinimalPrime (C a),
      (w a : ℕ∞) ≤ LengthAt5 (P ⊔ Ideal.span {D}) (C a) hm.isPrime) :
    (∑ a ∈ S, (w a : ℚ) * mixedDeg5 cs (C a) I) ≤ mixedDeg5 cs P (insert i I) := by
  let _ := hP
  have hreg : IsLeftRegular (Ideal.Quotient.mk P D) :=
    IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hprop)
  exact (cycleComparison5_poly5 cs hcov (P ⊔ Ideal.span {D}) I
    (dimLE5_after_section hreg hdim) S C w hinj hcomp).trans
    (properCut5_poly5_BJ cs P I i hi hdim D hD hreg)

theorem divisorBound5_poly5 (cs : Fin 5 → Class5) (hcov : CoversCoords5 cs)
    (P : Ideal Poly5s) (I : Finset (Fin 5)) (i : Fin 5)
    (hP : P.IsPrime) (hi : i ∉ I) (hdim : DimLE5 P (I.card + 1))
    (D : Poly5s) (hD : HasCap5 D (cs i)) (hprop : D ∉ P)
    {ι : Type} (S : Finset ι) (C : ι → Ideal Poly5s) (w : ι → ℕ)
    (hinj : Set.InjOn C (S : Set ι))
    (hcomp : ∀ a ∈ S, ∃ hm : (P ⊔ Ideal.span {D}).IsMinimalPrime (C a),
      (w a : ℕ∞) ≤ LengthAt5 (P ⊔ Ideal.span {D}) (C a) hm.isPrime) :
    (∑ a ∈ S, (w a : ℚ) * mixedDeg5 cs (C a) I) ≤ mixedDeg5 cs P (insert i I) :=
  divisorBound5_poly5_BJ cs hcov P I i hP hi hdim D
    (fun m hm => Support5Cap_subset_BJ _ _ _ _ _ (hD m hm)) hprop S C w hinj hcomp

lemma mixedDeg5_empty_eq_finrank {cs : Fin 5 → Class5} (hcov : CoversCoords5 cs)
    {I : Ideal Poly5s} (hdim : DimLE5 I 0) :
    mixedDeg5 cs I ∅ = (Module.finrank BaseField (Poly5s ⧸ I) : ℚ) := by
  unfold mixedDeg5 mixedDegree6
  simp only [Finset.image_empty, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty,
    tsub_self, pow_zero, one_mul, div_one]
  let t := positiveDiagonal6 (∅ : Finset (Fin 6))
  have ht : ∀ i, 0 < t i := fun i => by simp [t, positiveDiagonal6]
  let A := diagonalExponents6 (family5 cs) t
  let f := MvPolynomial.monomialMap GeoField A
  have hf : Function.Surjective f := diagonal_surjective6 (zero_mem_family5 cs) (coords_family5 hcov) ht
  by_cases hI : I = ⊤
  · subst hI
    have hext : ext6 (⊤ : Ideal Poly5s) = ⊤ := by unfold ext6; rw [Ideal.map_top, top_sup_eq]
    have hcomap : (ext6 (⊤ : Ideal Poly5s)).comap f = ⊤ := by rw [hext, Ideal.comap_top]
    have : Subsingleton (Poly5s ⧸ (⊤ : Ideal Poly5s)) := Ideal.Quotient.subsingleton_iff.mpr rfl
    rw [hcomap, MvPolynomial.affineHilbertPolynomial_top, Polynomial.coeff_zero,
      Module.finrank_zero_of_subsingleton, Nat.cast_zero]
  · have hdeg0 : (MvPolynomial.affineHilbertPolynomial I).natDegree = 0 :=
      Nat.eq_zero_of_le_zero ((dimLE5_iff_hilbert_le hI 0).mp hdim)
    have hdeg6 : (MvPolynomial.affineHilbertPolynomial (ext6 I)).natDegree = 0 := by
      rwa [affineHilbertPolynomial_ext6_direct_eq]
    have hfinI : Module.Finite BaseField (Poly5s ⧸ I) :=
      MvPolynomial.moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hdeg0
    have hfin6 : Module.Finite GeoField (GeoJets6 ⧸ ext6 I) :=
      MvPolynomial.moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hdeg6
    have hker_eq : RingHom.ker ((Ideal.Quotient.mkₐ GeoField (ext6 I)).comp f) = (ext6 I).comap f := by
      ext x; simp [Ideal.Quotient.eq_zero_iff_mem]
    let eqv : (MvPolynomial A GeoField ⧸ (ext6 I).comap f) ≃ₐ[GeoField] (GeoJets6 ⧸ ext6 I) :=
      (Ideal.quotientEquivAlgOfEq GeoField hker_eq.symm).trans
        (Ideal.quotientKerAlgEquivOfSurjective (f := (Ideal.Quotient.mkₐ GeoField (ext6 I)).comp f)
          ((Ideal.Quotient.mk_surjective).comp hf))
    have hfinA : Module.Finite GeoField (MvPolynomial A GeoField ⧸ (ext6 I).comap f) :=
      Module.Finite.of_surjective eqv.symm.toLinearMap eqv.symm.surjective
    have h1 : (MvPolynomial.affineHilbertPolynomial ((ext6 I).comap f)).coeff 0 =
        (Module.finrank GeoField (GeoJets6 ⧸ ext6 I) : ℚ) := by
      rw [MvPolynomial.affineHilbertPolynomial_eq_C_finrank, Polynomial.coeff_C_zero,
        eqv.toLinearEquiv.finrank_eq]
    have h2 : (MvPolynomial.affineHilbertPolynomial (ext6 I)).coeff 0 =
        (Module.finrank GeoField (GeoJets6 ⧸ ext6 I) : ℚ) := by
      rw [MvPolynomial.affineHilbertPolynomial_eq_C_finrank, Polynomial.coeff_C_zero]
    have h3 : (MvPolynomial.affineHilbertPolynomial I).coeff 0 =
        (Module.finrank BaseField (Poly5s ⧸ I) : ℚ) := by
      rw [MvPolynomial.affineHilbertPolynomial_eq_C_finrank, Polynomial.coeff_C_zero]
    rw [h1, ← h2, affineHilbertPolynomial_ext6_direct_eq I, h3]

lemma mixedDeg5_mono_ideal {cs : Fin 5 → Class5} (hcov : CoversCoords5 cs)
    {I J : Ideal Poly5s} (hIJ : I ≤ J) {S : Finset (Fin 5)} (hI : DimLE5 I S.card) :
    mixedDeg5 cs J S ≤ mixedDeg5 cs I S := by
  classical
  have hcard : (S.image Fin.castSucc).card = S.card := Finset.card_image_of_injective _ (Fin.castSucc_injective 5)
  revert hIJ
  induction I using WellFounded.induction (wellFounded_gt (α := Ideal Poly5s)) with
  | h I ih =>
    intro hIJ
    by_cases hEq : I = J
    · subst hEq; exact le_rfl
    have hlt : I < J := lt_of_le_of_ne hIJ hEq
    obtain ⟨a, haJ, haI⟩ := Set.exists_of_ssubset hlt
    let K := I ⊔ Ideal.span {a}
    have hIK : I < K := lt_of_le_of_ne le_sup_left fun h => haI (h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self a))
    have hKJ : K ≤ J := sup_le hIJ ((Ideal.span_singleton_le_iff_mem _).mpr haJ)
    let Q : Ideal Poly5s := I.colon (Ideal.span {a})
    have hann : ∀ x : Poly5s, x * a ∈ I ↔ x ∈ Q := fun x => by
      simp [Q, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
    have hms := mixed_step6 (s := 6) (zero_mem_family5 cs) (coords_family5 hcov)
      (I := S.image Fin.castSucc) (by rw [hcard]; exact hI) (ext6_colon hann)
    dsimp only [sectionIdeal6] at hms
    rw [← ext6_sup_span] at hms
    have hQnn : 0 ≤ mixedDeg5 cs Q S :=
      mixedDeg5_nonneg cs Q S (dimLE5_of_le (fun x hx => (hann x).mp (I.mul_mem_right a hx)) hI)
    have hK_le : mixedDeg5 cs J S ≤ mixedDeg5 cs K S := ih K hIK (dimLE5_of_le le_sup_left hI) hKJ
    change mixedDeg5 cs J S ≤ mixedDeg5 cs I S
    change mixedDeg5 cs I S = mixedDeg5 cs K S + mixedDeg5 cs Q S at hms
    linarith

private lemma mixedDegree6_pointKer5_empty (s : ℕ) (B : Family6) [∀ i, Finite (B i)]
    (h0 : ∀ i, 0 ∈ B i) (pt : Fin 5 → BaseField) :
    mixedDegree6 s B (ext6 (pointKer5 pt)) ∅ = 1 := by
  unfold mixedDegree6
  simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty,
    Nat.sub_self, pow_zero, one_mul, div_one]
  let S := diagonalExponents6 B (positiveDiagonal6 ∅)
  let ev6 : GeoJets6 →ₐ[GeoField] GeoField :=
    MvPolynomial.aeval (Fin.lastCases (0 : GeoField) (fun i => algebraMap BaseField GeoField (pt i)))
  have h0S : (0 : Exponent6) ∈ S := ⟨fun _ _ => 0, fun i _ => h0 i, by simp⟩
  have hfn : ∀ N : ℕ, MvPolynomial.affineHilbertFunction
      ((ext6 (pointKer5 pt)).comap (MvPolynomial.monomialMap GeoField S)) N = 1 := fun N => by
    change Module.finrank GeoField ((MvPolynomial.restrictTotalDegree S GeoField N).map
      (Ideal.Quotient.mkₐ GeoField _).toLinearMap) = 1
    rw [quotient_image_finrank6 _ _ (ext6 (pointKer5 pt)) (MvPolynomial.monomialMap GeoField S) le_rfl (fun _ _ h => h),
      affine_image_gen (F := GeoField) S h0S N, ext6_pointKer5]
    have hev_img : (MvPolynomial.restrictSupport GeoField (N • S)).map ev6.toLinearMap = ⊤ := by
      rw [eq_top_iff]; intro c _
      refine ⟨MvPolynomial.C c, ?_, by simp [ev6]⟩
      rw [MvPolynomial.C_eq_smul_one]
      have h0N : (0 : Exponent6) ∈ N • S := by
        induction N with | zero => simp | succ k ih => rw [succ_nsmul]; simpa using Set.add_mem_add ih h0S
      exact Submodule.smul_mem _ c ((MvPolynomial.monomial_mem_restrictSupport GeoField).mpr (Or.inl h0N))
    let ψ : (GeoJets6 ⧸ geoPointKer6 pt) →ₗ[GeoField] GeoField :=
      Submodule.liftQ ((geoPointKer6 pt).restrictScalars GeoField) ev6.toLinearMap (fun x hx => hx)
    have hψ_inj : Function.Injective ψ := by
      rw [← LinearMap.ker_eq_bot]; apply LinearMap.ker_eq_bot'.mpr
      intro y hy; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hy
    let W := (MvPolynomial.restrictSupport GeoField (N • S)).map
        (Ideal.Quotient.mkₐ GeoField (geoPointKer6 pt)).toLinearMap
    have hmap : W.map ψ = (MvPolynomial.restrictSupport GeoField (N • S)).map ev6.toLinearMap := by
      rw [← Submodule.map_comp]; rfl
    have hfr := (LinearEquiv.ofInjective (ψ.domRestrict W) (hψ_inj.comp Subtype.val_injective)).finrank_eq
    rw [LinearMap.range_domRestrict, hmap, hev_img, finrank_top, Module.finrank_self] at hfr
    exact hfr
  have hpoly : MvPolynomial.affineHilbertPolynomial
      ((ext6 (pointKer5 pt)).comap (MvPolynomial.monomialMap GeoField S)) = 1 :=
    (MvPolynomial.eq_affineHilbertPolynomial_of_eval_eq (N₀ := 0) fun N _ => by simp [hfn N]).symm
  rw [hpoly]; simp

lemma mixedDeg5_pointKer5 (cs : Fin 5 → Class5) (pt : Fin 5 → BaseField) :
    mixedDeg5 cs (pointKer5 pt) ∅ = 1 := by
  unfold mixedDeg5; rw [Finset.image_empty]
  exact mixedDegree6_pointKer5_empty 6 (family5 cs) (zero_mem_family5 cs) pt

lemma point_component5_poly5 {J : Ideal Poly5s} (hdim : DimLE5 J 0) {pt : Fin 5 → BaseField}
    (hle : J ≤ pointKer5 pt) :
    ∃ hm : J.IsMinimalPrime (pointKer5 pt),
      (1 : ℕ∞) ≤ LengthAt5 J (pointKer5 pt) hm.isPrime := by
  have hmax : (pointKer5 pt).IsMaximal := pointKer5_isMaximal pt
  have hmin : J.IsMinimalPrime (pointKer5 pt) := by
    refine ⟨⟨hmax.isPrime, hle⟩, fun Q hQ hQle => ?_⟩
    by_contra hne
    have hlt : Q < pointKer5 pt := lt_of_le_of_ne hQle (fun h => hne h.ge)
    obtain ⟨f, hfP, hfQ⟩ := Set.exists_of_ssubset hlt
    have : Q.IsPrime := hQ.1
    have hQne : Q ≠ ⊤ := hQ.1.ne_top
    have hQ0 : (MvPolynomial.affineHilbertPolynomial Q).natDegree = 0 :=
      Nat.eq_zero_of_le_zero ((dimLE5_iff_hilbert_le hQne 0).mp (dimLE5_of_le hQ.2 hdim))
    have hfinQ : Module.Finite BaseField (Poly5s ⧸ Q) :=
      MvPolynomial.moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hQ0
    have : IsDomain (Poly5s ⧸ Q) := Ideal.Quotient.isDomain Q
    have : Algebra.IsIntegral BaseField (Poly5s ⧸ Q) := Algebra.IsIntegral.of_finite BaseField (Poly5s ⧸ Q)
    have hfield : IsField (Poly5s ⧸ Q) :=
      (Algebra.IsIntegral.isField_iff_isField (R := BaseField) (S := Poly5s ⧸ Q)
        (algebraMap BaseField (Poly5s ⧸ Q)).injective).mp (Field.toIsField BaseField)
    have hQmax : Q.IsMaximal := (Ideal.Quotient.maximal_ideal_iff_isField_quotient Q).mpr hfield
    exact hne (hQmax.eq_of_le hmax.ne_top hQle).ge
  exact ⟨hmin, one_le_lengthAt5 hmin.isPrime hle⟩

/-! #### 1D Curve Degree `curveDeg5` and `deg5Cap` -/

/-- Canonical Order-3 curve degree of a 1D ideal `C : Ideal Poly5s` with respect to `c : Class5`. -/
def curveDeg5 (C : Ideal Poly5s) (c : Class5) : ℚ :=
  mixedDeg5 ![c, unitClass5, unitClass5, unitClass5, unitClass5] C {0}

lemma curveDeg5_nonneg {C : Ideal Poly5s} (hdim : DimLE5 C 1) (c : Class5) :
    0 ≤ curveDeg5 C c :=
  mixedDeg5_nonneg _ C {0} (by simpa using hdim)

private lemma gradedHilbert6_curve_linear (B : Family6) [∀ i, Finite (B i)] (h0 : ∀ i, 0 ∈ B i)
    (P : Ideal GeoJets6) (hdim : DimLE6 P 1) :
    ∃ (N0 : ℕ) (a : ℚ) (d : Fin 6 → ℚ),
      (∀ i : Fin 6, mixedDegree6 6 B P {i} = d i / 6) ∧
      ∀ t : Grade6, (∀ j, N0 ≤ t j) →
        (Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField (diagonalExponents6 B t)).map
          (Ideal.Quotient.mkₐ GeoField P).toLinearMap) : ℚ) = a + ∑ j : Fin 6, d j * (t j : ℚ) := by
  obtain ⟨p, _, hp, _, _⟩ := forms_of_counts6 (Generator6 B) (slot6 B) (gradedIdeal6 B P)
    (gradedIdeal6 B P) (gradedIdeal6_homogeneous B P) (gradedIdeal6_homogeneous B P) le_rfl
  have hdeg : p.totalDegree ≤ 1 := gradedIdeal6_degree_le B h0 P hdim hp
  have ⟨N0, hN0⟩ := hp
  refine ⟨N0, p.coeff 0, fun i => p.coeff (unitGrade6 i), fun i => ?_, fun t ht => ?_⟩
  · rw [mixedDegree6_eq 6 B h0 P {i} hp]
    simp [squarefree6, unitGrade6]
  · have hev := hN0 t ht
    dsimp only at hev
    have htag : gradedHilbert6 (slot6 B) (gradedIdeal6 B P) t =
        Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField (diagonalExponents6 B t)).map
          (Ideal.Quotient.mkₐ GeoField P).toLinearMap) := by
      have h1 := diagonal_hilbert6 B h0 P t 1
      rw [one_smul] at h1
      rw [h1]
      change Module.finrank GeoField ((MvPolynomial.restrictTotalDegree (diagonalExponents6 B t) GeoField 1).map
        (Ideal.Quotient.mkₐ GeoField (P.comap (MvPolynomial.monomialMap GeoField (diagonalExponents6 B t)))).toLinearMap) = _
      rw [quotient_image_finrank6 _ _ P (MvPolynomial.monomialMap GeoField _) le_rfl (fun _ _ h => h),
        affine_image_gen (F := GeoField) (diagonalExponents6 B t)
          ⟨fun _ _ => 0, fun i _ => h0 i, by simp⟩ 1, one_nsmul]
    rw [← htag, ← hev]
    have hp_lin : p = MvPolynomial.C (p.coeff 0) + ∑ j : Fin 6, MvPolynomial.C (p.coeff (unitGrade6 j)) * MvPolynomial.X j := by
      ext m
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C, MvPolynomial.coeff_sum]
      by_cases hm0 : m = 0
      · subst hm0; simp [unitGrade6, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      · by_cases hm1 : m.degree = 1
        · obtain ⟨j, rfl⟩ : ∃ j : Fin 6, m = unitGrade6 j := by
            have hne : m.support.Nonempty := Finsupp.support_nonempty_iff.mpr hm0
            obtain ⟨j, hj⟩ := hne
            have hmj : 1 ≤ m j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
            refine ⟨j, ?_⟩
            ext k; by_cases hkj : k = j
            · subst hkj
              have hle : m k ≤ m.degree := by
                rw [Finsupp.degree_eq_sum]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
              simp [unitGrade6]; omega
            · have hsum : m j + m k ≤ m.degree := by
                rw [Finsupp.degree_eq_sum]
                have hpair : ({j, k} : Finset (Fin 6)) ⊆ Finset.univ := Finset.subset_univ _
                have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x : Fin 6 => m x) hpair (fun _ _ _ => Nat.zero_le _)
                rw [Finset.sum_pair (Ne.symm hkj)] at hle; exact hle
              simp [unitGrade6, hkj]; omega
          rw [ite_eq_right (Ne.symm hm0), zero_add, Finset.sum_eq_single j]
          · simp [unitGrade6, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
          · intro k _ hkj
            rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
              ite_eq_right (fun h => by
                have hc := congrArg (fun g : Grade6 => g k) h
                simp [unitGrade6, Ne.symm hkj] at hc),
              mul_zero]
          · intro h; exact (h (Finset.mem_univ j)).elim
        · have hgt : 1 < m.degree := by
            have hpos : 0 < m.degree := Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff m).mp hm0)
            omega
          rw [MvPolynomial.coeff_eq_zero_of_totalDegree_lt (hdeg.trans_lt hgt), ite_eq_right (Ne.symm hm0), zero_add]
          symm
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
            ite_eq_right (fun h => hm1 (by rw [← h]; simp)), mul_zero]
    conv_lhs => rw [hp_lin]
    simp [map_add, map_sum, mul_comm]

private lemma coeff1_le_of_ev_linear {a1 b1 a2 b2 : ℚ} {N0 : ℕ}
    (h : ∀ N ≥ N0, a1 + b1 * (N : ℚ) ≤ a2 + b2 * (N : ℚ)) : b1 ≤ b2 := by
  by_contra hlt; push Not at hlt
  have hpos : 0 < b1 - b2 := sub_pos.mpr hlt
  obtain ⟨M, hM⟩ := exists_nat_gt ((a2 - a1) / (b1 - b2))
  let N := max N0 M
  have hN := h N (le_max_left _ _)
  have hM' : (a2 - a1) / (b1 - b2) < (N : ℚ) := hM.trans_le (by exact_mod_cast le_max_right N0 M)
  have hmul := (div_lt_iff₀ hpos).mp hM'
  linarith

private lemma finrank_restrictSupport6_mono_mod_X5 (C : Ideal Poly5s) {S1 S2 : Set Exponent6}
    [Finite S1] [Finite S2] (hsub : ∀ m ∈ S1, m 5 = 0 → m ∈ S2) :
    Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField S1).map
      (Ideal.Quotient.mkₐ GeoField (ext6 C)).toLinearMap) ≤
    Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField S2).map
      (Ideal.Quotient.mkₐ GeoField (ext6 C)).toLinearMap) := by
  have : Module.Finite GeoField (MvPolynomial.restrictSupport GeoField S2) :=
    Module.Finite.of_basis (MvPolynomial.basisRestrictSupport GeoField S2)
  have : Module.Finite GeoField ((MvPolynomial.restrictSupport GeoField S2).map
      (Ideal.Quotient.mkₐ GeoField (ext6 C)).toLinearMap) := Module.Finite.map _ _
  refine Submodule.finrank_mono ?_
  rw [Submodule.map_le_iff_le_comap, MvPolynomial.restrictSupport_eq_span, Submodule.span_le]
  rintro _ ⟨m, hm, rfl⟩
  change Ideal.Quotient.mk (ext6 C) (MvPolynomial.monomial m 1) ∈
    (MvPolynomial.restrictSupport GeoField S2).map (Ideal.Quotient.mkₐ GeoField (ext6 C)).toLinearMap
  by_cases hm5 : m 5 = 0
  · exact ⟨MvPolynomial.monomial m 1, (MvPolynomial.monomial_mem_restrictSupport GeoField).mpr (Or.inl (hsub m hm hm5)), rfl⟩
  · have hmem : MvPolynomial.monomial m (1 : GeoField) ∈ ext6 C := by
      rw [mem_ext6_iff]
      have hsplit : m = (m - Finsupp.single (5 : Fin 6) 1) + Finsupp.single (5 : Fin 6) 1 := by
        ext i; by_cases hi : i = 5
        · subst hi; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        · simp [hi]
      have hmul : MvPolynomial.monomial m (1 : GeoField) =
          MvPolynomial.monomial (m - Finsupp.single (5 : Fin 6) 1) 1 * MvPolynomial.X (5 : Fin 6) := by
        have hX5 : (MvPolynomial.X (5 : Fin 6) : GeoJets6) = MvPolynomial.monomial (Finsupp.single 5 1) 1 := rfl
        rw [hX5, MvPolynomial.monomial_mul_monomial, mul_one, ← hsplit]
      rw [hmul, map_mul, proj65_X_last, mul_zero]; exact Ideal.zero_mem _
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem]; exact Submodule.zero_mem _

private lemma m5_zero_of_mem_Support5BJ6_add_last {c : Class5} {k : ℕ} {m : Exponent6}
    (hm : m ∈ Support5BJ6 c + k • lastSlotSet6) (hm5 : m 5 = 0) : m ∈ Support5BJ6 c := by
  obtain ⟨_, ⟨a, ha, rfl⟩, b, hb, rfl⟩ := hm
  obtain ⟨j, _, rfl⟩ := (mem_nsmul_lastSlotSet6_iff k b).mp hb
  have hj0 : j = 0 := by
    have h5 : emb56Exp a (Fin.last 5) = 0 := emb56Exp_apply_last a
    change emb56Exp a (Fin.last 5) + Finsupp.single (5 : Fin 6) j (Fin.last 5) = 0 at hm5
    rw [h5, zero_add] at hm5
    simpa using hm5
  subst hj0
  simp only [Finsupp.single_zero, add_zero]
  exact ⟨a, ha, rfl⟩

private def grade6 (t0 t1 t2 t3 t4 t5 : ℕ) : Grade6 :=
  Finsupp.equivFunOnFinite.symm ![t0, t1, t2, t3, t4, t5]

@[simp] private lemma grade6_0 (t0 t1 t2 t3 t4 t5 : ℕ) : grade6 t0 t1 t2 t3 t4 t5 0 = t0 := rfl
@[simp] private lemma grade6_1 (t0 t1 t2 t3 t4 t5 : ℕ) : grade6 t0 t1 t2 t3 t4 t5 1 = t1 := rfl
@[simp] private lemma grade6_2 (t0 t1 t2 t3 t4 t5 : ℕ) : grade6 t0 t1 t2 t3 t4 t5 2 = t2 := rfl
@[simp] private lemma grade6_3 (t0 t1 t2 t3 t4 t5 : ℕ) : grade6 t0 t1 t2 t3 t4 t5 3 = t3 := rfl
@[simp] private lemma grade6_4 (t0 t1 t2 t3 t4 t5 : ℕ) : grade6 t0 t1 t2 t3 t4 t5 4 = t4 := rfl
@[simp] private lemma grade6_5 (t0 t1 t2 t3 t4 t5 : ℕ) : grade6 t0 t1 t2 t3 t4 t5 5 = t5 := rfl
@[simp] private lemma grade6_c0 (t0 t1 t2 t3 t4 t5 : ℕ) : grade6 t0 t1 t2 t3 t4 t5 (Fin.castSucc 0) = t0 := rfl
@[simp] private lemma grade6_c1 (t0 t1 t2 t3 t4 t5 : ℕ) : grade6 t0 t1 t2 t3 t4 t5 (Fin.castSucc 1) = t1 := rfl
@[simp] private lemma grade6_c2 (t0 t1 t2 t3 t4 t5 : ℕ) : grade6 t0 t1 t2 t3 t4 t5 (Fin.castSucc 2) = t2 := rfl
@[simp] private lemma grade6_c3 (t0 t1 t2 t3 t4 t5 : ℕ) : grade6 t0 t1 t2 t3 t4 t5 (Fin.castSucc 3) = t3 := rfl
@[simp] private lemma grade6_c4 (t0 t1 t2 t3 t4 t5 : ℕ) : grade6 t0 t1 t2 t3 t4 t5 (Fin.castSucc 4) = t4 := rfl
@[simp] private lemma grade6_last (t0 t1 t2 t3 t4 t5 : ℕ) : grade6 t0 t1 t2 t3 t4 t5 (Fin.last 5) = t5 := rfl

private lemma grade6_le {t0 t1 t2 t3 t4 t5 N : ℕ}
    (h0 : N ≤ t0) (h1 : N ≤ t1) (h2 : N ≤ t2) (h3 : N ≤ t3) (h4 : N ≤ t4) (h5 : N ≤ t5) :
    ∀ j : Fin 6, N ≤ grade6 t0 t1 t2 t3 t4 t5 j := fun j => by
  fin_cases j <;> assumption

theorem curveDeg5_add {C : Ideal Poly5s} (hdim : DimLE5 C 1) {c1 c2 : Class5}
    (h1 : Chamber5 c1.1) (h2 : Chamber5 c2.1) :
    curveDeg5 C (addClass5 c1 c2) = curveDeg5 C c1 + curveDeg5 C c2 := by
  let cs12 : Fin 5 → Class5 := ![c1, c2, unitClass5, unitClass5, unitClass5]
  let cs21 : Fin 5 → Class5 := ![c2, c1, unitClass5, unitClass5, unitClass5]
  let csSum : Fin 5 → Class5 := ![addClass5 c1 c2, unitClass5, unitClass5, unitClass5, unitClass5]
  let cs1 : Fin 5 → Class5 := ![c1, unitClass5, unitClass5, unitClass5, unitClass5]
  let cs2 : Fin 5 → Class5 := ![c2, unitClass5, unitClass5, unitClass5, unitClass5]
  have hc12 : ∀ i, Chamber5 (cs12 i).1 := fun i => by fin_cases i <;> [exact h1; exact h2; exact chamber5_unit; exact chamber5_unit; exact chamber5_unit]
  have hc21 : ∀ i, Chamber5 (cs21 i).1 := fun i => by fin_cases i <;> [exact h2; exact h1; exact chamber5_unit; exact chamber5_unit; exact chamber5_unit]
  have hcSum : ∀ i, Chamber5 (csSum i).1 := fun i => by fin_cases i <;> [exact chamber5_add h1 h2; exact chamber5_unit; exact chamber5_unit; exact chamber5_unit; exact chamber5_unit]
  have hc1 : ∀ i, Chamber5 (cs1 i).1 := fun i => by fin_cases i <;> [exact h1; exact chamber5_unit; exact chamber5_unit; exact chamber5_unit; exact chamber5_unit]
  have hc2 : ∀ i, Chamber5 (cs2 i).1 := fun i => by fin_cases i <;> [exact h2; exact chamber5_unit; exact chamber5_unit; exact chamber5_unit; exact chamber5_unit]
  obtain ⟨N12, a12, d12, hm12, hl12⟩ := gradedHilbert6_curve_linear (family5 cs12) (zero_mem_family5 cs12) (ext6 C) hdim
  obtain ⟨NS, aS, dS, hmS, hlS⟩ := gradedHilbert6_curve_linear (family5 csSum) (zero_mem_family5 csSum) (ext6 C) hdim
  have hBJ_mono : ∀ {x y : Class5}, x.1.1 ≤ y.1.1 → x.1.2.1 ≤ y.1.2.1 → x.2 ≤ y.2 →
      Support5BJ6 x ⊆ Support5BJ6 y := fun hB hJ hA => by
    rintro _ ⟨m, hm, rfl⟩; exact ⟨m, Support5BJ_mono hB hJ hA hm, rfl⟩
  have hindep : ∀ (fA fB : Fin 5 → Class5) (hfA : ∀ i, Chamber5 (fA i).1) (hfB : ∀ i, Chamber5 (fB i).1),
      (fA 0).1.1 = (fB 0).1.1 → (fA 0).1.2.1 = (fB 0).1.2.1 → (fA 0).2 = (fB 0).2 →
      1 ≤ (fB 2).1.1 → 1 ≤ (fB 2).1.2.1 → 1 ≤ (fB 2).2 →
      mixedDegree6 6 (family5 fA) (ext6 C) {0} ≤ mixedDegree6 6 (family5 fB) (ext6 C) {0} := by
    intro fA fB hfA hfB hB0 hJ0 hA0 hB2 hJ2 hA2
    obtain ⟨NA, aA, dA, hmA, hlA⟩ := gradedHilbert6_curve_linear (family5 fA) (zero_mem_family5 fA) (ext6 C) hdim
    obtain ⟨NB, aB, dB, hmB, hlB⟩ := gradedHilbert6_curve_linear (family5 fB) (zero_mem_family5 fB) (ext6 C) hdim
    rw [hmA 0, hmB 0]
    let K := (fA 1).1.1 + (fA 2).1.1 + (fA 3).1.1 + (fA 4).1.1 +
      (fA 1).2 + (fA 2).2 + (fA 3).2 + (fA 4).2 + 1
    let N0 := max (max NA NB) 1
    have hle : dA 0 ≤ dB 0 := coeff1_le_of_ev_linear (N0 := N0)
      (a1 := aA + (dA 1 + dA 2 + dA 3 + dA 4 + dA 5) * N0)
      (a2 := aB + (dB 1 + dB 2 * K + dB 3 + dB 4 + dB 5) * N0) fun N hN => by
      let tA := grade6 N N0 N0 N0 N0 N0
      let tB := grade6 N N0 (K * N0) N0 N0 N0
      have hK1 : 1 ≤ K := by dsimp only [K]; omega
      have hN0_NB : NB ≤ N0 := (le_max_right NA NB).trans (le_max_left _ 1)
      have htA := hlA tA (grade6_le (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      have htB := hlB tB (grade6_le (by omega) (by omega) (by nlinarith) (by omega) (by omega) (by omega))
      have hsub : ∀ m ∈ diagonalExponents6 (family5 fA) tA, m 5 = 0 → m ∈ diagonalExponents6 (family5 fB) tB := by
        intro m hm hm5
        rw [diagonalExponents6_family5 fA hfA tA] at hm
        rw [diagonalExponents6_family5 fB hfB tB]
        have hm0 := m5_zero_of_mem_Support5BJ6_add_last hm hm5
        have h1 := hfA 1; have h2 := hfA 2; have h3 := hfA 3; have h4 := hfA 4
        unfold Chamber5 at h1 h2 h3 h4
        have hN0_1 : 1 ≤ N0 := le_max_right _ 1
        have hsub' : Support5BJ6 (scaleClass5 6 (sumClass5 fA fun i => tA i.castSucc)) ⊆
            Support5BJ6 (scaleClass5 6 (sumClass5 fB fun i => tB i.castSucc)) := by
          refine hBJ_mono ?_ ?_ ?_
          · simp only [scaleClass5, scaleCap5, sumClass5, Fin.sum_univ_five, tA, tB,
              grade6_c0, grade6_c1, grade6_c2, grade6_c3, grade6_c4]
            have hKN : K * N0 ≤ K * N0 * (fB 2).1.1 := Nat.le_mul_of_pos_right _ (by omega)
            rw [hB0]; dsimp only [K] at hKN ⊢; nlinarith
          · simp only [scaleClass5, scaleCap5, sumClass5, Fin.sum_univ_five, tA, tB,
              grade6_c0, grade6_c1, grade6_c2, grade6_c3, grade6_c4]
            have hKN : K * N0 ≤ K * N0 * (fB 2).1.2.1 := Nat.le_mul_of_pos_right _ (by omega)
            rw [hJ0]; dsimp only [K] at hKN ⊢; nlinarith
          · simp only [scaleClass5, scaleCap5, sumClass5, Fin.sum_univ_five, tA, tB,
              grade6_c0, grade6_c1, grade6_c2, grade6_c3, grade6_c4]
            have hKN : K * N0 ≤ K * N0 * (fB 2).2 := Nat.le_mul_of_pos_right _ (by omega)
            rw [hA0]; dsimp only [K] at hKN ⊢; nlinarith
        simpa using Set.add_mem_add (hsub' hm0) (zero_mem_nsmul_lastSlotSet6 _)
      have hfin : (Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField (diagonalExponents6 (family5 fA) tA)).map
          (Ideal.Quotient.mkₐ GeoField (ext6 C)).toLinearMap) : ℚ) ≤
          (Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField (diagonalExponents6 (family5 fB) tB)).map
          (Ideal.Quotient.mkₐ GeoField (ext6 C)).toLinearMap) : ℚ) := by
        exact_mod_cast finrank_restrictSupport6_mono_mod_X5 C hsub
      rw [htA, htB] at hfin
      simp only [Fin.sum_univ_six, tA, tB, grade6_0, grade6_1, grade6_2, grade6_3, grade6_4, grade6_5] at hfin
      push_cast at hfin ⊢; linarith
    linarith
  have hd12_0 : d12 0 / 6 = curveDeg5 C c1 := by
    have hA := hindep cs12 cs1 hc12 hc1 rfl rfl rfl
      (by simp [cs1, unitClass5, unitCap5]) (by simp [cs1, unitClass5, unitCap5]) (by simp [cs1, unitClass5, unitCap5])
    have hB := hindep cs1 cs12 hc1 hc12 rfl rfl rfl
      (by simp [cs12, unitClass5, unitCap5]) (by simp [cs12, unitClass5, unitCap5]) (by simp [cs12, unitClass5, unitCap5])
    have h1' : curveDeg5 C c1 = mixedDegree6 6 (family5 cs1) (ext6 C) {0} := by
      unfold curveDeg5 mixedDeg5; simp [cs1]
    rw [← hm12 0, h1']; linarith
  have hd12_1 : d12 1 / 6 = curveDeg5 C c2 := by
    obtain ⟨N21, a21, d21, hm21, hl21⟩ := gradedHilbert6_curve_linear (family5 cs21) (zero_mem_family5 cs21) (ext6 C) hdim
    have hA := hindep cs21 cs2 hc21 hc2 rfl rfl rfl
      (by simp [cs2, unitClass5, unitCap5]) (by simp [cs2, unitClass5, unitCap5]) (by simp [cs2, unitClass5, unitCap5])
    have hB := hindep cs2 cs21 hc2 hc21 rfl rfl rfl
      (by simp [cs21, unitClass5, unitCap5]) (by simp [cs21, unitClass5, unitCap5]) (by simp [cs21, unitClass5, unitCap5])
    have hswap : d12 1 = d21 0 := by
      let N0 := max N12 N21
      have hEq : ∀ N ≥ N0, a12 + (d12 0 + d12 2 + d12 3 + d12 4 + d12 5) * N0 + d12 1 * (N : ℚ) =
          a21 + (d21 1 + d21 2 + d21 3 + d21 4 + d21 5) * N0 + d21 0 * (N : ℚ) := fun N hN => by
        let t1 := grade6 N0 N N0 N0 N0 N0
        let t2 := grade6 N N0 N0 N0 N0 N0
        have he1 := hl12 t1 (grade6_le (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        have he2 := hl21 t2 (grade6_le (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        have hdeq : diagonalExponents6 (family5 cs12) t1 = diagonalExponents6 (family5 cs21) t2 := by
          rw [diagonalExponents6_family5 cs12 hc12 t1, diagonalExponents6_family5 cs21 hc21 t2]
          congr 2; simp only [scaleClass5, scaleCap5, sumClass5, Fin.sum_univ_five, cs12, cs21, t1, t2,
            grade6_c0, grade6_c1, grade6_c2, grade6_c3, grade6_c4,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) ?_ <;> ring
        rw [hdeq] at he1
        have hboth := he1.symm.trans he2
        simp only [Fin.sum_univ_six, t1, t2, grade6_0, grade6_1, grade6_2, grade6_3, grade6_4, grade6_5] at hboth
        linarith
      exact le_antisymm (coeff1_le_of_ev_linear fun N hN => (hEq N hN).le)
        (coeff1_le_of_ev_linear fun N hN => (hEq N hN).ge)
    have h2' : curveDeg5 C c2 = mixedDegree6 6 (family5 cs2) (ext6 C) {0} := by
      unfold curveDeg5 mixedDeg5; simp [cs2]
    rw [hswap, ← hm21 0, h2']; linarith
  let N0 := max (max N12 NS) 1
  have hsum_eq : ∀ N ≥ N0, a12 + (d12 2 * 4 + d12 3 * 4 + d12 4 * 4 + d12 5) * N0 + (d12 0 + d12 1) * (N : ℚ) =
      aS + (dS 1 * 3 + dS 2 * 3 + dS 3 * 3 + dS 4 * 3 + dS 5) * N0 + dS 0 * (N : ℚ) := fun N hN => by
    let t1 := grade6 N N (4 * N0) (4 * N0) (4 * N0) N0
    let t2 := grade6 N (3 * N0) (3 * N0) (3 * N0) (3 * N0) N0
    have he1 := hl12 t1 (grade6_le (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    have he2 := hlS t2 (grade6_le (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    have hdeq : diagonalExponents6 (family5 cs12) t1 = diagonalExponents6 (family5 csSum) t2 := by
      rw [diagonalExponents6_family5 cs12 hc12 t1, diagonalExponents6_family5 csSum hcSum t2]
      congr 2; simp only [scaleClass5, scaleCap5, sumClass5, Fin.sum_univ_five, cs12, csSum,
        addClass5, addCap5, unitClass5, unitCap5, t1, t2,
        grade6_c0, grade6_c1, grade6_c2, grade6_c3, grade6_c4,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) ?_ <;> ring
    rw [hdeq] at he1
    have hboth := he1.symm.trans he2
    simp only [Fin.sum_univ_six, t1, t2, grade6_0, grade6_1, grade6_2, grade6_3, grade6_4, grade6_5] at hboth
    push_cast at hboth ⊢; linarith
  have hd_eq : d12 0 + d12 1 = dS 0 := le_antisymm
    (coeff1_le_of_ev_linear fun N hN => (hsum_eq N hN).le)
    (coeff1_le_of_ev_linear fun N hN => (hsum_eq N hN).ge)
  have hS' : curveDeg5 C (addClass5 c1 c2) = dS 0 / 6 := by
    unfold curveDeg5 mixedDeg5; simpa [csSum] using hmS 0
  linarith

lemma curveDeg5_zero {C : Ideal Poly5s} (hdim : DimLE5 C 1) : curveDeg5 C zeroClass5 = 0 := by
  have hz : Chamber5 zeroClass5.1 := Nat.le_refl 0
  have h := curveDeg5_add hdim hz hz
  change curveDeg5 C zeroClass5 = curveDeg5 C zeroClass5 + curveDeg5 C zeroClass5 at h
  linarith

lemma curveDeg5_scale {C : Ideal Poly5s} (hdim : DimLE5 C 1) {c : Class5} (hc : Chamber5 c.1) (n : ℕ) :
    curveDeg5 C (scaleClass5 n c) = (n : ℚ) * curveDeg5 C c := by
  induction n with
  | zero =>
    have hz : scaleClass5 0 c = zeroClass5 := by simp [scaleClass5, scaleCap5, zeroClass5, zeroCap5]
    rw [hz, curveDeg5_zero hdim]; simp
  | succ n ih =>
    have ha : scaleClass5 (n + 1) c = addClass5 (scaleClass5 n c) c := by
      rcases c with ⟨⟨b, j, c', d⟩, a⟩; simp [scaleClass5, scaleCap5, addClass5, addCap5, Nat.succ_mul]
    rw [ha, curveDeg5_add hdim (chamber5_scale hc n) hc, ih, Nat.cast_add, Nat.cast_one]; ring

lemma curveDeg5_mono {C : Ideal Poly5s} (hdim : DimLE5 C 1) {c1 c2 : Class5}
    (h1 : Chamber5 c1.1) (h2 : Chamber5 c2.1) (hle : leClass5 c1 c2) :
    curveDeg5 C c1 ≤ curveDeg5 C c2 := by
  let cs1 : Fin 5 → Class5 := ![c1, unitClass5, unitClass5, unitClass5, unitClass5]
  let cs2 : Fin 5 → Class5 := ![c2, unitClass5, unitClass5, unitClass5, unitClass5]
  have hc1 : ∀ i, Chamber5 (cs1 i).1 := fun i => by fin_cases i <;> [exact h1; exact chamber5_unit; exact chamber5_unit; exact chamber5_unit; exact chamber5_unit]
  have hc2 : ∀ i, Chamber5 (cs2 i).1 := fun i => by fin_cases i <;> [exact h2; exact chamber5_unit; exact chamber5_unit; exact chamber5_unit; exact chamber5_unit]
  obtain ⟨N1, a1, d1, hm1, hl1⟩ := gradedHilbert6_curve_linear (family5 cs1) (zero_mem_family5 cs1) (ext6 C) hdim
  obtain ⟨N2, a2, d2, hm2, hl2⟩ := gradedHilbert6_curve_linear (family5 cs2) (zero_mem_family5 cs2) (ext6 C) hdim
  let N0 := max N1 N2
  have hd_le : d1 0 ≤ d2 0 := coeff1_le_of_ev_linear (N0 := N0)
    (a1 := a1 + (d1 1 + d1 2 + d1 3 + d1 4 + d1 5) * N0)
    (a2 := a2 + (d2 1 + d2 2 + d2 3 + d2 4 + d2 5) * N0) fun N hN => by
    let t := grade6 N N0 N0 N0 N0 N0
    have he1 := hl1 t (grade6_le (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    have he2 := hl2 t (grade6_le (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    have hsub : ∀ m ∈ diagonalExponents6 (family5 cs1) t, m 5 = 0 → m ∈ diagonalExponents6 (family5 cs2) t := by
      intro m hm hm5
      rw [diagonalExponents6_family5 cs1 hc1 t] at hm; rw [diagonalExponents6_family5 cs2 hc2 t]
      have hm0 := m5_zero_of_mem_Support5BJ6_add_last hm hm5
      have hleS : leClass5 (scaleClass5 6 (sumClass5 cs1 fun i => t i.castSucc))
          (scaleClass5 6 (sumClass5 cs2 fun i => t i.castSucc)) := by
        simp only [leClass5, leCap5, scaleClass5, scaleCap5, sumClass5, Fin.sum_univ_five, cs1, cs2, t,
          grade6_c0, grade6_c1, grade6_c2, grade6_c3, grade6_c4,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have := hle.1.1; have := hle.1.2.1; have := hle.1.2.2.1; have := hle.1.2.2.2; have := hle.2
        refine ⟨⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩, by nlinarith⟩
      simpa using Set.add_mem_add (Support5BJ6_mono hleS hm0) (zero_mem_nsmul_lastSlotSet6 _)
    have hfin : (Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField (diagonalExponents6 (family5 cs1) t)).map
        (Ideal.Quotient.mkₐ GeoField (ext6 C)).toLinearMap) : ℚ) ≤
        (Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField (diagonalExponents6 (family5 cs2) t)).map
        (Ideal.Quotient.mkₐ GeoField (ext6 C)).toLinearMap) : ℚ) := by
      exact_mod_cast finrank_restrictSupport6_mono_mod_X5 C hsub
    rw [he1, he2] at hfin
    simp only [Fin.sum_univ_six, t, grade6_0, grade6_1, grade6_2, grade6_3, grade6_4, grade6_5] at hfin
    linarith
  have he1 : curveDeg5 C c1 = d1 0 / 6 := by unfold curveDeg5 mixedDeg5; simpa [cs1] using hm1 0
  have he2 : curveDeg5 C c2 = d2 0 / 6 := by unfold curveDeg5 mixedDeg5; simpa [cs2] using hm2 0
  linarith

/-- For a 1D ideal `C` and any chamber tuple `cs` whose non-`i` slots cover `unitClass5` in sum
(`3 ≤ ∑_{j ≠ i} B_j`, `3 ≤ ∑_{j ≠ i} J_j`, `1 ≤ ∑_{j ≠ i} A_j`), `mixedDeg5 cs C {i} = curveDeg5 C (cs i)`. -/
lemma mixedDeg5_curve_eq_curveDeg5_at {C : Ideal Poly5s} (hdim : DimLE5 C 1)
    {cs : Fin 5 → Class5} (hcs : ∀ j, Chamber5 (cs j).1) {i : Fin 5}
    (hB : 3 ≤ ∑ j ∈ Finset.univ.erase i, (cs j).1.1)
    (hJ : 3 ≤ ∑ j ∈ Finset.univ.erase i, (cs j).1.2.1)
    (hA : 1 ≤ ∑ j ∈ Finset.univ.erase i, (cs j).2) :
    mixedDeg5 cs C {i} = curveDeg5 C (cs i) := by
  let cs0 : Fin 5 → Class5 := ![cs i, unitClass5, unitClass5, unitClass5, unitClass5]
  have hcs0 : ∀ j, Chamber5 (cs0 j).1 := fun j => by
    fin_cases j <;> [exact hcs i; exact chamber5_unit; exact chamber5_unit; exact chamber5_unit; exact chamber5_unit]
  obtain ⟨N1, a1, d1, hm1, hl1⟩ := gradedHilbert6_curve_linear (family5 cs) (zero_mem_family5 cs) (ext6 C) hdim
  obtain ⟨N2, a2, d2, hm2, hl2⟩ := gradedHilbert6_curve_linear (family5 cs0) (zero_mem_family5 cs0) (ext6 C) hdim
  have hBJ_mono : ∀ {x y : Class5}, x.1.1 ≤ y.1.1 → x.1.2.1 ≤ y.1.2.1 → x.2 ≤ y.2 →
      Support5BJ6 x ⊆ Support5BJ6 y := fun hB hJ hA => by
    rintro _ ⟨m, hm, rfl⟩; exact ⟨m, Support5BJ_mono hB hJ hA hm, rfl⟩
  let N0 := max (max N1 N2) 1
  have hN0_1 : 1 ≤ N0 := le_max_right _ 1
  have hN1 : N1 ≤ N0 := (le_max_left N1 N2).trans (le_max_left _ 1)
  have hN2 : N2 ≤ N0 := (le_max_right N1 N2).trans (le_max_left _ 1)
  let K : ℕ := (∑ j : Fin 5, ((cs j).1.1 + (cs j).2)) + 1
  have hK1 : 1 ≤ K := by dsimp only [K]; omega
  -- Direction 1: `d2 0 ≤ d1 i.castSucc` (`cs0` embeds into `cs` via `i` and `4 * N0` on `j ≠ i`)
  have hdir1 : d2 0 ≤ d1 i.castSucc := by
    let t2 (N : ℕ) : Grade6 := grade6 N N0 N0 N0 N0 N0
    let t1 (N : ℕ) : Grade6 := Finsupp.equivFunOnFinite.symm
      (Fin.lastCases N0 (fun j => if j = i then N else 4 * N0))
    have ht1_at : ∀ N j, t1 N j.castSucc = if j = i then N else 4 * N0 := fun N j => by
      simp only [t1, Finsupp.equivFunOnFinite_symm_apply_apply]
      exact Fin.lastCases_castSucc (motive := fun _ => ℕ) j
    have ht1_last : ∀ N, t1 N (Fin.last 5) = N0 := fun N => by
      simp only [t1, Finsupp.equivFunOnFinite_symm_apply_apply]
      exact Fin.lastCases_last (motive := fun _ => ℕ)
    refine coeff1_le_of_ev_linear (N0 := N0)
      (a1 := a2 + (d2 1 + d2 2 + d2 3 + d2 4 + d2 5) * N0)
      (a2 := a1 + (∑ j ∈ Finset.univ.erase i, d1 j.castSucc) * (4 * N0) + d1 (Fin.last 5) * N0) fun N hN => ?_
    have he2 := hl2 (t2 N) (grade6_le (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    have he1 := hl1 (t1 N) (fun k => by
      refine Fin.lastCases ?_ (fun j => ?_) k
      · rw [ht1_last]; omega
      · rw [ht1_at]; split_ifs <;> omega)
    have hsub : ∀ m ∈ diagonalExponents6 (family5 cs0) (t2 N), m 5 = 0 →
        m ∈ diagonalExponents6 (family5 cs) (t1 N) := by
      intro m hm hm5
      rw [diagonalExponents6_family5 cs0 hcs0 (t2 N)] at hm
      rw [diagonalExponents6_family5 cs hcs (t1 N)]
      have hm0 := m5_zero_of_mem_Support5BJ6_add_last hm hm5
      have hsum_le (f : Class5 → ℕ) (hf : f unitClass5 ≤ ∑ j ∈ Finset.univ.erase i, f (cs j)) :
          ∑ j : Fin 5, t2 N j.castSucc * f (cs0 j) ≤ ∑ j : Fin 5, t1 N j.castSucc * f (cs j) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 5)),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have h0eq : t2 N (0 : Fin 5).castSucc * f (cs0 0) = t1 N i.castSucc * f (cs i) := by
          simp [t2, cs0, ht1_at]
        rw [h0eq]
        refine Nat.add_le_add_left ?_ _
        calc ∑ j ∈ Finset.univ.erase (0 : Fin 5), t2 N j.castSucc * f (cs0 j)
            = ∑ _j ∈ Finset.univ.erase (0 : Fin 5), N0 * f unitClass5 :=
              Finset.sum_congr rfl fun j hj => by
                have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
                fin_cases j <;> simp_all [t2, cs0]
          _ = 4 * N0 * f unitClass5 := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
                Fintype.card_fin, smul_eq_mul]; ring
          _ ≤ 4 * N0 * ∑ j ∈ Finset.univ.erase i, f (cs j) := Nat.mul_le_mul_left _ hf
          _ = ∑ j ∈ Finset.univ.erase i, t1 N j.castSucc * f (cs j) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => by
                have hji : j ≠ i := (Finset.mem_erase.mp hj).1
                rw [ht1_at, ite_eq_right hji]
      have hsub' : Support5BJ6 (scaleClass5 6 (sumClass5 cs0 fun j => t2 N j.castSucc)) ⊆
          Support5BJ6 (scaleClass5 6 (sumClass5 cs fun j => t1 N j.castSucc)) := by
        refine hBJ_mono ?_ ?_ ?_
        · exact Nat.mul_le_mul_left 6 (hsum_le (fun c => c.1.1) hB)
        · exact Nat.mul_le_mul_left 6 (hsum_le (fun c => c.1.2.1) hJ)
        · exact Nat.mul_le_mul_left 6 (hsum_le (fun c => c.2) hA)
      simpa using Set.add_mem_add (hsub' hm0) (zero_mem_nsmul_lastSlotSet6 _)
    have hfin : (Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField (diagonalExponents6 (family5 cs0) (t2 N))).map
        (Ideal.Quotient.mkₐ GeoField (ext6 C)).toLinearMap) : ℚ) ≤
        (Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField (diagonalExponents6 (family5 cs) (t1 N))).map
        (Ideal.Quotient.mkₐ GeoField (ext6 C)).toLinearMap) : ℚ) := by
      exact_mod_cast finrank_restrictSupport6_mono_mod_X5 C hsub
    rw [he2, he1] at hfin
    have hsum1 : ∑ k : Fin 6, d1 k * (t1 N k : ℚ) =
        d1 i.castSucc * (N : ℚ) + (∑ j ∈ Finset.univ.erase i, d1 j.castSucc) * (4 * (N0 : ℚ)) +
        d1 (Fin.last 5) * (N0 : ℚ) := by
      rw [Fin.sum_univ_castSucc, ht1_last, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ht1_at, ite_eq_left rfl, Finset.sum_mul]
      have htail : ∑ j ∈ Finset.univ.erase i, d1 j.castSucc * (t1 N j.castSucc : ℚ) =
          ∑ j ∈ Finset.univ.erase i, d1 j.castSucc * (4 * (N0 : ℚ)) :=
        Finset.sum_congr rfl fun j hj => by
          rw [ht1_at, ite_eq_right (Finset.mem_erase.mp hj).1]; push_cast; ring
      rw [htail]
    rw [hsum1] at hfin
    simp only [Fin.sum_univ_six, t2, grade6_0, grade6_1, grade6_2, grade6_3, grade6_4, grade6_5] at hfin
    linarith
  -- Direction 2: `d1 i.castSucc ≤ d2 0` (`cs` embeds into `cs0` by boosting slot 1 of `cs0` by `K`)
  have hdir2 : d1 i.castSucc ≤ d2 0 := by
    let t1 (N : ℕ) : Grade6 := Finsupp.equivFunOnFinite.symm
      (Fin.lastCases N0 (fun j => if j = i then N else N0))
    let t2 (N : ℕ) : Grade6 := grade6 N (K * N0) N0 N0 N0 N0
    have ht1_at : ∀ N j, t1 N j.castSucc = if j = i then N else N0 := fun N j => by
      simp only [t1, Finsupp.equivFunOnFinite_symm_apply_apply]
      exact Fin.lastCases_castSucc (motive := fun _ => ℕ) j
    have ht1_last : ∀ N, t1 N (Fin.last 5) = N0 := fun N => by
      simp only [t1, Finsupp.equivFunOnFinite_symm_apply_apply]
      exact Fin.lastCases_last (motive := fun _ => ℕ)
    refine coeff1_le_of_ev_linear (N0 := N0)
      (a1 := a1 + (∑ j ∈ Finset.univ.erase i.castSucc, d1 j) * N0)
      (a2 := a2 + (d2 1 * K + d2 2 + d2 3 + d2 4 + d2 5) * N0) fun N hN => ?_
    have he1 := hl1 (t1 N) (fun k => by
      refine Fin.lastCases ?_ (fun j => ?_) k
      · rw [ht1_last]; omega
      · rw [ht1_at]; split_ifs <;> omega)
    have he2 := hl2 (t2 N) (grade6_le (by omega) (by nlinarith) (by omega) (by omega) (by omega) (by omega))
    have hsub : ∀ m ∈ diagonalExponents6 (family5 cs) (t1 N), m 5 = 0 →
        m ∈ diagonalExponents6 (family5 cs0) (t2 N) := by
      intro m hm hm5
      rw [diagonalExponents6_family5 cs hcs (t1 N)] at hm
      rw [diagonalExponents6_family5 cs0 hcs0 (t2 N)]
      have hm0 := m5_zero_of_mem_Support5BJ6_add_last hm hm5
      have hsum_le (f : Class5 → ℕ) (hKbound : ∑ j : Fin 5, f (cs j) ≤ K) (hu : 1 ≤ f unitClass5) :
          ∑ j : Fin 5, t1 N j.castSucc * f (cs j) ≤ ∑ j : Fin 5, t2 N j.castSucc * f (cs0 j) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 5))]
        have h0eq : t1 N i.castSucc * f (cs i) = t2 N (0 : Fin 5).castSucc * f (cs0 0) := by
          simp [t2, cs0, ht1_at]
        rw [h0eq]
        refine Nat.add_le_add_left ?_ _
        have h1 : ∑ j ∈ Finset.univ.erase i, t1 N j.castSucc * f (cs j) ≤ K * N0 := by
          calc ∑ j ∈ Finset.univ.erase i, t1 N j.castSucc * f (cs j)
              = ∑ j ∈ Finset.univ.erase i, N0 * f (cs j) :=
                Finset.sum_congr rfl fun j hj => by rw [ht1_at, ite_eq_right (Finset.mem_erase.mp hj).1]
            _ = N0 * ∑ j ∈ Finset.univ.erase i, f (cs j) := (Finset.mul_sum _ _ _).symm
            _ ≤ N0 * ∑ j : Fin 5, f (cs j) :=
                Nat.mul_le_mul_left N0 (Finset.sum_le_sum_of_subset (Finset.erase_subset i _))
            _ ≤ N0 * K := Nat.mul_le_mul_left N0 hKbound
            _ = K * N0 := mul_comm _ _
        have h2 : K * N0 ≤ ∑ j ∈ Finset.univ.erase (0 : Fin 5), t2 N j.castSucc * f (cs0 j) := by
          have hmem1 : (1 : Fin 5) ∈ Finset.univ.erase (0 : Fin 5) := by decide
          have hterm1 : t2 N (1 : Fin 5).castSucc * f (cs0 1) = K * N0 * f unitClass5 := by simp [t2, cs0]
          exact (Nat.le_mul_of_pos_right (K * N0) hu).trans
            (hterm1 ▸ Finset.single_le_sum (f := fun j : Fin 5 => t2 N j.castSucc * f (cs0 j))
              (fun _ _ => Nat.zero_le _) hmem1)
        exact h1.trans h2
      have hsub' : Support5BJ6 (scaleClass5 6 (sumClass5 cs fun j => t1 N j.castSucc)) ⊆
          Support5BJ6 (scaleClass5 6 (sumClass5 cs0 fun j => t2 N j.castSucc)) := by
        refine hBJ_mono ?_ ?_ ?_
        · exact Nat.mul_le_mul_left 6 (hsum_le (fun c => c.1.1)
            ((Finset.sum_le_sum fun j _ => Nat.le_add_right (cs j).1.1 (cs j).2).trans (Nat.le_succ _))
            (by simp [unitClass5, unitCap5]))
        · exact Nat.mul_le_mul_left 6 (hsum_le (fun c => c.1.2.1)
            ((Finset.sum_le_sum fun j _ => (hcs j).trans (Nat.le_add_right _ _)).trans (Nat.le_succ _))
            (by simp [unitClass5, unitCap5]))
        · exact Nat.mul_le_mul_left 6 (hsum_le (fun c => c.2)
            ((Finset.sum_le_sum fun j _ => Nat.le_add_left (cs j).2 (cs j).1.1).trans (Nat.le_succ _))
            (by simp [unitClass5, unitCap5]))
      simpa using Set.add_mem_add (hsub' hm0) (zero_mem_nsmul_lastSlotSet6 _)
    have hfin : (Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField (diagonalExponents6 (family5 cs) (t1 N))).map
        (Ideal.Quotient.mkₐ GeoField (ext6 C)).toLinearMap) : ℚ) ≤
        (Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField (diagonalExponents6 (family5 cs0) (t2 N))).map
        (Ideal.Quotient.mkₐ GeoField (ext6 C)).toLinearMap) : ℚ) := by
      exact_mod_cast finrank_restrictSupport6_mono_mod_X5 C hsub
    rw [he1, he2] at hfin
    have hsum1 : ∑ k : Fin 6, d1 k * (t1 N k : ℚ) =
        d1 i.castSucc * (N : ℚ) + (∑ k ∈ Finset.univ.erase i.castSucc, d1 k) * (N0 : ℚ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i.castSucc), ht1_at, ite_eq_left rfl, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun k hk => ?_
      have hki : k ≠ i.castSucc := (Finset.mem_erase.mp hk).1
      revert hki
      refine Fin.lastCases ?_ (fun j => ?_) k
      · intro _; rw [ht1_last]
      · intro hji_c
        have hji : j ≠ i := fun h => hji_c (congrArg Fin.castSucc h)
        rw [ht1_at, ite_eq_right hji]
    rw [hsum1] at hfin
    simp only [Fin.sum_univ_six, t2, grade6_0, grade6_1, grade6_2, grade6_3, grade6_4, grade6_5] at hfin
    push_cast at hfin ⊢; linarith
  have he1 : mixedDeg5 cs C {i} = d1 i.castSucc / 6 := by
    unfold mixedDeg5; rw [Finset.image_singleton]; exact hm1 i.castSucc
  have he2 : curveDeg5 C (cs i) = d2 0 / 6 := by
    unfold curveDeg5 mixedDeg5; simpa [cs0] using hm2 0
  rw [he1, he2, le_antisymm hdir2 hdir1]

/-- Exact multilinear scaling of `mixedDeg5` in any active slot `i ∈ I` (`1 ≤ m`). -/
theorem mixedDeg5_scale_slot {cs : Fin 5 → Class5} (hcs : ∀ j, Chamber5 (cs j).1)
    (P : Ideal Poly5s) (I : Finset (Fin 5)) (i : Fin 5) (hi : i ∈ I) (m : ℕ) (hm : 1 ≤ m) :
    mixedDeg5 (Function.update cs i (scaleClass5 m (cs i))) P I = (m : ℚ) * mixedDeg5 cs P I := by
  classical
  let cs' := Function.update cs i (scaleClass5 m (cs i))
  have hcs' : ∀ j, Chamber5 (cs' j).1 := fun j => by
    by_cases hj : j = i
    · subst hj; simpa [cs', scaleClass5] using chamber5_scale (hcs j) m
    · simpa [cs', hj] using hcs j
  obtain ⟨p, _, hp, _, _⟩ := forms_of_counts6 (Generator6 (family5 cs)) (slot6 (family5 cs))
    (gradedIdeal6 (family5 cs) (ext6 P)) (gradedIdeal6 (family5 cs) (ext6 P))
    (gradedIdeal6_homogeneous _ _) (gradedIdeal6_homogeneous _ _) le_rfl
  let scaleMap : Form6 →ₐ[ℚ] Form6 :=
    MvPolynomial.aeval fun k : Fin 6 =>
      if k = i.castSucc then MvPolynomial.C (m : ℚ) * MvPolynomial.X k else MvPolynomial.X k
  let p' : Form6 := scaleMap p
  have hp' : Represents6 p' (fun t => gradedHilbert6 (slot6 (family5 cs')) (gradedIdeal6 (family5 cs') (ext6 P)) t) := by
    obtain ⟨N0, hN0⟩ := hp
    refine ⟨N0, fun t ht => ?_⟩
    let t' : Grade6 := Finsupp.equivFunOnFinite.symm fun k => if k = i.castSucc then m * t k else t k
    have ht'_ge : ∀ j, N0 ≤ t' j := fun j => by
      change N0 ≤ if j = i.castSucc then m * t j else t j
      split_ifs
      · exact (ht j).trans (Nat.le_mul_of_pos_left _ (by omega))
      · exact ht j
    have hev_p' : ∀ q : Form6, MvPolynomial.eval (fun k => (t k : ℚ)) (scaleMap q) =
        MvPolynomial.eval (fun k => (t' k : ℚ)) q := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C c => simp [scaleMap]
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | mul_X a k ha =>
        rw [map_mul, map_mul, map_mul, ha]; congr 1
        simp only [scaleMap, MvPolynomial.aeval_X, MvPolynomial.eval_X]
        change MvPolynomial.eval (fun j => (t j : ℚ)) (if k = i.castSucc then MvPolynomial.C (m : ℚ) * MvPolynomial.X k else MvPolynomial.X k) =
          ((if k = i.castSucc then m * t k else t k : ℕ) : ℚ)
        split_ifs <;> simp
    have hdiag_eq : diagonalExponents6 (family5 cs') t = diagonalExponents6 (family5 cs) t' := by
      rw [diagonalExponents6_family5 cs' hcs' t, diagonalExponents6_family5 cs hcs t']
      have hlast : t' (Fin.last 5) = t (Fin.last 5) := by
        change (if Fin.last 5 = i.castSucc then m * t (Fin.last 5) else t (Fin.last 5)) = t (Fin.last 5)
        rw [ite_eq_right (Ne.symm (Fin.castSucc_ne_last i))]
      have hsum : sumClass5 cs' (fun j => t j.castSucc) = sumClass5 cs (fun j => t' j.castSucc) := by
        have hcomp : ∀ (f : Class5 → ℕ) (hscale : ∀ c, f (scaleClass5 m c) = m * f c),
            ∑ j : Fin 5, t j.castSucc * f (cs' j) = ∑ j : Fin 5, t' j.castSucc * f (cs j) := fun f hscale =>
          Finset.sum_congr rfl fun j _ => by
            by_cases hj : j = i
            · subst hj
              have ht'i : t' j.castSucc = m * t j.castSucc := by
                change (if j.castSucc = j.castSucc then _ else _) = _; rw [ite_eq_left rfl]
              simp only [cs', Function.update_self, hscale, ht'i]; ring
            · have ht'j : t' j.castSucc = t j.castSucc := by
                change (if j.castSucc = i.castSucc then _ else _) = _
                rw [ite_eq_right (fun h => hj (Fin.castSucc_injective 5 h))]
              simp only [cs', Function.update_of_ne hj, ht'j]
        simp only [sumClass5, Prod.mk.injEq]
        refine ⟨⟨hcomp (fun c => c.1.1) (fun _ => rfl), hcomp (fun c => c.1.2.1) (fun _ => rfl),
          hcomp (fun c => c.1.2.2.1) (fun _ => rfl), hcomp (fun c => c.1.2.2.2) (fun _ => rfl)⟩,
          hcomp (fun c => c.2) (fun _ => rfl)⟩
      rw [hsum, hlast]
    have hgh_eq : gradedHilbert6 (slot6 (family5 cs')) (gradedIdeal6 (family5 cs') (ext6 P)) t =
        gradedHilbert6 (slot6 (family5 cs)) (gradedIdeal6 (family5 cs) (ext6 P)) t' := by
      have h1 := diagonal_hilbert6 (family5 cs') (zero_mem_family5 cs') (ext6 P) t 1
      have h2 := diagonal_hilbert6 (family5 cs) (zero_mem_family5 cs) (ext6 P) t' 1
      simp only [one_smul] at h1 h2
      rw [h1, h2]
      change MvPolynomial.affineHilbertFunction (diagonalIdeal6 (family5 cs') (ext6 P) t) 1 =
        MvPolynomial.affineHilbertFunction (diagonalIdeal6 (family5 cs) (ext6 P) t') 1
      have hdiag_hilb : ∀ {S1 S2 : Set (Fin 6 →₀ ℕ)}, S1 = S2 →
          MvPolynomial.affineHilbertFunction (Ideal.comap (MvPolynomial.monomialMap GeoField S1) (ext6 P)) 1 =
          MvPolynomial.affineHilbertFunction (Ideal.comap (MvPolynomial.monomialMap GeoField S2) (ext6 P)) 1 := by
        rintro _ _ rfl; rfl
      exact hdiag_hilb hdiag_eq
    dsimp only; rw [hev_p' p, hgh_eq]; exact hN0 t' ht'_ge
  have hcoeff_scale : ∀ (q : Form6) (u : Grade6),
      (scaleMap q).coeff u = (m : ℚ) ^ (u i.castSucc) * q.coeff u := by
    intro q u
    induction q using MvPolynomial.induction_on' generalizing u with
    | monomial v c =>
      have hmon : scaleMap (MvPolynomial.monomial v c) = MvPolynomial.monomial v ((m : ℚ) ^ (v i.castSucc) * c) := by
        rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.monomial_eq,
          Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
          map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i.castSucc),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i.castSucc)]
        simp only [scaleMap, MvPolynomial.aeval_X, ite_true, map_pow, mul_pow, MvPolynomial.algebraMap_eq]
        have hrest : ∏ x ∈ Finset.univ.erase i.castSucc,
            (if x = i.castSucc then MvPolynomial.C (m : ℚ) * MvPolynomial.X x else MvPolynomial.X x) ^ v x =
            ∏ x ∈ Finset.univ.erase i.castSucc, MvPolynomial.X x ^ v x :=
          Finset.prod_congr rfl fun x hx => by rw [ite_eq_right (Finset.mem_erase.mp hx).1]
        rw [hrest, ← MvPolynomial.C_pow, map_mul]; ring
      rw [hmon, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      split_ifs with hvu
      · subst hvu; ring
      · ring
    | add a b ha hb =>
      rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, Finsupp.add_apply, ha u, hb u]; ring
  have hsf_i : squarefree6 (I.image Fin.castSucc) i.castSucc = 1 := by
    rw [squarefree6_apply, ite_eq_left (Finset.mem_image_of_mem _ hi)]
  unfold mixedDeg5
  rw [mixedDegree6_eq 6 (family5 cs') (zero_mem_family5 cs') (ext6 P) (I.image Fin.castSucc) hp',
    mixedDegree6_eq 6 (family5 cs) (zero_mem_family5 cs) (ext6 P) (I.image Fin.castSucc) hp,
    hcoeff_scale p (squarefree6 (I.image Fin.castSucc)), hsf_i, pow_one, mul_div_assoc]

/-- Concrete 6-scaled Hilbert slope difference `deg5Cap C L0` on `Poly5s` matching `curveDeg5 C (L0, 0)`. -/
def deg5Cap (C : Ideal Poly5s) (L0 : Cap5) : ℚ :=
  let S1 := Support5BJ (6 * (L0.1 + 3)) (6 * (L0.2.1 + 3)) 6
  let S2 := Support5BJ (6 * (2 * L0.1 + 3)) (6 * (2 * L0.2.1 + 3)) 6
  ((MvPolynomial.affineHilbertPolynomial (C.comap (MvPolynomial.monomialMap BaseField S2))).coeff 1 -
   (MvPolynomial.affineHilbertPolynomial (C.comap (MvPolynomial.monomialMap BaseField S1))).coeff 1) / 6

/-- **Exact Bridge (`deg5Cap_eq_curveDeg5`):** `deg5Cap C L0 = curveDeg5 C (L0, 0)`. -/
theorem deg5Cap_eq_curveDeg5 {C : Ideal Poly5s} (hdim : DimLE5 C 1) {L0 : Cap5} (hL0 : Chamber5 L0) :
    deg5Cap C L0 = curveDeg5 C (L0, 0) := by
  let cs : Fin 5 → Class5 := ![(L0, 0), unitClass5, unitClass5, unitClass5, unitClass5]
  have hcs : ∀ i, Chamber5 (cs i).1 := fun i => by fin_cases i <;> [exact hL0; exact chamber5_unit; exact chamber5_unit; exact chamber5_unit; exact chamber5_unit]
  obtain ⟨NB, aB, dB, hmB, hlB⟩ := gradedHilbert6_curve_linear (family5 cs) (zero_mem_family5 cs) (ext6 C) hdim
  let S1 := Support5BJ (6 * (L0.1 + 3)) (6 * (L0.2.1 + 3)) 6
  let S2 := Support5BJ (6 * (2 * L0.1 + 3)) (6 * (2 * L0.2.1 + 3)) 6
  let B0 : Family6 := ![Support5BJ6 (scaleClass5 6 (L0, 0)), Support5BJ6 (scaleClass5 6 unitClass5),
    {0}, {0}, {0}, lastSlotSet6]
  have : ∀ i, Finite (B0 i) := fun i => by
    fin_cases i
    · change Finite (Support5BJ6 _); infer_instance
    · change Finite (Support5BJ6 _); infer_instance
    · exact (Set.finite_singleton _).to_subtype
    · exact (Set.finite_singleton _).to_subtype
    · exact (Set.finite_singleton _).to_subtype
    · change Finite lastSlotSet6; infer_instance
  have h0B0 : ∀ i, (0 : Exponent6) ∈ B0 i := fun i => by
    fin_cases i <;> [exact zero_mem_Support5BJ6 _; exact zero_mem_Support5BJ6 _; exact Set.mem_singleton _;
      exact Set.mem_singleton _; exact Set.mem_singleton _; exact Or.inl rfl]
  obtain ⟨N0, a0, d0, hm0, hl0⟩ := gradedHilbert6_curve_linear B0 h0B0 (ext6 C) hdim
  have hdiag0 (t : Grade6) : diagonalExponents6 B0 t =
      Support5BJ6 (scaleClass5 6 (addClass5 (scaleClass5 (t 0) (L0, 0)) (scaleClass5 (t 1) unitClass5))) +
        (t 5) • lastSlotSet6 := by
    rw [diagonal_sum6, Fin.sum_univ_six]
    have hz (k : ℕ) : k • ({0} : Set Exponent6) = 0 := by
      induction k with | zero => simp | succ k ih => rw [succ_nsmul, ih]; ext x; simp
    change (t 0) • Support5BJ6 (scaleClass5 6 (L0, 0)) + (t 1) • Support5BJ6 (scaleClass5 6 unitClass5) +
      (t 2) • ({0} : Set Exponent6) + (t 3) • ({0} : Set Exponent6) + (t 4) • ({0} : Set Exponent6) +
      (t 5) • lastSlotSet6 = _
    rw [hz, hz, hz, add_zero, add_zero, add_zero,
      Support5BJ6_nsmul_scale6 hL0, Support5BJ6_nsmul_scale6 chamber5_unit,
      Support5BJ6_add_scale6 (chamber5_scale hL0 _) (chamber5_scale chamber5_unit _)]
  have hP_eval (m : ℕ) (hm1 : 1 ≤ m) :
      MvPolynomial.affineHilbertPolynomial
        (C.comap (MvPolynomial.monomialMap BaseField (Support5BJ (6 * (m * L0.1 + 3)) (6 * (m * L0.2.1 + 3)) 6))) =
        Polynomial.C a0 + Polynomial.C ((m : ℚ) * d0 0 + d0 1 + d0 2 + d0 3 + d0 4 + d0 5) * Polynomial.X := by
    let Sm := Support5BJ (6 * (m * L0.1 + 3)) (6 * (m * L0.2.1 + 3)) 6
    have h0Sm : (0 : Fin 5 →₀ ℕ) ∈ Sm := zero_mem_Support5BJ _ _ _
    change MvPolynomial.affineHilbertPolynomial (C.comap (MvPolynomial.monomialMap BaseField Sm)) = _
    rw [← affineHilbertPolynomial_ext6_eq C Sm h0Sm]
    symm
    refine MvPolynomial.eq_affineHilbertPolynomial_of_eval_eq (N₀ := max N0 1) fun N hN => ?_
    have hN0_le : N0 ≤ N := (le_max_left N0 1).trans hN
    let t := grade6 (m * N) N N N N N
    have hlt := hl0 t (grade6_le (by nlinarith) hN0_le hN0_le hN0_le hN0_le hN0_le)
    have hfin : MvPolynomial.affineHilbertFunction
        ((ext6 C).comap (MvPolynomial.monomialMap GeoField (emb56Exp '' Sm))) N =
        Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField (diagonalExponents6 B0 t)).map
          (Ideal.Quotient.mkₐ GeoField (ext6 C)).toLinearMap) := by
      change Module.finrank GeoField ((MvPolynomial.restrictTotalDegree _ GeoField N).map
        (Ideal.Quotient.mkₐ GeoField _).toLinearMap) = _
      rw [quotient_image_finrank6 _ _ (ext6 C) (MvPolynomial.monomialMap GeoField _) le_rfl (fun _ _ h => h),
        affine_image_gen (F := GeoField) (emb56Exp '' Sm) ⟨0, h0Sm, map_zero emb56Exp⟩ N]
      have hSm_eq : N • (emb56Exp '' Sm) =
          Support5BJ6 (scaleClass5 6 (addClass5 (scaleClass5 (t 0) (L0, 0)) (scaleClass5 (t 1) unitClass5))) := by
        have h1 : emb56Exp '' Sm = Support5BJ6 (scaleClass5 6 (addClass5 (scaleClass5 m (L0, 0)) unitClass5)) := by
          simp [Sm, Support5BJ6, scaleClass5, scaleCap5, addClass5, addCap5, unitClass5, unitCap5]
        rw [h1, Support5BJ6_nsmul_scale6 (chamber5_add (chamber5_scale hL0 m) chamber5_unit) N]
        congr 2; simp only [t, grade6_0, grade6_1, addClass5, addCap5, scaleClass5, scaleCap5, unitClass5, unitCap5]
        refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) ?_ <;> ring
      rw [hSm_eq]
      exact le_antisymm
        (finrank_restrictSupport6_mono_mod_X5 C fun k hk _ => by
          rw [hdiag0 t]; simpa using Set.add_mem_add hk (zero_mem_nsmul_lastSlotSet6 (t 5)))
        (finrank_restrictSupport6_mono_mod_X5 C fun k hk hk5 => by
          rw [hdiag0 t] at hk; exact m5_zero_of_mem_Support5BJ6_add_last hk hk5)
    rw [hfin, hlt]
    simp only [Fin.sum_univ_six, t, grade6_0, grade6_1, grade6_2, grade6_3, grade6_4, grade6_5,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    push_cast; ring
  have h1 := hP_eval 1 le_rfl
  have h2 := hP_eval 2 (by decide)
  have hd0_eq : d0 0 = dB 0 := by
    let M := max (max N0 NB) 1
    have hEq : ∀ N ≥ M, a0 + (d0 1 * 4 + d0 2 + d0 3 + d0 4 + d0 5) * M + d0 0 * (N : ℚ) =
        aB + (dB 1 + dB 2 + dB 3 + dB 4 + dB 5) * M + dB 0 * (N : ℚ) := fun N hN => by
      let t0 := grade6 N (4 * M) M M M M
      let tB := grade6 N M M M M M
      have he0 := hl0 t0 (grade6_le (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      have heB := hlB tB (grade6_le (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      have hdeq : diagonalExponents6 B0 t0 = diagonalExponents6 (family5 cs) tB := by
        rw [hdiag0 t0, diagonalExponents6_family5 cs hcs tB]
        congr 2; simp only [scaleClass5, scaleCap5, addClass5, addCap5, sumClass5, Fin.sum_univ_five,
          cs, unitClass5, unitCap5, t0, tB, grade6_0, grade6_1, grade6_c0, grade6_c1, grade6_c2,
          grade6_c3, grade6_c4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) ?_ <;> ring
      rw [hdeq] at he0
      have hboth := he0.symm.trans heB
      simp only [Fin.sum_univ_six, t0, tB, grade6_0, grade6_1, grade6_2, grade6_3, grade6_4, grade6_5] at hboth
      push_cast at hboth ⊢; linarith
    exact le_antisymm (coeff1_le_of_ev_linear fun N hN => (hEq N hN).le)
      (coeff1_le_of_ev_linear fun N hN => (hEq N hN).ge)
  unfold deg5Cap curveDeg5 mixedDeg5
  have h1c : (MvPolynomial.affineHilbertPolynomial (C.comap (MvPolynomial.monomialMap BaseField
      (Support5BJ (6 * (L0.1 + 3)) (6 * (L0.2.1 + 3)) 6)))).coeff 1 =
      d0 0 + d0 1 + d0 2 + d0 3 + d0 4 + d0 5 := by
    have h1' := congrArg (fun p : Polynomial ℚ => p.coeff 1) h1
    rw [one_mul, one_mul] at h1'
    simpa [Nat.cast_one, one_mul] using h1'
  have h2c : (MvPolynomial.affineHilbertPolynomial (C.comap (MvPolynomial.monomialMap BaseField
      (Support5BJ (6 * (2 * L0.1 + 3)) (6 * (2 * L0.2.1 + 3)) 6)))).coeff 1 =
      2 * d0 0 + d0 1 + d0 2 + d0 3 + d0 4 + d0 5 := by
    simpa using congrArg (fun p : Polynomial ℚ => p.coeff 1) h2
  have hcurv : mixedDegree6 6 (family5 cs) (ext6 C) (({0} : Finset (Fin 5)).image Fin.castSucc) = dB 0 / 6 := by
    simpa [cs] using hmB 0
  change ((MvPolynomial.affineHilbertPolynomial (C.comap (MvPolynomial.monomialMap BaseField
      (Support5BJ (6 * (2 * L0.1 + 3)) (6 * (2 * L0.2.1 + 3)) 6)))).coeff 1 -
    (MvPolynomial.affineHilbertPolynomial (C.comap (MvPolynomial.monomialMap BaseField
      (Support5BJ (6 * (L0.1 + 3)) (6 * (L0.2.1 + 3)) 6)))).coeff 1) / 6 = _
  rw [h1c, h2c, hcurv, hd0_eq]; ring

/-! #### Total-Degree 4-Simplex Engine `mixedDeg5Simplex` (`s = 1`, powers `w > d` Roof2) -/

def SupportSimplex6 (d A : ℕ) : Set Exponent6 := emb56Exp '' SupportSimplex5 d A

instance instFiniteSupportSimplex6 (d A : ℕ) : Finite (SupportSimplex6 d A) :=
  ((SupportSimplex5_finite d A).image emb56Exp).to_subtype

def familySimplex5 (d a : Fin 5 → ℕ) : Family6 :=
  Fin.lastCases lastSlotSet6 (fun i => SupportSimplex6 (d i) (a i))

instance instFiniteFamilySimplex5 (d a : Fin 5 → ℕ) (i : Fin 6) : Finite (familySimplex5 d a i) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [familySimplex5, Fin.lastCases_last]; infer_instance
  · simp only [familySimplex5, Fin.lastCases_castSucc]; infer_instance

lemma zero_mem_familySimplex5 (d a : Fin 5 → ℕ) (i : Fin 6) : (0 : Exponent6) ∈ familySimplex5 d a i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [familySimplex5, Fin.lastCases_last]; exact Or.inl rfl
  · simp only [familySimplex5, Fin.lastCases_castSucc]
    exact ⟨0, by simp [SupportSimplex5], map_zero emb56Exp⟩

lemma coords_familySimplex5 {d a : Fin 5 → ℕ} (hd : ∃ i, 1 ≤ d i) (ha : ∃ i, 1 ≤ a i) (v : Fin 6) :
    ∃ i : Fin 6, Finsupp.single v 1 ∈ familySimplex5 d a i := by
  fin_cases v
  · obtain ⟨i, hi⟩ := hd
    refine ⟨i.castSucc, ?_⟩; simp only [familySimplex5, Fin.lastCases_castSucc]
    exact ⟨Finsupp.single 0 1, by simp [SupportSimplex5, hi], emb56Exp_single 0 1⟩
  · obtain ⟨i, hi⟩ := hd
    refine ⟨i.castSucc, ?_⟩; simp only [familySimplex5, Fin.lastCases_castSucc]
    exact ⟨Finsupp.single 1 1, by simp [SupportSimplex5, hi], emb56Exp_single 1 1⟩
  · obtain ⟨i, hi⟩ := hd
    refine ⟨i.castSucc, ?_⟩; simp only [familySimplex5, Fin.lastCases_castSucc]
    exact ⟨Finsupp.single 2 1, by simp [SupportSimplex5, hi], emb56Exp_single 2 1⟩
  · obtain ⟨i, hi⟩ := hd
    refine ⟨i.castSucc, ?_⟩; simp only [familySimplex5, Fin.lastCases_castSucc]
    exact ⟨Finsupp.single 3 1, by simp [SupportSimplex5, hi], emb56Exp_single 3 1⟩
  · obtain ⟨i, hi⟩ := ha
    refine ⟨i.castSucc, ?_⟩; simp only [familySimplex5, Fin.lastCases_castSucc]
    exact ⟨Finsupp.single 4 1, by simp [SupportSimplex5, hi], emb56Exp_single 4 1⟩
  · refine ⟨Fin.last 5, ?_⟩; simp only [familySimplex5, Fin.lastCases_last]; exact Or.inr rfl

/-- 4-simplex mixed degree (`s = 1`) on `Poly5s`. -/
def mixedDeg5Simplex (d a : Fin 5 → ℕ) (P : Ideal Poly5s) (I : Finset (Fin 5)) : ℚ :=
  mixedDegree6 1 (familySimplex5 d a) (ext6 P) (I.image Fin.castSucc)

theorem mixedDeg5Simplex_bot_eq (d a : Fin 5 → ℕ) :
    mixedDeg5Simplex d a (⊥ : Ideal Poly5s) Finset.univ = I5Simplex d a := by
  classical
  have hdiag_simp (t : Grade6) : diagonalExponents6 (familySimplex5 d a) t =
      SupportSimplex6 (∑ i : Fin 5, t i.castSucc * d i) (∑ i : Fin 5, t i.castSucc * a i) +
        (t (Fin.last 5)) • lastSlotSet6 := by
    rw [diagonal_sum6, Fin.sum_univ_castSucc]
    congr 1
    have hsum : ∀ s : Finset (Fin 5),
        (∑ i ∈ s, (t i.castSucc) • SupportSimplex6 (d i) (a i)) =
        SupportSimplex6 (∑ i ∈ s, t i.castSucc * d i) (∑ i ∈ s, t i.castSucc * a i) := by
      intro s; induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        ext m; simp only [Set.mem_zero, SupportSimplex6, SupportSimplex5_zero]
        exact ⟨fun h => ⟨0, rfl, by rw [h]; exact map_zero emb56Exp⟩, fun ⟨x, hx, h⟩ => by rw [← h, hx]; exact map_zero emb56Exp⟩
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, ih, Finset.sum_insert hi, Finset.sum_insert hi]
        have hns : (t i.castSucc) • SupportSimplex6 (d i) (a i) = SupportSimplex6 (t i.castSucc * d i) (t i.castSucc * a i) := by
          have hk : ∀ k : ℕ, k • SupportSimplex6 (d i) (a i) = SupportSimplex6 (k * d i) (k * a i) := fun k => by
            induction k with
            | zero => ext m; simp only [zero_smul, Set.mem_zero, SupportSimplex6, zero_mul, SupportSimplex5_zero]
                      exact ⟨fun h => ⟨0, rfl, by rw [h]; exact map_zero emb56Exp⟩, fun ⟨x, hx, h⟩ => by rw [← h, hx]; exact map_zero emb56Exp⟩
            | succ k ihk =>
              rw [succ_nsmul, ihk]; ext m; constructor
              · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
                refine ⟨x + y, ?_, map_add emb56Exp x y⟩
                have hxy := SupportSimplex5_add (k * d i) (d i) (k * a i) (a i) ▸ Set.add_mem_add hx hy
                simpa [Nat.succ_mul] using hxy
              · rintro ⟨z, hz, rfl⟩
                have hz' : z ∈ SupportSimplex5 (k * d i + d i) (k * a i + a i) := by simpa [Nat.succ_mul] using hz
                rw [← SupportSimplex5_add] at hz'
                obtain ⟨x, hx, y, hy, rfl⟩ := hz'
                exact ⟨emb56Exp x, ⟨x, hx, rfl⟩, emb56Exp y, ⟨y, hy, rfl⟩, (map_add emb56Exp x y).symm⟩
          exact hk (t i.castSucc)
        rw [hns]; ext m; constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
          exact ⟨x + y, SupportSimplex5_add _ _ _ _ ▸ Set.add_mem_add hx hy, map_add emb56Exp x y⟩
        · rintro ⟨z, hz, rfl⟩
          rw [← SupportSimplex5_add] at hz
          obtain ⟨x, hx, y, hy, rfl⟩ := hz
          exact ⟨emb56Exp x, ⟨x, hx, rfl⟩, emb56Exp y, ⟨y, hy, rfl⟩, (map_add emb56Exp x y).symm⟩
    simpa [familySimplex5] using hsum Finset.univ
  let Dt : Form6 := ∑ i : Fin 5, MvPolynomial.C (d i : ℚ) * MvPolynomial.X i.castSucc
  let At : Form6 := ∑ i : Fin 5, MvPolynomial.C (a i : ℚ) * MvPolynomial.X i.castSucc
  let Pamb : Form6 := (At + 1) * (Dt + 4) * (Dt + 3) * (Dt + 2) * (Dt + 1) * MvPolynomial.C (1 / 24 : ℚ)
  have hline (U : Finset (Fin 6)) :
      MvPolynomial.affineHilbertPolynomial (diagonalIdeal6 (familySimplex5 d a) (ext6 (⊥ : Ideal Poly5s)) (positiveDiagonal6 U)) =
        line6 (positiveDiagonal6 U) Pamb := by
    set t := positiveDiagonal6 U; symm
    refine MvPolynomial.eq_affineHilbertPolynomial_of_eval_eq (N₀ := 0) fun N _ => ?_
    have hq := quotient_image_finrank6
      (MvPolynomial.restrictTotalDegree (diagonalExponents6 (familySimplex5 d a) t) GeoField N)
      (diagonalIdeal6 (familySimplex5 d a) (ext6 (⊥ : Ideal Poly5s)) t) (ext6 (⊥ : Ideal Poly5s))
      (MvPolynomial.monomialMap GeoField (diagonalExponents6 (familySimplex5 d a) t)) le_rfl (fun _ _ h => h)
    have haff := affine_image_gen (F := GeoField) (diagonalExponents6 (familySimplex5 d a) t)
      ⟨fun _ _ => 0, fun i _ => zero_mem_familySimplex5 d a i, by simp⟩ N
    have hfin : MvPolynomial.affineHilbertFunction (diagonalIdeal6 (familySimplex5 d a) (ext6 (⊥ : Ideal Poly5s)) t) N =
        (SupportSimplex5 (∑ i : Fin 5, (N • t) i.castSucc * d i) (∑ i : Fin 5, (N • t) i.castSucc * a i)).ncard := by
      change Module.finrank GeoField ((MvPolynomial.restrictTotalDegree _ GeoField N).map
        (Ideal.Quotient.mkₐ GeoField _).toLinearMap) = _
      rw [hq, haff, ← diagonal_nsmul6, hdiag_simp (N • t)]
      exact finrank_ext6_bot_add_last _ _
    rw [hfin, card_SupportSimplex5_eq, Nat.cast_mul, line6_eval]
    set sD : ℕ := ∑ i : Fin 5, (N • t) i.castSucc * d i
    set sA : ℕ := ∑ i : Fin 5, (N • t) i.castSucc * a i
    have h4 := card_SupportSimplex4_eq sD
    have hD : MvPolynomial.eval (fun j => ((N • t) j : ℚ)) Dt = (sD : ℚ) := by
      simp [Dt, sD, map_sum, mul_comm]
    have hA : MvPolynomial.eval (fun j => ((N • t) j : ℚ)) At = (sA : ℚ) := by
      simp [At, sA, map_sum, mul_comm]
    simp only [Pamb, map_mul, map_add, map_ofNat, map_one, MvPolynomial.eval_C, hD, hA]
    have h4Q : (24 : ℚ) * ((SupportSimplex4 sD).ncard : ℚ) =
        ((sD : ℚ) + 4) * ((sD : ℚ) + 3) * ((sD : ℚ) + 2) * ((sD : ℚ) + 1) := by
      exact_mod_cast h4
    have hcastA : ((sA + 1 : ℕ) : ℚ) = (sA : ℚ) + 1 := by push_cast; rfl
    rw [hcastA]
    linear_combination -((sA : ℚ) + 1) * (1 / 24 : ℚ) * h4Q
  let I5s : Finset (Fin 6) := Finset.univ.image Fin.castSucc
  have hcard5 : I5s.card = 5 := by
    rw [Finset.card_image_of_injective _ (Fin.castSucc_injective 5), Finset.card_univ, Fintype.card_fin]
  have hmix : mixedDeg5Simplex d a (⊥ : Ideal Poly5s) Finset.univ = Pamb.coeff (squarefree6 I5s) := by
    unfold mixedDeg5Simplex mixedDegree6
    change (∑ J ∈ I5s.powerset, (-1 : ℚ) ^ (I5s.card - J.card) *
      (MvPolynomial.affineHilbertPolynomial (diagonalIdeal6 (familySimplex5 d a) (ext6 ⊥) (positiveDiagonal6 J))).coeff I5s.card) /
      (1 : ℚ) ^ I5s.card = _
    simp_rw [hline]; rw [cube_extract6, one_pow, div_one]
  rw [hmix]
  let Ptop : Form6 := At * Dt ^ 4 * MvPolynomial.C (1 / 24 : ℚ)
  have hD1 : Dt.totalDegree ≤ 1 := totalDegree_lin5_le _
  have hA1 : At.totalDegree ≤ 1 := totalDegree_lin5_le _
  have hlo : (Pamb - Ptop).totalDegree ≤ 4 := by
    have hsplit : Pamb - Ptop = MvPolynomial.C (1 / 24 : ℚ) *
        (At * (10 * Dt ^ 3 + 35 * Dt ^ 2 + 50 * Dt + 24) + (Dt ^ 4 + 10 * Dt ^ 3 + 35 * Dt ^ 2 + 50 * Dt + 24)) := by
      have hpoly (x y : Form6) :
          (x + 1) * (y + 4) * (y + 3) * (y + 2) * (y + 1) * MvPolynomial.C (1 / 24 : ℚ) -
          x * y ^ 4 * MvPolynomial.C (1 / 24 : ℚ) =
          MvPolynomial.C (1 / 24 : ℚ) *
            (x * (10 * y ^ 3 + 35 * y ^ 2 + 50 * y + 24) + (y ^ 4 + 10 * y ^ 3 + 35 * y ^ 2 + 50 * y + 24)) := by ring
      exact hpoly At Dt
    rw [hsplit]
    have hnat0 (n : ℕ) : (n : Form6).totalDegree ≤ 0 := by
      rw [← MvPolynomial.C_eq_natCast, MvPolynomial.totalDegree_C]
    refine (totalDegree_C_mul_le6 _ _).trans ((MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_))
    · have h3 : (10 * Dt ^ 3 : Form6).totalDegree ≤ 3 := totalDegree_natCast_mul_le6 10 (totalDegree_pow_le_of_le_one hD1 3)
      have h2 : (35 * Dt ^ 2 : Form6).totalDegree ≤ 2 := totalDegree_natCast_mul_le6 35 (totalDegree_pow_le_of_le_one hD1 2)
      have h1 : (50 * Dt : Form6).totalDegree ≤ 1 := totalDegree_natCast_mul_le6 50 hD1
      have h30 : (10 * Dt ^ 3 + 35 * Dt ^ 2 + 50 * Dt + 24 : Form6).totalDegree ≤ 3 :=
        (MvPolynomial.totalDegree_add _ _).trans (max_le
          ((MvPolynomial.totalDegree_add _ _).trans (max_le
            ((MvPolynomial.totalDegree_add _ _).trans (max_le h3 (h2.trans (by omega))))
            (h1.trans (by omega)))) ((hnat0 24).trans (by omega)))
      exact (MvPolynomial.totalDegree_mul _ _).trans ((Nat.add_le_add hA1 h30).trans (by omega))
    · have h4 : (Dt ^ 4).totalDegree ≤ 4 := totalDegree_pow_le_of_le_one hD1 4
      have h3 : (10 * Dt ^ 3 : Form6).totalDegree ≤ 3 := totalDegree_natCast_mul_le6 10 (totalDegree_pow_le_of_le_one hD1 3)
      have h2 : (35 * Dt ^ 2 : Form6).totalDegree ≤ 2 := totalDegree_natCast_mul_le6 35 (totalDegree_pow_le_of_le_one hD1 2)
      have h1 : (50 * Dt : Form6).totalDegree ≤ 1 := totalDegree_natCast_mul_le6 50 hD1
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le
        ((MvPolynomial.totalDegree_add _ _).trans (max_le
          ((MvPolynomial.totalDegree_add _ _).trans (max_le
            ((MvPolynomial.totalDegree_add _ _).trans (max_le h4 (h3.trans (by omega))))
            (h2.trans (by omega)))) (h1.trans (by omega)))) ((hnat0 24).trans (by omega)))
  have hceq : Pamb.coeff (squarefree6 I5s) = Ptop.coeff (squarefree6 I5s) := by
    have hlt : (Pamb - Ptop).totalDegree < (squarefree6 I5s).degree := by
      rw [squarefree6_degree, hcard5]; omega
    have h0 : (Pamb - Ptop).coeff (squarefree6 I5s) = 0 :=
      MvPolynomial.coeff_eq_zero_of_totalDegree_lt hlt
    rw [MvPolynomial.coeff_sub, sub_eq_zero] at h0; exact h0
  rw [hceq]
  have hPtop_c : Ptop.coeff (squarefree6 I5s) = (1 / 24 : ℚ) * (At * Dt ^ 4).coeff (squarefree6 I5s) := by
    dsimp only [Ptop]; rw [mul_comm _ (MvPolynomial.C (1 / 24 : ℚ)), MvPolynomial.coeff_C_mul]
  rw [hPtop_c, coeff_lin5_mul_squarefree, Finset.mul_sum]
  unfold I5Simplex
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : (Finset.univ.erase i).card = 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  rw [coeff_lin5_pow_squarefree _ 4 _ hc]; norm_num; ring

theorem properCut5Simplex_poly5 (d a : Fin 5 → ℕ) (P : Ideal Poly5s) (I : Finset (Fin 5)) (i : Fin 5)
    (hi : i ∉ I) (hdim : DimLE5 P (I.card + 1)) (D : Poly5s)
    (hD : ∀ m ∈ D.support, m ∈ SupportSimplex5 (d i) (a i))
    (hreg : IsLeftRegular (Ideal.Quotient.mk P D)) :
    mixedDeg5Simplex d a (P ⊔ Ideal.span {D}) I ≤ mixedDeg5Simplex d a P (insert i I) := by
  unfold mixedDeg5Simplex
  rw [ext6_sup_span, Finset.image_insert]
  have hi' : i.castSucc ∉ I.image Fin.castSucc := fun h => by
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp h; exact hi (Fin.castSucc_injective 5 heq ▸ hj)
  have hcard : (I.image Fin.castSucc).card = I.card := Finset.card_image_of_injective _ (Fin.castSucc_injective 5)
  have hsupp : ∀ m ∈ (toGeo6 D).support, m ∈ familySimplex5 d a i.castSucc := fun m hm => by
    change m ∈ (MvPolynomial.rename Fin.castSucc (MvPolynomial.map (algebraMap BaseField GeoField) D)).support at hm
    rw [MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 5)] at hm
    obtain ⟨m5, hm5, rfl⟩ := Finset.mem_image.mp hm
    simp only [familySimplex5, Fin.lastCases_castSucc]
    exact ⟨m5, hD m5 (MvPolynomial.support_map_subset _ D hm5), rfl⟩
  exact properCut6 le_rfl (familySimplex5 d a) (zero_mem_familySimplex5 d a) (ext6 P)
    (I.image Fin.castSucc) i.castSucc hi' (by rwa [hcard]) (toGeo6 D) hsupp (by simpa [pow_one] using hsupp)
    (ext6_isLeftRegular hreg)

theorem divisorBound5Simplex_poly5 (d a : Fin 5 → ℕ) (hd : ∃ i, 1 ≤ d i) (ha : ∃ i, 1 ≤ a i)
    (P : Ideal Poly5s) (I : Finset (Fin 5)) (i : Fin 5)
    (hP : P.IsPrime) (hi : i ∉ I) (hdim : DimLE5 P (I.card + 1))
    (D : Poly5s) (hD : ∀ m ∈ D.support, m ∈ SupportSimplex5 (d i) (a i)) (hprop : D ∉ P)
    {ι : Type} (S : Finset ι) (C : ι → Ideal Poly5s) (w : ι → ℕ)
    (hinj : Set.InjOn C (S : Set ι))
    (hcomp : ∀ b ∈ S, ∃ hm : (P ⊔ Ideal.span {D}).IsMinimalPrime (C b),
      (w b : ℕ∞) ≤ LengthAt5 (P ⊔ Ideal.span {D}) (C b) hm.isPrime) :
    (∑ b ∈ S, (w b : ℚ) * mixedDeg5Simplex d a (C b) I) ≤ mixedDeg5Simplex d a P (insert i I) := by
  let _ := hP
  have hreg : IsLeftRegular (Ideal.Quotient.mk P D) :=
    IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hprop)
  exact (cycleComparison_poly5_gen le_rfl (familySimplex5 d a) (zero_mem_familySimplex5 d a)
    (coords_familySimplex5 hd ha) (P ⊔ Ideal.span {D}) I (dimLE5_after_section hreg hdim)
    S C w hinj hcomp).trans (properCut5Simplex_poly5 d a P I i hi hdim D hD hreg)

lemma mixedDeg5Simplex_pointKer5 (d a : Fin 5 → ℕ) (pt : Fin 5 → BaseField) :
    mixedDeg5Simplex d a (pointKer5 pt) ∅ = 1 := by
  unfold mixedDeg5Simplex; rw [Finset.image_empty]
  exact mixedDegree6_pointKer5_empty 1 (familySimplex5 d a) (zero_mem_familySimplex5 d a) pt

/-! ### Section 6: Six-Variable `Poly6` Intersection Engine (`up6`, `Size6`, `layers6`, `md6`) -/

/-- Ring homomorphism `up6 : Poly6 →+* GeoJets6` mapping `Poly5s` into slots `0..4` and `v ↦ X 5`. -/
def up6 : Poly6 →+* GeoJets6 :=
  Polynomial.eval₂RingHom toGeo6 (MvPolynomial.X (5 : Fin 6))

/-- Six-variable cap predicate `Size6 F c h`: `v`-degree `≤ h` and every `v`-coefficient has `HasCap5 _ c`. -/
def Size6 (F : Poly6) (c : Class5) (h : ℕ) : Prop :=
  F.natDegree ≤ h ∧ ∀ j, HasCap5 (F.coeff j) c

/-- 6-scaled `Poly6` family `layers6 cs h i = Support5BJ6 (6 * cs i) + (6 * h i) • lastSlotSet6`. -/
def layers6 (cs : Fin 6 → Class5) (h : Fin 6 → ℕ) : Family6 :=
  fun i => Support5BJ6 (scaleClass5 6 (cs i)) + (6 * h i) • lastSlotSet6

instance instFiniteLayers6 (cs : Fin 6 → Class5) (h : Fin 6 → ℕ) (i : Fin 6) :
    Finite (layers6 cs h i) :=
  ((Support5BJ6_finite _).add (lastSlotSet6_nsmul_finite _)).to_subtype

lemma zero_mem_layers6 (cs : Fin 6 → Class5) (h : Fin 6 → ℕ) (i : Fin 6) :
    (0 : Exponent6) ∈ layers6 cs h i :=
  ⟨0, zero_mem_Support5BJ6 _, 0, zero_mem_nsmul_lastSlotSet6 _, add_zero 0⟩

/-- Six-variable mixed degree `md6` on `GeoJets6` (lifting `FiveCycle7044.md` to Order-3 `Poly6`). -/
def md6 (cs : Fin 6 → Class5) (h : Fin 6 → ℕ) (P : Ideal GeoJets6) (I : Finset (Fin 6)) : ℚ :=
  mixedDegree6 6 (layers6 cs h) P I

lemma up6_support_mem_layers6 {cs : Fin 6 → Class5} {h : Fin 6 → ℕ} {i : Fin 6} {F : Poly6}
    (hF : Size6 F (cs i) (h i)) :
    (∀ m ∈ (up6 F).support, m ∈ layers6 cs h i) ∧
    (∀ m ∈ ((up6 F) ^ 6).support, m ∈ layers6 cs h i) := by
  have h1 : ∀ m ∈ (up6 F).support, m ∈ Support5BJ6 (cs i) + (h i) • lastSlotSet6 := by
    intro m hm
    rw [F.as_sum_range_C_mul_X_pow, map_sum] at hm
    obtain ⟨j, hj, hmj⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
    have hjle : j ≤ h i := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hF.1
    rw [map_mul, map_pow] at hmj
    have hC : up6 (Polynomial.C (F.coeff j)) = toGeo6 (F.coeff j) := Polynomial.eval₂_C _ _
    have hX : up6 Polynomial.X = MvPolynomial.X (5 : Fin 6) := Polynomial.eval₂_X _ _
    rw [hC, hX, MvPolynomial.X_pow_eq_monomial] at hmj
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hmj)
    have hb_eq : b = Finsupp.single (5 : Fin 6) j :=
      Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)
    subst hb_eq
    have ha' : a ∈ Support5BJ6 (cs i) := by
      change a ∈ (MvPolynomial.rename Fin.castSucc (MvPolynomial.map (algebraMap BaseField GeoField) (F.coeff j))).support at ha
      rw [MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 5)] at ha
      obtain ⟨m5, hm5, rfl⟩ := Finset.mem_image.mp ha
      exact ⟨m5, Support5Cap_subset_BJ _ _ _ _ _ (hF.2 j m5 (MvPolynomial.support_map_subset _ _ hm5)), rfl⟩
    exact Set.add_mem_add ha' ((mem_nsmul_lastSlotSet6_iff (h i) _).mpr ⟨j, hjle, rfl⟩)
  have hpow (k : ℕ) : ∀ m ∈ ((up6 F) ^ k).support,
      m ∈ Support5BJ6 (scaleClass5 k (cs i)) + (k * h i) • lastSlotSet6 := by
    induction k with
    | zero =>
      intro m hm; simp only [pow_zero] at hm
      have hm0 : m = 0 := Finset.mem_singleton.mp (MvPolynomial.support_C_subset hm)
      subst hm0; exact ⟨0, zero_mem_Support5BJ6 _, 0, zero_mem_nsmul_lastSlotSet6 _, add_zero 0⟩
    | succ k ih =>
      intro m hm; rw [pow_succ] at hm
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
      obtain ⟨_, ⟨a1, ha1, rfl⟩, b1, hb1, rfl⟩ := ih u hu
      obtain ⟨_, ⟨a2, ha2, rfl⟩, b2, hb2, rfl⟩ := h1 v hv
      obtain ⟨j1, hj1, rfl⟩ := (mem_nsmul_lastSlotSet6_iff _ b1).mp hb1
      obtain ⟨j2, hj2, rfl⟩ := (mem_nsmul_lastSlotSet6_iff _ b2).mp hb2
      have hre : emb56Exp a1 + Finsupp.single (5 : Fin 6) j1 + (emb56Exp a2 + Finsupp.single (5 : Fin 6) j2) =
          emb56Exp (a1 + a2) + Finsupp.single (5 : Fin 6) (j1 + j2) := by
        rw [map_add, Finsupp.single_add]; ac_rfl
      rw [hre]
      refine Set.add_mem_add ⟨a1 + a2, ?_, rfl⟩
        ((mem_nsmul_lastSlotSet6_iff _ _).mpr ⟨j1 + j2, by rw [Nat.succ_mul]; omega, rfl⟩)
      simp only [Support5BJ, scaleClass5, scaleCap5, Set.mem_ofPred_eq, Finsupp.add_apply] at ha1 ha2 ⊢
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  refine ⟨fun m hm => ?_, hpow 6⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := h1 m hm
  obtain ⟨j, hj, rfl⟩ := (mem_nsmul_lastSlotSet6_iff _ b).mp hb
  exact Set.add_mem_add
    (Support5BJ6_mono (by
      rcases cs i with ⟨⟨b, j', c', d⟩, a'⟩
      simp only [leClass5, leCap5, scaleClass5, scaleCap5]
      exact ⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩) ha)
    ((mem_nsmul_lastSlotSet6_iff _ _).mpr ⟨j, by omega, rfl⟩)

lemma md6_nonneg (cs : Fin 6 → Class5) (h : Fin 6 → ℕ) (P : Ideal GeoJets6) (I : Finset (Fin 6))
    (hdim : DimLE6 P I.card) : 0 ≤ md6 cs h P I :=
  mixedDegree6_nonneg (by decide) (layers6 cs h) (zero_mem_layers6 cs h) P I hdim

theorem md6_properCut_poly6 (cs : Fin 6 → Class5) (h : Fin 6 → ℕ) (P : Ideal GeoJets6)
    (I : Finset (Fin 6)) (i : Fin 6) (hi : i ∉ I) (hdim : DimLE6 P (I.card + 1))
    (F : Poly6) (hF : Size6 F (cs i) (h i)) (hreg : IsLeftRegular (Ideal.Quotient.mk P (up6 F))) :
    md6 cs h (sectionIdeal6 P (up6 F)) I ≤ md6 cs h P (insert i I) := by
  obtain ⟨h1, h6⟩ := up6_support_mem_layers6 (cs := cs) (h := h) hF
  exact properCut6 (by decide) (layers6 cs h) (zero_mem_layers6 cs h) P I i hi hdim (up6 F) h1 h6 hreg

theorem md6_divisor_poly6 (cs : Fin 6 → Class5) (h : Fin 6 → ℕ)
    (hcoords : ∀ v : Fin 6, ∃ i, Finsupp.single v 1 ∈ layers6 cs h i)
    (P : Ideal GeoJets6) (I : Finset (Fin 6)) (i : Fin 6)
    (hP : P.IsPrime) (hi : i ∉ I) (hd : OfDim6 P (I.card + 1))
    (F : Poly6) (hF : Size6 F (cs i) (h i)) (hprop : up6 F ∉ P)
    {ι : Type} (S : Finset ι) (C : ι → Ideal GeoJets6) (w : ι → ℕ)
    (hinj : Set.InjOn C (S : Set ι)) (hcomp : ∀ a ∈ S, Component6 P (up6 F) (C a) (w a)) :
    (∑ a ∈ S, (w a : ℚ) * md6 cs h (C a) I) ≤ md6 cs h P (insert i I) := by
  obtain ⟨h1, h6⟩ := up6_support_mem_layers6 (cs := cs) (h := h) hF
  exact divisorBound6 (by decide) (layers6 cs h) (zero_mem_layers6 cs h) hcoords P I i hP hi hd
    (up6 F) h1 h6 hprop S C w hinj hcomp

/-- **Exact Ambient 6-Variable Intersection Formula (`md6_bot_eq_I6`):**
`md6 cs h ⊥ Finset.univ = I6 cs h` for every `Chamber5` tuple `cs : Fin 6 → Class5` and `h : Fin 6 → ℕ`. -/
theorem md6_bot_eq_I6 (cs : Fin 6 → Class5) (hc : ∀ i, Chamber5 (cs i).1) (h : Fin 6 → ℕ) :
    md6 cs h (⊥ : Ideal GeoJets6) Finset.univ = I6 cs h := by
  classical
  have hdiag6 (t : Grade6) : diagonalExponents6 (layers6 cs h) t =
      Support5BJ6 (scaleClass5 6
        ((∑ i : Fin 6, t i * (cs i).1.1,
          ∑ i : Fin 6, t i * (cs i).1.2.1,
          ∑ i : Fin 6, t i * (cs i).1.2.2.1,
          ∑ i : Fin 6, t i * (cs i).1.2.2.2),
         ∑ i : Fin 6, t i * (cs i).2)) +
      (6 * ∑ i : Fin 6, t i * h i) • lastSlotSet6 := by
    rw [diagonal_sum6]
    have hsplit : (∑ i : Fin 6, (t i) • layers6 cs h i) =
        (∑ i : Fin 6, (t i) • Support5BJ6 (scaleClass5 6 (cs i))) +
        (∑ i : Fin 6, (t i * (6 * h i)) • lastSlotSet6) := by
      have hterm : ∀ i : Fin 6, (t i) • layers6 cs h i =
          (t i) • Support5BJ6 (scaleClass5 6 (cs i)) + (t i * (6 * h i)) • lastSlotSet6 := fun i => by
        simp only [layers6, nsmul_add, ← mul_nsmul]; rw [mul_comm (6 * h i)]
      simp_rw [hterm]
      clear * -; simp only [Fin.sum_univ_six]; ac_rfl
    rw [hsplit]
    congr 1
    · have hsum : ∀ s : Finset (Fin 6),
          (∑ i ∈ s, (t i) • Support5BJ6 (scaleClass5 6 (cs i))) =
          Support5BJ6 (scaleClass5 6
            ((∑ i ∈ s, t i * (cs i).1.1, ∑ i ∈ s, t i * (cs i).1.2.1,
              ∑ i ∈ s, t i * (cs i).1.2.2.1, ∑ i ∈ s, t i * (cs i).1.2.2.2),
             ∑ i ∈ s, t i * (cs i).2)) := by
        intro s; induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          ext m; simp only [Set.mem_zero, Support5BJ6, scaleClass5, scaleCap5, mul_zero, Support5BJ_zero]
          exact ⟨fun h0 => ⟨0, rfl, by rw [h0]; exact map_zero emb56Exp⟩, fun ⟨a, ha, h0⟩ => by rw [← h0, ha]; exact map_zero emb56Exp⟩
        | insert i s hi ih =>
          rw [Finset.sum_insert hi, ih, Support5BJ6_nsmul_scale6 (hc i)]
          have hcs : Chamber5 (∑ j ∈ s, t j * (cs j).1.1, ∑ j ∈ s, t j * (cs j).1.2.1,
              ∑ j ∈ s, t j * (cs j).1.2.2.1, ∑ j ∈ s, t j * (cs j).1.2.2.2) :=
            Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (hc j)
          rw [Support5BJ6_add_scale6 (chamber5_scale (hc i) _) hcs]
          congr 2; simp only [addClass5, addCap5, scaleClass5, scaleCap5, Finset.sum_insert hi]
      exact hsum Finset.univ
    · rw [Finset.mul_sum]
      have hl : ∀ s : Finset (Fin 6), (∑ i ∈ s, (t i * (6 * h i)) • lastSlotSet6) =
          (∑ i ∈ s, 6 * (t i * h i)) • lastSlotSet6 := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | insert i s hi ih =>
          rw [Finset.sum_insert hi, Finset.sum_insert hi, ih, ← add_nsmul]
          congr 1; ring
      exact hl Finset.univ
  have hcard_prod (S : Set (Fin 5 →₀ ℕ)) [Finite S] (K : ℕ) :
      (emb56Exp '' S + K • lastSlotSet6).ncard = (K + 1) * S.ncard := by
    have hlast_eq : (5 : Fin 6) = Fin.last 5 := rfl
    let e : (S × Fin (K + 1)) ≃ ↥(emb56Exp '' S + K • lastSlotSet6) :=
      { toFun := fun p => ⟨emb56Exp p.1.1 + Finsupp.single (Fin.last 5) p.2.1,
          Set.add_mem_add ⟨p.1.1, p.1.2, rfl⟩ ((mem_nsmul_lastSlotSet6_iff K _).mpr ⟨p.2.1, Nat.le_of_lt_succ p.2.2, rfl⟩)⟩
        invFun := fun m =>
          (⟨Finsupp.equivFunOnFinite.symm fun i => m.1 i.castSucc, by
              obtain ⟨_, ⟨a, ha, rfl⟩, b, hb, heq⟩ := m.2
              obtain ⟨j, _, rfl⟩ := (mem_nsmul_lastSlotSet6_iff K b).mp hb
              have hback : (Finsupp.equivFunOnFinite.symm fun i => (emb56Exp a + Finsupp.single (5 : Fin 6) j) i.castSucc : Fin 5 →₀ ℕ) = a := by
                ext i
                change emb56Exp a i.castSucc + Finsupp.single (Fin.last 5) j i.castSucc = a i
                rw [emb56Exp_apply_castSucc, Finsupp.single_eq_of_ne (Fin.castSucc_ne_last i), add_zero]
              rw [← heq, hback]; exact ha⟩,
           ⟨m.1 (Fin.last 5), by
              obtain ⟨_, ⟨a, _, rfl⟩, b, hb, heq⟩ := m.2
              obtain ⟨j, hj, rfl⟩ := (mem_nsmul_lastSlotSet6_iff K b).mp hb
              have h5 : (emb56Exp a + Finsupp.single (5 : Fin 6) j) (Fin.last 5) = j := by
                change emb56Exp a (Fin.last 5) + Finsupp.single (Fin.last 5) j (Fin.last 5) = j
                rw [emb56Exp_apply_last, Finsupp.single_eq_same, zero_add]
              rw [← heq, h5]; exact Nat.lt_succ_of_le hj⟩)
        left_inv := fun ⟨⟨a, ha⟩, ⟨j, hj⟩⟩ => by
          apply Prod.ext
          · apply Subtype.ext; ext i
            change emb56Exp a i.castSucc + Finsupp.single (Fin.last 5) j i.castSucc = a i
            rw [emb56Exp_apply_castSucc, Finsupp.single_eq_of_ne (Fin.castSucc_ne_last i), add_zero]
          · apply Fin.ext
            change emb56Exp a (Fin.last 5) + Finsupp.single (Fin.last 5) j (Fin.last 5) = j
            rw [emb56Exp_apply_last, Finsupp.single_eq_same, zero_add]
        right_inv := fun ⟨m, hm⟩ => by
          apply Subtype.ext; ext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · change emb56Exp _ (Fin.last 5) + Finsupp.single (Fin.last 5) (m (Fin.last 5)) (Fin.last 5) = m (Fin.last 5)
            rw [emb56Exp_apply_last, Finsupp.single_eq_same, zero_add]
          · change emb56Exp _ j.castSucc + Finsupp.single (Fin.last 5) (m (Fin.last 5)) j.castSucc = m j.castSucc
            rw [emb56Exp_apply_castSucc, Finsupp.single_eq_of_ne (Fin.castSucc_ne_last j), add_zero]
            rfl }
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_congr e, Nat.card_prod, Nat.card_fin, mul_comm]
  let Bt : Form6 := ∑ i : Fin 6, MvPolynomial.C ((cs i).1.1 : ℚ) * MvPolynomial.X i
  let Jt : Form6 := ∑ i : Fin 6, MvPolynomial.C ((cs i).1.2.1 : ℚ) * MvPolynomial.X i
  let At : Form6 := ∑ i : Fin 6, MvPolynomial.C ((cs i).2 : ℚ) * MvPolynomial.X i
  let Ht : Form6 := ∑ i : Fin 6, MvPolynomial.C (h i : ℚ) * MvPolynomial.X i
  let Pamb : Form6 :=
    (6 * Ht + 1) * (6 * At + 1) *
      ((12 * Jt ^ 3 + 21 * Jt ^ 2 + 11 * Jt + 2) * (6 * Bt) -
        33 * Jt ^ 4 - 47 * Jt ^ 3 - 11 * Jt ^ 2 + 5 * Jt + 2) * MvPolynomial.C (1 / 2 : ℚ)
  have hline (U : Finset (Fin 6)) :
      MvPolynomial.affineHilbertPolynomial (diagonalIdeal6 (layers6 cs h) (⊥ : Ideal GeoJets6) (positiveDiagonal6 U)) =
        line6 (positiveDiagonal6 U) Pamb := by
    set t := positiveDiagonal6 U; symm
    refine MvPolynomial.eq_affineHilbertPolynomial_of_eval_eq (N₀ := 0) fun N _ => ?_
    have hq := quotient_image_finrank6
      (MvPolynomial.restrictTotalDegree (diagonalExponents6 (layers6 cs h) t) GeoField N)
      (diagonalIdeal6 (layers6 cs h) (⊥ : Ideal GeoJets6) t) (⊥ : Ideal GeoJets6)
      (MvPolynomial.monomialMap GeoField (diagonalExponents6 (layers6 cs h) t)) le_rfl (fun _ _ h => h)
    have haff := affine_image_gen (F := GeoField) (diagonalExponents6 (layers6 cs h) t)
      ⟨fun _ _ => 0, fun i _ => zero_mem_layers6 cs h i, by simp⟩ N
    have hfin : MvPolynomial.affineHilbertFunction (diagonalIdeal6 (layers6 cs h) (⊥ : Ideal GeoJets6) t) N =
        (diagonalExponents6 (layers6 cs h) (N • t)).ncard := by
      change Module.finrank GeoField ((MvPolynomial.restrictTotalDegree _ GeoField N).map
        (Ideal.Quotient.mkₐ GeoField _).toLinearMap) = _
      rw [hq, haff, ← diagonal_nsmul6]
      have hinj : Function.Injective (Ideal.Quotient.mkₐ GeoField (⊥ : Ideal GeoJets6)).toLinearMap := by
        rw [← LinearMap.ker_eq_bot]; ext x; simp [Ideal.Quotient.eq_zero_iff_mem]
      let W := MvPolynomial.restrictSupport GeoField (diagonalExponents6 (layers6 cs h) (N • t))
      have hfr := (LinearEquiv.ofInjective ((Ideal.Quotient.mkₐ GeoField (⊥ : Ideal GeoJets6)).toLinearMap.domRestrict W)
        (hinj.comp Subtype.val_injective)).finrank_eq
      rw [LinearMap.range_domRestrict] at hfr
      rw [← hfr, Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport GeoField _),
        Nat.card_coe_set_eq]
    rw [hfin, hdiag6 (N • t), Support5BJ6, hcard_prod, card_Support5BJ_eq, Nat.cast_mul, Nat.cast_mul, line6_eval]
    set sB : ℕ := ∑ i : Fin 6, (N • t) i * (cs i).1.1
    set sJ : ℕ := ∑ i : Fin 6, (N • t) i * (cs i).1.2.1
    set sA : ℕ := ∑ i : Fin 6, (N • t) i * (cs i).2
    set sH : ℕ := ∑ i : Fin 6, (N • t) i * h i
    have hch : sJ ≤ sB := Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hc i)
    have hehr := card_Support5BJ4_eq_mul6 (B := 6 * sB) (k := sJ) (Nat.mul_le_mul_left 6 hch)
    have hB : MvPolynomial.eval (fun j => ((N • t) j : ℚ)) Bt = (sB : ℚ) := by
      simp [Bt, sB, map_sum, mul_comm]
    have hJ : MvPolynomial.eval (fun j => ((N • t) j : ℚ)) Jt = (sJ : ℚ) := by
      simp [Jt, sJ, map_sum, mul_comm]
    have hA : MvPolynomial.eval (fun j => ((N • t) j : ℚ)) At = (sA : ℚ) := by
      simp [At, sA, map_sum, mul_comm]
    have hH : MvPolynomial.eval (fun j => ((N • t) j : ℚ)) Ht = (sH : ℚ) := by
      simp [Ht, sH, map_sum, mul_comm]
    simp only [Pamb, scaleClass5, scaleCap5, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one,
      MvPolynomial.eval_C, hB, hJ, hA, hH]
    have hehrQ : (2 : ℚ) * ((Support5BJ4 (6 * sB) (6 * sJ)).ncard : ℚ) =
        (12 * (sJ : ℚ) ^ 3 + 21 * (sJ : ℚ) ^ 2 + 11 * (sJ : ℚ) + 2) * (6 * (sB : ℚ)) -
        33 * (sJ : ℚ) ^ 4 - 47 * (sJ : ℚ) ^ 3 - 11 * (sJ : ℚ) ^ 2 + 5 * (sJ : ℚ) + 2 := by
      simpa [Nat.cast_mul] using hehr
    have hcastH : ((6 * sH + 1 : ℕ) : ℚ) = 6 * (sH : ℚ) + 1 := by push_cast; rfl
    have hcastA : ((6 * sA + 1 : ℕ) : ℚ) = 6 * (sA : ℚ) + 1 := by push_cast; rfl
    rw [hcastH, hcastA]
    linear_combination -(6 * (sH : ℚ) + 1) * (6 * (sA : ℚ) + 1) * (1 / 2 : ℚ) * hehrQ
  have hmix : md6 cs h (⊥ : Ideal GeoJets6) Finset.univ = Pamb.coeff (squarefree6 Finset.univ) / (6 : ℚ) ^ 6 := by
    unfold md6 mixedDegree6
    change (∑ J ∈ (Finset.univ : Finset (Fin 6)).powerset, (-1 : ℚ) ^ ((Finset.univ : Finset (Fin 6)).card - J.card) *
      (MvPolynomial.affineHilbertPolynomial (diagonalIdeal6 (layers6 cs h) (⊥ : Ideal GeoJets6) (positiveDiagonal6 J))).coeff
        (Finset.univ : Finset (Fin 6)).card) / (6 : ℚ) ^ (Finset.univ : Finset (Fin 6)).card = _
    simp_rw [hline]
    rw [cube_extract6, Finset.card_univ, Fintype.card_fin]
  rw [hmix]
  -- Extract degree-6 leading part `Ptop = 18 * Ht * At * (72 * Bt * Jt^3 - 33 * Jt^4)`
  let Ptop : Form6 := 18 * Ht * At * (72 * Bt * Jt ^ 3 - 33 * Jt ^ 4)
  have hB1 : Bt.totalDegree ≤ 1 := totalDegree_lin6_le _
  have hJ1 : Jt.totalDegree ≤ 1 := totalDegree_lin6_le _
  have hA1 : At.totalDegree ≤ 1 := totalDegree_lin6_le _
  have hH1 : Ht.totalDegree ≤ 1 := totalDegree_lin6_le _
  let Q4 : Form6 := (12 * Jt ^ 3 + 21 * Jt ^ 2 + 11 * Jt + 2) * (6 * Bt) -
    33 * Jt ^ 4 - 47 * Jt ^ 3 - 11 * Jt ^ 2 + 5 * Jt + 2
  let Q4top : Form6 := 72 * Bt * Jt ^ 3 - 33 * Jt ^ 4
  have hnat0 (n : ℕ) : (n : Form6).totalDegree ≤ 0 := by
    rw [← MvPolynomial.C_eq_natCast, MvPolynomial.totalDegree_C]
  have hQ4_deg : Q4.totalDegree ≤ 4 := by
    have hA : ((12 * Jt ^ 3 + 21 * Jt ^ 2 + 11 * Jt + 2) * (6 * Bt) : Form6).totalDegree ≤ 4 := by
      refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ?_ (totalDegree_natCast_mul_le6 6 hB1))
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ((MvPolynomial.totalDegree_add _ _).trans (max_le
        ((MvPolynomial.totalDegree_add _ _).trans (max_le
          (totalDegree_natCast_mul_le6 12 (totalDegree_pow_le_of_le_one hJ1 3))
          ((totalDegree_natCast_mul_le6 21 (totalDegree_pow_le_of_le_one hJ1 2)).trans (by omega))))
        ((totalDegree_natCast_mul_le6 11 hJ1).trans (by omega))))
        ((hnat0 2).trans (by omega)))
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ((MvPolynomial.totalDegree_add _ _).trans (max_le
      ((MvPolynomial.totalDegree_sub _ _).trans (max_le ((MvPolynomial.totalDegree_sub _ _).trans (max_le
        ((MvPolynomial.totalDegree_sub _ _).trans (max_le hA
          (totalDegree_natCast_mul_le6 33 (totalDegree_pow_le_of_le_one hJ1 4))))
        ((totalDegree_natCast_mul_le6 47 (totalDegree_pow_le_of_le_one hJ1 3)).trans (by omega))))
        ((totalDegree_natCast_mul_le6 11 (totalDegree_pow_le_of_le_one hJ1 2)).trans (by omega))))
      ((totalDegree_natCast_mul_le6 5 hJ1).trans (by omega))))
      ((hnat0 2).trans (by omega)))
  have hQ4lo_deg : (Q4 - Q4top).totalDegree ≤ 3 := by
    have heq : Q4 - Q4top = 126 * Bt * Jt ^ 2 + 66 * Bt * Jt + 12 * Bt - 47 * Jt ^ 3 - 11 * Jt ^ 2 + 5 * Jt + 2 := by
      have hpoly (b j : Form6) :
          ((12 * j ^ 3 + 21 * j ^ 2 + 11 * j + 2) * (6 * b) - 33 * j ^ 4 - 47 * j ^ 3 - 11 * j ^ 2 + 5 * j + 2) -
          (72 * b * j ^ 3 - 33 * j ^ 4) =
          126 * b * j ^ 2 + 66 * b * j + 12 * b - 47 * j ^ 3 - 11 * j ^ 2 + 5 * j + 2 := by ring
      exact hpoly Bt Jt
    rw [heq]
    have hmul {p q : Form6} {a b : ℕ} (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ b) :
        (p * q).totalDegree ≤ a + b := (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hp hq)
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ((MvPolynomial.totalDegree_add _ _).trans (max_le
      ((MvPolynomial.totalDegree_sub _ _).trans (max_le ((MvPolynomial.totalDegree_sub _ _).trans (max_le
        ((MvPolynomial.totalDegree_add _ _).trans (max_le ((MvPolynomial.totalDegree_add _ _).trans (max_le
          ((hmul (a := 1) (b := 2) (totalDegree_natCast_mul_le6 126 hB1) (totalDegree_pow_le_of_le_one hJ1 2)).trans (by omega))
          ((hmul (a := 1) (b := 1) (totalDegree_natCast_mul_le6 66 hB1) hJ1).trans (by omega))))
          ((totalDegree_natCast_mul_le6 12 hB1).trans (by omega))))
        ((totalDegree_natCast_mul_le6 47 (totalDegree_pow_le_of_le_one hJ1 3)).trans (by omega))))
        ((totalDegree_natCast_mul_le6 11 (totalDegree_pow_le_of_le_one hJ1 2)).trans (by omega))))
      ((totalDegree_natCast_mul_le6 5 hJ1).trans (by omega))))
      ((hnat0 2).trans (by omega)))
  have hlo6 : (Pamb - Ptop).totalDegree ≤ 5 := by
    have heq : Pamb - Ptop = MvPolynomial.C (1 / 2 : ℚ) *
        (36 * Ht * At * (Q4 - Q4top) + (6 * Ht + 6 * At + 1) * Q4) := by
      have hpoly (x y q qt : Form6) :
          (6 * x + 1) * (6 * y + 1) * q * MvPolynomial.C (1 / 2 : ℚ) - 18 * x * y * qt =
          MvPolynomial.C (1 / 2 : ℚ) * (36 * x * y * (q - qt) + (6 * x + 6 * y + 1) * q) := by
        have h2 : (MvPolynomial.C (1 / 2 : ℚ) : Form6) * 2 = 1 := by
          rw [(map_ofNat (MvPolynomial.C : ℚ →+* Form6) 2).symm, ← map_mul]; norm_num
        linear_combination 18 * x * y * qt * h2
      exact hpoly Ht At Q4 Q4top
    rw [heq]
    refine (totalDegree_C_mul_le6 _ _).trans ((MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_))
    · have h1 : (36 * Ht * At : Form6).totalDegree ≤ 2 :=
        (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_natCast_mul_le6 36 hH1) hA1)
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add h1 hQ4lo_deg)
    · have h1 : (6 * Ht + 6 * At + 1 : Form6).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_add _ _).trans (max_le
          ((MvPolynomial.totalDegree_add _ _).trans (max_le
            (totalDegree_natCast_mul_le6 6 hH1) (totalDegree_natCast_mul_le6 6 hA1))) (by simp))
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add h1 hQ4_deg)
  have hceq : Pamb.coeff (squarefree6 Finset.univ) = Ptop.coeff (squarefree6 Finset.univ) := by
    have hlt : (Pamb - Ptop).totalDegree < (squarefree6 (Finset.univ : Finset (Fin 6))).degree := by
      rw [squarefree6_degree]; simp; omega
    have h0 : (Pamb - Ptop).coeff (squarefree6 Finset.univ) = 0 :=
      MvPolynomial.coeff_eq_zero_of_totalDegree_lt hlt
    rw [MvPolynomial.coeff_sub, sub_eq_zero] at h0; exact h0
  rw [hceq]
  -- Decompose `Ptop = ∑ i : Fin 6, C (18 * h i) * X i * (At * Q4top)` so slot `i` pulls out!
  have hPtop_sum : Ptop = ∑ i : Fin 6, MvPolynomial.C (18 * (h i : ℚ)) * MvPolynomial.X i * (At * Q4top) := by
    have hPtop_def : Ptop = 18 * Ht * (At * Q4top) := by
      have hpoly (x y z : Form6) : 18 * x * y * z = 18 * x * (y * z) := by ring
      exact hpoly Ht At Q4top
    rw [hPtop_def]
    dsimp only [Ht]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, (map_ofNat (MvPolynomial.C : ℚ →+* Form6) 18).symm]; ring
  rw [hPtop_sum, MvPolynomial.coeff_sum, Finset.sum_div]
  unfold I6
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsf_split : squarefree6 (Finset.univ : Finset (Fin 6)) =
      squarefree6 (Finset.univ.erase i) + Finsupp.single i 1 := by
    have h1 := squarefree6_insert (Finset.notMem_erase i (Finset.univ : Finset (Fin 6)))
    rw [Finset.insert_erase (Finset.mem_univ i)] at h1
    exact h1
  have hXmul : (MvPolynomial.C (18 * (h i : ℚ)) * MvPolynomial.X i * (At * Q4top)).coeff (squarefree6 Finset.univ) =
      18 * (h i : ℚ) * (At * Q4top).coeff (squarefree6 (Finset.univ.erase i)) := by
    rw [mul_assoc, MvPolynomial.coeff_C_mul, mul_comm (MvPolynomial.X i), hsf_split,
      MvPolynomial.coeff_mul_X]
  rw [hXmul]
  let sub5 : Fin 5 → Class5 := fun j => cs (i.succAbove j)
  let Bt5 : Form6 := ∑ j : Fin 5, MvPolynomial.C ((sub5 j).1.1 : ℚ) * MvPolynomial.X (i.succAbove j)
  let Jt5 : Form6 := ∑ j : Fin 5, MvPolynomial.C ((sub5 j).1.2.1 : ℚ) * MvPolynomial.X (i.succAbove j)
  let At5 : Form6 := ∑ j : Fin 5, MvPolynomial.C ((sub5 j).2 : ℚ) * MvPolynomial.X (i.succAbove j)
  let killI : Form6 →+* Form6 := MvPolynomial.eval₂Hom MvPolynomial.C (fun k => if k = i then 0 else MvPolynomial.X k)
  have hkill_coeff (p : Form6) {m : Grade6} (hm : m i = 0) : (killI p).coeff m = p.coeff m := by
    induction p using MvPolynomial.induction_on' with
    | monomial b r =>
      by_cases hbi : b i = 0
      · have hkb : killI (MvPolynomial.monomial b r) = MvPolynomial.monomial b r := by
          dsimp only [killI]; rw [MvPolynomial.eval₂Hom_monomial, MvPolynomial.monomial_eq]
          congr 1; refine Finsupp.prod_congr fun k hk => ?_
          have hki : k ≠ i := fun h => (Finsupp.mem_support_iff.mp hk) (by rw [h]; exact hbi)
          simp [hki]
        rw [hkb]
      · have hkb : killI (MvPolynomial.monomial b r) = 0 := by
          dsimp only [killI]; rw [MvPolynomial.eval₂Hom_monomial]
          have h0 : b.prod (fun k e => (if k = i then (0 : Form6) else MvPolynomial.X k) ^ e) = 0 := by
            rw [Finsupp.prod]
            refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hbi) ?_
            simp [zero_pow hbi]
          rw [h0, mul_zero]
        rw [hkb, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_monomial,
          ite_eq_right (fun h => hbi (by rw [h]; exact hm))]
    | add p q hp hq => simp [map_add, hp, hq]
  have hkill_sum (f : Fin 6 → ℚ) :
      killI (∑ k : Fin 6, MvPolynomial.C (f k) * MvPolynomial.X k) =
        ∑ j : Fin 5, MvPolynomial.C (f (i.succAbove j)) * MvPolynomial.X (i.succAbove j) := by
    rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have h0 : killI (MvPolynomial.C (f i) * MvPolynomial.X i) = 0 := by simp [killI]
    rw [h0, zero_add]
    have her : (Finset.univ.erase i : Finset (Fin 6)) = Finset.univ.image i.succAbove := by
      ext k; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
      exact ⟨fun h => Fin.exists_succAbove_eq h, fun ⟨j, hj⟩ => hj ▸ Fin.succAbove_ne i j⟩
    rw [her, Finset.sum_image (fun _ _ _ _ h => Fin.succAbove_right_injective h)]
    exact Finset.sum_congr rfl fun j _ => by simp [killI, Fin.succAbove_ne i j]
  have hmi0 : squarefree6 (Finset.univ.erase i) i = 0 := by simp [squarefree6_apply]
  have hkill_At : killI At = At5 := hkill_sum (fun k => ((cs k).2 : ℚ))
  have hkill_Bt : killI Bt = Bt5 := hkill_sum (fun k => ((cs k).1.1 : ℚ))
  have hkill_Jt : killI Jt = Jt5 := hkill_sum (fun k => ((cs k).1.2.1 : ℚ))
  have hkill_eq : (At * Q4top).coeff (squarefree6 (Finset.univ.erase i)) =
      (At5 * (72 * Bt5 * Jt5 ^ 3 - 33 * Jt5 ^ 4)).coeff (squarefree6 (Finset.univ.erase i)) := by
    rw [← hkill_coeff _ hmi0]
    have hQ : killI (At * Q4top) = At5 * (72 * Bt5 * Jt5 ^ 3 - 33 * Jt5 ^ 4) := by
      dsimp only [Q4top]
      rw [map_mul, map_sub, map_mul, map_mul, map_pow, map_mul, map_pow,
        map_ofNat, map_ofNat, hkill_At, hkill_Bt, hkill_Jt]
    rw [hQ]
  rw [hkill_eq]
  have h5eval : 3 * (At5 * (72 * Bt5 * Jt5 ^ 3 - 33 * Jt5 ^ 4)).coeff (squarefree6 (Finset.univ.erase i)) =
      (6 : ℚ) ^ 5 * I5Tuple sub5 := by
    let fInv : Fin 6 → Fin 6 := Fin.lastCases i i.succAbove
    have hfInv_bij : Function.Bijective fInv := by
      constructor
      · intro a b hab
        refine Fin.lastCases (fun b => Fin.lastCases (fun _ => rfl) (fun j h => by
          simp only [fInv, Fin.lastCases_last, Fin.lastCases_castSucc] at h
          exact (Fin.succAbove_ne i j h.symm).elim) b) (fun j1 b => Fin.lastCases (fun h => by
          simp only [fInv, Fin.lastCases_last, Fin.lastCases_castSucc] at h
          exact (Fin.succAbove_ne i j1 h).elim) (fun j2 h => by
          simp only [fInv, Fin.lastCases_castSucc] at h
          exact congrArg Fin.castSucc (Fin.succAbove_right_injective h)) b) a b hab
      · intro k
        by_cases hk : k = i
        · exact ⟨Fin.last 5, by change Fin.lastCases i i.succAbove (Fin.last 5) = k; rw [Fin.lastCases_last, hk]⟩
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
          exact ⟨j.castSucc, by simp [fInv]⟩
    let eI : Fin 6 ≃ Fin 6 := (Equiv.ofBijective fInv hfInv_bij).symm
    have heI_symm_last : eI.symm (Fin.last 5) = i := by
      change fInv (Fin.last 5) = i; exact Fin.lastCases_last
    have heI_symm_cast : ∀ j : Fin 5, eI.symm j.castSucc = i.succAbove j := fun j => by
      change fInv j.castSucc = i.succAbove j; exact Fin.lastCases_castSucc j
    have heI_succAbove : ∀ j : Fin 5, eI (i.succAbove j) = j.castSucc := fun j => by
      rw [← heI_symm_cast j]; exact eI.apply_symm_apply j.castSucc
    have hren : MvPolynomial.rename eI (3 * At5 * (72 * Bt5 * Jt5 ^ 3 - 33 * Jt5 ^ 4)) =
        3 * (∑ j : Fin 5, MvPolynomial.C ((sub5 j).2 : ℚ) * MvPolynomial.X j.castSucc) *
          (72 * (∑ j : Fin 5, MvPolynomial.C ((sub5 j).1.1 : ℚ) * MvPolynomial.X j.castSucc) *
            (∑ j : Fin 5, MvPolynomial.C ((sub5 j).1.2.1 : ℚ) * MvPolynomial.X j.castSucc) ^ 3 -
           33 * (∑ j : Fin 5, MvPolynomial.C ((sub5 j).1.2.1 : ℚ) * MvPolynomial.X j.castSucc) ^ 4) := by
      have hr_sum (f : Fin 5 → ℚ) :
          MvPolynomial.rename eI (∑ j : Fin 5, MvPolynomial.C (f j) * MvPolynomial.X (i.succAbove j)) =
            ∑ j : Fin 5, MvPolynomial.C (f j) * MvPolynomial.X j.castSucc := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X, heI_succAbove]
      have hrA := hr_sum (fun j => ((sub5 j).2 : ℚ))
      have hrB := hr_sum (fun j => ((sub5 j).1.1 : ℚ))
      have hrJ := hr_sum (fun j => ((sub5 j).1.2.1 : ℚ))
      rw [map_mul, map_mul, map_sub, map_mul, map_mul, map_pow, map_mul, map_pow,
        map_ofNat, map_ofNat, map_ofNat]
      exact congrArg₂ (· * ·) (congrArg (3 * ·) hrA)
        (congrArg₂ (· - ·) (congrArg₂ (· * ·) (congrArg (72 * ·) hrB) (congrArg (· ^ 3) hrJ))
          (congrArg (33 * ·) (congrArg (· ^ 4) hrJ)))
    have hcoeff_ren : (3 * At5 * (72 * Bt5 * Jt5 ^ 3 - 33 * Jt5 ^ 4)).coeff (squarefree6 (Finset.univ.erase i)) =
        (MvPolynomial.rename eI (3 * At5 * (72 * Bt5 * Jt5 ^ 3 - 33 * Jt5 ^ 4))).coeff
          (squarefree6 (Finset.univ.image Fin.castSucc)) := by
      have hmap_sf : Finsupp.mapDomain eI (squarefree6 (Finset.univ.erase i)) =
          squarefree6 (Finset.univ.image Fin.castSucc) := by
        ext k
        have heq : (Finsupp.mapDomain eI (squarefree6 (Finset.univ.erase i))) k =
            squarefree6 (Finset.univ.erase i) (eI.symm k) := by
          rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum_fintype _ _ (fun _ => by simp),
            Finset.sum_eq_single (eI.symm k)]
          · simp
          · intro b _ hb
            rw [Finsupp.single_apply, ite_eq_right]
            intro he; exact hb (eI.injective (he.trans (eI.apply_symm_apply k).symm))
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [heq, squarefree6_apply, squarefree6_apply]
        refine Fin.lastCases ?_ (fun j => ?_) k
        · rw [heI_symm_last]
          have hne : Fin.last 5 ∉ (Finset.univ : Finset (Fin 5)).image Fin.castSucc := by
            simp
          have hni : i ∉ (Finset.univ : Finset (Fin 6)).erase i := Finset.notMem_erase i _
          rw [ite_eq_right hni, ite_eq_right hne]
        · rw [heI_symm_cast]
          have hmem : j.castSucc ∈ (Finset.univ : Finset (Fin 5)).image Fin.castSucc :=
            Finset.mem_image_of_mem _ (Finset.mem_univ j)
          have hmem' : i.succAbove j ∈ (Finset.univ : Finset (Fin 6)).erase i :=
            Finset.mem_erase.mpr ⟨Fin.succAbove_ne i j, Finset.mem_univ _⟩
          rw [ite_eq_left hmem', ite_eq_left hmem]
      rw [← hmap_sf, MvPolynomial.coeff_rename_mapDomain _ eI.injective]
    have hmul3 : 3 * (At5 * (72 * Bt5 * Jt5 ^ 3 - 33 * Jt5 ^ 4)).coeff (squarefree6 (Finset.univ.erase i)) =
        (3 * At5 * (72 * Bt5 * Jt5 ^ 3 - 33 * Jt5 ^ 4)).coeff (squarefree6 (Finset.univ.erase i)) := by
      have heq3 : (3 : Form6) * At5 * (72 * Bt5 * Jt5 ^ 3 - 33 * Jt5 ^ 4) =
          MvPolynomial.C (3 : ℚ) * (At5 * (72 * Bt5 * Jt5 ^ 3 - 33 * Jt5 ^ 4)) := by
        rw [(map_ofNat (MvPolynomial.C : ℚ →+* Form6) 3).symm, mul_assoc]
      rw [heq3, MvPolynomial.coeff_C_mul]
    rw [hmul3, hcoeff_ren, hren]
    exact coeff_Ptop5_eq_I5Tuple sub5
  have hdiv : 18 * (h i : ℚ) * (At5 * (72 * Bt5 * Jt5 ^ 3 - 33 * Jt5 ^ 4)).coeff (squarefree6 (Finset.univ.erase i)) /
      (6 : ℚ) ^ 6 = (h i : ℚ) * I5Tuple sub5 := by
    have hmul6 : 18 * (h i : ℚ) * (At5 * (72 * Bt5 * Jt5 ^ 3 - 33 * Jt5 ^ 4)).coeff (squarefree6 (Finset.univ.erase i)) =
        6 * (h i : ℚ) * (3 * (At5 * (72 * Bt5 * Jt5 ^ 3 - 33 * Jt5 ^ 4)).coeff (squarefree6 (Finset.univ.erase i))) := by ring
    rw [hmul6, h5eval]; ring
  exact hdiv

end

end Koala7065.Bezout5Cap

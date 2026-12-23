import ProximityPrize.SubmissionLower.QuadJetBase7065
import ProximityPrize.SubmissionLower.Bezout5Cap7065
import ProximityPrize.SubmissionLower.ShiftedBasis7014
import ProximityPrize.SubmissionLower.Castelnuovo7000
import ProximityPrize.SubmissionLower.CoreMode1Hodge7014
import ProximityPrize.SubmissionLower.BezoutianSpan7000
import ProximityPrize.SubmissionLower.Bezoutian3Cap7000
import ProximityPrize.SubmissionLower.ZeroVertDiff7000
import ProximityPrize.SubmissionLower.ProofSlimWideChoice7054

set_option Elab.async false
set_option autoImplicit false

/-!
# Mode 1 Five-Cap Order-3 Isolated-Jet Curve Counting (`IsolatedJet33J7065.lean`)

Lifts `IsolatedJet22JSpec7014` / `IsolatedJet22J7014` from Order-2 (`Fin 3` jet variables `Y, Z, E`
over `K_X(z)`) to Order-3 (`Fin 4` jet variables `Y, Z, E, W` over `K_X(z)`), with 4D `vol4`
isolation & `Grow` and direct wiring into the untouched `CoreMode1Hodge7014` surface Hodge bound:

1. **Section 1 (Mode 1 Five-Cap Interface):**
   - `Poly4Z := MvPolynomial (Fin 4) RatZ`, `toPoly4Z : Poly5s ->+* Poly4Z`, `embed4`, `proj4`,
     and `isLocalization_poly4Z`.
   - `lamMode1_5 T k L0`, `Kcost1_5 T k L0`, `scaled_max_le_Kcost1_5` (matching `CoreMode1Hodge7014`
     and `IsolatedJet22JSpec7014` verbatim).
   - `IsolatedCurve33J_7065`, `filteredJet5` (supporting arbitrary coordinate drops `(keepZ, keepE, keepW)`),
     and parametric `IsolatedJet33JSpec7065 T h_cap ohLo ohHi` (covering `70.65`, `70.75`, and `71.00`).
2. **Section 2 (4D `vol4` Isolation & `Grow`):**
   - Exact 4D polytope volume `vol4 c := J5 c / 24`, 6-scaled Ehrhart lower bound
     `54 * J5 c < (count4 c : Q)` via `Bezout5Cap7065.card_Support5BJ4_eq_mul6`.
   - `exps4`, `room4`, `rows4`, `bound4` (codimension `4` in `Poly4Z`), `Cover4`, `cover_four`,
     `Cover4.replace_one`, `Chart4`, `charts4`, and `cover4` directly calling the polymorphic
     `Koala7054.Slim.Wide.rank` and `Koala7054.Slim.Grow`.
3. **Section 3 (Fast `4 x 4` Koszul-Syzygy Bezoutian Spanning & `CurveK5` / `deg5Cap` Bridge):**
   - Fast `4 x 4` Koszul syzygy determinant identity (via elementary 2-syzygies and row/column
     permutations), 4-variable divided differences `divDiff4`, `4 x 4` Bezoutian `bezoutian4`,
     and `support5BJ4_spans_of_isMinimalPrime` (`cap` sum `<= L0 + (4, 6)` on `(B, J)`).
   - Diamond-free function field `CurveK5 C hC`, `evalFX5`, `support5BJ4_spans_curveK5`,
     `poleDivOfSet5`, `poleDiv5Cap`, `affineHilbertPolynomial_coeff_one_support5BJ`,
     `poleDiv5Cap_deg_le_deg5Cap`, and `one_le_deg_poleDiv5Cap`.
4. **Section 4 (Order-3 Shifted Mobile System, Parametric `G = 0`, Core Mode 1 Wiring):**
   - `hasseDeriv3_natDegree_le`, `shiftedIndex5`, `linFormY5`, `shiftedGen5`,
     `shiftedGen5_span_eq_support5BJ_span`, `shiftedGen5_sup_val_eq_support5BJ`, and
     `branchB_shifted5_term_factor` reusing `Koala7014.ShiftedBasis.PopovBasis`.
   - Parametric `G = 0` bound `card_le_mode1_mul_deg_poleDiv5Cap_of_G_eq_zero` reusing
     `ZeroVertDiff7000.zero_vert_diff_node_dichotomy`.
   - Direct wiring into `CoreMode1Hodge7014.core_mode1_surface_bound` (zero edits to
     `CoreMode1Hodge7014.lean`) yielding `filtered_jet_7065` and `isolated_jet_33J_7065`.
-/

namespace Koala7065.IsolatedJet33J

noncomputable section

open scoped BigOperators Classical Polynomial Pointwise
open K1 (K)
open K1_14 (L liftPoly)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField RatZ)
open Koala7065.QuadJetBase (n7065 b7065 p7065 Poly5s Cap5 Chamber5 chamber5_scale addCap5 scaleCap5
  leCap5 unitCap5 Support5BJ4 Support5BJ zero_mem_Support5BJ4 zero_mem_Support5BJ
  Support5BJ4_finite Support5BJ_finite hasse3 jetPoint5)
open Koala7065.Bezout5Cap (J5 MV4 Support5BJ4_add_of_dvd6 Support5BJ_add_of_dvd6
  card_Support5BJ4_eq_mul6 deg5Cap)
open Bezoutian3Cap7000 (charP_L prime_p7000 ringChar_L charP_baseField charP_ratZ
  baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap baseFieldEquivRatFunc_X
  ratZEquivRatFunc ratZEquivRatFunc_algebraMap_poly ratZEquivRatFunc_algebraMap_base
  ratZEquivRatFunc_X ratZEquivK0Field ratZEquivK0Field_X ratZEquivK0Field_z
  exists_notMem_biUnion_of_infinite finrank_rrSpace_le_deg_add_constRank
  poly_coeff_one_eq_of_linear_sandwich)
open CurveRR7000 CurveRRConst7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceCanonical7000
  SurfaceInter7000 CurveFiberDeg7000 TameJung7000 Castelnuovo7000
open BranchContactCore7000 MobileSystem7000 CoreMode0Hodge7000 CoreMode1Hodge7014
open ZeroVertDiff7000 (zero_vert_diff_node_dichotomy)

/-- Four-variable Order-3 jet polynomial ring `K_X(z)[Y, Z, E, W]` (`0=Y, 1=Z, 2=E, 3=W`). -/
abbrev Poly4Z := MvPolynomial (Fin 4) RatZ

local instance : Field BaseField := inferInstance
local instance : CommRing Poly5s := inferInstance
local instance : CommRing Poly4Z := inferInstance
local instance : Infinite RatZ :=
  Infinite.of_injective _ (IsFractionRing.injective (Polynomial BaseField) RatZ)

/-! ## Section 1: Mode 1 Five-Cap Interface & `Poly5s -> Poly4Z` Localization -/

section Interface5Cap

/-- Localization homomorphism `Poly5s = K_X[Y, Z, E, W, z] ->+* K_X(z)[Y, Z, E, W] = Poly4Z`. -/
def toPoly4Z : Poly5s →+* Poly4Z :=
  MvPolynomial.eval₂Hom
    (MvPolynomial.C.comp (algebraMap BaseField RatZ))
    ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3,
      MvPolynomial.C (algebraMap (Polynomial BaseField) RatZ Polynomial.X)]

/-- Multiplicative submonoid of nonzero polynomials in `z = X 4` inside `Poly5s`. -/
def poly5SubmonoidZ : Submonoid Poly5s where
  carrier := {s | ∃ f : Polynomial BaseField, f ≠ 0 ∧ s = Polynomial.aeval (MvPolynomial.X (4 : Fin 5)) f}
  one_mem' := ⟨1, one_ne_zero, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, mul_ne_zero hf hg, by rw [map_mul]⟩

lemma toPoly4Z_C (r : BaseField) :
    toPoly4Z (MvPolynomial.C r) = MvPolynomial.C (algebraMap BaseField RatZ r) := by
  unfold toPoly4Z; rw [MvPolynomial.eval₂Hom_C]; rfl

lemma toPoly4Z_X_lt (i : Fin 4) :
    toPoly4Z (MvPolynomial.X i.castSucc) = MvPolynomial.X i := by
  fin_cases i <;> (unfold toPoly4Z; rw [MvPolynomial.eval₂Hom_X']; rfl)

lemma toPoly4Z_X4 :
    toPoly4Z (MvPolynomial.X (4 : Fin 5)) =
      MvPolynomial.C (algebraMap (Polynomial BaseField) RatZ Polynomial.X) := by
  unfold toPoly4Z; rw [MvPolynomial.eval₂Hom_X']; rfl

lemma toPoly4Z_aeval_X4 (f : Polynomial BaseField) :
    toPoly4Z (Polynomial.aeval (MvPolynomial.X (4 : Fin 5)) f) =
      MvPolynomial.C (algebraMap (Polynomial BaseField) RatZ f) := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
  | monomial n r =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, map_mul, map_pow, map_mul, map_pow, map_mul, map_pow]
    have hC : toPoly4Z (MvPolynomial.C r) =
        MvPolynomial.C (algebraMap (Polynomial BaseField) RatZ (Polynomial.C r)) := by
      rw [toPoly4Z_C]; rfl
    change toPoly4Z (MvPolynomial.C r) * toPoly4Z (MvPolynomial.X (4 : Fin 5)) ^ n = _
    rw [hC, toPoly4Z_X4]

/-- Embed a `Fin 4` jet exponent `(Y, Z, E, W)` into `Fin 5` with `z`-exponent `0`. -/
def embed4 (m : Fin 4 →₀ ℕ) : Fin 5 →₀ ℕ :=
  Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) +
    Finsupp.single 2 (m 2) + Finsupp.single 3 (m 3)

/-- Project a `Fin 5` exponent onto its first 4 coordinates `(0, 1, 2, 3)`. -/
def proj4 (m : Fin 5 →₀ ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) +
    Finsupp.single 2 (m 2) + Finsupp.single 3 (m 3)

private lemma eq_of_proj4_eq_of_apply4 {m m' : Fin 5 →₀ ℕ}
    (hproj : proj4 m' = proj4 m) (h4 : m' 4 = m 4) : m' = m := by
  ext i
  fin_cases i
  · have h0 := DFunLike.congr_fun hproj 0; simpa [proj4] using h0
  · have h1 := DFunLike.congr_fun hproj 1; simpa [proj4] using h1
  · have h2 := DFunLike.congr_fun hproj 2; simpa [proj4] using h2
  · have h3 := DFunLike.congr_fun hproj 3; simpa [proj4] using h3
  · exact h4

lemma toPoly4Z_monomial_embed4 (m : Fin 4 →₀ ℕ) :
    toPoly4Z (MvPolynomial.monomial (embed4 m) (1 : BaseField)) =
      MvPolynomial.monomial m (1 : RatZ) := by
  have h5 : (MvPolynomial.monomial (embed4 m) (1 : BaseField) : Poly5s) =
      MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 *
        MvPolynomial.X 2 ^ m 2 * MvPolynomial.X 3 ^ m 3 := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_five]
    simp [embed4]
  have h4 : (MvPolynomial.monomial m (1 : RatZ) : Poly4Z) =
      MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 *
        MvPolynomial.X 2 ^ m 2 * MvPolynomial.X 3 ^ m 3 := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_four]
  rw [h5, h4, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]
  change toPoly4Z (MvPolynomial.X (0 : Fin 4).castSucc) ^ m 0 *
      toPoly4Z (MvPolynomial.X (1 : Fin 4).castSucc) ^ m 1 *
      toPoly4Z (MvPolynomial.X (2 : Fin 4).castSucc) ^ m 2 *
      toPoly4Z (MvPolynomial.X (3 : Fin 4).castSucc) ^ m 3 = _
  rw [toPoly4Z_X_lt 0, toPoly4Z_X_lt 1, toPoly4Z_X_lt 2, toPoly4Z_X_lt 3]

private lemma toPoly4Z_monomial_eq (m : Fin 5 →₀ ℕ) (r : BaseField) :
    toPoly4Z (MvPolynomial.monomial m r) =
      MvPolynomial.monomial (proj4 m)
        (algebraMap (Polynomial BaseField) RatZ (Polynomial.monomial (m 4) r)) := by
  have hm_eq : (MvPolynomial.monomial m r : Poly5s) =
      MvPolynomial.C r * MvPolynomial.monomial (embed4 (proj4 m)) 1 *
        MvPolynomial.X (4 : Fin 5) ^ m 4 := by
    rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, map_one, one_mul,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_five, Fin.prod_univ_five]
    have h0 : embed4 (proj4 m) 0 = m 0 := by simp [embed4, proj4]
    have h1 : embed4 (proj4 m) 1 = m 1 := by simp [embed4, proj4]
    have h2 : embed4 (proj4 m) 2 = m 2 := by simp [embed4, proj4]
    have h3 : embed4 (proj4 m) 3 = m 3 := by simp [embed4, proj4]
    have h4 : embed4 (proj4 m) 4 = 0 := by simp [embed4]
    rw [h0, h1, h2, h3, h4, pow_zero, mul_one]; ring
  rw [hm_eq, map_mul, map_mul, map_pow, toPoly4Z_C, toPoly4Z_monomial_embed4, toPoly4Z_X4,
    ← map_pow, mul_comm (MvPolynomial.C _ * MvPolynomial.monomial (proj4 m) 1),
    ← mul_assoc, ← map_mul, MvPolynomial.C_mul_monomial, mul_one]
  congr 1
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, mul_comm]; rfl

lemma toPoly4Z_coeff_eq (p : Poly5s) (α : Fin 4 →₀ ℕ) :
    (toPoly4Z p).coeff α = algebraMap (Polynomial BaseField) RatZ
      (∑ m ∈ p.support.filter (fun m => proj4 m = α),
        Polynomial.monomial (m 4) (p.coeff m)) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum, map_sum]
  have hterm : ∀ m ∈ p.support,
      (toPoly4Z (MvPolynomial.monomial m (p.coeff m))).coeff α =
      if proj4 m = α then algebraMap (Polynomial BaseField) RatZ (Polynomial.monomial (m 4) (p.coeff m))
      else 0 := fun m _ => by
    rw [toPoly4Z_monomial_eq, MvPolynomial.coeff_monomial]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]

lemma toPoly4Z_injective : Function.Injective toPoly4Z := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  ext m
  by_contra hm_ne
  have hm_supp : m ∈ p.support := MvPolynomial.mem_support_iff.mpr hm_ne
  have h0 : (toPoly4Z p).coeff (proj4 m) = 0 := by rw [hp]; simp
  rw [toPoly4Z_coeff_eq] at h0
  have hpoly0 : (∑ m' ∈ p.support.filter (fun m' => proj4 m' = proj4 m),
      Polynomial.monomial (m' 4) (p.coeff m')) = 0 :=
    (map_eq_zero_iff _ (IsFractionRing.injective (Polynomial BaseField) RatZ)).mp h0
  have hc0 := congr_arg (fun q : Polynomial BaseField => q.coeff (m 4)) hpoly0
  rw [Polynomial.coeff_zero, ← Polynomial.lcoeff_apply, map_sum] at hc0
  have hterm : ∀ m' ∈ p.support.filter (fun m' => proj4 m' = proj4 m),
      Polynomial.lcoeff BaseField (m 4) (Polynomial.monomial (m' 4) (p.coeff m')) =
      if m' = m then p.coeff m else 0 := fun m' hm' => by
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
    by_cases hEq : m' = m
    · subst hEq; simp
    · have h4ne : m' 4 ≠ m 4 := fun h4 => hEq (eq_of_proj4_eq_of_apply4 (Finset.mem_filter.mp hm').2 h4)
      simp [h4ne, hEq]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hc0
  have hm_filt : m ∈ p.support.filter (fun m' => proj4 m' = proj4 m) :=
    Finset.mem_filter.mpr ⟨hm_supp, rfl⟩
  rw [ite_eq_left hm_filt] at hc0
  exact hm_ne hc0

/-- `Poly4Z` is the localization of `Poly5s` along `toPoly4Z` at `poly5SubmonoidZ`. -/
lemma isLocalization_poly4Z :
    letI : Algebra Poly5s Poly4Z := toPoly4Z.toAlgebra
    IsLocalization poly5SubmonoidZ Poly4Z := by
  let : Algebra Poly5s Poly4Z := toPoly4Z.toAlgebra
  refine
    { map_units := ?_
      surj := ?_
      exists_of_eq := ?_ }
  · rintro ⟨s, f, hf, rfl⟩
    change IsUnit (toPoly4Z (Polynomial.aeval (MvPolynomial.X 4) f))
    rw [toPoly4Z_aeval_X4]
    have hne : algebraMap (Polynomial BaseField) RatZ f ≠ 0 :=
      fun h0 => hf ((map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp h0)
    exact (IsUnit.mk0 _ hne).map MvPolynomial.C
  · intro g
    have hcoeff_clear : ∀ α : Fin 4 →₀ ℕ, ∃ (num den : Polynomial BaseField),
        den ≠ 0 ∧ g.coeff α * algebraMap (Polynomial BaseField) RatZ den =
          algebraMap (Polynomial BaseField) RatZ num := fun α => by
      obtain ⟨⟨num, ⟨den, hden⟩⟩, hEq⟩ :=
        IsLocalization.surj (nonZeroDivisors (Polynomial BaseField)) (g.coeff α)
      exact ⟨num, den, nonZeroDivisors.ne_zero hden, hEq⟩
    choose num den hden_ne hden_eq using hcoeff_clear
    let D : Polynomial BaseField := ∏ α ∈ g.support, den α
    have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun α _ => hden_ne α
    let s : poly5SubmonoidZ := ⟨Polynomial.aeval (MvPolynomial.X 4) D, D, hD_ne, rfl⟩
    let h_poly : Poly5s := ∑ α ∈ g.support,
      Polynomial.aeval (MvPolynomial.X 4) (num α * ∏ β ∈ g.support.erase α, den β) *
        MvPolynomial.monomial (embed4 α) 1
    refine ⟨⟨h_poly, s⟩, ?_⟩
    change g * toPoly4Z (Polynomial.aeval (MvPolynomial.X 4) D) = toPoly4Z h_poly
    rw [toPoly4Z_aeval_X4]
    conv_lhs => rw [g.as_sum]
    rw [Finset.sum_mul]
    dsimp only [h_poly]
    rw [map_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [map_mul, toPoly4Z_aeval_X4, toPoly4Z_monomial_embed4, MvPolynomial.C_mul_monomial, mul_one,
      mul_comm, MvPolynomial.C_mul_monomial]
    congr 1
    have hD_sp : D = den α * ∏ β ∈ g.support.erase α, den β :=
      (Finset.mul_prod_erase g.support den hα).symm
    rw [hD_sp, map_mul, map_mul, mul_comm (algebraMap _ _ (den α) * _), ← mul_assoc,
      mul_comm (g.coeff α), ← mul_comm (g.coeff α), hden_eq α]
  · intro x y hxy
    exact ⟨1, by simp [toPoly4Z_injective hxy]⟩

/-- Shifted-basis degree bound `lam = (n + k - 2 T) * (B - J) + k * J` matching `CoreMode1Hodge7014`. -/
def lamMode1_5 (T k : ℕ) (L0 : Cap5) : ℕ :=
  (n7065 + k - 2 * T) * (L0.1 - L0.2.1) + k * L0.2.1

/-- Core Mode 1 isolated-jet multiplier scaled by `10000`:
`ceil(10000 * max(89 / 10, 4 * (1 + eps) / eps^2))` where `eps = 1 - 1000 * lam / (129 * p7000)`. -/
def Kcost1_5 (T k : ℕ) (L0 : Cap5) : ℕ :=
  let lam : ℕ := lamMode1_5 T k L0
  let D : ℕ := 129 * p7000
  let num : ℕ := D - 1000 * lam
  max 89000 ((40000 * D * (D + num) + num * num - 1) / (num * num))

lemma scaled_max_le_Kcost1_5 (T k : ℕ) (L0 : Cap5)
    (heps : 1000 * lamMode1_5 T k L0 < 129 * p7000) :
    let ε : ℚ := 1 - (1000 * (lamMode1_5 T k L0 : ℚ)) / (129 * (p7000 : ℚ))
    (10000 : ℚ) * max (89 / 10 : ℚ) (4 * (1 + ε) / ε ^ 2) ≤ (Kcost1_5 T k L0 : ℚ) := by
  intro ε
  unfold Kcost1_5
  dsimp only
  set lam := lamMode1_5 T k L0
  set D : ℕ := 129 * p7000
  set num : ℕ := D - 1000 * lam
  have hnum_pos : 0 < num := by omega
  have hD_pos : (0 : ℚ) < (D : ℚ) := by
    change (0 : ℚ) < ((129 * 2130706433 : ℕ) : ℚ)
    norm_num
  have hnum_q : (num : ℚ) = (D : ℚ) - 1000 * (lam : ℚ) := by
    have hle : 1000 * lam ≤ D := le_of_lt heps
    have h1 : ((D - 1000 * lam : ℕ) : ℚ) = (D : ℚ) - ((1000 * lam : ℕ) : ℚ) := Nat.cast_sub hle
    simpa [num] using h1
  have hnum_pos_q : (0 : ℚ) < (num : ℚ) := Nat.cast_pos.mpr hnum_pos
  have hε_eq : ε = (num : ℚ) / (D : ℚ) := by
    dsimp only [ε]
    rw [show (129 * (p7000 : ℚ)) = (D : ℚ) by push_cast [D]; ring]
    rw [hnum_q]
    field_simp [ne_of_gt hD_pos]
    rfl
  rw [Nat.cast_max, mul_max_of_nonneg _ _ (by norm_num : (0 : ℚ) ≤ 10000)]
  refine max_le_max (by norm_num) ?_
  have hrhs_eq : (10000 : ℚ) * (4 * (1 + ε) / ε ^ 2) =
      ((40000 * D * (D + num) : ℕ) : ℚ) / ((num * num : ℕ) : ℚ) := by
    rw [hε_eq]
    push_cast
    field_simp [ne_of_gt hD_pos, ne_of_gt hnum_pos_q]
    ring
  rw [hrhs_eq]
  have hnn_pos : 0 < num * num := Nat.mul_pos hnum_pos hnum_pos
  have hceil : 40000 * D * (D + num) ≤
      ((40000 * D * (D + num) + num * num - 1) / (num * num)) * (num * num) := by
    have hdiv := Nat.div_add_mod (40000 * D * (D + num) + num * num - 1) (num * num)
    have hmod := Nat.mod_lt (40000 * D * (D + num) + num * num - 1) hnn_pos
    rw [mul_comm] at hdiv
    omega
  rw [div_le_iff₀ (Nat.cast_pos.mpr hnn_pos)]
  exact_mod_cast hceil

/-- Hypotheses of Mode 1 Five-Cap Order-3 isolated-jet curve counting for a 1-dimensional prime
`C <= K_X[Y, Z, E, W, z]` isolated generically by four 5-cap equations in `K_X(z)[Y, Z, E, W]`
whose `(B, J)` caps sum to at most `(L0.1 + 4, L0.2.1 + 6)`. -/
structure IsolatedCurve33J_7065 (T k : ℕ) (L0 : Cap5) (C : Ideal Poly5s) : Prop where
  isPrime : C.IsPrime
  chamber : Chamber5 L0
  cap_pos : 1 ≤ L0.1
  eps_pos : 1000 * lamMode1_5 T k L0 < 129 * p7000
  /-- `z = X 4` is transcendental over `K_X` modulo `C` (non-vertical / dominates `P^1_z`). -/
  dom_z : ∀ f : Polynomial BaseField, f ≠ 0 →
    Polynomial.aeval (MvPolynomial.X (4 : Fin 5)) f ∉ C
  /-- `Y = X 0` is transcendental over `K_X` modulo `C` (nonconstant value projection). -/
  dom_Y : ∀ f : Polynomial BaseField, f ≠ 0 →
    Polynomial.aeval (MvPolynomial.X (0 : Fin 5)) f ∉ C
  /-- `C` has finite generic fiber over `K_X(z)` of tame degree `1 <= d < p7000`. -/
  fin_over_z : Module.Finite RatZ (Poly4Z ⧸ C.map toPoly4Z)
  deg_pos : 1 ≤ Module.finrank RatZ (Poly4Z ⧸ C.map toPoly4Z)
  deg_lt_p : Module.finrank RatZ (Poly4Z ⧸ C.map toPoly4Z) < p7000
  /-- Four equations over `K_X(z)` with `Support5BJ4` supports summing to `<= (L0.1 + 4, L0.2.1 + 6)`
  isolating the generic point `C.map toPoly4Z` as a minimal prime. -/
  isolated :
    ∃ (s : Fin 4 → Cap5) (P : Fin 4 → Poly4Z),
      (∀ i, Chamber5 (s i)) ∧
      (s 0).1 + (s 1).1 + (s 2).1 + (s 3).1 ≤ L0.1 + 4 ∧
      (s 0).2.1 + (s 1).2.1 + (s 2).2.1 + (s 3).2.1 ≤ L0.2.1 + 6 ∧
      (∀ i, ∀ m ∈ (P i).support, m ∈ Support5BJ4 (s i).1 (s i).2.1) ∧
      (Ideal.span ({P 0, P 1, P 2, P 3} : Set Poly4Z)).IsMinimalPrime (C.map toPoly4Z)

/-- Filtered Order-3 jet point allowing unused derivative coordinates (`Z`, `E`, `W`) to be zeroed. -/
def filteredJet5 (keepZ keepE keepW : Bool) {h A : ℕ} {u del} (M : P1.ModelAt h u del)
    {Γ : Finset K} (F : P1.FamilyAt A M Γ) (γ : K) : Fin 5 → BaseField :=
  let ι := algebraMap (Polynomial L) BaseField
  let sL := liftPoly (F.scalar γ)
  ![ι sL,
    if keepZ then ι sL.derivative else 0,
    if keepE then ι (hasse2 sL) else 0,
    if keepW then ι (hasse3 sL) else 0,
    ι (Polynomial.C (algebraMap K L (M.label γ)))]

/-- Parametric Mode 1 Five-Cap Order-3 isolated-jet counting specification covering `70.65`,
`70.75`, and `71.00` uniformly. -/
def IsolatedJet33JSpec7065 (T h_cap : ℕ) (ohLo ohHi : ℤ) : Prop :=
  ∀ {u del} (M : P1.ModelAt h_cap u del) {Γ : Finset K}
    (F : P1.FamilyAt T M Γ),
    ohLo ≤ M.overhead → M.overhead ≤ ohHi →
    ∀ (L0 : Cap5) (C : Ideal Poly5s),
      IsolatedCurve33J_7065 T (b7065 + M.overhead.toNat) L0 C →
      ∀ (Γ_C : Finset K),
        Γ_C ⊆ Γ →
        (∀ γ ∈ Γ_C, ∀ f ∈ C, MvPolynomial.aeval (jetPoint5 M F γ) f = 0) →
        ((10000 * Γ_C.card : ℕ) : ℚ) ≤
          (Kcost1_5 T (b7065 + M.overhead.toNat) L0 : ℚ) * deg5Cap C L0

end Interface5Cap

/-! ## Section 2: 4D `vol4` Isolation & `Grow` in `Poly4Z` -/

section Vol4Isolation

open Koala7054.Slim (Grow finite_thick thick_mass)
open Koala7054.Slim.Wide (Wider)

/-- Euclidean 4D volume of the Order-3 polytope `Support5BJ4 c.1 c.2.1`: `vol4 c = J5 c / 24`. -/
def vol4 (c : Cap5) : ℚ := J5 c / 24

lemma J5_eq_24_mul_vol4 (c : Cap5) : J5 c = 24 * vol4 c := by
  unfold vol4; ring

/-- 6-scaled Order-3 exponent support `Support5BJ4 (6 * c.1) (6 * c.2.1)` with exact additivity. -/
def exps4 (c : Cap5) : Set (Fin 4 →₀ ℕ) := Support5BJ4 (6 * c.1) (6 * c.2.1)

/-- Lattice count of the 6-scaled 4D Order-3 polytope `exps4 c`. -/
def count4 (c : Cap5) : ℕ := (exps4 c).ncard

/-- Exact 4D volume lower bound from `Bezout5Cap7065.card_Support5BJ4_eq_mul6`:
`6^4 * vol4 c = 54 * J5 c < count4 c` for every chamber cap `c`. -/
theorem vol4_mul6_lt_count4 {c : Cap5} (hc : Chamber5 c) :
    54 * J5 c < (count4 c : ℚ) := by
  have h6 : 6 * c.2.1 ≤ 6 * c.1 := Nat.mul_le_mul_left 6 hc
  have hcard := card_Support5BJ4_eq_mul6 (B := 6 * c.1) (k := c.2.1) h6
  have hbc : (c.2.1 : ℚ) ≤ (c.1 : ℚ) := Nat.cast_le.mpr hc
  have hb0 : (0 : ℚ) ≤ (c.1 : ℚ) := Nat.cast_nonneg _
  have hj0 : (0 : ℚ) ≤ (c.2.1 : ℚ) := Nat.cast_nonneg _
  have hJ5 : J5 c = (24 * (c.1 : ℚ) * (c.2.1 : ℚ) ^ 3 - 11 * (c.2.1 : ℚ) ^ 4) / 36 := by
    unfold J5 MV4 Bezout5Cap.MV4Z; push_cast; ring
  have hrew : (2 * (count4 c : ℚ)) =
      (12 * (c.2.1 : ℚ) ^ 3 + 21 * (c.2.1 : ℚ) ^ 2 + 11 * (c.2.1 : ℚ) + 2) * (6 * (c.1 : ℚ)) -
        33 * (c.2.1 : ℚ) ^ 4 - 47 * (c.2.1 : ℚ) ^ 3 - 11 * (c.2.1 : ℚ) ^ 2 + 5 * (c.2.1 : ℚ) + 2 := by
    simpa [count4, exps4, Nat.cast_mul, Nat.cast_ofNat] using hcard
  have hdiff : 2 * ((count4 c : ℚ) - 54 * J5 c) =
      (126 * (c.1 : ℚ) - 47 * (c.2.1 : ℚ)) * (c.2.1 : ℚ) ^ 2 +
      (66 * (c.1 : ℚ) - 11 * (c.2.1 : ℚ)) * (c.2.1 : ℚ) +
      12 * (c.1 : ℚ) + 5 * (c.2.1 : ℚ) + 2 := by
    rw [hJ5]; linarith
  have h1 : 0 ≤ (126 * (c.1 : ℚ) - 47 * (c.2.1 : ℚ)) * (c.2.1 : ℚ) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have h2 : 0 ≤ (66 * (c.1 : ℚ) - 11 * (c.2.1 : ℚ)) * (c.2.1 : ℚ) :=
    mul_nonneg (by linarith) hj0
  linarith

/-- Unscaled 4D volume lower bound for 6-divisible chamber caps (`6 ∣ c.2.1`): `vol4 c < |Support5BJ4|`. -/
theorem vol4_lt_ncard_of_dvd6 {c : Cap5} (hc : Chamber5 c) (hdvd : 6 ∣ c.2.1) :
    vol4 c < ((Support5BJ4 c.1 c.2.1).ncard : ℚ) := by
  obtain ⟨k, hk⟩ := hdvd
  have h6 : 6 * k ≤ c.1 := hk ▸ hc
  have hcard := card_Support5BJ4_eq_mul6 (B := c.1) (k := k) h6
  have hbk : 6 * (k : ℚ) ≤ (c.1 : ℚ) := by exact_mod_cast h6
  have hk0 : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg _
  have hb0 : (0 : ℚ) ≤ (c.1 : ℚ) := Nat.cast_nonneg _
  have hvol : 2 * vol4 c = 12 * (k : ℚ) ^ 3 * (c.1 : ℚ) - 33 * (k : ℚ) ^ 4 := by
    unfold vol4 J5 MV4 Bezout5Cap.MV4Z; rw [hk]; push_cast; ring
  have hrew : (2 * ((Support5BJ4 c.1 c.2.1).ncard : ℚ)) =
      (12 * (k : ℚ) ^ 3 + 21 * (k : ℚ) ^ 2 + 11 * (k : ℚ) + 2) * (c.1 : ℚ) -
        33 * (k : ℚ) ^ 4 - 47 * (k : ℚ) ^ 3 - 11 * (k : ℚ) ^ 2 + 5 * (k : ℚ) + 2 := by
    rw [hk]; simpa [Nat.cast_mul, Nat.cast_ofNat] using hcard
  have hdiff : 2 * (((Support5BJ4 c.1 c.2.1).ncard : ℚ) - vol4 c) =
      (21 * (c.1 : ℚ) - 47 * (k : ℚ)) * (k : ℚ) ^ 2 +
      (11 * (c.1 : ℚ) - 11 * (k : ℚ)) * (k : ℚ) +
      2 * (c.1 : ℚ) + 5 * (k : ℚ) + 2 := by linarith
  have h1 : 0 ≤ (21 * (c.1 : ℚ) - 47 * (k : ℚ)) * (k : ℚ) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have h2 : 0 ≤ (11 * (c.1 : ℚ) - 11 * (k : ℚ)) * (k : ℚ) :=
    mul_nonneg (by linarith) hk0
  linarith

/-- `RatZ`-vector space of `Poly4Z` polynomials supported inside `exps4 c`. -/
def room4 (c : Cap5) : Submodule RatZ Poly4Z := MvPolynomial.restrictSupport RatZ (exps4 c)

lemma room4_iff {c : Cap5} {f : Poly4Z} :
    f ∈ room4 c ↔ ∀ m ∈ f.support, m ∈ exps4 c := Iff.rfl

lemma room4_le {c e : Cap5} (h : leCap5 c e) : room4 c ≤ room4 e := by
  intro f hf m hm
  have hmem := room4_iff.mp hf m hm
  simp only [exps4, Support5BJ4, Set.mem_ofPred_eq] at hmem ⊢
  exact ⟨by have := h.1; omega, by have := h.2.1; omega⟩

/-- Subspace of `room4 c` vanishing modulo `P`. -/
def rows4 (c : Cap5) (P : Ideal Poly4Z) : Submodule RatZ Poly4Z :=
  room4 c ⊓ P.restrictScalars RatZ

lemma finrank_room4 (c : Cap5) :
    Module.finrank RatZ (room4 c) = count4 c := by
  classical
  have hfin : (exps4 c).Finite := Support5BJ4_finite _ _
  let s := hfin.toFinset
  let b : s → room4 c := fun i =>
    ⟨MvPolynomial.monomial i.1 (1 : RatZ), by
      intro m hm
      have hEq : m = i.1 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
      exact hEq ▸ hfin.mem_toFinset.mp i.2⟩
  have hli : LinearIndependent RatZ b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hv := congr_arg (fun x : room4 c => x.1.coeff i.1) hg
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero,
      MvPolynomial.coeff_zero, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul] at hv
    rw [Finset.sum_eq_single i] at hv
    · simpa [b] using hv
    · intro j _ hji
      have hne : j.1 ≠ i.1 := fun h => hji (Subtype.ext h)
      simp [b, MvPolynomial.coeff_monomial, hne]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  have hsp : ⊤ ≤ Submodule.span RatZ (Set.range b) := by
    rintro ⟨f, hf⟩ _
    have hsum : (⟨f, hf⟩ : room4 c) = ∑ i ∈ f.support.attach,
        (f.coeff i.1) • b ⟨i.1, hfin.mem_toFinset.mpr (room4_iff.mp hf i.1 i.2)⟩ := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, b, MvPolynomial.smul_monomial,
        smul_eq_mul, mul_one]
      conv_lhs => rw [f.as_sum]
      exact (Finset.sum_attach f.support fun m => MvPolynomial.monomial m (f.coeff m)).symm
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  let bas : Module.Basis s RatZ (room4 c) := Module.Basis.mk hli hsp
  rw [Module.finrank_eq_card_basis bas, Fintype.card_coe, count4, ← Set.ncard_coe_finset,
    Set.Finite.coe_toFinset]

/-- Pigeonhole first nonzero equation in `rows4 e P` whenever `finrank (Poly4Z / P) < count4 e`. -/
lemma first_row4 {P : Ideal Poly4Z} [Module.Finite RatZ (Poly4Z ⧸ P)] {e : Cap5}
    (hn : Module.finrank RatZ (Poly4Z ⧸ P) < count4 e) :
    ∃ a ∈ rows4 e P, a ≠ 0 := by
  let l : room4 e →ₗ[RatZ] (Poly4Z ⧸ P) :=
    (Ideal.Quotient.mkₐ RatZ P).toLinearMap.comp (room4 e).subtype
  have hfin_room : FiniteDimensional RatZ (room4 e) := by
    have hfin : (exps4 e).Finite := Support5BJ4_finite _ _
    refine Module.Finite.of_fg_top ⟨hfin.toFinset.attach.image fun m =>
      ⟨MvPolynomial.monomial m.1 (1 : RatZ), fun a ha =>
        (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ha)) ▸
          hfin.mem_toFinset.mp m.2⟩, ?_⟩
    rw [eq_top_iff]; rintro ⟨f, hf⟩ _
    have hsum : (⟨f, hf⟩ : room4 e) = ∑ m ∈ f.support.attach,
        (f.coeff m.1) • (⟨MvPolynomial.monomial m.1 (1 : RatZ), fun a ha =>
          (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ha)) ▸
            room4_iff.mp hf m.1 m.2⟩ : room4 e) := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, MvPolynomial.smul_monomial,
        smul_eq_mul, mul_one]
      conv_lhs => rw [f.as_sum]
      exact (Finset.sum_attach f.support fun m => MvPolynomial.monomial m (f.coeff m)).symm
    rw [hsum]
    refine Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨⟨m.1, hfin.mem_toFinset.mpr (room4_iff.mp hf m.1 m.2)⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩)
  have hlt : Module.finrank RatZ (Poly4Z ⧸ P) < Module.finrank RatZ (room4 e) := by
    rwa [finrank_room4 e]
  have hker_ne : LinearMap.ker l ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective l := LinearMap.ker_eq_bot.mp hbot
    exact hlt.not_ge (LinearMap.finrank_le_finrank_of_injective hinj)
  obtain ⟨⟨a, ha⟩, hker, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨a, ⟨ha, Ideal.Quotient.eq_zero_iff_mem.mp hker⟩, fun h0 => hne (Subtype.ext h0)⟩

/-- Codimension bound predicate in `Poly4Z`: every prime `Q` with `I <= Q < P` has dimension `<= n`. -/
def bound4 (I P : Ideal Poly4Z) (n : ℕ) : Prop :=
  ∀ Q : Ideal Poly4Z, Q.IsPrime → I ≤ Q → Q < P → (MvPolynomial.affineHilbertPolynomial Q).natDegree ≤ n

lemma bound4.start {P : Ideal Poly4Z} {a : Poly4Z} (ha : a ≠ 0) :
    bound4 (Ideal.span {a}) P 3 := by
  intro Q hQ hle _
  have h := (MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
    (show (⊥ : Ideal Poly4Z).IsPrime by infer_instance) (f := a)
    (by simpa using ha) le_rfl).1
  rw [bot_sup_eq, MvPolynomial.natDegree_affineHilbertPolynomial_bot, Nat.card_fin] at h
  exact (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hle).trans h

lemma bound4.step {c : Cap5} {I P : Ideal Poly4Z} {n : ℕ} (h : bound4 I P (n + 1))
    (he : ∀ Q : Ideal Poly4Z, Q.IsPrime → Q < P → ∃ a ∈ rows4 c P, a ∉ Q) :
    ∃ a ∈ rows4 c P, bound4 (I ⊔ Ideal.span {a}) P n := by
  let T := I.minimalPrimesFinset.filter (· < P)
  let W := fun Q : Ideal Poly4Z => (Q.restrictScalars RatZ).comap (rows4 c P).subtype
  have hw : ∀ Q ∈ T, W Q ≠ ⊤ := by
    intro Q hQ htop
    obtain ⟨hq, hlt⟩ := Finset.mem_filter.mp hQ
    obtain ⟨a, ha, hn⟩ := he Q (Ideal.mem_minimalPrimesFinset.mp hq).isPrime hlt
    exact hn (show (⟨a, ha⟩ : rows4 c P) ∈ W Q by rw [htop]; trivial)
  obtain ⟨a, ha⟩ := Koala7000.FloorBeforeFrob.exists_not_mem_finset_proper_subspace
    (F := RatZ) (V := ↥(rows4 c P)) T W hw
  refine ⟨a.val, a.property, ?_⟩
  intro V hv hle hlt
  have := hv
  obtain ⟨Q, hQ, hqv⟩ := Ideal.exists_minimalPrimes_le (show I ≤ V from le_sup_left.trans hle)
  have hqp : Q < P := lt_of_le_of_lt hqv hlt
  have hn : a.val ∉ Q := ha Q (Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hQ, hqp⟩)
  have h1 := h Q hQ.isPrime hQ.le hqp
  have h2 := (MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
    hQ.isPrime hn le_rfl).1
  have h3 := MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le
    (show Q ⊔ Ideal.span {a.val} ≤ V from sup_le hqv (le_sup_right.trans hle))
  omega

lemma bound4.close {I P : Ideal Poly4Z} (h : bound4 I P 0) (hp : P.IsPrime) (hi : I ≤ P) :
    I.IsMinimalPrime P := by
  refine ⟨⟨hp, hi⟩, fun Q hQ hqp => ?_⟩
  by_contra hn
  have := hQ.1
  have h0 := Nat.eq_zero_of_le_zero (h Q hQ.1 hQ.2 (lt_of_le_not_ge hqp hn))
  have hF := MvPolynomial.moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero h0
  have hfield : IsField (Poly4Z ⧸ Q) :=
    (Algebra.IsIntegral.isField_iff_isField (R := RatZ) (S := Poly4Z ⧸ Q)
      (RingHom.injective (algebraMap RatZ (Poly4Z ⧸ Q)))).mp (Field.toIsField RatZ)
  have hmax := (Ideal.Quotient.maximal_ideal_iff_isField_quotient Q).mpr hfield
  exact hn (hmax.eq_of_le hp.ne_top hqp).ge

/-- 4D isolation cover predicate: every proper subprime `Q < P` misses some element of `rows4 c P`. -/
def Cover4 (c : Cap5) (P : Ideal Poly4Z) : Prop :=
  ∀ Q : Ideal Poly4Z, Q.IsPrime → Q < P → ∃ a ∈ rows4 c P, a ∉ Q

lemma cover_four {c : Cap5} {P : Ideal Poly4Z} {f g r w : Poly4Z}
    (h : (Ideal.span ({f, g, r, w} : Set Poly4Z)).IsMinimalPrime P)
    (hf : f ∈ room4 c) (hg : g ∈ room4 c) (hr : r ∈ room4 c) (hw : w ∈ room4 c) :
    Cover4 c P := by
  intro Q hq hlt
  by_contra! he
  have hs : ∀ a ∈ ({f, g, r, w} : Set Poly4Z), a ∈ room4 c := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro a (rfl | rfl | rfl | rfl) <;> assumption
  have hh : Ideal.span ({f, g, r, w} : Set Poly4Z) ≤ Q :=
    Ideal.span_le.mpr (fun a ha => he a ⟨hs a ha, h.le (Ideal.subset_span ha)⟩)
  exact hlt.not_ge (h.2 ⟨hq, hh⟩ hlt.le)

lemma finish4 {P : Ideal Poly4Z} {a b q w : Poly4Z}
    (ha : a ∈ P) (hb : b ∈ P) (hq : q ∈ P) (hw : w ∈ P)
    (hp : P.IsPrime)
    (h : bound4 (Ideal.span {a} ⊔ Ideal.span {b} ⊔ Ideal.span {q} ⊔ Ideal.span {w}) P 0) :
    (Ideal.span ({a, b, q, w} : Set Poly4Z)).IsMinimalPrime P := by
  have he : Ideal.span ({a, b, q, w} : Set Poly4Z) =
      Ideal.span {a} ⊔ Ideal.span {b} ⊔ Ideal.span {q} ⊔ Ideal.span {w} := by
    rw [← Ideal.span_union, ← Ideal.span_union, ← Ideal.span_union]
    congr 1; ext x; simp; tauto
  rw [he]
  exact h.close hp (sup_le (sup_le (sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ha)
    ((Ideal.span_singleton_le_iff_mem _).mpr hb)) ((Ideal.span_singleton_le_iff_mem _).mpr hq))
    ((Ideal.span_singleton_le_iff_mem _).mpr hw))

/-- **4D Replace-One Isolation Theorem (`Cover4.replace_one`):**
Given a cover `Cover4 c P` and a sharper cap `e` with `finrank (Poly4Z / P) < count4 e`,
produces four isolating equations `a in room4 e`, `b, q, w in room4 c` with `P` a minimal prime
of `Ideal.span {a, b, q, w}`. -/
theorem Cover4.replace_one {c e : Cap5} {P : Ideal Poly4Z} [Module.Finite RatZ (Poly4Z ⧸ P)]
    (h : Cover4 c P) (hp : P.IsPrime) (hn : Module.finrank RatZ (Poly4Z ⧸ P) < count4 e) :
    ∃ a ∈ room4 e, ∃ b ∈ room4 c, ∃ q ∈ room4 c, ∃ w ∈ room4 c,
      (Ideal.span ({a, b, q, w} : Set Poly4Z)).IsMinimalPrime P := by
  obtain ⟨a, ha, ha0⟩ := first_row4 (e := e) hn
  obtain ⟨b, hb, h2⟩ := (bound4.start ha0).step h
  obtain ⟨q, hq, h1⟩ := h2.step h
  obtain ⟨w, hw, h0⟩ := h1.step h
  exact ⟨a, ha.1, b, hb.1, q, hq.1, w, hw.1, finish4 ha.2 hb.2 hq.2 hw.2 hp h0⟩

/-- Wide Veronese chart from `Wider r₀` to `Poly4Z` parametrizing `exps4 c`. -/
structure Chart4 {r₀ : ℕ} (c : Cap5) (φ : Wider r₀ →ₐ[RatZ] Poly4Z) : Prop where
  src : Chamber5 c
  each : ∀ i, φ (MvPolynomial.X i) ∈ room4 c
  got : ∀ a ∈ exps4 c, ∃ i, φ (MvPolynomial.X i) = MvPolynomial.monomial a 1

lemma expand4 {c : Cap5} (hc : Chamber5 c) (d : ℕ) :
    exps4 (scaleCap5 d c) + exps4 c = exps4 (scaleCap5 (d + 1) c) := by
  have h1 : 6 * (d * c.2.1) ≤ 6 * (d * c.1) :=
    Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left d hc)
  have h2 : 6 * c.2.1 ≤ 6 * c.1 := Nat.mul_le_mul_left 6 hc
  have hadd := Support5BJ4_add_of_dvd6 h1 h2
  have hB : 6 * (d * c.1) + 6 * c.1 = 6 * ((d + 1) * c.1) := by ring
  have hJ : 6 * (d * c.2.1 + c.2.1) = 6 * ((d + 1) * c.2.1) := by ring
  simpa only [exps4, scaleCap5, hB, hJ] using hadd

lemma room4_step {c : Cap5} (hc : Chamber5 c) {d : ℕ} {p q : Poly4Z}
    (hp : p ∈ room4 (scaleCap5 d c)) (hq : q ∈ room4 c) :
    p * q ∈ room4 (scaleCap5 (d + 1) c) := by
  apply room4_iff.mpr
  intro a ha
  rw [← expand4 hc]
  obtain ⟨i, hi, j, hj, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q ha)
  exact ⟨_, room4_iff.mp hp _ hi, _, room4_iff.mp hq _ hj, rfl⟩

lemma Chart4.term {r₀ : ℕ} {c : Cap5} {φ : Wider r₀ →ₐ[RatZ] Poly4Z}
    (h : Chart4 c φ) (a : Fin r₀ →₀ ℕ) (k : RatZ) :
    ∀ d : ℕ, (MvPolynomial.monomial a k).totalDegree ≤ d →
      φ (MvPolynomial.monomial a k) ∈ room4 (scaleCap5 d c) := by
  refine MvPolynomial.induction_on_monomial
    (motive := fun p : Wider r₀ => ∀ d, p.totalDegree ≤ d → φ p ∈ room4 (scaleCap5 d c)) ?_ ?_ a k
  · intro z d _
    apply room4_iff.mpr
    intro i hi
    have hx : φ (MvPolynomial.C z) = MvPolynomial.C z := φ.commutes _
    rw [hx] at hi
    obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_C_subset hi)
    exact zero_mem_Support5BJ4 _ _
  · intro p i ih d hd
    by_cases hp : p = 0
    · simp [hp]
    rw [MvPolynomial.totalDegree_mul_of_isDomain hp (MvPolynomial.X_ne_zero i),
      MvPolynomial.totalDegree_X] at hd
    cases d with
    | zero => omega
    | succ d =>
      rw [map_mul]
      exact room4_step h.src (ih d (by omega)) (h.each i)

lemma Chart4.image {r₀ : ℕ} {c : Cap5} {φ : Wider r₀ →ₐ[RatZ] Poly4Z}
    (h : Chart4 c φ) {d : ℕ} {p : Wider r₀} (hd : p.totalDegree ≤ d) :
    φ p ∈ room4 (scaleCap5 d c) := by
  rw [MvPolynomial.as_sum p, map_sum]
  exact Submodule.sum_mem _ fun a ha =>
    h.term a _ d ((MvPolynomial.totalDegree_monomial_le a _).trans
      ((MvPolynomial.le_totalDegree ha).trans hd))

lemma Chart4.preterm {r₀ : ℕ} {c : Cap5} {φ : Wider r₀ →ₐ[RatZ] Poly4Z}
    (h : Chart4 c φ) (k : RatZ) {d : ℕ} {a : Fin 4 →₀ ℕ} (ha : a ∈ exps4 (scaleCap5 d c)) :
    ∃ q : Wider r₀, q.totalDegree ≤ d ∧ φ q = MvPolynomial.monomial a k := by
  induction d generalizing a with
  | zero =>
    have hz : a = 0 := by
      simp only [exps4, Support5BJ4, Set.mem_ofPred_eq, scaleCap5, Nat.zero_mul, Nat.mul_zero] at ha
      have h0 : a 0 = 0 := by omega
      have h1 : a 1 = 0 := by omega
      have h2 : a 2 = 0 := by omega
      have h3 : a 3 = 0 := by omega
      ext i; fin_cases i <;> assumption
    refine ⟨MvPolynomial.C k, by simp, ?_⟩
    rw [hz]; exact φ.commutes k
  | succ d ih =>
    rw [← expand4 h.src] at ha
    obtain ⟨i, hi, j, hj, rfl⟩ := ha
    obtain ⟨q, hq, he⟩ := ih hi
    obtain ⟨s, hs⟩ := h.got _ hj
    refine ⟨q * MvPolynomial.X s, (MvPolynomial.totalDegree_mul _ _).trans ?_, ?_⟩
    · rw [MvPolynomial.totalDegree_X]; omega
    rw [map_mul, he, hs, MvPolynomial.monomial_mul_monomial, mul_one]

lemma Chart4.pre {r₀ : ℕ} {c : Cap5} {φ : Wider r₀ →ₐ[RatZ] Poly4Z}
    (h : Chart4 c φ) {d : ℕ} {f : Poly4Z} (hf : f ∈ room4 (scaleCap5 d c)) :
    ∃ q : Wider r₀, q.totalDegree ≤ d ∧ φ q = f := by
  have hx (a) (ha : a ∈ f.support) := h.preterm (f.coeff a) (room4_iff.mp hf a ha)
  choose! q hq he using hx
  refine ⟨∑ a ∈ f.support, q a, ?_, ?_⟩
  · rw [← MvPolynomial.mem_restrictTotalDegree]
    exact Submodule.sum_mem _ fun a ha =>
      (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (hq a ha)
  rw [map_sum]
  exact (Finset.sum_congr rfl he).trans (MvPolynomial.as_sum f).symm

lemma Chart4.full {r₀ : ℕ} {c : Cap5} {φ : Wider r₀ →ₐ[RatZ] Poly4Z}
    (h : Chart4 c φ) (hB : 1 ≤ c.1) (hJ : 1 ≤ c.2.1) : Function.Surjective φ := by
  intro g
  induction g using MvPolynomial.induction_on with
  | C a => exact ⟨MvPolynomial.C a, φ.commutes a⟩
  | add a b hA hB =>
    obtain ⟨q, rfl⟩ := hA
    obtain ⟨r, rfl⟩ := hB
    exact ⟨q + r, map_add ..⟩
  | mul_X a i hA =>
    obtain ⟨q, rfl⟩ := hA
    have hx : Finsupp.single i 1 ∈ exps4 c := by
      simp only [exps4, Support5BJ4, Set.mem_ofPred_eq]
      fin_cases i <;> simp <;> omega
    obtain ⟨j, hj⟩ := h.got _ hx
    exact ⟨q * MvPolynomial.X j, by rw [map_mul, hj]; rfl⟩

lemma charts4 {c : Cap5} (hc : Chamber5 c) :
    ∃ r : ℕ, ∃ φ : Wider r →ₐ[RatZ] Poly4Z, Chart4 c φ := by
  have : Finite (exps4 c) := (Support5BJ4_finite _ _).to_subtype
  let e := Finite.equivFin (exps4 c)
  let v := fun i => (MvPolynomial.monomial (e.symm i).val 1 : Poly4Z)
  refine ⟨_, MvPolynomial.aeval v, ⟨hc, ?_, ?_⟩⟩
  · intro i
    rw [MvPolynomial.aeval_X]
    apply room4_iff.mpr
    intro a ha
    exact (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ha)).symm ▸ (e.symm i).property
  intro a ha
  refine ⟨e ⟨a, ha⟩, ?_⟩
  rw [MvPolynomial.aeval_X]; dsimp only [v]; rw [Equiv.symm_apply_apply]

abbrev pull4 {r₀ : ℕ} (φ : Wider r₀ →ₐ[RatZ] Poly4Z) (I : Ideal Poly4Z) : Ideal (Wider r₀) :=
  I.comap φ.toRingHom

private lemma pull4_eq {r₀ : ℕ} {φ : Wider r₀ →ₐ[RatZ] Poly4Z}
    (h : Function.Surjective φ) (I : Ideal Poly4Z) :
    Nonempty ((Wider r₀ ⧸ pull4 φ I) ≃ₐ[RatZ] (Poly4Z ⧸ I)) := by
  let u := (Ideal.Quotient.mkₐ RatZ I).comp φ
  have hu : Function.Surjective u := Ideal.Quotient.mk_surjective.comp h
  have he : pull4 φ I = RingHom.ker u := by
    ext y; exact (Ideal.Quotient.eq_zero_iff_mem (I := I) (a := φ y)).symm
  exact ⟨(Ideal.quotientEquivAlgOfEq RatZ he).trans (Ideal.quotientKerAlgEquivOfSurjective hu)⟩

private lemma pull4_lt {r₀ : ℕ} {φ : Wider r₀ →ₐ[RatZ] Poly4Z}
    (h : Function.Surjective φ) {I P : Ideal Poly4Z} (hl : I < P) :
    pull4 φ I < pull4 φ P := by
  refine lt_of_le_not_ge (Ideal.comap_mono hl.le) (fun he => hl.not_ge ?_)
  intro x hx; obtain ⟨q, rfl⟩ := h x; exact he hx

private lemma pull4_high {r₀ : ℕ} {φ : Wider r₀ →ₐ[RatZ] Poly4Z}
    (h : Function.Surjective φ) (I P : Ideal Poly4Z) (m : ℕ) :
    pull4 φ (I ⊔ P ^ m) = pull4 φ I ⊔ (pull4 φ P) ^ m := by
  have h1 : Function.Surjective φ.toRingHom := h
  have hm : Ideal.map φ.toRingHom (pull4 φ I ⊔ (pull4 φ P) ^ m) = I ⊔ P ^ m := by
    rw [Ideal.map_sup, Ideal.map_pow, pull4, pull4, Ideal.map_comap_of_surjective _ h1,
      Ideal.map_comap_of_surjective _ h1]
  have he := congrArg (Ideal.comap φ.toRingHom) hm
  rw [Ideal.comap_map_of_surjective _ h1] at he
  refine he.symm.trans (sup_eq_left.mpr ?_)
  apply le_trans _ le_sup_left
  intro y hy
  change φ y ∈ I
  change φ y = 0 at hy
  rw [hy]; exact I.zero_mem

private lemma Chart4.small {r₀ : ℕ} {c x : Cap5} {P I : Ideal Poly4Z} {d : ℕ}
    {φ : Wider r₀ →ₐ[RatZ] Poly4Z} [Module.Finite RatZ (Poly4Z ⧸ P)]
    (h : Chart4 c φ) (hl : I ≤ P) (hr : ∀ f ∈ rows4 x P, f ∈ I) (hc : leCap5 (scaleCap5 d c) x) :
    MvPolynomial.affineHilbertFunction (pull4 φ I) d ≤ Module.finrank RatZ (Poly4Z ⧸ P) := by
  let l := ((Ideal.Quotient.liftₐ (pull4 φ I) ((Ideal.Quotient.mkₐ RatZ P).comp φ)
    (fun y hy => Ideal.Quotient.eq_zero_iff_mem.mpr (hl hy))).toLinearMap).domRestrict
      (MvPolynomial.quotientDegreeLE (pull4 φ I) d)
  have hi : Function.Injective l := by
    apply (injective_iff_map_eq_zero l).mpr
    rintro ⟨a, ha⟩ h0
    obtain ⟨q, hq, rfl⟩ := MvPolynomial.mem_quotientDegreeLE.mp ha
    have he : Ideal.Quotient.mk P (φ q) = 0 := h0
    have hm : φ q ∈ I := hr _ ⟨room4_le hc (h.image hq), Ideal.Quotient.eq_zero_iff_mem.mp he⟩
    exact Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr hm)
  exact LinearMap.finrank_le_finrank_of_injective hi

private lemma Chart4.tall {r₀ : ℕ} {c : Cap5} {P I : Ideal Poly4Z} {f : Poly4Z} {b m n d : ℕ}
    {φ : Wider r₀ →ₐ[RatZ] Poly4Z} [Module.Finite RatZ (Poly4Z ⧸ P)]
    (ha : Chart4 c φ) (hB : 1 ≤ c.1) (hJ : 1 ≤ c.2.1)
    (h : Grow b m n d) (hm : 0 < m)
    (hp : P.IsMaximal) (hn : Module.finrank RatZ (Poly4Z ⧸ P) ≤ n)
    (hi : I.IsPrime) (hl : I < P) (h₁ : f ∉ I) (h₂ : f ∈ I ⊔ P ^ m)
    (hf : f ∈ room4 (scaleCap5 b c)) :
    Module.finrank RatZ (Poly4Z ⧸ P) < MvPolynomial.affineHilbertFunction (pull4 φ I) d := by
  obtain ⟨a, hd, rfl⟩ := ha.pre hf
  have hs := ha.full hB hJ
  obtain ⟨u⟩ := pull4_eq hs P
  let e := u.toLinearEquiv
  have : Module.Finite RatZ (Wider r₀ ⧸ pull4 φ P) :=
    Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  have hph : (pull4 φ P).IsMaximal := Ideal.comap_isMaximal_of_surjective _ hs
  have ht : a ∈ pull4 φ I ⊔ (pull4 φ P) ^ m := by rw [← pull4_high hs]; exact h₂
  rw [← e.finrank_eq] at hn ⊢
  exact Koala7054.Slim.Wide.rank h hm hph hn (hi.comap _) (pull4_lt hs hl) h₁ ht hd

/-- **4D `Grow`-Driven Isolation Cover (`cover4`):**
Lifts `Koala7054.Slim.Wide.cover` to `Poly4Z` using `Koala7054.Slim.Wide.rank` and `Grow`. -/
theorem cover4 {c x : Cap5} {P : Ideal Poly4Z} [Module.Finite RatZ (Poly4Z ⧸ P)] {b m n d : ℕ}
    (hc : Chamber5 c) (hB : 1 ≤ c.1) (hJ : 1 ≤ c.2.1)
    (h : Grow b m n d) (hm : 0 < m)
    (hp : P.IsMaximal) (hn : Module.finrank RatZ (Poly4Z ⧸ P) ≤ n)
    (hx : leCap5 (scaleCap5 d c) x)
    (hs : ∀ I : Ideal Poly4Z, I.IsPrime → I < P →
        ∃ q : Poly4Z, q ∉ I ∧ q ∈ P ^ m ∧ q ∈ room4 (scaleCap5 b c)) :
    Cover4 x P := by
  obtain ⟨r, ψ, ha⟩ := charts4 hc
  intro I hi hl
  by_contra! hr
  obtain ⟨q, hq, hq', hd⟩ := hs I hi hl
  exact (ha.tall hB hJ h hm hp hn hi hl hq (Ideal.mem_sup_right hq') hd).not_ge
    (ha.small hl.le hr hx)

end Vol4Isolation

/-! ## Section 2B: Sharp `J_step = 3` 4D Isolation & 1-Copy `Cover4BJ.replace_three` -/

section Vol4SharpIsolation

open Koala7054.Slim (Grow)
open Koala7054.Slim.Wide (Wider)

/-- Unscaled `RatZ`-vector space of `Poly4Z` polynomials supported in `Support5BJ4 B J`. -/
def room4BJ (B J : ℕ) : Submodule RatZ Poly4Z :=
  MvPolynomial.restrictSupport RatZ (Support5BJ4 B J)

/-- Subspace of `room4BJ B J` vanishing modulo `P`. -/
def rows4BJ (B J : ℕ) (P : Ideal Poly4Z) : Submodule RatZ Poly4Z :=
  room4BJ B J ⊓ P.restrictScalars RatZ

/-- Exact lattice cardinality of `Support5BJ4 B J`. -/
def count4BJ (B J : ℕ) : ℕ := (Support5BJ4 B J).ncard

/-- Weighted jet degree `m 1 + 2 * m 2 + 3 * m 3` on `Poly4Z`. -/
def wdeg4 (f : Poly4Z) : ℕ := f.weightedTotalDegree (fun i : Fin 4 => i.val)

/-- Unscaled 4D isolation cover predicate for `Support5BJ4 B J`. -/
def Cover4BJ (B J : ℕ) (P : Ideal Poly4Z) : Prop :=
  ∀ Q : Ideal Poly4Z, Q.IsPrime → Q < P → ∃ a ∈ rows4BJ B J P, a ∉ Q

lemma room4BJ_iff {B J : ℕ} {f : Poly4Z} :
    f ∈ room4BJ B J ↔ ∀ m ∈ f.support, m ∈ Support5BJ4 B J := Iff.rfl

lemma room4BJ_mono {B₁ J₁ B₂ J₂ : ℕ} (hB : B₁ ≤ B₂) (hJ : J₁ ≤ J₂) :
    room4BJ B₁ J₁ ≤ room4BJ B₂ J₂ := by
  intro f hf m hm
  have hmem := room4BJ_iff.mp hf m hm
  simp only [Support5BJ4, Set.mem_ofPred_eq] at hmem ⊢
  exact ⟨by omega, by omega⟩

lemma wdeg4_le {J : ℕ} {f : Poly4Z} :
    wdeg4 f ≤ J ↔ ∀ m ∈ f.support, m 1 + 2 * m 2 + 3 * m 3 ≤ J := by
  unfold wdeg4 MvPolynomial.weightedTotalDegree
  rw [Finset.sup_le_iff]
  refine forall₂_congr fun m _ => ?_
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four]
  simp only [smul_eq_mul, Fin.val_zero, Fin.val_one, Fin.val_two]
  change m 0 * 0 + m 1 * 1 + m 2 * 2 + m 3 * 3 ≤ J ↔ _
  omega

lemma td4_le {B : ℕ} {f : Poly4Z} :
    f.totalDegree ≤ B ↔ ∀ m ∈ f.support, m 0 + m 1 + m 2 + m 3 ≤ B := by
  unfold MvPolynomial.totalDegree
  rw [Finset.sup_le_iff]
  refine forall₂_congr fun m _ => ?_
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four]

lemma mem_room4BJ_iff {B J : ℕ} {f : Poly4Z} :
    f ∈ room4BJ B J ↔ f.totalDegree ≤ B ∧ wdeg4 f ≤ J := by
  rw [room4BJ_iff, td4_le, wdeg4_le]
  constructor
  · intro h
    exact ⟨fun m hm => (h m hm).1, fun m hm => (h m hm).2⟩
  · intro ⟨h1, h2⟩ m hm
    exact ⟨h1 m hm, h2 m hm⟩

lemma room4BJ_dvd {B J : ℕ} {f g : Poly4Z} (hg : g ∈ room4BJ B J) (hn : g ≠ 0) (hd : f ∣ g) :
    f ∈ room4BJ B J := by
  obtain ⟨h1, h2⟩ := mem_room4BJ_iff.mp hg
  exact mem_room4BJ_iff.mpr ⟨(MvPolynomial.totalDegree_le_of_dvd_of_isDomain hd hn).trans h1,
    (MvPolynomial.weightedTotalDegree_le_of_dvd _ hd hn).trans h2⟩

lemma product_room4BJ {B J : ℕ} {f y : Poly4Z} (hf : f ≠ 0) (hy : y ≠ 0)
    (h : f * y ∈ room4BJ B J) :
    f.totalDegree + y.totalDegree ≤ B ∧ wdeg4 f + wdeg4 y ≤ J := by
  have hh := mem_room4BJ_iff.mp h
  unfold wdeg4 at hh ⊢
  rw [MvPolynomial.totalDegree_mul_of_isDomain hf hy,
    MvPolynomial.weightedTotalDegree_mul _ _ _ hf hy] at hh
  exact hh

instance room4BJ_finite (B J : ℕ) : Module.Finite RatZ (room4BJ B J) := by
  have hfin : (Support5BJ4 B J).Finite := Support5BJ4_finite B J
  refine Module.Finite.of_fg_top ⟨hfin.toFinset.attach.image fun m =>
    ⟨MvPolynomial.monomial m.1 (1 : RatZ), fun a ha =>
      (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ha)) ▸
        hfin.mem_toFinset.mp m.2⟩, ?_⟩
  rw [eq_top_iff]; rintro ⟨f, hf⟩ _
  have hsum : (⟨f, hf⟩ : room4BJ B J) = ∑ m ∈ f.support.attach,
      (f.coeff m.1) • (⟨MvPolynomial.monomial m.1 (1 : RatZ), fun a ha =>
        (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ha)) ▸
          room4BJ_iff.mp hf m.1 m.2⟩ : room4BJ B J) := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, MvPolynomial.smul_monomial,
      smul_eq_mul, mul_one]
    conv_lhs => rw [f.as_sum]
    exact (Finset.sum_attach f.support fun m => MvPolynomial.monomial m (f.coeff m)).symm
  rw [hsum]
  refine Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr
    ⟨⟨m.1, hfin.mem_toFinset.mpr (room4BJ_iff.mp hf m.1 m.2)⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩)

lemma finrank_room4BJ (B J : ℕ) : Module.finrank RatZ (room4BJ B J) = count4BJ B J := by
  classical
  have hfin : (Support5BJ4 B J).Finite := Support5BJ4_finite B J
  let s := hfin.toFinset
  let b : s → room4BJ B J := fun i =>
    ⟨MvPolynomial.monomial i.1 (1 : RatZ), fun m hm =>
      (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)) ▸
        hfin.mem_toFinset.mp i.2⟩
  have hli : LinearIndependent RatZ b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hv := congr_arg (fun x : room4BJ B J => x.1.coeff i.1) hg
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero,
      MvPolynomial.coeff_zero, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul] at hv
    rw [Finset.sum_eq_single i] at hv
    · simpa [b] using hv
    · intro j _ hji
      have hne : j.1 ≠ i.1 := fun h => hji (Subtype.ext h)
      simp [b, MvPolynomial.coeff_monomial, hne]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  have hsp : ⊤ ≤ Submodule.span RatZ (Set.range b) := by
    rintro ⟨f, hf⟩ _
    have hsum : (⟨f, hf⟩ : room4BJ B J) = ∑ i ∈ f.support.attach,
        (f.coeff i.1) • b ⟨i.1, hfin.mem_toFinset.mpr (room4BJ_iff.mp hf i.1 i.2)⟩ := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, b, MvPolynomial.smul_monomial,
        smul_eq_mul, mul_one]
      conv_lhs => rw [f.as_sum]
      exact (Finset.sum_attach f.support fun m => MvPolynomial.monomial m (f.coeff m)).symm
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  let bas : Module.Basis s RatZ (room4BJ B J) := Module.Basis.mk hli hsp
  rw [Module.finrank_eq_card_basis bas, Fintype.card_coe, count4BJ, ← Set.ncard_coe_finset,
    Set.Finite.coe_toFinset]

lemma first_row4BJ {P : Ideal Poly4Z} [Module.Finite RatZ (Poly4Z ⧸ P)] {B J : ℕ}
    (hn : Module.finrank RatZ (Poly4Z ⧸ P) < count4BJ B J) :
    ∃ a ∈ rows4BJ B J P, a ≠ 0 := by
  let l : room4BJ B J →ₗ[RatZ] (Poly4Z ⧸ P) :=
    (Ideal.Quotient.mkₐ RatZ P).toLinearMap.comp (room4BJ B J).subtype
  have hlt : Module.finrank RatZ (Poly4Z ⧸ P) < Module.finrank RatZ (room4BJ B J) := by
    rwa [finrank_room4BJ B J]
  have hker_ne : LinearMap.ker l ≠ ⊥ := by
    intro hbot
    exact hlt.not_ge (LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot))
  obtain ⟨⟨a, ha⟩, hker, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨a, ⟨ha, Ideal.Quotient.eq_zero_iff_mem.mp hker⟩, fun h0 => hne (Subtype.ext h0)⟩

lemma prime_part4 {P : Ideal Poly4Z} (hp : P.IsPrime) {f : Poly4Z} (hf : f ∈ P) (hn : f ≠ 0) :
    ∃ a : Poly4Z, Prime a ∧ a ∈ P ∧ a ∣ f := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hn rfl).elim
  | h₂ u hu => exact (hp.ne_top (Ideal.eq_top_of_isUnit_mem P hf hu)).elim
  | h₃ a p ha hq ih =>
    rcases hp.mem_or_mem hf with h | h
    · exact ⟨_, hq, h, dvd_mul_right _ _⟩
    obtain ⟨x, hx, hxp, hxa⟩ := ih h ha
    exact ⟨x, hx, hxp, hxa.trans (dvd_mul_left _ _)⟩

lemma second4BJ {P : Ideal Poly4Z} [Module.Finite RatZ (Poly4Z ⧸ P)] {B J Be Je : ℕ} {f : Poly4Z}
    (h : Module.finrank RatZ (Poly4Z ⧸ P) + count4BJ Be Je < count4BJ B J)
    (hsmall : ∀ y, f * y ∈ room4BJ B J → y ∈ room4BJ Be Je) :
    ∃ g ∈ rows4BJ B J P, ¬ f ∣ g := by
  let ρ : room4BJ B J →ₗ[RatZ] (Poly4Z ⧸ P) :=
    (Ideal.Quotient.mkₐ RatZ P).toLinearMap.comp (room4BJ B J).subtype
  let μ : room4BJ Be Je →ₗ[RatZ] Poly4Z :=
    (LinearMap.mulLeft RatZ f).comp (room4BJ Be Je).subtype
  have hr := LinearMap.finrank_range_add_finrank_ker ρ
  have hr' := Submodule.finrank_le (LinearMap.range ρ)
  have hm := LinearMap.finrank_range_le μ
  rw [finrank_room4BJ Be Je] at hm
  rw [finrank_room4BJ B J] at hr
  by_contra! hdiv
  let σ := (room4BJ B J).subtype.comp (LinearMap.ker ρ).subtype
  have hi : Function.Injective σ :=
    (room4BJ B J).subtype_injective.comp (LinearMap.ker ρ).subtype_injective
  have hsub : LinearMap.range σ ≤ LinearMap.range μ := by
    rintro _ ⟨x, rfl⟩
    have hmem : σ x ∈ rows4BJ B J P :=
      ⟨x.val.property, Ideal.Quotient.eq_zero_iff_mem.mp (LinearMap.mem_ker.mp x.property)⟩
    obtain ⟨y, hy⟩ := hdiv _ hmem
    exact ⟨⟨y, hsmall _ (hy ▸ hmem.1)⟩, hy.symm⟩
  have ht := Submodule.finrank_mono hsub
  rw [LinearMap.finrank_range_of_inj hi] at ht
  omega

lemma pair_bound4 {P : Ideal Poly4Z} {f g : Poly4Z} (hf : Prime f) (h : ¬ f ∣ g) :
    bound4 (Ideal.span {f} ⊔ Ideal.span {g}) P 2 := by
  intro Q hQ hle _
  have h0 := (Ideal.span_singleton_prime hf.ne_zero).mpr hf
  have h1 : g ∉ Ideal.span {f} := fun ht => h (Ideal.mem_span_singleton.mp ht)
  have h2 := (MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
    h0 h1 le_rfl).1
  have h3 := (MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
    (show (⊥ : Ideal Poly4Z).IsPrime by infer_instance) (f := f) (by simpa using hf.ne_zero) le_rfl).1
  rw [bot_sup_eq, MvPolynomial.natDegree_affineHilbertPolynomial_bot, Nat.card_fin] at h3
  have h4 := MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hle
  omega

lemma another4BJ {P : Ideal Poly4Z} [Module.Finite RatZ (Poly4Z ⧸ P)] {f : Poly4Z} {d1 w1 : ℕ}
    (hf : Prime f) (hd1 : 1 ≤ d1) (_hw1 : 1 ≤ w1)
    (h : Module.finrank RatZ (Poly4Z ⧸ P) +
      max (count4BJ (d1 - 1) w1) (count4BJ d1 (w1 - 1)) < count4BJ d1 w1) :
    ∃ g ∈ rows4BJ d1 w1 P, ¬ f ∣ g := by
  have hdeg : 1 ≤ f.totalDegree := by
    by_contra! h0
    have he := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero (by omega : f.totalDegree ≤ 0))
    have hne : f.coeff 0 ≠ 0 := fun hz => hf.ne_zero (by rw [he, hz, map_zero])
    exact hf.not_isUnit (he ▸ (isUnit_iff_ne_zero.mpr hne).map MvPolynomial.C)
  have hmax : count4BJ (d1 - 1) w1 ≤ max (count4BJ (d1 - 1) w1) (count4BJ d1 (w1 - 1)) := le_max_left _ _
  refine second4BJ (Be := d1 - 1) (Je := w1) (by omega) ?_
  intro y hy
  by_cases hz : y = 0
  · rw [hz]; exact Submodule.zero_mem _
  have hh := product_room4BJ hf.ne_zero hz hy
  rw [mem_room4BJ_iff]; omega

/-- 2-variable exponent set `{(a, b) : a + b <= d2 ∧ 2*a + 3*b <= w2}` guaranteeing escape from
every `dim = 2` prime `Q` in `Poly4Z` via an algebraically independent pair of coordinates `i < j`. -/
def ewSet23 (d2 w2 : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (d2 + 1)) ×ˢ (Finset.range (w2 / 3 + 1))).filter
    fun p => p.1 + p.2 ≤ d2 ∧ 2 * p.1 + 3 * p.2 ≤ w2

/-- Exact cardinality of `ewSet23 d2 w2`. -/
def countEW23 (d2 w2 : ℕ) : ℕ := (ewSet23 d2 w2).card

/-- Fast pure-`Nat` closed-form evaluator for `countEW23 d2 w2` (`w2 <= d2`). -/
def countEW23Fast (d2 w2 : ℕ) : ℕ :=
  let rec go (w acc : ℕ) : ℕ :=
    match w with
    | 0 => acc + (min d2 (w2 / 2) + 1)
    | k + 1 => go k (acc + (min (d2 - (k + 1)) ((w2 - 3 * (k + 1)) / 2) + 1))
  go (min d2 (w2 / 3)) 0

lemma countEW23_eq_sum (d2 w2 : ℕ) :
    countEW23 d2 w2 = ∑ b ∈ Finset.range (min d2 (w2 / 3) + 1),
      (min (d2 - b) ((w2 - 3 * b) / 2) + 1) := by
  classical
  unfold countEW23 ewSet23
  let F : ℕ → Finset (ℕ × ℕ) := fun b =>
    (Finset.range (min (d2 - b) ((w2 - 3 * b) / 2) + 1)).image (fun a => (a, b))
  have heq : (((Finset.range (d2 + 1)) ×ˢ (Finset.range (w2 / 3 + 1))).filter
      fun p => p.1 + p.2 ≤ d2 ∧ 2 * p.1 + 3 * p.2 ≤ w2) =
      (Finset.range (min d2 (w2 / 3) + 1)).biUnion F := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_biUnion,
      Finset.mem_image, F, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hb⟩, h1, h2⟩
      exact ⟨b, by omega, a, by omega, rfl, rfl⟩
    · rintro ⟨b', hb', a', ha', rfl, rfl⟩
      exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  rw [heq, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1), Finset.card_range]
  · intro b₁ _ b₂ _ hne
    change Disjoint (F b₁) (F b₂)
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp₁
    obtain ⟨_, _, heq'⟩ := Finset.mem_image.mp hp₂
    exact hne (Prod.mk.inj heq').2.symm

lemma countEW23Fast_eq (d2 w2 : ℕ) : countEW23Fast d2 w2 = countEW23 d2 w2 := by
  rw [countEW23_eq_sum]
  unfold countEW23Fast
  suffices ∀ n acc, countEW23Fast.go d2 w2 n acc =
      acc + ∑ b ∈ Finset.range (n + 1), (min (d2 - b) ((w2 - 3 * b) / 2) + 1) by
    simpa using this (min d2 (w2 / 3)) 0
  intro n
  induction n with
  | zero => intro acc; simp [countEW23Fast.go]
  | succ k ih =>
    intro acc
    rw [countEW23Fast.go, ih, add_assoc, Finset.sum_range_succ _ (k + 1)]
    congr 1
    exact Nat.add_comm _ _

private lemma trdeg_quot4 {Q : Ideal Poly4Z} (hQ : Q.IsPrime) :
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

/-- Every prime `Q` in `Poly4Z` of dimension `≥ 2` admits two strictly ordered coordinates `i < j`
algebraically independent over `RatZ` modulo `Q`. -/
lemma exists_two_algIndep_coords4 {Q : Ideal Poly4Z} (hQ : Q.IsPrime)
    (hdim : 2 ≤ (MvPolynomial.affineHilbertPolynomial Q).natDegree) :
    ∃ i j : Fin 4, i < j ∧
      AlgebraicIndependent RatZ ![Ideal.Quotient.mk Q (MvPolynomial.X i),
        Ideal.Quotient.mk Q (MvPolynomial.X j)] := by
  let H := Poly4Z ⧸ Q
  have : IsDomain H := Ideal.Quotient.isDomain Q
  let gen : Fin 4 → H := fun i => Ideal.Quotient.mk Q (MvPolynomial.X i)
  let S : Set H := Set.range gen
  have hgen_top : Algebra.adjoin RatZ S = ⊤ := by
    have hmk : ∀ f : Poly4Z, Ideal.Quotient.mk Q f ∈ Algebra.adjoin RatZ S := fun f => by
      induction f using MvPolynomial.induction_on with
      | C c => exact Subalgebra.algebraMap_mem _ c
      | add a b ha hb => rw [map_add]; exact Subalgebra.add_mem _ ha hb
      | mul_X a k ha =>
        rw [map_mul]
        exact Subalgebra.mul_mem _ ha (Algebra.subset_adjoin ⟨k, rfl⟩)
    rw [eq_top_iff]; intro x _
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact hmk f
  have : Algebra.IsAlgebraic (Algebra.adjoin RatZ S) H := by
    rw [hgen_top]
    refine ⟨fun x => ?_⟩
    exact (isIntegral_algebraMap (R := (⊤ : Subalgebra RatZ H)) (A := H) (x := ⟨x, trivial⟩)).isAlgebraic
  have hempty : AlgebraicIndepOn RatZ id (∅ : Set H) := by
    rw [AlgebraicIndepOn, algebraicIndependent_iff_injective_aeval]
    intro p q hpq
    ext m
    have hm0 : m = 0 := by ext ⟨_, h⟩; exact h.elim
    subst hm0
    have hval : ∀ r : MvPolynomial (∅ : Set H) RatZ,
        MvPolynomial.aeval (Subtype.val : (∅ : Set H) → H) r = algebraMap RatZ H (r.coeff 0) := fun r => by
      induction r using MvPolynomial.induction_on with
      | C c => simp
      | add a b ha hb => rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, ha, hb]
      | mul_X a k _ => exact k.2.elim
    change MvPolynomial.aeval (Subtype.val : (∅ : Set H) → H) p =
      MvPolynomial.aeval (Subtype.val : (∅ : Set H) → H) q at hpq
    rw [hval p, hval q] at hpq
    exact (algebraMap RatZ H).injective hpq
  obtain ⟨u, _, huS, htb⟩ := exists_isTranscendenceBasis_between (∅ : Set H) S (Set.empty_subset S) hempty
  have hu_card : (2 : Cardinal) ≤ Cardinal.mk u := by
    rw [htb.cardinalMk_eq_trdeg, trdeg_quot4 hQ]
    exact_mod_cast hdim
  have hu_ne_empty : u.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    simp [h] at hu_card
  obtain ⟨x, hx⟩ := hu_ne_empty
  obtain ⟨i, rfl⟩ := huS hx
  have hex_y : ∃ y ∈ u, y ≠ gen i := by
    by_contra! h
    have heq : u = {gen i} := Set.Subset.antisymm (fun y hy => h y hy) (Set.singleton_subset_iff.mpr hx)
    rw [heq, Cardinal.mk_singleton] at hu_card
    norm_num at hu_card
  obtain ⟨y, hy, hne⟩ := hex_y
  obtain ⟨j, rfl⟩ := huS hy
  have hij_ne : i ≠ j := fun h => hne (by rw [h])
  have hmk_ind : ∀ (a b : Fin 4), gen a ∈ u → gen b ∈ u → gen a ≠ gen b →
      AlgebraicIndependent RatZ ![gen a, gen b] := fun a b ha hb hab => by
    let v : Fin 2 → u := ![⟨gen a, ha⟩, ⟨gen b, hb⟩]
    have hv : Function.Injective v := by
      intro r s hrs
      have he := congrArg Subtype.val hrs
      fin_cases r <;> fin_cases s <;> first | rfl | exact (hab he).elim | exact (hab he.symm).elim
    have h := htb.1.comp v hv
    have hfun : (Subtype.val ∘ v) = ![gen a, gen b] := by
      ext k; fin_cases k <;> rfl
    rwa [← hfun]
  rcases lt_or_gt_of_ne hij_ne with hlt | hgt
  · exact ⟨i, j, hlt, hmk_ind i j hx hy (Ne.symm hne)⟩
  · exact ⟨j, i, hgt, hmk_ind j i hy hx hne⟩

/-- **Third-Cut Escape (`third4BJ`):**
Whenever `dim(Q) >= 2` and `finrank (Poly4Z / P) < countEW23 d2 w2`, there exists `c in rows4BJ d2 w2 P`
outside `Q`. Works uniformly across all 6 variable pairs `(i < j)` in `Fin 4`! -/
theorem third4BJ {P Q : Ideal Poly4Z} [Module.Finite RatZ (Poly4Z ⧸ P)]
    {d2 w2 : ℕ} (hQ : Q.IsPrime)
    (hdim : 2 ≤ (MvPolynomial.affineHilbertPolynomial Q).natDegree)
    (hcnt : Module.finrank RatZ (Poly4Z ⧸ P) < countEW23 d2 w2) :
    ∃ c ∈ rows4BJ d2 w2 P, c ∉ Q := by
  classical
  obtain ⟨i, j, hij, hind⟩ := exists_two_algIndep_coords4 hQ hdim
  have hi_le : i.val ≤ 2 := by omega
  have hj_le : j.val ≤ 3 := by omega
  have hij_ne : i ≠ j := ne_of_lt hij
  let expOf : ℕ × ℕ → (Fin 4 →₀ ℕ) := fun p => p.1 • Finsupp.single i 1 + p.2 • Finsupp.single j 1
  have hexp_mem : ∀ p ∈ ewSet23 d2 w2, expOf p ∈ Support5BJ4 d2 w2 := fun p hp => by
    obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hp
    simp only [Support5BJ4, Set.mem_ofPred_eq, expOf, Finsupp.add_apply, Finsupp.smul_apply,
      smul_eq_mul, Finsupp.single_apply]
    clear hind hi_le hj_le hij_ne
    fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;> simp <;> omega
  let b : ewSet23 d2 w2 → Poly4Z := fun p => MvPolynomial.monomial (expOf p.1) (1 : RatZ)
  let mkQ : Poly4Z →ₗ[RatZ] (Poly4Z ⧸ Q) := (Ideal.Quotient.mkₐ RatZ Q).toLinearMap
  have hli_Q : LinearIndependent RatZ (fun p : ewSet23 d2 w2 => mkQ (b p)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg p0
    let F2 : MvPolynomial (Fin 2) RatZ :=
      ∑ p : ewSet23 d2 w2, MvPolynomial.monomial (p.1.1 • Finsupp.single 0 1 + p.1.2 • Finsupp.single 1 1) (g p)
    have hev : MvPolynomial.aeval ![Ideal.Quotient.mk Q (MvPolynomial.X i),
        Ideal.Quotient.mk Q (MvPolynomial.X j)] F2 = ∑ p : ewSet23 d2 w2, g p • mkQ (b p) := by
      dsimp only [F2]
      rw [map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_two]
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply,
        ↓reduceIte, zero_ne_one, one_ne_zero, mul_one, mul_zero,
        add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hb_eq : b p = MvPolynomial.X i ^ p.1.1 * MvPolynomial.X j ^ p.1.2 := by
        dsimp only [b, expOf]
        rw [Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
          ← one_mul (1 : RatZ), ← MvPolynomial.monomial_mul_monomial,
          ← MvPolynomial.X_pow_eq_monomial, ← MvPolynomial.X_pow_eq_monomial]
      rw [hb_eq]
      change algebraMap RatZ (Poly4Z ⧸ Q) (g p) * _ = g p • (Ideal.Quotient.mk Q _)
      rw [map_mul, map_pow, map_pow]
      exact (Algebra.smul_def (g p) _).symm
    have hF2_zero : F2 = 0 :=
      (algebraicIndependent_iff_injective_aeval.mp hind) (hev.trans (hg.trans (map_zero _).symm))
    have hc := congr_arg (fun r : MvPolynomial (Fin 2) RatZ =>
      r.coeff (p0.1.1 • Finsupp.single 0 1 + p0.1.2 • Finsupp.single 1 1)) hF2_zero
    rw [AddMonoidAlgebra.coeff_zero] at hc
    dsimp only [F2] at hc
    rw [MvPolynomial.coeff_sum] at hc
    rw [Finset.sum_eq_single p0] at hc
    · simpa [MvPolynomial.coeff_monomial] using hc
    · intro q _ hqp
      rw [MvPolynomial.coeff_monomial]
      split_ifs with heq
      · exfalso; apply hqp; apply Subtype.ext; apply Prod.ext
        · have h0 := DFunLike.congr_fun heq 0; simpa using h0
        · have h1 := DFunLike.congr_fun heq 1; simpa using h1
      · rfl
    · intro hnot; exact absurd (Finset.mem_univ p0) hnot
  have hli_b : LinearIndependent RatZ b := hli_Q.of_comp mkQ
  let V : Submodule RatZ Poly4Z := Submodule.span RatZ (Set.range b)
  have hV_sub : V ≤ room4BJ d2 w2 := by
    rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    intro m hm
    exact (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)) ▸ hexp_mem p.1 p.2
  have hV_fin : Module.Finite RatZ V := Module.Finite.of_injective
    (Submodule.inclusion hV_sub) (Submodule.inclusion_injective hV_sub)
  have hV_rank : Module.finrank RatZ V = countEW23 d2 w2 := by
    rw [show countEW23 d2 w2 = Fintype.card (ewSet23 d2 w2) by simp [countEW23]]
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
  let hbas : Module.Basis (ewSet23 d2 w2) RatZ V := Module.Basis.span hli_b
  have hcomb : c = ∑ p : ewSet23 d2 w2, (hbas.repr ⟨c, hcV⟩ p) • b p := by
    have hr := hbas.sum_repr ⟨c, hcV⟩
    have hv := congr_arg Subtype.val hr
    have hbv : ∀ p, (hbas p : Poly4Z) = b p := fun p => congrArg Subtype.val (Module.Basis.span_apply hli_b p)
    simpa [Submodule.coe_sum, Submodule.coe_smul_of_tower, hbv] using hv.symm
  have hsumQ : ∑ p : ewSet23 d2 w2, (hbas.repr ⟨c, hcV⟩ p) • mkQ (b p) = 0 := by
    calc ∑ p : ewSet23 d2 w2, (hbas.repr ⟨c, hcV⟩ p) • mkQ (b p)
        = ∑ p : ewSet23 d2 w2, mkQ ((hbas.repr ⟨c, hcV⟩ p) • b p) :=
          Finset.sum_congr rfl fun p _ => (map_smul mkQ _ _).symm
      _ = mkQ (∑ p : ewSet23 d2 w2, (hbas.repr ⟨c, hcV⟩ p) • b p) := (map_sum mkQ _ _).symm
      _ = mkQ c := by rw [← hcomb]
      _ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hcQ
  have hall0 := Fintype.linearIndependent_iff.mp hli_Q _ hsumQ
  apply hne
  apply Subtype.ext
  change c = 0
  rw [hcomb]
  exact Finset.sum_eq_zero fun p _ => by rw [hall0 p, zero_smul]

lemma bound4.step_dim2 {d2 w2 : ℕ} {I P : Ideal Poly4Z} [Module.Finite RatZ (Poly4Z ⧸ P)]
    (h : bound4 I P 2) (hcnt : Module.finrank RatZ (Poly4Z ⧸ P) < countEW23 d2 w2) :
    ∃ c ∈ rows4BJ d2 w2 P, bound4 (I ⊔ Ideal.span {c}) P 1 := by
  let T := I.minimalPrimesFinset.filter (fun Q => Q < P ∧ (MvPolynomial.affineHilbertPolynomial Q).natDegree = 2)
  let W := fun Q : Ideal Poly4Z => (Q.restrictScalars RatZ).comap (rows4BJ d2 w2 P).subtype
  have hw : ∀ Q ∈ T, W Q ≠ ⊤ := by
    intro Q hQ htop
    obtain ⟨hq, _, hdim⟩ := Finset.mem_filter.mp hQ
    obtain ⟨c, hc, hn⟩ := third4BJ (Ideal.mem_minimalPrimesFinset.mp hq).isPrime (by omega) hcnt
    exact hn (show (⟨c, hc⟩ : rows4BJ d2 w2 P) ∈ W Q by rw [htop]; trivial)
  obtain ⟨c, hc⟩ := Koala7000.FloorBeforeFrob.exists_not_mem_finset_proper_subspace
    (F := RatZ) (V := ↥(rows4BJ d2 w2 P)) T W hw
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

lemma bound4.stepBJ {B J : ℕ} {I P : Ideal Poly4Z} {n : ℕ} (h : bound4 I P (n + 1))
    (he : Cover4BJ B J P) :
    ∃ a ∈ rows4BJ B J P, bound4 (I ⊔ Ideal.span {a}) P n := by
  let T := I.minimalPrimesFinset.filter (· < P)
  let W := fun Q : Ideal Poly4Z => (Q.restrictScalars RatZ).comap (rows4BJ B J P).subtype
  have hw : ∀ Q ∈ T, W Q ≠ ⊤ := by
    intro Q hQ htop
    obtain ⟨hq, hlt⟩ := Finset.mem_filter.mp hQ
    obtain ⟨a, ha, hn⟩ := he Q (Ideal.mem_minimalPrimesFinset.mp hq).isPrime hlt
    exact hn (show (⟨a, ha⟩ : rows4BJ B J P) ∈ W Q by rw [htop]; trivial)
  obtain ⟨a, ha⟩ := Koala7000.FloorBeforeFrob.exists_not_mem_finset_proper_subspace
    (F := RatZ) (V := ↥(rows4BJ B J P)) T W hw
  refine ⟨a.val, a.property, ?_⟩
  intro V hv hle hlt
  have := hv
  obtain ⟨Q, hQ, hqv⟩ := Ideal.exists_minimalPrimes_le (show I ≤ V from le_sup_left.trans hle)
  have hqp : Q < P := lt_of_le_of_lt hqv hlt
  have hn : a.val ∉ Q := ha Q (Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hQ, hqp⟩)
  have h1 := h Q hQ.isPrime hQ.le hqp
  have h2 := (MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
    hQ.isPrime hn le_rfl).1
  have h3 := MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le
    (show Q ⊔ Ideal.span {a.val} ≤ V from sup_le hqv (le_sup_right.trans hle))
  omega

/-- **Sharp 4D 1-Copy Cover Replacement (`Cover4BJ.replace_three`):**
Uses ONLY ONE copy of `Cover4BJ B_cov J_cov P` together with small equations in `(i0, u0)`,
`(d1, w1)`, and the 2-variable transcendence-basis cut `(d2, w2)` (`countEW23 d2 w2 > finrank`). -/
theorem Cover4BJ.replace_three {B_cov J_cov i0 u0 d1 w1 d2 w2 : ℕ} {P : Ideal Poly4Z}
    [Module.Finite RatZ (Poly4Z ⧸ P)]
    (h : Cover4BJ B_cov J_cov P) (hp : P.IsPrime)
    (hd1 : 1 ≤ d1) (hw1 : 1 ≤ w1)
    (h1 : Module.finrank RatZ (Poly4Z ⧸ P) < count4BJ i0 u0)
    (h2 : Module.finrank RatZ (Poly4Z ⧸ P) +
      max (count4BJ (d1 - 1) w1) (count4BJ d1 (w1 - 1)) < count4BJ d1 w1)
    (h3 : Module.finrank RatZ (Poly4Z ⧸ P) < countEW23 d2 w2) :
    ∃ a ∈ room4BJ i0 u0, ∃ b ∈ room4BJ d1 w1, ∃ c ∈ room4BJ d2 w2, ∃ q ∈ room4BJ B_cov J_cov,
      (Ideal.span ({a, b, c, q} : Set Poly4Z)).IsMinimalPrime P := by
  obtain ⟨v, hv, hv0⟩ := first_row4BJ h1
  obtain ⟨a, ha, hap, hav⟩ := prime_part4 hp hv.2 hv0
  obtain ⟨b, hb, hnb⟩ := another4BJ ha hd1 hw1 h2
  obtain ⟨c, hc, hbd1⟩ := (pair_bound4 ha hnb).step_dim2 h3
  obtain ⟨q, hq, hbd0⟩ := hbd1.stepBJ h
  exact ⟨a, room4BJ_dvd hv.1 hv0 hav, b, hb.1, c, hc.1, q, hq.1,
    finish4 hap hb.2 hc.2 hq.2 hp hbd0⟩

/-- Iterative `d`-fold Minkowski sum of an exponent set `S ⊆ (Fin 4 →₀ ℕ)`. -/
def sumSet4 (S : Set (Fin 4 →₀ ℕ)) : ℕ → Set (Fin 4 →₀ ℕ)
  | 0 => {0}
  | d + 1 => sumSet4 S d + S

lemma sumSet4_subset_support5BJ4 {j_step : ℕ} (d : ℕ) :
    sumSet4 (Support5BJ4 j_step 3) d ⊆ Support5BJ4 (d * j_step) (d * 3) := by
  induction d with
  | zero =>
    intro m hm
    obtain rfl := Set.mem_singleton_iff.mp hm
    exact zero_mem_Support5BJ4 _ _
  | succ d ih =>
    rintro m ⟨a, ha, b, hb, rfl⟩
    have ha' := ih ha
    simp only [Support5BJ4, Set.mem_ofPred_eq, Finsupp.add_apply] at ha' hb ⊢
    exact ⟨by nlinarith, by nlinarith⟩

/-- Exact greedy decomposition: every exponent in `Support5BJ4 B J` lies in the `b`-fold Minkowski
sum of `Support5BJ4 j_step 3` whenever `3 ≤ j_step`, `B ≤ b * j_step`, and `J / 2 + 1 ≤ b`! -/
lemma support5BJ4_subset_sumSet4_step3 {j_step B J b : ℕ} (hj : 3 ≤ j_step)
    (hB : B ≤ b * j_step) (hJ : J / 2 + 1 ≤ b) :
    Support5BJ4 B J ⊆ sumSet4 (Support5BJ4 j_step 3) b := by
  suffices hinv : ∀ n : ℕ, ∀ m : Fin 4 →₀ ℕ,
      m 0 + m 1 + m 2 + m 3 ≤ n * j_step →
      m 3 + m 2 + (m 1 - m 2 + 2) / 3 ≤ n →
      m ∈ sumSet4 (Support5BJ4 j_step 3) n by
    intro m hm
    simp only [Support5BJ4, Set.mem_ofPred_eq] at hm
    refine hinv b m (hm.1.trans hB) ?_
    by_cases h12 : m 1 ≤ m 2
    · have hsub : m 1 - m 2 = 0 := Nat.sub_eq_zero_of_le h12
      rw [hsub]; omega
    · omega
  intro n
  induction n with
  | zero =>
    intro m hm _
    have hz : m = 0 := by
      ext i; fin_cases i <;> simp <;> omega
    rw [hz]; exact Set.mem_singleton 0
  | succ n ih =>
    intro m hsum hjet
    let a1 : ℕ := if 0 < m 3 then 0 else if 0 < m 2 then (if 0 < m 1 then 1 else 0) else min 3 (m 1)
    let a2 : ℕ := if 0 < m 3 then 0 else if 0 < m 2 then 1 else 0
    let a3 : ℕ := if 0 < m 3 then 1 else 0
    let cjet : ℕ := a1 + a2 + a3
    let a0 : ℕ := min (m 0) (j_step - cjet)
    let a : Fin 4 →₀ ℕ :=
      Finsupp.single 0 a0 + Finsupp.single 1 a1 + Finsupp.single 2 a2 + Finsupp.single 3 a3
    have ha_app : a 0 = a0 ∧ a 1 = a1 ∧ a 2 = a2 ∧ a 3 = a3 := by
      simp [a]
    have ha_le : a ≤ m := by
      intro i; fin_cases i
      · change a 0 ≤ m 0; rw [ha_app.1]; exact Nat.min_le_left _ _
      · change a 1 ≤ m 1; rw [ha_app.2.1]; dsimp only [a1]; split_ifs <;> omega
      · change a 2 ≤ m 2; rw [ha_app.2.2.1]; dsimp only [a2]; split_ifs <;> omega
      · change a 3 ≤ m 3; rw [ha_app.2.2.2]; dsimp only [a3]; split_ifs <;> omega
    have ha_mem : a ∈ Support5BJ4 j_step 3 := by
      simp only [Support5BJ4, Set.mem_ofPred_eq, ha_app.1, ha_app.2.1, ha_app.2.2.1, ha_app.2.2.2]
      have hcjet_le : cjet ≤ 3 := by dsimp only [cjet, a1, a2, a3]; split_ifs <;> omega
      have ha0_le : a0 ≤ j_step - cjet := Nat.min_le_right _ _
      constructor
      · omega
      · dsimp only [a1, a2, a3]; split_ifs <;> omega
    let m' : Fin 4 →₀ ℕ := m - a
    have hm'_app : m' 0 = m 0 - a0 ∧ m' 1 = m 1 - a1 ∧ m' 2 = m 2 - a2 ∧ m' 3 = m 3 - a3 := by
      simp [m', ha_app.1, ha_app.2.1, ha_app.2.2.1, ha_app.2.2.2]
    have hm'_jet : m' 3 + m' 2 + (m' 1 - m' 2 + 2) / 3 ≤ n := by
      rw [hm'_app.2.1, hm'_app.2.2.1, hm'_app.2.2.2]
      dsimp only [a1, a2, a3]
      split_ifs <;> omega
    have hm'_sum : m' 0 + m' 1 + m' 2 + m' 3 ≤ n * j_step := by
      rw [hm'_app.1, hm'_app.2.1, hm'_app.2.2.1, hm'_app.2.2.2]
      have hcjet_le : cjet ≤ 3 := by dsimp only [cjet, a1, a2, a3]; split_ifs <;> omega
      by_cases h0 : j_step - cjet ≤ m 0
      · have ha0_eq : a0 = j_step - cjet := min_eq_right h0
        have ha1_le : a1 ≤ m 1 := by dsimp only [a1]; split_ifs <;> omega
        have ha2_le : a2 ≤ m 2 := by dsimp only [a2]; split_ifs <;> omega
        have ha3_le : a3 ≤ m 3 := by dsimp only [a3]; split_ifs <;> omega
        have hn_mul : (n + 1) * j_step = n * j_step + j_step := by ring
        omega
      · have ha0_eq : a0 = m 0 := min_eq_left (by omega)
        have h3n : 3 * n ≤ n * j_step := by nlinarith
        have hrem : m' 1 + m' 2 + m' 3 ≤ 3 * n := by
          have : m' 1 + m' 2 + m' 3 ≤ 3 * (m' 3 + m' 2 + (m' 1 - m' 2 + 2) / 3) := by omega
          omega
        rw [hm'_app.2.1, hm'_app.2.2.1, hm'_app.2.2.2] at hrem
        omega
    exact ⟨m', ih m' hm'_sum hm'_jet, a, ha_mem, tsub_add_cancel_of_le ha_le⟩

/-- **Sharp `J_step = 3` 4D `Grow`-Driven Cover (`cover4_step3`):**
Eliminates the `6x` scaling penalty in `exps4`, giving `Cover4BJ (d * j_step) (d * 3) P` directly
from `Grow b m n d` for `3 ≤ j_step`, `B_in ≤ b * j_step`, `J_in / 2 + 1 ≤ b`! -/
theorem cover4_step3 {j_step B_in J_in b m n d : ℕ} {P : Ideal Poly4Z}
    [Module.Finite RatZ (Poly4Z ⧸ P)]
    (hj : 3 ≤ j_step) (hB : B_in ≤ b * j_step) (hJ : J_in / 2 + 1 ≤ b)
    (h : Grow b m n d) (hm : 0 < m)
    (hp : P.IsMaximal) (hn : Module.finrank RatZ (Poly4Z ⧸ P) ≤ n)
    (hs : ∀ I : Ideal Poly4Z, I.IsPrime → I < P →
        ∃ q : Poly4Z, q ∉ I ∧ q ∈ P ^ m ∧ q ∈ room4BJ B_in J_in) :
    Cover4BJ (d * j_step) (d * 3) P := by
  classical
  let S := Support5BJ4 j_step 3
  have hSfin : S.Finite := Support5BJ4_finite j_step 3
  have : Finite S := hSfin.to_subtype
  let e := Finite.equivFin S
  let r₀ := Nat.card S
  let v : Fin r₀ → Poly4Z := fun i => MvPolynomial.monomial (e.symm i).val (1 : RatZ)
  let φ : Wider r₀ →ₐ[RatZ] Poly4Z := MvPolynomial.aeval v
  have hφ_image : ∀ (k : ℕ) (p : Wider r₀), p.totalDegree ≤ k →
      ∀ a ∈ (φ p).support, a ∈ sumSet4 S k := by
    intro k p hp_deg
    have hmon : ∀ (t : Fin r₀ →₀ ℕ) (c : RatZ) (k : ℕ),
        (MvPolynomial.monomial t c).totalDegree ≤ k →
        ∀ a ∈ (φ (MvPolynomial.monomial t c)).support, a ∈ sumSet4 S k := by
      intro t c
      refine MvPolynomial.induction_on_monomial
        (motive := fun q : Wider r₀ => ∀ k, q.totalDegree ≤ k → ∀ a ∈ (φ q).support, a ∈ sumSet4 S k)
        ?_ ?_ t c
      · intro z k _ a ha
        rw [show φ (MvPolynomial.C z) = MvPolynomial.C z by simp [φ, MvPolynomial.algebraMap_eq]] at ha
        obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_C_subset ha)
        suffices ∀ r : ℕ, (0 : Fin 4 →₀ ℕ) ∈ sumSet4 S r from this k
        intro r
        induction r with
        | zero => exact Set.mem_singleton 0
        | succ r ihr =>
          exact ⟨0, ihr, 0, zero_mem_Support5BJ4 j_step 3, add_zero 0⟩
      · intro q i ih k hk a ha
        by_cases hq : q = 0
        · simp [hq] at ha
        rw [MvPolynomial.totalDegree_mul_of_isDomain hq (MvPolynomial.X_ne_zero i),
          MvPolynomial.totalDegree_X] at hk
        cases k with
        | zero => omega
        | succ k =>
          rw [map_mul] at ha
          obtain ⟨u, hu, w, hw, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ ha)
          have hw_eq : w = (e.symm i).val := by
            simp only [φ, MvPolynomial.aeval_X, v] at hw
            exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hw)
          exact ⟨u, ih k (by omega) u hu, w, hw_eq ▸ (e.symm i).property, rfl⟩
    intro a ha
    rw [MvPolynomial.as_sum p, map_sum] at ha
    obtain ⟨t, ht, hat⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum ha)
    exact hmon t (p.coeff t) k ((MvPolynomial.totalDegree_monomial_le t _).trans
      ((MvPolynomial.le_totalDegree ht).trans hp_deg)) a hat
  have hφ_pre : ∀ (k : ℕ) (f : Poly4Z), (∀ a ∈ f.support, a ∈ sumSet4 S k) →
      ∃ q : Wider r₀, q.totalDegree ≤ k ∧ φ q = f := by
    have hpreterm : ∀ (k : ℕ) (c : RatZ) (a : Fin 4 →₀ ℕ), a ∈ sumSet4 S k →
        ∃ q : Wider r₀, q.totalDegree ≤ k ∧ φ q = MvPolynomial.monomial a c := by
      intro k c
      induction k with
      | zero =>
        intro a ha
        obtain rfl := Set.mem_singleton_iff.mp ha
        exact ⟨MvPolynomial.C c, by simp, by simp [φ, MvPolynomial.monomial_zero']⟩
      | succ k ih =>
        rintro a ⟨u, hu, w, hw, rfl⟩
        obtain ⟨q, hq, heq⟩ := ih u hu
        refine ⟨q * MvPolynomial.X (e ⟨w, hw⟩), (MvPolynomial.totalDegree_mul q (MvPolynomial.X (e ⟨w, hw⟩))).trans ?_, ?_⟩
        · rw [MvPolynomial.totalDegree_X]; omega
        · rw [map_mul, heq]; dsimp only [φ]; rw [MvPolynomial.aeval_X]; dsimp only [v]
          rw [Equiv.symm_apply_apply, MvPolynomial.monomial_mul_monomial, mul_one]
    intro k f hf
    have hx : ∀ a ∈ f.support, ∃ q : Wider r₀, q.totalDegree ≤ k ∧ φ q = MvPolynomial.monomial a (f.coeff a) :=
      fun a ha => hpreterm k (f.coeff a) a (hf a ha)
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
    | add a b hA hB =>
      obtain ⟨q, rfl⟩ := hA; obtain ⟨r, rfl⟩ := hB; exact ⟨q + r, map_add ..⟩
    | mul_X a i hA =>
      obtain ⟨q, rfl⟩ := hA
      have hx : Finsupp.single i 1 ∈ S := by
        simp only [S, Support5BJ4, Set.mem_ofPred_eq]
        fin_cases i <;> simp <;> omega
      refine ⟨q * MvPolynomial.X (e ⟨Finsupp.single i 1, hx⟩), ?_⟩
      rw [map_mul]; congr 1
      dsimp only [φ]; rw [MvPolynomial.aeval_X]; dsimp only [v]
      rw [Equiv.symm_apply_apply]
      rfl
  intro I hi hl
  by_contra! hr
  obtain ⟨q, hq_not, hq_pow, hq_room⟩ := hs I hi hl
  have hq_sum : ∀ a ∈ q.support, a ∈ sumSet4 S b := fun a ha =>
    support5BJ4_subset_sumSet4_step3 hj hB hJ (room4BJ_iff.mp hq_room a ha)
  obtain ⟨q_pre, hq_deg, rfl⟩ := hφ_pre b q hq_sum
  obtain ⟨u⟩ := pull4_eq hφ_surj P
  let eP := u.toLinearEquiv
  have : Module.Finite RatZ (Wider r₀ ⧸ pull4 φ P) :=
    Module.Finite.of_surjective eP.symm.toLinearMap eP.symm.surjective
  have hph : (pull4 φ P).IsMaximal := Ideal.comap_isMaximal_of_surjective _ hφ_surj
  have htall : Module.finrank RatZ (Poly4Z ⧸ P) < MvPolynomial.affineHilbertFunction (pull4 φ I) d := by
    rw [← eP.finrank_eq]
    exact Koala7054.Slim.Wide.rank h hm hph (by rwa [eP.finrank_eq]) (hi.comap _)
      (pull4_lt hφ_surj hl) hq_not
      (by rw [← pull4_high hφ_surj]; exact Ideal.mem_sup_right hq_pow) hq_deg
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

/-- **End-to-End Sharp Isolation Reduction (`IsolatedCurve33J_7065.reduce_step3`):**
Transfers an `IsolatedCurve33J_7065` curve to a sharp 5-cap `L` using `Cover4BJ.replace_three`
(1 copy of `Cover4BJ`, `J_step = 3`)! -/
theorem IsolatedCurve33J_7065.reduce_step3 {T k : ℕ} {L₀ L : Cap5} {C : Ideal Poly5s}
    (h : IsolatedCurve33J_7065 T k L₀ C)
    (hcL : Chamber5 L) (hL1 : 1 ≤ L.1) (heps : 1000 * lamMode1_5 T k L < 129 * p7000)
    {n B_cov J_cov i0 u0 d1 w1 d2 w2 : ℕ}
    (hfin_le : Module.finrank RatZ (Poly4Z ⧸ C.map toPoly4Z) ≤ n)
    (hcov : Cover4BJ B_cov J_cov (C.map toPoly4Z))
    (hu0 : u0 ≤ i0) (hd1 : 1 ≤ d1) (hw1 : 1 ≤ w1) (hw1d : w1 ≤ d1) (hw2 : w2 ≤ d2)
    (hJcov : J_cov ≤ B_cov)
    (h1 : n < count4BJ i0 u0)
    (h2 : n + max (count4BJ (d1 - 1) w1) (count4BJ d1 (w1 - 1)) < count4BJ d1 w1)
    (h3 : n < countEW23 d2 w2)
    (hsumB : i0 + d1 + d2 + B_cov ≤ L.1 + 4)
    (hsumJ : u0 + w1 + w2 + J_cov ≤ L.2.1 + 6) :
    IsolatedCurve33J_7065 T k L C := by
  have := h.fin_over_z
  obtain ⟨_, _, _, _, _, _, hmin0⟩ := h.isolated
  obtain ⟨a, ha, b, hb, c, hc, q, hq, hmin⟩ :=
    hcov.replace_three hmin0.isPrime hd1 hw1
      (lt_of_le_of_lt hfin_le h1)
      (lt_of_le_of_lt (Nat.add_le_add_right hfin_le _) h2)
      (lt_of_le_of_lt hfin_le h3)
  let s : Fin 4 → Cap5 := ![(i0, u0, u0 / 2, u0 / 3), (d1, w1, w1 / 2, w1 / 3),
    (d2, w2, w2 / 2, w2 / 3), (B_cov, J_cov, J_cov / 2, J_cov / 3)]
  let P : Fin 4 → Poly4Z := ![a, b, c, q]
  refine ⟨h.isPrime, hcL, hL1, heps, h.dom_z, h.dom_Y, h.fin_over_z, h.deg_pos, h.deg_lt_p,
    s, P, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> assumption
  · simpa [s] using hsumB
  · simpa [s] using hsumJ
  · intro i m hm
    fin_cases i
    · exact room4BJ_iff.mp ha m hm
    · exact room4BJ_iff.mp hb m hm
    · exact room4BJ_iff.mp hc m hm
    · exact room4BJ_iff.mp hq m hm
  · simpa [P] using hmin

end Vol4SharpIsolation

/-! ## Section 3: Fast `4 x 4` Koszul-Syzygy Bezoutian Spanning & `CurveK5` / `deg5Cap` Bridge -/

section Bezoutian4x4

open BezoutianSpan7000 (exists_algHom_decomp)

private lemma telescoping_pow {A : Type*} [CommRing A] (a b : A) (n : ℕ) :
    (a - b) * ∑ k ∈ Finset.range n, a ^ (n - 1 - k) * b ^ k = a ^ n - b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hprev : ∑ k ∈ Finset.range n, a ^ (n - k) * b ^ k =
        a * ∑ k ∈ Finset.range n, a ^ (n - 1 - k) * b ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hlt : k < n := Finset.mem_range.mp hk
      rw [show n - k = (n - 1 - k) + 1 by omega, pow_succ]; ring
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    rw [hprev, ← mul_assoc, mul_comm (a - b) a, mul_assoc, ih]; ring

section Koszul4

variable {K : Type*} [CommRing K]

/-- Evaluate the `j`-th variable of `p : MvPolynomial (Fin 4) K` at `0`. -/
def zeroAtVar4 (j : Fin 4) : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 4) K :=
  MvPolynomial.aeval fun i => if i = j then 0 else MvPolynomial.X i

/-- Quotient by `X j` after subtracting `zeroAtVar4 j p`. -/
def divVar4 (j : Fin 4) (p : MvPolynomial (Fin 4) K) : MvPolynomial (Fin 4) K :=
  ∑ m ∈ p.support.filter (fun m => 0 < m j),
    MvPolynomial.monomial (m - Finsupp.single j 1) (p.coeff m)

private lemma zeroAtVar4_monomial (j : Fin 4) (m : Fin 4 →₀ ℕ) (c : K) :
    zeroAtVar4 j (MvPolynomial.monomial m c) =
      if m j = 0 then MvPolynomial.monomial m c else 0 := by
  unfold zeroAtVar4
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  by_cases hj : m j = 0
  · rw [if_pos hj]
    have hprod : ∏ i : Fin 4, (if i = j then (0 : MvPolynomial (Fin 4) K) else MvPolynomial.X i) ^ m i =
        ∏ i : Fin 4, MvPolynomial.X i ^ m i := by
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hij : i = j
      · subst hij; simp [hj]
      · simp [hij]
    rw [hprod, MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      MvPolynomial.algebraMap_eq]
  · rw [if_neg hj]
    have hzero : ∏ i : Fin 4, (if i = j then (0 : MvPolynomial (Fin 4) K) else MvPolynomial.X i) ^ m i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [zero_pow hj])
    rw [hzero, mul_zero]

lemma eq_zeroAtVar4_add_X_mul_divVar4 (j : Fin 4) (p : MvPolynomial (Fin 4) K) :
    p = zeroAtVar4 j p + MvPolynomial.X j * divVar4 j p := by
  conv_lhs => rw [p.as_sum]
  rw [← Finset.sum_filter_add_sum_filter_not p.support (fun m => m j = 0)]
  congr 1
  · conv_rhs => rw [p.as_sum, map_sum]
    have hterm : ∀ m ∈ p.support,
        zeroAtVar4 j (MvPolynomial.monomial m (p.coeff m)) =
        if m j = 0 then MvPolynomial.monomial m (p.coeff m) else 0 := fun m _ =>
      zeroAtVar4_monomial j m (p.coeff m)
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  · unfold divVar4
    rw [Finset.mul_sum]
    have hfilt : p.support.filter (fun m => ¬ m j = 0) = p.support.filter (fun m => 0 < m j) := by
      ext m; simp [Nat.pos_iff_ne_zero]
    rw [hfilt]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hpos : 0 < m j := (Finset.mem_filter.mp hm).2
    rw [show (MvPolynomial.X j : MvPolynomial (Fin 4) K) = MvPolynomial.monomial (Finsupp.single j 1) 1 from rfl,
      MvPolynomial.monomial_mul_monomial, one_mul]
    have hexp : m = Finsupp.single j 1 + (m - Finsupp.single j 1) := by
      ext i
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hij : j = i
      · subst hij; simp only [ite_true]; omega
      · simp [hij]
    rw [← hexp]

lemma zeroAtVar4_X_eq_zero (j : Fin 4) : zeroAtVar4 j (MvPolynomial.X j : MvPolynomial (Fin 4) K) = 0 := by
  simp [zeroAtVar4]

lemma zeroAtVar4_X_ne {i j : Fin 4} (h : i ≠ j) :
    zeroAtVar4 j (MvPolynomial.X i : MvPolynomial (Fin 4) K) = MvPolynomial.X i := by
  simp [zeroAtVar4, h]

lemma mul_X_eq_zero_iff (j : Fin 4) (p : MvPolynomial (Fin 4) K) :
    p * MvPolynomial.X j = 0 ↔ p = 0 := by
  constructor
  · intro h
    ext m
    have hc := congr_arg (fun q : MvPolynomial (Fin 4) K => q.coeff (m + Finsupp.single j 1)) h
    rw [MvPolynomial.coeff_zero, MvPolynomial.X, MvPolynomial.coeff_mul_monomial, mul_one] at hc
    exact hc
  · rintro rfl; simp

/-- Elementary Koszul 2-syzygy on variables `(a, b)`: entry `y b` at `a`, `-y a` at `b`, `0` elsewhere. -/
def elemKoszul4 {R : Type*} [CommRing R] (a b : Fin 4) (y : Fin 4 → R) : Fin 4 → R :=
  fun j => if j = a then y b else if j = b then -y a else 0

set_option maxHeartbeats 800000 in
/-- Exact 4-variable Koszul syzygy decomposition for `(X 0, X 1, X 2, X 3)`:
every syzygy `∑ j, e j * X j = 0` is an explicit `MvPolynomial (Fin 4) K`-linear combination of the
6 elementary 2-syzygies `(0,3), (1,3), (2,3), (0,2), (1,2), (0,1)`. -/
lemma koszul_syzygy_X4 (e : Fin 4 → MvPolynomial (Fin 4) K)
    (he : ∑ j : Fin 4, e j * MvPolynomial.X j = 0) :
    ∃ c03 c13 c23 c02 c12 c01 : MvPolynomial (Fin 4) K,
      ∀ j : Fin 4, e j =
        c03 * elemKoszul4 0 3 MvPolynomial.X j +
        c13 * elemKoszul4 1 3 MvPolynomial.X j +
        c23 * elemKoszul4 2 3 MvPolynomial.X j +
        c02 * elemKoszul4 0 2 MvPolynomial.X j +
        c12 * elemKoszul4 1 2 MvPolynomial.X j +
        c01 * elemKoszul4 0 1 MvPolynomial.X j := by
  let c03 := divVar4 3 (e 0)
  let c13 := divVar4 3 (e 1)
  let c23 := divVar4 3 (e 2)
  let e1 : Fin 4 → MvPolynomial (Fin 4) K := fun j =>
    e j - (c03 * elemKoszul4 0 3 MvPolynomial.X j +
      c13 * elemKoszul4 1 3 MvPolynomial.X j +
      c23 * elemKoszul4 2 3 MvPolynomial.X j)
  have he1_0 : e1 0 = zeroAtVar4 3 (e 0) := by
    have := eq_zeroAtVar4_add_X_mul_divVar4 3 (e 0)
    simp only [e1, elemKoszul4, c03, c13, c23]; simp; linear_combination this
  have he1_1 : e1 1 = zeroAtVar4 3 (e 1) := by
    have := eq_zeroAtVar4_add_X_mul_divVar4 3 (e 1)
    simp only [e1, elemKoszul4, c03, c13, c23]; simp; linear_combination this
  have he1_2 : e1 2 = zeroAtVar4 3 (e 2) := by
    have := eq_zeroAtVar4_add_X_mul_divVar4 3 (e 2)
    simp only [e1, elemKoszul4, c03, c13, c23]; simp; linear_combination this
  have he1_syz : ∑ j : Fin 4, e1 j * MvPolynomial.X j = 0 := by
    rw [Fin.sum_univ_four] at he ⊢
    simp only [e1, elemKoszul4]; simp; linear_combination he
  have he1_3_zero : e1 3 = 0 := by
    have hz := congr_arg (zeroAtVar4 3) he
    rw [Fin.sum_univ_four, map_zero, map_add, map_add, map_add, map_mul, map_mul, map_mul, map_mul,
      zeroAtVar4_X_ne (by decide), zeroAtVar4_X_ne (by decide), zeroAtVar4_X_ne (by decide),
      zeroAtVar4_X_eq_zero 3, mul_zero, add_zero] at hz
    rw [Fin.sum_univ_four, he1_0, he1_1, he1_2] at he1_syz
    have hmul : e1 3 * MvPolynomial.X 3 = 0 := by linear_combination he1_syz - hz
    exact (mul_X_eq_zero_iff 3 (e1 3)).mp hmul
  let c02 := divVar4 2 (e1 0)
  let c12 := divVar4 2 (e1 1)
  let e2 : Fin 4 → MvPolynomial (Fin 4) K := fun j =>
    e1 j - (c02 * elemKoszul4 0 2 MvPolynomial.X j + c12 * elemKoszul4 1 2 MvPolynomial.X j)
  have he2_0 : e2 0 = zeroAtVar4 2 (e1 0) := by
    have := eq_zeroAtVar4_add_X_mul_divVar4 2 (e1 0)
    simp only [e2, elemKoszul4, c02, c12]; simp; linear_combination this
  have he2_1 : e2 1 = zeroAtVar4 2 (e1 1) := by
    have := eq_zeroAtVar4_add_X_mul_divVar4 2 (e1 1)
    simp only [e2, elemKoszul4, c02, c12]; simp; linear_combination this
  have he2_3 : e2 3 = 0 := by simp [e2, elemKoszul4, he1_3_zero]
  have he2_syz : ∑ j : Fin 4, e2 j * MvPolynomial.X j = 0 := by
    rw [Fin.sum_univ_four] at he1_syz ⊢
    simp only [e2, elemKoszul4]; simp; linear_combination he1_syz
  have he2_2_zero : e2 2 = 0 := by
    have hz := congr_arg (zeroAtVar4 2) he1_syz
    rw [Fin.sum_univ_four, he1_3_zero, zero_mul, add_zero, map_zero, map_add, map_add,
      map_mul, map_mul, map_mul, zeroAtVar4_X_ne (by decide), zeroAtVar4_X_ne (by decide),
      zeroAtVar4_X_eq_zero 2, mul_zero, add_zero] at hz
    rw [Fin.sum_univ_four, he2_0, he2_1, he2_3, zero_mul, add_zero] at he2_syz
    have hmul : e2 2 * MvPolynomial.X 2 = 0 := by linear_combination he2_syz - hz
    exact (mul_X_eq_zero_iff 2 (e2 2)).mp hmul
  let c01 := divVar4 1 (e2 0)
  let e3 : Fin 4 → MvPolynomial (Fin 4) K := fun j =>
    e2 j - c01 * elemKoszul4 0 1 MvPolynomial.X j
  have he3_0 : e3 0 = zeroAtVar4 1 (e2 0) := by
    have := eq_zeroAtVar4_add_X_mul_divVar4 1 (e2 0)
    simp only [e3, elemKoszul4, c01]; simp; linear_combination this
  have he3_2 : e3 2 = 0 := by simp [e3, elemKoszul4, he2_2_zero]
  have he3_3 : e3 3 = 0 := by simp [e3, elemKoszul4, he2_3]
  have he3_syz : ∑ j : Fin 4, e3 j * MvPolynomial.X j = 0 := by
    rw [Fin.sum_univ_four] at he2_syz ⊢
    simp only [e3, elemKoszul4]; simp; linear_combination he2_syz
  have he3_1_zero : e3 1 = 0 := by
    have hz := congr_arg (zeroAtVar4 1) he2_syz
    rw [Fin.sum_univ_four, he2_2_zero, he2_3, zero_mul, zero_mul, add_zero, add_zero,
      map_zero, map_add, map_mul, map_mul, zeroAtVar4_X_ne (by decide),
      zeroAtVar4_X_eq_zero 1, mul_zero, add_zero] at hz
    rw [Fin.sum_univ_four, he3_0, he3_2, he3_3, zero_mul, zero_mul, add_zero, add_zero] at he3_syz
    have hmul : e3 1 * MvPolynomial.X 1 = 0 := by linear_combination he3_syz - hz
    exact (mul_X_eq_zero_iff 1 (e3 1)).mp hmul
  have he3_0_zero : e3 0 = 0 := by
    rw [Fin.sum_univ_four, he3_1_zero, he3_2, he3_3, zero_mul, zero_mul, zero_mul,
      add_zero, add_zero, add_zero] at he3_syz
    exact (mul_X_eq_zero_iff 0 (e3 0)).mp he3_syz
  refine ⟨c03, c13, c23, c02, c12, c01, fun j => ?_⟩
  have h3j : e3 j = 0 := by fin_cases j <;> assumption
  fin_cases j <;> (simp only [e3, e2, e1, elemKoszul4] at h3j ⊢; linear_combination h3j)

/-- Exact 12-term `4 x 4` determinant identity for row `0` replaced by `elemKoszul4 0 1 y`. -/
lemma det_updateRow0_elemKoszul01 {R : Type*} [CommRing R]
    (M : Matrix (Fin 4) (Fin 4) R) (y : Fin 4 → R) :
    (M.updateRow 0 (elemKoszul4 0 1 y)).det =
      (M 2 2 * M 3 3 - M 2 3 * M 3 2) * (∑ j : Fin 4, M 1 j * y j) -
      (M 1 2 * M 3 3 - M 1 3 * M 3 2) * (∑ j : Fin 4, M 2 j * y j) +
      (M 1 2 * M 2 3 - M 1 3 * M 2 2) * (∑ j : Fin 4, M 3 j * y j) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [Matrix.updateRow_self, elemKoszul4, ite_true, show (1 : Fin 4) ≠ 0 by decide,
    show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide,
    show (2 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 1 by decide, ite_false,
    Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, mul_zero, zero_mul, add_zero,
    Matrix.det_fin_three, Matrix.submatrix_apply,
    show (0 : Fin 3).succ = 1 by decide, show (1 : Fin 3).succ = 2 by decide,
    show (2 : Fin 3).succ = 3 by decide,
    show (0 : Fin 4).succAbove 0 = 1 by decide, show (0 : Fin 4).succAbove 1 = 2 by decide,
    show (0 : Fin 4).succAbove 2 = 3 by decide,
    show (1 : Fin 4).succAbove 0 = 0 by decide, show (1 : Fin 4).succAbove 1 = 2 by decide,
    show (1 : Fin 4).succAbove 2 = 3 by decide,
    Matrix.updateRow_ne (by decide : (1 : Fin 4) ≠ 0),
    Matrix.updateRow_ne (by decide : (2 : Fin 4) ≠ 0),
    Matrix.updateRow_ne (by decide : (3 : Fin 4) ≠ 0)]
  ring

/-- Arbitrary row `i0` and distinct columns `(a, b)`: replacing row `i0` by `elemKoszul4 a b y`
gives a determinant in `Ideal.span (Set.range (fun i => ∑ j, M i j * y j))`. -/
lemma det_updateRow_elemKoszul_mem {R : Type*} [CommRing R]
    (M : Matrix (Fin 4) (Fin 4) R) (y : Fin 4 → R) (i0 a b : Fin 4) (hab : a ≠ b) :
    (M.updateRow i0 (elemKoszul4 a b y)).det ∈
      Ideal.span (Set.range fun i : Fin 4 => ∑ j : Fin 4, M i j * y j) := by
  let g : Fin 4 → R := fun i => ∑ j : Fin 4, M i j * y j
  let σr : Equiv.Perm (Fin 4) := Equiv.swap 0 i0
  let τ1 : Equiv.Perm (Fin 4) := Equiv.swap 0 a
  let τ2 : Equiv.Perm (Fin 4) := Equiv.swap 1 (τ1.symm b)
  let σc : Equiv.Perm (Fin 4) := τ1 * τ2
  have hσr0 : σr 0 = i0 := Equiv.swap_apply_left 0 i0
  have hτ1b : τ1.symm b ≠ 0 := fun h => hab (by
    have h1 : b = τ1 0 := by rw [← Equiv.apply_symm_apply τ1 b, h]
    exact (Equiv.swap_apply_left 0 a).symm.trans h1.symm)
  have hσc0 : σc 0 = a := by
    change τ1 (τ2 0) = a
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) hτ1b.symm, Equiv.swap_apply_left]
  have hσc1 : σc 1 = b := by
    change τ1 (τ2 1) = b
    rw [Equiv.swap_apply_left, Equiv.apply_symm_apply]
  let N : Matrix (Fin 4) (Fin 4) R := M.submatrix σr σc
  let y' : Fin 4 → R := y ∘ σc
  have hsub_eq : (M.updateRow i0 (elemKoszul4 a b y)).submatrix σr σc =
      N.updateRow 0 (elemKoszul4 0 1 y') := by
    ext i j
    simp only [Matrix.submatrix_apply, N]
    by_cases hi : i = 0
    · subst hi
      rw [hσr0, Matrix.updateRow_self, Matrix.updateRow_self]
      unfold elemKoszul4 y'
      by_cases hj0 : j = 0
      · subst hj0; simp [hσc0, hσc1]
      · by_cases hj1 : j = 1
        · subst hj1; simp [hσc0, hσc1, hab.symm]
        · have hne_a : σc j ≠ a := fun h => hj0 (σc.injective (h.trans hσc0.symm))
          have hne_b : σc j ≠ b := fun h => hj1 (σc.injective (h.trans hσc1.symm))
          simp [hj0, hj1, hne_a, hne_b]
    · have hne : σr i ≠ i0 := fun h => hi (σr.injective (h.trans hσr0.symm))
      rw [Matrix.updateRow_ne hne, Matrix.updateRow_ne hi]; rfl
  have hdet_rel : (N.updateRow 0 (elemKoszul4 0 1 y')).det =
      (Equiv.Perm.sign σr * Equiv.Perm.sign σc : ℤ) • (M.updateRow i0 (elemKoszul4 a b y)).det := by
    rw [← hsub_eq]
    have h1 : ((M.updateRow i0 (elemKoszul4 a b y)).submatrix σr id).submatrix id σc =
        (M.updateRow i0 (elemKoszul4 a b y)).submatrix σr σc := rfl
    rw [← h1, Matrix.det_permute' σc, Matrix.det_permute σr]
    simp only [Units.smul_def, zsmul_eq_mul, Int.cast_mul]; ring
  have hN_g : ∀ i : Fin 4, ∑ j : Fin 4, N i j * y' j = g (σr i) := fun i => by
    dsimp only [N, y', g, Matrix.submatrix_apply, Function.comp_apply]
    exact Equiv.sum_comp σc (fun j => M (σr i) j * y j)
  have hN_mem : (N.updateRow 0 (elemKoszul4 0 1 y')).det ∈ Ideal.span (Set.range g) := by
    rw [det_updateRow0_elemKoszul01, hN_g 1, hN_g 2, hN_g 3]
    refine Ideal.add_mem _ (Ideal.sub_mem _ ?_ ?_) ?_
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨σr 1, rfl⟩)
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨σr 2, rfl⟩)
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨σr 3, rfl⟩)
  have hsign_sq : ((Equiv.Perm.sign σr * Equiv.Perm.sign σc : ℤ) : R) *
      ((Equiv.Perm.sign σr * Equiv.Perm.sign σc : ℤ) : R) = 1 := by
    norm_cast
    rcases Int.units_eq_one_or (Equiv.Perm.sign σr) with h1 | h1 <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign σc) with h2 | h2 <;> simp [h1, h2]
  have hrecover : (M.updateRow i0 (elemKoszul4 a b y)).det =
      ((Equiv.Perm.sign σr * Equiv.Perm.sign σc : ℤ) : R) * (N.updateRow 0 (elemKoszul4 0 1 y')).det := by
    rw [hdet_rel, zsmul_eq_mul, ← mul_assoc, hsign_sq, one_mul]
  rw [hrecover]
  exact Ideal.mul_mem_left _ _ hN_mem

/-- Translation automorphism `X i ↦ X i + C (a i)` in `MvPolynomial (Fin 4) K`. -/
def translateEquiv4 (a : Fin 4 → K) : MvPolynomial (Fin 4) K ≃ₐ[K] MvPolynomial (Fin 4) K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun i => MvPolynomial.X i + MvPolynomial.C (a i))
    (MvPolynomial.aeval fun i => MvPolynomial.X i - MvPolynomial.C (a i))
    (by apply MvPolynomial.algHom_ext; intro i; simp)
    (by apply MvPolynomial.algHom_ext; intro i; simp)

lemma translateEquiv4_X_sub_C (a : Fin 4 → K) (i : Fin 4) :
    translateEquiv4 a (MvPolynomial.X i - MvPolynomial.C (a i)) = MvPolynomial.X i := by
  simp [translateEquiv4]

lemma eval_zero_translateEquiv4 (a : Fin 4 → K) (p : MvPolynomial (Fin 4) K) :
    MvPolynomial.eval (0 : Fin 4 → K) (translateEquiv4 a p) = MvPolynomial.eval a p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [translateEquiv4]
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | mul_X f i hf => rw [map_mul, map_mul, map_mul, hf]; congr 1; simp [translateEquiv4]

/-- **4 x 4 Koszul-Syzygy Determinant Identity (`det_sub_det_mem_span_of_mulVec_eq4`):**
If `M₁ *ᵥ (X - a) = M₂ *ᵥ (X - a)` in `MvPolynomial (Fin 4) K`, then
`M₁.det - M₂.det ∈ Ideal.span (Set.range (M₂ *ᵥ (X - a)))`. -/
lemma det_sub_det_mem_span_of_mulVec_eq4 (a : Fin 4 → K)
    (M₁ M₂ : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K))
    (hEq : ∀ i : Fin 4, ∑ j : Fin 4, M₁ i j * (MvPolynomial.X j - MvPolynomial.C (a j)) =
      ∑ j : Fin 4, M₂ i j * (MvPolynomial.X j - MvPolynomial.C (a j))) :
    M₁.det - M₂.det ∈ Ideal.span (Set.range fun i : Fin 4 =>
      ∑ j : Fin 4, M₂ i j * (MvPolynomial.X j - MvPolynomial.C (a j))) := by
  let y : Fin 4 → MvPolynomial (Fin 4) K := fun j => MvPolynomial.X j - MvPolynomial.C (a j)
  let g : Fin 4 → MvPolynomial (Fin 4) K := fun i => ∑ j : Fin 4, M₂ i j * y j
  let I : Ideal (MvPolynomial (Fin 4) K) := Ideal.span (Set.range g)
  have hstep : ∀ (A : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K)) (i0 : Fin 4)
      (e : Fin 4 → MvPolynomial (Fin 4) K),
      (∀ i, ∑ j, A i j * y j = g i) →
      (∑ j, e j * y j = 0) →
      (A.updateRow i0 (A i0 + e)).det - A.det ∈ I := by
    intro A i0 e hAg he
    have hsyz_X : ∑ j : Fin 4, translateEquiv4 a (e j) * MvPolynomial.X j = 0 := by
      have htr := congr_arg (translateEquiv4 a) he
      rw [map_sum, map_zero] at htr
      refine (Finset.sum_congr rfl fun j _ => ?_).symm.trans htr
      rw [map_mul, translateEquiv4_X_sub_C]
    obtain ⟨c03, c13, c23, c02, c12, c01, hc⟩ := koszul_syzygy_X4 _ hsyz_X
    let d03 := (translateEquiv4 a).symm c03
    let d13 := (translateEquiv4 a).symm c13
    let d23 := (translateEquiv4 a).symm c23
    let d02 := (translateEquiv4 a).symm c02
    let d12 := (translateEquiv4 a).symm c12
    let d01 := (translateEquiv4 a).symm c01
    have he_eq : e =
        d03 • elemKoszul4 0 3 y + d13 • elemKoszul4 1 3 y + d23 • elemKoszul4 2 3 y +
        d02 • elemKoszul4 0 2 y + d12 • elemKoszul4 1 2 y + d01 • elemKoszul4 0 1 y := by
      funext j
      have hj := congr_arg (translateEquiv4 a).symm (hc j)
      rw [AlgEquiv.symm_apply_apply] at hj
      have hK : ∀ p q : Fin 4, (translateEquiv4 a).symm (elemKoszul4 p q MvPolynomial.X j) =
          elemKoszul4 p q y j := fun p q => by
        unfold elemKoszul4 y
        split_ifs
        · simp [translateEquiv4]
        · simp [translateEquiv4]
        · simp
      simpa [map_add, map_mul, hK, d03, d13, d23, d02, d12, d01, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] using hj
    have hdet_eq : (A.updateRow i0 (A i0 + e)).det - A.det = (A.updateRow i0 e).det := by
      rw [Matrix.det_updateRow_add, Matrix.updateRow_eq_self, add_sub_cancel_left]
    rw [hdet_eq, he_eq]
    repeat rw [Matrix.det_updateRow_add]
    repeat rw [Matrix.det_updateRow_smul]
    have hI_eq : I = Ideal.span (Set.range fun i : Fin 4 => ∑ j : Fin 4, A i j * y j) := by
      unfold I; congr 1; ext x; simp [hAg]
    rw [hI_eq]
    refine Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_) ?_) ?_) ?_
    · exact Ideal.mul_mem_left _ _ (det_updateRow_elemKoszul_mem A y i0 0 3 (by decide))
    · exact Ideal.mul_mem_left _ _ (det_updateRow_elemKoszul_mem A y i0 1 3 (by decide))
    · exact Ideal.mul_mem_left _ _ (det_updateRow_elemKoszul_mem A y i0 2 3 (by decide))
    · exact Ideal.mul_mem_left _ _ (det_updateRow_elemKoszul_mem A y i0 0 2 (by decide))
    · exact Ideal.mul_mem_left _ _ (det_updateRow_elemKoszul_mem A y i0 1 2 (by decide))
    · exact Ideal.mul_mem_left _ _ (det_updateRow_elemKoszul_mem A y i0 0 1 (by decide))
  -- Telescope 4 rows from `M₂` to `M₁`:
  let A0 : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K) := M₂
  let A1 := A0.updateRow 0 (M₁ 0)
  let A2 := A1.updateRow 1 (M₁ 1)
  let A3 := A2.updateRow 2 (M₁ 2)
  let A4 := A3.updateRow 3 (M₁ 3)
  have hA4 : A4 = M₁ := by
    ext i j; fin_cases i <;> simp [A4, A3, A2, A1, A0]
  have hA0g : ∀ i, ∑ j, A0 i j * y j = g i := fun _ => rfl
  have hA1g : ∀ i, ∑ j, A1 i j * y j = g i := fun i => by
    by_cases h : i = 0
    · subst h; simp only [A1, Matrix.updateRow_self]; exact hEq 0
    · simp only [A1, Matrix.updateRow_ne h]; exact hA0g i
  have hA2g : ∀ i, ∑ j, A2 i j * y j = g i := fun i => by
    by_cases h : i = 1
    · subst h; simp only [A2, Matrix.updateRow_self]; exact hEq 1
    · simp only [A2, Matrix.updateRow_ne h]; exact hA1g i
  have hA3g : ∀ i, ∑ j, A3 i j * y j = g i := fun i => by
    by_cases h : i = 2
    · subst h; simp only [A3, Matrix.updateRow_self]; exact hEq 2
    · simp only [A3, Matrix.updateRow_ne h]; exact hA2g i
  have he_syz : ∀ i : Fin 4, ∑ j, (M₁ i j - M₂ i j) * y j = 0 := fun i => by
    simp_rw [sub_mul, Finset.sum_sub_distrib]; exact sub_eq_zero.mpr (hEq i)
  have hd1 : A1.det - A0.det ∈ I := by
    have hupd : A1 = A0.updateRow 0 (A0 0 + (M₁ 0 - M₂ 0)) := by
      ext i j; by_cases h : i = 0
      · subst h; simp [A1, A0]
      · simp [A1, Matrix.updateRow_ne h]
    rw [hupd]; exact hstep A0 0 (M₁ 0 - M₂ 0) hA0g (he_syz 0)
  have hd2 : A2.det - A1.det ∈ I := by
    have hupd : A2 = A1.updateRow 1 (A1 1 + (M₁ 1 - M₂ 1)) := by
      ext i j; by_cases h : i = 1
      · subst h; simp [A2, A1, A0]
      · simp [A2, Matrix.updateRow_ne h]
    rw [hupd]; exact hstep A1 1 (M₁ 1 - M₂ 1) hA1g (he_syz 1)
  have hd3 : A3.det - A2.det ∈ I := by
    have hupd : A3 = A2.updateRow 2 (A2 2 + (M₁ 2 - M₂ 2)) := by
      ext i j; by_cases h : i = 2
      · subst h; simp [A3, A2, A1, A0]
      · simp [A3, Matrix.updateRow_ne h]
    rw [hupd]; exact hstep A2 2 (M₁ 2 - M₂ 2) hA2g (he_syz 2)
  have hd4 : A4.det - A3.det ∈ I := by
    have hupd : A4 = A3.updateRow 3 (A3 3 + (M₁ 3 - M₂ 3)) := by
      ext i j; by_cases h : i = 3
      · subst h; simp [A4, A3, A2, A1, A0]
      · simp [A4, Matrix.updateRow_ne h]
    rw [hupd]; exact hstep A3 3 (M₁ 3 - M₂ 3) hA3g (he_syz 3)
  have htel : M₁.det - M₂.det = (A4.det - A3.det) + (A3.det - A2.det) + (A2.det - A1.det) + (A1.det - A0.det) := by
    rw [hA4]; dsimp only [A0]; ring
  rw [htel]
  exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ hd4 hd3) hd2) hd1

end Koszul4

section DivDiffAndBezoutian4

variable {K : Type*} [CommRing K]

/-- Telescoping 4-variable divided difference of a monomial `m : Fin 4 ->0 N` in slot `j : Fin 4`,
returning a polynomial in `X'` (`MvPolynomial (Fin 4) (MvPolynomial (Fin 4) K)`). -/
def monomDivDiff4 (m : Fin 4 →₀ ℕ) (j : Fin 4) :
    MvPolynomial (Fin 4) (MvPolynomial (Fin 4) K) :=
  match j with
  | ⟨0, _⟩ =>
      ∑ k ∈ Finset.range (m 0),
        MvPolynomial.C (MvPolynomial.X 0 ^ (m 0 - 1 - k) * MvPolynomial.X 1 ^ m 1 *
          MvPolynomial.X 2 ^ m 2 * MvPolynomial.X 3 ^ m 3) * MvPolynomial.X 0 ^ k
  | ⟨1, _⟩ =>
      ∑ k ∈ Finset.range (m 1),
        MvPolynomial.C (MvPolynomial.X 1 ^ (m 1 - 1 - k) * MvPolynomial.X 2 ^ m 2 *
          MvPolynomial.X 3 ^ m 3) * (MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ k)
  | ⟨2, _⟩ =>
      ∑ k ∈ Finset.range (m 2),
        MvPolynomial.C (MvPolynomial.X 2 ^ (m 2 - 1 - k) * MvPolynomial.X 3 ^ m 3) *
          (MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 * MvPolynomial.X 2 ^ k)
  | ⟨3, _⟩ =>
      ∑ k ∈ Finset.range (m 3),
        MvPolynomial.C (MvPolynomial.X 3 ^ (m 3 - 1 - k)) *
          (MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 * MvPolynomial.X 2 ^ m 2 * MvPolynomial.X 3 ^ k)

/-- Divided difference `divDiff4 P j` in `4` variables. -/
def divDiff4 (P : MvPolynomial (Fin 4) K) (j : Fin 4) :
    MvPolynomial (Fin 4) (MvPolynomial (Fin 4) K) :=
  ∑ m ∈ P.support, MvPolynomial.C (MvPolynomial.C (P.coeff m)) * monomDivDiff4 m j

/-- Exact telescoping identity: `∑ j : Fin 4, (X j - C (b j)) * eval (C ∘ b) (divDiff4 P j) = P - C (eval b P)`. -/
lemma eval_divDiff4_identity (P : MvPolynomial (Fin 4) K) (b : Fin 4 → K) :
    ∑ j : Fin 4, (MvPolynomial.X j - MvPolynomial.C (b j)) *
      MvPolynomial.eval (fun k => MvPolynomial.C (b k)) (divDiff4 P j) =
      P - MvPolynomial.C (MvPolynomial.eval b P) := by
  have hmon : ∀ m : Fin 4 →₀ ℕ,
      ∑ j : Fin 4, (MvPolynomial.X j - MvPolynomial.C (b j)) *
        MvPolynomial.eval (fun k => MvPolynomial.C (b k)) (monomDivDiff4 m j) =
        MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 * MvPolynomial.X 2 ^ m 2 * MvPolynomial.X 3 ^ m 3 -
        MvPolynomial.C (b 0 ^ m 0 * b 1 ^ m 1 * b 2 ^ m 2 * b 3 ^ m 3) := fun m => by
    rw [Fin.sum_univ_four]
    have ht0 : (MvPolynomial.X 0 - MvPolynomial.C (b 0)) *
        MvPolynomial.eval (fun k => MvPolynomial.C (b k)) (monomDivDiff4 m 0) =
        (MvPolynomial.X 0 ^ m 0 - MvPolynomial.C (b 0) ^ m 0) *
          (MvPolynomial.X 1 ^ m 1 * MvPolynomial.X 2 ^ m 2 * MvPolynomial.X 3 ^ m 3) := by
      dsimp only [monomDivDiff4]; rw [map_sum, Finset.mul_sum]
      have hs : ∑ k ∈ Finset.range (m 0),
          (MvPolynomial.X (0 : Fin 4) - MvPolynomial.C (b 0)) *
            ((MvPolynomial.X (0 : Fin 4) ^ (m 0 - 1 - k) * MvPolynomial.X 1 ^ m 1 * MvPolynomial.X 2 ^ m 2 *
              MvPolynomial.X 3 ^ m 3) * MvPolynomial.C (b 0) ^ k) =
          (MvPolynomial.X (0 : Fin 4) - MvPolynomial.C (b 0)) *
            (∑ k ∈ Finset.range (m 0), MvPolynomial.X (0 : Fin 4) ^ (m 0 - 1 - k) * MvPolynomial.C (b 0) ^ k) *
            (MvPolynomial.X 1 ^ m 1 * MvPolynomial.X 2 ^ m 2 * MvPolynomial.X 3 ^ m 3) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
      refine hs.trans ?_; rw [telescoping_pow]
    have ht1 : (MvPolynomial.X 1 - MvPolynomial.C (b 1)) *
        MvPolynomial.eval (fun k => MvPolynomial.C (b k)) (monomDivDiff4 m 1) =
        MvPolynomial.C (b 0) ^ m 0 * (MvPolynomial.X 1 ^ m 1 - MvPolynomial.C (b 1) ^ m 1) *
          (MvPolynomial.X 2 ^ m 2 * MvPolynomial.X 3 ^ m 3) := by
      dsimp only [monomDivDiff4]; rw [map_sum, Finset.mul_sum]
      have hs : ∑ k ∈ Finset.range (m 1),
          (MvPolynomial.X (1 : Fin 4) - MvPolynomial.C (b 1)) *
            ((MvPolynomial.X (1 : Fin 4) ^ (m 1 - 1 - k) * MvPolynomial.X 2 ^ m 2 * MvPolynomial.X 3 ^ m 3) *
              (MvPolynomial.C (b 0) ^ m 0 * MvPolynomial.C (b 1) ^ k)) =
          MvPolynomial.C (b 0) ^ m 0 *
            ((MvPolynomial.X (1 : Fin 4) - MvPolynomial.C (b 1)) *
              ∑ k ∈ Finset.range (m 1), MvPolynomial.X (1 : Fin 4) ^ (m 1 - 1 - k) * MvPolynomial.C (b 1) ^ k) *
            (MvPolynomial.X 2 ^ m 2 * MvPolynomial.X 3 ^ m 3) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
      refine hs.trans ?_; rw [telescoping_pow]
    have ht2 : (MvPolynomial.X 2 - MvPolynomial.C (b 2)) *
        MvPolynomial.eval (fun k => MvPolynomial.C (b k)) (monomDivDiff4 m 2) =
        MvPolynomial.C (b 0) ^ m 0 * MvPolynomial.C (b 1) ^ m 1 *
          (MvPolynomial.X 2 ^ m 2 - MvPolynomial.C (b 2) ^ m 2) * MvPolynomial.X 3 ^ m 3 := by
      dsimp only [monomDivDiff4]; rw [map_sum, Finset.mul_sum]
      have hs : ∑ k ∈ Finset.range (m 2),
          (MvPolynomial.X (2 : Fin 4) - MvPolynomial.C (b 2)) *
            ((MvPolynomial.X (2 : Fin 4) ^ (m 2 - 1 - k) * MvPolynomial.X 3 ^ m 3) *
              (MvPolynomial.C (b 0) ^ m 0 * MvPolynomial.C (b 1) ^ m 1 * MvPolynomial.C (b 2) ^ k)) =
          MvPolynomial.C (b 0) ^ m 0 * MvPolynomial.C (b 1) ^ m 1 *
            ((MvPolynomial.X (2 : Fin 4) - MvPolynomial.C (b 2)) *
              ∑ k ∈ Finset.range (m 2), MvPolynomial.X (2 : Fin 4) ^ (m 2 - 1 - k) * MvPolynomial.C (b 2) ^ k) *
            MvPolynomial.X 3 ^ m 3 := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
      refine hs.trans ?_; rw [telescoping_pow]
    have ht3 : (MvPolynomial.X 3 - MvPolynomial.C (b 3)) *
        MvPolynomial.eval (fun k => MvPolynomial.C (b k)) (monomDivDiff4 m 3) =
        MvPolynomial.C (b 0) ^ m 0 * MvPolynomial.C (b 1) ^ m 1 * MvPolynomial.C (b 2) ^ m 2 *
          (MvPolynomial.X 3 ^ m 3 - MvPolynomial.C (b 3) ^ m 3) := by
      dsimp only [monomDivDiff4]; rw [map_sum, Finset.mul_sum]
      have hs : ∑ k ∈ Finset.range (m 3),
          (MvPolynomial.X (3 : Fin 4) - MvPolynomial.C (b 3)) *
            (MvPolynomial.X (3 : Fin 4) ^ (m 3 - 1 - k) *
              (MvPolynomial.C (b 0) ^ m 0 * MvPolynomial.C (b 1) ^ m 1 * MvPolynomial.C (b 2) ^ m 2 *
                MvPolynomial.C (b 3) ^ k)) =
          MvPolynomial.C (b 0) ^ m 0 * MvPolynomial.C (b 1) ^ m 1 * MvPolynomial.C (b 2) ^ m 2 *
            ((MvPolynomial.X (3 : Fin 4) - MvPolynomial.C (b 3)) *
              ∑ k ∈ Finset.range (m 3), MvPolynomial.X (3 : Fin 4) ^ (m 3 - 1 - k) * MvPolynomial.C (b 3) ^ k) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
      refine hs.trans ?_; rw [telescoping_pow]
    rw [ht0, ht1, ht2, ht3]
    simp only [map_mul, map_pow]
    ring
  conv_rhs => rw [P.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  unfold divDiff4
  simp_rw [map_sum, map_mul, MvPolynomial.eval_C, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hfac : ∑ j : Fin 4,
      (MvPolynomial.X j - MvPolynomial.C (b j)) *
        (MvPolynomial.C (P.coeff m) * MvPolynomial.eval (fun k => MvPolynomial.C (b k)) (monomDivDiff4 m j)) =
      MvPolynomial.C (P.coeff m) * ∑ j : Fin 4,
        (MvPolynomial.X j - MvPolynomial.C (b j)) *
          MvPolynomial.eval (fun k => MvPolynomial.C (b k)) (monomDivDiff4 m j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  rw [hfac, hmon m, MvPolynomial.eval_monomial, MvPolynomial.monomial_eq,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_four, Fin.prod_univ_four]
  simp only [map_mul]
  ring

/-- `4 x 4` Bezoutian determinant of `Q : Fin 4 -> MvPolynomial (Fin 4) K`. -/
def bezoutian4 (Q : Fin 4 → MvPolynomial (Fin 4) K) :
    MvPolynomial (Fin 4) (MvPolynomial (Fin 4) K) :=
  (Matrix.of fun i j => divDiff4 (Q i) j).det

lemma eval_bezoutian4 (Q : Fin 4 → MvPolynomial (Fin 4) K) (b : Fin 4 → K) :
    MvPolynomial.eval (fun k => MvPolynomial.C (b k)) (bezoutian4 Q) =
      (Matrix.of fun i j => MvPolynomial.eval (fun k => MvPolynomial.C (b k)) (divDiff4 (Q i) j)).det := by
  unfold bezoutian4
  exact RingHom.map_det (MvPolynomial.eval (fun k => MvPolynomial.C (b k))) _

private lemma support_C_mul_X_pow_subset4 {A : Type*} [CommRing A] (c : A) (e0 e1 e2 e3 : ℕ) :
    ∀ α ∈ (MvPolynomial.C c *
        (MvPolynomial.X (0 : Fin 4) ^ e0 * MvPolynomial.X 1 ^ e1 *
          MvPolynomial.X 2 ^ e2 * MvPolynomial.X 3 ^ e3 : MvPolynomial (Fin 4) A)).support,
      α 0 = e0 ∧ α 1 = e1 ∧ α 2 = e2 ∧ α 3 = e3 := by
  intro α hα
  have hmon : (MvPolynomial.C c *
        (MvPolynomial.X (0 : Fin 4) ^ e0 * MvPolynomial.X 1 ^ e1 *
          MvPolynomial.X 2 ^ e2 * MvPolynomial.X 3 ^ e3 : MvPolynomial (Fin 4) A)) =
      MvPolynomial.monomial
        (Finsupp.single 0 e0 + Finsupp.single 1 e1 + Finsupp.single 2 e2 + Finsupp.single 3 e3) c := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.X, MvPolynomial.X,
      MvPolynomial.monomial_pow, MvPolynomial.monomial_pow, MvPolynomial.monomial_pow, MvPolynomial.monomial_pow,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
      MvPolynomial.C_mul_monomial]
    simp [Finsupp.smul_single]
  rw [hmon] at hα
  have heq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hα)
  rw [heq]; simp

private lemma support_C_eq_zero4 {A : Type*} [CommRing A] {c : A} {β : Fin 4 →₀ ℕ}
    (hβ : β ∈ (MvPolynomial.C c : MvPolynomial (Fin 4) A).support) : β = 0 := by
  rw [MvPolynomial.C_apply] at hβ
  exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hβ)

lemma support5BJ4_divDiff4_0 {P : MvPolynomial (Fin 4) K} {B J : ℕ}
    (hP : ∀ m ∈ P.support, m ∈ Support5BJ4 B J) {α : Fin 4 →₀ ℕ} (hα : α ∈ (divDiff4 P 0).support) :
    1 ≤ B ∧ α ∈ Support5BJ4 (B - 1) 0 := by
  unfold divDiff4 at hα
  obtain ⟨m, hm, hαm⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hα)
  have hαm' : α ∈ (monomDivDiff4 (K := K) m 0).support := by
    obtain ⟨β, hβ, γ, hγ, hadd⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hαm)
    have hβ0 : β = 0 := support_C_eq_zero4 hβ
    subst hβ0; rw [zero_add] at hadd; exact hadd ▸ hγ
  dsimp only [monomDivDiff4] at hαm'
  obtain ⟨k, hk, hαk⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hαm')
  have hk_lt : k < m 0 := Finset.mem_range.mp hk
  have hterm : MvPolynomial.C (MvPolynomial.X 0 ^ (m 0 - 1 - k) * MvPolynomial.X 1 ^ m 1 *
        MvPolynomial.X 2 ^ m 2 * MvPolynomial.X 3 ^ m 3 : MvPolynomial (Fin 4) K) *
      (MvPolynomial.X (0 : Fin 4) : MvPolynomial (Fin 4) (MvPolynomial (Fin 4) K)) ^ k =
      MvPolynomial.C (MvPolynomial.X 0 ^ (m 0 - 1 - k) * MvPolynomial.X 1 ^ m 1 *
        MvPolynomial.X 2 ^ m 2 * MvPolynomial.X 3 ^ m 3) *
        (MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ 0 * MvPolynomial.X 2 ^ 0 * MvPolynomial.X 3 ^ 0) := by simp
  rw [hterm] at hαk
  obtain ⟨h0, h1, h2, h3⟩ := support_C_mul_X_pow_subset4 _ k 0 0 0 α hαk
  have hm_cap := hP m hm
  simp only [Support5BJ4, Set.mem_ofPred_eq] at hm_cap ⊢
  exact ⟨by omega, by omega, by omega⟩

lemma support5BJ4_divDiff4_1 {P : MvPolynomial (Fin 4) K} {B J : ℕ}
    (hP : ∀ m ∈ P.support, m ∈ Support5BJ4 B J) {α : Fin 4 →₀ ℕ} (hα : α ∈ (divDiff4 P 1).support) :
    1 ≤ B ∧ 1 ≤ J ∧ α ∈ Support5BJ4 (B - 1) (J - 1) := by
  unfold divDiff4 at hα
  obtain ⟨m, hm, hαm⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hα)
  have hαm' : α ∈ (monomDivDiff4 (K := K) m 1).support := by
    obtain ⟨β, hβ, γ, hγ, hadd⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hαm)
    have hβ0 : β = 0 := support_C_eq_zero4 hβ
    subst hβ0; rw [zero_add] at hadd; exact hadd ▸ hγ
  dsimp only [monomDivDiff4] at hαm'
  obtain ⟨k, hk, hαk⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hαm')
  have hk_lt : k < m 1 := Finset.mem_range.mp hk
  have hterm : MvPolynomial.C (MvPolynomial.X 1 ^ (m 1 - 1 - k) * MvPolynomial.X 2 ^ m 2 *
        MvPolynomial.X 3 ^ m 3 : MvPolynomial (Fin 4) K) *
      ((MvPolynomial.X (0 : Fin 4) : MvPolynomial (Fin 4) (MvPolynomial (Fin 4) K)) ^ m 0 *
        MvPolynomial.X 1 ^ k) =
      MvPolynomial.C (MvPolynomial.X 1 ^ (m 1 - 1 - k) * MvPolynomial.X 2 ^ m 2 *
        MvPolynomial.X 3 ^ m 3) *
        (MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ k * MvPolynomial.X 2 ^ 0 * MvPolynomial.X 3 ^ 0) := by simp
  rw [hterm] at hαk
  obtain ⟨h0, h1, h2, h3⟩ := support_C_mul_X_pow_subset4 _ (m 0) k 0 0 α hαk
  have hm_cap := hP m hm
  simp only [Support5BJ4, Set.mem_ofPred_eq] at hm_cap ⊢
  exact ⟨by omega, by omega, by omega, by omega⟩

lemma support5BJ4_divDiff4_2 {P : MvPolynomial (Fin 4) K} {B J : ℕ}
    (hP : ∀ m ∈ P.support, m ∈ Support5BJ4 B J) {α : Fin 4 →₀ ℕ} (hα : α ∈ (divDiff4 P 2).support) :
    1 ≤ B ∧ 2 ≤ J ∧ α ∈ Support5BJ4 (B - 1) (J - 2) := by
  unfold divDiff4 at hα
  obtain ⟨m, hm, hαm⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hα)
  have hαm' : α ∈ (monomDivDiff4 (K := K) m 2).support := by
    obtain ⟨β, hβ, γ, hγ, hadd⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hαm)
    have hβ0 : β = 0 := support_C_eq_zero4 hβ
    subst hβ0; rw [zero_add] at hadd; exact hadd ▸ hγ
  dsimp only [monomDivDiff4] at hαm'
  obtain ⟨k, hk, hαk⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hαm')
  have hk_lt : k < m 2 := Finset.mem_range.mp hk
  have hterm : MvPolynomial.C (MvPolynomial.X 2 ^ (m 2 - 1 - k) *
        MvPolynomial.X 3 ^ m 3 : MvPolynomial (Fin 4) K) *
      ((MvPolynomial.X (0 : Fin 4) : MvPolynomial (Fin 4) (MvPolynomial (Fin 4) K)) ^ m 0 *
        MvPolynomial.X 1 ^ m 1 * MvPolynomial.X 2 ^ k) =
      MvPolynomial.C (MvPolynomial.X 2 ^ (m 2 - 1 - k) * MvPolynomial.X 3 ^ m 3) *
        (MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 * MvPolynomial.X 2 ^ k * MvPolynomial.X 3 ^ 0) := by simp
  rw [hterm] at hαk
  obtain ⟨h0, h1, h2, h3⟩ := support_C_mul_X_pow_subset4 _ (m 0) (m 1) k 0 α hαk
  have hm_cap := hP m hm
  simp only [Support5BJ4, Set.mem_ofPred_eq] at hm_cap ⊢
  exact ⟨by omega, by omega, by omega, by omega⟩

lemma support5BJ4_divDiff4_3 {P : MvPolynomial (Fin 4) K} {B J : ℕ}
    (hP : ∀ m ∈ P.support, m ∈ Support5BJ4 B J) {α : Fin 4 →₀ ℕ} (hα : α ∈ (divDiff4 P 3).support) :
    1 ≤ B ∧ 3 ≤ J ∧ α ∈ Support5BJ4 (B - 1) (J - 3) := by
  unfold divDiff4 at hα
  obtain ⟨m, hm, hαm⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hα)
  have hαm' : α ∈ (monomDivDiff4 (K := K) m 3).support := by
    obtain ⟨β, hβ, γ, hγ, hadd⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hαm)
    have hβ0 : β = 0 := support_C_eq_zero4 hβ
    subst hβ0; rw [zero_add] at hadd; exact hadd ▸ hγ
  dsimp only [monomDivDiff4] at hαm'
  obtain ⟨k, hk, hαk⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hαm')
  have hk_lt : k < m 3 := Finset.mem_range.mp hk
  obtain ⟨h0, h1, h2, h3⟩ := support_C_mul_X_pow_subset4 _ (m 0) (m 1) (m 2) k α hαk
  have hm_cap := hP m hm
  simp only [Support5BJ4, Set.mem_ofPred_eq] at hm_cap ⊢
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Every `X'`-monomial in the `4 x 4` Bezoutian `bezoutian4 Q` lies in `Support5BJ4 L0.1 L0.2.1`
when the `(B, J)` caps of `Q 0, Q 1, Q 2, Q 3` sum to at most `(L0.1 + 4, L0.2.1 + 6)`. -/
lemma support5BJ4_bezoutian4 {L0 : Cap5} {s : Fin 4 → Cap5}
    {Q : Fin 4 → MvPolynomial (Fin 4) K}
    (hsB : (s 0).1 + (s 1).1 + (s 2).1 + (s 3).1 ≤ L0.1 + 4)
    (hsJ : (s 0).2.1 + (s 1).2.1 + (s 2).2.1 + (s 3).2.1 ≤ L0.2.1 + 6)
    (hQ : ∀ i, ∀ m ∈ (Q i).support, m ∈ Support5BJ4 (s i).1 (s i).2.1) :
    ∀ α ∈ (bezoutian4 Q).support, α ∈ Support5BJ4 L0.1 L0.2.1 := by
  intro α hα
  have hdet_eq : bezoutian4 Q = ∑ σ : Equiv.Perm (Fin 4),
      (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin 4, divDiff4 (Q (σ i)) i := by
    unfold bezoutian4; exact Matrix.det_apply (Matrix.of fun i j => divDiff4 (Q i) j)
  rw [hdet_eq] at hα
  obtain ⟨σ, _, hασ⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hα)
  have hαprod : α ∈ (∏ i : Fin 4, divDiff4 (Q (σ i)) i).support := by
    have hsmul : (Equiv.Perm.sign σ : ℤ) • (∏ i : Fin 4, divDiff4 (Q (σ i)) i) =
        MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin 4) K) *
          (∏ i : Fin 4, divDiff4 (Q (σ i)) i) := by
      rw [zsmul_eq_mul, map_intCast]
    rw [hsmul] at hασ
    obtain ⟨β, hβ, γ, hγ, hadd⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hασ)
    have hβ0 : β = 0 := support_C_eq_zero4 hβ
    subst hβ0; rw [zero_add] at hadd; exact hadd ▸ hγ
  rw [Fin.prod_univ_four] at hαprod
  obtain ⟨α012, hα012, α3, hα3, hadd3⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hαprod)
  obtain ⟨α01, hα01, α2, hα2, hadd2⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hα012)
  obtain ⟨α0, hα0, α1, hα1, hadd1⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hα01)
  have hα_eq : α = α0 + α1 + α2 + α3 := by rw [← hadd3, ← hadd2, ← hadd1]
  obtain ⟨hb0, hc0⟩ := support5BJ4_divDiff4_0 (hQ (σ 0)) hα0
  obtain ⟨hb1, hj1, hc1⟩ := support5BJ4_divDiff4_1 (hQ (σ 1)) hα1
  obtain ⟨hb2, hj2, hc2⟩ := support5BJ4_divDiff4_2 (hQ (σ 2)) hα2
  obtain ⟨hb3, hj3, hc3⟩ := support5BJ4_divDiff4_3 (hQ (σ 3)) hα3
  have hsumB : (s (σ 0)).1 + (s (σ 1)).1 + (s (σ 2)).1 + (s (σ 3)).1 =
      (s 0).1 + (s 1).1 + (s 2).1 + (s 3).1 := by
    have := Equiv.sum_comp σ (fun i => (s i).1); simpa [Fin.sum_univ_four] using this
  have hsumJ : (s (σ 0)).2.1 + (s (σ 1)).2.1 + (s (σ 2)).2.1 + (s (σ 3)).2.1 =
      (s 0).2.1 + (s 1).2.1 + (s 2).2.1 + (s 3).2.1 := by
    have := Equiv.sum_comp σ (fun i => (s i).2.1); simpa [Fin.sum_univ_four] using this
  rw [hα_eq]
  simp only [Support5BJ4, Set.mem_ofPred_eq, Finsupp.coe_add, Pi.add_apply] at hc0 hc1 hc2 hc3 ⊢
  exact ⟨by omega, by omega⟩

end DivDiffAndBezoutian4

section LocalExtraction4

variable {K : Type*} [Field K]

/-- Linear functional extracting the `(N-1, N-1, N-1, N-1)` coefficient around `a : Fin 4 -> K`. -/
def extractTopCoeff4 (a : Fin 4 → K) (N : ℕ) : MvPolynomial (Fin 4) K →ₗ[K] K :=
  (MvPolynomial.lcoeff K (Finsupp.single 0 (N - 1) + Finsupp.single 1 (N - 1) +
    Finsupp.single 2 (N - 1) + Finsupp.single 3 (N - 1))).comp (translateEquiv4 a).toLinearMap

lemma extractTopCoeff4_eq_zero_of_mem_J (a : Fin 4 → K) {N : ℕ} (hN : 1 ≤ N)
    {h : MvPolynomial (Fin 4) K}
    (hh : h ∈ Ideal.span ({(MvPolynomial.X 0 - MvPolynomial.C (a 0)) ^ N,
      (MvPolynomial.X 1 - MvPolynomial.C (a 1)) ^ N,
      (MvPolynomial.X 2 - MvPolynomial.C (a 2)) ^ N,
      (MvPolynomial.X 3 - MvPolynomial.C (a 3)) ^ N} : Set (MvPolynomial (Fin 4) K))) :
    extractTopCoeff4 a N h = 0 := by
  let topExp : Fin 4 →₀ ℕ :=
    Finsupp.single 0 (N - 1) + Finsupp.single 1 (N - 1) +
      Finsupp.single 2 (N - 1) + Finsupp.single 3 (N - 1)
  have htop_lt : ∀ i : Fin 4, topExp i < N := fun i => by fin_cases i <;> simp [topExp] <;> omega
  have hgen : ∀ i : Fin 4, ∀ q : MvPolynomial (Fin 4) K,
      extractTopCoeff4 a N (q * (MvPolynomial.X i - MvPolynomial.C (a i)) ^ N) = 0 := fun i q => by
    change (translateEquiv4 a (q * (MvPolynomial.X i - MvPolynomial.C (a i)) ^ N)).coeff topExp = 0
    rw [map_mul, map_pow, translateEquiv4_X_sub_C, MvPolynomial.X, MvPolynomial.monomial_pow,
      MvPolynomial.coeff_mul_monomial']
    refine ite_eq_right fun hle => ?_
    have hli := hle i
    simp [Finsupp.smul_single] at hli
    have := htop_lt i; omega
  have hmem_all : ∀ x ∈ Ideal.span ({(MvPolynomial.X 0 - MvPolynomial.C (a 0)) ^ N,
      (MvPolynomial.X 1 - MvPolynomial.C (a 1)) ^ N,
      (MvPolynomial.X 2 - MvPolynomial.C (a 2)) ^ N,
      (MvPolynomial.X 3 - MvPolynomial.C (a 3)) ^ N} : Set (MvPolynomial (Fin 4) K)),
      ∀ r : MvPolynomial (Fin 4) K, extractTopCoeff4 a N (r * x) = 0 := by
    intro x hx
    refine Submodule.span_induction
      (p := fun y _ => ∀ r : MvPolynomial (Fin 4) K, extractTopCoeff4 a N (r * y) = 0)
      ?_ (fun r => by rw [mul_zero, map_zero])
      (fun y z _ _ hy hz r => by rw [mul_add, map_add, hy r, hz r, add_zero])
      (fun c y _ hy r => by
        change extractTopCoeff4 a N (r * (c * y)) = 0
        rw [← mul_assoc]; exact hy (r * c)) hx
    rintro _ (rfl | rfl | rfl | rfl) r
    · exact hgen 0 r
    · exact hgen 1 r
    · exact hgen 2 r
    · exact hgen 3 r
  simpa using hmem_all h hh 1

lemma coeff_zero_eq_eval_zero4 (p : MvPolynomial (Fin 4) K) :
    p.coeff 0 = MvPolynomial.eval (0 : Fin 4 → K) p := by
  conv_rhs => rw [p.as_sum]
  rw [map_sum]
  by_cases h0 : (0 : Fin 4 →₀ ℕ) ∈ p.support
  · rw [Finset.sum_eq_single (0 : Fin 4 →₀ ℕ)]
    · simp
    · intro m _ hm0
      rw [MvPolynomial.eval_monomial]
      have hex : ∃ i : Fin 4, m i ≠ 0 := by by_contra h; push Not at h; exact hm0 (Finsupp.ext h)
      obtain ⟨i, hi⟩ := hex
      have hprod0 : (m.prod fun j k => (0 : Fin 4 → K) j ^ k) = 0 := by
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)
      rw [hprod0, mul_zero]
    · intro hnot; exact absurd h0 hnot
  · rw [MvPolynomial.notMem_support_iff.mp h0]
    symm
    refine Finset.sum_eq_zero fun m hm => ?_
    have hm0 : m ≠ 0 := fun h => h0 (h ▸ hm)
    obtain ⟨i, hi⟩ : ∃ i : Fin 4, m i ≠ 0 := by by_contra h; push Not at h; exact hm0 (Finsupp.ext h)
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi), mul_zero]

lemma extractTopCoeff4_s_pow_mul (a : Fin 4 → K) {N : ℕ} (s : MvPolynomial (Fin 4) K) :
    extractTopCoeff4 a N
      (s ^ 4 * ((MvPolynomial.X 0 - MvPolynomial.C (a 0)) * (MvPolynomial.X 1 - MvPolynomial.C (a 1)) *
        (MvPolynomial.X 2 - MvPolynomial.C (a 2)) * (MvPolynomial.X 3 - MvPolynomial.C (a 3))) ^ (N - 1)) =
      (MvPolynomial.eval a s) ^ 4 := by
  let topExp : Fin 4 →₀ ℕ :=
    Finsupp.single 0 (N - 1) + Finsupp.single 1 (N - 1) +
      Finsupp.single 2 (N - 1) + Finsupp.single 3 (N - 1)
  change (translateEquiv4 a
    (s ^ 4 * ((MvPolynomial.X 0 - MvPolynomial.C (a 0)) * (MvPolynomial.X 1 - MvPolynomial.C (a 1)) *
      (MvPolynomial.X 2 - MvPolynomial.C (a 2)) * (MvPolynomial.X 3 - MvPolynomial.C (a 3))) ^ (N - 1))).coeff topExp = _
  rw [map_mul, map_pow, map_pow, map_mul, map_mul, map_mul,
    translateEquiv4_X_sub_C, translateEquiv4_X_sub_C, translateEquiv4_X_sub_C, translateEquiv4_X_sub_C]
  have hmon : ((MvPolynomial.X (0 : Fin 4) * MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3 :
      MvPolynomial (Fin 4) K) ^ (N - 1)) = MvPolynomial.monomial topExp (1 : K) := by
    rw [mul_pow, mul_pow, mul_pow, MvPolynomial.X, MvPolynomial.X, MvPolynomial.X, MvPolynomial.X,
      MvPolynomial.monomial_pow, MvPolynomial.monomial_pow, MvPolynomial.monomial_pow, MvPolynomial.monomial_pow,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial]
    simp [topExp, Finsupp.smul_single]
  rw [hmon]
  have hcoeff : ((translateEquiv4 a s) ^ 4 * MvPolynomial.monomial topExp (1 : K)).coeff (0 + topExp) =
      ((translateEquiv4 a s) ^ 4).coeff 0 * 1 := MvPolynomial.coeff_mul_monomial _ _ _ _
  rw [zero_add, mul_one] at hcoeff
  rw [hcoeff, coeff_zero_eq_eval_zero4, map_pow, eval_zero_translateEquiv4]

lemma det_mem_J_of_ne4 (a b : Fin 4 → K) (hba : b ≠ a) {N : ℕ}
    (A : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K))
    (s : MvPolynomial (Fin 4) K)
    (hEq : ∀ i : Fin 4, ∑ j : Fin 4, A i j * (MvPolynomial.X j - MvPolynomial.C (b j)) =
      s * (MvPolynomial.X i - MvPolynomial.C (a i)) ^ N) :
    A.det ∈ Ideal.span ({(MvPolynomial.X 0 - MvPolynomial.C (a 0)) ^ N,
      (MvPolynomial.X 1 - MvPolynomial.C (a 1)) ^ N,
      (MvPolynomial.X 2 - MvPolynomial.C (a 2)) ^ N,
      (MvPolynomial.X 3 - MvPolynomial.C (a 3)) ^ N} : Set (MvPolynomial (Fin 4) K)) := by
  let y : Fin 4 → MvPolynomial (Fin 4) K := fun i => MvPolynomial.X i - MvPolynomial.C (a i)
  let J : Ideal (MvPolynomial (Fin 4) K) := Ideal.span ({y 0 ^ N, y 1 ^ N, y 2 ^ N, y 3 ^ N} : Set _)
  have hy_mem : ∀ i : Fin 4, y i ^ N ∈ J := fun i => by
    fin_cases i <;> exact Ideal.subset_span (by simp)
  obtain ⟨k, hk⟩ : ∃ k : Fin 4, b k ≠ a k := by by_contra h; push Not at h; exact hba (funext h)
  have hdet_mul : A.det * (MvPolynomial.X k - MvPolynomial.C (b k)) ∈ J := by
    have hmul : A.det * (MvPolynomial.X k - MvPolynomial.C (b k)) =
        ∑ i : Fin 4, (A.adjugate k i * s) * y i ^ N := by
      have hadj : ∀ j : Fin 4, (A.adjugate * A) k j = if k = j then A.det else 0 := fun j => by
        rw [Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply]
        split_ifs <;> simp
      have h1 : A.det * (MvPolynomial.X k - MvPolynomial.C (b k)) =
          ∑ j : Fin 4, (A.adjugate * A) k j * (MvPolynomial.X j - MvPolynomial.C (b j)) := by
        simp_rw [hadj]
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk; simp [hjk.symm]
        · intro hnot; exact absurd (Finset.mem_univ k) hnot
      rw [h1]
      simp_rw [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc, ← hEq i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hmul]
    exact Ideal.sum_mem J fun i _ => Ideal.mul_mem_left J (A.adjugate k i * s) (hy_mem i)
  let c : K := a k - b k
  have hc : c ≠ 0 := sub_ne_zero.mpr hk.symm
  have hshift : MvPolynomial.X k - MvPolynomial.C (b k) = y k + MvPolynomial.C c := by
    dsimp only [y, c]; rw [map_sub]; ring
  rw [hshift] at hdet_mul
  let u : MvPolynomial (Fin 4) K :=
    MvPolynomial.C c⁻¹ * ∑ m ∈ Finset.range N,
      (1 : MvPolynomial (Fin 4) K) ^ (N - 1 - m) * (-MvPolynomial.C c⁻¹ * y k) ^ m
  have hu_mul : (y k + MvPolynomial.C c) * u = 1 - (-MvPolynomial.C c⁻¹ * y k) ^ N := by
    have h1 : (y k + MvPolynomial.C c) * MvPolynomial.C c⁻¹ = 1 - (-MvPolynomial.C c⁻¹ * y k) := by
      rw [add_mul, ← map_mul, mul_inv_cancel₀ hc, map_one]; ring
    dsimp only [u]
    rw [← mul_assoc, h1, telescoping_pow (1 : MvPolynomial (Fin 4) K) (-MvPolynomial.C c⁻¹ * y k) N, one_pow]
  have hdet_eq : A.det = (A.det * (y k + MvPolynomial.C c)) * u +
      (A.det * (-MvPolynomial.C c⁻¹) ^ N) * y k ^ N := by
    calc A.det = A.det * (1 - (-MvPolynomial.C c⁻¹ * y k) ^ N) +
            A.det * (-MvPolynomial.C c⁻¹ * y k) ^ N := by ring
      _ = A.det * ((y k + MvPolynomial.C c) * u) +
            A.det * ((-MvPolynomial.C c⁻¹) ^ N * y k ^ N) := by rw [hu_mul, mul_pow]
      _ = (A.det * (y k + MvPolynomial.C c)) * u +
            (A.det * (-MvPolynomial.C c⁻¹) ^ N) * y k ^ N := by ring
  rw [hdet_eq]
  exact Ideal.add_mem J (Ideal.mul_mem_right u J hdet_mul)
    (Ideal.mul_mem_left J (A.det * (-MvPolynomial.C c⁻¹) ^ N) (hy_mem k))

private lemma mem_span_quad_iff {A : Type*} [CommRing A] (q0 q1 q2 q3 x : A) :
    x ∈ Ideal.span ({q0, q1, q2, q3} : Set A) ↔
      ∃ c0 c1 c2 c3 : A, x = c0 * q0 + c1 * q1 + c2 * q2 + c3 * q3 := by
  constructor
  · intro hx
    rw [Ideal.mem_span_insert] at hx; obtain ⟨c0, y1, hy1, rfl⟩ := hx
    rw [Ideal.mem_span_insert] at hy1; obtain ⟨c1, y2, hy2, rfl⟩ := hy1
    rw [Ideal.mem_span_insert] at hy2; obtain ⟨c2, y3, hy3, rfl⟩ := hy2
    rw [Ideal.mem_span_singleton] at hy3; obtain ⟨c3, rfl⟩ := hy3
    exact ⟨c0, c1, c2, c3, by ring⟩
  · rintro ⟨c0, c1, c2, c3, rfl⟩
    exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _
      (Ideal.mul_mem_left _ c0 (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ c1 (Ideal.subset_span (by simp))))
      (Ideal.mul_mem_left _ c2 (Ideal.subset_span (by simp))))
      (Ideal.mul_mem_left _ c3 (Ideal.subset_span (by simp)))

lemma minimal_prime_local_power4 (Q : Fin 4 → MvPolynomial (Fin 4) K) (a : Fin 4 → K)
    (hmin : (Ideal.span ({Q 0, Q 1, Q 2, Q 3} : Set (MvPolynomial (Fin 4) K))).IsMinimalPrime
      (RingHom.ker (MvPolynomial.eval a))) :
    ∃ (N : ℕ) (s : MvPolynomial (Fin 4) K)
      (C_mat : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K)),
      1 ≤ N ∧ MvPolynomial.eval a s ≠ 0 ∧
      ∀ i : Fin 4, s * (MvPolynomial.X i - MvPolynomial.C (a i)) ^ N = ∑ l : Fin 4, C_mat i l * Q l := by
  let R := MvPolynomial (Fin 4) K
  let I : Ideal R := Ideal.span ({Q 0, Q 1, Q 2, Q 3} : Set R)
  let M : Ideal R := RingHom.ker (MvPolynomial.eval a)
  have hM_max : M.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective (MvPolynomial.eval a) (fun c => ⟨MvPolynomial.C c, MvPolynomial.eval_C c⟩)
  have : M.IsPrime := hM_max.isPrime
  let R_M := Localization.AtPrime M
  let ι : R →+* R_M := algebraMap R R_M
  let I_M : Ideal R_M := I.map ι
  let M_M : Ideal R_M := M.map ι
  have hrad : M_M ≤ I_M.radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P ⟨hIP, hP_prime⟩ => ?_
    have hP_comap_prime : (P.comap ι).IsPrime := Ideal.IsPrime.comap ι
    have hI_le : I ≤ P.comap ι := Ideal.map_le_iff_le_comap.mp hIP
    have hP_le_M : P.comap ι ≤ M := fun x hx => by
      by_contra hxM
      have hunit : IsUnit (ι x) := IsLocalization.map_units R_M (⟨x, hxM⟩ : M.primeCompl)
      exact hP_prime.ne_top (Ideal.eq_top_of_isUnit_mem P hx hunit)
    exact Ideal.map_le_iff_le_comap.mpr (hmin.2 ⟨hP_comap_prime, hI_le⟩ hP_le_M)
  have hpow : ∀ i : Fin 4, ∃ (n : ℕ) (t : R), MvPolynomial.eval a t ≠ 0 ∧
      t * (MvPolynomial.X i - MvPolynomial.C (a i)) ^ n ∈ I := fun i => by
    have hxi_M : MvPolynomial.X i - MvPolynomial.C (a i) ∈ M := by
      rw [RingHom.mem_ker, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_self]
    obtain ⟨n, hn⟩ := hrad (Ideal.mem_map_of_mem ι hxi_M)
    rw [← map_pow, IsLocalization.mem_map_algebraMap_iff M.primeCompl R_M] at hn
    obtain ⟨⟨⟨y, hyI⟩, ⟨t, htM⟩⟩, hty⟩ := hn
    have hinj : Function.Injective ι :=
      IsLocalization.injective R_M (M := M.primeCompl) (fun x hx => mem_nonZeroDivisors_of_ne_zero
        (fun h0 => hx (h0 ▸ M.zero_mem)))
    have hteq : t * (MvPolynomial.X i - MvPolynomial.C (a i)) ^ n = y := hinj (by
      rw [map_mul, mul_comm]; exact hty)
    exact ⟨n, t, fun h0 => htM (RingHom.mem_ker.mpr h0), hteq ▸ hyI⟩
  choose n t ht_ne ht_mem using hpow
  let N : ℕ := max 1 (max (n 0) (max (n 1) (max (n 2) (n 3))))
  let s : R := t 0 * t 1 * t 2 * t 3
  have hs_ne : MvPolynomial.eval a s ≠ 0 := by
    simp only [s, map_mul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (ht_ne 0) (ht_ne 1)) (ht_ne 2)) (ht_ne 3)
  have hmem_I : ∀ i : Fin 4, s * (MvPolynomial.X i - MvPolynomial.C (a i)) ^ N ∈ I := fun i => by
    have hni : n i ≤ N := by
      fin_cases i
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      · exact (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
      · exact (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hpow_dvd : (MvPolynomial.X i - MvPolynomial.C (a i)) ^ n i ∣
        (MvPolynomial.X i - MvPolynomial.C (a i)) ^ N := pow_dvd_pow _ hni
    have ht_dvd : t i ∣ s := by
      fin_cases i
      · change t 0 ∣ t 0 * t 1 * t 2 * t 3; exact ⟨t 1 * t 2 * t 3, by ring⟩
      · change t 1 ∣ t 0 * t 1 * t 2 * t 3; exact ⟨t 0 * t 2 * t 3, by ring⟩
      · change t 2 ∣ t 0 * t 1 * t 2 * t 3; exact ⟨t 0 * t 1 * t 3, by ring⟩
      · change t 3 ∣ t 0 * t 1 * t 2 * t 3; exact ⟨t 0 * t 1 * t 2, by ring⟩
    obtain ⟨u, hu⟩ := ht_dvd
    obtain ⟨v, hv⟩ := hpow_dvd
    have heq : s * (MvPolynomial.X i - MvPolynomial.C (a i)) ^ N =
        (u * v) * (t i * (MvPolynomial.X i - MvPolynomial.C (a i)) ^ n i) := by
      rw [hu, hv]; ring
    rw [heq]; exact Ideal.mul_mem_left I (u * v) (ht_mem i)
  have hex_row : ∀ i : Fin 4, ∃ c : Fin 4 → R,
      s * (MvPolynomial.X i - MvPolynomial.C (a i)) ^ N = ∑ l : Fin 4, c l * Q l := fun i => by
    obtain ⟨c0, c1, c2, c3, hci⟩ := (mem_span_quad_iff (Q 0) (Q 1) (Q 2) (Q 3) _).mp (hmem_I i)
    exact ⟨![c0, c1, c2, c3], by rw [Fin.sum_univ_four]; exact hci⟩
  choose C_mat hC_mat using hex_row
  exact ⟨N, s, C_mat, le_max_left 1 _, hs_ne, hC_mat⟩

end LocalExtraction4

section BezoutianSpan5BJ4

lemma isMinimalPrime_eval_ker_of_isMinimalPrime4 {E : Type*} [Field E]
    (m : Ideal (MvPolynomial (Fin 4) E)) [m.IsMaximal]
    (P : Fin 4 → MvPolynomial (Fin 4) E)
    (hmin : (Ideal.span ({P 0, P 1, P 2, P 3} : Set (MvPolynomial (Fin 4) E))).IsMinimalPrime m)
    (σ : (MvPolynomial (Fin 4) E ⧸ m) →ₐ[E] AlgebraicClosure E) :
    let K := AlgebraicClosure E
    let φ : MvPolynomial (Fin 4) E →+* MvPolynomial (Fin 4) K := MvPolynomial.map (algebraMap E K)
    let a : Fin 4 → K := fun j => σ (Ideal.Quotient.mk m (MvPolynomial.X j))
    (Ideal.span ({φ (P 0), φ (P 1), φ (P 2), φ (P 3)} : Set (MvPolynomial (Fin 4) K))).IsMinimalPrime
      (RingHom.ker (MvPolynomial.eval a)) := by
  intro K φ a
  let R_E := MvPolynomial (Fin 4) E
  let R_K := MvPolynomial (Fin 4) K
  let I : Ideal R_E := Ideal.span ({P 0, P 1, P 2, P 3} : Set R_E)
  let I_K : Ideal R_K := Ideal.span ({φ (P 0), φ (P 1), φ (P 2), φ (P 3)} : Set R_K)
  let M : Ideal R_K := RingHom.ker (MvPolynomial.eval a)
  have heval_φ : ∀ f : R_E, MvPolynomial.eval a (φ f) = σ (Ideal.Quotient.mk m f) := fun f => by
    induction f using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.map_C, MvPolynomial.eval_C]
      change algebraMap E K c = σ (algebraMap E (R_E ⧸ m) c)
      rw [σ.commutes]
    | add f g hf hg => simp [map_add, hf, hg]
    | mul_X f i hf => simp [map_mul, φ, MvPolynomial.map_X, MvPolynomial.eval_X, a, hf]
  have hM_comap : M.comap φ = m := by
    ext f
    rw [Ideal.mem_comap, RingHom.mem_ker, heval_φ]
    let : Field (R_E ⧸ m) := Ideal.Quotient.field m
    rw [map_eq_zero_iff σ σ.injective, Ideal.Quotient.eq_zero_iff_mem]
  have hM_max : M.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective (MvPolynomial.eval a) (fun c => ⟨MvPolynomial.C c, MvPolynomial.eval_C c⟩)
  have hI_le_M : I_K ≤ M := by
    rw [Ideal.span_le]
    rintro _ (rfl | rfl | rfl | rfl) <;>
      (change P _ ∈ M.comap φ; rw [hM_comap]; exact hmin.1.2 (Ideal.subset_span (by simp)))
  refine ⟨⟨hM_max.isPrime, hI_le_M⟩, fun Q ⟨hQ_prime, hIQ⟩ hQM => ?_⟩
  have hI_le_Qcomap : I ≤ Q.comap φ := by
    rw [Ideal.span_le]
    rintro _ (rfl | rfl | rfl | rfl) <;> exact hIQ (Ideal.subset_span (by simp))
  have hQcomap_le_m : Q.comap φ ≤ m := by rw [← hM_comap]; exact Ideal.comap_mono hQM
  have hQcomap_eq : Q.comap φ = m :=
    le_antisymm hQcomap_le_m (hmin.2 ⟨Ideal.IsPrime.comap φ, hI_le_Qcomap⟩ hQcomap_le_m)
  let : Field (R_E ⧸ m) := Ideal.Quotient.field m
  have : Q.IsPrime := hQ_prime
  have : IsDomain (R_K ⧸ Q) := Ideal.Quotient.isDomain Q
  let ψ : (R_E ⧸ m) →+* (R_K ⧸ Q) :=
    Ideal.Quotient.lift m ((Ideal.Quotient.mk Q).comp φ) fun x hx => by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact (Ideal.mem_comap (f := φ)).mp (hQcomap_eq.symm ▸ hx)
  let : Algebra (R_E ⧸ m) (R_K ⧸ Q) := ψ.toAlgebra
  have hψ_inj : Function.Injective ψ := RingHom.injective ψ
  have : Algebra.IsIntegral (R_E ⧸ m) (R_K ⧸ Q) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction g using MvPolynomial.induction_on with
    | C c =>
      obtain ⟨q, hq_mon, hq_eval⟩ := Algebra.IsIntegral.isIntegral (R := E) c
      let ιE : E →+* (R_E ⧸ m) := (Ideal.Quotient.mk m).comp MvPolynomial.C
      refine ⟨q.map ιE, hq_mon.map ιE, ?_⟩
      rw [Polynomial.eval₂_map]
      have hcomp : (algebraMap (R_E ⧸ m) (R_K ⧸ Q)).comp ιE =
          ((Ideal.Quotient.mk Q).comp MvPolynomial.C).comp (algebraMap E K) := by
        ext e; change Ideal.Quotient.mk Q (φ (MvPolynomial.C e)) = _; rw [MvPolynomial.map_C]; rfl
      rw [hcomp]
      change Polynomial.eval₂ (((Ideal.Quotient.mk Q).comp MvPolynomial.C).comp (algebraMap E K))
        (((Ideal.Quotient.mk Q).comp MvPolynomial.C) c) q = 0
      rw [← Polynomial.hom_eval₂, hq_eval, map_zero]
    | add g₁ g₂ h₁ h₂ => exact h₁.add h₂
    | mul_X g i hg =>
      have hXi : IsIntegral (R_E ⧸ m) (Ideal.Quotient.mk Q (MvPolynomial.X i)) := by
        have heq : Ideal.Quotient.mk Q (MvPolynomial.X i) =
            algebraMap (R_E ⧸ m) (R_K ⧸ Q) (Ideal.Quotient.mk m (MvPolynomial.X i)) := by
          change Ideal.Quotient.mk Q (MvPolynomial.X i) = Ideal.Quotient.mk Q (φ (MvPolynomial.X i))
          rw [MvPolynomial.map_X]
        rw [heq]; exact isIntegral_algebraMap
      rw [map_mul]; exact hg.mul hXi
  have hfield : IsField (R_K ⧸ Q) :=
    (Algebra.IsIntegral.isField_iff_isField hψ_inj).mp (Field.toIsField (R_E ⧸ m))
  have hQ_max : Q.IsMaximal := (Ideal.Quotient.maximal_ideal_iff_isField_quotient Q).mpr hfield
  exact (hQ_max.eq_of_le hM_max.ne_top hQM).ge

/-- **Main Five-Cap `4 x 4` Bezoutian Spanning Theorem (`support5BJ4_spans_of_isMinimalPrime`):**
If `m <= E[Y, Z, E, W]` is maximal with finite separable residue field `A`, and `P 0 .. P 3` have
`Support5BJ4` supports summing to `<= (L0.1 + 4, L0.2.1 + 6)` isolating `m` as a minimal prime,
then the monomials in `Support5BJ4 L0.1 L0.2.1` span `A` over `E`. -/
theorem support5BJ4_spans_of_isMinimalPrime {E : Type*} [Field E]
    (m : Ideal (MvPolynomial (Fin 4) E)) [m.IsMaximal]
    [Module.Finite E (MvPolynomial (Fin 4) E ⧸ m)]
    [Algebra.IsSeparable E (MvPolynomial (Fin 4) E ⧸ m)]
    (L0 : Cap5) (s : Fin 4 → Cap5) (P : Fin 4 → MvPolynomial (Fin 4) E)
    (hsB : (s 0).1 + (s 1).1 + (s 2).1 + (s 3).1 ≤ L0.1 + 4)
    (hsJ : (s 0).2.1 + (s 1).2.1 + (s 2).2.1 + (s 3).2.1 ≤ L0.2.1 + 6)
    (hP : ∀ i, ∀ α ∈ (P i).support, α ∈ Support5BJ4 (s i).1 (s i).2.1)
    (hmin : (Ideal.span ({P 0, P 1, P 2, P 3} : Set (MvPolynomial (Fin 4) E))).IsMinimalPrime m) :
    Submodule.span E
      ((fun α => Ideal.Quotient.mk m (MvPolynomial.monomial α (1 : E))) ''
        Support5BJ4 L0.1 L0.2.1) = ⊤ := by
  let A := MvPolynomial (Fin 4) E ⧸ m
  let : Field A := Ideal.Quotient.field m
  let S : Submodule E A :=
    Submodule.span E ((fun α => Ideal.Quotient.mk m (MvPolynomial.monomial α (1 : E))) ''
      Support5BJ4 L0.1 L0.2.1)
  by_contra hS_ne_top
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl S
  have hW_ne_bot : W ≠ ⊥ := fun hbot =>
    hS_ne_top (by simpa [hbot] using hW.codisjoint.eq_top)
  obtain ⟨w0, hw0_mem, hw0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne_bot
  let bW := Module.Basis.ofVectorSpace E W
  have hw0_repr_ne : ∃ j, bW.repr ⟨w0, hw0_mem⟩ j ≠ 0 := by
    by_contra h; push Not at h
    have h0W : (⟨w0, hw0_mem⟩ : W) = 0 :=
      bW.repr.injective (Finsupp.ext fun j => by rw [LinearEquiv.map_zero, Finsupp.zero_apply]; exact h j)
    exact hw0_ne (congr_arg Subtype.val h0W)
  obtain ⟨j0, hj0⟩ := hw0_repr_ne
  let projW : A →ₗ[E] W := W.projectionOnto S hW.symm
  let ℓ : A →ₗ[E] E := ((Finsupp.lapply j0).comp bW.repr.toLinearMap).comp projW
  have hℓ_S : ∀ x ∈ S, ℓ x = 0 := fun x hx => by
    change (bW.repr (W.projectionOnto S hW.symm x)) j0 = 0
    rw [Submodule.projectionOnto_apply_right hW.symm ⟨x, hx⟩, LinearEquiv.map_zero, Finsupp.zero_apply]
  have hℓ_ne : ℓ w0 ≠ 0 := by
    change (bW.repr (W.projectionOnto S hW.symm (⟨w0, hw0_mem⟩ : W))) j0 ≠ 0
    rw [Submodule.projectionOnto_apply_left hW.symm ⟨w0, hw0_mem⟩]; exact hj0
  let K := AlgebraicClosure E
  let d := Module.finrank E A
  obtain ⟨σ, hσ_inj, hσ_decomp⟩ := exists_algHom_decomp (E := E) (A := A)
  obtain ⟨c, hc⟩ := hσ_decomp ℓ
  have hex_c : ∃ i0 : Fin d, c i0 ≠ 0 := by
    by_contra h; push Not at h
    have h0 : algebraMap E K (ℓ w0) = 0 := by
      rw [hc w0]; exact Finset.sum_eq_zero fun i _ => by rw [h i, zero_mul]
    exact hℓ_ne ((map_eq_zero_iff (algebraMap E K) (algebraMap E K).injective).mp h0)
  obtain ⟨i0, hi0⟩ := hex_c
  let φ : MvPolynomial (Fin 4) E →+* MvPolynomial (Fin 4) K := MvPolynomial.map (algebraMap E K)
  let Q : Fin 4 → MvPolynomial (Fin 4) K := fun l => φ (P l)
  have hQ_supp : ∀ l, ∀ α ∈ (Q l).support, α ∈ Support5BJ4 (s l).1 (s l).2.1 := fun l α hα =>
    hP l α (MvPolynomial.support_map_subset (algebraMap E K) (P l) hα)
  let a : Fin d → (Fin 4 → K) := fun i j => σ i (Ideal.Quotient.mk m (MvPolynomial.X j))
  have ha_inj : Function.Injective a := fun i j hij => by
    apply hσ_inj
    refine AlgHom.ext fun x => ?_
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction f using MvPolynomial.induction_on with
    | C r => change σ i (algebraMap E A r) = σ j (algebraMap E A r); rw [AlgHom.commutes, AlgHom.commutes]
    | add f₁ f₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | mul_X f k hf =>
      simp only [map_mul, hf]
      change σ j (Ideal.Quotient.mk m f) * a i k = σ j (Ideal.Quotient.mk m f) * a j k
      rw [congr_fun hij k]
  have ha_mon : ∀ (i : Fin d) (α : Fin 4 →₀ ℕ),
      σ i (Ideal.Quotient.mk m (MvPolynomial.monomial α (1 : E))) =
        MvPolynomial.eval (a i) (MvPolynomial.monomial α (1 : K)) := fun i α => by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, MvPolynomial.monomial_eq, map_one, one_mul,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      map_prod, map_prod, map_prod]
    refine Finset.prod_congr rfl fun j _ => by simp [a, map_pow]
  have hQ_zero : ∀ (i : Fin d) (l : Fin 4), MvPolynomial.eval (a i) (Q l) = 0 := fun i l => by
    have hev : MvPolynomial.eval (a i) (φ (P l)) = σ i (Ideal.Quotient.mk m (P l)) := by
      induction (P l) using MvPolynomial.induction_on with
      | C r => rw [MvPolynomial.map_C, MvPolynomial.eval_C]; change algebraMap E K r = σ i (algebraMap E A r); rw [AlgHom.commutes]
      | add f₁ f₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | mul_X f k hf => simp [map_mul, φ, MvPolynomial.map_X, MvPolynomial.eval_X, a, hf]
    rw [hev]
    have hPl_m : P l ∈ m := hmin.1.2 (Ideal.subset_span (by fin_cases l <;> simp))
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hPl_m, map_zero]
  have hmin_K := isMinimalPrime_eval_ker_of_isMinimalPrime4 m P hmin (σ i0)
  obtain ⟨N, sw, C_mat, hN, hsw_ne, hC_eq⟩ := minimal_prime_local_power4 Q (a i0) hmin_K
  let B := bezoutian4 Q
  have hB_supp := support5BJ4_bezoutian4 hsB hsJ hQ_supp
  let Ψ : MvPolynomial (Fin 4) K →ₗ[K] K :=
    (extractTopCoeff4 (a i0) N).comp (LinearMap.mulLeft K C_mat.det)
  have hΨ_eval : ∀ i : Fin d,
      Ψ (MvPolynomial.eval (fun k => MvPolynomial.C (a i k)) B) =
        if i = i0 then (MvPolynomial.eval (a i0) sw) ^ 4 else 0 := by
    intro i
    let D_mat : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K) :=
      Matrix.of fun l j => MvPolynomial.eval (fun k => MvPolynomial.C (a i k)) (divDiff4 (Q l) j)
    let A_mat : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K) := C_mat * D_mat
    have hdet_eq : C_mat.det * MvPolynomial.eval (fun k => MvPolynomial.C (a i k)) B = A_mat.det := by
      rw [eval_bezoutian4]; exact (Matrix.det_mul C_mat D_mat).symm
    change extractTopCoeff4 (a i0) N (C_mat.det * MvPolynomial.eval (fun k => MvPolynomial.C (a i k)) B) = _
    rw [hdet_eq]
    have hA_mulVec : ∀ r : Fin 4,
        ∑ j : Fin 4, A_mat r j * (MvPolynomial.X j - MvPolynomial.C (a i j)) =
          sw * (MvPolynomial.X r - MvPolynomial.C (a i0 r)) ^ N := fun r => by
      simp_rw [A_mat, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hinner : ∀ l : Fin 4,
          ∑ j : Fin 4, C_mat r l * D_mat l j * (MvPolynomial.X j - MvPolynomial.C (a i j)) =
            C_mat r l * Q l := fun l => by
        have hid := eval_divDiff4_identity (Q l) (a i)
        rw [hQ_zero i l, map_zero, sub_zero] at hid
        calc ∑ j : Fin 4, C_mat r l * D_mat l j * (MvPolynomial.X j - MvPolynomial.C (a i j))
            = C_mat r l * ∑ j : Fin 4, (MvPolynomial.X j - MvPolynomial.C (a i j)) * D_mat l j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          _ = C_mat r l * Q l := by dsimp only [D_mat, Matrix.of_apply]; rw [hid]
      simp_rw [hinner]; exact (hC_eq r).symm
    by_cases hi : i = i0
    · subst hi
      rw [ite_eq_left rfl]
      let y : Fin 4 → MvPolynomial (Fin 4) K := fun j => MvPolynomial.X j - MvPolynomial.C (a i j)
      let M₂ : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K) :=
        Matrix.diagonal (fun j => sw * y j ^ (N - 1))
      have hM₂_mul : ∀ r : Fin 4, ∑ j : Fin 4, M₂ r j * y j = sw * y r ^ N := fun r => by
        rw [Finset.sum_eq_single r]
        · simp only [M₂, Matrix.diagonal_apply_eq]
          rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hN]
        · intro j _ hjr; simp [M₂, Matrix.diagonal_apply_ne _ hjr.symm]
        · intro hnot; exact absurd (Finset.mem_univ r) hnot
      have hdiff_mem := det_sub_det_mem_span_of_mulVec_eq4 (a i) A_mat M₂
        (fun r => (hA_mulVec r).trans (hM₂_mul r).symm)
      have hspan_le : Ideal.span (Set.range fun r : Fin 4 => ∑ j : Fin 4, M₂ r j * y j) ≤
          Ideal.span ({y 0 ^ N, y 1 ^ N, y 2 ^ N, y 3 ^ N} : Set (MvPolynomial (Fin 4) K)) := by
        rw [Ideal.span_le]
        rintro _ ⟨r, rfl⟩
        dsimp only
        rw [hM₂_mul r]
        exact Ideal.mul_mem_left _ sw (Ideal.subset_span (by fin_cases r <;> simp))
      have hdiff0 : extractTopCoeff4 (a i) N (A_mat.det - M₂.det) = 0 :=
        extractTopCoeff4_eq_zero_of_mem_J (a i) hN (hspan_le hdiff_mem)
      have hM₂_det : M₂.det = sw ^ 4 * (y 0 * y 1 * y 2 * y 3) ^ (N - 1) := by
        rw [Matrix.det_diagonal, Fin.prod_univ_four, mul_pow, mul_pow, mul_pow]; ring
      have heq_ext : extractTopCoeff4 (a i) N A_mat.det = extractTopCoeff4 (a i) N M₂.det :=
        sub_eq_zero.mp (by rw [← map_sub]; exact hdiff0)
      rw [heq_ext, hM₂_det]
      exact extractTopCoeff4_s_pow_mul (a i) sw
    · rw [ite_eq_right hi]
      have hne : a i ≠ a i0 := fun h => hi (ha_inj h)
      exact extractTopCoeff4_eq_zero_of_mem_J (a i0) hN
        (det_mem_J_of_ne4 (a i0) (a i) hne A_mat sw hA_mulVec)
  have hsum_zero : ∑ α ∈ B.support,
      Ψ (B.coeff α) * algebraMap E K (ℓ (Ideal.Quotient.mk m (MvPolynomial.monomial α 1))) = 0 :=
    Finset.sum_eq_zero fun α hα => by
      rw [hℓ_S _ (Submodule.subset_span ⟨α, hB_supp α hα, rfl⟩), map_zero, mul_zero]
  have hsum_nonzero : ∑ α ∈ B.support,
      Ψ (B.coeff α) * algebraMap E K (ℓ (Ideal.Quotient.mk m (MvPolynomial.monomial α 1))) =
      c i0 * (MvPolynomial.eval (a i0) sw) ^ 4 := by
    have hexpand : ∀ α ∈ B.support,
        Ψ (B.coeff α) * algebraMap E K (ℓ (Ideal.Quotient.mk m (MvPolynomial.monomial α 1))) =
        ∑ i : Fin d, c i * (Ψ (B.coeff α) * MvPolynomial.eval (a i) (MvPolynomial.monomial α (1 : K))) := fun α _ => by
      rw [hc, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [ha_mon i α]; ring
    rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
    have hinner : ∀ i : Fin d,
        ∑ α ∈ B.support, c i * (Ψ (B.coeff α) * MvPolynomial.eval (a i) (MvPolynomial.monomial α (1 : K))) =
        c i * Ψ (MvPolynomial.eval (fun k => MvPolynomial.C (a i k)) B) := fun i => by
      rw [← Finset.mul_sum]; congr 1
      conv_rhs => rw [B.as_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hev : MvPolynomial.eval (fun k => MvPolynomial.C (a i k)) (MvPolynomial.monomial α (B.coeff α)) =
          (MvPolynomial.eval (a i) (MvPolynomial.monomial α (1 : K))) • (B.coeff α) := by
        rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, one_mul, Algebra.smul_def, mul_comm]
        congr 1
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
        refine Finset.prod_congr rfl fun j _ => by rw [map_pow]; rfl
      rw [hev, map_smul, smul_eq_mul, mul_comm]
    simp_rw [hinner, hΨ_eval]
    rw [Finset.sum_eq_single i0]
    · simp
    · intro i _ hii0; simp [hii0]
    · intro hnot; exact absurd (Finset.mem_univ i0) hnot
  rw [hsum_zero] at hsum_nonzero
  exact mul_ne_zero hi0 (pow_ne_zero 4 hsw_ne) hsum_nonzero.symm

end BezoutianSpan5BJ4

end Bezoutian4x4

/-! ## Section 3b: Function Field `CurveK5 C hC`, Bezoutian Bridge & `deg5Cap` Degree Bridge -/

section CurveK5AndDeg5Cap

section CurveK5Setup

lemma isPrime_map_toPoly4Z {T k : ℕ} {L0 : Cap5} {C : Ideal Poly5s}
    (hC : IsolatedCurve33J_7065 T k L0 C) :
    (C.map toPoly4Z).IsPrime := by
  let : Algebra Poly5s Poly4Z := toPoly4Z.toAlgebra
  have hloc := isLocalization_poly4Z
  have hdisj : Disjoint (poly5SubmonoidZ : Set Poly5s) (C : Set Poly5s) := by
    rw [Set.disjoint_left]
    rintro _ ⟨f, hf, rfl⟩ hmem
    exact hC.dom_z f hf hmem
  exact IsLocalization.isPrime_of_isPrime_disjoint poly5SubmonoidZ Poly4Z C hC.isPrime hdisj

lemma comap_map_toPoly4Z {T k : ℕ} {L0 : Cap5} {C : Ideal Poly5s}
    (hC : IsolatedCurve33J_7065 T k L0 C) :
    (C.map toPoly4Z).comap toPoly4Z = C := by
  let : Algebra Poly5s Poly4Z := toPoly4Z.toAlgebra
  have hloc := isLocalization_poly4Z
  apply le_antisymm
  · intro p hp
    change toPoly4Z p ∈ C.map (algebraMap Poly5s Poly4Z) at hp
    rw [IsLocalization.mem_map_algebraMap_iff poly5SubmonoidZ Poly4Z] at hp
    obtain ⟨⟨⟨c, hcC⟩, ⟨s, f, hf, rfl⟩⟩, hEq⟩ := hp
    have hmul : Polynomial.aeval (MvPolynomial.X 4) f * p = c :=
      toPoly4Z_injective (by rw [map_mul, mul_comm]; exact hEq)
    have hmem : Polynomial.aeval (MvPolynomial.X 4) f * p ∈ C := hmul ▸ hcC
    exact (hC.isPrime.mem_or_mem hmem).resolve_left (hC.dom_z f hf)
  · exact Ideal.le_comap_map

lemma isMaximal_map_toPoly4Z {T k : ℕ} {L0 : Cap5} {C : Ideal Poly5s}
    (hC : IsolatedCurve33J_7065 T k L0 C) :
    (C.map toPoly4Z).IsMaximal := by
  have : (C.map toPoly4Z).IsPrime := isPrime_map_toPoly4Z hC
  have : IsDomain (Poly4Z ⧸ C.map toPoly4Z) := Ideal.Quotient.isDomain _
  have : Module.Finite RatZ (Poly4Z ⧸ C.map toPoly4Z) := hC.fin_over_z
  have : Algebra.IsIntegral RatZ (Poly4Z ⧸ C.map toPoly4Z) :=
    Algebra.IsIntegral.of_finite RatZ _
  have hinj : Function.Injective (algebraMap RatZ (Poly4Z ⧸ C.map toPoly4Z)) :=
    RingHom.injective _
  have hfield : IsField (Poly4Z ⧸ C.map toPoly4Z) :=
    (Algebra.IsIntegral.isField_iff_isField (R := RatZ) (S := Poly4Z ⧸ C.map toPoly4Z) hinj).mp
      (Field.toIsField RatZ)
  exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient (C.map toPoly4Z)).mpr hfield

/-- Unified diamond-free function field `CurveK5 C hC` wrapping `Poly4Z / C.map toPoly4Z`. -/
structure CurveK5 {T k : ℕ} {L0 : Cap5} (C : Ideal Poly5s) (_hC : IsolatedCurve33J_7065 T k L0 C) where
  val : Poly4Z ⧸ C.map toPoly4Z

namespace CurveK5

variable {T k : ℕ} {L0 : Cap5} (C : Ideal Poly5s) (hC : IsolatedCurve33J_7065 T k L0 C)

def equivQuot : CurveK5 C hC ≃ (Poly4Z ⧸ C.map toPoly4Z) where
  toFun := CurveK5.val
  invFun := CurveK5.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instField : Field (CurveK5 C hC) :=
  letI : (C.map toPoly4Z).IsMaximal := isMaximal_map_toPoly4Z hC
  letI : Field (Poly4Z ⧸ C.map toPoly4Z) := Ideal.Quotient.field (C.map toPoly4Z)
  (equivQuot C hC).field

def ringEquivQuot : CurveK5 C hC ≃+* (Poly4Z ⧸ C.map toPoly4Z) where
  toFun := CurveK5.val
  invFun := CurveK5.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

def mkQuot : Poly4Z →+* CurveK5 C hC :=
  (ringEquivQuot C hC).symm.toRingHom.comp (Ideal.Quotient.mk (C.map toPoly4Z))

instance instAlgebraRatZ : Algebra RatZ (CurveK5 C hC) :=
  ((mkQuot C hC).comp MvPolynomial.C).toAlgebra

instance instAlgebraK0 : Algebra (K0Field L) (CurveK5 C hC) :=
  ((algebraMap RatZ (CurveK5 C hC)).comp ratZEquivK0Field.symm.toRingHom).toAlgebra

instance instAlgebraL : Algebra L (CurveK5 C hC) :=
  ((algebraMap (K0Field L) (CurveK5 C hC)).comp (algebraMap L (K0Field L))).toAlgebra

instance instIsScalarTowerLK0 : IsScalarTower L (K0Field L) (CurveK5 C hC) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

def fromPoly5s : Poly5s →+* CurveK5 C hC :=
  (mkQuot C hC).comp toPoly4Z

lemma fromPoly5s_eq_mk_toPoly4Z (p : Poly5s) :
    fromPoly5s C hC p = CurveK5.mk (Ideal.Quotient.mk (C.map toPoly4Z) (toPoly4Z p)) := rfl

lemma fromPoly5s_C (r : BaseField) :
    fromPoly5s C hC (MvPolynomial.C r) =
      algebraMap RatZ (CurveK5 C hC) (algebraMap BaseField RatZ r) := by
  rw [fromPoly5s_eq_mk_toPoly4Z, toPoly4Z_C]; rfl

lemma fromPoly5s_X4 :
    fromPoly5s C hC (MvPolynomial.X (4 : Fin 5)) =
      algebraMap (K0Field L) (CurveK5 C hC) (K0Field.z0 L) := by
  rw [fromPoly5s_eq_mk_toPoly4Z, toPoly4Z_X4]
  change algebraMap RatZ (CurveK5 C hC) (algebraMap (Polynomial BaseField) RatZ Polynomial.X) =
    algebraMap RatZ (CurveK5 C hC) (ratZEquivK0Field.symm (K0Field.z0 L))
  rw [← ratZEquivK0Field_z, AlgEquiv.symm_apply_apply]

lemma fromPoly5s_C_baseField (r : BaseField) :
    fromPoly5s C hC (MvPolynomial.C r) =
      algebraMap (K0Field L) (CurveK5 C hC)
        (algebraMap (RatFunc L) (K0Field L) (baseFieldEquivRatFunc r)) := by
  rw [fromPoly5s_C]
  change algebraMap RatZ (CurveK5 C hC) (algebraMap BaseField RatZ r) =
    algebraMap RatZ (CurveK5 C hC)
      (ratZEquivK0Field.symm (algebraMap (RatFunc L) (K0Field L) (baseFieldEquivRatFunc r)))
  congr 1
  apply ratZEquivK0Field.injective
  rw [AlgEquiv.apply_symm_apply]
  unfold ratZEquivK0Field
  rw [AlgEquiv.trans_apply, ratZEquivRatFunc_algebraMap_base]; rfl

lemma ker_fromPoly5s : RingHom.ker (fromPoly5s C hC) = C := by
  ext p
  rw [RingHom.mem_ker, fromPoly5s_eq_mk_toPoly4Z]
  change CurveK5.mk (Ideal.Quotient.mk (C.map toPoly4Z) (toPoly4Z p)) = CurveK5.mk 0 ↔ p ∈ C
  rw [show (CurveK5.mk (Ideal.Quotient.mk (C.map toPoly4Z) (toPoly4Z p)) = CurveK5.mk 0) ↔
      Ideal.Quotient.mk (C.map toPoly4Z) (toPoly4Z p) = 0 from
      ⟨fun h => congr_arg CurveK5.val h, fun h => congr_arg CurveK5.mk h⟩,
    Ideal.Quotient.eq_zero_iff_mem]
  have h := comap_map_toPoly4Z hC
  exact ⟨fun hp => by rw [← h]; exact hp, fun hp => by rw [← h] at hp; exact hp⟩

def toQuotEquiv : CurveK5 C hC ≃ₗ[RatZ] (Poly4Z ⧸ C.map toPoly4Z) where
  toFun := CurveK5.val
  invFun := CurveK5.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := by
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective x.val
    change Ideal.Quotient.mk (C.map toPoly4Z) (MvPolynomial.C r) * x.val = r • x.val
    rw [← hp, ← map_mul, ← MvPolynomial.smul_eq_C_mul]
    exact map_smul (Ideal.Quotient.mkₐ RatZ (C.map toPoly4Z)) r p

instance instFiniteDimensionalRatZ : FiniteDimensional RatZ (CurveK5 C hC) :=
  haveI : Module.Finite RatZ (Poly4Z ⧸ C.map toPoly4Z) := hC.fin_over_z
  (toQuotEquiv C hC).symm.finiteDimensional

instance instFiniteDimensionalK0 : FiniteDimensional (K0Field L) (CurveK5 C hC) := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := RatZ) (M := CurveK5 C hC)
  refine Module.Finite.of_fg_top ⟨s, ?_⟩
  rw [eq_top_iff]; intro x _
  have hx : x ∈ Submodule.span RatZ (s : Set (CurveK5 C hC)) := by rw [hs]; trivial
  refine Submodule.span_induction
    (p := fun y _ => y ∈ Submodule.span (K0Field L) (s : Set (CurveK5 C hC)))
    (fun y hy => Submodule.subset_span hy) (Submodule.zero_mem _)
    (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb) (fun r y _ hy => ?_) hx
  have hsmul : r • y = (ratZEquivK0Field r) • y := by
    rw [Algebra.smul_def, Algebra.smul_def]
    change algebraMap RatZ (CurveK5 C hC) r * y =
      algebraMap RatZ (CurveK5 C hC) (ratZEquivK0Field.symm (ratZEquivK0Field r)) * y
    rw [AlgEquiv.symm_apply_apply]
  rw [hsmul]; exact Submodule.smul_mem _ _ hy

lemma finrank_K0_eq :
    Module.finrank (K0Field L) (CurveK5 C hC) = Module.finrank RatZ (Poly4Z ⧸ C.map toPoly4Z) := by
  let b := Module.finBasis RatZ (CurveK5 C hC)
  let e : CurveK5 C hC ≃ₗ[K0Field L] (Fin (Module.finrank RatZ (CurveK5 C hC)) → K0Field L) :=
    { toFun := fun x i => ratZEquivK0Field (b.repr x i)
      invFun := fun v => ∑ i, (ratZEquivK0Field.symm (v i)) • b i
      map_add' := fun x y => funext fun i => by simp [map_add]
      map_smul' := fun r x => funext fun i => by
        have hsmul : r • x = (ratZEquivK0Field.symm r) • x := by
          rw [Algebra.smul_def, Algebra.smul_def]; rfl
        rw [hsmul, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul,
          AlgEquiv.apply_symm_apply]; rfl
      left_inv := fun x => by
        dsimp only
        conv_rhs => rw [← b.sum_repr x]
        refine Finset.sum_congr rfl fun i _ => by rw [AlgEquiv.symm_apply_apply]
      right_inv := fun v => funext fun i => by
        dsimp only; rw [map_sum]
        change ratZEquivK0Field ((Finsupp.applyAddHom i)
          (∑ x, b.repr (ratZEquivK0Field.symm (v x) • b x))) = v i
        rw [map_sum, Finset.sum_eq_single i]
        · simp [AlgEquiv.apply_symm_apply]
        · intro j _ hji; simp [hji.symm]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot }
  rw [e.finrank_eq, Module.finrank_fin_fun, (toQuotEquiv C hC).finrank_eq]

instance instIsSeparableK0 : Algebra.IsSeparable (K0Field L) (CurveK5 C hC) := by
  have : CharP RatZ p7000 := charP_ratZ
  have : CharP (K0Field L) p7000 :=
    charP_of_injective_ringHom ratZEquivK0Field.toRingHom.injective p7000
  have hlt : Module.finrank (K0Field L) (CurveK5 C hC) < p7000 := by
    rw [finrank_K0_eq C hC]; exact hC.deg_lt_p
  exact Bezoutian3Cap7000.CurveK.isSeparable_of_finrank_lt_char prime_p7000 hlt

lemma tame_K0 :
    ringChar L = 0 ∨ Module.finrank (K0Field L) (CurveK5 C hC) < ringChar L := by
  right; rw [ringChar_L, finrank_K0_eq C hC]; exact hC.deg_lt_p

end CurveK5

end CurveK5Setup

/-- **Five-Cap Bezoutian Spanning on `CurveK5 C hC`:**
the images of the Order-3 monomials in `Support5BJ4 L0.1 L0.2.1` span `FiberX L (CurveK5 C hC)`
over `RatFunc (RatFunc L)`. -/
theorem support5BJ4_spans_curveK5 {T k : ℕ} {L0 : Cap5} {C : Ideal Poly5s}
    (hC : IsolatedCurve33J_7065 T k L0 C) :
    Submodule.span (RatFunc (RatFunc L))
      ((fun m => TameJung7000.toFX L (CurveK5 C hC)
        (CurveK5.fromPoly5s C hC (MvPolynomial.monomial (embed4 m) 1))) ''
          Support5BJ4 L0.1 L0.2.1) = ⊤ := by
  have : (C.map toPoly4Z).IsMaximal := isMaximal_map_toPoly4Z hC
  let : Field (Poly4Z ⧸ C.map toPoly4Z) := Ideal.Quotient.field (C.map toPoly4Z)
  have : Module.Finite RatZ (Poly4Z ⧸ C.map toPoly4Z) := hC.fin_over_z
  have : CharP RatZ p7000 := charP_ratZ
  have : Algebra.IsSeparable RatZ (Poly4Z ⧸ C.map toPoly4Z) :=
    Bezoutian3Cap7000.CurveK.isSeparable_of_finrank_lt_char prime_p7000 hC.deg_lt_p
  obtain ⟨s, P, _, hsB, hsJ, hP, hmin⟩ := hC.isolated
  have hspan_ratZ := support5BJ4_spans_of_isMinimalPrime (C.map toPoly4Z) L0 s P hsB hsJ hP hmin
  rw [eq_top_iff]; intro x _
  let xQ : Poly4Z ⧸ C.map toPoly4Z :=
    CurveK5.toQuotEquiv C hC ((TameJung7000.toFX L (CurveK5 C hC)).symm x)
  have hx_mem : xQ ∈ Submodule.span RatZ
      ((fun α => Ideal.Quotient.mk (C.map toPoly4Z) (MvPolynomial.monomial α (1 : RatZ))) ''
        Support5BJ4 L0.1 L0.2.1) := by
    rw [hspan_ratZ]; trivial
  have hmem := Submodule.span_induction
    (p := fun y _ =>
      TameJung7000.toFX L (CurveK5 C hC) ((CurveK5.toQuotEquiv C hC).symm y) ∈
        Submodule.span (RatFunc (RatFunc L))
          ((fun m => TameJung7000.toFX L (CurveK5 C hC)
            (CurveK5.fromPoly5s C hC (MvPolynomial.monomial (embed4 m) 1))) ''
              Support5BJ4 L0.1 L0.2.1))
    (by
      rintro _ ⟨α, hα, rfl⟩
      refine Submodule.subset_span ⟨α, hα, ?_⟩
      change TameJung7000.toFX L (CurveK5 C hC)
          (CurveK5.fromPoly5s C hC (MvPolynomial.monomial (embed4 α) 1)) =
        TameJung7000.toFX L (CurveK5 C hC) ((CurveK5.toQuotEquiv C hC).symm
          (Ideal.Quotient.mk (C.map toPoly4Z) (MvPolynomial.monomial α (1 : RatZ))))
      congr 1; rw [CurveK5.fromPoly5s_eq_mk_toPoly4Z, toPoly4Z_monomial_embed4]; rfl)
    (by rw [map_zero, map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ ha hb => by rw [map_add, map_add]; exact Submodule.add_mem _ ha hb)
    (fun r y _ hy => by
      have hsmul : TameJung7000.toFX L (CurveK5 C hC) ((CurveK5.toQuotEquiv C hC).symm (r • y)) =
          (ratZEquivRatFunc r) •
            TameJung7000.toFX L (CurveK5 C hC) ((CurveK5.toQuotEquiv C hC).symm y) := by
        rw [map_smul]
        change TameJung7000.toFX L (CurveK5 C hC)
            (algebraMap RatZ (CurveK5 C hC) r * (CurveK5.toQuotEquiv C hC).symm y) =
          algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC)) (ratZEquivRatFunc r) *
            TameJung7000.toFX L (CurveK5 C hC) ((CurveK5.toQuotEquiv C hC).symm y)
        rw [map_mul]; congr 1
        change algebraMap RatZ (CurveK5 C hC) r =
          algebraMap RatZ (CurveK5 C hC) (ratZEquivK0Field.symm (ratZEquivK0Field r))
        rw [AlgEquiv.symm_apply_apply]
      rw [hsmul]; exact Submodule.smul_mem _ _ hy) hx_mem
  simpa [xQ] using hmem

section Deg5CapBridge

private lemma place_ord_zero5 {F K : Type*} [Field F] [Field K]
    [Algebra F K] [Algebra (RatFunc F) K] [IsScalarTower F (RatFunc F) K]
    [Algebra F[X] K] [IsScalarTower F F[X] K] [IsScalarTower F[X] (RatFunc F) K]
    [Algebra (InftyRing F) K] [IsScalarTower F (InftyRing F) K]
    [IsScalarTower (InftyRing F) (RatFunc F) K]
    [FiniteDimensional (RatFunc F) K] [Algebra.IsSeparable (RatFunc F) K]
    (v : Place F K) : Place.ord F K v 0 = 0 := by simp [Place.ord]

variable {T k : ℕ} {L0 : Cap5} {C : Ideal Poly5s} (hC : IsolatedCurve33J_7065 T k L0 C)

/-- Canonical ring homomorphism `Poly5s ->+* FiberX L (CurveK5 C hC)` with kernel `C`. -/
def evalFX5 : Poly5s →+* FiberX L (CurveK5 C hC) :=
  (TameJung7000.toFX L (CurveK5 C hC)).toRingHom.comp (CurveK5.fromPoly5s C hC)

lemma evalFX5_C (r : BaseField) :
    evalFX5 hC (MvPolynomial.C r) =
      algebraMap (RatFunc L) (FiberX L (CurveK5 C hC)) (baseFieldEquivRatFunc r) := by
  change TameJung7000.toFX L (CurveK5 C hC) (CurveK5.fromPoly5s C hC (MvPolynomial.C r)) = _
  rw [CurveK5.fromPoly5s_C_baseField]; rfl

lemma evalFX5_X4 :
    evalFX5 hC (MvPolynomial.X (4 : Fin 5)) =
      algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC))
        (RatFunc.X : RatFunc (RatFunc L)) := by
  change TameJung7000.toFX L (CurveK5 C hC)
    (CurveK5.fromPoly5s C hC (MvPolynomial.X (4 : Fin 5))) = _
  rw [CurveK5.fromPoly5s_X4, ← FiberX.algebraMap_curve_X L (CurveK5 C hC)]; rfl

lemma ker_evalFX5 : RingHom.ker (evalFX5 hC) = C := by
  ext p; rw [RingHom.mem_ker]
  change TameJung7000.toFX L (CurveK5 C hC) (CurveK5.fromPoly5s C hC p) = 0 ↔ p ∈ C
  rw [map_eq_zero_iff _ (TameJung7000.toFX L (CurveK5 C hC)).injective, ← RingHom.mem_ker,
    CurveK5.ker_fromPoly5s C hC]

private def poleSupportSet5 (S : Set (Fin 5 →₀ ℕ)) [Finite S] :
    Finset (Place (RatFunc L) (FiberX L (CurveK5 C hC))) :=
  S.toFinite.toFinset.biUnion fun m =>
    (poleDivElem (RatFunc L) (FiberX L (CurveK5 C hC))
      (evalFX5 hC (MvPolynomial.monomial m 1))).support

/-- System pole divisor `Delta_S` on `FiberX L (CurveK5 C hC)` for a finite set of 5-variable
exponents `S`. -/
def poleDivOfSet5 (S : Set (Fin 5 →₀ ℕ)) [Finite S] :
    Divisor (RatFunc L) (FiberX L (CurveK5 C hC)) :=
  Finsupp.onFinset (poleSupportSet5 hC S)
    (fun v => (((S.toFinite.toFinset.sup fun m =>
      (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK5 C hC)) v
        (evalFX5 hC (MvPolynomial.monomial m 1)))).toNat) : ℕ) : ℤ))
    (fun v hv => by
      have hpos : 0 < S.toFinite.toFinset.sup fun m =>
          (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK5 C hC)) v
            (evalFX5 hC (MvPolynomial.monomial m 1)))).toNat := by
        have hne : (((S.toFinite.toFinset.sup fun m =>
            (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK5 C hC)) v
              (evalFX5 hC (MvPolynomial.monomial m 1)))).toNat) : ℕ) : ℤ) ≠ 0 := hv
        omega
      obtain ⟨m, hm, hm_pos⟩ : ∃ m ∈ S.toFinite.toFinset,
          0 < (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK5 C hC)) v
            (evalFX5 hC (MvPolynomial.monomial m 1)))).toNat := by
        by_contra hall; push Not at hall
        have h0 : (S.toFinite.toFinset.sup fun m =>
            (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK5 C hC)) v
              (evalFX5 hC (MvPolynomial.monomial m 1)))).toNat) ≤ 0 :=
          Finset.sup_le fun m hm => Nat.le_zero.mpr (Nat.eq_zero_of_le_zero (hall m hm))
        omega
      refine Finset.mem_biUnion.mpr ⟨m, hm, ?_⟩
      have hm_ne : evalFX5 hC (MvPolynomial.monomial m 1) ≠ 0 := fun h0 => by
        rw [h0, place_ord_zero5] at hm_pos; simp at hm_pos
      rw [Finsupp.mem_support_iff, poleDivElem_apply hm_ne v]; omega)

lemma poleDivOfSet5_apply (S : Set (Fin 5 →₀ ℕ)) [Finite S]
    (v : Place (RatFunc L) (FiberX L (CurveK5 C hC))) :
    poleDivOfSet5 hC S v = (((S.toFinite.toFinset.sup fun m =>
      (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK5 C hC)) v
        (evalFX5 hC (MvPolynomial.monomial m 1)))).toNat) : ℕ) : ℤ) := rfl

lemma poleDivOfSet5_nonneg (S : Set (Fin 5 →₀ ℕ)) [Finite S] :
    0 ≤ poleDivOfSet5 hC S := fun v => by
  rw [Finsupp.zero_apply, poleDivOfSet5_apply]; exact Nat.cast_nonneg _

lemma poleDivOfSet5_congr {S₁ S₂ : Set (Fin 5 →₀ ℕ)} [Finite S₁] [Finite S₂] (hEq : S₁ = S₂) :
    poleDivOfSet5 hC S₁ = poleDivOfSet5 hC S₂ := by
  ext v; rw [poleDivOfSet5_apply, poleDivOfSet5_apply]; congr 1
  have hfin : S₁.toFinite.toFinset = S₂.toFinite.toFinset := by
    ext m; simp [Set.Finite.mem_toFinset, hEq]
  rw [hfin]

lemma monomial_mem_rrSpace_poleDivOfSet5 {S : Set (Fin 5 →₀ ℕ)} [Finite S]
    {m : Fin 5 →₀ ℕ} (hm : m ∈ S) :
    evalFX5 hC (MvPolynomial.monomial m 1) ∈
      rrSpace (RatFunc L) (FiberX L (CurveK5 C hC)) (poleDivOfSet5 hC S) := by
  intro v
  by_cases hx0 : evalFX5 hC (MvPolynomial.monomial m 1) = 0
  · rw [hx0, map_zero]; exact zero_le
  · rw [Place.val_le_exp_iff _ _ v hx0, poleDivOfSet5_apply]
    have hm_fin : m ∈ S.toFinite.toFinset := S.toFinite.mem_toFinset.mpr hm
    have hsup := Finset.le_sup (f := fun m' =>
      (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK5 C hC)) v
        (evalFX5 hC (MvPolynomial.monomial m' 1)))).toNat) hm_fin
    omega

lemma poleDivOfSet5_add {S₁ S₂ : Set (Fin 5 →₀ ℕ)} [Finite S₁] [Finite S₂]
    (h0₁ : (0 : Fin 5 →₀ ℕ) ∈ S₁) (h0₂ : (0 : Fin 5 →₀ ℕ) ∈ S₂) :
    letI : Finite (S₁ + S₂) := (S₁.toFinite.add S₂.toFinite).to_subtype
    poleDivOfSet5 hC (S₁ + S₂) = poleDivOfSet5 hC S₁ + poleDivOfSet5 hC S₂ := by
  let : Finite (S₁ + S₂) := (S₁.toFinite.add S₂.toFinite).to_subtype
  have hwitness : ∀ (S : Set (Fin 5 →₀ ℕ)) [Finite S], (0 : Fin 5 →₀ ℕ) ∈ S →
      ∀ v : Place (RatFunc L) (FiberX L (CurveK5 C hC)),
        ∃ m ∈ S, evalFX5 hC (MvPolynomial.monomial m 1) ≠ 0 ∧
          -Place.ord (RatFunc L) (FiberX L (CurveK5 C hC)) v
            (evalFX5 hC (MvPolynomial.monomial m 1)) = poleDivOfSet5 hC S v := by
    intro S _ h0S v
    by_cases hzero : poleDivOfSet5 hC S v = 0
    · refine ⟨0, h0S, ?_, ?_⟩
      · have h1 : evalFX5 hC (MvPolynomial.monomial (0 : Fin 5 →₀ ℕ) 1) = 1 := by simp
        rw [h1]; exact one_ne_zero
      · have h1 : evalFX5 hC (MvPolynomial.monomial (0 : Fin 5 →₀ ℕ) 1) = 1 := by simp
        rw [h1, Place.ord_one, neg_zero, hzero]
    · have hnn := poleDivOfSet5_nonneg hC S v
      rw [Finsupp.zero_apply] at hnn
      have hpos : 0 < S.toFinite.toFinset.sup (fun m =>
          (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK5 C hC)) v
            (evalFX5 hC (MvPolynomial.monomial m 1)))).toNat) := by
        rw [poleDivOfSet5_apply] at hzero hnn; omega
      have hne : S.toFinite.toFinset.Nonempty := ⟨0, S.toFinite.mem_toFinset.mpr h0S⟩
      obtain ⟨m, hm_fin, hmax⟩ := Finset.exists_max_image S.toFinite.toFinset
        (fun m' => (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK5 C hC)) v
          (evalFX5 hC (MvPolynomial.monomial m' 1)))).toNat) hne
      have hm_eq : (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK5 C hC)) v
          (evalFX5 hC (MvPolynomial.monomial m 1)))).toNat =
          S.toFinite.toFinset.sup (fun m' =>
            (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK5 C hC)) v
              (evalFX5 hC (MvPolynomial.monomial m' 1)))).toNat) :=
        le_antisymm
          (Finset.le_sup (f := fun m' => (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK5 C hC)) v
            (evalFX5 hC (MvPolynomial.monomial m' 1)))).toNat) hm_fin)
          (Finset.sup_le hmax)
      have hm_ne : evalFX5 hC (MvPolynomial.monomial m 1) ≠ 0 := fun h0 => by
        rw [h0, place_ord_zero5] at hm_eq; simp at hm_eq; omega
      refine ⟨m, S.toFinite.mem_toFinset.mp hm_fin, hm_ne, ?_⟩
      rw [poleDivOfSet5_apply, ← hm_eq]; omega
  ext v
  rw [Finsupp.add_apply, poleDivOfSet5_apply, poleDivOfSet5_apply, poleDivOfSet5_apply, ← Nat.cast_add]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun m hm => ?_
    obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Set.mem_add.mp ((S₁ + S₂).toFinite.mem_toFinset.mp hm)
    have hmul : evalFX5 hC (MvPolynomial.monomial (m₁ + m₂) 1) =
        evalFX5 hC (MvPolynomial.monomial m₁ 1) * evalFX5 hC (MvPolynomial.monomial m₂ 1) := by
      rw [← map_mul, MvPolynomial.monomial_mul_monomial, mul_one]
    rw [hmul]
    by_cases hprod0 : evalFX5 hC (MvPolynomial.monomial m₁ 1) *
        evalFX5 hC (MvPolynomial.monomial m₂ 1) = 0
    · rw [hprod0, place_ord_zero5]; simp
    · have hne₁ : evalFX5 hC (MvPolynomial.monomial m₁ 1) ≠ 0 := fun h => hprod0 (by simp [h])
      have hne₂ : evalFX5 hC (MvPolynomial.monomial m₂ 1) ≠ 0 := fun h => hprod0 (by simp [h])
      rw [Place.ord_mul (RatFunc L) (FiberX L (CurveK5 C hC)) v hne₁ hne₂]
      have hle₁ := Finset.le_sup (f := fun m' =>
        (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK5 C hC)) v
          (evalFX5 hC (MvPolynomial.monomial m' 1)))).toNat) (S₁.toFinite.mem_toFinset.mpr hm₁)
      have hle₂ := Finset.le_sup (f := fun m' =>
        (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK5 C hC)) v
          (evalFX5 hC (MvPolynomial.monomial m' 1)))).toNat) (S₂.toFinite.mem_toFinset.mpr hm₂)
      omega
  · obtain ⟨m₁, hm₁, hne₁, hord₁⟩ := hwitness S₁ h0₁ v
    obtain ⟨m₂, hm₂, hne₂, hord₂⟩ := hwitness S₂ h0₂ v
    have hmem : m₁ + m₂ ∈ (S₁ + S₂).toFinite.toFinset :=
      (S₁ + S₂).toFinite.mem_toFinset.mpr (Set.add_mem_add hm₁ hm₂)
    have hmul : evalFX5 hC (MvPolynomial.monomial (m₁ + m₂) 1) =
        evalFX5 hC (MvPolynomial.monomial m₁ 1) * evalFX5 hC (MvPolynomial.monomial m₂ 1) := by
      rw [← map_mul, MvPolynomial.monomial_mul_monomial, mul_one]
    have hord_sum : -Place.ord (RatFunc L) (FiberX L (CurveK5 C hC)) v
        (evalFX5 hC (MvPolynomial.monomial (m₁ + m₂) 1)) =
        poleDivOfSet5 hC S₁ v + poleDivOfSet5 hC S₂ v := by
      rw [hmul, Place.ord_mul (RatFunc L) (FiberX L (CurveK5 C hC)) v hne₁ hne₂]; omega
    have hle := Finset.le_sup (f := fun m' =>
      (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK5 C hC)) v
        (evalFX5 hC (MvPolynomial.monomial m' 1)))).toNat) hmem
    rw [hord_sum, poleDivOfSet5_apply, poleDivOfSet5_apply] at hle; omega

/-- The Order-3 five-cap pole divisor `Delta_{L0} = poleDivOfSet5 hC (Support5BJ L0.1 L0.2.1 0)`. -/
def poleDiv5Cap : Divisor (RatFunc L) (FiberX L (CurveK5 C hC)) :=
  poleDivOfSet5 hC (Support5BJ L0.1 L0.2.1 0)

/-- Scaling inequality: `6 • poleDiv5Cap hC <= poleDivOfSet5 hC (Support5BJ (6 * L0.1) (6 * L0.2.1) 0)`. -/
lemma six_smul_poleDiv5Cap_le :
    (6 : ℤ) • poleDiv5Cap hC ≤
      poleDivOfSet5 hC (Support5BJ (6 * L0.1) (6 * L0.2.1) 0) := fun v => by
  rw [Finsupp.smul_apply, smul_eq_mul, poleDiv5Cap, poleDivOfSet5_apply, poleDivOfSet5_apply]
  have hle : 6 * ((Support5BJ L0.1 L0.2.1 0).toFinite.toFinset.sup fun m =>
      (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK5 C hC)) v
        (evalFX5 hC (MvPolynomial.monomial m 1)))).toNat) ≤
      (Support5BJ (6 * L0.1) (6 * L0.2.1) 0).toFinite.toFinset.sup fun m =>
        (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK5 C hC)) v
          (evalFX5 hC (MvPolynomial.monomial m 1)))).toNat := by
    have hne : (Support5BJ L0.1 L0.2.1 0).toFinite.toFinset.Nonempty :=
      ⟨0, (Support5BJ L0.1 L0.2.1 0).toFinite.mem_toFinset.mpr (zero_mem_Support5BJ _ _ _)⟩
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (Support5BJ L0.1 L0.2.1 0).toFinite.toFinset
      (fun m' => (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK5 C hC)) v
        (evalFX5 hC (MvPolynomial.monomial m' 1)))).toNat) hne
    have hsup_le : (Support5BJ L0.1 L0.2.1 0).toFinite.toFinset.sup (fun m' =>
        (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK5 C hC)) v
          (evalFX5 hC (MvPolynomial.monomial m' 1)))).toNat) ≤
        (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK5 C hC)) v
          (evalFX5 hC (MvPolynomial.monomial m 1)))).toNat := Finset.sup_le hmax
    refine (Nat.mul_le_mul_left 6 hsup_le).trans ?_
    have hm_set : m ∈ Support5BJ L0.1 L0.2.1 0 := (Support5BJ L0.1 L0.2.1 0).toFinite.mem_toFinset.mp hm
    have hm6_set : 6 • m ∈ Support5BJ (6 * L0.1) (6 * L0.2.1) 0 := by
      simp only [Support5BJ, Set.mem_ofPred_eq, Finsupp.smul_apply, smul_eq_mul] at hm_set ⊢
      exact ⟨by omega, by omega, by omega⟩
    have hm6_fin := (Support5BJ (6 * L0.1) (6 * L0.2.1) 0).toFinite.mem_toFinset.mpr hm6_set
    have hpow : evalFX5 hC (MvPolynomial.monomial (6 • m) (1 : BaseField)) =
        (evalFX5 hC (MvPolynomial.monomial m (1 : BaseField))) ^ 6 := by
      rw [← map_pow, MvPolynomial.monomial_pow, one_pow]
    by_cases h0 : evalFX5 hC (MvPolynomial.monomial m (1 : BaseField)) = 0
    · rw [h0, place_ord_zero5]; simp
    · have hord_pow : ∀ (x : FiberX L (CurveK5 C hC)) (hx : x ≠ 0) (n : ℕ),
          Place.ord (RatFunc L) (FiberX L (CurveK5 C hC)) v (x ^ n) =
            (n : ℤ) * Place.ord (RatFunc L) (FiberX L (CurveK5 C hC)) v x := fun x hx n => by
        induction n with
        | zero => simp [Place.ord_one]
        | succ n ih =>
          rw [pow_succ, Place.ord_mul (RatFunc L) (FiberX L (CurveK5 C hC)) v (pow_ne_zero n hx) hx, ih]
          push_cast; ring
      have hord6 : Place.ord (RatFunc L) (FiberX L (CurveK5 C hC)) v
          (evalFX5 hC (MvPolynomial.monomial (6 • m) 1)) =
          6 * Place.ord (RatFunc L) (FiberX L (CurveK5 C hC)) v
            (evalFX5 hC (MvPolynomial.monomial m 1)) := by
        rw [hpow, hord_pow _ h0 6]; ring
      have hsup6 := Finset.le_sup (f := fun m' =>
        (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK5 C hC)) v
          (evalFX5 hC (MvPolynomial.monomial m' 1)))).toNat) hm6_fin
      rw [hord6] at hsup6; omega
  exact_mod_cast hle

private lemma poleDivOfSet5_sub_eq_six :
    poleDivOfSet5 hC (Support5BJ (6 * (2 * L0.1 + 3)) (6 * (2 * L0.2.1 + 3)) 6) -
    poleDivOfSet5 hC (Support5BJ (6 * (L0.1 + 3)) (6 * (L0.2.1 + 3)) 6) =
      poleDivOfSet5 hC (Support5BJ (6 * L0.1) (6 * L0.2.1) 0) := by
  let S0 := Support5BJ (6 * L0.1) (6 * L0.2.1) 0
  let S1 := Support5BJ (6 * (L0.1 + 3)) (6 * (L0.2.1 + 3)) 6
  have h0_0 : (0 : Fin 5 →₀ ℕ) ∈ S0 := zero_mem_Support5BJ _ _ _
  have h0_1 : (0 : Fin 5 →₀ ℕ) ∈ S1 := zero_mem_Support5BJ _ _ _
  have hadd : S0 + S1 = Support5BJ (6 * (2 * L0.1 + 3)) (6 * (2 * L0.2.1 + 3)) 6 := by
    have hch : L0.2.1 ≤ L0.1 := hC.chamber
    have h := Support5BJ_add_of_dvd6 (B1 := 6 * L0.1) (k1 := L0.2.1) (A1 := 0)
      (B2 := 6 * (L0.1 + 3)) (k2 := L0.2.1 + 3) (A2 := 6)
      (Nat.mul_le_mul_left 6 hch) (Nat.mul_le_mul_left 6 (by omega))
    have hB : 6 * L0.1 + 6 * (L0.1 + 3) = 6 * (2 * L0.1 + 3) := by ring
    have hJ : 6 * (L0.2.1 + (L0.2.1 + 3)) = 6 * (2 * L0.2.1 + 3) := by ring
    simpa only [S0, S1, hB, hJ, zero_add] using h
  let : Finite (S0 + S1) := (S0.toFinite.add S1.toFinite).to_subtype
  rw [poleDivOfSet5_congr hC hadd.symm, poleDivOfSet5_add hC h0_0 h0_1]; abel

private lemma bivar_transpose_eval_and_deriv5
    (u : FiberX L (CurveK5 C hC))
    (hu_trans : ∀ f : Polynomial (RatFunc L), f ≠ 0 →
      Polynomial.aeval (R := RatFunc L) u f ≠ 0)
    (Q : Polynomial (Polynomial (RatFunc L))) :
    let φu : Polynomial (RatFunc L) →+* FiberX L (CurveK5 C hC) :=
      (Polynomial.aeval (R := RatFunc L) u).toRingHom
    have hφu_inj : Function.Injective φu := by
      rw [injective_iff_map_eq_zero]; intro f hf; by_contra hf0; exact hu_trans f hf0 hf
    let ιu : RatFunc (RatFunc L) →+* FiberX L (CurveK5 C hC) := IsFractionRing.lift hφu_inj
    let zK : FiberX L (CurveK5 C hC) :=
      algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC)) (RatFunc.X : RatFunc (RatFunc L))
    let mDeg : ℕ := Q.support.sup fun i => (Q.coeff i).natDegree
    let Hpoly : Polynomial (Polynomial (RatFunc L)) :=
      ∑ k ∈ Finset.range (mDeg + 1),
        Polynomial.monomial k (∑ i ∈ Q.support, Polynomial.monomial i ((Q.coeff i).coeff k))
    let H : Polynomial (RatFunc (RatFunc L)) :=
      Hpoly.map (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)))
    Polynomial.eval₂ ιu zK H =
      Polynomial.eval₂ (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK5 C hC))) u Q ∧
    Polynomial.aeval u (polyCoeffDer (polyDerivDer (C := RatFunc L) (A := RatFunc L)) Q) =
      Polynomial.eval₂ ιu zK H.derivative := by
  intro φu hφu_inj ιu zK mDeg Hpoly H
  have hιu_poly : ∀ g : Polynomial (RatFunc L),
      ιu (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) g) =
        Polynomial.aeval (R := RatFunc L) u g := fun g =>
    IsFractionRing.lift_algebraMap hφu_inj g
  have hC_eq : ∀ c : RatFunc L,
      algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK5 C hC)) (Polynomial.C c) =
        algebraMap (RatFunc L) (FiberX L (CurveK5 C hC)) c := fun c => by
    change algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK5 C hC))
      (algebraMap (RatFunc L) (Polynomial (RatFunc L)) c) = _
    rw [← IsScalarTower.algebraMap_apply (RatFunc L) (Polynomial (RatFunc L)) (FiberX L (CurveK5 C hC))]
  have hX_eq : algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK5 C hC)) Polynomial.X = zK := by
    rw [IsScalarTower.algebraMap_apply (Polynomial (RatFunc L)) (RatFunc (RatFunc L))
      (FiberX L (CurveK5 C hC))]; rfl
  have hH_eval_eq : ∀ (r : Polynomial (Polynomial (RatFunc L))),
      Polynomial.eval₂ ιu zK (r.map (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)))) =
      ∑ k ∈ r.support, Polynomial.aeval (R := RatFunc L) u (r.coeff k) * zK ^ k := fun r => by
    rw [Polynomial.eval₂_map]
    conv_lhs => rw [r.as_sum_support_C_mul_X_pow]
    change Polynomial.eval₂RingHom
      (ιu.comp (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)))) zK
      (∑ x ∈ r.support, Polynomial.C (r.coeff x) * Polynomial.X ^ x) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change Polynomial.eval₂ _ zK (Polynomial.C (r.coeff k) * Polynomial.X ^ k) = _
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, RingHom.comp_apply, hιu_poly]
  have hH_supp : ∀ k ∈ Finset.range (mDeg + 1),
      Hpoly.coeff k = ∑ i ∈ Q.support, Polynomial.monomial i ((Q.coeff i).coeff k) := fun k hk => by
    dsimp only [Hpoly]
    rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single k]
    · simp [Polynomial.lcoeff_apply]
    · intro j _ hjk; simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hjk]
    · intro hnot; exact absurd hk hnot
  constructor
  · rw [hH_eval_eq Hpoly]
    have hQ_sum : Polynomial.eval₂
          (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK5 C hC))) u Q =
        ∑ i ∈ Q.support, Polynomial.eval₂
          (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK5 C hC))) u
          (Polynomial.C (Q.coeff i) * Polynomial.X ^ i) := by
      conv_lhs => rw [Q.as_sum_support_C_mul_X_pow]
      exact map_sum
        (Polynomial.eval₂RingHom (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK5 C hC))) u) _ _
    rw [hQ_sum]
    have hQ_exp : ∑ i ∈ Q.support, Polynomial.eval₂
          (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK5 C hC))) u
          (Polynomial.C (Q.coeff i) * Polynomial.X ^ i) =
        ∑ i ∈ Q.support, ∑ k ∈ Finset.range (mDeg + 1),
          algebraMap (RatFunc L) (FiberX L (CurveK5 C hC)) ((Q.coeff i).coeff k) * u ^ i * zK ^ k := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
      have hdeg_le : (Q.coeff i).natDegree ≤ mDeg :=
        Finset.le_sup (f := fun i => (Q.coeff i).natDegree) hi
      conv_lhs => rw [Polynomial.as_sum_range' (Q.coeff i) (mDeg + 1) (Nat.lt_succ_of_le hdeg_le)]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, hC_eq, hX_eq]; ring
    rw [hQ_exp, Finset.sum_comm]
    have hH_sub : Hpoly.support ⊆ Finset.range (mDeg + 1) := fun k hk => by
      by_contra hnot
      have h0 : Hpoly.coeff k = 0 := by
        dsimp only [Hpoly]; rw [← Polynomial.lcoeff_apply, map_sum]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjk : j ≠ k := fun h => hnot (h ▸ hj)
        simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hjk]
      exact (Polynomial.mem_support_iff.mp hk) h0
    rw [Finset.sum_subset hH_sub (fun k _ hnot => by
      rw [Polynomial.notMem_support_iff.mp hnot, map_zero, zero_mul])]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hH_supp k hk, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by rw [Polynomial.aeval_monomial]
  · have hH_der_eq : H.derivative =
        Hpoly.derivative.map (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L))) := by
      dsimp only [H]; rw [Polynomial.derivative_map]
    rw [hH_der_eq, hH_eval_eq Hpoly.derivative]
    have hLHS : Polynomial.aeval u
          (polyCoeffDer (polyDerivDer (C := RatFunc L) (A := RatFunc L)) Q) =
        ∑ i ∈ Q.support, ∑ k ∈ Finset.range (mDeg + 1),
          algebraMap (RatFunc L) (FiberX L (CurveK5 C hC)) ((Q.coeff i).coeff k) *
            ((k : FiberX L (CurveK5 C hC)) * zK ^ (k - 1)) * u ^ i := by
      rw [Polynomial.aeval_def]
      have hsupp_sub : (polyCoeffDer (polyDerivDer (C := RatFunc L) (A := RatFunc L)) Q).support ⊆ Q.support := by
        intro i hi; rw [Polynomial.mem_support_iff, coeff_polyCoeffDer] at hi
        rw [Polynomial.mem_support_iff]; intro h0; exact hi (by rw [h0, map_zero])
      rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.sum_subset hsupp_sub (fun i _ hnot => by
        rw [Polynomial.notMem_support_iff.mp hnot, map_zero, zero_mul])]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [coeff_polyCoeffDer]
      change algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK5 C hC)) (Q.coeff i).derivative * u ^ i = _
      have hdeg_le : (Q.coeff i).natDegree ≤ mDeg :=
        Finset.le_sup (f := fun i => (Q.coeff i).natDegree) hi
      conv_lhs => rw [Polynomial.as_sum_range' (Q.coeff i) (mDeg + 1) (Nat.lt_succ_of_le hdeg_le)]
      rw [map_sum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.derivative_C_mul_X_pow]
      cases k with
      | zero => simp
      | succ k' => simp only [Nat.add_sub_cancel, map_mul, map_pow, map_natCast]; rw [hC_eq, hX_eq]; ring
    rw [hLHS, Finset.sum_comm]
    have hHder_sub : Hpoly.derivative.support ⊆ Finset.range mDeg := fun k hk => by
      have hlt : k < Hpoly.natDegree := by
        have := Polynomial.le_natDegree_of_mem_supp k hk
        have h2 := Polynomial.natDegree_derivative_lt (p := Hpoly) (by
          intro h0; rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C] at hk; simp at hk)
        omega
      have hH_le : Hpoly.natDegree ≤ mDeg := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
        dsimp only [Hpoly]; rw [← Polynomial.lcoeff_apply, map_sum]
        refine Finset.sum_eq_zero fun r hr => ?_
        have hrj : r ≠ j := by have := Finset.mem_range.mp hr; omega
        simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hrj]
      exact Finset.mem_range.mpr (lt_of_lt_of_le hlt hH_le)
    rw [Finset.sum_subset hHder_sub (fun k _ hnot => by
      rw [Polynomial.notMem_support_iff.mp hnot, map_zero, zero_mul])]
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Polynomial.coeff_derivative]
    have hk1 : k + 1 ∈ Finset.range (mDeg + 1) :=
      Finset.mem_range.mpr (Nat.add_lt_add_right (Finset.mem_range.mp hk) 1)
    rw [hH_supp (k + 1) hk1, map_mul, map_add, map_natCast, map_one, map_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by
      rw [Polynomial.aeval_monomial, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring

private lemma exists_separable_poly_for_z_over_u5
    (u : FiberX L (CurveK5 C hC))
    (hu_trans : ∀ f : Polynomial (RatFunc L), f ≠ 0 → Polynomial.aeval (R := RatFunc L) u f ≠ 0)
    (hDz_ne : (SurfaceCanonical7000.extDerivationSpec (C := RatFunc L) (E := RatFunc (RatFunc L))
        (L := FiberX L (CurveK5 C hC)) (derRatFuncX (RatFunc L))).1 u ≠ 0) :
    let φu : Polynomial (RatFunc L) →+* FiberX L (CurveK5 C hC) :=
      (Polynomial.aeval (R := RatFunc L) u).toRingHom
    have hφu_inj : Function.Injective φu := by
      rw [injective_iff_map_eq_zero]; intro f hf; by_contra hf0; exact hu_trans f hf0 hf
    let ιu : RatFunc (RatFunc L) →+* FiberX L (CurveK5 C hC) := IsFractionRing.lift hφu_inj
    let zK : FiberX L (CurveK5 C hC) :=
      algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC)) (RatFunc.X : RatFunc (RatFunc L))
    ∃ H : Polynomial (RatFunc (RatFunc L)),
      Polynomial.eval₂ ιu zK H = 0 ∧ Polynomial.eval₂ ιu zK H.derivative ≠ 0 := by
  intro φu hφu_inj ιu zK
  let Dz : Derivation (RatFunc L) (FiberX L (CurveK5 C hC)) (FiberX L (CurveK5 C hC)) :=
    (SurfaceCanonical7000.extDerivationSpec (C := RatFunc L) (E := RatFunc (RatFunc L))
      (L := FiberX L (CurveK5 C hC)) (derRatFuncX (RatFunc L))).1
  have hDz_base : ∀ e : RatFunc (RatFunc L),
      Dz (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC)) e) =
        algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC)) (derRatFuncX (RatFunc L) e) :=
    (SurfaceCanonical7000.extDerivationSpec (C := RatFunc L) (E := RatFunc (RatFunc L))
      (L := FiberX L (CurveK5 C hC)) (derRatFuncX (RatFunc L))).2
  let p : Polynomial (RatFunc (RatFunc L)) := minpoly (RatFunc (RatFunc L)) u
  have hp_sep : p.Separable := Algebra.IsSeparable.isSeparable (RatFunc (RatFunc L)) u
  have hp_deriv_ne : Polynomial.aeval u p.derivative ≠ 0 :=
    hp_sep.aeval_derivative_ne_zero (minpoly.aeval (RatFunc (RatFunc L)) u)
  have hclr : ∀ i : ℕ, ∃ (num den : Polynomial (RatFunc L)), den ≠ 0 ∧
      p.coeff i * algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) den =
        algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) num := fun i => by
    obtain ⟨⟨num, ⟨den, hden⟩⟩, hEq⟩ :=
      IsLocalization.surj (nonZeroDivisors (Polynomial (RatFunc L))) (p.coeff i)
    exact ⟨num, den, nonZeroDivisors.ne_zero hden, hEq⟩
  choose num den hden_ne hden_eq using hclr
  let D0 : Polynomial (RatFunc L) := ∏ i ∈ p.support, den i
  have hD0_ne : D0 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hden_ne i
  let Q : Polynomial (Polynomial (RatFunc L)) :=
    ∑ i ∈ p.support, Polynomial.monomial i (num i * ∏ j ∈ p.support.erase i, den j)
  have hQ_map : Q.map (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L))) =
      Polynomial.C (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) D0) * p := by
    ext i; rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    by_cases hi : i ∈ p.support
    · dsimp only [Q]; rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single i]
      · simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_eq_same]
        have hD_sp : D0 = den i * ∏ j ∈ p.support.erase i, den j :=
          (Finset.mul_prod_erase p.support den hi).symm
        have hmul1 : algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) D0 * p.coeff i =
            (p.coeff i * algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (den i)) *
              algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (∏ j ∈ p.support.erase i, den j) := by
          rw [hD_sp, map_mul]; ring
        rw [hmul1, hden_eq i, ← map_mul]
      · intro j _ hji; simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hji]
      · intro hnot; exact absurd hi hnot
    · have hp0 : p.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
      rw [hp0, mul_zero]; dsimp only [Q]; rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_zero]
      · exact map_zero _
      · intro j hj; have hji : j ≠ i := fun h => hi (h ▸ hj)
        simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hji]
  have hD0_K_ne : algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK5 C hC)) D0 ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC))]
    have hinj : Function.Injective (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC))) :=
      (injective_iff_map_eq_zero _).mpr fun r hr => by
        by_contra hr0
        have h1 : algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC)) (r * r⁻¹) = 0 := by
          rw [map_mul, hr, zero_mul]
        rw [@mul_inv_cancel₀ (RatFunc (RatFunc L)) _ _ hr0, map_one] at h1; exact one_ne_zero h1
    exact (map_ne_zero_iff _ hinj).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial (RatFunc L)) (RatFunc (RatFunc L)))).mpr hD0_ne)
  have hQ_eval0 : Polynomial.eval₂ (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK5 C hC))) u Q = 0 := by
    have h1 : Polynomial.eval₂ (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK5 C hC))) u Q =
        Polynomial.aeval u (Q.map (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)))) := by
      rw [Polynomial.aeval_map_algebraMap]; rfl
    rw [h1, hQ_map, map_mul, minpoly.aeval, mul_zero]
  obtain ⟨hHz_eq_Q, hHder_eq⟩ := bivar_transpose_eval_and_deriv5 hC u hu_trans Q
  let mDeg : ℕ := Q.support.sup fun i => (Q.coeff i).natDegree
  let Hpoly : Polynomial (Polynomial (RatFunc L)) :=
    ∑ k ∈ Finset.range (mDeg + 1),
      Polynomial.monomial k (∑ i ∈ Q.support, Polynomial.monomial i ((Q.coeff i).coeff k))
  let H : Polynomial (RatFunc (RatFunc L)) :=
    Hpoly.map (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)))
  have hHz_zero : Polynomial.eval₂ ιu zK H = 0 := hHz_eq_Q.trans hQ_eval0
  have hcomp_der : ∀ g : Polynomial (RatFunc L),
      Dz (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK5 C hC)) g) =
        algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK5 C hC)) g.derivative := fun g => by
    rw [IsScalarTower.algebraMap_apply (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC)),
      hDz_base, CurveFiberDeg7000.derRatFuncX_algebraMap_poly (RatFunc L) g,
      ← IsScalarTower.algebraMap_apply (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC))]
  have hDzQ : Dz (Polynomial.eval₂ (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK5 C hC))) u Q) =
      Polynomial.eval₂ ιu zK H.derivative +
      Polynomial.eval₂ (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK5 C hC))) u Q.derivative * Dz u := by
    have hchain := SurfaceCanonical7000.derivation_aeval_eq
      (SurfaceCanonical7000.polyDerivDer (C := RatFunc L) (A := RatFunc L)) Dz hcomp_der Q u
    change Dz (Polynomial.aeval u Q) = _; rw [hchain, hHder_eq]; rfl
  have hQT_ne : Polynomial.eval₂ (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK5 C hC))) u Q.derivative ≠ 0 := by
    have h1 : Polynomial.eval₂ (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK5 C hC))) u Q.derivative =
        Polynomial.aeval u (Q.derivative.map (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)))) := by
      rw [Polynomial.aeval_map_algebraMap]; rfl
    rw [h1, ← Polynomial.derivative_map, hQ_map, Polynomial.derivative_C_mul, map_mul, Polynomial.aeval_C,
      ← IsScalarTower.algebraMap_apply (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC))]
    exact mul_ne_zero hD0_K_ne hp_deriv_ne
  refine ⟨H, hHz_zero, fun h0 => ?_⟩
  rw [hQ_eval0, map_zero, h0, zero_add] at hDzQ
  exact mul_ne_zero hQT_ne hDz_ne hDzQ.symm

private lemma isSeparable_over_element_of_derZ_ne_zero5
    (u : FiberX L (CurveK5 C hC))
    (hu_trans : ∀ f : Polynomial (RatFunc L), f ≠ 0 → Polynomial.aeval (R := RatFunc L) u f ≠ 0)
    (hDz_ne : (SurfaceCanonical7000.extDerivationSpec (C := RatFunc L) (E := RatFunc (RatFunc L))
        (L := FiberX L (CurveK5 C hC)) (derRatFuncX (RatFunc L))).1 u ≠ 0) :
    let φu : Polynomial (RatFunc L) →+* FiberX L (CurveK5 C hC) :=
      (Polynomial.aeval (R := RatFunc L) u).toRingHom
    have hφu_inj : Function.Injective φu := by
      rw [injective_iff_map_eq_zero]; intro f hf; by_contra hf0; exact hu_trans f hf0 hf
    let ιu : RatFunc (RatFunc L) →+* FiberX L (CurveK5 C hC) := IsFractionRing.lift hφu_inj
    letI : Algebra (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC)) := ιu.toAlgebra
    FiniteDimensional (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC)) ∧
      Algebra.IsSeparable (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC)) := by
  intro φu hφu_inj ιu
  let zK : FiberX L (CurveK5 C hC) :=
    algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC)) (RatFunc.X : RatFunc (RatFunc L))
  obtain ⟨H, hHz_zero, hH_deriv_ne⟩ := exists_separable_poly_for_z_over_u5 hC u hu_trans hDz_ne
  let algU : Algebra (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC)) := ιu.toAlgebra
  have hH_ne0 : H ≠ 0 := fun h0 => by
    rw [h0, Polynomial.derivative_zero, Polynomial.eval₂_zero] at hH_deriv_ne; exact hH_deriv_ne rfl
  let : Algebra (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC)) := algU
  have hz_int : IsIntegral (RatFunc (RatFunc L)) zK := isAlgebraic_iff_isIntegral.mp ⟨H, hH_ne0, hHz_zero⟩
  have hz_sep : (minpoly (RatFunc (RatFunc L)) zK).Separable := by
    let mp := minpoly (RatFunc (RatFunc L)) zK
    obtain ⟨g, hg⟩ := minpoly.dvd (RatFunc (RatFunc L)) zK hHz_zero
    have hmp_deriv_ne : mp.derivative ≠ 0 := fun h0 => by
      have h1 := congr_arg Polynomial.derivative hg
      rw [Polynomial.derivative_mul, h0, zero_mul, zero_add] at h1
      have h2 : Polynomial.eval₂ (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC))) zK H.derivative =
          Polynomial.eval₂ (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC))) zK mp *
            Polynomial.eval₂ (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC))) zK g.derivative := by
        rw [h1, Polynomial.eval₂_mul]
      have hmp0 : Polynomial.eval₂ (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC))) zK mp = 0 :=
        minpoly.aeval (RatFunc (RatFunc L)) zK
      rw [hmp0, zero_mul] at h2; exact hH_deriv_ne h2
    exact Bezoutian3Cap7000.CurveK.separable_of_irreducible_deriv_ne_zero (minpoly.irreducible hz_int) hmp_deriv_ne
  let E_zu : IntermediateField (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC)) :=
    IntermediateField.adjoin (RatFunc (RatFunc L)) ({zK} : Set (FiberX L (CurveK5 C hC)))
  have hF_in_Ezu : ∀ c : RatFunc L,
      (FiberX.instAlgebraBase (C := L) (K := CurveK5 C hC)).algebraMap c ∈ E_zu := fun c => by
    have heq : (FiberX.instAlgebraBase (C := L) (K := CurveK5 C hC)).algebraMap c =
        algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC))
          (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (Polynomial.C c)) := by
      change _ = ιu (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (Polynomial.C c))
      rw [IsFractionRing.lift_algebraMap hφu_inj]
      change algebraMap (RatFunc L) (FiberX L (CurveK5 C hC)) c = Polynomial.aeval (R := RatFunc L) u (Polynomial.C c)
      rw [Polynomial.aeval_C]
    rw [heq]; exact E_zu.algebraMap_mem _
  have hFz_in_Ezu : ∀ r : RatFunc (RatFunc L),
      (FiberX.instAlgebraRatFunc (C := L) (K := CurveK5 C hC)).algebraMap r ∈ E_zu := by
    intro r
    obtain ⟨⟨a, s⟩, hrs⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial (RatFunc L))) r
    have hs0 : algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1 ≠ 0 :=
      fun h0 => nonZeroDivisors.ne_zero s.2 ((map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp h0)
    have hpoly_in : ∀ q : Polynomial (RatFunc L),
        (FiberX.instAlgebraRatFunc (C := L) (K := CurveK5 C hC)).algebraMap
          (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) q) ∈ E_zu := fun q => by
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ h₁ h₂ => rw [map_add, map_add]; exact E_zu.add_mem h₁ h₂
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
        have hX_zK : (FiberX.instAlgebraRatFunc (C := L) (K := CurveK5 C hC)).algebraMap
            (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) Polynomial.X) = zK := rfl
        rw [hX_zK]
        exact E_zu.mul_mem (hF_in_Ezu c) (pow_mem (IntermediateField.subset_adjoin _ _ (Set.mem_singleton zK)) n)
    have hmul_E := congr_arg (FiberX.instAlgebraRatFunc (C := L) (K := CurveK5 C hC)).algebraMap hrs
    rw [map_mul] at hmul_E
    have hs_K_ne : (FiberX.instAlgebraRatFunc (C := L) (K := CurveK5 C hC)).algebraMap
        (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1) ≠ 0 := fun h0 => by
      have h1 := congr_arg (FiberX.instAlgebraRatFunc (C := L) (K := CurveK5 C hC)).algebraMap
        (@mul_inv_cancel₀ (RatFunc (RatFunc L)) _ _ hs0)
      rw [map_mul, h0, zero_mul, map_one] at h1; exact zero_ne_one h1
    rw [eq_div_of_mul_eq hs_K_ne hmul_E]; exact E_zu.div_mem (hpoly_in a) (hpoly_in s.1)
  have : FiniteDimensional (RatFunc (RatFunc L)) E_zu := IntermediateField.adjoin.finiteDimensional hz_int
  have : Algebra.IsSeparable (RatFunc (RatFunc L)) E_zu :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable
      (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC))).mpr hz_sep
  have : FiniteDimensional E_zu (FiberX L (CurveK5 C hC)) := by
    obtain ⟨s, hs⟩ := @Module.Finite.fg_top (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC)) _ _
      (FiberX.instAlgebraRatFunc (C := L) (K := CurveK5 C hC)).toModule
      (FiberX.instFiniteDimensional (C := L) (K := CurveK5 C hC))
    refine Module.Finite.of_fg_top ⟨s, eq_top_iff.mpr fun x _ => ?_⟩
    let : Algebra (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC)) :=
      FiberX.instAlgebraRatFunc (C := L) (K := CurveK5 C hC)
    have hx : x ∈ Submodule.span (RatFunc (RatFunc L)) (s : Set (FiberX L (CurveK5 C hC))) := by
      rw [hs]; trivial
    refine Submodule.span_induction
      (p := fun y _ => y ∈ Submodule.span E_zu (s : Set (FiberX L (CurveK5 C hC))))
      (fun y hy => Submodule.subset_span hy) (Submodule.zero_mem _)
      (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb) (fun r y _ hy => ?_) hx
    let rE : E_zu := ⟨(FiberX.instAlgebraRatFunc (C := L) (K := CurveK5 C hC)).algebraMap r, hFz_in_Ezu r⟩
    change rE • y ∈ Submodule.span E_zu (s : Set (FiberX L (CurveK5 C hC)))
    exact Submodule.smul_mem _ rE hy
  have : Algebra.IsSeparable E_zu (FiberX L (CurveK5 C hC)) := by
    refine ⟨fun x => ?_⟩
    have hx_sep_z : (@minpoly (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC)) _ _
        (FiberX.instAlgebraRatFunc (C := L) (K := CurveK5 C hC)) x).Separable :=
      @Algebra.IsSeparable.isSeparable (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC)) _ _
        (FiberX.instAlgebraRatFunc (C := L) (K := CurveK5 C hC))
        (FiberX.instIsSeparable (C := L) (K := CurveK5 C hC)) x
    let ιFz : RatFunc (RatFunc L) →+* E_zu :=
      (FiberX.instAlgebraRatFunc (C := L) (K := CurveK5 C hC)).algebraMap.codRestrict E_zu.toSubring hFz_in_Ezu
    let qE : Polynomial E_zu :=
      (@minpoly (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC)) _ _
        (FiberX.instAlgebraRatFunc (C := L) (K := CurveK5 C hC)) x).map ιFz
    have hqE_root : Polynomial.aeval x qE = 0 := by
      dsimp only [qE]; rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      exact @minpoly.aeval (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC)) _ _
        (FiberX.instAlgebraRatFunc (C := L) (K := CurveK5 C hC)) x
    exact Polynomial.Separable.of_dvd hx_sep_z.map (minpoly.dvd E_zu x hqE_root)
  exact ⟨Module.Finite.trans E_zu (FiberX L (CurveK5 C hC)),
    Algebra.IsSeparable.trans (RatFunc (RatFunc L)) E_zu (FiberX L (CurveK5 C hC))⟩

private structure FiberOverElem5 (u : FiberX L (CurveK5 C hC))
    (_hu : ∀ f : Polynomial (RatFunc L), f ≠ 0 → Polynomial.aeval (R := RatFunc L) u f ≠ 0) where
  val : FiberX L (CurveK5 C hC)

namespace FiberOverElem5

private def equivFX {T k : ℕ} {L0 : Cap5} {C : Ideal Poly5s}
    (hC : IsolatedCurve33J_7065 T k L0 C) (u : FiberX L (CurveK5 C hC))
    (hu : ∀ f : Polynomial (RatFunc L), f ≠ 0 → Polynomial.aeval (R := RatFunc L) u f ≠ 0) :
    FiberOverElem5 hC u hu ≃ FiberX L (CurveK5 C hC) where
  toFun := FiberOverElem5.val
  invFun := FiberOverElem5.mk
  left_inv _ := rfl
  right_inv _ := rfl

private instance instField {T k : ℕ} {L0 : Cap5} {C : Ideal Poly5s}
    (hC : IsolatedCurve33J_7065 T k L0 C) (u : FiberX L (CurveK5 C hC))
    (hu : ∀ f : Polynomial (RatFunc L), f ≠ 0 → Polynomial.aeval (R := RatFunc L) u f ≠ 0) :
    Field (FiberOverElem5 hC u hu) := (equivFX hC u hu).field

private def ringEquivFX {T k : ℕ} {L0 : Cap5} {C : Ideal Poly5s}
    (hC : IsolatedCurve33J_7065 T k L0 C) (u : FiberX L (CurveK5 C hC))
    (hu : ∀ f : Polynomial (RatFunc L), f ≠ 0 → Polynomial.aeval (R := RatFunc L) u f ≠ 0) :
    FiberOverElem5 hC u hu ≃+* FiberX L (CurveK5 C hC) where
  toFun := FiberOverElem5.val
  invFun := FiberOverElem5.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private def ιuHom {T k : ℕ} {L0 : Cap5} {C : Ideal Poly5s}
    (hC : IsolatedCurve33J_7065 T k L0 C) (u : FiberX L (CurveK5 C hC))
    (hu : ∀ f : Polynomial (RatFunc L), f ≠ 0 → Polynomial.aeval (R := RatFunc L) u f ≠ 0) :
    RatFunc (RatFunc L) →+* FiberOverElem5 hC u hu :=
  let φu : Polynomial (RatFunc L) →+* FiberX L (CurveK5 C hC) :=
    (Polynomial.aeval (R := RatFunc L) u).toRingHom
  have hφu_inj : Function.Injective φu := by
    rw [injective_iff_map_eq_zero]; intro f hf; by_contra hf0; exact hu f hf0 hf
  (ringEquivFX hC u hu).symm.toRingHom.comp (IsFractionRing.lift hφu_inj)

private instance instAlgebraRatFunc {T k : ℕ} {L0 : Cap5} {C : Ideal Poly5s}
    (hC : IsolatedCurve33J_7065 T k L0 C) (u : FiberX L (CurveK5 C hC))
    (hu : ∀ f : Polynomial (RatFunc L), f ≠ 0 → Polynomial.aeval (R := RatFunc L) u f ≠ 0) :
    Algebra (RatFunc (RatFunc L)) (FiberOverElem5 hC u hu) := (ιuHom hC u hu).toAlgebra

private instance instAlgebraBase {T k : ℕ} {L0 : Cap5} {C : Ideal Poly5s}
    (hC : IsolatedCurve33J_7065 T k L0 C) (u : FiberX L (CurveK5 C hC))
    (hu : ∀ f : Polynomial (RatFunc L), f ≠ 0 → Polynomial.aeval (R := RatFunc L) u f ≠ 0) :
    Algebra (RatFunc L) (FiberOverElem5 hC u hu) :=
  ((algebraMap (RatFunc (RatFunc L)) (FiberOverElem5 hC u hu)).comp
    (algebraMap (RatFunc L) (RatFunc (RatFunc L)))).toAlgebra

private instance instIsScalarTowerBaseRatFunc {T k : ℕ} {L0 : Cap5} {C : Ideal Poly5s}
    (hC : IsolatedCurve33J_7065 T k L0 C) (u : FiberX L (CurveK5 C hC))
    (hu : ∀ f : Polynomial (RatFunc L), f ≠ 0 → Polynomial.aeval (R := RatFunc L) u f ≠ 0) :
    IsScalarTower (RatFunc L) (RatFunc (RatFunc L)) (FiberOverElem5 hC u hu) :=
  ⟨fun r x y => by rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def r x, map_mul, mul_assoc]; rfl⟩

private instance instAlgebraPoly {T k : ℕ} {L0 : Cap5} {C : Ideal Poly5s}
    (hC : IsolatedCurve33J_7065 T k L0 C) (u : FiberX L (CurveK5 C hC))
    (hu : ∀ f : Polynomial (RatFunc L), f ≠ 0 → Polynomial.aeval (R := RatFunc L) u f ≠ 0) :
    Algebra (Polynomial (RatFunc L)) (FiberOverElem5 hC u hu) :=
  ((algebraMap (RatFunc (RatFunc L)) (FiberOverElem5 hC u hu)).comp
    (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)))).toAlgebra

private instance instIsScalarTowerBasePoly {T k : ℕ} {L0 : Cap5} {C : Ideal Poly5s}
    (hC : IsolatedCurve33J_7065 T k L0 C) (u : FiberX L (CurveK5 C hC))
    (hu : ∀ f : Polynomial (RatFunc L), f ≠ 0 → Polynomial.aeval (R := RatFunc L) u f ≠ 0) :
    IsScalarTower (RatFunc L) (Polynomial (RatFunc L)) (FiberOverElem5 hC u hu) :=
  ⟨fun r p y => by rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]; rfl⟩

private instance instIsScalarTowerPolyRatFunc {T k : ℕ} {L0 : Cap5} {C : Ideal Poly5s}
    (hC : IsolatedCurve33J_7065 T k L0 C) (u : FiberX L (CurveK5 C hC))
    (hu : ∀ f : Polynomial (RatFunc L), f ≠ 0 → Polynomial.aeval (R := RatFunc L) u f ≠ 0) :
    IsScalarTower (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (FiberOverElem5 hC u hu) :=
  ⟨fun p x y => by rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def p x, map_mul, mul_assoc]; rfl⟩

private instance instAlgebraInfty {T k : ℕ} {L0 : Cap5} {C : Ideal Poly5s}
    (hC : IsolatedCurve33J_7065 T k L0 C) (u : FiberX L (CurveK5 C hC))
    (hu : ∀ f : Polynomial (RatFunc L), f ≠ 0 → Polynomial.aeval (R := RatFunc L) u f ≠ 0) :
    Algebra (InftyRing (RatFunc L)) (FiberOverElem5 hC u hu) :=
  ((algebraMap (RatFunc (RatFunc L)) (FiberOverElem5 hC u hu)).comp
    (algebraMap (InftyRing (RatFunc L)) (RatFunc (RatFunc L)))).toAlgebra

private instance instIsScalarTowerBaseInfty {T k : ℕ} {L0 : Cap5} {C : Ideal Poly5s}
    (hC : IsolatedCurve33J_7065 T k L0 C) (u : FiberX L (CurveK5 C hC))
    (hu : ∀ f : Polynomial (RatFunc L), f ≠ 0 → Polynomial.aeval (R := RatFunc L) u f ≠ 0) :
    IsScalarTower (RatFunc L) (InftyRing (RatFunc L)) (FiberOverElem5 hC u hu) :=
  ⟨fun r x y => by rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]; congr 1⟩

private instance instIsScalarTowerInftyRatFunc {T k : ℕ} {L0 : Cap5} {C : Ideal Poly5s}
    (hC : IsolatedCurve33J_7065 T k L0 C) (u : FiberX L (CurveK5 C hC))
    (hu : ∀ f : Polynomial (RatFunc L), f ≠ 0 → Polynomial.aeval (R := RatFunc L) u f ≠ 0) :
    IsScalarTower (InftyRing (RatFunc L)) (RatFunc (RatFunc L)) (FiberOverElem5 hC u hu) :=
  ⟨fun x r y => by rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]; rfl⟩

end FiberOverElem5

private lemma evalFX5_C_mul (r : BaseField) (q : Poly5s) :
    evalFX5 hC (MvPolynomial.C r * q) = (baseFieldEquivRatFunc r) • evalFX5 hC q := by
  rw [map_mul, evalFX5_C]; exact (Algebra.smul_def (baseFieldEquivRatFunc r) (evalFX5 hC q)).symm

private def ιQMap5 (S : Set (Fin 5 →₀ ℕ)) :
    (MvPolynomial S BaseField ⧸ C.comap (MvPolynomial.monomialMap BaseField S)) →+*
      FiberX L (CurveK5 C hC) :=
  Ideal.Quotient.lift (C.comap (MvPolynomial.monomialMap BaseField S))
    ((evalFX5 hC).comp (MvPolynomial.monomialMap BaseField S).toRingHom)
    fun p hp => by change evalFX5 hC (MvPolynomial.monomialMap BaseField S p) = 0; rw [← RingHom.mem_ker, ker_evalFX5 hC]; exact hp

private lemma ιQMap5_mk (S : Set (Fin 5 →₀ ℕ)) (p : MvPolynomial S BaseField) :
    ιQMap5 hC S (Ideal.Quotient.mk _ p) = evalFX5 hC (MvPolynomial.monomialMap BaseField S p) := rfl

private lemma ιQMap5_injective (S : Set (Fin 5 →₀ ℕ)) : Function.Injective (ιQMap5 hC S) := by
  rw [injective_iff_map_eq_zero]; intro x hx
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [ιQMap5_mk] at hx; rw [Ideal.Quotient.eq_zero_iff_mem]
  change MvPolynomial.monomialMap BaseField S p ∈ C; rw [← ker_evalFX5 hC]; exact hx

private lemma ιQMap5_smul (S : Set (Fin 5 →₀ ℕ)) (r : BaseField)
    (x : MvPolynomial S BaseField ⧸ C.comap (MvPolynomial.monomialMap BaseField S)) :
    ιQMap5 hC S (r • x) = (baseFieldEquivRatFunc r) • ιQMap5 hC S x := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hsm : r • Ideal.Quotient.mk (C.comap (MvPolynomial.monomialMap BaseField S)) p =
      Ideal.Quotient.mk (C.comap (MvPolynomial.monomialMap BaseField S)) (MvPolynomial.C r * p) := by
    rw [← MvPolynomial.smul_eq_C_mul]
    exact (map_smul (Ideal.Quotient.mkₐ BaseField (C.comap (MvPolynomial.monomialMap BaseField S))) r p).symm
  rw [hsm, ιQMap5_mk, ιQMap5_mk, map_mul, MvPolynomial.monomialMap, MvPolynomial.aeval_C,
    MvPolynomial.algebraMap_eq, evalFX5_C_mul]

private def imgSubmod5 (S : Set (Fin 5 →₀ ℕ)) (N : ℕ) :
    Submodule (RatFunc L) (FiberX L (CurveK5 C hC)) where
  carrier := ιQMap5 hC S ''
    (MvPolynomial.quotientDegreeLE (C.comap (MvPolynomial.monomialMap BaseField S)) N : Set _)
  add_mem' := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a + b, Submodule.add_mem _ ha hb, map_add _ a b⟩
  zero_mem' := ⟨0, Submodule.zero_mem _, map_zero _⟩
  smul_mem' := by
    rintro c _ ⟨a, ha, rfl⟩
    refine ⟨(baseFieldEquivRatFunc.symm c) • a, Submodule.smul_mem _ _ ha, ?_⟩
    rw [ιQMap5_smul, AlgEquiv.apply_symm_apply]

private lemma finrank_imgSubmod5_eq_affineHilbertFunction (S : Set (Fin 5 →₀ ℕ)) [Finite S] (N : ℕ) :
    MvPolynomial.affineHilbertFunction (C.comap (MvPolynomial.monomialMap BaseField S)) N =
      Module.finrank (RatFunc L) (imgSubmod5 hC S N) := by
  let I_S := C.comap (MvPolynomial.monomialMap BaseField S)
  let ιQ := ιQMap5 hC S
  have hιQ_inj := ιQMap5_injective hC S
  have hιQ_smul := ιQMap5_smul hC S
  unfold MvPolynomial.affineHilbertFunction
  let b := Module.finBasis BaseField (MvPolynomial.quotientDegreeLE I_S N)
  let e : (imgSubmod5 hC S N) ≃ₗ[RatFunc L]
      (Fin (Module.finrank BaseField (MvPolynomial.quotientDegreeLE I_S N)) → RatFunc L) :=
    { toFun := fun y i => baseFieldEquivRatFunc (b.repr ⟨Classical.choose y.2, (Classical.choose_spec y.2).1⟩ i)
      invFun := fun v => ⟨∑ i, (v i) • ιQ (b i).1, Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ (v i) ⟨(b i).1, (b i).2, rfl⟩⟩
      map_add' := fun y₁ y₂ => funext fun i => by
        let a₁ : MvPolynomial.quotientDegreeLE I_S N := ⟨Classical.choose y₁.2, (Classical.choose_spec y₁.2).1⟩
        let a₂ : MvPolynomial.quotientDegreeLE I_S N := ⟨Classical.choose y₂.2, (Classical.choose_spec y₂.2).1⟩
        let a12 : MvPolynomial.quotientDegreeLE I_S N := ⟨Classical.choose (y₁ + y₂).2, (Classical.choose_spec (y₁ + y₂).2).1⟩
        have heq : a12 = a₁ + a₂ := Subtype.ext (hιQ_inj (by
          rw [Submodule.coe_add, map_add, (Classical.choose_spec (y₁ + y₂).2).2,
            (Classical.choose_spec y₁.2).2, (Classical.choose_spec y₂.2).2]; rfl))
        change baseFieldEquivRatFunc (b.repr a12 i) =
          baseFieldEquivRatFunc (b.repr a₁ i) + baseFieldEquivRatFunc (b.repr a₂ i)
        rw [heq, map_add, Finsupp.add_apply, map_add]
      map_smul' := fun c y => funext fun i => by
        let a : MvPolynomial.quotientDegreeLE I_S N := ⟨Classical.choose y.2, (Classical.choose_spec y.2).1⟩
        let ca : MvPolynomial.quotientDegreeLE I_S N := ⟨Classical.choose (c • y).2, (Classical.choose_spec (c • y).2).1⟩
        have heq : ca = (baseFieldEquivRatFunc.symm c) • a := Subtype.ext (hιQ_inj (by
          rw [Submodule.coe_smul, (Classical.choose_spec (c • y).2).2, hιQ_smul,
            AlgEquiv.apply_symm_apply, (Classical.choose_spec y.2).2]; rfl))
        change baseFieldEquivRatFunc (b.repr ca i) = c * baseFieldEquivRatFunc (b.repr a i)
        rw [heq, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, AlgEquiv.apply_symm_apply]
      left_inv := fun y => Subtype.ext (by
        let a : MvPolynomial.quotientDegreeLE I_S N := ⟨Classical.choose y.2, (Classical.choose_spec y.2).1⟩
        change ∑ i, (baseFieldEquivRatFunc (b.repr a i)) • ιQ (b i).1 = y.1
        rw [← (Classical.choose_spec y.2).2]
        have ha_sum : a.1 = ∑ i, (b.repr a i) • (b i).1 := by
          have h1 := congr_arg Subtype.val (b.sum_repr a).symm
          simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using h1
        change ∑ i, (baseFieldEquivRatFunc (b.repr a i)) • ιQ (b i).1 = ιQ a.1
        rw [ha_sum, map_sum]; refine Finset.sum_congr rfl fun i _ => (hιQ_smul _ _).symm)
      right_inv := fun v => funext fun i => by
        let a_sum : MvPolynomial.quotientDegreeLE I_S N := ∑ j, (baseFieldEquivRatFunc.symm (v j)) • b j
        have hsum_img : ιQ a_sum.1 = ∑ j, (v j) • ιQ (b j).1 := by
          have ha_val : a_sum.1 = ∑ j, (baseFieldEquivRatFunc.symm (v j)) • (b j).1 := by simp [a_sum]
          rw [ha_val, map_sum]; refine Finset.sum_congr rfl fun j _ => by rw [hιQ_smul, AlgEquiv.apply_symm_apply]
        let y_v : imgSubmod5 hC S N := ⟨∑ j, (v j) • ιQ (b j).1, Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ (v j) ⟨(b j).1, (b j).2, rfl⟩⟩
        have heq : (⟨Classical.choose y_v.2, (Classical.choose_spec y_v.2).1⟩ :
            MvPolynomial.quotientDegreeLE I_S N) = a_sum :=
          Subtype.ext (hιQ_inj ((Classical.choose_spec y_v.2).2.trans hsum_img.symm))
        change baseFieldEquivRatFunc (b.repr ⟨Classical.choose y_v.2, (Classical.choose_spec y_v.2).1⟩ i) = v i
        rw [heq]
        have hrepr_sum : b.repr a_sum = ∑ j, b.repr ((baseFieldEquivRatFunc.symm (v j)) • b j) :=
          map_sum b.repr.toLinearMap _ _
        rw [hrepr_sum]
        change baseFieldEquivRatFunc ((Finsupp.applyAddHom i)
          (∑ j, b.repr ((baseFieldEquivRatFunc.symm (v j)) • b j))) = v i
        rw [map_sum, Finset.sum_eq_single i]
        · simp [AlgEquiv.apply_symm_apply]
        · intro j _ hji; simp [hji.symm]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot }
  rw [e.finrank_eq, Module.finrank_fin_fun]

private lemma imgSubmod5_le_rrSpace {S : Set (Fin 5 →₀ ℕ)} [Finite S] (h0S : (0 : Fin 5 →₀ ℕ) ∈ S) (N : ℕ) :
    imgSubmod5 hC S N ≤
      rrSpace (RatFunc L) (FiberX L (CurveK5 C hC)) ((N : ℤ) • poleDivOfSet5 hC S) := by
  have hmon_nsmul : ∀ (n : ℕ), ∀ m ∈ n • S,
      evalFX5 hC (MvPolynomial.monomial m 1) ∈
        rrSpace (RatFunc L) (FiberX L (CurveK5 C hC)) ((n : ℤ) • poleDivOfSet5 hC S) := fun n => by
    induction n with
    | zero =>
      intro m hm; rw [zero_nsmul, Set.mem_zero] at hm; subst hm
      have h1 : evalFX5 hC (MvPolynomial.monomial 0 (1 : BaseField)) = 1 := by simp
      rw [h1, Nat.cast_zero, zero_smul]; intro v; simp
    | succ k ih =>
      intro m hm; rw [succ_nsmul] at hm; obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Set.mem_add.mp hm
      have hmul : evalFX5 hC (MvPolynomial.monomial (m₁ + m₂) (1 : BaseField)) =
          evalFX5 hC (MvPolynomial.monomial m₁ 1) * evalFX5 hC (MvPolynomial.monomial m₂ 1) := by
        rw [← map_mul, MvPolynomial.monomial_mul_monomial, mul_one]
      rw [hmul, Nat.cast_succ, add_smul, one_smul]
      exact rrSpace_mul_mem (RatFunc L) (FiberX L (CurveK5 C hC)) (ih m₁ hm₁)
        (monomial_mem_rrSpace_poleDivOfSet5 hC hm₂)
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨p, hp_deg, rfl⟩ := MvPolynomial.mem_quotientDegreeLE.mp hx
  have hmem_nsmul := MvPolynomial.monomialMap_mem_restrictSupport_nsmul h0S hp_deg
  let q := MvPolynomial.monomialMap BaseField S p
  rw [ιQMap5_mk]
  change evalFX5 hC q ∈ rrSpace (RatFunc L) (FiberX L (CurveK5 C hC)) ((N : ℤ) • poleDivOfSet5 hC S)
  rw [q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [show MvPolynomial.monomial m (q.coeff m) = MvPolynomial.C (q.coeff m) * MvPolynomial.monomial m 1 from by
    rw [MvPolynomial.C_mul_monomial, mul_one], evalFX5_C_mul]
  exact Submodule.smul_mem _ (baseFieldEquivRatFunc (q.coeff m)) (hmon_nsmul N m (hmem_nsmul hm))

private lemma transcendental_of_poleDivElem_eq_poleDivOfSet5 {S : Set (Fin 5 →₀ ℕ)} [Finite S]
    (h4S : Finsupp.single (4 : Fin 5) 1 ∈ S)
    {u : FiberX L (CurveK5 C hC)} (hu0 : u ≠ 0)
    (hu_pole : poleDivElem (RatFunc L) (FiberX L (CurveK5 C hC)) u = poleDivOfSet5 hC S) :
    ∀ f : Polynomial (RatFunc L), f ≠ 0 → Polynomial.aeval (R := RatFunc L) u f ≠ 0 := by
  let Δ := poleDivOfSet5 hC S
  intro f hf0 hfu
  have hΔ0 : Δ = 0 := by
    rw [show Δ = poleDivOfSet5 hC S from rfl, ← hu_pole]
    ext v
    rw [poleDivElem_apply hu0 v, Finsupp.zero_apply]
    have hu_int : IsIntegral (RatFunc L) u := isAlgebraic_iff_isIntegral.mp ⟨f, hf0, hfu⟩
    have hval_le : Place.val (RatFunc L) (FiberX L (CurveK5 C hC)) v u ≤ 1 := by
      by_contra hgt
      have h1lt : 1 < Place.val (RatFunc L) (FiberX L (CurveK5 C hC)) v u := lt_of_not_ge hgt
      obtain ⟨q, hq_mon, hq_ev⟩ := hu_int
      have hq_ev' : q.aeval u = 0 := hq_ev
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ,
        hq_mon.coeff_natDegree, map_one, one_mul] at hq_ev'
      have hun_eq : u ^ q.natDegree =
          - ∑ i ∈ Finset.range q.natDegree,
            algebraMap (RatFunc L) (FiberX L (CurveK5 C hC)) (q.coeff i) * u ^ i :=
        eq_neg_of_add_eq_zero_right hq_ev'
      have hval_un : Place.val (RatFunc L) (FiberX L (CurveK5 C hC)) v (u ^ q.natDegree) =
          Place.val (RatFunc L) (FiberX L (CurveK5 C hC)) v u ^ q.natDegree := map_pow _ _ _
      have hterm_lt : ∀ i ∈ Finset.range q.natDegree,
          Place.val (RatFunc L) (FiberX L (CurveK5 C hC)) v
            (algebraMap (RatFunc L) (FiberX L (CurveK5 C hC)) (q.coeff i) * u ^ i) <
          Place.val (RatFunc L) (FiberX L (CurveK5 C hC)) v u ^ q.natDegree := fun i hi => by
        rw [map_mul, map_pow]
        have hc_le : Place.val (RatFunc L) (FiberX L (CurveK5 C hC)) v
            (algebraMap (RatFunc L) (FiberX L (CurveK5 C hC)) (q.coeff i)) ≤ 1 := by
          rcases eq_or_ne (q.coeff i) 0 with hc0 | hc0
          · simp [hc0]
          · rw [Place.val_algebraMap_F (RatFunc L) (FiberX L (CurveK5 C hC)) v hc0]
        have hpow_lt : Place.val (RatFunc L) (FiberX L (CurveK5 C hC)) v u ^ i <
            Place.val (RatFunc L) (FiberX L (CurveK5 C hC)) v u ^ q.natDegree :=
          pow_lt_pow_right₀ h1lt (Finset.mem_range.mp hi)
        exact (mul_le_of_le_one_left' hc_le).trans_lt hpow_lt
      have hsum_lt : Place.val (RatFunc L) (FiberX L (CurveK5 C hC)) v
          (∑ i ∈ Finset.range q.natDegree,
            algebraMap (RatFunc L) (FiberX L (CurveK5 C hC)) (q.coeff i) * u ^ i) <
          Place.val (RatFunc L) (FiberX L (CurveK5 C hC)) v u ^ q.natDegree := by
        have hfin : ∀ s : Finset ℕ, (∀ i ∈ s,
            Place.val (RatFunc L) (FiberX L (CurveK5 C hC)) v
              (algebraMap (RatFunc L) (FiberX L (CurveK5 C hC)) (q.coeff i) * u ^ i) <
            Place.val (RatFunc L) (FiberX L (CurveK5 C hC)) v u ^ q.natDegree) →
            Place.val (RatFunc L) (FiberX L (CurveK5 C hC)) v
              (∑ i ∈ s, algebraMap (RatFunc L) (FiberX L (CurveK5 C hC)) (q.coeff i) * u ^ i) <
            Place.val (RatFunc L) (FiberX L (CurveK5 C hC)) v u ^ q.natDegree := fun s => by
          induction s using Finset.induction_on with
          | empty =>
            intro _; rw [Finset.sum_empty, map_zero]
            exact zero_lt_one.trans_le (one_le_pow₀ h1lt.le)
          | insert a s ha ih =>
            intro hall
            rw [Finset.sum_insert ha]
            exact (Valuation.map_add _ _ _).trans_lt (max_lt
              (hall a (Finset.mem_insert_self a s))
              (ih fun i hi => hall i (Finset.mem_insert_of_mem hi)))
        exact hfin _ hterm_lt
      rw [hun_eq, Valuation.map_neg] at hval_un
      exact ne_of_lt hsum_lt hval_un
    have := (Place.val_le_exp_iff (RatFunc L) (FiberX L (CurveK5 C hC)) v hu0 0).mp
      (by rwa [WithZero.exp_zero])
    omega
  have hz_ne : evalFX5 hC (MvPolynomial.X (4 : Fin 5)) ≠ 0 := by
    intro h0
    have hmem : MvPolynomial.X (4 : Fin 5) ∈ C := (ker_evalFX5 hC).symm ▸ h0
    exact hC.dom_z Polynomial.X Polynomial.X_ne_zero (by simpa using hmem)
  have hz_pole_le : poleDivElem (RatFunc L) (FiberX L (CurveK5 C hC))
      (evalFX5 hC (MvPolynomial.X (4 : Fin 5))) ≤ Δ := fun v => by
    rw [poleDivElem_apply hz_ne v,
      show Δ v = poleDivOfSet5 hC S v from rfl, poleDivOfSet5_apply]
    have hmem : Finsupp.single (4 : Fin 5) 1 ∈ S.toFinite.toFinset :=
      S.toFinite.mem_toFinset.mpr h4S
    have hle := Finset.le_sup (f := fun m' =>
      (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK5 C hC)) v
        (evalFX5 hC (MvPolynomial.monomial m' 1)))).toNat) hmem
    have hX4 : MvPolynomial.monomial (Finsupp.single (4 : Fin 5) 1) (1 : BaseField) =
        MvPolynomial.X 4 := rfl
    rw [hX4] at hle
    have hleZ := Int.ofNat_le.mpr hle
    omega
  have hdeg_z : Divisor.deg (RatFunc L) (FiberX L (CurveK5 C hC))
      (poleDivElem (RatFunc L) (FiberX L (CurveK5 C hC))
        (evalFX5 hC (MvPolynomial.X (4 : Fin 5)))) =
      (Module.finrank (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC)) : ℤ) := by
    rw [evalFX5_X4, CurveRRConst7000.poleDivElem_X,
      CurveRR7000.deg_poleDivX (RatFunc L) (FiberX L (CurveK5 C hC))]
  have hdeg_le := Divisor.deg_mono (RatFunc L) (FiberX L (CurveK5 C hC)) hz_pole_le
  rw [hΔ0, Divisor.deg_zero, hdeg_z] at hdeg_le
  have hd_pos : 1 ≤ Module.finrank (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC)) := by
    rw [FiberX.finrank_eq, CurveK5.finrank_K0_eq C hC]; exact hC.deg_pos
  omega

set_option maxHeartbeats 400000 in
private lemma exists_generic_separating_elem5 {S : Set (Fin 5 →₀ ℕ)} [Finite S]
    (h0S : (0 : Fin 5 →₀ ℕ) ∈ S) (h4S : Finsupp.single (4 : Fin 5) 1 ∈ S) :
    ∃ u : FiberX L (CurveK5 C hC),
      u ∈ imgSubmod5 hC S 1 ∧
      poleDivElem (RatFunc L) (FiberX L (CurveK5 C hC)) u = poleDivOfSet5 hC S ∧
      (SurfaceCanonical7000.extDerivationSpec (C := RatFunc L) (E := RatFunc (RatFunc L))
        (L := FiberX L (CurveK5 C hC)) (derRatFuncX (RatFunc L))).1 u ≠ 0 ∧
      (∀ f : Polynomial (RatFunc L), f ≠ 0 → Polynomial.aeval (R := RatFunc L) u f ≠ 0) := by
  let Δ := poleDivOfSet5 hC S
  let Dz : Derivation (RatFunc L) (FiberX L (CurveK5 C hC)) (FiberX L (CurveK5 C hC)) :=
    (SurfaceCanonical7000.extDerivationSpec (C := RatFunc L) (E := RatFunc (RatFunc L))
      (L := FiberX L (CurveK5 C hC)) (derRatFuncX (RatFunc L))).1
  have hDz_base : ∀ e : RatFunc (RatFunc L),
      Dz (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC)) e) =
        algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC)) (derRatFuncX (RatFunc L) e) :=
    (SurfaceCanonical7000.extDerivationSpec (C := RatFunc L) (E := RatFunc (RatFunc L))
      (L := FiberX L (CurveK5 C hC)) (derRatFuncX (RatFunc L))).2
  have hmon_in_img1 : ∀ m ∈ S, evalFX5 hC (MvPolynomial.monomial m 1) ∈ imgSubmod5 hC S 1 :=
    fun m hm => ⟨Ideal.Quotient.mk (C.comap (MvPolynomial.monomialMap BaseField S)) (MvPolynomial.X ⟨m, hm⟩),
      MvPolynomial.mk_X_mem_quotientDegreeLE (C.comap (MvPolynomial.monomialMap BaseField S)) ⟨m, hm⟩,
      by rw [ιQMap5_mk, MvPolynomial.monomialMap_X]⟩
  let H_der : Submodule (RatFunc L) (imgSubmod5 hC S 1) :=
    LinearMap.ker ((Dz.toLinearMap).comp (imgSubmod5 hC S 1).subtype)
  have hHder_proper : H_der ≠ ⊤ := fun htop => by
    have hX4_eq : (MvPolynomial.X (4 : Fin 5) : Poly5s) =
        MvPolynomial.monomial (Finsupp.single (4 : Fin 5) 1) (1 : BaseField) := by
      rw [MvPolynomial.X]
    have hz_in : evalFX5 hC (MvPolynomial.X (4 : Fin 5)) ∈ imgSubmod5 hC S 1 := by
      rw [hX4_eq]; exact hmon_in_img1 (Finsupp.single (4 : Fin 5) 1) h4S
    have h0 : Dz (evalFX5 hC (MvPolynomial.X (4 : Fin 5))) = 0 := by
      have hmem : (⟨evalFX5 hC (MvPolynomial.X 4), hz_in⟩ : imgSubmod5 hC S 1) ∈ H_der := by
        rw [htop]; trivial
      exact hmem
    rw [evalFX5_X4, hDz_base, derRatFuncX_X, map_one] at h0; exact one_ne_zero h0
  let H_pole : Place (RatFunc L) (FiberX L (CurveK5 C hC)) → Submodule (RatFunc L) (imgSubmod5 hC S 1) :=
    fun v =>
      { carrier := {x | Place.val (RatFunc L) (FiberX L (CurveK5 C hC)) v x.1 < WithZero.exp (Δ v)}
        add_mem' := fun {a b} ha hb =>
          (Valuation.map_add (Place.val (RatFunc L) (FiberX L (CurveK5 C hC)) v) _ _).trans_lt (max_lt ha hb)
        zero_mem' := by simp
        smul_mem' := fun c {a} ha =>
          (Place.val_smul_F (RatFunc L) (FiberX L (CurveK5 C hC)) v c a.1).trans_lt ha }
  have hHpole_proper : ∀ v ∈ Δ.support, H_pole v ≠ ⊤ := fun v hv htop => by
    have hpos : 0 < Δ v := by
      have hne := Finsupp.mem_support_iff.mp hv
      have hnn := poleDivOfSet5_nonneg hC S v
      rw [Finsupp.zero_apply] at hnn
      change 0 < poleDivOfSet5 hC S v
      change poleDivOfSet5 hC S v ≠ 0 at hne
      omega
    have hsup_pos : 0 < S.toFinite.toFinset.sup (fun m =>
        (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK5 C hC)) v
          (evalFX5 hC (MvPolynomial.monomial m 1)))).toNat) := by
      rw [show Δ v = poleDivOfSet5 hC S v from rfl, poleDivOfSet5_apply] at hpos; omega
    obtain ⟨m, hm, hm_eq⟩ : ∃ m ∈ S.toFinite.toFinset,
        (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK5 C hC)) v
          (evalFX5 hC (MvPolynomial.monomial m 1)))).toNat =
          S.toFinite.toFinset.sup (fun m' =>
            (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK5 C hC)) v
              (evalFX5 hC (MvPolynomial.monomial m' 1)))).toNat) := by
      have hne : S.toFinite.toFinset.Nonempty := ⟨0, S.toFinite.mem_toFinset.mpr h0S⟩
      obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image S.toFinite.toFinset
        (fun m' => (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK5 C hC)) v
          (evalFX5 hC (MvPolynomial.monomial m' 1)))).toNat) hne
      exact ⟨m, hm, le_antisymm
        (Finset.le_sup (f := fun m' => (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK5 C hC)) v
          (evalFX5 hC (MvPolynomial.monomial m' 1)))).toNat) hm)
        (Finset.sup_le hmax)⟩
    have hm_S : m ∈ S := S.toFinite.mem_toFinset.mp hm
    let x_m : imgSubmod5 hC S 1 := ⟨evalFX5 hC (MvPolynomial.monomial m 1), hmon_in_img1 m hm_S⟩
    have hxm_val : x_m.1 = evalFX5 hC (MvPolynomial.monomial m 1) := rfl
    have hlt : Place.val (RatFunc L) (FiberX L (CurveK5 C hC)) v x_m.1 < WithZero.exp (Δ v) := by
      have hmem : x_m ∈ H_pole v := by rw [htop]; trivial
      exact hmem
    have hxm_ne : x_m.1 ≠ 0 := by
      intro h0
      have : (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK5 C hC)) v
          (evalFX5 hC (MvPolynomial.monomial m 1)))).toNat = 0 := by
        rw [← hxm_val, h0, place_ord_zero5]; simp
      omega
    have hord_m : -Place.ord (RatFunc L) (FiberX L (CurveK5 C hC)) v x_m.1 = Δ v := by
      rw [hxm_val, show Δ v = poleDivOfSet5 hC S v from rfl, poleDivOfSet5_apply, ← hm_eq]; omega
    have hval_m : Place.val (RatFunc L) (FiberX L (CurveK5 C hC)) v x_m.1 = WithZero.exp (Δ v) := by
      rw [← hord_m]
      unfold Place.ord
      rw [ite_eq_right hxm_ne, neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).mpr hxm_ne)]
    exact (lt_irrefl _) (hval_m ▸ hlt)
  let idxFin : Finset (Option (Place (RatFunc L) (FiberX L (CurveK5 C hC)))) :=
    insert none (Δ.support.image some)
  let H_all : Option (Place (RatFunc L) (FiberX L (CurveK5 C hC))) →
      Submodule (RatFunc L) (imgSubmod5 hC S 1)
    | none => H_der
    | some v => H_pole v
  have hHall_proper : ∀ i ∈ idxFin, H_all i ≠ ⊤ := fun i hi => by
    rcases Finset.mem_insert.mp hi with rfl | hmem
    · exact hHder_proper
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hmem
      exact hHpole_proper v hv
  have : Infinite (RatFunc L) :=
    Infinite.of_injective (algebraMap L (RatFunc L)) (algebraMap L (RatFunc L)).injective
  obtain ⟨uSub, hu_avoid⟩ := exists_notMem_biUnion_of_infinite idxFin H_all hHall_proper
  let u : FiberX L (CurveK5 C hC) := uSub.1
  have hu_Dz : Dz u ≠ 0 := hu_avoid none (Finset.mem_insert_self none _)
  have hu0 : u ≠ 0 := fun h0 => hu_Dz (by rw [h0, map_zero])
  have hu_pole : poleDivElem (RatFunc L) (FiberX L (CurveK5 C hC)) u = Δ := by
    ext v
    rw [poleDivElem_apply hu0 v]
    have hle_val : Place.val (RatFunc L) (FiberX L (CurveK5 C hC)) v u ≤ WithZero.exp (Δ v) := by
      have hmem_rr := imgSubmod5_le_rrSpace hC h0S 1 uSub.2
      rw [Nat.cast_one, one_smul] at hmem_rr
      exact hmem_rr v
    by_cases hv : v ∈ Δ.support
    · have hnot_lt : ¬ Place.val (RatFunc L) (FiberX L (CurveK5 C hC)) v u < WithZero.exp (Δ v) :=
        hu_avoid (some v) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hv))
      have hval_eq : Place.val (RatFunc L) (FiberX L (CurveK5 C hC)) v u = WithZero.exp (Δ v) :=
        le_antisymm hle_val (not_lt.mp hnot_lt)
      have hord_u : Place.ord (RatFunc L) (FiberX L (CurveK5 C hC)) v u = -Δ v := by
        unfold Place.ord; rw [ite_eq_right hu0, hval_eq, WithZero.log_exp]
      have hnn : 0 ≤ Δ v := poleDivOfSet5_nonneg hC S v
      rw [hord_u, neg_neg, max_eq_right hnn]
    · have hΔ0 : Δ v = 0 := Finsupp.notMem_support_iff.mp hv
      rw [hΔ0] at hle_val ⊢
      have hord_nn : 0 ≤ Place.ord (RatFunc L) (FiberX L (CurveK5 C hC)) v u := by
        have := (Place.val_le_exp_iff (RatFunc L) (FiberX L (CurveK5 C hC)) v hu0 0).mp hle_val
        omega
      omega
  exact ⟨u, uSub.2, hu_pole, hu_Dz, transcendental_of_poleDivElem_eq_poleDivOfSet5 hC h4S hu0 hu_pole⟩

private lemma affineHilbertFunction_lower_bound5 {S : Set (Fin 5 →₀ ℕ)} [Finite S]
    (h0S : (0 : Fin 5 →₀ ℕ) ∈ S) (hsingleS : ∀ i : Fin 5, Finsupp.single i 1 ∈ S) :
    let I_S := C.comap (MvPolynomial.monomialMap BaseField S)
    let eDeg : ℕ := (Divisor.deg (RatFunc L) (FiberX L (CurveK5 C hC)) (poleDivOfSet5 hC S)).toNat
    ∃ M₁ : ℕ, ∀ N : ℕ, M₁ ≤ N →
      (eDeg : ℚ) * ((N : ℚ) - (M₁ : ℚ)) ≤ (MvPolynomial.affineHilbertFunction I_S N : ℚ) := by
  intro I_S eDeg
  obtain ⟨u, hu_img1, hu_pole, hu_der, hu_trans⟩ := exists_generic_separating_elem5 hC h0S (hsingleS 4)
  let φu : Polynomial (RatFunc L) →+* FiberX L (CurveK5 C hC) :=
    (Polynomial.aeval (R := RatFunc L) u).toRingHom
  have hφu_inj : Function.Injective φu := by
    rw [injective_iff_map_eq_zero]; intro f hf; by_contra hf0; exact hu_trans f hf0 hf
  let K_u := FiberOverElem5 hC u hu_trans
  obtain ⟨hfin_u_alg, hsep_u_alg⟩ := isSeparable_over_element_of_derZ_ne_zero5 hC u hu_trans hu_der
  have : FiniteDimensional (RatFunc (RatFunc L)) K_u := by
    let : Algebra (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC)) := (IsFractionRing.lift hφu_inj).toAlgebra
    let eLin : FiberX L (CurveK5 C hC) ≃ₗ[RatFunc (RatFunc L)] K_u :=
      { toFun := (FiberOverElem5.ringEquivFX hC u hu_trans).symm
        invFun := FiberOverElem5.ringEquivFX hC u hu_trans
        left_inv _ := rfl
        right_inv _ := rfl
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    exact eLin.finiteDimensional
  have : Algebra.IsSeparable (RatFunc (RatFunc L)) K_u := by
    let : Algebra (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC)) := (IsFractionRing.lift hφu_inj).toAlgebra
    let eAlg : FiberX L (CurveK5 C hC) ≃ₐ[RatFunc (RatFunc L)] K_u :=
      { toRingEquiv := (FiberOverElem5.ringEquivFX hC u hu_trans).symm
        commutes' _ := rfl }
    refine ⟨fun x => ?_⟩
    have hsep_x : (minpoly (RatFunc (RatFunc L)) (eAlg.symm x)).Separable :=
      Algebra.IsSeparable.isSeparable (RatFunc (RatFunc L)) (eAlg.symm x)
    have heq_mp : minpoly (RatFunc (RatFunc L)) (eAlg.symm x) = minpoly (RatFunc (RatFunc L)) x :=
      minpoly.algEquiv_eq eAlg.symm x
    change (minpoly (RatFunc (RatFunc L)) x).Separable
    rwa [← heq_mp]
  have hdeg_nonneg : 0 ≤ Divisor.deg (RatFunc L) (FiberX L (CurveK5 C hC)) (poleDivOfSet5 hC S) := by
    have h0 := Divisor.deg_mono (RatFunc L) (FiberX L (CurveK5 C hC)) (poleDivOfSet5_nonneg hC S)
    rwa [Divisor.deg_zero] at h0
  have heDeg_cast : (eDeg : ℤ) = Divisor.deg (RatFunc L) (FiberX L (CurveK5 C hC)) (poleDivOfSet5 hC S) :=
    Int.toNat_of_nonneg hdeg_nonneg
  have hfinrank_u : (Module.finrank (RatFunc (RatFunc L)) K_u : ℤ) =
      Divisor.deg (RatFunc L) (FiberX L (CurveK5 C hC)) (poleDivOfSet5 hC S) := by
    rw [← hu_pole]
    let eId : FiberX L (CurveK5 C hC) ≃ₐ[RatFunc L] K_u :=
      { toRingEquiv := (FiberOverElem5.ringEquivFX hC u hu_trans).symm
        commutes' := fun c => by
          apply (FiberOverElem5.ringEquivFX hC u hu_trans).injective
          change algebraMap (RatFunc L) (FiberX L (CurveK5 C hC)) c =
            IsFractionRing.lift hφu_inj (algebraMap (RatFunc L) (RatFunc (RatFunc L)) c)
          have hC : algebraMap (RatFunc L) (RatFunc (RatFunc L)) c =
              algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (Polynomial.C c) := rfl
          rw [hC, IsFractionRing.lift_algebraMap hφu_inj]; simp [φu] }
    have hu_eq_X : eId u = algebraMap (RatFunc (RatFunc L)) K_u (RatFunc.X : RatFunc (RatFunc L)) := by
      apply (FiberOverElem5.ringEquivFX hC u hu_trans).injective
      change u = IsFractionRing.lift hφu_inj
        (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) Polynomial.X)
      rw [IsFractionRing.lift_algebraMap hφu_inj]; simp [φu]
    exact (CurveRRConst7000.deg_poleDivElem_eq_finrank
      (F := RatFunc L) (K₁ := FiberX L (CurveK5 C hC)) (K₂ := K_u) eId u hu_eq_X).symm
  have hfinrank_u_nat : Module.finrank (RatFunc (RatFunc L)) K_u = eDeg := by omega
  have : Module.Free (RatFunc (RatFunc L)) K_u := Module.Free.of_divisionRing (RatFunc (RatFunc L)) K_u
  let bU := Module.finBasis (RatFunc (RatFunc L)) K_u
  have hfrac_KX : ∀ y : FiberX L (CurveK5 C hC),
      ∃ (a s : Poly5s), evalFX5 hC s ≠ 0 ∧ y * evalFX5 hC s = evalFX5 hC a := fun y => by
    obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective ((TameJung7000.toFX L (CurveK5 C hC)).symm y).val
    let : Algebra Poly5s Poly4Z := toPoly4Z.toAlgebra
    have : IsLocalization poly5SubmonoidZ Poly4Z := isLocalization_poly4Z
    obtain ⟨⟨a, ⟨s, f, hf, rfl⟩⟩, hgs⟩ := IsLocalization.surj poly5SubmonoidZ g
    have hs_ne : evalFX5 hC (Polynomial.aeval (MvPolynomial.X 4) f) ≠ 0 := fun h0 =>
      hC.dom_z f hf (by rw [← ker_evalFX5 hC]; exact h0)
    refine ⟨a, Polynomial.aeval (MvPolynomial.X 4) f, hs_ne, ?_⟩
    apply (TameJung7000.toFX L (CurveK5 C hC)).symm.injective
    rw [map_mul]; apply (CurveK5.equivQuot C hC).injective
    change ((TameJung7000.toFX L (CurveK5 C hC)).symm y).val *
        Ideal.Quotient.mk (C.map toPoly4Z) (toPoly4Z (Polynomial.aeval (MvPolynomial.X 4) f)) =
      Ideal.Quotient.mk (C.map toPoly4Z) (toPoly4Z a)
    rw [← hg, ← map_mul]; exact congr_arg (Ideal.Quotient.mk (C.map toPoly4Z)) hgs
  choose numB denB hdenB_ne hdenB_eq using
    fun j : Fin (Module.finrank (RatFunc (RatFunc L)) K_u) => hfrac_KX (bU j).val
  let gPoly : Poly5s := ∏ j : Fin (Module.finrank (RatFunc (RatFunc L)) K_u), denB j
  have hg_ne : evalFX5 hC gPoly ≠ 0 := by rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun j _ => hdenB_ne j
  have hw_in_range : ∀ j : Fin (Module.finrank (RatFunc (RatFunc L)) K_u),
      ∃ p : Poly5s, evalFX5 hC p = evalFX5 hC gPoly * (bU j).val := fun j => by
    refine ⟨numB j * ∏ i ∈ Finset.univ.erase j, denB i, ?_⟩
    have hg_sp : gPoly = denB j * ∏ i ∈ Finset.univ.erase j, denB i :=
      (Finset.mul_prod_erase Finset.univ denB (Finset.mem_univ j)).symm
    rw [hg_sp, map_mul, map_mul, mul_comm (evalFX5 hC (denB j)), mul_assoc,
      mul_comm (evalFX5 hC (denB j)), hdenB_eq j, mul_comm]
  choose pB hpB using hw_in_range
  have hlift_deg : ∀ j : Fin (Module.finrank (RatFunc (RatFunc L)) K_u),
      ∃ M : ℕ, evalFX5 hC (pB j) ∈ imgSubmod5 hC S M := fun j => by
    obtain ⟨q, hq⟩ := MvPolynomial.monomialMap_surjective hsingleS (pB j)
    exact ⟨q.totalDegree, Ideal.Quotient.mk I_S q, MvPolynomial.mk_mem_quotientDegreeLE le_rfl, by rw [ιQMap5_mk, hq]⟩
  choose degB hdegB using hlift_deg
  let M₁ : ℕ := Finset.univ.sup degB
  have himg_mono : ∀ {a b : ℕ}, a ≤ b → imgSubmod5 hC S a ≤ imgSubmod5 hC S b :=
    fun hab _ ⟨x, hx, hEq⟩ => ⟨x, MvPolynomial.quotientDegreeLE_mono I_S hab hx, hEq⟩
  have himg_mul : ∀ {a b : ℕ} {x y : FiberX L (CurveK5 C hC)},
      x ∈ imgSubmod5 hC S a → y ∈ imgSubmod5 hC S b → x * y ∈ imgSubmod5 hC S (a + b) := by
    rintro a b _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x * y, MvPolynomial.mul_mem_quotientDegreeLE hx hy, map_mul _ x y⟩
  have hu_pow_mem : ∀ k : ℕ, u ^ k ∈ imgSubmod5 hC S k := fun k => by
    induction k with
    | zero => rw [pow_zero]; exact ⟨1, MvPolynomial.one_mem_quotientDegreeLE I_S 0, map_one _⟩
    | succ k ih => rw [pow_succ]; exact himg_mul ih hu_img1
  refine ⟨M₁, fun N hMN => ?_⟩
  rw [finrank_imgSubmod5_eq_affineHilbertFunction hC S N]
  let K_span := N - M₁
  let vec : Fin K_span × Fin (Module.finrank (RatFunc (RatFunc L)) K_u) → imgSubmod5 hC S N :=
    fun ⟨k, j⟩ =>
      ⟨u ^ (k : ℕ) * (evalFX5 hC gPoly * (bU j).val), by
        have h1 : u ^ (k : ℕ) ∈ imgSubmod5 hC S (k : ℕ) := hu_pow_mem k
        have h2 : evalFX5 hC gPoly * (bU j).val ∈ imgSubmod5 hC S M₁ := by
          rw [← hpB j]; exact himg_mono (Finset.le_sup (f := degB) (Finset.mem_univ j)) (hdegB j)
        exact himg_mono (by omega) (himg_mul h1 h2)⟩
  have hli : LinearIndependent (RatFunc L) vec := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hval0 : ∑ p : Fin K_span × Fin (Module.finrank (RatFunc (RatFunc L)) K_u),
        algebraMap (RatFunc L) (FiberX L (CurveK5 C hC)) (c p) *
          (u ^ (p.1 : ℕ) * (evalFX5 hC gPoly * (bU p.2).val)) = 0 := by
      simpa [vec, Algebra.smul_def] using congr_arg Subtype.val hc
    have hfact : evalFX5 hC gPoly * ∑ j : Fin (Module.finrank (RatFunc (RatFunc L)) K_u),
        (∑ k : Fin K_span, algebraMap (RatFunc L) (FiberX L (CurveK5 C hC)) (c (k, j)) * u ^ (k : ℕ)) *
          (bU j).val = 0 := by
      rw [← hval0, Finset.mul_sum, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    have hsum0 := (mul_eq_zero.mp hfact).resolve_left hg_ne
    let q : Fin (Module.finrank (RatFunc (RatFunc L)) K_u) → Polynomial (RatFunc L) := fun j =>
      ∑ k : Fin K_span, Polynomial.monomial (k : ℕ) (c (k, j))
    have hq_eval : ∀ j, (algebraMap (RatFunc (RatFunc L)) K_u
        (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (q j))).val =
        ∑ k : Fin K_span, algebraMap (RatFunc L) (FiberX L (CurveK5 C hC)) (c (k, j)) * u ^ (k : ℕ) := fun j => by
      change IsFractionRing.lift hφu_inj (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (q j)) = _
      rw [IsFractionRing.lift_algebraMap hφu_inj]
      change Polynomial.aeval (R := RatFunc L) u (q j) = _
      dsimp only [q]; rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [Polynomial.aeval_monomial]
    have hlin_u : ∑ j : Fin (Module.finrank (RatFunc (RatFunc L)) K_u),
        (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (q j)) • bU j = 0 := by
      apply (FiberOverElem5.ringEquivFX hC u hu_trans).injective
      rw [map_sum, map_zero, ← hsum0]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (algebraMap (RatFunc (RatFunc L)) K_u
          (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (q j))).val * (bU j).val = _
      rw [hq_eval j]
    have hq_zero := Fintype.linearIndependent_iff.mp bU.linearIndependent _ hlin_u
    intro ⟨k, j⟩
    have hqj0 : q j = 0 :=
      (map_eq_zero_iff _ (IsFractionRing.injective (Polynomial (RatFunc L)) (RatFunc (RatFunc L)))).mp (hq_zero j)
    have hcoeff := congr_arg (fun f : Polynomial (RatFunc L) => f.coeff (k : ℕ)) hqj0
    rw [Polynomial.coeff_zero] at hcoeff; dsimp only [q] at hcoeff
    rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single k] at hcoeff
    · simpa [Polynomial.lcoeff_apply] using hcoeff
    · intro k' _ hk'k; have hne : (k' : ℕ) ≠ (k : ℕ) := fun h => hk'k (Fin.ext h)
      simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hne]
    · intro hnot; exact absurd (Finset.mem_univ k) hnot
  have : FiniteDimensional (RatFunc L) (imgSubmod5 hC S N) :=
    Submodule.finiteDimensional_of_le (imgSubmod5_le_rrSpace hC h0S N)
  have hcard_le := hli.fintype_card_le_finrank
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hfinrank_u_nat] at hcard_le
  have hnat : eDeg * (N - M₁) ≤ Module.finrank (RatFunc L) (imgSubmod5 hC S N) := by rwa [mul_comm] at hcard_le
  have hq : ((eDeg * (N - M₁) : ℕ) : ℚ) ≤ (Module.finrank (RatFunc L) (imgSubmod5 hC S N) : ℚ) := by exact_mod_cast hnat
  rwa [Nat.cast_mul, Nat.cast_sub hMN] at hq

/-- **Affine Hilbert Polynomial Coefficient-1 = 5-Cap Pole Divisor Degree:**
for `S = Support5BJ B J A` with `1 <= B`, `3 <= J`, `1 <= A`,
`(affineHilbertPolynomial (C.comap (monomialMap BaseField S))).coeff 1 = deg (poleDivOfSet5 hC S)`. -/
theorem affineHilbertPolynomial_coeff_one_support5BJ {B J A : ℕ}
    (hB : 1 ≤ B) (hJ : 3 ≤ J) (hA : 1 ≤ A) :
    (MvPolynomial.affineHilbertPolynomial
      (C.comap (MvPolynomial.monomialMap BaseField (Support5BJ B J A)))).coeff 1 =
      (Divisor.deg (RatFunc L) (FiberX L (CurveK5 C hC))
        (poleDivOfSet5 hC (Support5BJ B J A)) : ℚ) := by
  let S := Support5BJ B J A
  let I_S := C.comap (MvPolynomial.monomialMap BaseField S)
  let Δ := poleDivOfSet5 hC S
  have h0S : (0 : Fin 5 →₀ ℕ) ∈ S := zero_mem_Support5BJ B J A
  have hsingleS : ∀ i : Fin 5, Finsupp.single i 1 ∈ S := fun i => by
    fin_cases i <;> simp [S, Support5BJ] <;> omega
  let : FiniteDimensional (RatFunc L) (constField (RatFunc L) (FiberX L (CurveK5 C hC))) :=
    ConstFiber.finiteDimensional_constField (RatFunc L) (FiberX L (CurveK5 C hC))
  let rConst : ℕ := Module.finrank (RatFunc L) (constField (RatFunc L) (FiberX L (CurveK5 C hC)))
  have hdeg_nonneg : 0 ≤ Divisor.deg (RatFunc L) (FiberX L (CurveK5 C hC)) Δ := by
    have h0 := Divisor.deg_mono (RatFunc L) (FiberX L (CurveK5 C hC)) (poleDivOfSet5_nonneg hC S)
    rwa [Divisor.deg_zero] at h0
  let eDeg : ℕ := (Divisor.deg (RatFunc L) (FiberX L (CurveK5 C hC)) Δ).toNat
  have heDeg_cast : (eDeg : ℤ) = Divisor.deg (RatFunc L) (FiberX L (CurveK5 C hC)) Δ :=
    Int.toNat_of_nonneg hdeg_nonneg
  have hhi_bound : ∀ N : ℕ, (MvPolynomial.affineHilbertFunction I_S N : ℚ) ≤
      (eDeg : ℚ) * (N : ℚ) + (rConst : ℚ) := fun N => by
    rw [finrank_imgSubmod5_eq_affineHilbertFunction hC S N]
    have hle1 := Submodule.finrank_mono (imgSubmod5_le_rrSpace hC h0S N)
    have hle2 := finrank_rrSpace_le_deg_add_constRank
      (F := RatFunc L) (K := FiberX L (CurveK5 C hC)) (D := (N : ℤ) • Δ)
      (smul_nonneg (Nat.cast_nonneg N) (poleDivOfSet5_nonneg hC S))
    rw [Divisor.deg_smul, ← heDeg_cast] at hle2
    have hZ : (Module.finrank (RatFunc L) (imgSubmod5 hC S N) : ℤ) ≤ (eDeg : ℤ) * (N : ℤ) + (rConst : ℤ) := by
      have : (Module.finrank (RatFunc L) (imgSubmod5 hC S N) : ℤ) ≤
          (Module.finrank (RatFunc L) (rrSpace (RatFunc L) (FiberX L (CurveK5 C hC)) ((N : ℤ) • Δ)) : ℤ) :=
        Int.ofNat_le.mpr hle1
      linarith
    exact_mod_cast hZ
  obtain ⟨M₁, hlo_bound⟩ := affineHilbertFunction_lower_bound5 hC h0S hsingleS
  obtain ⟨N_hilb, hN_hilb⟩ := MvPolynomial.exists_eval_affineHilbertPolynomial I_S
  have hcoeff1 := poly_coeff_one_eq_of_linear_sandwich
    (MvPolynomial.affineHilbertPolynomial I_S) eDeg M₁ rConst (max N_hilb M₁)
    (fun N hN => by rw [hN_hilb N (le_of_max_le_left hN)]; exact hlo_bound N (le_of_max_le_right hN))
    (fun N hN => by rw [hN_hilb N (le_of_max_le_left hN)]; exact hhi_bound N)
  rw [hcoeff1, ← heDeg_cast]; exact_mod_cast rfl

/-- **Five-Cap Degree Bridge (`poleDiv5Cap_deg_le_deg5Cap`):**
`(Divisor.deg (poleDiv5Cap hC) : Q) <= deg5Cap C L0` unconditionally for every `Chamber5 L0`. -/
theorem poleDiv5Cap_deg_le_deg5Cap :
    (Divisor.deg (RatFunc L) (FiberX L (CurveK5 C hC)) (poleDiv5Cap hC) : ℚ) ≤ deg5Cap C L0 := by
  unfold deg5Cap; dsimp only
  rw [affineHilbertPolynomial_coeff_one_support5BJ hC (by omega) (by omega) (by omega),
      affineHilbertPolynomial_coeff_one_support5BJ hC (by omega) (by omega) (by omega),
      ← Int.cast_sub, ← Divisor.deg_sub, poleDivOfSet5_sub_eq_six hC]
  have h6 := Divisor.deg_mono (RatFunc L) (FiberX L (CurveK5 C hC)) (six_smul_poleDiv5Cap_le hC)
  rw [Divisor.deg_smul] at h6
  have h6q : (6 : ℚ) * (Divisor.deg (RatFunc L) (FiberX L (CurveK5 C hC)) (poleDiv5Cap hC) : ℚ) ≤
      (Divisor.deg (RatFunc L) (FiberX L (CurveK5 C hC))
        (poleDivOfSet5 hC (Support5BJ (6 * L0.1) (6 * L0.2.1) 0)) : ℚ) := by
    exact_mod_cast h6
  linarith

/-- **Positivity of `poleDiv5Cap hC`:** since `1 <= L0.1` and `Y` is transcendental over `K_X`,
`poleDiv5Cap hC` has degree at least `1`. -/
theorem one_le_deg_poleDiv5Cap :
    1 ≤ Divisor.deg (RatFunc L) (FiberX L (CurveK5 C hC)) (poleDiv5Cap hC) := by
  let Yk : FiberX L (CurveK5 C hC) := evalFX5 hC (MvPolynomial.X (0 : Fin 5))
  have hYk_ne : Yk ≠ 0 := fun h0 =>
    hC.dom_Y Polynomial.X Polynomial.X_ne_zero (by
      rw [← ker_evalFX5 hC, RingHom.mem_ker, Polynomial.aeval_X]; exact h0)
  have hY_in_S : Finsupp.single (0 : Fin 5) 1 ∈ Support5BJ L0.1 L0.2.1 0 := by
    have := hC.cap_pos; simp [Support5BJ]; omega
  have hle : poleDivElem (RatFunc L) (FiberX L (CurveK5 C hC)) Yk ≤ poleDiv5Cap hC := fun v => by
    rw [poleDivElem_apply hYk_ne v, poleDiv5Cap, poleDivOfSet5_apply]
    have hm := (Support5BJ L0.1 L0.2.1 0).toFinite.mem_toFinset.mpr hY_in_S
    have hsup := Finset.le_sup (f := fun m' =>
      (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK5 C hC)) v
        (evalFX5 hC (MvPolynomial.monomial m' 1)))).toNat) hm
    have hX0 : MvPolynomial.monomial (Finsupp.single (0 : Fin 5) 1) (1 : BaseField) = MvPolynomial.X 0 := rfl
    rw [hX0] at hsup
    have hsupZ : (((max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK5 C hC)) v Yk)).toNat : ℕ) : ℤ) ≤ _ :=
      Int.ofNat_le.mpr hsup
    omega
  have hY_pole_pos : 1 ≤ Divisor.deg (RatFunc L) (FiberX L (CurveK5 C hC))
      (poleDivElem (RatFunc L) (FiberX L (CurveK5 C hC)) Yk) := by
    by_contra hlt; push Not at hlt
    have hnn : 0 ≤ poleDivElem (RatFunc L) (FiberX L (CurveK5 C hC)) Yk := fun v => by
      rw [Finsupp.zero_apply, poleDivElem_apply hYk_ne v]; omega
    have h0 : poleDivElem (RatFunc L) (FiberX L (CurveK5 C hC)) Yk = 0 := by
      ext v; by_contra hne
      have hne' : poleDivElem (RatFunc L) (FiberX L (CurveK5 C hC)) Yk v ≠ 0 := by simpa using hne
      have hpos : 1 ≤ poleDivElem (RatFunc L) (FiberX L (CurveK5 C hC)) Yk v := by
        have := hnn v; rw [Finsupp.zero_apply] at this; omega
      have hdeg_pos : 1 ≤ Divisor.deg (RatFunc L) (FiberX L (CurveK5 C hC))
          (poleDivElem (RatFunc L) (FiberX L (CurveK5 C hC)) Yk) := by
        unfold Divisor.deg; rw [Finsupp.sum]
        have hv_mem := Finsupp.mem_support_iff.mpr hne'
        have hterm : 1 ≤ poleDivElem (RatFunc L) (FiberX L (CurveK5 C hC)) Yk v *
            (Place.deg (RatFunc L) (FiberX L (CurveK5 C hC)) v : ℤ) :=
          one_le_mul_of_one_le_of_one_le hpos (by exact_mod_cast Place.deg_pos _ _ v)
        have hsum_ge := Finset.single_le_sum
          (f := fun w => poleDivElem (RatFunc L) (FiberX L (CurveK5 C hC)) Yk w *
            (Place.deg (RatFunc L) (FiberX L (CurveK5 C hC)) w : ℤ))
          (fun w _ => mul_nonneg (hnn w) (Nat.cast_nonneg _)) hv_mem
        linarith
      omega
    have hYk_rr0 : Yk ∈ rrSpace (RatFunc L) (FiberX L (CurveK5 C hC)) 0 := fun v => by
      have hv0 : poleDivElem (RatFunc L) (FiberX L (CurveK5 C hC)) Yk v = 0 := by rw [h0]; rfl
      rw [poleDivElem_apply hYk_ne v] at hv0
      rw [Finsupp.zero_apply, Place.val_le_exp_iff (RatFunc L) (FiberX L (CurveK5 C hC)) v hYk_ne 0]
      omega
    have hYk_alg : IsAlgebraic (RatFunc L) Yk := by
      let A0 : Subalgebra (RatFunc L) (FiberX L (CurveK5 C hC)) :=
        { carrier := (rrSpace (RatFunc L) (FiberX L (CurveK5 C hC)) 0 : Set (FiberX L (CurveK5 C hC)))
          add_mem' := (rrSpace (RatFunc L) (FiberX L (CurveK5 C hC)) 0).add_mem
          one_mem' := fun v => by simp
          mul_mem' := fun hf hg => by simpa using rrSpace_mul_mem (RatFunc L) (FiberX L (CurveK5 C hC)) hf hg
          algebraMap_mem' := fun c v => by
            change Place.val (RatFunc L) (FiberX L (CurveK5 C hC)) v
              (algebraMap (RatFunc L) (FiberX L (CurveK5 C hC)) c) ≤ WithZero.exp 0
            rw [WithZero.exp_zero]
            rcases eq_or_ne c 0 with rfl | hc
            · simp
            · rw [Place.val_algebraMap_F (RatFunc L) (FiberX L (CurveK5 C hC)) v hc] }
      have : FiniteDimensional (RatFunc L) A0 :=
        inferInstanceAs (FiniteDimensional (RatFunc L) (rrSpace (RatFunc L) (FiberX L (CurveK5 C hC)) 0))
      exact (IsIntegral.map A0.val (Algebra.IsIntegral.isIntegral (⟨Yk, hYk_rr0⟩ : A0))).isAlgebraic
    obtain ⟨f, hf0, hfev⟩ := hYk_alg
    let fB : Polynomial BaseField := f.map baseFieldEquivRatFunc.symm.toRingHom
    have hfB0 : fB ≠ 0 := fun hzero =>
      hf0 (Polynomial.map_injective _ baseFieldEquivRatFunc.symm.injective (by simpa [fB] using hzero))
    have hev_all : ∀ g : Polynomial (RatFunc L),
        evalFX5 hC (Polynomial.aeval (MvPolynomial.X (0 : Fin 5))
            (g.map baseFieldEquivRatFunc.symm.toRingHom)) =
          Polynomial.aeval (R := RatFunc L) Yk g := fun g => by
      induction g using Polynomial.induction_on' with
      | add g₁ g₂ h₁ h₂ => rw [Polynomial.map_add, map_add, map_add, map_add, h₁, h₂]
      | monomial n c =>
        rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
          map_mul, map_pow, MvPolynomial.algebraMap_eq, evalFX5_C]
        change algebraMap (RatFunc L) (FiberX L (CurveK5 C hC))
            (baseFieldEquivRatFunc (baseFieldEquivRatFunc.symm c)) * Yk ^ n = _
        rw [AlgEquiv.apply_symm_apply]
    exact hC.dom_Y fB hfB0 (by rw [← ker_evalFX5 hC, RingHom.mem_ker, hev_all f, hfev])
  exact le_trans hY_pole_pos (Divisor.deg_mono (RatFunc L) (FiberX L (CurveK5 C hC)) hle)

end Deg5CapBridge

end CurveK5AndDeg5Cap


/-! ## Section 4: Order-3 Shifted Mobile System, Parametric `G = 0`, & Core Mode 1 Wiring -/

section ShiftedBasis5AndCoreMode1

open Koala7014.ShiftedBasis (PopovBasis rowWt shifted_basis_dichotomy subVanishPoly)

/-! ### 4.1 Order-3 Shifted Basis Submodule & Pole-Divisor Invariance -/

private lemma hasseDeriv_natDegree_le {R : Type*} [CommRing R] (r : ℕ) (f : Polynomial R) :
    (Polynomial.hasseDeriv r f).natDegree ≤ f.natDegree - r := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
  rw [Polynomial.hasseDeriv_coeff]
  have hgt : f.natDegree < n + r := by omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero]

/-- Branch B Order-3 shifted jet factorization:
for every `B_cap J_cap : N` with `J_cap <= B_cap`, every `(i, r, j, l, q_exp)` with
`i <= B_cap - J_cap` and `r + j + l + q_exp <= J_cap`, and every degree-`<= k` decoder `f`
matching `wordL` on `S` (`T <= S.card`), the Order-3 shifted jet polynomial factors as
`(subVanishPoly nodeL S)^(B_cap - J_cap) * q` with `q.natDegree <= (n + k - 2 * T) * (B_cap - J_cap) + k * J_cap`. -/
lemma branchB_shifted5_term_factor {n k T : ℕ} {nodeL wordL : Fin n → L}
    (h_inj : Function.Injective nodeL) (B : PopovBasis k nodeL wordL)
    (hge : T ≤ rowWt k B.a)
    {S : Finset (Fin n)} (hS : T ≤ S.card) {f : L[X]} (hf : f.natDegree ≤ k)
    (hmatch : ∀ i ∈ S, f.eval (nodeL i) = wordL i)
    {B_cap J_cap i r j l q_exp : ℕ} (hi : i ≤ B_cap - J_cap)
    (hrjlq : r + j + l + q_exp ≤ J_cap) :
    ∃ q : L[X],
      (B.a.1 * f + B.a.2) ^ i * (B.b.1 * f + B.b.2) ^ (B_cap - J_cap - i) *
        f ^ r * (f.derivative) ^ j * (hasse2 f) ^ l * (hasse3 f) ^ q_exp =
        (subVanishPoly nodeL S) ^ (B_cap - J_cap) * q ∧
      q.natDegree ≤ (n + k - 2 * T) * (B_cap - J_cap) + k * J_cap := by
  obtain ⟨⟨qU, hqU_eq, hqU_deg⟩, ⟨qV, hqV_eq, hqV_deg⟩⟩ :=
    B.branchB_linear_factors h_inj hge hS hf hmatch
  let q : L[X] :=
    qU ^ i * qV ^ (B_cap - J_cap - i) * f ^ r * (f.derivative) ^ j *
      (hasse2 f) ^ l * (hasse3 f) ^ q_exp
  refine ⟨q, ?_, ?_⟩
  · dsimp only [q]
    rw [hqU_eq, hqV_eq, mul_pow, mul_pow]
    have hexp : i + (B_cap - J_cap - i) = B_cap - J_cap := Nat.add_sub_of_le hi
    calc (subVanishPoly nodeL S ^ i * qU ^ i) *
          (subVanishPoly nodeL S ^ (B_cap - J_cap - i) * qV ^ (B_cap - J_cap - i)) *
          f ^ r * f.derivative ^ j * (hasse2 f) ^ l * (hasse3 f) ^ q_exp
        = (subVanishPoly nodeL S ^ i * subVanishPoly nodeL S ^ (B_cap - J_cap - i)) *
          (qU ^ i * qV ^ (B_cap - J_cap - i) * f ^ r * f.derivative ^ j *
            (hasse2 f) ^ l * (hasse3 f) ^ q_exp) := by ring
      _ = subVanishPoly nodeL S ^ (B_cap - J_cap) *
          (qU ^ i * qV ^ (B_cap - J_cap - i) * f ^ r * f.derivative ^ j *
            (hasse2 f) ^ l * (hasse3 f) ^ q_exp) := by rw [← pow_add, hexp]
  · have hder_deg : f.derivative.natDegree ≤ k :=
      (Polynomial.natDegree_derivative_le f).trans ((Nat.sub_le _ _).trans hf)
    have hh2_deg : (hasse2 f).natDegree ≤ k :=
      (hasseDeriv_natDegree_le 2 f).trans ((Nat.sub_le _ _).trans hf)
    have hh3_deg : (hasse3 f).natDegree ≤ k :=
      (hasseDeriv_natDegree_le 3 f).trans ((Nat.sub_le _ _).trans hf)
    have hp1 : (qU ^ i).natDegree ≤ i * (n + k - 2 * T) :=
      Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left i hqU_deg)
    have hp2 : (qV ^ (B_cap - J_cap - i)).natDegree ≤ (B_cap - J_cap - i) * (n + k - 2 * T) :=
      Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ hqV_deg)
    have hp3 : (f ^ r).natDegree ≤ r * k :=
      Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left r hf)
    have hp4 : (f.derivative ^ j).natDegree ≤ j * k :=
      Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left j hder_deg)
    have hp5 : ((hasse2 f) ^ l).natDegree ≤ l * k :=
      Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left l hh2_deg)
    have hp6 : ((hasse3 f) ^ q_exp).natDegree ≤ q_exp * k :=
      Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left q_exp hh3_deg)
    have hmul : q.natDegree ≤ (qU ^ i).natDegree + (qV ^ (B_cap - J_cap - i)).natDegree +
        (f ^ r).natDegree + (f.derivative ^ j).natDegree + ((hasse2 f) ^ l).natDegree +
        ((hasse3 f) ^ q_exp).natDegree := by
      dsimp only [q]
      have h1 := Polynomial.natDegree_mul_le (p := qU ^ i * qV ^ (B_cap - J_cap - i) * f ^ r *
        f.derivative ^ j * (hasse2 f) ^ l) (q := (hasse3 f) ^ q_exp)
      have h2 := Polynomial.natDegree_mul_le (p := qU ^ i * qV ^ (B_cap - J_cap - i) * f ^ r *
        f.derivative ^ j) (q := (hasse2 f) ^ l)
      have h3 := Polynomial.natDegree_mul_le (p := qU ^ i * qV ^ (B_cap - J_cap - i) * f ^ r)
        (q := f.derivative ^ j)
      have h4 := Polynomial.natDegree_mul_le (p := qU ^ i * qV ^ (B_cap - J_cap - i)) (q := f ^ r)
      have h5 := Polynomial.natDegree_mul_le (p := qU ^ i) (q := qV ^ (B_cap - J_cap - i))
      omega
    have hexp : i + (B_cap - J_cap - i) = B_cap - J_cap := Nat.add_sub_of_le hi
    calc q.natDegree
        ≤ i * (n + k - 2 * T) + (B_cap - J_cap - i) * (n + k - 2 * T) +
          r * k + j * k + l * k + q_exp * k := by omega
      _ = (i + (B_cap - J_cap - i)) * (n + k - 2 * T) + (r + j + l + q_exp) * k := by ring
      _ = (B_cap - J_cap) * (n + k - 2 * T) + (r + j + l + q_exp) * k := by rw [hexp]
      _ ≤ (B_cap - J_cap) * (n + k - 2 * T) + J_cap * k :=
          Nat.add_le_add_left (Nat.mul_le_mul_right k hrjlq) _
      _ = (n + k - 2 * T) * (B_cap - J_cap) + k * J_cap := by ring

/-- Finite index set of `(i, r, j, l, q)` tuples for the Order-3 shifted 5-cap basis:
`i <= B - J`, `r + j + l + q <= J`, `j + 2 * l + 3 * q <= J`. -/
def shiftedIndex5 (B J : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (Finset.range (B - J + 1) ×ˢ Finset.range (J + 1) ×ˢ Finset.range (J + 1) ×ˢ
    Finset.range (J + 1) ×ˢ Finset.range (J + 1)).filter fun idx =>
      idx.2.1 + idx.2.2.1 + idx.2.2.2.1 + idx.2.2.2.2 ≤ J ∧
      idx.2.2.1 + 2 * idx.2.2.2.1 + 3 * idx.2.2.2.2 ≤ J

lemma mem_shiftedIndex5 {B J : ℕ} {idx : ℕ × ℕ × ℕ × ℕ × ℕ} :
    idx ∈ shiftedIndex5 B J ↔
      idx.1 ≤ B - J ∧
      idx.2.1 + idx.2.2.1 + idx.2.2.2.1 + idx.2.2.2.2 ≤ J ∧
      idx.2.2.1 + 2 * idx.2.2.2.1 + 3 * idx.2.2.2.2 ≤ J := by
  unfold shiftedIndex5
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

/-- Linear form `r_0(X) * Y + r_1(X)` in `Poly5s`. -/
def linFormY5 (r : L[X] × L[X]) : Poly5s :=
  MvPolynomial.C (algebraMap L[X] BaseField r.1) * MvPolynomial.X 0 +
  MvPolynomial.C (algebraMap L[X] BaseField r.2)

/-- Order-3 shifted generator `(a_0 Y + a_1)^i * (b_0 Y + b_1)^(B - J - i) * Y^r * Z^j * E^l * W^q`
in `Poly5s`. -/
def shiftedGen5 (a b : L[X] × L[X]) (B J : ℕ) (idx : ℕ × ℕ × ℕ × ℕ × ℕ) : Poly5s :=
  linFormY5 a ^ idx.1 * linFormY5 b ^ (B - J - idx.1) *
    (MvPolynomial.X 0) ^ idx.2.1 * (MvPolynomial.X 1) ^ idx.2.2.1 *
    (MvPolynomial.X 2) ^ idx.2.2.2.1 * (MvPolynomial.X 3) ^ idx.2.2.2.2

private lemma shiftedGen5_aeval_jet (a b : L[X] × L[X]) (B J : ℕ) (idx : ℕ × ℕ × ℕ × ℕ × ℕ)
    (f : L[X]) (z : BaseField) :
    let ι := algebraMap L[X] BaseField
    MvPolynomial.aeval ![ι f, ι f.derivative, ι (hasse2 f), ι (hasse3 f), z]
      (shiftedGen5 a b B J idx) =
      ι ((a.1 * f + a.2) ^ idx.1 * (b.1 * f + b.2) ^ (B - J - idx.1) *
        f ^ idx.2.1 * f.derivative ^ idx.2.2.1 *
        (hasse2 f) ^ idx.2.2.2.1 * (hasse3 f) ^ idx.2.2.2.2) := by
  dsimp only [shiftedGen5, linFormY5]
  simp only [map_mul, map_pow, map_add, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Algebra.algebraMap_self, RingHom.id_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  rfl

private lemma linFormY5_support_subset (r : L[X] × L[X]) :
    ∀ m ∈ (linFormY5 r).support, m 0 ≤ 1 ∧ m 1 = 0 ∧ m 2 = 0 ∧ m 3 = 0 ∧ m 4 = 0 := by
  intro m hm
  unfold linFormY5 at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
  · rw [MvPolynomial.C_mul_X_eq_monomial] at h1
    have hm_eq : m = Finsupp.single (0 : Fin 5) 1 :=
      Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h1)
    subst hm_eq; simp
  · have hm_eq : m = 0 := by
      rw [show MvPolynomial.C (algebraMap L[X] BaseField r.2) =
            MvPolynomial.monomial (0 : Fin 5 →₀ ℕ) (algebraMap L[X] BaseField r.2) from
          (congr_fun (MvPolynomial.monomial_zero' (R := BaseField) (σ := Fin 5)) _).symm] at h2
      exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h2)
    subst hm_eq; simp

private lemma linFormY5_pow_support_subset (r : L[X] × L[X]) (n : ℕ) :
    ∀ m ∈ (linFormY5 r ^ n).support, m 0 ≤ n ∧ m 1 = 0 ∧ m 2 = 0 ∧ m 3 = 0 ∧ m 4 = 0 := by
  induction n with
  | zero =>
    intro m hm
    rw [pow_zero, show (1 : Poly5s) = MvPolynomial.monomial (0 : Fin 5 →₀ ℕ) (1 : BaseField) from
      ((congr_fun (MvPolynomial.monomial_zero' (R := BaseField) (σ := Fin 5)) 1).trans
        (map_one MvPolynomial.C)).symm] at hm
    have hm_eq : m = 0 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
    subst hm_eq; simp
  | succ n ih =>
    intro m hm
    rw [pow_succ] at hm
    obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
    obtain ⟨h10, h11, h12, h13, h14⟩ := ih m₁ hm₁
    obtain ⟨h20, h21, h22, h23, h24⟩ := linFormY5_support_subset r m₂ hm₂
    simp only [Finsupp.add_apply]; omega

private lemma shiftedGen5_support_subset (a b : L[X] × L[X]) {B J : ℕ} (hJB : J ≤ B)
    {idx : ℕ × ℕ × ℕ × ℕ × ℕ} (hidx : idx ∈ shiftedIndex5 B J) :
    ∀ m ∈ (shiftedGen5 a b B J idx).support, m ∈ Support5BJ B J 0 := by
  obtain ⟨hi, hrjlq, hwt⟩ := mem_shiftedIndex5.mp hidx
  intro m hm
  have hYZEW : (MvPolynomial.X (0 : Fin 5) : Poly5s) ^ idx.2.1 *
      (MvPolynomial.X 1) ^ idx.2.2.1 * (MvPolynomial.X 2) ^ idx.2.2.2.1 *
      (MvPolynomial.X 3) ^ idx.2.2.2.2 =
      MvPolynomial.monomial
        (Finsupp.single 0 idx.2.1 + Finsupp.single 1 idx.2.2.1 +
          Finsupp.single 2 idx.2.2.2.1 + Finsupp.single 3 idx.2.2.2.2) (1 : BaseField) := by
    simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
  have hrew : shiftedGen5 a b B J idx =
      (linFormY5 a ^ idx.1 * linFormY5 b ^ (B - J - idx.1)) *
        MvPolynomial.monomial
          (Finsupp.single 0 idx.2.1 + Finsupp.single 1 idx.2.2.1 +
            Finsupp.single 2 idx.2.2.2.1 + Finsupp.single 3 idx.2.2.2.2) (1 : BaseField) := by
    unfold shiftedGen5; rw [← hYZEW]; ring
  rw [hrew] at hm
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
  obtain ⟨ma, hma, mb, hmb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm₁)
  obtain ⟨ha0, ha1, ha2, ha3, ha4⟩ := linFormY5_pow_support_subset a idx.1 ma hma
  obtain ⟨hb0, hb1, hb2, hb3, hb4⟩ := linFormY5_pow_support_subset b (B - J - idx.1) mb hmb
  have hm₂_eq : m₂ = Finsupp.single (0 : Fin 5) idx.2.1 + Finsupp.single (1 : Fin 5) idx.2.2.1 +
      Finsupp.single (2 : Fin 5) idx.2.2.2.1 + Finsupp.single (3 : Fin 5) idx.2.2.2.2 :=
    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm₂)
  subst hm₂_eq
  refine ⟨?_, ?_, ?_⟩ <;> simp [Finsupp.add_apply] <;> omega

private lemma X0_pow_mem_span_linFormY5 {a b : L[X] × L[X]}
    (hdet : a.1 * b.2 - a.2 * b.1 ≠ 0) {M y₁ : ℕ} (hy : y₁ ≤ M) :
    (MvPolynomial.X (0 : Fin 5) : Poly5s) ^ y₁ ∈
      Submodule.span BaseField
        ((Finset.range (M + 1)).image (fun i => linFormY5 a ^ i * linFormY5 b ^ (M - i)) : Set Poly5s) := by
  let ι := algebraMap L[X] BaseField
  let α₀ : BaseField := ι a.1
  let α₁ : BaseField := ι a.2
  let β₀ : BaseField := ι b.1
  let β₁ : BaseField := ι b.2
  let Δ : BaseField := α₀ * β₁ - α₁ * β₀
  have hΔ : Δ ≠ 0 := by
    have hEq : Δ = ι (a.1 * b.2 - a.2 * b.1) := by dsimp only [Δ, α₀, α₁, β₀, β₁]; simp
    rw [hEq]
    exact (map_ne_zero_iff ι (IsFractionRing.injective L[X] BaseField)).mpr hdet
  have hY : (MvPolynomial.X (0 : Fin 5) : Poly5s) =
      (β₁ / Δ) • linFormY5 a + (-α₁ / Δ) • linFormY5 b := by
    unfold linFormY5
    simp only [MvPolynomial.smul_eq_C_mul]
    have hc1 : (MvPolynomial.C (β₁ / Δ) * MvPolynomial.C α₀ +
        MvPolynomial.C (-α₁ / Δ) * MvPolynomial.C β₀ : Poly5s) = 1 := by
      rw [← map_mul, ← map_mul, ← map_add]
      have h1 : β₁ / Δ * α₀ + -α₁ / Δ * β₀ = 1 := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hΔ]
        dsimp only [Δ]; ring
      rw [h1, map_one]
    have hc0 : (MvPolynomial.C (β₁ / Δ) * MvPolynomial.C α₁ +
        MvPolynomial.C (-α₁ / Δ) * MvPolynomial.C β₁ : Poly5s) = 0 := by
      rw [← map_mul, ← map_mul, ← map_add]
      have h0 : β₁ / Δ * α₁ + -α₁ / Δ * β₁ = 0 := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
          show β₁ * α₁ + -α₁ * β₁ = 0 by ring, zero_div]
      rw [h0, map_zero]
    calc (MvPolynomial.X (0 : Fin 5) : Poly5s)
        = (1 : Poly5s) * MvPolynomial.X 0 + 0 := by ring
      _ = (MvPolynomial.C (β₁ / Δ) * MvPolynomial.C α₀ +
            MvPolynomial.C (-α₁ / Δ) * MvPolynomial.C β₀) * MvPolynomial.X 0 +
          (MvPolynomial.C (β₁ / Δ) * MvPolynomial.C α₁ +
            MvPolynomial.C (-α₁ / Δ) * MvPolynomial.C β₁) := by rw [hc1, hc0]
      _ = _ := by dsimp only [α₀, α₁, β₀, β₁]; ring
  have h1 : (1 : Poly5s) = (-β₀ / Δ) • linFormY5 a + (α₀ / Δ) • linFormY5 b := by
    unfold linFormY5
    simp only [MvPolynomial.smul_eq_C_mul]
    have hc1 : (MvPolynomial.C (-β₀ / Δ) * MvPolynomial.C α₀ +
        MvPolynomial.C (α₀ / Δ) * MvPolynomial.C β₀ : Poly5s) = 0 := by
      rw [← map_mul, ← map_mul, ← map_add]
      have h0 : -β₀ / Δ * α₀ + α₀ / Δ * β₀ = 0 := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
          show -β₀ * α₀ + α₀ * β₀ = 0 by ring, zero_div]
      rw [h0, map_zero]
    have hc0 : (MvPolynomial.C (-β₀ / Δ) * MvPolynomial.C α₁ +
        MvPolynomial.C (α₀ / Δ) * MvPolynomial.C β₁ : Poly5s) = 1 := by
      rw [← map_mul, ← map_mul, ← map_add]
      have h1' : -β₀ / Δ * α₁ + α₀ / Δ * β₁ = 1 := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hΔ]
        dsimp only [Δ]; ring
      rw [h1', map_one]
    calc (1 : Poly5s)
        = (0 : Poly5s) * MvPolynomial.X 0 + 1 := by ring
      _ = (MvPolynomial.C (-β₀ / Δ) * MvPolynomial.C α₀ +
            MvPolynomial.C (α₀ / Δ) * MvPolynomial.C β₀) * MvPolynomial.X 0 +
          (MvPolynomial.C (-β₀ / Δ) * MvPolynomial.C α₁ +
            MvPolynomial.C (α₀ / Δ) * MvPolynomial.C β₁) := by rw [hc1, hc0]
      _ = _ := by dsimp only [α₀, α₁, β₀, β₁]; ring
  have hprod : (MvPolynomial.X (0 : Fin 5) : Poly5s) ^ y₁ =
      ((β₁ / Δ) • linFormY5 a + (-α₁ / Δ) • linFormY5 b) ^ y₁ *
      ((-β₀ / Δ) • linFormY5 a + (α₀ / Δ) • linFormY5 b) ^ (M - y₁) := by
    rw [← hY, ← h1, one_pow, mul_one]
  rw [hprod, add_pow, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun p hp => ?_
  rw [Finset.mul_sum]
  refine Submodule.sum_mem _ fun q hq => ?_
  have hp_le : p ≤ y₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  have hq_le : q ≤ M - y₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
  have hrem : (y₁ - p) + (M - y₁ - q) = M - (p + q) := by omega
  let coeff : BaseField :=
    (β₁ / Δ) ^ p * (-α₁ / Δ) ^ (y₁ - p) * (Nat.choose y₁ p : BaseField) *
    ((-β₀ / Δ) ^ q * (α₀ / Δ) ^ (M - y₁ - q) * (Nat.choose (M - y₁) q : BaseField))
  have hterm : ((β₁ / Δ) • linFormY5 a) ^ p * ((-α₁ / Δ) • linFormY5 b) ^ (y₁ - p) *
        (Nat.choose y₁ p : Poly5s) *
      (((-β₀ / Δ) • linFormY5 a) ^ q * ((α₀ / Δ) • linFormY5 b) ^ (M - y₁ - q) *
        (Nat.choose (M - y₁) q : Poly5s)) =
      coeff • (linFormY5 a ^ (p + q) * linFormY5 b ^ (M - (p + q))) := by
    dsimp only [coeff]
    rw [show (Nat.choose y₁ p : Poly5s) = MvPolynomial.C (Nat.choose y₁ p : BaseField) from
          (map_natCast (MvPolynomial.C : BaseField →+* Poly5s) _).symm,
      show (Nat.choose (M - y₁) q : Poly5s) = MvPolynomial.C (Nat.choose (M - y₁) q : BaseField) from
          (map_natCast (MvPolynomial.C : BaseField →+* Poly5s) _).symm]
    simp only [MvPolynomial.smul_eq_C_mul, map_mul, map_pow]
    rw [← hrem, pow_add, pow_add]; ring
  rw [hterm]
  refine Submodule.smul_mem _ coeff (Submodule.subset_span ?_)
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨p + q, Finset.mem_range.mpr (by omega), rfl⟩)

/-- **Exact Five-Cap `BaseField`-Submodule Equality:**
whenever `a.1 * b.2 - a.2 * b.1 != 0` and `J <= B`, the Order-3 shifted generators span the
exact same `BaseField`-submodule of `Poly5s` as `{ monomial m 1 | m in Support5BJ B J 0 }`. -/
theorem shiftedGen5_span_eq_support5BJ_span {a b : L[X] × L[X]}
    (hdet : a.1 * b.2 - a.2 * b.1 ≠ 0) {B J : ℕ} (hJB : J ≤ B) :
    Submodule.span BaseField
      (((shiftedIndex5 B J).image (shiftedGen5 a b B J) : Finset Poly5s) : Set Poly5s) =
    Submodule.span BaseField
      ((fun m => MvPolynomial.monomial m (1 : BaseField)) '' Support5BJ B J 0) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro p hp
    obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    rw [MvPolynomial.as_sum (p := shiftedGen5 a b B J idx)]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hmem : m ∈ Support5BJ B J 0 := shiftedGen5_support_subset a b hJB hidx m hm
    have hsmul : MvPolynomial.monomial m ((shiftedGen5 a b B J idx).coeff m) =
        ((shiftedGen5 a b B J idx).coeff m) • MvPolynomial.monomial m (1 : BaseField) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, hmem, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨m, hm, rfl⟩
    have hm4 : m 4 = 0 := Nat.eq_zero_of_le_zero hm.1
    have hmB : m 0 + m 1 + m 2 + m 3 ≤ B := hm.2.1
    have hmJ : m 1 + 2 * m 2 + 3 * m 3 ≤ J := hm.2.2
    let y₁ : ℕ := min (m 0) (B - J)
    let r : ℕ := m 0 - y₁
    have hy₁_le : y₁ ≤ B - J := min_le_right _ _
    have hy₁_add_r : y₁ + r = m 0 := Nat.add_sub_of_le (min_le_left _ _)
    have hrjlq : r + m 1 + m 2 + m 3 ≤ J := by
      dsimp only [r, y₁]
      by_cases hcmp : m 0 ≤ B - J
      · rw [min_eq_left hcmp]; omega
      · rw [min_eq_right (le_of_not_ge hcmp)]; omega
    let tail : Poly5s :=
      (MvPolynomial.X 0) ^ r * (MvPolynomial.X 1) ^ (m 1) *
        (MvPolynomial.X 2) ^ (m 2) * (MvPolynomial.X 3) ^ (m 3)
    have hmon_eq : MvPolynomial.monomial m (1 : BaseField) =
        (MvPolynomial.X (0 : Fin 5) : Poly5s) ^ y₁ * tail := by
      have hm_decomp : m = Finsupp.single (0 : Fin 5) (m 0) + Finsupp.single (1 : Fin 5) (m 1) +
          Finsupp.single (2 : Fin 5) (m 2) + Finsupp.single (3 : Fin 5) (m 3) := by
        ext k; fin_cases k <;> simp [hm4]
      dsimp only [tail]
      conv_lhs => rw [hm_decomp, ← hy₁_add_r]
      simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
        Finsupp.single_add, add_assoc]
    dsimp only
    rw [hmon_eq]
    have hmem_y₁ := X0_pow_mem_span_linFormY5 hdet hy₁_le
    refine Submodule.span_induction
      (p := fun q _ => q * tail ∈ Submodule.span BaseField
        (((shiftedIndex5 B J).image (shiftedGen5 a b B J) : Finset Poly5s) : Set Poly5s))
      ?_ ?_ ?_ ?_ hmem_y₁
    · intro q hq
      obtain ⟨i, hi_rng, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq)
      have hi_le : i ≤ B - J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_rng)
      have hidx_mem : (i, r, m 1, m 2, m 3) ∈ shiftedIndex5 B J :=
        mem_shiftedIndex5.mpr ⟨hi_le, hrjlq, hmJ⟩
      have hgen_eq : linFormY5 a ^ i * linFormY5 b ^ (B - J - i) * tail =
          shiftedGen5 a b B J (i, r, m 1, m 2, m 3) := by
        dsimp only [tail, shiftedGen5]; ring
      rw [hgen_eq]
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hidx_mem))
    · rw [zero_mul]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy; rw [add_mul]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

private lemma one_mem_shiftedGen5_span {a b : L[X] × L[X]}
    (hdet : a.1 * b.2 - a.2 * b.1 ≠ 0) {B J : ℕ} (hJB : J ≤ B) :
    (1 : Poly5s) ∈ Submodule.span BaseField
      (((shiftedIndex5 B J).image (shiftedGen5 a b B J) : Finset Poly5s) : Set Poly5s) := by
  rw [shiftedGen5_span_eq_support5BJ_span hdet hJB]
  refine Submodule.subset_span ⟨0, zero_mem_Support5BJ B J 0, ?_⟩
  exact (congr_fun (MvPolynomial.monomial_zero' (R := BaseField) (σ := Fin 5)) 1).trans
    (map_one MvPolynomial.C)

private lemma sup_val_eq_of_span_eq5 {E Γ₀ : Type*} [Field E] [Algebra BaseField E]
    [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation E Γ₀) (hv_const : ∀ c : BaseField, c ≠ 0 → v (algebraMap BaseField E c) = 1)
    (φ : Poly5s →ₐ[BaseField] E)
    {A B : Finset Poly5s}
    (hspan : Submodule.span BaseField (A : Set Poly5s) = Submodule.span BaseField (B : Set Poly5s)) :
    A.sup (fun p => v (φ p)) = B.sup (fun p => v (φ p)) := by
  have hle : ∀ (U V : Finset Poly5s),
      Submodule.span BaseField (U : Set Poly5s) ≤ Submodule.span BaseField (V : Set Poly5s) →
      U.sup (fun p => v (φ p)) ≤ V.sup (fun p => v (φ p)) := by
    intro U V hUV
    refine Finset.sup_le fun p hp => ?_
    have hpV : p ∈ Submodule.span BaseField (V : Set Poly5s) :=
      hUV (Submodule.subset_span (Finset.mem_coe.mpr hp))
    refine Submodule.span_induction
      (p := fun q _ => v (φ q) ≤ V.sup (fun r => v (φ r))) ?_ ?_ ?_ ?_ hpV
    · intro q hq; exact Finset.le_sup (f := fun r => v (φ r)) (Finset.mem_coe.mp hq)
    · rw [map_zero, map_zero]; exact zero_le
    · intro x y _ _ hx hy; rw [map_add]; exact (v.map_add (φ x) (φ y)).trans (max_le hx hy)
    · intro c x _ hx
      rw [Algebra.smul_def, map_mul, map_mul]
      by_cases hc : c = 0
      · rw [hc, map_zero, map_zero, map_zero, zero_mul]; exact zero_le
      · rw [φ.commutes c, hv_const c hc, one_mul]; exact hx
  exact le_antisymm (hle A B hspan.le) (hle B A hspan.ge)

theorem shiftedGen5_sup_val_eq_support5BJ {E Γ₀ : Type*} [Field E] [Algebra BaseField E]
    [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation E Γ₀) (hv_const : ∀ c : BaseField, c ≠ 0 → v (algebraMap BaseField E c) = 1)
    (φ : Poly5s →ₐ[BaseField] E)
    {a b : L[X] × L[X]} (hdet : a.1 * b.2 - a.2 * b.1 ≠ 0) {B J : ℕ} (hJB : J ≤ B) :
    ((shiftedIndex5 B J).image (shiftedGen5 a b B J)).sup (fun p => v (φ p)) =
      ((Support5BJ_finite B J 0).toFinset.image
        (fun m => MvPolynomial.monomial m (1 : BaseField))).sup (fun p => v (φ p)) := by
  refine sup_val_eq_of_span_eq5 v hv_const φ ?_
  rw [shiftedGen5_span_eq_support5BJ_span hdet hJB]
  congr 1; ext p
  simp only [Finset.mem_coe, Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_image]

/-! ### 4.2 Parametric `G = 0` Regime on `CurveK5 C hC` -/

private lemma double_count_lt_seven_mul_param {ι : Type*} (T kMax : ℕ)
    (hmargin : n7065 < 7 * (T - kMax)) (hkT : kMax < T)
    (Γ_C : Finset ι) (s_of : ι → L[X])
    (hs_inj : Set.InjOn s_of Γ_C)
    (hs_deg : ∀ γ ∈ Γ_C, (s_of γ).natDegree ≤ kMax)
    (nodeL : P1.I → L) (hnode_inj : Function.Injective nodeL)
    (wordL : P1.I → L)
    (hagree : ∀ γ ∈ Γ_C,
      T ≤ (Finset.univ.filter fun i : P1.I => (s_of γ).eval (nodeL i) = wordL i).card)
    (a : ℕ) (ha_pos : 1 ≤ a)
    (hdich : ∀ i : P1.I,
      (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) = wordL i).card ≤ a ∨
      (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card ≤ a) :
    Γ_C.card < 7 * a := by
  by_contra hge; push Not at hge
  let N : ℕ := Γ_C.card
  let A : ι → Finset P1.I := fun γ =>
    Finset.univ.filter fun i : P1.I => (s_of γ).eval (nodeL i) = wordL i
  let S : P1.I → Finset ι := fun i =>
    Γ_C.filter fun γ => (s_of γ).eval (nodeL i) = wordL i
  have hdiff_ge : ∀ γ₁ ∈ Γ_C, ∀ γ₂ ∈ Γ_C, γ₁ ≠ γ₂ → T - kMax ≤ (A γ₁ \ A γ₂).card := by
    intro γ₁ hγ₁ γ₂ hγ₂ hne
    let dPoly : L[X] := s_of γ₁ - s_of γ₂
    have hd_ne : dPoly ≠ 0 := sub_ne_zero.mpr fun h => hne (hs_inj hγ₁ hγ₂ h)
    have hd_deg : dPoly.natDegree ≤ kMax :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (hs_deg γ₁ hγ₁) (hs_deg γ₂ hγ₂))
    have hinter_le : (A γ₁ ∩ A γ₂).card ≤ kMax := by
      have hroots_sub : (A γ₁ ∩ A γ₂).image nodeL ⊆ dPoly.roots.toFinset := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hi₁, hi₂⟩ := Finset.mem_inter.mp hi
        have h1 : (s_of γ₁).eval (nodeL i) = wordL i := (Finset.mem_filter.mp hi₁).2
        have h2 : (s_of γ₂).eval (nodeL i) = wordL i := (Finset.mem_filter.mp hi₂).2
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hd_ne, Polynomial.IsRoot.def,
          Polynomial.eval_sub, h1, h2, sub_self]
      calc (A γ₁ ∩ A γ₂).card
          = ((A γ₁ ∩ A γ₂).image nodeL).card := (Finset.card_image_of_injective _ hnode_inj).symm
        _ ≤ dPoly.roots.toFinset.card := Finset.card_le_card hroots_sub
        _ ≤ dPoly.roots.card := Multiset.toFinset_card_le _
        _ ≤ dPoly.natDegree := Polynomial.card_roots' dPoly
        _ ≤ kMax := hd_deg
    have hsplit : (A γ₁ \ A γ₂).card + (A γ₁ ∩ A γ₂).card = (A γ₁).card :=
      Finset.card_sdiff_add_card_inter (A γ₁) (A γ₂)
    have hA1 : T ≤ (A γ₁).card := hagree γ₁ hγ₁
    omega
  have hdouble : ∑ γ₁ ∈ Γ_C, ∑ γ₂ ∈ Γ_C.erase γ₁, (A γ₁ \ A γ₂).card =
      ∑ i : P1.I, (S i).card * (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card := by
    have hLHS : ∀ γ₁ ∈ Γ_C, ∀ γ₂ ∈ Γ_C.erase γ₁,
        (A γ₁ \ A γ₂).card = ∑ i : P1.I,
          if (s_of γ₁).eval (nodeL i) = wordL i ∧ (s_of γ₂).eval (nodeL i) ≠ wordL i then 1 else 0 := by
      intro γ₁ _ γ₂ _
      rw [← Finset.card_filter]
      exact congr_arg Finset.card (by
        ext i; simp only [A, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and])
    calc ∑ γ₁ ∈ Γ_C, ∑ γ₂ ∈ Γ_C.erase γ₁, (A γ₁ \ A γ₂).card
        = ∑ γ₁ ∈ Γ_C, ∑ γ₂ ∈ Γ_C.erase γ₁, ∑ i : P1.I,
            if (s_of γ₁).eval (nodeL i) = wordL i ∧ (s_of γ₂).eval (nodeL i) ≠ wordL i then 1 else 0 :=
          Finset.sum_congr rfl fun γ₁ hγ₁ => Finset.sum_congr rfl fun γ₂ hγ₂ => hLHS γ₁ hγ₁ γ₂ hγ₂
      _ = ∑ γ₁ ∈ Γ_C, ∑ i : P1.I, ∑ γ₂ ∈ Γ_C.erase γ₁,
            if (s_of γ₁).eval (nodeL i) = wordL i ∧ (s_of γ₂).eval (nodeL i) ≠ wordL i then 1 else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : P1.I, ∑ γ₁ ∈ Γ_C, ∑ γ₂ ∈ Γ_C.erase γ₁,
            if (s_of γ₁).eval (nodeL i) = wordL i ∧ (s_of γ₂).eval (nodeL i) ≠ wordL i then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ i : P1.I, (S i).card *
            (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hinner : ∀ γ₁ ∈ Γ_C,
              (∑ γ₂ ∈ Γ_C.erase γ₁,
                if (s_of γ₁).eval (nodeL i) = wordL i ∧ (s_of γ₂).eval (nodeL i) ≠ wordL i
                then 1 else 0) =
              if (s_of γ₁).eval (nodeL i) = wordL i then
                (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card else 0 := by
            intro γ₁ _
            split_ifs with h1
            · simp only [h1, true_and, ← Finset.card_filter]
              congr 1; ext γ₂; simp only [Finset.mem_filter, Finset.mem_erase]
              constructor
              · rintro ⟨⟨_, hmem⟩, hne⟩; exact ⟨hmem, hne⟩
              · rintro ⟨hmem, hne⟩; exact ⟨⟨fun hEq => hne (hEq ▸ h1), hmem⟩, hne⟩
            · simp only [h1, false_and, ↓reduceIte, Finset.sum_const_zero]
          rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero,
            Finset.sum_const, smul_eq_mul]
  have hlo : (T - kMax) * (N * (N - 1)) ≤
      ∑ γ₁ ∈ Γ_C, ∑ γ₂ ∈ Γ_C.erase γ₁, (A γ₁ \ A γ₂).card := by
    calc (T - kMax) * (N * (N - 1))
        = ∑ γ₁ ∈ Γ_C, ∑ _γ₂ ∈ Γ_C.erase γ₁, (T - kMax) := by
          have h1 : ∀ γ₁ ∈ Γ_C, ∑ _γ₂ ∈ Γ_C.erase γ₁, (T - kMax) = (N - 1) * (T - kMax) :=
            fun γ₁ hγ₁ => by rw [Finset.sum_const, Finset.card_erase_of_mem hγ₁, smul_eq_mul]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]; ring
      _ ≤ ∑ γ₁ ∈ Γ_C, ∑ γ₂ ∈ Γ_C.erase γ₁, (A γ₁ \ A γ₂).card :=
          Finset.sum_le_sum fun γ₁ hγ₁ => Finset.sum_le_sum fun γ₂ hγ₂ =>
            hdiff_ge γ₁ hγ₁ γ₂ (Finset.mem_erase.mp hγ₂).2 (Finset.mem_erase.mp hγ₂).1.symm
  have hhi : ∑ i : P1.I, (S i).card *
        (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card ≤
      n7065 * (a * (N - a)) := by
    have hcard_I : Fintype.card P1.I = n7065 := by
      rw [show Fintype.card P1.I = Fintype.card (Fin (2 ^ 18)) from rfl, Fintype.card_fin]
      norm_num [n7065]
    have hterm : ∀ i : P1.I,
        (S i).card * (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card ≤ a * (N - a) := by
      intro i
      let c := (S i).card
      let c' := (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card
      have hsum : c + c' = N := Finset.card_filter_add_card_filter_not _
      have hquad : ∀ x y : ℕ, x + y = N → x ≤ a → x * y ≤ a * (N - a) := fun x y hxy hxa => by
        have hy : y = N - x := by omega
        rw [hy]; zify [show x ≤ N by omega, show a ≤ N by omega]; nlinarith
      rcases hdich i with h1 | h2
      · exact hquad c c' hsum h1
      · rw [mul_comm]; exact hquad c' c (by omega) h2
    calc ∑ i : P1.I, (S i).card * (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card
        ≤ ∑ _i : P1.I, a * (N - a) := Finset.sum_le_sum fun i _ => hterm i
      _ = Fintype.card P1.I * (a * (N - a)) := by simp
      _ = n7065 * (a * (N - a)) := by rw [hcard_I]
  have hcmp : 7 * a * (N - a) ≤ N * (N - 1) := Nat.mul_le_mul hge (by omega)
  have hpos_prod : 1 ≤ a * (N - a) := by
    have : 1 ≤ N - a := by omega
    nlinarith
  have hfinal : (T - kMax) * (7 * a * (N - a)) ≤ n7065 * (a * (N - a)) :=
    (Nat.mul_le_mul_left (T - kMax) hcmp).trans (hlo.trans (hdouble.le.trans hhi))
  have hrew : (T - kMax) * (7 * a * (N - a)) = (7 * (T - kMax)) * (a * (N - a)) := by ring
  rw [hrew] at hfinal
  nlinarith

private lemma card_le_mode1_mul_deg_poleDiv5Cap_of_G_eq_zero
    {T h_cap : ℕ} {ohLo ohHi : ℤ}
    (hoh_nn : 0 ≤ ohLo)
    (hmargin : n7065 < 7 * (T - (b7065 + ohHi.toNat)))
    (hkT : b7065 + ohHi.toNat < T)
    {u del} (M : P1.ModelAt h_cap u del) {Γ : Finset K}
    (F : P1.FamilyAt T M Γ)
    (hoh_lo : ohLo ≤ M.overhead) (hoh_hi : M.overhead ≤ ohHi)
    {L0 : Cap5} {C : Ideal Poly5s}
    (hC : IsolatedCurve33J_7065 T (b7065 + M.overhead.toNat) L0 C)
    (hG0 : Divisor.deg (RatFunc L) (FiberZ L (CurveK5 C hC))
      (diffDiv (RatFunc L) (FiberZ L (CurveK5 C hC))) = 0)
    (Γ_C : Finset K) (hΓ_sub : Γ_C ⊆ Γ)
    (v_of : K → Place (RatFunc L) (FiberX L (CurveK5 C hC)))
    (hv_z : ∀ γ ∈ Γ_C,
      Place.val (RatFunc L) (FiberX L (CurveK5 C hC)) (v_of γ)
        (evalFX5 hC (MvPolynomial.X (4 : Fin 5)) -
          algebraMap (RatFunc L) (FiberX L (CurveK5 C hC))
            (RatFunc.C (algebraMap K L (M.label γ)))) < 1)
    (hv_Y : ∀ γ ∈ Γ_C,
      Place.val (RatFunc L) (FiberX L (CurveK5 C hC)) (v_of γ)
        (evalFX5 hC (MvPolynomial.X (0 : Fin 5)) -
          algebraMap (RatFunc L) (FiberX L (CurveK5 C hC))
            (algebraMap (Polynomial L) (RatFunc L) (liftPoly (F.scalar γ)))) < 1) :
    (Γ_C.card : ℚ) ≤
      (89 / 10 : ℚ) * (Divisor.deg (RatFunc L) (FiberX L (CurveK5 C hC)) (poleDiv5Cap hC) : ℚ) := by
  let Yk : FiberX L (CurveK5 C hC) := evalFX5 hC (MvPolynomial.X (0 : Fin 5))
  have hYk_ne : Yk ≠ 0 := fun h0 =>
    hC.dom_Y Polynomial.X Polynomial.X_ne_zero (by
      rw [← ker_evalFX5 hC, RingHom.mem_ker, Polynomial.aeval_X]; exact h0)
  have hY_in_S : Finsupp.single (0 : Fin 5) 1 ∈ Support5BJ L0.1 L0.2.1 0 := by
    have := hC.cap_pos; simp [Support5BJ]; omega
  have hpoleY_le : poleDivElem (RatFunc L) (FiberX L (CurveK5 C hC)) Yk ≤ poleDiv5Cap hC := fun v => by
    rw [poleDivElem_apply hYk_ne v, poleDiv5Cap, poleDivOfSet5_apply]
    have hm := (Support5BJ L0.1 L0.2.1 0).toFinite.mem_toFinset.mpr hY_in_S
    have hsup := Finset.le_sup (f := fun m' =>
      (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK5 C hC)) v
        (evalFX5 hC (MvPolynomial.monomial m' 1)))).toNat) hm
    have hX0 : MvPolynomial.monomial (Finsupp.single (0 : Fin 5) 1) (1 : BaseField) =
        MvPolynomial.X 0 := rfl
    rw [hX0] at hsup
    have hsupZ : (((max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK5 C hC)) v Yk)).toNat : ℕ) : ℤ) ≤
        _ := Int.ofNat_le.mpr hsup
    omega
  have ha_pos_z : 1 ≤ Divisor.deg (RatFunc L) (FiberX L (CurveK5 C hC)) (poleDiv5Cap hC) :=
    one_le_deg_poleDiv5Cap hC
  let a : ℕ := (Divisor.deg (RatFunc L) (FiberX L (CurveK5 C hC)) (poleDiv5Cap hC)).toNat
  have ha_cast : (a : ℤ) = Divisor.deg (RatFunc L) (FiberX L (CurveK5 C hC)) (poleDiv5Cap hC) :=
    Int.toNat_of_nonneg (by omega)
  have ha_pos : 1 ≤ a := by omega
  have hdegY_le_a : Divisor.deg (RatFunc L) (FiberX L (CurveK5 C hC))
      (poleDivElem (RatFunc L) (FiberX L (CurveK5 C hC)) Yk) ≤ (a : ℤ) := by
    rw [ha_cast]; exact Divisor.deg_mono _ _ hpoleY_le
  let z_of : K → L := fun γ => algebraMap K L (M.label γ)
  have hz_inj : Set.InjOn z_of Γ_C := fun γ₁ _ γ₂ _ h => by
    have hlbl : M.label γ₁ = M.label γ₂ := (algebraMap K L).injective h
    unfold P1.ModelAt.label at hlbl
    exact sub_left_inj.mp hlbl
  let s_of : K → L[X] := fun γ => liftPoly (F.scalar γ)
  have hs_inj : Set.InjOn s_of Γ_C := fun γ₁ hγ₁ γ₂ hγ₂ h =>
    F.distinct (hΓ_sub hγ₁) (hΓ_sub hγ₂)
      (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective h)
  have hs_deg : ∀ γ ∈ Γ_C, (s_of γ).natDegree ≤ b7065 + ohHi.toNat := fun γ hγ => by
    dsimp only [s_of, liftPoly]
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective]
    rcases (F.mark γ (hΓ_sub hγ)).scalar_degree with h0 | hle
    · rw [h0, Polynomial.natDegree_zero]; omega
    · change ((F.scalar γ).natDegree : ℤ) ≤ (131072 : ℤ) - 1 + M.overhead at hle
      change (F.scalar γ).natDegree ≤ 131071 + ohHi.toNat
      omega
  let nodeL : P1.I → L := fun i => algebraMap K L (P1.node i)
  have hnode_inj : Function.Injective nodeL :=
    (algebraMap K L).injective.comp P1.node.injective
  let wordL : P1.I → L := fun i => algebraMap K L (M.word i)
  have hagree : ∀ γ ∈ Γ_C,
      T ≤ (Finset.univ.filter fun i : P1.I => (s_of γ).eval (nodeL i) = wordL i).card := by
    intro γ hγ
    let B := (F.mark γ (hΓ_sub hγ)).bad
    have hsub : B.support ⊆
        Finset.univ.filter fun i : P1.I => (s_of γ).eval (nodeL i) = wordL i := by
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      dsimp only [s_of, liftPoly, nodeL, wordL]
      rw [Polynomial.eval_map_apply, (F.mark γ (hΓ_sub hγ)).scalar_hits i hi]
    exact le_trans B.agreement (Finset.card_le_card hsub)
  have hdich : ∀ i : P1.I,
      (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) = wordL i).card ≤ a ∨
      (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card ≤ a := by
    intro i
    have hv_z' : ∀ γ ∈ Γ_C,
        Place.val (RatFunc L) (FiberX L (CurveK5 C hC)) (v_of γ)
          (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC)) RatFunc.X -
            algebraMap (RatFunc L) (FiberX L (CurveK5 C hC)) (RatFunc.C (z_of γ))) < 1 :=
      fun γ hγ => by rw [← evalFX5_X4 hC]; exact hv_z γ hγ
    rcases zero_vert_diff_node_dichotomy (CurveK5.tame_K0 C hC) hG0 Yk hYk_ne
        Γ_C z_of hz_inj s_of v_of hv_z' hv_Y (nodeL i) (wordL i) with h1 | h2
    · left
      have : ((Γ_C.filter fun γ => (s_of γ).eval (nodeL i) = wordL i).card : ℤ) ≤ (a : ℤ) :=
        le_trans h1 hdegY_le_a
      omega
    · right
      have : ((Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card : ℤ) ≤ (a : ℤ) :=
        le_trans h2 hdegY_le_a
      omega
  have hlt : Γ_C.card < 7 * a :=
    double_count_lt_seven_mul_param T (b7065 + ohHi.toNat) hmargin hkT Γ_C s_of hs_inj hs_deg
      nodeL hnode_inj wordL hagree a ha_pos hdich
  rw [← ha_cast]
  have hq : (Γ_C.card : ℚ) ≤ 7 * (a : ℚ) := by
    have hnat : Γ_C.card ≤ 7 * a := le_of_lt hlt
    exact_mod_cast hnat
  have ha_nn : (0 : ℚ) ≤ (a : ℚ) := Nat.cast_nonneg a
  push_cast
  linarith

/-! ### 4.3 Chevalley Place Extraction, Missing Lifts, Shifted Mobile System & Core Mode 1 Wiring -/

private lemma fieldHom_injective5 {E₁ E₂ : Type*} [Field E₁] [Field E₂] (f : E₁ →+* E₂) :
    Function.Injective f := fun a b h => by
  by_contra hne
  have h1 := congr_arg f (mul_inv_cancel₀ (sub_ne_zero.mpr hne))
  rw [map_mul, map_sub, map_one, h, sub_self, zero_mul] at h1
  exact zero_ne_one h1

private lemma exists_finPlace_of_jetPoint5 {T k : ℕ} {L0 : Cap5} {C : Ideal Poly5s}
    (hC : IsolatedCurve33J_7065 T k L0 C)
    (pt : Fin 5 → BaseField)
    (hpt_vanish : ∀ f ∈ C, MvPolynomial.aeval pt f = 0)
    (zL : L) (hpt4 : pt 4 = algebraMap (Polynomial L) BaseField (Polynomial.C zL)) :
    ∃ v : IsDedekindDomain.HeightOneSpectrum (O_fin (RatFunc L) (FiberX L (CurveK5 C hC))),
      v.asIdeal.under (RatFunc L)[X] =
        Ideal.span ({Polynomial.X - Polynomial.C (RatFunc.C zL)} : Set (RatFunc L)[X]) ∧
      (∀ p : Poly5s, v.valuation (FiberX L (CurveK5 C hC)) (evalFX5 hC p) ≤ 1) ∧
      (∀ p : Poly5s, v.valuation (FiberX L (CurveK5 C hC))
        (evalFX5 hC p - algebraMap (RatFunc L) (FiberX L (CurveK5 C hC))
          (baseFieldEquivRatFunc (MvPolynomial.aeval pt p))) < 1) := by
  let ev : Poly5s →+* BaseField := (MvPolynomial.aeval pt).toRingHom
  have hev_congr : ∀ p q : Poly5s, evalFX5 hC p = evalFX5 hC q → ev p = ev q := fun p q hEq => by
    have hsub : p - q ∈ C := by
      rw [← ker_evalFX5 hC, RingHom.mem_ker, map_sub, hEq, sub_self]
    have h0 : ev (p - q) = 0 := hpt_vanish (p - q) hsub
    rw [map_sub] at h0; exact sub_eq_zero.mp h0
  let A : Subring (FiberX L (CurveK5 C hC)) := (evalFX5 hC).range
  let φ_pt : A →+* BaseField :=
    { toFun := fun x => ev x.2.choose
      map_one' := by
        have hEq : evalFX5 hC (1 : A).2.choose = evalFX5 hC 1 := by
          rw [(1 : A).2.choose_spec, map_one]; rfl
        rw [hev_congr _ 1 hEq, map_one]
      map_mul' := fun x y => by
        have hEq : evalFX5 hC (x * y).2.choose = evalFX5 hC (x.2.choose * y.2.choose) := by
          rw [(x * y).2.choose_spec, map_mul, x.2.choose_spec, y.2.choose_spec]; rfl
        rw [hev_congr _ _ hEq, map_mul]
      map_zero' := by
        have hEq : evalFX5 hC (0 : A).2.choose = evalFX5 hC 0 := by
          rw [(0 : A).2.choose_spec, map_zero]; rfl
        rw [hev_congr _ 0 hEq, map_zero]
      map_add' := fun x y => by
        have hEq : evalFX5 hC (x + y).2.choose = evalFX5 hC (x.2.choose + y.2.choose) := by
          rw [(x + y).2.choose_spec, map_add, x.2.choose_spec, y.2.choose_spec]; rfl
        rw [hev_congr _ _ hEq, map_add] }
  have hφ_eval : ∀ p : Poly5s, φ_pt ⟨evalFX5 hC p, ⟨p, rfl⟩⟩ = ev p := fun p =>
    hev_congr _ p (⟨p, rfl⟩ : ∃ q, evalFX5 hC q = evalFX5 hC p).choose_spec
  let I : Ideal A := RingHom.ker φ_pt
  have hI_ne_top : I ≠ ⊤ := fun htop => by
    have h1 : (1 : A) ∈ I := by rw [htop]; trivial
    rw [RingHom.mem_ker, map_one] at h1; exact one_ne_zero h1
  obtain ⟨V, hA_le_V, hI_nonunits⟩ :=
    Ideal.image_subset_nonunits_valuationSubring (K := FiberX L (CurveK5 C hC)) I hI_ne_top
  have hPoly5_V : ∀ p : Poly5s, evalFX5 hC p ∈ V := fun p => hA_le_V ⟨p, rfl⟩
  have hRF_V : ∀ r : RatFunc L, algebraMap (RatFunc L) (FiberX L (CurveK5 C hC)) r ∈ V :=
    fun r => by
      have hEq : algebraMap (RatFunc L) (FiberX L (CurveK5 C hC)) r =
          evalFX5 hC (MvPolynomial.C (baseFieldEquivRatFunc.symm r)) := by
        rw [evalFX5_C, AlgEquiv.apply_symm_apply]
      rw [hEq]; exact hPoly5_V _
  have hsub_nonunits : ∀ p : Poly5s,
      evalFX5 hC p - algebraMap (RatFunc L) (FiberX L (CurveK5 C hC))
          (baseFieldEquivRatFunc (MvPolynomial.aeval pt p)) ∈ V.nonunits := fun p => by
    let q : Poly5s := p - MvPolynomial.C (MvPolynomial.aeval pt p)
    have hq_eq : evalFX5 hC q =
        evalFX5 hC p - algebraMap (RatFunc L) (FiberX L (CurveK5 C hC))
          (baseFieldEquivRatFunc (MvPolynomial.aeval pt p)) := by
      dsimp only [q]; rw [map_sub, evalFX5_C]
    rw [← hq_eq]
    refine hI_nonunits ⟨⟨evalFX5 hC q, ⟨q, rfl⟩⟩, ?_, rfl⟩
    show φ_pt ⟨evalFX5 hC q, ⟨q, rfl⟩⟩ = 0
    rw [hφ_eval q]
    change MvPolynomial.aeval pt (p - MvPolynomial.C (MvPolynomial.aeval pt p)) = 0
    rw [map_sub, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  have hbase_zL : baseFieldEquivRatFunc (pt 4) = RatFunc.C zL := by
    rw [hpt4, baseFieldEquivRatFunc_algebraMap]; rfl
  have hz_nonunits :
      algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC)) RatFunc.X -
      algebraMap (RatFunc L) (FiberX L (CurveK5 C hC)) (RatFunc.C zL) ∈ V.nonunits := by
    have h := hsub_nonunits (MvPolynomial.X (4 : Fin 5))
    rwa [evalFX5_X4 hC, MvPolynomial.aeval_X, hbase_zL] at h
  have hz_diff_ne :
      algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC)) (RatFunc.X : RatFunc (RatFunc L)) -
      algebraMap (RatFunc L) (FiberX L (CurveK5 C hC)) (RatFunc.C zL) ≠ 0 := by
    have hrew :
        algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC)) (RatFunc.X : RatFunc (RatFunc L)) -
        algebraMap (RatFunc L) (FiberX L (CurveK5 C hC)) (RatFunc.C zL) =
        algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC))
          (RatFunc.X - RatFunc.C (RatFunc.C zL)) := by
      rw [map_sub]; congr 1
    rw [hrew]
    refine (map_ne_zero_iff _
      (fieldHom_injective5 (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC))))).mpr ?_
    rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (RatFunc L)[X] (RatFunc (RatFunc L)))).mpr
      (Polynomial.X_sub_C_ne_zero (RatFunc.C zL))
  have hV_ne_top : V ≠ ⊤ := fun htop => by
    have hlt1 : V.valuation (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC)) RatFunc.X -
        algebraMap (RatFunc L) (FiberX L (CurveK5 C hC)) (RatFunc.C zL)) < 1 := hz_nonunits
    have hinvV : (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC)) RatFunc.X -
        algebraMap (RatFunc L) (FiberX L (CurveK5 C hC)) (RatFunc.C zL))⁻¹ ∈ V := by
      rw [htop]; trivial
    have hinv_le1 : V.valuation
        (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC)) RatFunc.X -
          algebraMap (RatFunc L) (FiberX L (CurveK5 C hC)) (RatFunc.C zL))⁻¹ ≤ 1 :=
      V.valuation_le_one ⟨_, hinvV⟩
    have hmul := mul_le_mul' (le_refl (V.valuation
      (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC)) RatFunc.X -
        algebraMap (RatFunc L) (FiberX L (CurveK5 C hC)) (RatFunc.C zL)))) hinv_le1
    rw [← map_mul, mul_inv_cancel₀ hz_diff_ne, map_one, mul_one] at hmul
    exact not_le_of_gt hlt1 hmul
  obtain ⟨P, hP_eq, _⟩ :=
    SurfaceInter7000.exists_unique_place_of_valuationSubring (C := RatFunc L)
      (L := FiberX L (CurveK5 C hC)) V hRF_V hV_ne_top
  cases hP_case : P with
  | inr w =>
    exfalso
    have hz_in_V :
        algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC))
          (RatFunc.X : RatFunc (RatFunc L)) ∈ V := by
      rw [← evalFX5_X4 hC]; exact hPoly5_V (MvPolynomial.X 4)
    rw [← hP_eq, hP_case, Valuation.mem_valuationSubring_iff] at hz_in_V
    have hX0 :
        algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC))
          (RatFunc.X : RatFunc (RatFunc L)) ≠ 0 :=
      (map_ne_zero_iff _
        (fieldHom_injective5 (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC))))).mpr
        RatFunc.X_ne_zero
    have hp := congr_arg (fun D : Divisor (RatFunc L) (FiberX L (CurveK5 C hC)) => D (Sum.inr w))
      (poleDivElem_X (F := RatFunc L) (K := FiberX L (CurveK5 C hC)))
    rw [poleDivElem_apply hX0, poleDivX_inr] at hp
    have hram := Place.ramificationIdx_pos (RatFunc L) (FiberX L (CurveK5 C hC)) (Sum.inr w)
    change 1 ≤ w.asIdeal.ramificationIdx (InftyRing (RatFunc L)) at hram
    have hord_neg : Place.ord (RatFunc L) (FiberX L (CurveK5 C hC)) (Sum.inr w)
        (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC)) RatFunc.X) < 0 := by omega
    rw [Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L (CurveK5 C hC)) (Sum.inr w) hX0,
      ← WithZero.exp_zero, WithZero.exp_le_exp] at hz_in_V
    omega
  | inl v =>
    rw [hP_case] at hP_eq
    have hval_le_iff :
        ∀ x : FiberX L (CurveK5 C hC), v.valuation (FiberX L (CurveK5 C hC)) x ≤ 1 ↔ x ∈ V :=
      fun x => by rw [← hP_eq]; exact (Valuation.mem_valuationSubring_iff _ x).symm
    have hval_lt_of_nonunits : ∀ x : FiberX L (CurveK5 C hC),
        x ∈ V.nonunits → v.valuation (FiberX L (CurveK5 C hC)) x < 1 := fun x hx => by
      have hxV : x ∈ V := V.nonunits_subset hx
      have hle : v.valuation (FiberX L (CurveK5 C hC)) x ≤ 1 := (hval_le_iff x).mpr hxV
      refine lt_of_le_of_ne hle fun heq => ?_
      have hx0 : x ≠ 0 := fun h0 => by rw [h0, map_zero] at heq; exact zero_ne_one heq
      have hinvV : x⁻¹ ∈ V := (hval_le_iff x⁻¹).mp (by rw [map_inv₀, heq, inv_one])
      have hlt1 : V.valuation x < 1 := hx
      have hinv_le1 : V.valuation x⁻¹ ≤ 1 := V.valuation_le_one ⟨x⁻¹, hinvV⟩
      have hmul := mul_le_mul' (le_refl (V.valuation x)) hinv_le1
      rw [← map_mul, mul_inv_cancel₀ hx0, map_one, mul_one] at hmul
      exact not_le_of_gt hlt1 hmul
    have hunder : v.asIdeal.under (RatFunc L)[X] =
        Ideal.span ({Polynomial.X - Polynomial.C (RatFunc.C zL)} : Set (RatFunc L)[X]) := by
      have hirr : Irreducible (Polynomial.X - Polynomial.C (RatFunc.C zL) : (RatFunc L)[X]) :=
        Polynomial.irreducible_X_sub_C (RatFunc.C zL)
      have hmax : (Ideal.span ({Polynomial.X - Polynomial.C (RatFunc.C zL)} :
          Set (RatFunc L)[X])).IsMaximal :=
        PrincipalIdealRing.isMaximal_of_irreducible hirr
      have hmem : Polynomial.X - Polynomial.C (RatFunc.C zL) ∈ v.asIdeal.under (RatFunc L)[X] := by
        rw [Ideal.mem_comap, ← v.intValuation_lt_one_iff_mem,
          ← IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap
            (K := FiberX L (CurveK5 C hC))]
        change v.valuation (FiberX L (CurveK5 C hC))
          (algebraMap (O_fin (RatFunc L) (FiberX L (CurveK5 C hC))) (FiberX L (CurveK5 C hC))
            (algebraMap (RatFunc L)[X] (O_fin (RatFunc L) (FiberX L (CurveK5 C hC)))
              (Polynomial.X - Polynomial.C (RatFunc.C zL)))) < 1
        rw [← IsScalarTower.algebraMap_apply (RatFunc L)[X]
          (O_fin (RatFunc L) (FiberX L (CurveK5 C hC))) (FiberX L (CurveK5 C hC)), map_sub]
        have hXeq : algebraMap (RatFunc L)[X] (FiberX L (CurveK5 C hC)) Polynomial.X =
            algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC)) RatFunc.X := by
          rw [IsScalarTower.algebraMap_apply (RatFunc L)[X] (RatFunc (RatFunc L))
            (FiberX L (CurveK5 C hC))]
          rfl
        have hCeq :
            algebraMap (RatFunc L)[X] (FiberX L (CurveK5 C hC)) (Polynomial.C (RatFunc.C zL)) =
            algebraMap (RatFunc L) (FiberX L (CurveK5 C hC)) (RatFunc.C zL) :=
          (IsScalarTower.algebraMap_apply (RatFunc L) (RatFunc L)[X]
            (FiberX L (CurveK5 C hC)) (RatFunc.C zL)).symm
        rw [hXeq, hCeq]
        exact hval_lt_of_nonunits _ hz_nonunits
      have hle : Ideal.span ({Polynomial.X - Polynomial.C (RatFunc.C zL)} : Set (RatFunc L)[X]) ≤
          v.asIdeal.under (RatFunc L)[X] := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
      have hne_top : v.asIdeal.under (RatFunc L)[X] ≠ ⊤ := fun htop =>
        v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem v.asIdeal
          (show (1 : O_fin (RatFunc L) (FiberX L (CurveK5 C hC))) ∈ v.asIdeal from by
            have h1 : (1 : (RatFunc L)[X]) ∈ v.asIdeal.under (RatFunc L)[X] := by
              rw [htop]; trivial
            simpa using h1) isUnit_one)
      exact (hmax.eq_of_le hne_top hle).symm
    exact ⟨v, hunder, fun p => (hval_le_iff _).mpr (hPoly5_V p),
      fun p => hval_lt_of_nonunits _ (hsub_nonunits p)⟩

private lemma toFX_aeval_Xk5 {K' : Type*} [Field K'] [Algebra L K']
    [Algebra (K0Field L) K'] [IsScalarTower L (K0Field L) K'] (p : Polynomial L) :
    toFX L K' (Polynomial.aeval (R := L) (Xk L K') p) =
      algebraMap (RatFunc L) (FiberX L K') (algebraMap (Polynomial L) (RatFunc L) p) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, map_mul, map_pow, map_mul, map_pow, map_mul, map_pow,
      RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    congr 1
    · rw [IsScalarTower.algebraMap_apply L (K0Field L) K']; rfl

private lemma residue_eq_aeval_of_place_val_lt5 {K' : Type*} [Field K'] [Algebra L K']
    [Algebra (K0Field L) K'] [IsScalarTower L (K0Field L) K']
    [FiniteDimensional (K0Field L) K'] [Algebra.IsSeparable (K0Field L) K']
    (S : SmoothProjSurface L K') (hnoX : NoBasePt S (Xk L K'))
    (D : { D : S.toProjModel.PrimeDiv // IsHorizX S D })
    (x : K') (p : Polynomial L)
    (hx_le : Place.val (RatFunc L) (FiberX L K') (horizPrimeDivEquivPlace S hnoX D) (toFX L K' x) ≤ 1)
    (hlt : Place.val (RatFunc L) (FiberX L K') (horizPrimeDivEquivPlace S hnoX D)
      (toFX L K' x - algebraMap (RatFunc L) (FiberX L K') (algebraMap L[X] (RatFunc L) p)) < 1) :
    ∃ (hxD : x ∈ D.1.1) (hXD : Xk L K' ∈ D.1.1),
      IsLocalRing.residue D.1.1 ⟨x, hxD⟩ =
        Polynomial.aeval (IsLocalRing.residue D.1.1 ⟨Xk L K', hXD⟩) p := by
  have hxD : x ∈ D.1.1 := by
    have hsub := horizPrimeDivEquivPlace_subring S hnoX D
    have hm : x ∈ dvrValuationSubring D.1.1 := by rw [hsub]; exact hx_le
    exact hm
  have hXD : Xk L K' ∈ D.1.1 := by
    have h := D.2 (RatFunc.X : RatFunc L); rwa [baseHomX_X] at h
  refine ⟨hxD, hXD, ?_⟩
  let aX : D.1.1 := ⟨Xk L K', hXD⟩
  have haeval_val : (Polynomial.aeval (R := L) aX p).1 = Polynomial.aeval (R := L) (Xk L K') p :=
    (Polynomial.aeval_algHom_apply D.1.1.val aX p).symm
  have hdiff_in_D : x - Polynomial.aeval (R := L) (Xk L K') p ∈ D.1.1 := by
    rw [← haeval_val]; exact D.1.1.sub_mem hxD (Polynomial.aeval aX p).2
  have hdiff_max :
      (⟨x, hxD⟩ - Polynomial.aeval (R := L) aX p : D.1.1) ∈ IsLocalRing.maximalIdeal D.1.1 := by
    by_cases h0 : x - Polynomial.aeval (R := L) (Xk L K') p = 0
    · have hsub0 : (⟨x, hxD⟩ - Polynomial.aeval (R := L) aX p : D.1.1) = 0 :=
        Subtype.ext (by change x - (Polynomial.aeval (R := L) aX p).1 = 0; rw [haeval_val]; exact h0)
      rw [hsub0]; exact (IsLocalRing.maximalIdeal D.1.1).zero_mem
    · have hord_pos : 0 < S.ordVal D.1 (x - Polynomial.aeval (R := L) (Xk L K') p) := by
        rw [horizPrimeDivEquivPlace_ord S hnoX D]
        have hfx0 : toFX L K' (x - Polynomial.aeval (R := L) (Xk L K') p) ≠ 0 :=
          (map_ne_zero_iff (toFX L K') (toFX L K').injective).mpr h0
        have hlt' : Place.val (RatFunc L) (FiberX L K') (horizPrimeDivEquivPlace S hnoX D)
            (toFX L K' (x - Polynomial.aeval (R := L) (Xk L K') p)) < 1 := by
          rw [map_sub, toFX_aeval_Xk5]; exact hlt
        rw [Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L K') _ hfx0,
          ← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt'
        omega
      have hmem_m := ((dvrOrd_pos_iff D.1.1 h0).mp hord_pos).2
      have hEq_sub : (⟨x, hxD⟩ - Polynomial.aeval (R := L) aX p : D.1.1) =
          ⟨x - Polynomial.aeval (R := L) (Xk L K') p, hdiff_in_D⟩ :=
        Subtype.ext (by change x - (Polynomial.aeval (R := L) aX p).1 = _; rw [haeval_val])
      rwa [hEq_sub]
  rw [← sub_eq_zero]
  have hres_aeval : ∀ q : Polynomial L,
      Polynomial.aeval (IsLocalRing.residue D.1.1 aX) q =
        IsLocalRing.residue D.1.1 (Polynomial.aeval (R := L) aX q) := fun q => by
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
        Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_X,
        map_mul, map_pow]
      rfl
  rw [hres_aeval p, ← map_sub]
  exact (IsLocalRing.residue_eq_zero_iff _).mpr hdiff_max

private lemma residue_aeval_ne_zero_of_ne_zero5 {K' : Type*} [Field K'] [Algebra L K']
    [Algebra (K0Field L) K'] [IsScalarTower L (K0Field L) K']
    [FiniteDimensional (K0Field L) K'] [Algebra.IsSeparable (K0Field L) K']
    (S : SmoothProjSurface L K')
    (D : { D : S.toProjModel.PrimeDiv // IsHorizX S D })
    (p : Polynomial L) (hp : p ≠ 0) (hXD : Xk L K' ∈ D.1.1) :
    Polynomial.aeval (IsLocalRing.residue D.1.1 ⟨Xk L K', hXD⟩) p ≠ 0 := by
  let r : RatFunc L := algebraMap L[X] (RatFunc L) p
  have hr0 : r ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective L[X] (RatFunc L))).mpr hp
  have hmem_r : baseHomX L K' r ∈ D.1.1 := D.2 r
  have hmem_rinv : baseHomX L K' r⁻¹ ∈ D.1.1 := D.2 r⁻¹
  have hprod : (⟨baseHomX L K' r, hmem_r⟩ : D.1.1) * ⟨baseHomX L K' r⁻¹, hmem_rinv⟩ = 1 := by
    apply Subtype.ext
    change baseHomX L K' r * baseHomX L K' r⁻¹ = 1
    rw [← map_mul, mul_inv_cancel₀ hr0, map_one]
  have hres_ne : IsLocalRing.residue D.1.1 ⟨baseHomX L K' r, hmem_r⟩ ≠ 0 := fun h0 => by
    have h1 := congr_arg (IsLocalRing.residue D.1.1) hprod
    rw [map_mul, map_one, h0, zero_mul] at h1
    exact zero_ne_one h1
  let aX : D.1.1 := ⟨Xk L K', hXD⟩
  have hres_aeval : ∀ q : Polynomial L,
      Polynomial.aeval (IsLocalRing.residue D.1.1 aX) q =
        IsLocalRing.residue D.1.1 (Polynomial.aeval (R := L) aX q) := fun q => by
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
        Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_X,
        map_mul, map_pow]
      rfl
  have haeval_eq : Polynomial.aeval (R := L) aX p = ⟨baseHomX L K' r, hmem_r⟩ := by
    apply Subtype.ext
    change D.1.1.val (Polynomial.aeval (R := L) aX p) = baseHomX L K' (algebraMap L[X] (RatFunc L) p)
    rw [← Polynomial.aeval_algHom_apply D.1.1.val aX p, baseHomX_poly]
    rfl
  rw [hres_aeval p, haeval_eq]
  exact hres_ne

private def mobile5CapFinset {T k : ℕ} {L0 : Cap5} {C : Ideal Poly5s}
    (hC : IsolatedCurve33J_7065 T k L0 C) : Finset (CurveK5 C hC) :=
  (((Support5BJ_finite L0.1 L0.2.1 0).toFinset).image
    fun m => CurveK5.fromPoly5s C hC (MvPolynomial.monomial m (1 : BaseField))).filter (· ≠ 0)

private lemma exists_exp_of_mem_mobile5CapFinset {T k : ℕ} {L0 : Cap5} {C : Ideal Poly5s}
    (hC : IsolatedCurve33J_7065 T k L0 C) {x : CurveK5 C hC} (hx : x ∈ mobile5CapFinset hC) :
    ∃ e ∈ Support5BJ L0.1 L0.2.1 0,
      x = CurveK5.fromPoly5s C hC (MvPolynomial.monomial e (1 : BaseField)) := by
  obtain ⟨e, he, hEq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).1
  exact ⟨e, (Support5BJ_finite L0.1 L0.2.1 0).mem_toFinset.mp he, hEq.symm⟩

private lemma mobile5Cap_spans_FX {T k : ℕ} {L0 : Cap5} {C : Ideal Poly5s}
    (hC : IsolatedCurve33J_7065 T k L0 C) :
    Submodule.span (RatFunc (RatFunc L))
      (((mobile5CapFinset hC).image (toFX L (CurveK5 C hC)) : Finset (FiberX L (CurveK5 C hC))) :
        Set (FiberX L (CurveK5 C hC))) = ⊤ := by
  rw [eq_top_iff, ← support5BJ4_spans_curveK5 hC]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨m, hm, rfl⟩
  dsimp only
  by_cases hm0 : CurveK5.fromPoly5s C hC (MvPolynomial.monomial (embed4 m) (1 : BaseField)) = 0
  · rw [hm0, map_zero]; exact Submodule.zero_mem _
  · refine Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ?_))
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨embed4 m, ?_, rfl⟩, hm0⟩
    refine (Support5BJ_finite L0.1 L0.2.1 0).mem_toFinset.mpr ?_
    simpa [Support5BJ, Support5BJ4, embed4] using hm

private lemma eval_shift_selected5 (keepZ keepE keepW : Bool) {h A : ℕ} {u del}
    (M : P1.ModelAt h u del) {Γ : Finset K} (F : P1.FamilyAt A M Γ) (γ : K)
    (a b : L[X] × L[X]) (B J : ℕ) (idx : ℕ × ℕ × ℕ × ℕ × ℕ)
    (hz : keepZ = true ∨ idx.2.2.1 = 0)
    (he : keepE = true ∨ idx.2.2.2.1 = 0)
    (hw : keepW = true ∨ idx.2.2.2.2 = 0) :
    MvPolynomial.aeval (filteredJet5 keepZ keepE keepW M F γ) (shiftedGen5 a b B J idx) =
      MvPolynomial.aeval (jetPoint5 M F γ) (shiftedGen5 a b B J idx) := by
  rcases hz with rfl | hj <;> rcases he with rfl | hl <;> rcases hw with rfl | hq <;>
    simp only [shiftedGen5, *, pow_zero, linFormY5, map_mul, map_pow, map_add,
      MvPolynomial.aeval_X, MvPolynomial.aeval_C, map_one] <;> rfl

private lemma mobile5Cap_missing_lifts_bound (keepZ keepE keepW : Bool)
    {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K} (F : P1.FamilyAt A M Γ)
    {T k : ℕ} {L0 : Cap5} {C : Ideal Poly5s} (hC : IsolatedCurve33J_7065 T k L0 C)
    (Γ_C : Finset K)
    (v_of : K → IsDedekindDomain.HeightOneSpectrum (O_fin (RatFunc L) (FiberX L (CurveK5 C hC))))
    (hv_under : ∀ γ ∈ Γ_C, (v_of γ).asIdeal.under (RatFunc L)[X] =
      Ideal.span ({Polynomial.X - Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))} :
        Set (RatFunc L)[X]))
    (hv_le : ∀ γ ∈ Γ_C, ∀ p : Poly5s, (v_of γ).valuation (FiberX L (CurveK5 C hC)) (evalFX5 hC p) ≤ 1)
    (hv_lt : ∀ γ ∈ Γ_C, ∀ p : Poly5s, (v_of γ).valuation (FiberX L (CurveK5 C hC))
      (evalFX5 hC p - algebraMap (RatFunc L) (FiberX L (CurveK5 C hC))
        (baseFieldEquivRatFunc (MvPolynomial.aeval (filteredJet5 keepZ keepE keepW M F γ) p))) < 1) :
    let Γ_miss := Γ_C.filter fun γ =>
      Place.deg (RatFunc L) (FiberX L (CurveK5 C hC)) (Sum.inl (v_of γ)) ≠ 1
    2 * (Γ_miss.card : ℤ) +
      Divisor.deg (RatFunc L) (FiberX L (CurveK5 C hC))
        (diffDiv (RatFunc L) (FiberX L (CurveK5 C hC))) ≤
      2 * Divisor.deg (RatFunc L) (FiberX L (CurveK5 C hC)) (poleDiv5Cap hC) := by
  dsimp only
  let S_fin := mobile5CapFinset hC
  have hS_rr_FX : ((S_fin.image (toFX L (CurveK5 C hC)) : Finset (FiberX L (CurveK5 C hC))) :
      Set (FiberX L (CurveK5 C hC))) ⊆
      (rrSpace (RatFunc L) (FiberX L (CurveK5 C hC)) (poleDiv5Cap hC) :
        Set (FiberX L (CurveK5 C hC))) := by
    rintro _ hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    obtain ⟨e, he, rfl⟩ := exists_exp_of_mem_mobile5CapFinset hC hx
    exact monomial_mem_rrSpace_poleDivOfSet5 hC he
  have htame_FX : ringChar (RatFunc L) = 0 ∨
      Module.finrank (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC)) < ringChar (RatFunc L) := by
    rw [FiberX.ringChar_ratFunc L, FiberX.finrank_eq]
    exact CurveK5.tame_K0 C hC
  let Γ_miss := Γ_C.filter fun γ =>
    Place.deg (RatFunc L) (FiberX L (CurveK5 C hC)) (Sum.inl (v_of γ)) ≠ 1
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ :=
    exists_linearIndependent (RatFunc (RatFunc L))
      ((S_fin.image (toFX L (CurveK5 C hC)) : Finset (FiberX L (CurveK5 C hC))) :
        Set (FiberX L (CurveK5 C hC)))
  let b_basis : Module.Basis b (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC)) :=
    Module.Basis.mk hb_li
      (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hb_span, mobile5Cap_spans_FX hC])
  have : Finite b := Module.Finite.finite_basis b_basis
  let : Fintype b := Fintype.ofFinite b
  have hcard : Fintype.card b = Module.finrank (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC)) :=
    (Module.finrank_eq_card_basis b_basis).symm
  let e_b : Fin (Module.finrank (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC))) ≃ b :=
    (Fintype.equivFinOfCardEq hcard).symm
  let s : Fin (Module.finrank (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC))) →
      FiberX L (CurveK5 C hC) :=
    fun i => (e_b i : FiberX L (CurveK5 C hC))
  have hs_exp : ∀ i, ∃ e ∈ Support5BJ L0.1 L0.2.1 0,
      s i = evalFX5 hC (MvPolynomial.monomial e (1 : BaseField)) := fun i => by
    have hmem : s i ∈ S_fin.image (toFX L (CurveK5 C hC)) := Finset.mem_coe.mp (hb_sub (e_b i).2)
    obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp hmem
    obtain ⟨e, he, rfl⟩ := exists_exp_of_mem_mobile5CapFinset hC hx
    exact ⟨e, he, hEq.symm⟩
  let mkZ : K → RatFunc L := fun γ => RatFunc.C (algebraMap K L (M.label γ))
  have hmkZ_inj : Function.Injective mkZ := fun γ₁ γ₂ h => by
    have h1 : Polynomial.C (algebraMap K L (M.label γ₁)) =
        Polynomial.C (algebraMap K L (M.label γ₂)) :=
      IsFractionRing.injective L[X] (RatFunc L) h
    have h2 : M.label γ₁ = M.label γ₂ := (algebraMap K L).injective (Polynomial.C_injective h1)
    unfold P1.ModelAt.label at h2
    exact sub_left_inj.mp h2
  let T_miss : Finset (RatFunc L) := Γ_miss.image mkZ
  have hT_card : T_miss.card = Γ_miss.card := Finset.card_image_of_injective _ hmkZ_inj
  have hs_indep : LinearIndependent (RatFunc (RatFunc L)) s := hb_li.comp e_b e_b.injective
  have hbound := ConstFiber.missing_rational_lifts_bound_tame (RatFunc L) (FiberX L (CurveK5 C hC))
    htame_FX hs_indep (fun i => hS_rr_FX (hb_sub (e_b i).2)) T_miss (by
      intro t₀ ht₀
      obtain ⟨γ, hγm, rfl⟩ := Finset.mem_image.mp ht₀
      have hγC : γ ∈ Γ_C := (Finset.mem_filter.mp hγm).1
      have hdeg_ne1 : Place.deg (RatFunc L) (FiberX L (CurveK5 C hC)) (Sum.inl (v_of γ)) ≠ 1 :=
        (Finset.mem_filter.mp hγm).2
      refine ⟨v_of γ, hv_under γ hγC, ?_⟩
      have hΔ_nn : 0 ≤ poleDiv5Cap hC (Sum.inl (v_of γ)) := poleDivOfSet5_nonneg hC _ _
      by_cases hΔ0 : poleDiv5Cap hC (Sum.inl (v_of γ)) = 0
      · right
        refine ⟨hΔ0, ?_, fun i => ?_⟩
        · have := Place.deg_pos (RatFunc L) (FiberX L (CurveK5 C hC)) (Sum.inl (v_of γ)); omega
        · obtain ⟨e, _, hs_eq⟩ := hs_exp i
          refine ⟨baseFieldEquivRatFunc
            (MvPolynomial.aeval (filteredJet5 keepZ keepE keepW M F γ)
              (MvPolynomial.monomial e (1 : BaseField))), ?_⟩
          rw [hs_eq]; exact hv_lt γ hγC (MvPolynomial.monomial e 1)
      · left
        intro i
        obtain ⟨e, _, hs_eq⟩ := hs_exp i
        rw [hs_eq]
        exact (hv_le γ hγC (MvPolynomial.monomial e 1)).trans_lt
          (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega))
  rwa [hT_card] at hbound

private def shiftedPoly5Finset (L0 : Cap5) (a b : L[X] × L[X]) : Finset Poly5s :=
  (shiftedIndex5 L0.1 L0.2.1).image (shiftedGen5 a b L0.1 L0.2.1)

private def shiftedMobile5Finset {T k : ℕ} {L0 : Cap5} {C : Ideal Poly5s}
    (hC : IsolatedCurve33J_7065 T k L0 C) (a b : L[X] × L[X]) : Finset (CurveK5 C hC) :=
  ((shiftedPoly5Finset L0 a b).image (CurveK5.fromPoly5s C hC)).filter (· ≠ 0)

private lemma shiftedMobile5Finset_ne_zero {T k : ℕ} {L0 : Cap5} {C : Ideal Poly5s}
    (hC : IsolatedCurve33J_7065 T k L0 C) (a b : L[X] × L[X]) {x : CurveK5 C hC}
    (hx : x ∈ shiftedMobile5Finset hC a b) : x ≠ 0 :=
  (Finset.mem_filter.mp hx).2

private lemma shiftedMobile5Finset_nonempty {T k : ℕ} {L0 : Cap5} {C : Ideal Poly5s}
    (hC : IsolatedCurve33J_7065 T k L0 C) {a b : L[X] × L[X]}
    (hdet : a.1 * b.2 - a.2 * b.1 ≠ 0) :
    (shiftedMobile5Finset hC a b).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hall0 : ∀ p ∈ shiftedPoly5Finset L0 a b, CurveK5.fromPoly5s C hC p = 0 := by
    intro p hp
    by_contra hne
    have hmem : CurveK5.fromPoly5s C hC p ∈ shiftedMobile5Finset hC a b :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp, hne⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty _ hmem
  have h1_mem : (1 : Poly5s) ∈ Submodule.span BaseField (shiftedPoly5Finset L0 a b : Set Poly5s) :=
    one_mem_shiftedGen5_span hdet hC.chamber
  have h1_zero : CurveK5.fromPoly5s C hC (1 : Poly5s) = 0 := by
    refine Submodule.span_induction
      (p := fun q _ => CurveK5.fromPoly5s C hC q = 0) ?_ (map_zero _)
      (fun _ _ _ _ hx hy => by rw [map_add, hx, hy, add_zero])
      (fun c q _ hq => by rw [MvPolynomial.smul_eq_C_mul, map_mul, hq, mul_zero]) h1_mem
    intro q hq
    exact hall0 q (Finset.mem_coe.mp hq)
  rw [map_one] at h1_zero
  exact one_ne_zero h1_zero

private lemma mobileDivCurve_shifted5_eq_poleDiv5Cap {T k : ℕ} {L0 : Cap5} {C : Ideal Poly5s}
    (hC : IsolatedCurve33J_7065 T k L0 C) {a b : L[X] × L[X]}
    (hdet : a.1 * b.2 - a.2 * b.1 ≠ 0) :
    let S_fin := shiftedMobile5Finset hC a b
    let hne : (S_fin.image (toFX L (CurveK5 C hC))).Nonempty :=
      (shiftedMobile5Finset_nonempty hC hdet).image _
    mobileDivCurve (RatFunc L) (FiberX L (CurveK5 C hC))
      (S_fin.image (toFX L (CurveK5 C hC))) hne = poleDiv5Cap hC := by
  dsimp only
  let S_fin := shiftedMobile5Finset hC a b
  have hneS : S_fin.Nonempty := shiftedMobile5Finset_nonempty hC hdet
  let hne : (S_fin.image (toFX L (CurveK5 C hC))).Nonempty := hneS.image _
  let : Algebra BaseField (FiberX L (CurveK5 C hC)) :=
    ((algebraMap (RatFunc L) (FiberX L (CurveK5 C hC))).comp baseFieldEquivRatFunc.toRingHom).toAlgebra
  let φ : Poly5s →ₐ[BaseField] FiberX L (CurveK5 C hC) :=
    { toRingHom := evalFX5 hC
      commutes' := fun r => evalFX5_C hC r }
  ext v
  have hv_const : ∀ c : BaseField, c ≠ 0 →
      Place.val (RatFunc L) (FiberX L (CurveK5 C hC)) v
        (algebraMap BaseField (FiberX L (CurveK5 C hC)) c) = 1 := fun c hc => by
    change Place.val (RatFunc L) (FiberX L (CurveK5 C hC)) v
      (algebraMap (RatFunc L) (FiberX L (CurveK5 C hC)) (baseFieldEquivRatFunc c)) = 1
    exact Place.val_algebraMap_F (RatFunc L) (FiberX L (CurveK5 C hC)) v
      ((map_ne_zero_iff baseFieldEquivRatFunc baseFieldEquivRatFunc.injective).mpr hc)
  have hsup_eq := shiftedGen5_sup_val_eq_support5BJ
    (Place.val (RatFunc L) (FiberX L (CurveK5 C hC)) v) hv_const φ hdet hC.chamber
  let dL : ℤ := mobileDivCurve (RatFunc L) (FiberX L (CurveK5 C hC))
    (S_fin.image (toFX L (CurveK5 C hC))) hne v
  let dR : ℤ := poleDiv5Cap hC v
  have hLHS : (shiftedPoly5Finset L0 a b).sup
      (fun p => Place.val (RatFunc L) (FiberX L (CurveK5 C hC)) v (evalFX5 hC p)) =
      WithZero.exp dL := by
    apply le_antisymm
    · refine Finset.sup_le fun p hp => ?_
      by_cases hp0 : CurveK5.fromPoly5s C hC p = 0
      · have hev0 : evalFX5 hC p = 0 := by
          change toFX L (CurveK5 C hC) (CurveK5.fromPoly5s C hC p) = 0
          rw [hp0, map_zero]
        rw [hev0, map_zero]; exact zero_le
      · have hmem : evalFX5 hC p ∈ S_fin.image (toFX L (CurveK5 C hC)) :=
          Finset.mem_image.mpr ⟨CurveK5.fromPoly5s C hC p,
            Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp, hp0⟩, rfl⟩
        have hev_ne : evalFX5 hC p ≠ 0 :=
          (map_ne_zero_iff (toFX L (CurveK5 C hC)) (toFX L (CurveK5 C hC)).injective).mpr hp0
        rw [Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L (CurveK5 C hC)) v hev_ne,
          WithZero.exp_le_exp]
        exact Finset.le_sup' (f := fun y => -Place.ord (RatFunc L) (FiberX L (CurveK5 C hC)) v y)
          hmem
    · obtain ⟨y, hy_mem, hy_eq⟩ := Finset.exists_mem_eq_sup' hne
        (fun y => -Place.ord (RatFunc L) (FiberX L (CurveK5 C hC)) v y)
      obtain ⟨x, hx_S, rfl⟩ := Finset.mem_image.mp hy_mem
      have hx0 : x ≠ 0 := shiftedMobile5Finset_ne_zero hC a b hx_S
      obtain ⟨p, hp_poly, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx_S).1
      have hev_ne : evalFX5 hC p ≠ 0 :=
        (map_ne_zero_iff (toFX L (CurveK5 C hC)) (toFX L (CurveK5 C hC)).injective).mpr hx0
      have hdL_eq : dL = -Place.ord (RatFunc L) (FiberX L (CurveK5 C hC)) v (evalFX5 hC p) := hy_eq
      rw [hdL_eq, ← Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L (CurveK5 C hC)) v hev_ne]
      exact Finset.le_sup (f := fun q => Place.val (RatFunc L) (FiberX L (CurveK5 C hC)) v
        (evalFX5 hC q)) hp_poly
  have hRHS : ((Support5BJ_finite L0.1 L0.2.1 0).toFinset.image
      (fun m => MvPolynomial.monomial m (1 : BaseField))).sup
      (fun p => Place.val (RatFunc L) (FiberX L (CurveK5 C hC)) v (evalFX5 hC p)) =
      WithZero.exp dR := by
    apply le_antisymm
    · refine Finset.sup_le fun p hp => ?_
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hp
      exact monomial_mem_rrSpace_poleDivOfSet5 hC ((Support5BJ_finite L0.1 L0.2.1 0).mem_toFinset.mp hm) v
    · by_cases hd0 : dR = 0
      · rw [hd0, WithZero.exp_zero]
        have h0_mem : MvPolynomial.monomial (0 : Fin 5 →₀ ℕ) (1 : BaseField) ∈
            (Support5BJ_finite L0.1 L0.2.1 0).toFinset.image
              (fun m => MvPolynomial.monomial m (1 : BaseField)) :=
          Finset.mem_image.mpr ⟨0,
            (Support5BJ_finite _ _ _).mem_toFinset.mpr (zero_mem_Support5BJ _ _ _), rfl⟩
        have h1 : Place.val (RatFunc L) (FiberX L (CurveK5 C hC)) v
            (evalFX5 hC (MvPolynomial.monomial (0 : Fin 5 →₀ ℕ) (1 : BaseField))) = 1 := by
          have : evalFX5 hC (MvPolynomial.monomial (0 : Fin 5 →₀ ℕ) (1 : BaseField)) = 1 := by simp
          rw [this, map_one]
        rw [← h1]
        exact Finset.le_sup (f := fun p => Place.val (RatFunc L) (FiberX L (CurveK5 C hC)) v
          (evalFX5 hC p)) h0_mem
      · have hnn : 0 ≤ dR := poleDivOfSet5_nonneg hC _ v
        have hpos : 0 < (Support5BJ L0.1 L0.2.1 0).toFinite.toFinset.sup (fun m =>
            (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK5 C hC)) v
              (evalFX5 hC (MvPolynomial.monomial m 1)))).toNat) := by
          dsimp only [dR] at hd0 hnn; rw [poleDiv5Cap, poleDivOfSet5_apply] at hd0 hnn; omega
        have hneM : (Support5BJ L0.1 L0.2.1 0).toFinite.toFinset.Nonempty :=
          ⟨0, (Support5BJ _ _ _).toFinite.mem_toFinset.mpr (zero_mem_Support5BJ _ _ _)⟩
        obtain ⟨m, hm_fin, hmax⟩ := Finset.exists_max_image
          (Support5BJ L0.1 L0.2.1 0).toFinite.toFinset
          (fun m' => (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK5 C hC)) v
            (evalFX5 hC (MvPolynomial.monomial m' 1)))).toNat) hneM
        have hm_eq : (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK5 C hC)) v
            (evalFX5 hC (MvPolynomial.monomial m 1)))).toNat =
            (Support5BJ L0.1 L0.2.1 0).toFinite.toFinset.sup (fun m' =>
              (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK5 C hC)) v
                (evalFX5 hC (MvPolynomial.monomial m' 1)))).toNat) :=
          le_antisymm
            (Finset.le_sup (f := fun m' => (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK5 C hC)) v
              (evalFX5 hC (MvPolynomial.monomial m' 1)))).toNat) hm_fin)
            (Finset.sup_le hmax)
        have hm_ne : evalFX5 hC (MvPolynomial.monomial m (1 : BaseField)) ≠ 0 := fun h0 => by
          have hord0 : Place.ord (RatFunc L) (FiberX L (CurveK5 C hC)) v 0 = 0 := by simp [Place.ord]
          rw [h0, hord0] at hm_eq; simp at hm_eq; omega
        have hdR_eq : dR = -Place.ord (RatFunc L) (FiberX L (CurveK5 C hC)) v
            (evalFX5 hC (MvPolynomial.monomial m 1)) := by
          dsimp only [dR]; rw [poleDiv5Cap, poleDivOfSet5_apply, ← hm_eq]; omega
        have hm_set : m ∈ Support5BJ L0.1 L0.2.1 0 := (Support5BJ _ _ _).toFinite.mem_toFinset.mp hm_fin
        have hmem_img : MvPolynomial.monomial m (1 : BaseField) ∈
            (Support5BJ_finite L0.1 L0.2.1 0).toFinset.image
              (fun m' => MvPolynomial.monomial m' (1 : BaseField)) :=
          Finset.mem_image.mpr ⟨m, (Support5BJ_finite _ _ _).mem_toFinset.mpr hm_set, rfl⟩
        rw [hdR_eq, ← Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L (CurveK5 C hC)) v hm_ne]
        exact Finset.le_sup (f := fun p => Place.val (RatFunc L) (FiberX L (CurveK5 C hC)) v
          (evalFX5 hC p)) hmem_img
  have hexp_eq : WithZero.exp dL = WithZero.exp dR := by rw [← hLHS, ← hRHS]; exact hsup_eq
  exact le_antisymm (WithZero.exp_le_exp.mp hexp_eq.le) (WithZero.exp_le_exp.mp hexp_eq.ge)

private lemma shiftedMobile5_spans_FX {T k : ℕ} {L0 : Cap5} {C : Ideal Poly5s}
    (hC : IsolatedCurve33J_7065 T k L0 C) {a b : L[X] × L[X]}
    (hdet : a.1 * b.2 - a.2 * b.1 ≠ 0) :
    Submodule.span (RatFunc (RatFunc L))
      (((shiftedMobile5Finset hC a b).image (toFX L (CurveK5 C hC)) :
        Finset (FiberX L (CurveK5 C hC))) : Set (FiberX L (CurveK5 C hC))) = ⊤ := by
  rw [eq_top_iff, ← support5BJ4_spans_curveK5 hC]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨m, hm, rfl⟩
  have hm_sh : embed4 m ∈ Support5BJ L0.1 L0.2.1 0 := by
    simpa [Support5BJ, Support5BJ4, embed4] using hm
  have hmem_span : MvPolynomial.monomial (embed4 m) (1 : BaseField) ∈
      Submodule.span BaseField (shiftedPoly5Finset L0 a b : Set Poly5s) := by
    rw [shiftedPoly5Finset, shiftedGen5_span_eq_support5BJ_span hdet hC.chamber]
    exact Submodule.subset_span ⟨embed4 m, hm_sh, rfl⟩
  change evalFX5 hC (MvPolynomial.monomial (embed4 m) (1 : BaseField)) ∈ _
  refine Submodule.span_induction
    (p := fun q _ => evalFX5 hC q ∈ Submodule.span (RatFunc (RatFunc L))
      (((shiftedMobile5Finset hC a b).image (toFX L (CurveK5 C hC)) :
        Finset (FiberX L (CurveK5 C hC))) : Set (FiberX L (CurveK5 C hC))))
    ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
    (fun c q _ hq => by
      rw [MvPolynomial.smul_eq_C_mul, map_mul, evalFX5_C]
      let cRF : RatFunc (RatFunc L) := algebraMap (RatFunc L) (RatFunc (RatFunc L))
        (baseFieldEquivRatFunc c)
      have hsm : algebraMap (RatFunc L) (FiberX L (CurveK5 C hC)) (baseFieldEquivRatFunc c) *
          evalFX5 hC q = cRF • evalFX5 hC q := by
        rw [Algebra.smul_def]; congr 1
      rw [hsm]; exact Submodule.smul_mem _ cRF hq) hmem_span
  intro q hq
  by_cases hq0 : CurveK5.fromPoly5s C hC q = 0
  · change toFX L (CurveK5 C hC) (CurveK5.fromPoly5s C hC q) ∈ _
    rw [hq0, map_zero]; exact Submodule.zero_mem _
  · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨CurveK5.fromPoly5s C hC q,
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_coe.mp hq), hq0⟩, rfl⟩))

private lemma shiftedMobile5_spans_FZ {T k : ℕ} {L0 : Cap5} {C : Ideal Poly5s}
    (hC : IsolatedCurve33J_7065 T k L0 C) {a b : L[X] × L[X]}
    (hdet : a.1 * b.2 - a.2 * b.1 ≠ 0) :
    let S_fin_sw : Finset (SwapK L (CurveK5 C hC)) := shiftedMobile5Finset hC a b
    Submodule.span (RatFunc (RatFunc L))
      ((S_fin_sw.image (toFX L (SwapK L (CurveK5 C hC))) : Finset (FiberZ L (CurveK5 C hC))) :
        Set (FiberZ L (CurveK5 C hC))) = ⊤ := by
  dsimp only
  let S_fin_sw : Finset (SwapK L (CurveK5 C hC)) := shiftedMobile5Finset hC a b
  let eXZ : FiberX L (CurveK5 C hC) ≃+* FiberZ L (CurveK5 C hC) := RingEquiv.refl (CurveK5 C hC)
  rw [eq_top_iff]
  intro y _
  have hy_mem : eXZ.symm y ∈ Submodule.span (RatFunc (RatFunc L))
      (((shiftedMobile5Finset hC a b).image (toFX L (CurveK5 C hC)) :
        Finset (FiberX L (CurveK5 C hC))) : Set (FiberX L (CurveK5 C hC))) := by
    rw [shiftedMobile5_spans_FX hC hdet]; trivial
  have hmem := Submodule.span_induction
    (p := fun z _ => eXZ z ∈ Submodule.span (RatFunc (RatFunc L))
      ((S_fin_sw.image (toFX L (SwapK L (CurveK5 C hC))) : Finset (FiberZ L (CurveK5 C hC))) :
        Set (FiberZ L (CurveK5 C hC))))
    (fun z hz => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, hx, rfl⟩)))
    (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun (r : RatFunc (RatFunc L)) z _ hz => by
      let r' : RatFunc (RatFunc L) :=
        K0Field.equivRatFunc L (swapK0 L ((K0Field.equivRatFunc L).symm r))
      have hsmul : eXZ (r • z) = r' • eXZ z := by
        let zK : CurveK5 C hC := (toFX L (CurveK5 C hC)).symm z
        let r0 : K0Field L := (K0Field.equivRatFunc L).symm r
        have hr' : (K0Field.equivRatFunc L).symm r' = swapK0 L r0 := AlgEquiv.symm_apply_apply _ _
        change algebraMap (K0Field L) (CurveK5 C hC) r0 * zK =
          algebraMap (K0Field L) (CurveK5 C hC) (swapK0 L ((K0Field.equivRatFunc L).symm r')) * zK
        rw [hr', swapK0_swapK0]
      rw [hsmul]; exact Submodule.smul_mem _ r' hz) hy_mem
  rwa [eXZ.apply_symm_apply] at hmem

private lemma shiftedMobile5_Z_bound {T k : ℕ} {L0 : Cap5} {C : Ideal Poly5s}
    (hC : IsolatedCurve33J_7065 T k L0 C) {a b : L[X] × L[X]}
    (hdet : a.1 * b.2 - a.2 * b.1 ≠ 0) :
    let S_fin_sw : Finset (SwapK L (CurveK5 C hC)) := shiftedMobile5Finset hC a b
    let hneZ : (S_fin_sw.image (toFX L (SwapK L (CurveK5 C hC)))).Nonempty :=
      (shiftedMobile5Finset_nonempty hC hdet).image _
    let Δ_Z := mobileDivCurve (RatFunc L) (FiberZ L (CurveK5 C hC))
      (S_fin_sw.image (toFX L (SwapK L (CurveK5 C hC)))) hneZ
    0 ≤ Divisor.deg (RatFunc L) (FiberZ L (CurveK5 C hC)) Δ_Z ∧
    Divisor.deg (RatFunc L) (FiberZ L (CurveK5 C hC))
      (diffDiv (RatFunc L) (FiberZ L (CurveK5 C hC))) ≤
      2 * Divisor.deg (RatFunc L) (FiberZ L (CurveK5 C hC)) Δ_Z := by
  dsimp only
  let S_fin_sw : Finset (SwapK L (CurveK5 C hC)) := shiftedMobile5Finset hC a b
  have hneS : (shiftedMobile5Finset hC a b).Nonempty := shiftedMobile5Finset_nonempty hC hdet
  let S_Z : Finset (FiberZ L (CurveK5 C hC)) := S_fin_sw.image (toFX L (SwapK L (CurveK5 C hC)))
  have hneZ : S_Z.Nonempty := hneS.image _
  let Δ_Z := mobileDivCurve (RatFunc L) (FiberZ L (CurveK5 C hC)) S_Z hneZ
  obtain ⟨m₀, hm₀⟩ := hneS
  have hm₀_ne : m₀ ≠ 0 := shiftedMobile5Finset_ne_zero hC a b hm₀
  let y₀ : FiberZ L (CurveK5 C hC) := toFX L (SwapK L (CurveK5 C hC)) m₀
  have hy₀_mem : y₀ ∈ S_Z := Finset.mem_image_of_mem _ hm₀
  have hy₀_ne : y₀ ≠ 0 :=
    (map_ne_zero_iff (toFX L (SwapK L (CurveK5 C hC)))
      (toFX L (SwapK L (CurveK5 C hC))).injective).mpr hm₀_ne
  have hS_Z_ne : ∀ y ∈ S_Z, y ≠ 0 := fun y hy => by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hy
    exact (map_ne_zero_iff (toFX L (SwapK L (CurveK5 C hC)))
      (toFX L (SwapK L (CurveK5 C hC))).injective).mpr (shiftedMobile5Finset_ne_zero hC a b hm)
  let S_div : Finset (FiberZ L (CurveK5 C hC)) := S_Z.image (· / y₀)
  have h1_div : (1 : FiberZ L (CurveK5 C hC)) ∈ S_div :=
    Finset.mem_image.mpr ⟨y₀, hy₀_mem, div_self hy₀_ne⟩
  have hne_div : S_div.Nonempty := ⟨1, h1_div⟩
  let Δ_Z' := poleDivMobileCurve (RatFunc L) (FiberZ L (CurveK5 C hC)) S_div hne_div
  have hΔ_shift : Δ_Z + principalDiv (RatFunc L) (FiberZ L (CurveK5 C hC)) y₀ = Δ_Z' := by
    ext v
    dsimp only [Δ_Z, Δ_Z']
    rw [Finsupp.add_apply, mobileDivCurve_apply, principalDiv_apply _ _ hy₀_ne v,
      poleDivMobileCurve_apply]
    have hord_div : ∀ y ∈ S_Z,
        -Place.ord (RatFunc L) (FiberZ L (CurveK5 C hC)) v (y / y₀) =
          -Place.ord (RatFunc L) (FiberZ L (CurveK5 C hC)) v y +
          Place.ord (RatFunc L) (FiberZ L (CurveK5 C hC)) v y₀ := fun y hy => by
      rw [Place.ord_div (RatFunc L) (FiberZ L (CurveK5 C hC)) v (hS_Z_ne y hy) hy₀_ne]; ring
    apply le_antisymm
    · rw [← le_sub_iff_add_le]
      refine Finset.sup'_le _ _ fun y hy => ?_
      have hmem : y / y₀ ∈ S_div := Finset.mem_image_of_mem _ hy
      have hle := Finset.le_sup' (f := fun u =>
        max 0 (-Place.ord (RatFunc L) (FiberZ L (CurveK5 C hC)) v u)) hmem
      have hmax := le_max_right (0 : ℤ)
        (-Place.ord (RatFunc L) (FiberZ L (CurveK5 C hC)) v (y / y₀))
      have hd := hord_div y hy
      omega
    · refine Finset.sup'_le _ _ fun u hu => ?_
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
      rw [hord_div y hy]
      refine max_le ?_ ?_
      · have hle := Finset.le_sup' (f := fun x =>
          -Place.ord (RatFunc L) (FiberZ L (CurveK5 C hC)) v x) hy₀_mem
        omega
      · have hle := Finset.le_sup' (f := fun x =>
          -Place.ord (RatFunc L) (FiberZ L (CurveK5 C hC)) v x) hy
        omega
  have hdeg_eq : Divisor.deg (RatFunc L) (FiberZ L (CurveK5 C hC)) Δ_Z =
      Divisor.deg (RatFunc L) (FiberZ L (CurveK5 C hC)) Δ_Z' := by
    have h := congr_arg (Divisor.deg (RatFunc L) (FiberZ L (CurveK5 C hC))) hΔ_shift
    rw [Divisor.deg_add, deg_principalDiv (RatFunc L) (FiberZ L (CurveK5 C hC)) hy₀_ne,
      add_zero] at h
    exact h
  have hΔ_Z'_nn : 0 ≤ Δ_Z' := fun v => by
    dsimp only [Δ_Z']; rw [poleDivMobileCurve_apply]
    exact le_trans (le_max_left 0 _)
      (Finset.le_sup' (f := fun m =>
        max 0 (-Place.ord (RatFunc L) (FiberZ L (CurveK5 C hC)) v m)) h1_div)
  have hdeg_nn : 0 ≤ Divisor.deg (RatFunc L) (FiberZ L (CurveK5 C hC)) Δ_Z := by
    rw [hdeg_eq]
    have h := Divisor.deg_mono (RatFunc L) (FiberZ L (CurveK5 C hC)) hΔ_Z'_nn
    rwa [Divisor.deg_zero] at h
  have hS_div_rr : (S_div : Set (FiberZ L (CurveK5 C hC))) ⊆
      (rrSpace (RatFunc L) (FiberZ L (CurveK5 C hC)) Δ_Z' : Set (FiberZ L (CurveK5 C hC))) := by
    intro u hu v
    have hu_fin : u ∈ S_div := Finset.mem_coe.mp hu
    by_cases hu0 : u = 0
    · rw [hu0, map_zero]; exact bot_le
    · rw [Place.val_le_exp_iff (RatFunc L) (FiberZ L (CurveK5 C hC)) v hu0]
      dsimp only [Δ_Z']; rw [poleDivMobileCurve_apply]
      have hle := Finset.le_sup' (f := fun z =>
        max 0 (-Place.ord (RatFunc L) (FiberZ L (CurveK5 C hC)) v z)) hu_fin
      omega
  have hS_div_spans : Submodule.span (RatFunc (RatFunc L))
      (S_div : Set (FiberZ L (CurveK5 C hC))) = ⊤ := by
    rw [eq_top_iff]; intro z _
    have hzy₀ : z * y₀ ∈ Submodule.span (RatFunc (RatFunc L))
        (S_Z : Set (FiberZ L (CurveK5 C hC))) := by
      rw [shiftedMobile5_spans_FZ hC hdet]; trivial
    have hdiv_mem : (z * y₀) / y₀ ∈ Submodule.span (RatFunc (RatFunc L))
        (S_div : Set (FiberZ L (CurveK5 C hC))) := by
      refine Submodule.span_induction
        (p := fun w _ => w / y₀ ∈ Submodule.span (RatFunc (RatFunc L))
          (S_div : Set (FiberZ L (CurveK5 C hC))))
        (fun w hw => Submodule.subset_span (Finset.mem_coe.mpr
          (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hw))))
        (by rw [zero_div]; exact Submodule.zero_mem _)
        (fun _ _ _ _ ha hb => by rw [add_div]; exact Submodule.add_mem _ ha hb)
        (fun r w _ hw => by
          rw [Algebra.smul_def, mul_div_assoc, ← Algebra.smul_def]
          exact Submodule.smul_mem _ r hw) hzy₀
    rwa [mul_div_cancel_right₀ z hy₀_ne] at hdiv_mem
  have htame_FZ : ringChar (RatFunc L) = 0 ∨
      Module.finrank (RatFunc (RatFunc L)) (FiberZ L (CurveK5 C hC)) < ringChar (RatFunc L) := by
    rw [FiberX.ringChar_ratFunc L]
    change ringChar L = 0 ∨ Module.finrank (K0Field L) (SwapK L (CurveK5 C hC)) < ringChar L
    rw [(SwapK.finrank_eq L (CurveK5 C hC)).2]
    exact CurveK5.tame_K0 C hC
  have hG_le := ConstFiber.different_deg_le_two_mul_deg_of_span_tame
    (RatFunc L) (FiberZ L (CurveK5 C hC)) htame_FZ hS_div_rr hS_div_spans
  rw [← hdeg_eq] at hG_le
  exact ⟨hdeg_nn, hG_le⟩

private lemma isolated_jet_33J_7065_G_pos (keepZ keepE keepW : Bool)
    {T h_cap : ℕ} {ohLo ohHi : ℤ}
    (hoh_nn : 0 ≤ ohLo)
    (hkT_hi : b7065 + ohHi.toNat < T)
    (hgap_lo : 0 < n7065 + (b7065 + ohLo.toNat) - 2 * T)
    {u del} (M : P1.ModelAt h_cap u del) {Γ : Finset K} (F : P1.FamilyAt T M Γ)
    (hoh_lo : ohLo ≤ M.overhead) (hoh_hi : M.overhead ≤ ohHi)
    {L0 : Cap5} {C : Ideal Poly5s}
    (hC : IsolatedCurve33J_7065 T (b7065 + M.overhead.toNat) L0 C)
    (hkeepZ : keepZ = true ∨ L0.2.1 = 0)
    (hkeepE : keepE = true ∨ L0.2.1 < 2)
    (hkeepW : keepW = true ∨ L0.2.1 < 3)
    (hG_pos : 0 < Divisor.deg (RatFunc L) (FiberZ L (CurveK5 C hC))
      (diffDiv (RatFunc L) (FiberZ L (CurveK5 C hC))))
    (Γ_C : Finset K) (hΓ_sub : Γ_C ⊆ Γ)
    (hΓ_vanish : ∀ γ ∈ Γ_C, ∀ f ∈ C, MvPolynomial.aeval (filteredJet5 keepZ keepE keepW M F γ) f = 0)
    (v_of : K → IsDedekindDomain.HeightOneSpectrum (O_fin (RatFunc L) (FiberX L (CurveK5 C hC))))
    (hv_under : ∀ γ ∈ Γ_C, (v_of γ).asIdeal.under (RatFunc L)[X] =
      Ideal.span ({Polynomial.X - Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))} :
        Set (RatFunc L)[X]))
    (hv_le : ∀ γ ∈ Γ_C, ∀ p : Poly5s, (v_of γ).valuation (FiberX L (CurveK5 C hC)) (evalFX5 hC p) ≤ 1)
    (hv_lt : ∀ γ ∈ Γ_C, ∀ p : Poly5s, (v_of γ).valuation (FiberX L (CurveK5 C hC))
      (evalFX5 hC p - algebraMap (RatFunc L) (FiberX L (CurveK5 C hC))
        (baseFieldEquivRatFunc (MvPolynomial.aeval (filteredJet5 keepZ keepE keepW M F γ) p))) < 1) :
    let k_deg : ℕ := b7065 + M.overhead.toNat
    let ε : ℚ := 1 - (1000 * (lamMode1_5 T k_deg L0 : ℚ)) / (129 * (p7000 : ℚ))
    (Γ_C.card : ℚ) ≤ max (89 / 10 : ℚ) (4 * (1 + ε) / ε ^ 2) *
      (Divisor.deg (RatFunc L) (FiberX L (CurveK5 C hC)) (poleDiv5Cap hC) : ℚ) := by
  dsimp only
  let k_deg : ℕ := b7065 + M.overhead.toNat
  let ε : ℚ := 1 - (1000 * (lamMode1_5 T k_deg L0 : ℚ)) / (129 * (p7000 : ℚ))
  have ha_pos_z : 1 ≤ Divisor.deg (RatFunc L) (FiberX L (CurveK5 C hC)) (poleDiv5Cap hC) :=
    one_le_deg_poleDiv5Cap hC
  let a : ℕ := (Divisor.deg (RatFunc L) (FiberX L (CurveK5 C hC)) (poleDiv5Cap hC)).toNat
  have ha_cast : (a : ℤ) = Divisor.deg (RatFunc L) (FiberX L (CurveK5 C hC)) (poleDiv5Cap hC) :=
    Int.toNat_of_nonneg (by omega)
  have ha_pos : 1 ≤ a := by omega
  let nodeL : Fin (2 ^ 18) → L := fun i => algebraMap K L (P1.node i)
  have hnode_inj : Function.Injective nodeL :=
    (algebraMap K L).injective.comp P1.node.injective
  let wordL : Fin (2 ^ 18) → L := fun i => algebraMap K L (M.word i)
  have hsL_deg : ∀ γ ∈ Γ_C, (liftPoly (F.scalar γ)).natDegree ≤ k_deg := fun γ hγ => by
    dsimp only [liftPoly, k_deg]
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective]
    rcases (F.mark γ (hΓ_sub hγ)).scalar_degree with h0 | hle
    · rw [h0, Polynomial.natDegree_zero]; omega
    · change ((F.scalar γ).natDegree : ℤ) ≤ (131072 : ℤ) - 1 + M.overhead at hle
      change (F.scalar γ).natDegree ≤ 131071 + M.overhead.toNat
      omega
  have hsL_match : ∀ (γ : K) (hγ : γ ∈ Γ_C),
      let S_γ : Finset (Fin (2 ^ 18)) := (F.mark γ (hΓ_sub hγ)).bad.support
      T ≤ S_γ.card ∧ ∀ i ∈ S_γ, (liftPoly (F.scalar γ)).eval (nodeL i) = wordL i := by
    intro γ hγ
    refine ⟨(F.mark γ (hΓ_sub hγ)).bad.agreement, fun i hi => ?_⟩
    dsimp only [liftPoly, nodeL, wordL]
    rw [Polynomial.eval_map_apply, (F.mark γ (hΓ_sub hγ)).scalar_hits i hi]
  have hkT : k_deg < T := by
    dsimp only [k_deg]; omega
  have hpos_gap : 0 < 2 ^ 18 + k_deg - 2 * T := by
    have hn_eq : (2 ^ 18 : ℕ) = n7065 := by norm_num [n7065]
    rw [hn_eq]; dsimp only [k_deg]; omega
  obtain ⟨B, hBranchA | hBranchB⟩ :=
    shifted_basis_dichotomy (n := 2 ^ 18) (k := k_deg) (T := T) hnode_inj wordL hkT hpos_gap
  · obtain ⟨_, hunique⟩ := hBranchA
    have hcard_le1 : Γ_C.card ≤ 1 := Finset.card_le_one.mpr fun γ₁ hγ₁ γ₂ hγ₂ => by
      obtain ⟨hS₁, hm₁⟩ := hsL_match γ₁ hγ₁
      obtain ⟨hS₂, hm₂⟩ := hsL_match γ₂ hγ₂
      have hf_eq : liftPoly (F.scalar γ₁) = liftPoly (F.scalar γ₂) :=
        hunique hS₁ hS₂ (hsL_deg γ₁ hγ₁) (hsL_deg γ₂ hγ₂) hm₁ hm₂
      exact F.distinct (hΓ_sub hγ₁) (hΓ_sub hγ₂)
        (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hf_eq)
    rw [← ha_cast]
    have hcard_q : (Γ_C.card : ℚ) ≤ (a : ℚ) := by exact_mod_cast (le_trans hcard_le1 ha_pos)
    have ha_nn : (0 : ℚ) ≤ (a : ℚ) := Nat.cast_nonneg a
    have h89 : (a : ℚ) ≤ (89 / 10 : ℚ) * (a : ℚ) := by linarith
    have hmax : (89 / 10 : ℚ) * (a : ℚ) ≤ max (89 / 10 : ℚ) (4 * (1 + ε) / ε ^ 2) * (a : ℚ) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) ha_nn
    push_cast
    exact le_trans hcard_q (le_trans h89 hmax)
  · obtain ⟨hB_ge, _, _, _⟩ := hBranchB
    have hdet : B.a.1 * B.b.2 - B.a.2 * B.b.1 ≠ 0 := B.det_ne_zero
    let S_fin := shiftedMobile5Finset hC B.a B.b
    have hne_S : S_fin.Nonempty := shiftedMobile5Finset_nonempty hC hdet
    have h0_S : ∀ m ∈ S_fin, m ≠ 0 := fun _ hm => shiftedMobile5Finset_ne_zero hC B.a B.b hm
    have hmiss_bound :=
      mobile5Cap_missing_lifts_bound keepZ keepE keepW M F hC Γ_C v_of hv_under hv_le hv_lt
    obtain ⟨hb0_nn, hG_le⟩ := shiftedMobile5_Z_bound hC hdet
    let S_fin_sw : Finset (SwapK L (CurveK5 C hC)) := S_fin
    let hneZ : (S_fin_sw.image (toFX L (SwapK L (CurveK5 C hC)))).Nonempty := hne_S.image _
    let Δ_Z := mobileDivCurve (RatFunc L) (FiberZ L (CurveK5 C hC))
      (S_fin_sw.image (toFX L (SwapK L (CurveK5 C hC)))) hneZ
    let b_0 : ℕ := (Divisor.deg (RatFunc L) (FiberZ L (CurveK5 C hC)) Δ_Z).toNat
    have hb0_cast : (b_0 : ℤ) = Divisor.deg (RatFunc L) (FiberZ L (CurveK5 C hC)) Δ_Z :=
      Int.toNat_of_nonneg hb0_nn
    let Γ_rat : Finset K := Γ_C.filter fun γ =>
      Place.deg (RatFunc L) (FiberX L (CurveK5 C hC)) (Sum.inl (v_of γ)) = 1
    let Γ_miss : Finset K := Γ_C.filter fun γ =>
      Place.deg (RatFunc L) (FiberX L (CurveK5 C hC)) (Sum.inl (v_of γ)) ≠ 1
    have hcard_split : Γ_rat.card + Γ_miss.card = Γ_C.card :=
      Finset.card_filter_add_card_filter_not _
    obtain ⟨S, _, hnef, hAA, hBB, hAB_eq, _, _, hRA_eq, hRB_eq, hnoX, hnoZ⟩ :=
      exists_minimal_tame_jung_resolution (C := L) (K := CurveK5 C hC) (CurveK5.tame_K0 C hC)
    have hAB_pos : 0 < inter S (SurfaceCanonical7000.poleDivX S) (SurfaceCanonical7000.poleDivZ S) := by
      rw [hAB_eq, CurveK5.finrank_K0_eq C hC]; have := hC.deg_pos; omega
    have hG_S_pos : 0 < inter S (differentDiv S) (SurfaceCanonical7000.poleDivZ S) := by
      rw [hRB_eq]; exact hG_pos
    have hDA_le : inter S (mobileDiv S S_fin hne_S) (SurfaceCanonical7000.poleDivX S) ≤ (a : ℤ) := by
      rw [mobileDiv_inter_poleDivX S hnoX S_fin hne_S,
        mobileDivCurve_shifted5_eq_poleDiv5Cap hC hdet, ha_cast]
    have hDB_eq : inter S (mobileDiv S S_fin hne_S) (SurfaceCanonical7000.poleDivZ S) = (b_0 : ℤ) := by
      rw [mobileDiv_inter_poleDivZ S hnoZ S_fin hne_S]; exact hb0_cast.symm
    have hG_S_le : inter S (differentDiv S) (SurfaceCanonical7000.poleDivZ S) ≤ 2 * (b_0 : ℤ) := by
      rw [hRB_eq, hb0_cast]; exact hG_le
    have hmiss_S : 2 * (Γ_miss.card : ℤ) +
        inter S (differentDiv S) (SurfaceCanonical7000.poleDivX S) ≤ 2 * (a : ℤ) := by
      rw [hRA_eq, ha_cast]; exact hmiss_bound
    let z_of : K → L := fun γ => algebraMap K L (M.label γ)
    have hz_inj : Set.InjOn z_of Γ_rat := fun γ₁ _ γ₂ _ h => by
      have hlbl : M.label γ₁ = M.label γ₂ := (algebraMap K L).injective h
      unfold P1.ModelAt.label at hlbl
      exact sub_left_inj.mp hlbl
    let C_pair : K → { D : S.toProjModel.PrimeDiv // IsHorizX S D } := fun γ =>
      (horizPrimeDivEquivPlace S hnoX).symm (Sum.inl (v_of γ))
    let C_i : K → S.toProjModel.PrimeDiv := fun γ => (C_pair γ).1
    have hG_lift : ∀ γ ∈ Γ_rat, IsRatLiftGraph S (z_of γ) (C_i γ) := fun γ hγ => by
      have hγC : γ ∈ Γ_C := (Finset.mem_filter.mp hγ).1
      have hdeg1 : Place.deg (RatFunc L) (FiberX L (CurveK5 C hC)) (Sum.inl (v_of γ)) = 1 :=
        (Finset.mem_filter.mp hγ).2
      constructor
      · rw [horizPrimeDivEquivPlace_ord S hnoX (C_pair γ), Equiv.apply_symm_apply]
        have hfx_eq :
            toFX L (CurveK5 C hC) (zk L (CurveK5 C hC) - algebraMap L (CurveK5 C hC) (z_of γ)) =
            evalFX5 hC (MvPolynomial.X (4 : Fin 5)) -
              algebraMap (RatFunc L) (FiberX L (CurveK5 C hC)) (RatFunc.C (z_of γ)) := by
          rw [map_sub, evalFX5_X4 hC]; rfl
        rw [hfx_eq]
        have hlt := hv_lt γ hγC (MvPolynomial.X (4 : Fin 5))
        have h4 : baseFieldEquivRatFunc
            (MvPolynomial.aeval (filteredJet5 keepZ keepE keepW M F γ)
              (MvPolynomial.X (R := BaseField) (4 : Fin 5))) = RatFunc.C (z_of γ) := by
          rw [MvPolynomial.aeval_X]
          change baseFieldEquivRatFunc
            (algebraMap (Polynomial L) BaseField (Polynomial.C (z_of γ))) = RatFunc.C (z_of γ)
          rw [baseFieldEquivRatFunc_algebraMap]; rfl
        rw [h4] at hlt
        have hne : evalFX5 hC (MvPolynomial.X (4 : Fin 5)) -
            algebraMap (RatFunc L) (FiberX L (CurveK5 C hC)) (RatFunc.C (z_of γ)) ≠ 0 := by
          rw [evalFX5_X4 hC]
          have hrew :
              algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC))
                (RatFunc.X : RatFunc (RatFunc L)) -
              algebraMap (RatFunc L) (FiberX L (CurveK5 C hC)) (RatFunc.C (z_of γ)) =
              algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK5 C hC))
                (RatFunc.X - RatFunc.C (RatFunc.C (z_of γ))) := by
            rw [map_sub]; congr 1
          rw [hrew]
          refine (map_ne_zero_iff _
            (fieldHom_injective5 (algebraMap (RatFunc (RatFunc L))
              (FiberX L (CurveK5 C hC))))).mpr ?_
          rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
          exact (map_ne_zero_iff _
            (IsFractionRing.injective (RatFunc L)[X] (RatFunc (RatFunc L)))).mpr
            (Polynomial.X_sub_C_ne_zero (RatFunc.C (z_of γ)))
        change Place.val (RatFunc L) (FiberX L (CurveK5 C hC)) (Sum.inl (v_of γ)) _ < 1 at hlt
        rw [Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L (CurveK5 C hC)) (Sum.inl (v_of γ)) hne,
          ← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt
        omega
      · rw [inter_poleDivX_single_horiz_eq_place_deg S hnoX (C_i γ) (C_pair γ).2,
          Equiv.apply_symm_apply, hdeg1]; rfl
    have hlam_eq : (2 ^ 18 + k_deg - 2 * T) * (L0.1 - L0.2.1) + k_deg * L0.2.1 =
        lamMode1_5 T k_deg L0 := by
      unfold lamMode1_5 n7065; norm_num
    have hpoly_lift : ∀ γ ∈ Γ_rat, ∃ g : L[X],
        (∃ m₀ ∈ S_fin, ∃ hm₀ : m₀ ∈ (C_i γ).1, IsLocalRing.residue (C_i γ).1 ⟨m₀, hm₀⟩ ≠ 0) ∧
        (∀ m ∈ S_fin, ∃ (q : L[X]) (hmC : m ∈ (C_i γ).1) (hXC : Xk L (CurveK5 C hC) ∈ (C_i γ).1),
          q.natDegree ≤ lamMode1_5 T k_deg L0 ∧
          IsLocalRing.residue (C_i γ).1 ⟨m, hmC⟩ =
            Polynomial.aeval (IsLocalRing.residue (C_i γ).1 ⟨Xk L (CurveK5 C hC), hXC⟩)
              (g * q)) := by
      intro γ hγ
      have hγC : γ ∈ Γ_C := (Finset.mem_filter.mp hγ).1
      let sL : L[X] := liftPoly (F.scalar γ)
      let S_γ : Finset (Fin (2 ^ 18)) := (F.mark γ (hΓ_sub hγC)).bad.support
      obtain ⟨hS_card, hS_match⟩ := hsL_match γ hγC
      let g : L[X] := (subVanishPoly nodeL S_γ) ^ (L0.1 - L0.2.1)
      refine ⟨g, ?_, ?_⟩
      · have hor : B.a.1 * sL + B.a.2 ≠ 0 ∨ B.b.1 * sL + B.b.2 ≠ 0 := by
          by_contra hboth; push Not at hboth
          apply hdet
          calc B.a.1 * B.b.2 - B.a.2 * B.b.1
              = B.a.1 * (B.b.1 * sL + B.b.2) - B.b.1 * (B.a.1 * sL + B.a.2) := by ring
            _ = 0 := by rw [hboth.1, hboth.2]; ring
        have hwit : ∃ (idx : ℕ × ℕ × ℕ × ℕ × ℕ) (p : L[X]),
            idx ∈ shiftedIndex5 L0.1 L0.2.1 ∧
            p ≠ 0 ∧
            MvPolynomial.aeval (filteredJet5 keepZ keepE keepW M F γ)
              (shiftedGen5 B.a B.b L0.1 L0.2.1 idx) = algebraMap L[X] BaseField p := by
          rcases hor with ha_ne | hb_ne
          · refine ⟨(L0.1 - L0.2.1, 0, 0, 0, 0), (B.a.1 * sL + B.a.2) ^ (L0.1 - L0.2.1),
              mem_shiftedIndex5.mpr ⟨le_rfl, by simp, by simp⟩,
              pow_ne_zero _ ha_ne, ?_⟩
            have hev := shiftedGen5_aeval_jet B.a B.b L0.1 L0.2.1 (L0.1 - L0.2.1, 0, 0, 0, 0) sL
              (algebraMap L[X] BaseField (Polynomial.C (algebraMap K L (M.label γ))))
            rw [eval_shift_selected5 keepZ keepE keepW M F γ _ _ _ _ _
              (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)]
            simpa [jetPoint5, sL] using hev
          · refine ⟨(0, 0, 0, 0, 0), (B.b.1 * sL + B.b.2) ^ (L0.1 - L0.2.1),
              mem_shiftedIndex5.mpr ⟨Nat.zero_le _, by simp, by simp⟩,
              pow_ne_zero _ hb_ne, ?_⟩
            have hev := shiftedGen5_aeval_jet B.a B.b L0.1 L0.2.1 (0, 0, 0, 0, 0) sL
              (algebraMap L[X] BaseField (Polynomial.C (algebraMap K L (M.label γ))))
            rw [eval_shift_selected5 keepZ keepE keepW M F γ _ _ _ _ _
              (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)]
            simpa [jetPoint5, sL] using hev
        obtain ⟨idx, p, hidx, hp_ne, hev_eq⟩ := hwit
        let P_idx : Poly5s := shiftedGen5 B.a B.b L0.1 L0.2.1 idx
        let m₀ : CurveK5 C hC := CurveK5.fromPoly5s C hC P_idx
        have hm₀_ne : m₀ ≠ 0 := by
          intro h0
          have hmemC : P_idx ∈ C := by
            rw [← CurveK5.ker_fromPoly5s C hC, RingHom.mem_ker]; exact h0
          have hev0 : MvPolynomial.aeval (filteredJet5 keepZ keepE keepW M F γ) P_idx = 0 :=
            hΓ_vanish γ hγC P_idx hmemC
          rw [hev_eq] at hev0
          exact hp_ne ((map_eq_zero_iff _ (IsFractionRing.injective L[X] BaseField)).mp hev0)
        have hm₀_S : m₀ ∈ S_fin :=
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hidx), hm₀_ne⟩
        have hx_le : Place.val (RatFunc L) (FiberX L (CurveK5 C hC))
            (horizPrimeDivEquivPlace S hnoX (C_pair γ)) (toFX L (CurveK5 C hC) m₀) ≤ 1 := by
          rw [Equiv.apply_symm_apply]; exact hv_le γ hγC P_idx
        have hx_lt : Place.val (RatFunc L) (FiberX L (CurveK5 C hC))
            (horizPrimeDivEquivPlace S hnoX (C_pair γ))
            (toFX L (CurveK5 C hC) m₀ -
              algebraMap (RatFunc L) (FiberX L (CurveK5 C hC)) (algebraMap L[X] (RatFunc L) p)) < 1 := by
          rw [Equiv.apply_symm_apply]
          have h := hv_lt γ hγC P_idx
          rw [hev_eq, baseFieldEquivRatFunc_algebraMap] at h
          exact h
        obtain ⟨hm₀C, hXC, hres⟩ := residue_eq_aeval_of_place_val_lt5 S hnoX (C_pair γ) m₀ p hx_le hx_lt
        refine ⟨m₀, hm₀_S, hm₀C, ?_⟩
        rw [hres]
        exact residue_aeval_ne_zero_of_ne_zero5 S (C_pair γ) p hp_ne hXC
      · intro m hm
        obtain ⟨P_idx, hP_poly, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hm).1
        obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hP_poly
        obtain ⟨hi, hrjlq, hwt⟩ := mem_shiftedIndex5.mp hidx
        obtain ⟨q, hq_eq, hq_deg⟩ :=
          branchB_shifted5_term_factor hnode_inj B hB_ge hS_card (hsL_deg γ hγC) hS_match hi hrjlq
        have hev_eq : MvPolynomial.aeval (filteredJet5 keepZ keepE keepW M F γ)
              (shiftedGen5 B.a B.b L0.1 L0.2.1 idx) = algebraMap L[X] BaseField (g * q) := by
          have hev := shiftedGen5_aeval_jet B.a B.b L0.1 L0.2.1 idx sL
            (algebraMap L[X] BaseField (Polynomial.C (algebraMap K L (M.label γ))))
          have hdZ : keepZ = true ∨ idx.2.2.1 = 0 := by
            rcases hkeepZ with h | h
            · exact Or.inl h
            · exact Or.inr (by omega)
          have hdE : keepE = true ∨ idx.2.2.2.1 = 0 := by
            rcases hkeepE with h | h
            · exact Or.inl h
            · exact Or.inr (by omega)
          have hdW : keepW = true ∨ idx.2.2.2.2 = 0 := by
            rcases hkeepW with h | h
            · exact Or.inl h
            · exact Or.inr (by omega)
          rw [eval_shift_selected5 keepZ keepE keepW M F γ _ _ _ _ _ hdZ hdE hdW]
          change MvPolynomial.aeval ![algebraMap L[X] BaseField sL,
            algebraMap L[X] BaseField sL.derivative,
            algebraMap L[X] BaseField (hasse2 sL),
            algebraMap L[X] BaseField (hasse3 sL),
            algebraMap L[X] BaseField (Polynomial.C (algebraMap K L (M.label γ)))]
              (shiftedGen5 B.a B.b L0.1 L0.2.1 idx) = _
          rw [hev, hq_eq]
        have hx_le : Place.val (RatFunc L) (FiberX L (CurveK5 C hC))
            (horizPrimeDivEquivPlace S hnoX (C_pair γ))
            (toFX L (CurveK5 C hC) (CurveK5.fromPoly5s C hC (shiftedGen5 B.a B.b L0.1 L0.2.1 idx))) ≤ 1 := by
          rw [Equiv.apply_symm_apply]; exact hv_le γ hγC (shiftedGen5 B.a B.b L0.1 L0.2.1 idx)
        have hx_lt : Place.val (RatFunc L) (FiberX L (CurveK5 C hC))
            (horizPrimeDivEquivPlace S hnoX (C_pair γ))
            (toFX L (CurveK5 C hC) (CurveK5.fromPoly5s C hC (shiftedGen5 B.a B.b L0.1 L0.2.1 idx)) -
              algebraMap (RatFunc L) (FiberX L (CurveK5 C hC))
                (algebraMap L[X] (RatFunc L) (g * q))) < 1 := by
          rw [Equiv.apply_symm_apply]
          have h := hv_lt γ hγC (shiftedGen5 B.a B.b L0.1 L0.2.1 idx)
          rw [hev_eq, baseFieldEquivRatFunc_algebraMap] at h
          exact h
        obtain ⟨hmC, hXC, hres⟩ :=
          residue_eq_aeval_of_place_val_lt5 S hnoX (C_pair γ) _ (g * q) hx_le hx_lt
        exact ⟨q, hmC, hXC, hlam_eq ▸ hq_deg, hres⟩
    have hp_pos : 0 < ringChar L := by rw [ringChar_L]; decide
    have heps_char : 1000 * lamMode1_5 T k_deg L0 < 129 * ringChar L := by
      rw [ringChar_L]; exact hC.eps_pos
    have hcore := core_mode1_surface_bound hnoX hnoZ (CurveK5.tame_K0 C hC) hnef hAA hBB hAB_pos
      hG_S_pos hp_pos S_fin hne_S h0_S a b_0 hDA_le hDB_eq hG_S_le (lamMode1_5 T k_deg L0)
      heps_char Γ_rat z_of C_i hz_inj hG_lift hpoly_lift Γ_miss.card hmiss_S
    rw [hcard_split, ringChar_L] at hcore
    rw [← ha_cast]
    dsimp only [k_deg, ε] at hcore ⊢
    simpa using hcore

/-! ### 4.4 Master Mode 1 Order-3 Theorems `filtered_jet_7065` & `isolated_jet_33J_7065` -/

/-- **Parametric Mode 1 Five-Cap Filtered-Jet Theorem (`filtered_jet_7065`):**
Uniform across `70.65`, `70.75`, and `71.00`, supporting arbitrary coordinate drops
`(keepZ, keepE, keepW)` when compatible with `L0.2.1`, wired directly into the untouched
`CoreMode1Hodge7014.core_mode1_surface_bound`. -/
theorem filtered_jet_7065 (keepZ keepE keepW : Bool) (T h_cap : ℕ) (ohLo ohHi : ℤ)
    (hoh_nn : 0 ≤ ohLo)
    (hmargin : n7065 < 7 * (T - (b7065 + ohHi.toNat)))
    (hkT : b7065 + ohHi.toNat < T)
    (hgap : 0 < n7065 + (b7065 + ohLo.toNat) - 2 * T) :
    ∀ {u del} (M : P1.ModelAt h_cap u del) {Γ : Finset K}
      (F : P1.FamilyAt T M Γ),
      ohLo ≤ M.overhead → M.overhead ≤ ohHi →
      ∀ (L0 : Cap5) (C : Ideal Poly5s),
        (keepZ = true ∨ L0.2.1 = 0) →
        (keepE = true ∨ L0.2.1 < 2) →
        (keepW = true ∨ L0.2.1 < 3) →
        IsolatedCurve33J_7065 T (b7065 + M.overhead.toNat) L0 C →
        ∀ (Γ_C : Finset K),
          Γ_C ⊆ Γ →
          (∀ γ ∈ Γ_C, ∀ f ∈ C, MvPolynomial.aeval (filteredJet5 keepZ keepE keepW M F γ) f = 0) →
          ((10000 * Γ_C.card : ℕ) : ℚ) ≤
            (Kcost1_5 T (b7065 + M.overhead.toNat) L0 : ℚ) * deg5Cap C L0 := by
  intro u del M Γ F hoh_lo hoh_hi L0 C hkeepZ hkeepE hkeepW hC Γ_C hΓ_sub hΓ_vanish
  have hdeg_le : (Divisor.deg (RatFunc L) (FiberX L (CurveK5 C hC)) (poleDiv5Cap hC) : ℚ) ≤
      deg5Cap C L0 := poleDiv5Cap_deg_le_deg5Cap hC
  have hdeg_nn : (0 : ℚ) ≤
      (Divisor.deg (RatFunc L) (FiberX L (CurveK5 C hC)) (poleDiv5Cap hC) : ℚ) := by
    have := one_le_deg_poleDiv5Cap hC
    exact_mod_cast (show (0 : ℤ) ≤ _ by omega)
  by_cases hΓ_empty : Γ_C = ∅
  · rw [hΓ_empty, Finset.card_empty, mul_zero, Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (le_trans hdeg_nn hdeg_le)
  obtain ⟨γ_def, hγ_def⟩ := Finset.nonempty_iff_ne_empty.mpr hΓ_empty
  have hex_place : ∀ γ ∈ Γ_C,
      ∃ v : IsDedekindDomain.HeightOneSpectrum (O_fin (RatFunc L) (FiberX L (CurveK5 C hC))),
        v.asIdeal.under (RatFunc L)[X] =
          Ideal.span ({Polynomial.X - Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))} :
            Set (RatFunc L)[X]) ∧
        (∀ p : Poly5s, v.valuation (FiberX L (CurveK5 C hC)) (evalFX5 hC p) ≤ 1) ∧
        (∀ p : Poly5s, v.valuation (FiberX L (CurveK5 C hC))
          (evalFX5 hC p - algebraMap (RatFunc L) (FiberX L (CurveK5 C hC))
            (baseFieldEquivRatFunc (MvPolynomial.aeval (filteredJet5 keepZ keepE keepW M F γ) p))) < 1) :=
    fun γ hγ => exists_finPlace_of_jetPoint5 hC (filteredJet5 keepZ keepE keepW M F γ)
      (hΓ_vanish γ hγ) (algebraMap K L (M.label γ)) rfl
  let v_of : K → IsDedekindDomain.HeightOneSpectrum (O_fin (RatFunc L) (FiberX L (CurveK5 C hC))) :=
    fun γ => if hγ : γ ∈ Γ_C then (hex_place γ hγ).choose else (hex_place γ_def hγ_def).choose
  have hv_under : ∀ γ ∈ Γ_C, (v_of γ).asIdeal.under (RatFunc L)[X] =
      Ideal.span ({Polynomial.X - Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))} :
        Set (RatFunc L)[X]) :=
    fun γ hγ => by dsimp only [v_of]; rw [dite_eq_left hγ]; exact (hex_place γ hγ).choose_spec.1
  have hv_le : ∀ γ ∈ Γ_C, ∀ p : Poly5s,
      (v_of γ).valuation (FiberX L (CurveK5 C hC)) (evalFX5 hC p) ≤ 1 :=
    fun γ hγ => by dsimp only [v_of]; rw [dite_eq_left hγ]; exact (hex_place γ hγ).choose_spec.2.1
  have hv_lt : ∀ γ ∈ Γ_C, ∀ p : Poly5s, (v_of γ).valuation (FiberX L (CurveK5 C hC))
      (evalFX5 hC p - algebraMap (RatFunc L) (FiberX L (CurveK5 C hC))
        (baseFieldEquivRatFunc (MvPolynomial.aeval (filteredJet5 keepZ keepE keepW M F γ) p))) < 1 :=
    fun γ hγ => by dsimp only [v_of]; rw [dite_eq_left hγ]; exact (hex_place γ hγ).choose_spec.2.2
  let k_deg : ℕ := b7065 + M.overhead.toNat
  let ε : ℚ := 1 - (1000 * (lamMode1_5 T k_deg L0 : ℚ)) / (129 * (p7000 : ℚ))
  have hG_nn : 0 ≤ Divisor.deg (RatFunc L) (FiberZ L (CurveK5 C hC))
      (diffDiv (RatFunc L) (FiberZ L (CurveK5 C hC))) := by
    unfold Divisor.deg; rw [Finsupp.sum]
    exact Finset.sum_nonneg fun P _ =>
      mul_nonneg (diffDiv_nonneg (RatFunc L) (FiberZ L (CurveK5 C hC)) P) (Nat.cast_nonneg _)
  have hmain_bound : (Γ_C.card : ℚ) ≤ max (89 / 10 : ℚ) (4 * (1 + ε) / ε ^ 2) *
      (Divisor.deg (RatFunc L) (FiberX L (CurveK5 C hC)) (poleDiv5Cap hC) : ℚ) := by
    by_cases hG0 : Divisor.deg (RatFunc L) (FiberZ L (CurveK5 C hC))
        (diffDiv (RatFunc L) (FiberZ L (CurveK5 C hC))) = 0
    · have hv_z : ∀ γ ∈ Γ_C, Place.val (RatFunc L) (FiberX L (CurveK5 C hC)) (Sum.inl (v_of γ))
          (evalFX5 hC (MvPolynomial.X (4 : Fin 5)) -
            algebraMap (RatFunc L) (FiberX L (CurveK5 C hC))
              (RatFunc.C (algebraMap K L (M.label γ)))) < 1 := fun γ hγ => by
        have h := hv_lt γ hγ (MvPolynomial.X (4 : Fin 5))
        have h4 : baseFieldEquivRatFunc
            (MvPolynomial.aeval (filteredJet5 keepZ keepE keepW M F γ)
              (MvPolynomial.X (R := BaseField) (4 : Fin 5))) =
            RatFunc.C (algebraMap K L (M.label γ)) := by
          rw [MvPolynomial.aeval_X]
          change baseFieldEquivRatFunc
            (algebraMap (Polynomial L) BaseField (Polynomial.C (algebraMap K L (M.label γ)))) =
            RatFunc.C (algebraMap K L (M.label γ))
          rw [baseFieldEquivRatFunc_algebraMap]; rfl
        rw [h4] at h; exact h
      have hv_Y : ∀ γ ∈ Γ_C, Place.val (RatFunc L) (FiberX L (CurveK5 C hC)) (Sum.inl (v_of γ))
          (evalFX5 hC (MvPolynomial.X (0 : Fin 5)) -
            algebraMap (RatFunc L) (FiberX L (CurveK5 C hC))
              (algebraMap L[X] (RatFunc L) (liftPoly (F.scalar γ)))) < 1 := fun γ hγ => by
        have h := hv_lt γ hγ (MvPolynomial.X (0 : Fin 5))
        have h0 : baseFieldEquivRatFunc
            (MvPolynomial.aeval (filteredJet5 keepZ keepE keepW M F γ)
              (MvPolynomial.X (R := BaseField) (0 : Fin 5))) =
            algebraMap L[X] (RatFunc L) (liftPoly (F.scalar γ)) := by
          rw [MvPolynomial.aeval_X]
          change baseFieldEquivRatFunc
            (algebraMap (Polynomial L) BaseField (liftPoly (F.scalar γ))) = _
          exact baseFieldEquivRatFunc_algebraMap _
        rw [h0] at h; exact h
      have h89 := card_le_mode1_mul_deg_poleDiv5Cap_of_G_eq_zero hoh_nn hmargin hkT M F
        hoh_lo hoh_hi hC hG0 Γ_C hΓ_sub (fun γ => Sum.inl (v_of γ)) hv_z hv_Y
      exact le_trans h89 (mul_le_mul_of_nonneg_right (le_max_left _ _) hdeg_nn)
    · exact isolated_jet_33J_7065_G_pos keepZ keepE keepW hoh_nn hkT hgap M F hoh_lo hoh_hi hC
        hkeepZ hkeepE hkeepW (lt_of_le_of_ne hG_nn (Ne.symm hG0)) Γ_C hΓ_sub hΓ_vanish
        v_of hv_under hv_le hv_lt
  have hK := scaled_max_le_Kcost1_5 T k_deg L0 hC.eps_pos
  calc ((10000 * Γ_C.card : ℕ) : ℚ)
      = (10000 : ℚ) * (Γ_C.card : ℚ) := by push_cast; ring
    _ ≤ (10000 : ℚ) * (max (89 / 10 : ℚ) (4 * (1 + ε) / ε ^ 2) *
          (Divisor.deg (RatFunc L) (FiberX L (CurveK5 C hC)) (poleDiv5Cap hC) : ℚ)) :=
        mul_le_mul_of_nonneg_left hmain_bound (by norm_num)
    _ = ((10000 : ℚ) * max (89 / 10 : ℚ) (4 * (1 + ε) / ε ^ 2)) *
          (Divisor.deg (RatFunc L) (FiberX L (CurveK5 C hC)) (poleDiv5Cap hC) : ℚ) :=
        (mul_assoc _ _ _).symm
    _ ≤ (Kcost1_5 T k_deg L0 : ℚ) *
          (Divisor.deg (RatFunc L) (FiberX L (CurveK5 C hC)) (poleDiv5Cap hC) : ℚ) :=
        mul_le_mul_of_nonneg_right hK hdeg_nn
    _ ≤ (Kcost1_5 T k_deg L0 : ℚ) * deg5Cap C L0 :=
        mul_le_mul_of_nonneg_left hdeg_le (Nat.cast_nonneg _)

/-- **Theorem 33.J (Mode 1, Five-Cap Order-3, `IsolatedJet33JSpec7065`):**
Parametric across `70.65`, `70.75`, and `71.00`: for any `(T, h_cap, ohLo, ohHi)` satisfying the
incidence margin, every generically isolated 5-cap curve `C` and subset `Γ_C ⊆ Γ` satisfies
`10000 * Γ_C.card <= Kcost1_5 T (b7065 + M.overhead.toNat) L0 * deg5Cap C L0`,
wired directly into the untouched `CoreMode1Hodge7014.lean`! -/
theorem isolated_jet_33J_7065 (T h_cap : ℕ) (ohLo ohHi : ℤ)
    (hoh_nn : 0 ≤ ohLo)
    (hmargin : n7065 < 7 * (T - (b7065 + ohHi.toNat)))
    (hkT : b7065 + ohHi.toNat < T)
    (hgap : 0 < n7065 + (b7065 + ohLo.toNat) - 2 * T) :
    IsolatedJet33JSpec7065 T h_cap ohLo ohHi := by
  intro u del M Γ F hoh_lo hoh_hi L0 C hC Γ_C hΓ_sub hΓ_vanish
  exact filtered_jet_7065 true true true T h_cap ohLo ohHi hoh_nn hmargin hkT hgap
    M F hoh_lo hoh_hi L0 C (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) hC Γ_C hΓ_sub hΓ_vanish

end ShiftedBasis5AndCoreMode1

end

end Koala7065.IsolatedJet33J

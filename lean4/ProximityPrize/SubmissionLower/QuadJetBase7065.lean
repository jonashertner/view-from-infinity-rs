import ProximityPrize.SubmissionLower.FloorBeforeFrob7000

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

/-!
# Order-3 Jet Algebra, Five-Cap Supports, Parameter Swap, and 4*h Pole-Drop (`QuadJetBase7065.lean`)

Foundational Phase B Vanguard module for KoalaBear Order-3 (`70.65 -> 70.75 -> 71.00`):

1. **Order-3 Jet Rings & Evaluation Points (`Poly5s`, `Poly6`, `Jets6`, `Poly4_0`):**
   - `Poly5s = MvPolynomial (Fin 5) BaseField` (`0 = Y, 1 = Z, 2 = E, 3 = W, 4 = z`)
   - `Poly6 = Polynomial Poly5s` (outer variable `v = z^p`)
   - `Jets6 = MvPolynomial (Fin 6) BaseField` (`0..4 = Y,Z,E,W,z`, `5 = v`)
   - `pack6` equivalence `Poly6 ≃ₐ[BaseField] Jets6`, `emb4to5 : Poly4 →ₐ[BaseField] Poly5s`
   - `hasse3 p = Polynomial.hasseDeriv 3 p`, exact identities `six_mul_hasse3`,
     `derivative_hasse2`, `derivative_hasse3`, `twentyfour_mul_hasse4`
   - `polyJetPoint5`, `jetPoint5`, `staticJetPoint5`, injectivity, and `σB_jetPoint5_fixed`.
2. **Order-3 Five-Cap Combinatorics (`Cap5`, `Class5`, `Chamber5`, `Support5Cap`, `HasCap5`):**
   - `Cap5 = ℕ × ℕ × ℕ × ℕ` (`(B, J, C, D)` enforcing `a+b+c+d <= B`, `b+2c+3d <= J`, `c <= C`, `d <= D`)
   - `Class5 = Cap5 × ℕ` (`(cap, A)` adding `m 4 <= A`)
   - `Chamber5 (s : Cap5) := s.2.1 <= s.1` (`J <= B`), closed under addition, scaling, `max`, and `env5`
   - `rawCap5` (exact multiplicative monomial suprema) and `exactCap5 = env5 ∘ rawCap5`
   - `HasCap5` and `HasCap5BJ` closure under arithmetic, partial derivatives, and `emb4to5`.
3. **Hasse `z`-Derivatives, Frobenius Specialization, and `(z, v)` Swap Conjugation (`swapZVConj6`):**
   - `zCoeff5`, `hasseZ5`, `specFrob6`, `swapZVConj6 : Poly5s →+* Poly6`, and `swapZV6 : Jets6 ≃ₐ[BaseField] Jets6`
   - Exact cap preservation (`swapZVConj6_hasCap5`), Hasse commutation (`hasseDeriv_swapZVConj6`),
     and jet evaluation identity (`aeval_jetPoint5_specFrob6_swapZVConj6`).
4. **Order-3 `4*h` Pole-Drop Arithmetic (`Spend3`, `spend3Pole`, `orderCost3`, `step3`):**
   - Exact `4*h` pole-drop budget lemmas matching `order3_final_verify.py` (`Spend3_fits`,
     `spend3Pole_fits`, monotonicity, and `4*h` vs `3*h` step improvement).
-/

namespace Koala7065.QuadJetBase

noncomputable section

open Polynomial MvPolynomial Finset
open K1 (I K node)
open K1_14 (L liftPoly)
open Koala6971.Order2 (hasse2 hasse2_map)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 jetPoint)
open Koala7000.StaticDiff (n7000 b7000 natCast_ne_zero_baseField two_ne_zero_baseField
  factorial_ne_zero_baseField dX dX_algebraMap dX_zero dX_one dX_C dX_add dX_mul dX_neg dX_sub dX_pow)
open Koala7000.StaticSurface (sup_weight_mul_field)
open Koala7000.FloorBeforeFrob (σL σB σB_algebraMap)
open Koala7014.Bezout4Cap (Cap4 Class4 Chamber4 HasCap4)
open scoped Polynomial BigOperators Pointwise

/-! ### Section 1: Target Constants & Parametric Window Parameters -/

abbrev n7065 : ℕ := 262144
abbrev b7065 : ℕ := 131071
abbrev p7065 : ℕ := p7000

abbrev T7065 : ℕ := 178808
abbrev E7065 : ℕ := 83336
abbrev H7065 : ℕ := 35599
abbrev gap7065 : ℕ := 47737

abbrev T7075 : ℕ := 178711
abbrev H7075 : ℕ := 35793

abbrev T7100 : ℕ := 178469
abbrev H7100 : ℕ := 36277

/-! ### Section 2: Order-3 Jet Rings, Hasse Derivatives, and Jet Points -/

/-- Four-variable static Order-3 jet ring `K_X[Y, Z, E, W]` (`0 = Y, 1 = Z, 2 = E, 3 = W`). -/
abbrev Poly4_0 := MvPolynomial (Fin 4) BaseField

/-- Five-variable Order-3 jet ring `K_X[Y, Z, E, W, z]` (`0 = Y, 1 = Z, 2 = E, 3 = W, 4 = z`). -/
abbrev Poly5s := MvPolynomial (Fin 5) BaseField

/-- Two-pole Order-3 jet ring `Poly6 = (K_X[Y, Z, E, W, z])[v]`. -/
abbrev Poly6 := Polynomial Poly5s

/-- Flattened six-variable Order-3 jet ring `K_X[Y, Z, E, W, z, v]`. -/
abbrev Jets6 := MvPolynomial (Fin 6) BaseField

local instance instCommRingPoly5s : CommRing Poly5s := inferInstance
local instance instCommRingPoly6 : CommRing Poly6 := inferInstance
local instance instCommRingJets6 : CommRing Jets6 := inferInstance

/-- Algebraic equivalence packing `(K[X_0..X_4])[v]` into `K[X_0..X_5]`. -/
def pack6 (F : Type*) [Field F] :
    Polynomial (MvPolynomial (Fin 5) F) ≃ₐ[F] MvPolynomial (Fin 6) F :=
  let j : MvPolynomial (Fin 5) F →ₐ[F] MvPolynomial (Fin 6) F := MvPolynomial.rename Fin.castSucc
  AlgEquiv.ofAlgHom
    (Polynomial.eval₂AlgHom j (MvPolynomial.X 5) (fun _ => Commute.all _ _))
    (MvPolynomial.aeval ![Polynomial.C (MvPolynomial.X 0), Polynomial.C (MvPolynomial.X 1),
      Polynomial.C (MvPolynomial.X 2), Polynomial.C (MvPolynomial.X 3),
      Polynomial.C (MvPolynomial.X 4), Polynomial.X])
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [j])
    (by
      apply Polynomial.algHom_ext'
      · apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [j]
      · simp)

@[simp] lemma pack6_C {F : Type*} [Field F] (p : MvPolynomial (Fin 5) F) :
    pack6 F (Polynomial.C p) = MvPolynomial.rename Fin.castSucc p := by
  simp [pack6]

@[simp] lemma pack6_X {F : Type*} [Field F] :
    pack6 F Polynomial.X = MvPolynomial.X 5 := by
  simp [pack6]

/-- Exact symmetry swapping the last two parameter slots `(z, v) = (X 4, X 5)` on `Jets6`. -/
def swapZV6 : Jets6 ≃ₐ[BaseField] Jets6 :=
  MvPolynomial.renameEquiv BaseField (Equiv.swap (4 : Fin 6) (5 : Fin 6))

lemma swapZV6_involutive (f : Jets6) : swapZV6 (swapZV6 f) = f := by
  unfold swapZV6
  change MvPolynomial.rename (Equiv.swap (4 : Fin 6) (5 : Fin 6))
      (MvPolynomial.rename (Equiv.swap (4 : Fin 6) (5 : Fin 6)) f) = f
  rw [MvPolynomial.rename_rename]
  have hcomp : (⇑(Equiv.swap (4 : Fin 6) (5 : Fin 6)) ∘ ⇑(Equiv.swap (4 : Fin 6) (5 : Fin 6))) = id := by
    funext i; exact Equiv.swap_apply_self _ _ i
  rw [hcomp, MvPolynomial.rename_id_apply]

@[simp] lemma swapZV6_X4 : swapZV6 (MvPolynomial.X (4 : Fin 6)) = MvPolynomial.X 5 := by
  simp [swapZV6]

@[simp] lemma swapZV6_X5 : swapZV6 (MvPolynomial.X (5 : Fin 6)) = MvPolynomial.X 4 := by
  simp [swapZV6]

lemma swapZV6_X_lt4 {i : Fin 6} (hi : i.val < 4) : swapZV6 (MvPolynomial.X i) = MvPolynomial.X i := by
  simp only [swapZV6, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
  congr 1
  exact Equiv.swap_apply_of_ne_of_ne (by intro h; subst h; omega) (by intro h; subst h; omega)

/-- Embedding `Poly4_0 = K_X[Y, Z, E, W]` into `Poly5s = K_X[Y, Z, E, W, z]`. -/
def emb45 : Poly4_0 →ₐ[BaseField] Poly5s :=
  MvPolynomial.rename Fin.castSucc

@[simp] lemma emb45_X (i : Fin 4) : emb45 (MvPolynomial.X i) = MvPolynomial.X i.castSucc := by
  simp [emb45]

@[simp] lemma emb45_C (c : BaseField) : emb45 (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [emb45]

/-- Splitting `Poly5s = K_X[Y, Z, E, W, z]` as `(K_X[Y, Z, E, W])[z]`. -/
def poly5EquivPolyZ : Poly5s ≃ₐ[BaseField] Polynomial Poly4_0 :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval ![Polynomial.C (MvPolynomial.X 0), Polynomial.C (MvPolynomial.X 1),
      Polynomial.C (MvPolynomial.X 2), Polynomial.C (MvPolynomial.X 3), Polynomial.X])
    (Polynomial.eval₂AlgHom emb45 (MvPolynomial.X 4) (fun _ => Commute.all _ _))
    (by
      apply Polynomial.algHom_ext'
      · apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [emb45]
      · simp)
    (by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [emb45])

/-- Embedding Order-2 `Poly4` (`0=Y, 1=Z, 2=E, 3=z`) into Order-3 `Poly5s` (`0=Y, 1=Z, 2=E, 3=W, 4=z`)
as `W`-free (`deg_W = 0`) polynomials. -/
def emb4to5 : Poly4 →ₐ[BaseField] Poly5s :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 4]

@[simp] lemma emb4to5_X0 : emb4to5 (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [emb4to5]
@[simp] lemma emb4to5_X1 : emb4to5 (MvPolynomial.X 1) = MvPolynomial.X 1 := by simp [emb4to5]
@[simp] lemma emb4to5_X2 : emb4to5 (MvPolynomial.X 2) = MvPolynomial.X 2 := by simp [emb4to5]
@[simp] lemma emb4to5_X3 : emb4to5 (MvPolynomial.X 3) = MvPolynomial.X 4 := by simp [emb4to5]

/-- Third Hasse derivative `p^{[3]}` on univariate polynomials over any commutative semiring. -/
def hasse3 {R : Type*} [CommSemiring R] (p : Polynomial R) : Polynomial R :=
  Polynomial.hasseDeriv 3 p

lemma hasse3_map {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S) (p : Polynomial R) :
    hasse3 (p.map φ) = (hasse3 p).map φ := by
  unfold hasse3
  ext n
  simp [Polynomial.hasseDeriv_coeff, Polynomial.coeff_map, map_mul, map_natCast]

lemma hasseDeriv_iterate_derivative {R : Type*} [CommRing R] (r : ℕ) (p : Polynomial R) :
    ((r.factorial : ℕ) : R) • Polynomial.hasseDeriv r p = Polynomial.derivative^[r] p := by
  ext n
  rw [AddMonoidAlgebra.coeff_smul_apply, Polynomial.hasseDeriv_coeff,
    Polynomial.coeff_iterate_derivative, smul_eq_mul, nsmul_eq_mul]
  have hdesc : (n + r).descFactorial r = (n + r).choose r * r.factorial := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
  rw [hdesc, Nat.cast_mul]
  ring

lemma derivative_hasseDeriv {R : Type*} [CommRing R] (r : ℕ) (p : Polynomial R) :
    (Polynomial.hasseDeriv r p).derivative = ((r + 1 : ℕ) : R) • Polynomial.hasseDeriv (r + 1) p := by
  ext n
  rw [Polynomial.coeff_derivative, AddMonoidAlgebra.coeff_smul_apply, Polynomial.hasseDeriv_coeff,
    Polynomial.hasseDeriv_coeff, smul_eq_mul]
  have hid : (n + 1 + r).choose r * (n + 1) = (r + 1) * (n + (r + 1)).choose (r + 1) := by
    have h := Nat.choose_succ_right_eq (n + r + 1) r
    have hsub : n + r + 1 - r = n + 1 := by omega
    rw [hsub] at h
    have h1 : n + 1 + r = n + r + 1 := by omega
    have h2 : n + (r + 1) = n + r + 1 := by omega
    rw [h1, h2]
    linarith
  have hidR : (((n + 1 + r).choose r : ℕ) : R) * ((n + 1 : ℕ) : R) =
      ((r + 1 : ℕ) : R) * (((n + (r + 1)).choose (r + 1) : ℕ) : R) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, hid]
  have hidx : n + 1 + r = n + (r + 1) := by omega
  have hcast : ((n : R) + 1) = ((n + 1 : ℕ) : R) := by push_cast; rfl
  rw [hcast]
  calc
    (((n + 1 + r).choose r : ℕ) : R) * p.coeff (n + 1 + r) * ((n + 1 : ℕ) : R)
        = ((((n + 1 + r).choose r : ℕ) : R) * ((n + 1 : ℕ) : R)) * p.coeff (n + 1 + r) := by ring
    _ = (((r + 1 : ℕ) : R) * (((n + (r + 1)).choose (r + 1) : ℕ) : R)) * p.coeff (n + 1 + r) := by
        rw [hidR]
    _ = ((r + 1 : ℕ) : R) * ((((n + (r + 1)).choose (r + 1) : ℕ) : R) * p.coeff (n + (r + 1))) := by
        rw [hidx]; ring

lemma six_mul_hasse3 (p : Polynomial L) :
    (6 : Polynomial L) * hasse3 p = Polynomial.derivative^[3] p := by
  have h := hasseDeriv_iterate_derivative (R := L) 3 p
  rw [show (3 : ℕ).factorial = 6 by decide] at h
  rw [show (6 : Polynomial L) = Polynomial.C (6 : L) from (map_ofNat Polynomial.C 6).symm,
    ← Polynomial.smul_eq_C_mul]
  simpa [hasse3] using h

lemma derivative_hasse2_eq (p : Polynomial L) :
    (hasse2 p).derivative = (3 : Polynomial L) * hasse3 p := by
  have h := derivative_hasseDeriv (R := L) 2 p
  rw [show (3 : Polynomial L) = Polynomial.C (3 : L) from (map_ofNat Polynomial.C 3).symm,
    ← Polynomial.smul_eq_C_mul]
  simpa [hasse2, hasse3] using h

lemma derivative_hasse3_eq (p : Polynomial L) :
    (hasse3 p).derivative = (4 : Polynomial L) * Polynomial.hasseDeriv 4 p := by
  have h := derivative_hasseDeriv (R := L) 3 p
  rw [show (4 : Polynomial L) = Polynomial.C (4 : L) from (map_ofNat Polynomial.C 4).symm,
    ← Polynomial.smul_eq_C_mul]
  simpa [hasse3] using h

lemma twentyfour_mul_hasse4 (p : Polynomial L) :
    (24 : Polynomial L) * Polynomial.hasseDeriv 4 p = Polynomial.derivative^[4] p := by
  have h := hasseDeriv_iterate_derivative (R := L) 4 p
  rw [show (4 : ℕ).factorial = 24 by decide] at h
  rw [show (24 : Polynomial L) = Polynomial.C (24 : L) from (map_ofNat Polynomial.C 24).symm,
    ← Polynomial.smul_eq_C_mul]
  simpa using h

lemma three_ne_zero_baseField : (3 : BaseField) ≠ 0 := by
  simpa using natCast_ne_zero_baseField (r := 3) (by decide) (by unfold p7000; omega)

lemma six_ne_zero_baseField : (6 : BaseField) ≠ 0 := by
  simpa using natCast_ne_zero_baseField (r := 6) (by decide) (by unfold p7000; omega)

lemma twentyfour_ne_zero_baseField : (24 : BaseField) ≠ 0 := by
  simpa using natCast_ne_zero_baseField (r := 24) (by decide) (by unfold p7000; omega)

/-- Static 5-slot jet point `(p, p', p^{[2]}, p^{[3]}, 0) ∈ BaseField^5` of a polynomial `p : L[X]`. -/
def polyJetPoint5 (p : Polynomial L) : Fin 5 → BaseField :=
  let ι := algebraMap (Polynomial L) BaseField
  ![ι p, ι p.derivative, ι (hasse2 p), ι (hasse3 p), 0]

/-- Dynamic Order-3 jet point `(sL, sL', sL^{[2]}, sL^{[3]}, z_γ) ∈ BaseField^5`. -/
def jetPoint5 {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A M Γ) (γ : K) : Fin 5 → BaseField :=
  let ι := algebraMap (Polynomial L) BaseField
  let sL := liftPoly (F.scalar γ)
  ![ι sL, ι sL.derivative, ι (hasse2 sL), ι (hasse3 sL), ι (Polynomial.C (algebraMap K L (M.label γ)))]

/-- Static Order-3 jet point `(sL, sL', sL^{[2]}, sL^{[3]}, 0) ∈ BaseField^5`. -/
def staticJetPoint5 {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A M Γ) (γ : K) : Fin 5 → BaseField :=
  polyJetPoint5 (liftPoly (F.scalar γ))

lemma jetPoint5_injOn {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A M Γ) : Set.InjOn (jetPoint5 M F) (Γ : Set K) := by
  intro a ha b hb heq
  have h0 := congrFun heq 0
  dsimp only [jetPoint5, Matrix.cons_val_zero] at h0
  have hL : liftPoly (F.scalar a) = liftPoly (F.scalar b) :=
    IsFractionRing.injective (Polynomial L) BaseField h0
  exact F.distinct ha hb (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL)

lemma staticJetPoint5_injOn {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A M Γ) : Set.InjOn (staticJetPoint5 M F) (Γ : Set K) := by
  intro a ha b hb heq
  have h0 := congrFun heq 0
  dsimp only [staticJetPoint5, polyJetPoint5, Matrix.cons_val_zero] at h0
  have hL : liftPoly (F.scalar a) = liftPoly (F.scalar b) :=
    IsFractionRing.injective (Polynomial L) BaseField h0
  exact F.distinct ha hb (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL)

lemma eval_emb4to5_jetPoint5 {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A M Γ) (γ : K) (f : Poly4) :
    MvPolynomial.eval (jetPoint5 M F γ) (emb4to5 f) = MvPolynomial.eval (jetPoint M F γ) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [emb4to5]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    fin_cases i <;> simp [emb4to5, jetPoint5, jetPoint]

lemma σB_jetPoint5_fixed {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A M Γ) {γ : K} (hγ : γ ∈ Γ) :
    σB (jetPoint5 M F γ 0) = jetPoint5 M F γ 0 ∧
    σB (jetPoint5 M F γ 1) = jetPoint5 M F γ 1 ∧
    σB (jetPoint5 M F γ 2) = jetPoint5 M F γ 2 ∧
    σB (jetPoint5 M F γ 3) = jetPoint5 M F γ 3 ∧
    σB (jetPoint5 M F γ 4) = (jetPoint5 M F γ 4) ^ p7000 := by
  have hfix : (liftPoly (F.scalar γ)).map (frobenius L K1.p) = liftPoly (F.scalar γ) := by
    rw [← K1_14.twist_lift]
    exact congrArg liftPoly (F.mark γ hγ).scalar_fixed
  have hfix' : (liftPoly (F.scalar γ)).map (σL : L →+* L) = liftPoly (F.scalar γ) := hfix
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [jetPoint5, Matrix.cons_val_zero, σB_algebraMap, hfix']
  · simp only [jetPoint5, Matrix.cons_val_one, Matrix.cons_val_zero, σB_algebraMap,
      ← Polynomial.derivative_map, hfix']
  · simp only [jetPoint5, Matrix.cons_val, σB_algebraMap, ← hasse2_map, hfix']
  · simp only [jetPoint5, Matrix.cons_val, σB_algebraMap, ← hasse3_map, hfix']
  · change σB (algebraMap (Polynomial L) BaseField (Polynomial.C (algebraMap K L (M.label γ)))) =
      (algebraMap (Polynomial L) BaseField (Polynomial.C (algebraMap K L (M.label γ)))) ^ p7000
    rw [σB_algebraMap, Polynomial.map_C, ← map_pow, ← Polynomial.C_pow]
    rfl

/-! ### Section 3: Five-Cap Combinatorics (`Cap5`, `Class5`, `Chamber5`, `HasCap5`, `exactCap5`) -/

/-- Order-3 four-parameter jet cap `(B, J, C, D)` enforcing
`a + b + c + d <= B`, `b + 2*c + 3*d <= J`, `c <= C`, `d <= D`. -/
abbrev Cap5 := ℕ × ℕ × ℕ × ℕ

/-- Order-3 polynomial class `(s, A)` pairing jet cap `s : Cap5` with parameter `z`-degree `A`. -/
abbrev Class5 := Cap5 × ℕ

/-- Order-3 nef chamber for `(B, J, C, D)`: `J <= B`. -/
def Chamber5 (s : Cap5) : Prop := s.2.1 ≤ s.1

def addCap5 (x y : Cap5) : Cap5 :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)

def scaleCap5 (n : ℕ) (x : Cap5) : Cap5 :=
  (n * x.1, n * x.2.1, n * x.2.2.1, n * x.2.2.2)

def addClass5 (x y : Class5) : Class5 := (addCap5 x.1 y.1, x.2 + y.2)
def scaleClass5 (n : ℕ) (x : Class5) : Class5 := (scaleCap5 n x.1, n * x.2)

def zeroCap5 : Cap5 := (0, 0, 0, 0)
/-- Unit chamber cap containing `1, Y, Z, E, W` (`B = 3, J = 3, C = 1, D = 1`). -/
def unitCap5 : Cap5 := (3, 3, 1, 1)
def zeroClass5 : Class5 := (zeroCap5, 0)
def unitClass5 : Class5 := (unitCap5, 1)

def UClass5 : Class5 := (zeroCap5, 1)
def J0Class5 : Class5 := (unitCap5, 0)
def Y0Class5 : Class5 := ((1, 0, 0, 0), 0)

def ray5_1 : Cap5 := (1, 0, 0, 0)
def ray5_2 : Cap5 := (1, 1, 0, 0)
def ray5_3 : Cap5 := (2, 2, 1, 0)
def ray5_4 : Cap5 := (3, 3, 1, 1)

def leCap5 (x y : Cap5) : Prop :=
  x.1 ≤ y.1 ∧ x.2.1 ≤ y.2.1 ∧ x.2.2.1 ≤ y.2.2.1 ∧ x.2.2.2 ≤ y.2.2.2

def leClass5 (x y : Class5) : Prop := leCap5 x.1 y.1 ∧ x.2 ≤ y.2

def maxCap5 (x y : Cap5) : Cap5 :=
  (max x.1 y.1, max x.2.1 y.2.1, max x.2.2.1 y.2.2.1, max x.2.2.2 y.2.2.2)

def maxClass5 (x y : Class5) : Class5 := (maxCap5 x.1 y.1, max x.2 y.2)

/-- Smallest `Chamber5` envelope above `(B, J, C, D)` preserving `(J, C, D)`. -/
def env5 (s : Cap5) : Cap5 := (max s.1 s.2.1, s.2.1, s.2.2.1, s.2.2.2)

lemma chamber5_zero : Chamber5 zeroCap5 := by simp [Chamber5, zeroCap5]
lemma chamber5_unit : Chamber5 unitCap5 := by simp [Chamber5, unitCap5]
lemma chamber5_U : Chamber5 UClass5.1 := by simp [Chamber5, UClass5, zeroCap5]
lemma chamber5_J0 : Chamber5 J0Class5.1 := by simp [Chamber5, J0Class5, unitCap5]
lemma chamber5_Y0 : Chamber5 Y0Class5.1 := by simp [Chamber5, Y0Class5]
lemma chamber5_ray1 : Chamber5 ray5_1 := by simp [Chamber5, ray5_1]
lemma chamber5_ray2 : Chamber5 ray5_2 := by simp [Chamber5, ray5_2]
lemma chamber5_ray3 : Chamber5 ray5_3 := by simp [Chamber5, ray5_3]
lemma chamber5_ray4 : Chamber5 ray5_4 := by simp [Chamber5, ray5_4]

lemma chamber5_add {x y : Cap5} (hx : Chamber5 x) (hy : Chamber5 y) :
    Chamber5 (addCap5 x y) :=
  Nat.add_le_add hx hy

lemma chamber5_scale {x : Cap5} (hx : Chamber5 x) (n : ℕ) :
    Chamber5 (scaleCap5 n x) :=
  Nat.mul_le_mul_left n hx

lemma chamber5_max {x y : Cap5} (hx : Chamber5 x) (hy : Chamber5 y) :
    Chamber5 (maxCap5 x y) := by
  unfold Chamber5 maxCap5 at *; dsimp only at *; omega

lemma chamber5_env5 (s : Cap5) : Chamber5 (env5 s) := le_max_right _ _

lemma leCap5_env5 (s : Cap5) : leCap5 s (env5 s) :=
  ⟨le_max_left _ _, le_rfl, le_rfl, le_rfl⟩

lemma env5_eq_self {s : Cap5} (hs : Chamber5 s) : env5 s = s := by
  rcases s with ⟨b, j, c, d⟩
  unfold Chamber5 at hs
  unfold env5
  dsimp only at hs ⊢
  rw [max_eq_left hs]

lemma env5_le_of_le {x y : Cap5} (hxy : leCap5 x y) (hy : Chamber5 y) :
    leCap5 (env5 x) y := by
  refine ⟨max_le hxy.1 (hxy.2.1.trans hy), hxy.2.1, hxy.2.2.1, hxy.2.2.2⟩

lemma env5_mono {x y : Cap5} (hxy : leCap5 x y) : leCap5 (env5 x) (env5 y) :=
  ⟨max_le_max hxy.1 hxy.2.1, hxy.2.1, hxy.2.2.1, hxy.2.2.2⟩

lemma env5_add_le (x y : Cap5) : leCap5 (env5 (addCap5 x y)) (addCap5 (env5 x) (env5 y)) := by
  rcases x with ⟨b1, j1, c1, d1⟩; rcases y with ⟨b2, j2, c2, d2⟩
  unfold leCap5 env5 addCap5; dsimp only; omega

lemma env5_scale (n : ℕ) (x : Cap5) : env5 (scaleCap5 n x) = scaleCap5 n (env5 x) := by
  rcases x with ⟨b, j, c, d⟩
  unfold env5 scaleCap5; dsimp only
  rw [Nat.mul_max_mul_left]

lemma leCap5_refl (x : Cap5) : leCap5 x x := ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩

lemma leCap5_trans {x y z : Cap5} (h1 : leCap5 x y) (h2 : leCap5 y z) : leCap5 x z :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩

lemma leClass5_refl (x : Class5) : leClass5 x x := ⟨leCap5_refl x.1, le_rfl⟩

lemma leClass5_trans {x y z : Class5} (h1 : leClass5 x y) (h2 : leClass5 y z) : leClass5 x z :=
  ⟨leCap5_trans h1.1 h2.1, h1.2.trans h2.2⟩

lemma leClass5_mk {b1 j1 c1 d1 a1 b2 j2 c2 d2 a2 : ℕ}
    (hb : b1 ≤ b2) (hj : j1 ≤ j2) (hc : c1 ≤ c2) (hd : d1 ≤ d2) (ha : a1 ≤ a2) :
    leClass5 ((b1, j1, c1, d1), a1) ((b2, j2, c2, d2), a2) :=
  ⟨⟨hb, hj, hc, hd⟩, ha⟩

lemma leCap5_max_left (x y : Cap5) : leCap5 x (maxCap5 x y) :=
  ⟨le_max_left _ _, le_max_left _ _, le_max_left _ _, le_max_left _ _⟩

lemma leCap5_max_right (x y : Cap5) : leCap5 y (maxCap5 x y) :=
  ⟨le_max_right _ _, le_max_right _ _, le_max_right _ _, le_max_right _ _⟩

lemma leClass5_max_left (x y : Class5) : leClass5 x (maxClass5 x y) :=
  ⟨leCap5_max_left x.1 y.1, le_max_left _ _⟩

lemma leClass5_max_right (x y : Class5) : leClass5 y (maxClass5 x y) :=
  ⟨leCap5_max_right x.1 y.1, le_max_right _ _⟩

/-! ### Support Sets and `HasCap5` -/

/-- Four-variable Order-3 jet monomial support `(a, b, c, d)` for `(Y, Z, E, W)`. -/
def Support5Cap4 (B J C D : ℕ) : Set (Fin 4 →₀ ℕ) :=
  {m | m 0 + m 1 + m 2 + m 3 ≤ B ∧ m 1 + 2 * m 2 + 3 * m 3 ≤ J ∧ m 2 ≤ C ∧ m 3 ≤ D}

/-- Five-variable Order-3 jet monomial support `(a, b, c, d, e)` for `(Y, Z, E, W, z)`. -/
def Support5Cap (B J C D A : ℕ) : Set (Fin 5 →₀ ℕ) :=
  {m | m 4 ≤ A ∧ m 0 + m 1 + m 2 + m 3 ≤ B ∧ m 1 + 2 * m 2 + 3 * m 3 ≤ J ∧ m 2 ≤ C ∧ m 3 ≤ D}

/-- Unclipped two-parameter `(B, J)` Order-3 jet support on `Fin 4`. -/
def Support5BJ4 (B J : ℕ) : Set (Fin 4 →₀ ℕ) :=
  {m | m 0 + m 1 + m 2 + m 3 ≤ B ∧ m 1 + 2 * m 2 + 3 * m 3 ≤ J}

/-- Unclipped two-parameter `(B, J, A)` Order-3 jet support on `Fin 5`. -/
def Support5BJ (B J A : ℕ) : Set (Fin 5 →₀ ℕ) :=
  {m | m 4 ≤ A ∧ m 0 + m 1 + m 2 + m 3 ≤ B ∧ m 1 + 2 * m 2 + 3 * m 3 ≤ J}

lemma Support5Cap4_subset_BJ4 (B J C D : ℕ) : Support5Cap4 B J C D ⊆ Support5BJ4 B J :=
  fun _ hm => ⟨hm.1, hm.2.1⟩

lemma Support5Cap_subset_BJ (B J C D A : ℕ) : Support5Cap B J C D A ⊆ Support5BJ B J A :=
  fun _ hm => ⟨hm.1, hm.2.1, hm.2.2.1⟩

lemma Support5Cap4_eq_BJ4_of_le {B J C D : ℕ} (hC : J / 2 ≤ C) (hD : J / 3 ≤ D) :
    Support5Cap4 B J C D = Support5BJ4 B J := by
  ext m
  simp only [Support5Cap4, Support5BJ4, Set.mem_ofPred_eq]
  constructor
  · intro h; exact ⟨h.1, h.2.1⟩
  · intro h; exact ⟨h.1, h.2, by omega, by omega⟩

lemma Support5Cap_eq_BJ_of_le {B J C D A : ℕ} (hC : J / 2 ≤ C) (hD : J / 3 ≤ D) :
    Support5Cap B J C D A = Support5BJ B J A := by
  ext m
  simp only [Support5Cap, Support5BJ, Set.mem_ofPred_eq]
  constructor
  · intro h; exact ⟨h.1, h.2.1, h.2.2.1⟩
  · intro h; exact ⟨h.1, h.2.1, h.2.2, by omega, by omega⟩

lemma zero_mem_Support5Cap4 (B J C D : ℕ) : (0 : Fin 4 →₀ ℕ) ∈ Support5Cap4 B J C D := by
  simp [Support5Cap4]

lemma zero_mem_Support5Cap (B J C D A : ℕ) : (0 : Fin 5 →₀ ℕ) ∈ Support5Cap B J C D A := by
  simp [Support5Cap]

lemma zero_mem_Support5BJ4 (B J : ℕ) : (0 : Fin 4 →₀ ℕ) ∈ Support5BJ4 B J := by
  simp [Support5BJ4]

lemma zero_mem_Support5BJ (B J A : ℕ) : (0 : Fin 5 →₀ ℕ) ∈ Support5BJ B J A := by
  simp [Support5BJ]

lemma Support5BJ4_finite (B J : ℕ) : (Support5BJ4 B J).Finite := by
  refine (Finsupp.finite_of_degree_le B).subset fun m hm => ?_
  change m.degree ≤ B
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_four]
  exact hm.1

lemma Support5Cap4_finite (B J C D : ℕ) : (Support5Cap4 B J C D).Finite :=
  (Support5BJ4_finite B J).subset (Support5Cap4_subset_BJ4 B J C D)

lemma Support5BJ_finite (B J A : ℕ) : (Support5BJ B J A).Finite := by
  refine (Finsupp.finite_of_degree_le (B + A)).subset fun m hm => ?_
  change m.degree ≤ B + A
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_five]
  have h1 := hm.1
  have h2 := hm.2.1
  omega

lemma Support5Cap_finite (B J C D A : ℕ) : (Support5Cap B J C D A).Finite :=
  (Support5BJ_finite B J A).subset (Support5Cap_subset_BJ B J C D A)

instance instFiniteSupport5BJ4 (B J : ℕ) : Finite (Support5BJ4 B J) :=
  (Support5BJ4_finite B J).to_subtype

instance instFiniteSupport5Cap4 (B J C D : ℕ) : Finite (Support5Cap4 B J C D) :=
  (Support5Cap4_finite B J C D).to_subtype

instance instFiniteSupport5BJ (B J A : ℕ) : Finite (Support5BJ B J A) :=
  (Support5BJ_finite B J A).to_subtype

instance instFiniteSupport5Cap (B J C D A : ℕ) : Finite (Support5Cap B J C D A) :=
  (Support5Cap_finite B J C D A).to_subtype

lemma Support5Cap_mono {B1 J1 C1 D1 A1 B2 J2 C2 D2 A2 : ℕ}
    (hB : B1 ≤ B2) (hJ : J1 ≤ J2) (hC : C1 ≤ C2) (hD : D1 ≤ D2) (hA : A1 ≤ A2) :
    Support5Cap B1 J1 C1 D1 A1 ⊆ Support5Cap B2 J2 C2 D2 A2 := by
  intro m hm
  exact ⟨hm.1.trans hA, hm.2.1.trans hB, hm.2.2.1.trans hJ, hm.2.2.2.1.trans hC, hm.2.2.2.2.trans hD⟩

lemma Support5BJ_mono {B1 J1 A1 B2 J2 A2 : ℕ}
    (hB : B1 ≤ B2) (hJ : J1 ≤ J2) (hA : A1 ≤ A2) :
    Support5BJ B1 J1 A1 ⊆ Support5BJ B2 J2 A2 := by
  intro m hm
  exact ⟨hm.1.trans hA, hm.2.1.trans hB, hm.2.2.trans hJ⟩

/-- Order-3 five-cap support predicate on `Poly5s`. -/
def HasCap5 (P : Poly5s) (c : Class5) : Prop :=
  ∀ m ∈ P.support, m ∈ Support5Cap c.1.1 c.1.2.1 c.1.2.2.1 c.1.2.2.2 c.2

/-- Two-parameter `(B, J, A)` support predicate on `Poly5s`. -/
def HasCap5BJ (P : Poly5s) (B J A : ℕ) : Prop :=
  ∀ m ∈ P.support, m ∈ Support5BJ B J A

lemma hasCap5_to_BJ {P : Poly5s} {c : Class5} (hP : HasCap5 P c) :
    HasCap5BJ P c.1.1 c.1.2.1 c.2 :=
  fun m hm => Support5Cap_subset_BJ _ _ _ _ _ (hP m hm)

lemma hasCap5_mono {P : Poly5s} {c1 c2 : Class5} (h : leClass5 c1 c2) (hP : HasCap5 P c1) :
    HasCap5 P c2 :=
  fun m hm => Support5Cap_mono h.1.1 h.1.2.1 h.1.2.2.1 h.1.2.2.2 h.2 (hP m hm)

lemma hasCap5_zero (c : Class5) : HasCap5 0 c := by
  intro m hm; simp at hm

lemma hasCap5_C (c : Class5) (a : BaseField) : HasCap5 (MvPolynomial.C a) c := by
  intro m hm
  have hm0 : m = 0 := Finset.mem_singleton.mp (MvPolynomial.support_C_subset hm)
  subst hm0
  exact zero_mem_Support5Cap _ _ _ _ _

lemma hasCap5_neg {P : Poly5s} {c : Class5} (hP : HasCap5 P c) : HasCap5 (-P) c := by
  intro m hm; rw [MvPolynomial.support_neg] at hm; exact hP m hm

lemma hasCap5_add {P Q : Poly5s} {c : Class5} (hP : HasCap5 P c) (hQ : HasCap5 Q c) :
    HasCap5 (P + Q) c := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
  · exact hP m h1
  · exact hQ m h2

lemma hasCap5_sub {P Q : Poly5s} {c : Class5} (hP : HasCap5 P c) (hQ : HasCap5 Q c) :
    HasCap5 (P - Q) c := by
  rw [sub_eq_add_neg]; exact hasCap5_add hP (hasCap5_neg hQ)

lemma hasCap5_sum {ι : Type*} (s : Finset ι) (f : ι → Poly5s) {c : Class5}
    (hf : ∀ i ∈ s, HasCap5 (f i) c) : HasCap5 (∑ i ∈ s, f i) c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasCap5_zero c
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact hasCap5_add (hf i (Finset.mem_insert_self _ _))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma hasCap5_C_mul (a : BaseField) {P : Poly5s} {c : Class5} (hP : HasCap5 P c) :
    HasCap5 (MvPolynomial.C a * P) c := by
  intro m hm
  rw [← MvPolynomial.smul_eq_C_mul] at hm
  exact hP m (MvPolynomial.support_smul hm)

lemma hasCap5_mul {P Q : Poly5s} {c1 c2 : Class5} (hP : HasCap5 P c1) (hQ : HasCap5 Q c2) :
    HasCap5 (P * Q) (addClass5 c1 c2) := by
  intro m hm
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul P Q hm)
  have ha' := hP a ha
  have hb' := hQ b hb
  simp only [Support5Cap, addClass5, addCap5, Set.mem_ofPred_eq, Finsupp.add_apply] at ha' hb' ⊢
  omega

lemma hasCap5_pow {P : Poly5s} {c : Class5} (hP : HasCap5 P c) (n : ℕ) :
    HasCap5 (P ^ n) (scaleClass5 n c) := by
  induction n with
  | zero => simpa [scaleClass5, scaleCap5, zeroClass5, zeroCap5] using hasCap5_C zeroClass5 1
  | succ n ih =>
    rw [pow_succ]
    have hmul := hasCap5_mul ih hP
    have heq : addClass5 (scaleClass5 n c) c = scaleClass5 (n + 1) c := by
      rcases c with ⟨⟨b, j, c', d⟩, a⟩
      simp [addClass5, addCap5, scaleClass5, scaleCap5, Nat.succ_mul]
    rwa [heq] at hmul

lemma hasCap5_X_0 : HasCap5 (MvPolynomial.X (0 : Fin 5)) Y0Class5 := by
  intro m hm
  have h : m = Finsupp.single 0 1 := by simpa [MvPolynomial.support_X] using hm
  subst h; simp [Support5Cap, Y0Class5]

lemma hasCap5_X_1 : HasCap5 (MvPolynomial.X (1 : Fin 5)) ((1, 1, 0, 0), 0) := by
  intro m hm
  have h : m = Finsupp.single 1 1 := by simpa [MvPolynomial.support_X] using hm
  subst h; simp [Support5Cap]

lemma hasCap5_X_2 : HasCap5 (MvPolynomial.X (2 : Fin 5)) ((1, 2, 1, 0), 0) := by
  intro m hm
  have h : m = Finsupp.single 2 1 := by simpa [MvPolynomial.support_X] using hm
  subst h; simp [Support5Cap]

lemma hasCap5_X_3 : HasCap5 (MvPolynomial.X (3 : Fin 5)) ((1, 3, 0, 1), 0) := by
  intro m hm
  have h : m = Finsupp.single 3 1 := by simpa [MvPolynomial.support_X] using hm
  subst h; simp [Support5Cap]

lemma hasCap5_X_4 : HasCap5 (MvPolynomial.X (4 : Fin 5)) UClass5 := by
  intro m hm
  have h : m = Finsupp.single 4 1 := by simpa [MvPolynomial.support_X] using hm
  subst h; simp [Support5Cap, UClass5, zeroCap5]

lemma hasCap5_pderiv {P : Poly5s} {c : Class5} (hP : HasCap5 P c) (i : Fin 5) :
    HasCap5 (MvPolynomial.pderiv i P) c := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  have hne : m + Finsupp.single i 1 ∈ P.support :=
    MvPolynomial.mem_support_iff.mpr fun h0 => hm (by simp [h0])
  have hx := hP _ hne
  simp only [Support5Cap, Set.mem_ofPred_eq, Finsupp.add_apply] at hx ⊢
  omega

/-- A polynomial in `Poly5s` is `z`-free if slot `4 = z` does not appear in its support. -/
def IsZFree5 (f : Poly5s) : Prop := ∀ m ∈ f.support, m 4 = 0

/-- A polynomial in `Poly5s` is `W`-free if slot `3 = W` does not appear in its support. -/
def IsWFree5 (f : Poly5s) : Prop := ∀ m ∈ f.support, m 3 = 0

lemma isZFree5_of_hasCap5 {P : Cap5} {f : Poly5s} (hf : HasCap5 f (P, 0)) : IsZFree5 f :=
  fun m hm => Nat.eq_zero_of_le_zero (hf m hm).1

lemma isWFree5_of_hasCap5 {B J C A : ℕ} {f : Poly5s} (hf : HasCap5 f ((B, J, C, 0), A)) :
    IsWFree5 f :=
  fun m hm => Nat.eq_zero_of_le_zero (hf m hm).2.2.2.2

lemma isZFree5_zero : IsZFree5 0 := by intro m hm; simp at hm
lemma isZFree5_C (c : BaseField) : IsZFree5 (MvPolynomial.C c) := by
  intro m hm
  have h := Finset.mem_singleton.mp (MvPolynomial.support_C_subset hm)
  subst h; rfl

lemma isZFree5_add {f g : Poly5s} (hf : IsZFree5 f) (hg : IsZFree5 g) : IsZFree5 (f + g) := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hf m h
  · exact hg m h

lemma isZFree5_neg {f : Poly5s} (hf : IsZFree5 f) : IsZFree5 (-f) := by
  intro m hm; rw [MvPolynomial.support_neg] at hm; exact hf m hm

lemma isZFree5_sub {f g : Poly5s} (hf : IsZFree5 f) (hg : IsZFree5 g) : IsZFree5 (f - g) := by
  rw [sub_eq_add_neg]; exact isZFree5_add hf (isZFree5_neg hg)

lemma isZFree5_mul {f g : Poly5s} (hf : IsZFree5 f) (hg : IsZFree5 g) : IsZFree5 (f * g) := by
  intro m hm
  obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
  simp [hf m1 hm1, hg m2 hm2]

lemma isZFree5_pow {f : Poly5s} (hf : IsZFree5 f) (r : ℕ) : IsZFree5 (f ^ r) := by
  induction r with
  | zero => simpa using isZFree5_C 1
  | succ r ih => rw [pow_succ]; exact isZFree5_mul ih hf

lemma isZFree5_pderiv {f : Poly5s} (hf : IsZFree5 f) (j : Fin 5) :
    IsZFree5 (MvPolynomial.pderiv j f) := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  have hne : m + Finsupp.single j 1 ∈ f.support :=
    MvPolynomial.mem_support_iff.mpr fun h0 => hm (by simp [h0])
  have h4 := hf _ hne
  simp only [Finsupp.add_apply] at h4
  omega

lemma isWFree5_emb4to5 (f : Poly4) : IsWFree5 (emb4to5 f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    intro m hm
    rw [show emb4to5 (MvPolynomial.C c) = MvPolynomial.C c by simp [emb4to5]] at hm
    have h := Finset.mem_singleton.mp (MvPolynomial.support_C_subset hm)
    subst h; rfl
  | add p q hp hq =>
    intro m hm
    rw [map_add] at hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
    · exact hp m h
    · exact hq m h
  | mul_X p i hp =>
    intro m hm
    rw [map_mul] at hm
    obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
    have h2 : m2 3 = 0 := by
      fin_cases i <;>
        (simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          emb4to5_X0, emb4to5_X1, emb4to5_X2, emb4to5_X3, MvPolynomial.support_X,
          Finset.mem_singleton] at hm2; subst hm2; simp)
    simp [hp m1 hm1, h2]

lemma hasCap5_of_emb4to5 {c : Class4} {f : Poly4} (hf : HasCap4 f c) :
    HasCap5 (emb4to5 f) ((c.1.1, c.1.2.2.2, c.1.2.2.1, 0), c.2) := by
  intro m hm
  have hsup : ∀ q : Poly4, HasCap4 q c →
      ∀ m' ∈ (emb4to5 q).support, m' ∈ Support5Cap c.1.1 c.1.2.2.2 c.1.2.2.1 0 c.2 := by
    intro q hq
    rw [← q.support_sum_monomial_coeff, map_sum]
    intro m' hm'
    obtain ⟨k, hk, hmk⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm')
    have hk' := hq k hk
    have hmon : emb4to5 (MvPolynomial.monomial k (q.coeff k)) =
        MvPolynomial.monomial
          (Finsupp.single (0 : Fin 5) (k 0) + Finsupp.single 1 (k 1) +
            Finsupp.single 2 (k 2) + Finsupp.single 4 (k 3)) (q.coeff k) := by
      unfold emb4to5
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
        Fin.prod_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
        MvPolynomial.C_mul_monomial, mul_one, add_assoc]
    rw [hmon] at hmk
    have hmEq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmk)
    subst hmEq
    simp only [Support5Cap, Set.mem_ofPred_eq, Finsupp.add_apply, Finsupp.single_apply,
      Fin.reduceEq, ite_true, ite_false, add_zero, zero_add]
    exact ⟨hk'.1, hk'.2.2.2.2, by simpa using hk'.2.2.2.1, hk'.2.1, le_rfl⟩
  exact hsup f hf m hm

/-! ### Exact Multiplicative Raw Cap (`rawCap5`) and Chamber Cap (`exactCap5`) -/

/-- Exact raw Order-3 monomial suprema `(sup(a+b+c+d), sup(b+2c+3d), sup(c), sup(d))`.
Strictly additive under multiplication over `BaseField`. -/
def rawCap5 (f : Poly5s) : Cap5 :=
  (f.support.sup fun m => m 0 + m 1 + m 2 + m 3,
   f.support.sup fun m => m 1 + 2 * m 2 + 3 * m 3,
   f.support.sup fun m => m 2,
   f.support.sup fun m => m 3)

/-- Exact chamber Order-3 cap `env5 (rawCap5 f)`, always satisfying `Chamber5`. -/
def exactCap5 (f : Poly5s) : Cap5 := env5 (rawCap5 f)

/-- Exact raw class `(rawCap5 f, f.degreeOf 4)`. -/
def rawClass5 (f : Poly5s) : Class5 := (rawCap5 f, f.degreeOf 4)

/-- Exact chamber class `(exactCap5 f, f.degreeOf 4)`. -/
def exactClass5 (f : Poly5s) : Class5 := (exactCap5 f, f.degreeOf 4)

lemma chamber5_exactCap5 (f : Poly5s) : Chamber5 (exactCap5 f) :=
  chamber5_env5 (rawCap5 f)

lemma rawCap5_invariants (f : Poly5s) :
    (rawCap5 f).2.1 ≤ 3 * (rawCap5 f).1 ∧
    2 * (rawCap5 f).2.2.1 ≤ (rawCap5 f).2.1 ∧
    3 * (rawCap5 f).2.2.2 ≤ (rawCap5 f).2.1 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold rawCap5; dsimp only
    rw [Finset.sup_le_iff]
    intro m hm
    have h1 : m 0 + m 1 + m 2 + m 3 ≤ f.support.sup (fun s : Fin 5 →₀ ℕ => s 0 + s 1 + s 2 + s 3) :=
      Finset.le_sup (f := fun s : Fin 5 →₀ ℕ => s 0 + s 1 + s 2 + s 3) hm
    omega
  · unfold rawCap5; dsimp only
    rcases f.support.eq_empty_or_nonempty with hemp | hne
    · simp [hemp]
    · obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup' hne (fun s : Fin 5 →₀ ℕ => s 2)
      rw [← Finset.sup'_eq_sup hne, hmax]
      have h1 := Finset.le_sup (f := fun s : Fin 5 →₀ ℕ => s 1 + 2 * s 2 + 3 * s 3) hm
      omega
  · unfold rawCap5; dsimp only
    rcases f.support.eq_empty_or_nonempty with hemp | hne
    · simp [hemp]
    · obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup' hne (fun s : Fin 5 →₀ ℕ => s 3)
      rw [← Finset.sup'_eq_sup hne, hmax]
      have h1 := Finset.le_sup (f := fun s : Fin 5 →₀ ℕ => s 1 + 2 * s 2 + 3 * s 3) hm
      omega

lemma hasCap5_rawClass5 (f : Poly5s) : HasCap5 f (rawClass5 f) := by
  intro m hm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [rawClass5, MvPolynomial.degreeOf_eq_sup]
    exact Finset.le_sup (f := fun s : Fin 5 →₀ ℕ => s 4) hm
  · exact Finset.le_sup (f := fun s : Fin 5 →₀ ℕ => s 0 + s 1 + s 2 + s 3) hm
  · exact Finset.le_sup (f := fun s : Fin 5 →₀ ℕ => s 1 + 2 * s 2 + 3 * s 3) hm
  · exact Finset.le_sup (f := fun s : Fin 5 →₀ ℕ => s 2) hm
  · exact Finset.le_sup (f := fun s : Fin 5 →₀ ℕ => s 3) hm

lemma hasCap5_rawCap5 {f : Poly5s} (hfZ : IsZFree5 f) : HasCap5 f (rawCap5 f, 0) := by
  intro m hm
  have h := hasCap5_rawClass5 f m hm
  exact ⟨le_of_eq (hfZ m hm), h.2⟩

lemma hasCap5_exactCap5 {f : Poly5s} (hfZ : IsZFree5 f) : HasCap5 f (exactCap5 f, 0) :=
  hasCap5_mono (c1 := (rawCap5 f, 0)) (c2 := (exactCap5 f, 0))
    ⟨leCap5_env5 (rawCap5 f), le_rfl⟩ (hasCap5_rawCap5 hfZ)

lemma hasCap5_exactClass5 (f : Poly5s) : HasCap5 f (exactClass5 f) :=
  hasCap5_mono (c1 := rawClass5 f) (c2 := exactClass5 f)
    ⟨leCap5_env5 (rawCap5 f), le_rfl⟩ (hasCap5_rawClass5 f)

lemma leCap5_rawCap5_of_hasCap5 {c : Class5} {f : Poly5s} (hf : HasCap5 f c) :
    leCap5 (rawCap5 f) c.1 :=
  ⟨Finset.sup_le fun m hm => (hf m hm).2.1,
   Finset.sup_le fun m hm => (hf m hm).2.2.1,
   Finset.sup_le fun m hm => (hf m hm).2.2.2.1,
   Finset.sup_le fun m hm => (hf m hm).2.2.2.2⟩

lemma leClass5_rawClass5_of_hasCap5 {c : Class5} {f : Poly5s} (hf : HasCap5 f c) :
    leClass5 (rawClass5 f) c :=
  ⟨leCap5_rawCap5_of_hasCap5 hf, by
    rw [rawClass5, MvPolynomial.degreeOf_eq_sup]
    exact Finset.sup_le fun m hm => (hf m hm).1⟩

lemma leCap5_exactCap5_of_hasCap5 {c : Class5} {f : Poly5s} (hc : Chamber5 c.1) (hf : HasCap5 f c) :
    leCap5 (exactCap5 f) c.1 :=
  env5_le_of_le (leCap5_rawCap5_of_hasCap5 hf) hc

lemma rawCap5_one : rawCap5 (1 : Poly5s) = zeroCap5 := by
  classical
  unfold rawCap5 zeroCap5
  have h1 : (1 : Poly5s).support = {0} := by
    rw [show (1 : Poly5s) = MvPolynomial.monomial 0 (1 : BaseField) from rfl,
      MvPolynomial.support_monomial, ite_eq_right one_ne_zero]
  simp [h1]

lemma exactCap5_one : exactCap5 (1 : Poly5s) = zeroCap5 := by
  simp [exactCap5, rawCap5_one, env5, zeroCap5]

lemma rawCap5_mul {f g : Poly5s} (hf : f ≠ 0) (hg : g ≠ 0) :
    rawCap5 (f * g) = addCap5 (rawCap5 f) (rawCap5 g) := by
  unfold rawCap5 addCap5
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · exact sup_weight_mul_field (fun m : Fin 5 →₀ ℕ => m 0 + m 1 + m 2 + m 3)
      (fun a b => by simp only [Finsupp.add_apply]; omega) hf hg
  · exact sup_weight_mul_field (fun m : Fin 5 →₀ ℕ => m 1 + 2 * m 2 + 3 * m 3)
      (fun a b => by simp only [Finsupp.add_apply]; omega) hf hg
  · exact sup_weight_mul_field (fun m : Fin 5 →₀ ℕ => m 2)
      (fun a b => by simp only [Finsupp.add_apply]) hf hg
  · exact sup_weight_mul_field (fun m : Fin 5 →₀ ℕ => m 3)
      (fun a b => by simp only [Finsupp.add_apply]) hf hg

lemma rawCap5_pow {f : Poly5s} (hf : f ≠ 0) (n : ℕ) :
    rawCap5 (f ^ n) = scaleCap5 n (rawCap5 f) := by
  induction n with
  | zero => simp [rawCap5_one, scaleCap5, zeroCap5]
  | succ n ih =>
    rw [pow_succ, rawCap5_mul (pow_ne_zero n hf) hf, ih]
    rcases rawCap5 f with ⟨b, j, c, d⟩
    simp [addCap5, scaleCap5, Nat.succ_mul]

lemma rawCap5_le_of_dvd {f g : Poly5s} (hg : g ≠ 0) (h : f ∣ g) :
    leCap5 (rawCap5 f) (rawCap5 g) := by
  obtain ⟨q, rfl⟩ := h
  have hf : f ≠ 0 := fun h0 => hg (by rw [h0, zero_mul])
  have hq : q ≠ 0 := fun h0 => hg (by rw [h0, mul_zero])
  rw [rawCap5_mul hf hq]
  unfold leCap5 addCap5
  exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _⟩

lemma exactCap5_mul_le {f g : Poly5s} (hf : f ≠ 0) (hg : g ≠ 0) :
    leCap5 (exactCap5 (f * g)) (addCap5 (exactCap5 f) (exactCap5 g)) := by
  unfold exactCap5
  rw [rawCap5_mul hf hg]
  exact env5_add_le _ _

lemma exactCap5_pow {f : Poly5s} (hf : f ≠ 0) (n : ℕ) :
    exactCap5 (f ^ n) = scaleCap5 n (exactCap5 f) := by
  unfold exactCap5
  rw [rawCap5_pow hf n, env5_scale]

lemma exactCap5_le_of_dvd {f g : Poly5s} (hg : g ≠ 0) (h : f ∣ g) :
    leCap5 (exactCap5 f) (exactCap5 g) :=
  env5_mono (rawCap5_le_of_dvd hg h)

/-! ### Section 4: Hasse `z`-Derivative, Frobenius Specialization, and `swapZVConj6` -/

/-- Extract the coefficient of `z^r = (X 4)^r` in `f : Poly5s` as a `z`-free `Poly5s`. -/
def zCoeff5 (r : ℕ) (f : Poly5s) : Poly5s :=
  ∑ m ∈ f.support.filter (fun m => m 4 = r),
    MvPolynomial.monomial (m - Finsupp.single (4 : Fin 5) r) (f.coeff m)

lemma coeff_zCoeff5 (r : ℕ) (g : Poly5s) (m : Fin 5 →₀ ℕ) :
    (zCoeff5 r g).coeff m = if m 4 = 0 then g.coeff (m + Finsupp.single (4 : Fin 5) r) else 0 := by
  classical
  unfold zCoeff5
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases hm4 : m 4 = 0
  · rw [ite_eq_left hm4]
    by_cases hmem : m + Finsupp.single (4 : Fin 5) r ∈ g.support
    · have hflt : m + Finsupp.single (4 : Fin 5) r ∈ g.support.filter (fun k => k 4 = r) :=
        Finset.mem_filter.mpr ⟨hmem, by simp [hm4]⟩
      rw [Finset.sum_eq_single (m + Finsupp.single (4 : Fin 5) r)]
      · have hsub : m + Finsupp.single (4 : Fin 5) r - Finsupp.single (4 : Fin 5) r = m := by
          ext i; simp
        rw [hsub, ite_eq_left rfl]
      · intro b hb hne
        have hb4 : b 4 = r := (Finset.mem_filter.mp hb).2
        refine ite_eq_right fun heq => hne ?_
        ext i; by_cases hi : i = 4
        · subst hi; simp [hb4, hm4]
        · have := congrArg (fun s : Fin 5 →₀ ℕ => s i) heq; simpa [hi] using this
      · intro hnot; exact (hnot hflt).elim
    · rw [MvPolynomial.notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hb4 : b 4 = r := (Finset.mem_filter.mp hb).2
      refine ite_eq_right fun heq => hmem ?_
      have hb_eq : b = m + Finsupp.single (4 : Fin 5) r := by
        ext i; by_cases hi : i = 4
        · subst hi; simp [hb4, hm4]
        · have := congrArg (fun s : Fin 5 →₀ ℕ => s i) heq; simpa [hi] using this
      rw [← hb_eq]; exact (Finset.mem_filter.mp hb).1
  · rw [ite_eq_right hm4]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hb4 : b 4 = r := (Finset.mem_filter.mp hb).2
    refine ite_eq_right fun heq => hm4 ?_
    have := congrArg (fun s : Fin 5 →₀ ℕ => s 4) heq
    simp [hb4] at this; exact this.symm

lemma isZFree5_zCoeff5 (r : ℕ) (f : Poly5s) : IsZFree5 (zCoeff5 r f) := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, coeff_zCoeff5] at hm
  by_contra hne
  exact hm (ite_eq_right hne)

lemma hasCap5_zCoeff5 {C : Cap5} {A : ℕ} {f : Poly5s} (hf : HasCap5 f (C, A)) (r : ℕ) :
    HasCap5 (zCoeff5 r f) (C, 0) := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, coeff_zCoeff5] at hm
  have hm4 : m 4 = 0 := by by_contra hne; exact hm (ite_eq_right hne)
  rw [ite_eq_left hm4] at hm
  have hmem := hf _ (MvPolynomial.mem_support_iff.mpr hm)
  simp only [Support5Cap, Set.mem_ofPred_eq, Finsupp.add_apply, Finsupp.single_apply,
    Fin.reduceEq, ite_true, ite_false, add_zero] at hmem ⊢
  exact ⟨le_of_eq hm4, hmem.2.1, hmem.2.2.1, hmem.2.2.2.1, hmem.2.2.2.2⟩

lemma emb45_coeff_poly5EquivPolyZ (f : Poly5s) (i : ℕ) :
    emb45 ((poly5EquivPolyZ f).coeff i) = zCoeff5 i f := by
  revert i
  induction f using MvPolynomial.induction_on with
  | C c =>
    intro i
    ext m
    have hC : poly5EquivPolyZ (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
      simp [poly5EquivPolyZ]
    rw [hC, Polynomial.coeff_C, coeff_zCoeff5]
    by_cases hi : i = 0
    · subst hi
      rw [ite_eq_left rfl, show emb45 (MvPolynomial.C c) = MvPolynomial.C c by simp [emb45]]
      by_cases hm4 : m 4 = 0
      · simp [hm4]
      · rw [ite_eq_right hm4]
        have h0 : (0 : Fin 5 →₀ ℕ) ≠ m := fun h => hm4 (by rw [← h]; rfl)
        simp [MvPolynomial.coeff_C, h0]
    · rw [ite_eq_right hi, map_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      split_ifs with hm4
      · have h0 : (0 : Fin 5 →₀ ℕ) ≠ m + Finsupp.single 4 i := by
          intro h
          have h4 := congrArg (fun s : Fin 5 →₀ ℕ => s 4) h
          simp [hm4] at h4
          exact hi h4.symm
        simp [MvPolynomial.coeff_C, h0]
      · rfl
  | add a b ha hb =>
    intro i
    rw [map_add, Polynomial.coeff_add, map_add, ha i, hb i]
    ext m; simp [coeff_zCoeff5]; split_ifs <;> simp
  | mul_X a k ha =>
    intro i
    rw [map_mul]
    refine Fin.lastCases ?_ (fun j => ?_) k
    · have hx : poly5EquivPolyZ (MvPolynomial.X (Fin.last 4)) = Polynomial.X := by
        simp [poly5EquivPolyZ]
      rw [hx]
      cases i with
      | zero =>
        rw [Polynomial.coeff_mul_X_zero, map_zero]
        ext m
        rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, coeff_zCoeff5]
        split_ifs with hm4
        · rw [MvPolynomial.coeff_mul_X']
          have hnot : Fin.last 4 ∉ (m + Finsupp.single 4 0).support := by
            rw [Finsupp.mem_support_iff]; simp [hm4]
          rw [ite_eq_right hnot]
        · rfl
      | succ i =>
        rw [Polynomial.coeff_mul_X, ha i]
        ext m
        rw [coeff_zCoeff5, coeff_zCoeff5]
        split_ifs with hm4
        · rw [MvPolynomial.coeff_mul_X']
          have hmem : Fin.last 4 ∈ (m + Finsupp.single 4 (i + 1)).support := by
            rw [Finsupp.mem_support_iff]; simp [hm4]
          rw [ite_eq_left hmem]
          congr 1; ext t; by_cases ht : t = 4
          · subst ht; simp [hm4]
          · simp [ht]
        · rfl
    · have hx : poly5EquivPolyZ (MvPolynomial.X j.castSucc) = Polynomial.C (MvPolynomial.X j) := by
        fin_cases j <;> simp [poly5EquivPolyZ]
      rw [hx, Polynomial.coeff_mul_C, map_mul, ha i, emb45_X]
      ext m
      rw [MvPolynomial.coeff_mul_X', coeff_zCoeff5 (r := i) (g := a * MvPolynomial.X j.castSucc)]
      have hne4 : j.castSucc ≠ (4 : Fin 5) := Fin.castSucc_ne_last j
      by_cases hm4 : m 4 = 0
      · rw [ite_eq_left hm4, MvPolynomial.coeff_mul_X']
        have hmem_iff : j.castSucc ∈ m.support ↔ j.castSucc ∈ (m + Finsupp.single (4 : Fin 5) i).support := by
          simp [Finsupp.mem_support_iff, hne4]
        by_cases hj : j.castSucc ∈ m.support
        · rw [ite_eq_left hj, ite_eq_left (hmem_iff.mp hj), coeff_zCoeff5,
            ite_eq_left (by simp [hm4, hne4.symm])]
          congr 1; ext t
          by_cases ht : t = j.castSucc
          · subst ht
            simp [hne4]
          · simp [ht]
        · rw [ite_eq_right hj, ite_eq_right (fun h => hj (hmem_iff.mpr h))]
      · rw [ite_eq_right hm4]
        split_ifs with hj
        · rw [coeff_zCoeff5, ite_eq_right (by simp [hm4, hne4.symm])]
        · rfl

/-- `r`-th Hasse derivative with respect to `z = X 4` on `Poly5s`. -/
def hasseZ5 (r : ℕ) (f : Poly5s) : Poly5s :=
  poly5EquivPolyZ.symm (Polynomial.hasseDeriv r (poly5EquivPolyZ f))

lemma coeff_hasseZ5 (r : ℕ) (f : Poly5s) (m : Fin 5 →₀ ℕ) :
    (hasseZ5 r f).coeff m = (((m 4 + r).choose r : ℕ) : BaseField) *
      f.coeff (m + Finsupp.single (4 : Fin 5) r) := by
  have hz : ∀ g : Poly5s, ∀ k : ℕ, ∀ n : Fin 5 →₀ ℕ, n 4 = 0 →
      (zCoeff5 k g).coeff n = g.coeff (n + Finsupp.single 4 k) := fun g k n hn => by
    rw [coeff_zCoeff5, ite_eq_left hn]
  let n : Fin 5 →₀ ℕ := m - Finsupp.single (4 : Fin 5) (m 4)
  have hn4 : n 4 = 0 := by simp [n]
  have hm_eq : m = n + Finsupp.single (4 : Fin 5) (m 4) := by
    ext j; by_cases hj : j = 4
    · subst hj; simp [n]
    · simp [n, hj]
  have h1 : (hasseZ5 r f).coeff m = (zCoeff5 (m 4) (hasseZ5 r f)).coeff n := by
    rw [hz _ _ _ hn4, ← hm_eq]
  rw [h1, ← emb45_coeff_poly5EquivPolyZ, hasseZ5, AlgEquiv.apply_symm_apply,
    Polynomial.hasseDeriv_coeff, map_mul,
    show emb45 (((m 4 + r).choose r : ℕ) : Poly4_0) = MvPolynomial.C (((m 4 + r).choose r : ℕ) : BaseField) by
      rw [map_natCast, MvPolynomial.C_eq_natCast],
    emb45_coeff_poly5EquivPolyZ, MvPolynomial.coeff_C_mul, hz _ _ _ hn4]
  congr 2
  ext j; by_cases hj : j = 4
  · subst hj; simp [n]
  · simp [n, hj]

lemma zCoeff5_hasseZ5 (r i : ℕ) (f : Poly5s) :
    zCoeff5 i (hasseZ5 r f) = MvPolynomial.C (((i + r).choose r : ℕ) : BaseField) * zCoeff5 (i + r) f := by
  ext m
  rw [coeff_zCoeff5, MvPolynomial.coeff_C_mul, coeff_zCoeff5]
  split_ifs with hm4
  · rw [coeff_hasseZ5]
    have h4 : (m + Finsupp.single (4 : Fin 5) i) 4 = i := by simp [hm4]
    rw [h4, add_assoc, ← Finsupp.single_add]
  · rw [mul_zero]

lemma hasseZ5_zero (f : Poly5s) : hasseZ5 0 f = f := by
  simp [hasseZ5]

lemma hasseZ5_add (r : ℕ) (f g : Poly5s) : hasseZ5 r (f + g) = hasseZ5 r f + hasseZ5 r g := by
  simp [hasseZ5]

lemma hasseZ5_mul (r : ℕ) (f g : Poly5s) :
    hasseZ5 r (f * g) = ∑ k ∈ Finset.antidiagonal r, hasseZ5 k.1 f * hasseZ5 k.2 g := by
  unfold hasseZ5
  rw [map_mul, Polynomial.hasseDeriv_mul, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul]

lemma hasCap5_hasseZ5 {c : Class5} {f : Poly5s} (hf : HasCap5 f c) (r : ℕ) :
    HasCap5 (hasseZ5 r f) (c.1, c.2 - r) := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, coeff_hasseZ5] at hm
  have hmem : m + Finsupp.single (4 : Fin 5) r ∈ f.support :=
    MvPolynomial.mem_support_iff.mpr fun h0 => hm (by rw [h0, mul_zero])
  have hx := hf _ hmem
  simp only [Support5Cap, Set.mem_ofPred_eq, Finsupp.add_apply, Finsupp.single_apply,
    Fin.reduceEq, ite_true, ite_false, add_zero] at hx ⊢
  exact ⟨by omega, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2⟩

/-- Frobenius specialization `Poly6 →+* Poly5s` sending `v ↦ z^p7000 = (X 4)^p7000`. -/
def specFrob6 : Poly6 →+* Poly5s :=
  Polynomial.evalRingHom ((MvPolynomial.X (4 : Fin 5) : Poly5s) ^ p7000)

lemma specFrob6_C (f : Poly5s) : specFrob6 (Polynomial.C f) = f := by
  simp [specFrob6]

lemma specFrob6_X : specFrob6 Polynomial.X = (MvPolynomial.X (4 : Fin 5) : Poly5s) ^ p7000 := by
  simp [specFrob6]

lemma hasCap5_specFrob6 {C : Cap5} {A B : ℕ} {H : Poly6}
    (hdeg : H.natDegree ≤ B) (hcap : ∀ j, HasCap5 (H.coeff j) (C, A)) :
    HasCap5 (specFrob6 H) (C, A + B * p7000) := by
  rw [H.as_sum_range_C_mul_X_pow, map_sum]
  refine hasCap5_sum _ _ fun j hj => ?_
  rw [map_mul, map_pow, specFrob6_C, specFrob6_X, ← pow_mul]
  have hjle : j ≤ B := Nat.le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hdeg
  have hmul := hasCap5_mul (hcap j) (hasCap5_pow hasCap5_X_4 (p7000 * j))
  refine hasCap5_mono ?_ hmul
  rcases C with ⟨b, j0, c0, d0⟩
  simp only [leClass5, leCap5, addClass5, addCap5, scaleClass5, scaleCap5, UClass5, zeroCap5,
    mul_zero, add_zero, mul_one]
  exact ⟨⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, by nlinarith⟩

/-- Parameter-swap Frobenius conjugation `f(Y, Z, E, W, z) ↦ f^σ(Y, Z, E, W, v) ∈ Poly6`. -/
def swapZVConj6 : Poly5s →+* Poly6 :=
  (Polynomial.mapRingHom (emb45.toRingHom.comp (MvPolynomial.map (σB : BaseField →+* BaseField)))).comp
    poly5EquivPolyZ.toRingHom

lemma coeff_swapZVConj6 (f : Poly5s) (i : ℕ) :
    (swapZVConj6 f).coeff i = MvPolynomial.map (σB : BaseField →+* BaseField) (zCoeff5 i f) := by
  rw [swapZVConj6, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
    RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← emb45_coeff_poly5EquivPolyZ]
  suffices h : ∀ q : Poly4_0, emb45 (MvPolynomial.map (σB : BaseField →+* BaseField) q) =
      MvPolynomial.map (σB : BaseField →+* BaseField) (emb45 q) from h _
  intro q
  induction q using MvPolynomial.induction_on with
  | C c => simp [emb45]
  | add a b ha hb => simp [map_add, ha, hb]
  | mul_X a k ha =>
    rw [map_mul, map_mul, map_mul, map_mul, ha]
    fin_cases k <;> simp [emb45]

lemma swapZVConj6_hasCap5 {C : Cap5} {B : ℕ} {f : Poly5s} (hf : HasCap5 f (C, B)) :
    (swapZVConj6 f).natDegree ≤ B ∧ ∀ i, HasCap5 ((swapZVConj6 f).coeff i) (C, 0) := by
  constructor
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_swapZVConj6]
    suffices hz : zCoeff5 i f = 0 by rw [hz, map_zero]
    unfold zCoeff5
    refine Finset.sum_eq_zero fun m hm => ?_
    obtain ⟨hmf, hm4⟩ := Finset.mem_filter.mp hm
    have hle := (hf m hmf).1
    omega
  · intro i m hm
    rw [coeff_swapZVConj6] at hm
    have hm' := MvPolynomial.support_map_subset (σB : BaseField →+* BaseField) _ hm
    exact hasCap5_zCoeff5 hf i m hm'

lemma hasseDeriv_swapZVConj6 (r : ℕ) (f : Poly5s) :
    Polynomial.hasseDeriv r (swapZVConj6 f) = swapZVConj6 (hasseZ5 r f) := by
  ext i
  simp only [Polynomial.hasseDeriv_coeff, coeff_swapZVConj6, zCoeff5_hasseZ5,
    map_mul, map_natCast]

lemma aeval_jetPoint5_specFrob6_swapZVConj6 {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A M Γ) {γ : K} (hγ : γ ∈ Γ) (f : Poly5s) :
    MvPolynomial.aeval (jetPoint5 M F γ) (specFrob6 (swapZVConj6 f)) =
      σB (MvPolynomial.aeval (jetPoint5 M F γ) f) := by
  have ⟨h0, h1, h2, h3, h4⟩ := σB_jetPoint5_fixed M F hγ
  let lhs : Poly5s →+* BaseField :=
    ((MvPolynomial.aeval (jetPoint5 M F γ)).toRingHom.comp specFrob6).comp swapZVConj6
  let rhs : Poly5s →+* BaseField :=
    (σB : BaseField →+* BaseField).comp (MvPolynomial.aeval (jetPoint5 M F γ)).toRingHom
  change lhs f = rhs f
  have heq : lhs = rhs := by
    apply MvPolynomial.ringHom_ext'
    · ext c; simp [lhs, rhs, swapZVConj6, poly5EquivPolyZ, specFrob6, emb45]
    · intro i; fin_cases i
      · simp [lhs, rhs, swapZVConj6, poly5EquivPolyZ, specFrob6, emb45, h0]
      · simp [lhs, rhs, swapZVConj6, poly5EquivPolyZ, specFrob6, emb45, h1]
      · simp [lhs, rhs, swapZVConj6, poly5EquivPolyZ, specFrob6, emb45, h2]
      · simp [lhs, rhs, swapZVConj6, poly5EquivPolyZ, specFrob6, emb45, h3]
      · simp [lhs, rhs, swapZVConj6, poly5EquivPolyZ, specFrob6, h4]
  exact RingHom.congr_fun heq f

lemma pack6_swapZVConj6_eq_swapZV6_map (f : Poly5s) :
    pack6 BaseField (swapZVConj6 f) =
      swapZV6 (MvPolynomial.rename Fin.castSucc (MvPolynomial.map (σB : BaseField →+* BaseField) f)) := by
  let lhs : Poly5s →+* MvPolynomial (Fin 6) BaseField :=
    (pack6 BaseField).toRingHom.comp swapZVConj6
  let rhs : Poly5s →+* MvPolynomial (Fin 6) BaseField :=
    (swapZV6 : MvPolynomial (Fin 6) BaseField →+* MvPolynomial (Fin 6) BaseField).comp
      ((MvPolynomial.rename Fin.castSucc).toRingHom.comp (MvPolynomial.map (σB : BaseField →+* BaseField)))
  change lhs f = rhs f
  have heq : lhs = rhs := by
    apply MvPolynomial.ringHom_ext'
    · ext c
      simp [lhs, rhs, swapZVConj6, poly5EquivPolyZ, emb45, pack6, swapZV6]
    · intro k
      fin_cases k
      · simp [lhs, rhs, swapZVConj6, poly5EquivPolyZ, emb45, pack6, swapZV6]; decide
      · simp [lhs, rhs, swapZVConj6, poly5EquivPolyZ, emb45, pack6, swapZV6]; decide
      · simp [lhs, rhs, swapZVConj6, poly5EquivPolyZ, emb45, pack6, swapZV6]; decide
      · simp [lhs, rhs, swapZVConj6, poly5EquivPolyZ, emb45, pack6, swapZV6]; decide
      · simp [lhs, rhs, swapZVConj6, poly5EquivPolyZ, pack6, swapZV6]
  exact RingHom.congr_fun heq f

/-! ### Section 5: Order-3 `4*h` Pole-Drop `Spend3` and `orderCost3` -/

/-- Generic pole-drop expenditure function `t * m + (s - t * e) * (m / e)` matching
`ProofRectMetricFieldEdge7054.spend`. -/
def Spend3 (s t e m : ℕ) : ℕ :=
  t * m + (s - t * e) * (m / e)

/-- Order-3 pole-drop expenditure with `4 * h` per seed derivative (4th multiplicity). -/
def spend3Pole (tk h e m : ℕ) : ℕ :=
  Spend3 tk (4 * h) e m

/-- Order-3 step size `e_3 = max 1 (ceil((gap + 2 + h_hi) / (4 * h_lo)))`. -/
def step3 (gap h_lo h_hi : ℕ) : ℕ :=
  max 1 ((gap + 2 + h_hi + 4 * h_lo - 1) / (4 * h_lo))

/-- Order-3 total vanishing-order cost `tk * r + spend3Pole tk h e m` where
`tk = (gap + 2) + k_s * h` (`k_s = 0` for static/d0, `k_s = 1` for 1-seed/Suite). -/
def orderCost3 (gap k_s e m r h : ℕ) : ℕ :=
  let tk := gap + 2 + k_s * h
  tk * r + spend3Pole tk h e m

lemma Spend3_fits (s t : ℕ) {e d i j m : ℕ} (he : 0 < e) (h : e * d + i + j ≤ m) :
    s * d + t * (i + j) ≤ Spend3 s t e m := by
  have h1 : d ≤ m / e := (Nat.le_div_iff_mul_le he).mpr (by rw [mul_comm]; omega)
  have h2 := Nat.mul_le_mul_right d (show s ≤ t * e + (s - t * e) by omega)
  have h3 := Nat.mul_le_mul_left t (show e * d + (i + j) ≤ m by omega)
  rw [add_mul, mul_assoc] at h2
  rw [mul_add] at h3
  unfold Spend3
  have h4 := Nat.mul_le_mul_left (s - t * e) h1
  omega

lemma spend3Pole_fits (tk h : ℕ) {e d i j m : ℕ} (he : 0 < e) (hle : e * d + i + j ≤ m) :
    tk * d + (4 * h) * (i + j) ≤ spend3Pole tk h e m :=
  Spend3_fits tk (4 * h) he hle

lemma spend3Pole_eq_four_mul_of_le {tk h e m : ℕ} (hle : tk ≤ 4 * h * e) :
    spend3Pole tk h e m = 4 * h * m := by
  unfold spend3Pole Spend3
  rw [Nat.sub_eq_zero_of_le hle, zero_mul, add_zero]

lemma Spend3_mono_m (s t e : ℕ) {m1 m2 : ℕ} (hm : m1 ≤ m2) :
    Spend3 s t e m1 ≤ Spend3 s t e m2 := by
  unfold Spend3
  exact Nat.add_le_add (Nat.mul_le_mul_left t hm) (Nat.mul_le_mul_left _ (Nat.div_le_div_right hm))

lemma Spend3_mono_s (t e m : ℕ) {s1 s2 : ℕ} (hs : s1 ≤ s2) :
    Spend3 s1 t e m ≤ Spend3 s2 t e m := by
  unfold Spend3
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hs _)) _

lemma orderCost3_mono_m (gap k_s e r h : ℕ) {m1 m2 : ℕ} (hm : m1 ≤ m2) :
    orderCost3 gap k_s e m1 r h ≤ orderCost3 gap k_s e m2 r h := by
  unfold orderCost3 spend3Pole
  exact Nat.add_le_add_left (Spend3_mono_m _ _ _ hm) _

lemma orderCost3_mono_r (gap k_s e m h : ℕ) {r1 r2 : ℕ} (hr : r1 ≤ r2) :
    orderCost3 gap k_s e m r1 h ≤ orderCost3 gap k_s e m r2 h := by
  unfold orderCost3
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hr) _

lemma orderCost3_add_r (gap k_s e m r1 r2 h : ℕ) :
    orderCost3 gap k_s e m (r1 + r2) h =
      orderCost3 gap k_s e m r1 h + (gap + 2 + k_s * h) * r2 := by
  unfold orderCost3
  dsimp only
  rw [Nat.mul_add]
  omega

lemma orderCost3_fits {gap k_s e m r h d i j : ℕ} (he : 0 < e) (hle : e * d + i + j ≤ m) :
    (gap + 2 + k_s * h) * (r + d) + (4 * h) * (i + j) ≤ orderCost3 gap k_s e m r h := by
  unfold orderCost3
  dsimp only
  rw [Nat.mul_add, add_assoc]
  exact Nat.add_le_add_left (spend3Pole_fits _ h he hle) _

lemma step3_pos (gap h_lo h_hi : ℕ) : 0 < step3 gap h_lo h_hi :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

lemma step3_clears_pole {gap h_lo h_hi : ℕ} (hpos : 0 < h_lo) :
    gap + 2 + h_hi ≤ 4 * h_lo * step3 gap h_lo h_hi := by
  have h4 : 0 < 4 * h_lo := by omega
  have hle : (gap + 2 + h_hi + 4 * h_lo - 1) / (4 * h_lo) ≤ step3 gap h_lo h_hi :=
    le_max_right _ _
  have hdiv := Nat.div_add_mod (gap + 2 + h_hi + 4 * h_lo - 1) (4 * h_lo)
  have hmod := Nat.mod_lt (gap + 2 + h_hi + 4 * h_lo - 1) h4
  have hmul := Nat.mul_le_mul_left (4 * h_lo) hle
  omega

end
end Koala7065.QuadJetBase

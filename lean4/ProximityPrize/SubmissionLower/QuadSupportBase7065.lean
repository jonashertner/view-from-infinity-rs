import ProximityPrize.SubmissionLower.GraphSurface2InA4_7065

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

/-!
# Order-3 `A^3` Support-Chart Flow, Prolongation, and Evaluation (`QuadSupportBase7065.lean`)

Base definitions and algebraic identities for Step 3 (`QuadSupportTraj7065.lean` + `QuadSupport7065.lean`),
analyzing irreducible static Order-3 3-folds `R = a(Y, Z) * W - F(Y, Z, E)` (`2 <= rb, 3 <= rj <= 4`)
on their smooth chart `a != 0` inside `A^3` (`z`-free `Poly4`):

1. Two-parameter clipped cap `HasCap2D`, `Chamber4` embedding `supportCap4`, and divisor stability
   `hasCap2D_of_dvd`.
2. `A^3` flow derivation `flowA3`, prolongation `prolong3`, uniformly cleared derivatives
   `clearedDerivA3`, Taylor cut `cutA3`, and cleared coefficient numerator `coeffNumA3`, with
   exact cap bounds and telescoping flow identity `flowA3_cutA3`.
3. `W`-projection `dropW54`, extraction `extract_a_F` from `R : Poly5s`, exact jet evaluation
   identities on `polyJetPoint`, and polynomial Taylor identity `poly_taylor_eval_const`.
-/

namespace Koala7065.QuadSupport

open Polynomial MvPolynomial Finset
open K1 (I K node)
open K1_14 (L liftPoly)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 jetPoint)
open Koala7014.Bezout4Cap (Cap4 Class4 Chamber4 HasCap4 Support4Cap)
open Koala7000.StaticDiff (n7000 b7000 IsZFree isZFree_zero isZFree_C isZFree_add isZFree_neg
  isZFree_sub isZFree_mul isZFree_pow isZFree_pderiv polyJetPoint
  dX dX_mk dX_algebraMap dX_zero dX_one dX_C dX_add dX_mul dX_neg dX_sub dX_pow dX_eval
  dX_polyJetPoint_0 dX_polyJetPoint_1 dX_polyJetPoint_2 dX_polyJetPoint_3 two_mul_hasse2
  pderivX coeff_pderivX support_pderivX_subset pderivX_zero pderivX_C pderivX_X
  pderivX_add pderivX_neg pderivX_sub pderivX_mul isZFree_pderivX
  natCast_ne_zero_baseField two_ne_zero_baseField factorial_ne_zero_baseField)
open Koala7000.StaticSurface (sup_weight_mul_field)
open Koala7065.QuadJetBase (Poly5s Cap5 Class5 Chamber5 HasCap5 Support5Cap IsZFree5
  emb4to5 polyJetPoint5 six_ne_zero_baseField six_mul_hasse3)
open Koala7065.GraphSurface2InA4 (IsFree5 varCoeff5 coeff_varCoeff5
  isFree5_varCoeff5 isFree5_varCoeff5_of_isFree5 eq_sum_varCoeff5 varCoeff5_degreeOf_ne_zero
  embedL5 TrueWeightLT5)
open scoped Polynomial BigOperators

noncomputable section

local instance instCommRingPoly4SupportBase : CommRing Poly4 := inferInstance
local instance instCommRingPoly5sSupportBase : CommRing Poly5s := inferInstance

/-! ### Section 1: Two-Parameter Clipped Cap `HasCap2D` and `Chamber4` Embedding -/

/-- Two-parameter clipped cap on `z`-free `Poly4`: `m 3 = 0`, `m 0 + m 1 + m 2 <= D`, `m 1 + 2 * m 2 <= U`. -/
def HasCap2D (g : Poly4) (D U : ℕ) : Prop :=
  ∀ m ∈ g.support, m 3 = 0 ∧ m 0 + m 1 + m 2 ≤ D ∧ m 1 + 2 * m 2 ≤ U

/-- Smallest `Chamber4` cap `(max D U_e, U_e, U_e / 2, U_e)` (`U_e = 2 * ((U + 1) / 2)`) containing
all `HasCap2D _ D U` monomials. -/
def supportCap4 (D U : ℕ) : Cap4 :=
  let Ue := 2 * ((U + 1) / 2)
  (max D Ue, Ue, Ue / 2, Ue)

lemma chamber4_supportCap4 (D U : ℕ) : Chamber4 (supportCap4 D U) := by
  unfold Chamber4 supportCap4
  dsimp only
  omega

lemma isZFree_of_hasCap2D {g : Poly4} {D U : ℕ} (hg : HasCap2D g D U) : IsZFree g :=
  fun m hm => (hg m hm).1

lemma isZFree_ofNat (n : ℕ) : IsZFree (n : Poly4) := by
  rw [← MvPolynomial.C_eq_natCast]; exact isZFree_C _

lemma hasCap4_of_hasCap2D {g : Poly4} {D U : ℕ} (hg : HasCap2D g D U) :
    HasCap4 g (supportCap4 D U, 0) := by
  intro m hm
  obtain ⟨h3, hD, hU⟩ := hg m hm
  simp only [Support4Cap, supportCap4, Set.mem_ofPred_eq]
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

lemma hasCap2D_mono {g : Poly4} {D1 U1 D2 U2 : ℕ}
    (hD : D1 ≤ D2) (hU : U1 ≤ U2) (hg : HasCap2D g D1 U1) : HasCap2D g D2 U2 :=
  fun m hm => ⟨(hg m hm).1, (hg m hm).2.1.trans hD, (hg m hm).2.2.trans hU⟩

lemma hasCap2D_zero (D U : ℕ) : HasCap2D 0 D U := by
  intro m hm; simp at hm

lemma hasCap2D_C (c : BaseField) (D U : ℕ) : HasCap2D (MvPolynomial.C c) D U := by
  intro m hm
  have hm0 : m = 0 := Finset.mem_singleton.mp (MvPolynomial.support_C_subset hm)
  subst hm0; simp

lemma hasCap2D_X0 {D U : ℕ} (hD : 1 ≤ D) : HasCap2D (MvPolynomial.X 0) D U := by
  intro m hm
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
  subst hm; simp; omega

lemma hasCap2D_X1 {D U : ℕ} (hD : 1 ≤ D) (hU : 1 ≤ U) : HasCap2D (MvPolynomial.X 1) D U := by
  intro m hm
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
  subst hm; simp; omega

lemma hasCap2D_X2 {D U : ℕ} (hD : 1 ≤ D) (hU : 2 ≤ U) : HasCap2D (MvPolynomial.X 2) D U := by
  intro m hm
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
  subst hm; simp; omega

lemma hasCap2D_add {f g : Poly4} {D U : ℕ} (hf : HasCap2D f D U) (hg : HasCap2D g D U) :
    HasCap2D (f + g) D U := fun m hm => by
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hf m h
  · exact hg m h

lemma hasCap2D_neg {f : Poly4} {D U : ℕ} (hf : HasCap2D f D U) : HasCap2D (-f) D U := fun m hm => by
  rw [MvPolynomial.support_neg] at hm; exact hf m hm

lemma hasCap2D_sub {f g : Poly4} {D U : ℕ} (hf : HasCap2D f D U) (hg : HasCap2D g D U) :
    HasCap2D (f - g) D U := by
  rw [sub_eq_add_neg]; exact hasCap2D_add hf (hasCap2D_neg hg)

lemma hasCap2D_mul {f g : Poly4} {D1 U1 D2 U2 : ℕ}
    (hf : HasCap2D f D1 U1) (hg : HasCap2D g D2 U2) :
    HasCap2D (f * g) (D1 + D2) (U1 + U2) := fun m hm => by
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul f g hm)
  obtain ⟨ha3, haD, haU⟩ := hf a ha
  obtain ⟨hb3, hbD, hbU⟩ := hg b hb
  simp only [Finsupp.add_apply]; omega

lemma hasCap2D_C_mul (c : BaseField) {f : Poly4} {D U : ℕ} (hf : HasCap2D f D U) :
    HasCap2D (MvPolynomial.C c * f) D U := by
  simpa using hasCap2D_mul (hasCap2D_C c 0 0) hf

lemma hasCap2D_pow {f : Poly4} {D U : ℕ} (hf : HasCap2D f D U) :
    ∀ n : ℕ, HasCap2D (f ^ n) (n * D) (n * U)
  | 0 => by simpa using hasCap2D_C (1 : BaseField) 0 0
  | n + 1 => by
    rw [pow_succ, Nat.succ_mul, Nat.succ_mul]
    exact hasCap2D_mul (hasCap2D_pow hf n) hf

lemma hasCap2D_sum {ι : Type*} (s : Finset ι) (f : ι → Poly4) {D U : ℕ}
    (hf : ∀ i ∈ s, HasCap2D (f i) D U) : HasCap2D (∑ i ∈ s, f i) D U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasCap2D_zero D U
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hasCap2D_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma hasCap2D_of_dvd {P S : Poly4} {D U : ℕ} (hPne : P ≠ 0) (hP : HasCap2D P D U) (hdvd : S ∣ P) :
    HasCap2D S D U := by
  obtain ⟨Q, hQ⟩ := hdvd
  have hSne : S ≠ 0 := fun h0 => hPne (by rw [hQ, h0, zero_mul])
  have hQne : Q ≠ 0 := fun h0 => hPne (by rw [hQ, h0, mul_zero])
  have h3 : S.support.sup (fun m : Fin 4 →₀ ℕ => m 3) ≤ 0 := by
    have hmul := sup_weight_mul_field (fun m : Fin 4 →₀ ℕ => m 3) (fun a b => by simp) hSne hQne
    have hle : (S * Q).support.sup (fun m : Fin 4 →₀ ℕ => m 3) ≤ 0 :=
      Finset.sup_le fun m hm => le_of_eq (hP m (hQ ▸ hm)).1
    omega
  have hD : S.support.sup (fun m : Fin 4 →₀ ℕ => m 0 + m 1 + m 2) ≤ D := by
    have hmul := sup_weight_mul_field (fun m : Fin 4 →₀ ℕ => m 0 + m 1 + m 2)
      (fun a b => by simp; omega) hSne hQne
    have hle : (S * Q).support.sup (fun m : Fin 4 →₀ ℕ => m 0 + m 1 + m 2) ≤ D :=
      Finset.sup_le fun m hm => (hP m (hQ ▸ hm)).2.1
    omega
  have hU : S.support.sup (fun m : Fin 4 →₀ ℕ => m 1 + 2 * m 2) ≤ U := by
    have hmul := sup_weight_mul_field (fun m : Fin 4 →₀ ℕ => m 1 + 2 * m 2)
      (fun a b => by simp; omega) hSne hQne
    have hle : (S * Q).support.sup (fun m : Fin 4 →₀ ℕ => m 1 + 2 * m 2) ≤ U :=
      Finset.sup_le fun m hm => (hP m (hQ ▸ hm)).2.2
    omega
  intro m hm
  exact ⟨Nat.eq_zero_of_le_zero ((Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u 3) hm).trans h3),
    (Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u 0 + u 1 + u 2) hm).trans hD,
    (Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u 1 + 2 * u 2) hm).trans hU⟩

lemma totalDegree_le_of_hasCap2D {g : Poly4} {D U : ℕ} (hg : HasCap2D g D U) :
    g.totalDegree ≤ D := by
  change g.support.sup (fun m : Fin 4 →₀ ℕ => m.sum fun _ e => e) ≤ D
  refine Finset.sup_le fun m hm => ?_
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four]
  obtain ⟨h3, hD, _⟩ := hg m hm
  omega

/-! ### Section 2: `A^3` Flow Derivation, Prolongation, Cleared Derivatives, and Taylor Cut -/

/-- Base `A^3` contact derivation `D0_4 f = pderivX f + Z * d_Y f + 2 * E * d_Z f` on `Poly4`. -/
def D0_4 (f : Poly4) : Poly4 :=
  pderivX f + MvPolynomial.X 1 * MvPolynomial.pderiv 0 f +
    2 * MvPolynomial.X 2 * MvPolynomial.pderiv 1 f

/-- Cleared `A^3` flow derivation `flowA3 a Fp f = a * D0_4 f + 3 * Fp * d_E f` on `Poly4`. -/
def flowA3 (a Fp f : Poly4) : Poly4 :=
  a * D0_4 f + 3 * Fp * MvPolynomial.pderiv 2 f

/-- Prolongation numerators `prolong3 a Fp j` (`j >= 3`): on `a * (g''' / 6) = Fp`,
`eval (prolong3 a Fp j) = (eval a)^(j - 2) * g^{(j)}`. -/
def prolong3 (a Fp : Poly4) : ℕ → Poly4
  | 0 => MvPolynomial.X 0
  | 1 => MvPolynomial.X 1
  | 2 => 2 * MvPolynomial.X 2
  | 3 => 6 * Fp
  | n + 4 =>
      flowA3 a Fp (prolong3 a Fp (n + 3)) -
        MvPolynomial.C ((n + 1 : ℕ) : BaseField) * D0_4 a * prolong3 a Fp (n + 3)

/-- Uniformly cleared `r`-th derivative numerator `clearedDerivA3 a Fp k r` (`0 <= r <= k`):
on `a * (g''' / 6) = Fp`, `eval (clearedDerivA3 a Fp k r) = (eval a)^(k - 2) * g^{(r)}`. -/
def clearedDerivA3 (a Fp : Poly4) (k : ℕ) : ℕ → Poly4
  | 0 => a ^ (k - 2) * MvPolynomial.X 0
  | 1 => a ^ (k - 2) * MvPolynomial.X 1
  | 2 => a ^ (k - 2) * (2 * MvPolynomial.X 2)
  | r + 3 => a ^ (k - (r + 3)) * prolong3 a Fp (r + 3)

/-- Cleared `A^3` Taylor evaluation cut `cutA3 a Fp k t0 v0`:
evaluates to `(eval a)^(k - 2) * (g(t0) - v0)` on `a * (g''' / 6) = Fp`. -/
def cutA3 (a Fp : Poly4) (k : ℕ) (t0 v0 : BaseField) : Poly4 :=
  let xB : BaseField := algebraMap (Polynomial L) BaseField Polynomial.X
  (∑ r ∈ Finset.range (k + 1),
    MvPolynomial.C ((t0 - xB) ^ r * ((r.factorial : ℕ) : BaseField)⁻¹) *
      clearedDerivA3 a Fp k r) - MvPolynomial.C v0 * a ^ (k - 2)

/-- Cleared `A^3` Taylor coefficient numerator `coeffNumA3 a Fp k j`:
evaluates to `(eval a)^(k - 2) * c_j` on `a * (g''' / 6) = Fp`. -/
def coeffNumA3 (a Fp : Poly4) (k j : ℕ) : Poly4 :=
  let xB : BaseField := algebraMap (Polynomial L) BaseField Polynomial.X
  MvPolynomial.C ((j.factorial : ℕ) : BaseField)⁻¹ *
    ∑ m ∈ Finset.range (k + 1 - j),
      MvPolynomial.C ((-xB) ^ m * ((m.factorial : ℕ) : BaseField)⁻¹) *
        clearedDerivA3 a Fp k (j + m)

lemma D0_4_zero : D0_4 0 = 0 := by simp [D0_4, pderivX_zero]
lemma D0_4_C (c : BaseField) : D0_4 (MvPolynomial.C c) = MvPolynomial.C (dX c) := by
  simp [D0_4, pderivX_C]
lemma D0_4_add (f g : Poly4) : D0_4 (f + g) = D0_4 f + D0_4 g := by
  simp only [D0_4, pderivX_add, map_add]; ring
lemma D0_4_neg (f : Poly4) : D0_4 (-f) = -D0_4 f := by
  simp only [D0_4, pderivX_neg, map_neg]; ring
lemma D0_4_sub (f g : Poly4) : D0_4 (f - g) = D0_4 f - D0_4 g := by
  rw [sub_eq_add_neg, D0_4_add, D0_4_neg, ← sub_eq_add_neg]
lemma D0_4_mul (f g : Poly4) : D0_4 (f * g) = f * D0_4 g + g * D0_4 f := by
  simp only [D0_4, pderivX_mul, Derivation.leibniz, smul_eq_mul]; ring

lemma flowA3_zero (a Fp : Poly4) : flowA3 a Fp 0 = 0 := by simp [flowA3, D0_4_zero]
lemma flowA3_C (a Fp : Poly4) (c : BaseField) :
    flowA3 a Fp (MvPolynomial.C c) = a * MvPolynomial.C (dX c) := by
  simp [flowA3, D0_4_C]
lemma flowA3_one (a Fp : Poly4) : flowA3 a Fp 1 = 0 := by
  rw [← map_one MvPolynomial.C, flowA3_C, dX_one, map_zero, mul_zero]
lemma flowA3_add (a Fp f g : Poly4) : flowA3 a Fp (f + g) = flowA3 a Fp f + flowA3 a Fp g := by
  simp only [flowA3, D0_4_add, map_add]; ring
lemma flowA3_neg (a Fp f : Poly4) : flowA3 a Fp (-f) = -flowA3 a Fp f := by
  simp only [flowA3, D0_4_neg, map_neg]; ring
lemma flowA3_sub (a Fp f g : Poly4) : flowA3 a Fp (f - g) = flowA3 a Fp f - flowA3 a Fp g := by
  rw [sub_eq_add_neg, flowA3_add, flowA3_neg, ← sub_eq_add_neg]
lemma flowA3_mul (a Fp f g : Poly4) :
    flowA3 a Fp (f * g) = f * flowA3 a Fp g + g * flowA3 a Fp f := by
  simp only [flowA3, D0_4_mul, Derivation.leibniz, smul_eq_mul]; ring

lemma flowA3_sum {ι : Type*} (s : Finset ι) (a Fp : Poly4) (f : ι → Poly4) :
    flowA3 a Fp (∑ i ∈ s, f i) = ∑ i ∈ s, flowA3 a Fp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using flowA3_zero a Fp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, flowA3_add, ih]

lemma flowA3_pow (a Fp f : Poly4) :
    ∀ n : ℕ, flowA3 a Fp (f ^ n) = MvPolynomial.C (n : BaseField) * f ^ (n - 1) * flowA3 a Fp f
  | 0 => by simp [flowA3_one]
  | n + 1 => by
    rw [pow_succ, flowA3_mul, flowA3_pow a Fp f n]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_one]
      rw [pow_succ f m]; ring

lemma flowA3_X0 (a Fp : Poly4) : flowA3 a Fp (MvPolynomial.X 0) = a * MvPolynomial.X 1 := by
  simp [flowA3, D0_4, pderivX_X]
lemma flowA3_X1 (a Fp : Poly4) : flowA3 a Fp (MvPolynomial.X 1) = a * (2 * MvPolynomial.X 2) := by
  simp [flowA3, D0_4, pderivX_X]
lemma flowA3_X2 (a Fp : Poly4) : flowA3 a Fp (MvPolynomial.X 2) = 3 * Fp := by
  simp [flowA3, D0_4, pderivX_X]
lemma flowA3_X3 (a Fp : Poly4) : flowA3 a Fp (MvPolynomial.X 3) = 0 := by
  simp [flowA3, D0_4, pderivX_X]

lemma pderiv2_eq_zero_of_EFree {a : Poly4} (haE : ∀ m ∈ a.support, m 2 = 0) :
    MvPolynomial.pderiv 2 a = 0 := by
  ext m
  rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_cases hm : m + Finsupp.single 2 1 ∈ a.support
  · have := haE _ hm; simp at this
  · rw [MvPolynomial.notMem_support_iff.mp hm]; simp

lemma flowA3_self_a {a Fp : Poly4} (haE : ∀ m ∈ a.support, m 2 = 0) :
    flowA3 a Fp a = a * D0_4 a := by
  rw [flowA3, pderiv2_eq_zero_of_EFree haE, mul_zero, add_zero]

lemma isZFree_D0_4 {f : Poly4} (hf : IsZFree f) : IsZFree (D0_4 f) := by
  refine isZFree_add (isZFree_add (isZFree_pderivX hf) ?_) ?_
  · exact isZFree_mul (fun m hm => by rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; simp)
      (isZFree_pderiv hf 0)
  · exact isZFree_mul
      (isZFree_mul (isZFree_ofNat 2)
        (fun m hm => by rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; simp))
      (isZFree_pderiv hf 1)

lemma isZFree_flowA3 {a Fp f : Poly4} (ha : IsZFree a) (hF : IsZFree Fp) (hf : IsZFree f) :
    IsZFree (flowA3 a Fp f) :=
  isZFree_add (isZFree_mul ha (isZFree_D0_4 hf))
    (isZFree_mul (isZFree_mul (isZFree_ofNat 3) hF) (isZFree_pderiv hf 2))

lemma isZFree_prolong3 {a Fp : Poly4} (ha : IsZFree a) (hF : IsZFree Fp) :
    ∀ j : ℕ, IsZFree (prolong3 a Fp j)
  | 0 => fun m hm => by dsimp only [prolong3] at hm; rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; simp
  | 1 => fun m hm => by dsimp only [prolong3] at hm; rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; simp
  | 2 => isZFree_mul (isZFree_ofNat 2)
      (fun m hm => by rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; simp)
  | 3 => isZFree_mul (isZFree_ofNat 6) hF
  | n + 4 => isZFree_sub (isZFree_flowA3 ha hF (isZFree_prolong3 ha hF (n + 3)))
      (isZFree_mul (isZFree_mul (isZFree_C _) (isZFree_D0_4 ha)) (isZFree_prolong3 ha hF (n + 3)))

lemma isZFree_clearedDerivA3 {a Fp : Poly4} (ha : IsZFree a) (hF : IsZFree Fp) (k : ℕ) :
    ∀ r : ℕ, IsZFree (clearedDerivA3 a Fp k r)
  | 0 => isZFree_mul (isZFree_pow ha _) (fun m hm => by rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; simp)
  | 1 => isZFree_mul (isZFree_pow ha _) (fun m hm => by rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; simp)
  | 2 => isZFree_mul (isZFree_pow ha _)
      (isZFree_mul (isZFree_ofNat 2)
        (fun m hm => by rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; simp))
  | r + 3 => isZFree_mul (isZFree_pow ha _) (isZFree_prolong3 ha hF (r + 3))

lemma isZFree_cutA3 {a Fp : Poly4} (ha : IsZFree a) (hF : IsZFree Fp) (k : ℕ) (t0 v0 : BaseField) :
    IsZFree (cutA3 a Fp k t0 v0) := by
  refine isZFree_sub ?_ (isZFree_mul (isZFree_C _) (isZFree_pow ha _))
  intro m hm
  have hmem : ∀ s : Finset ℕ, ∀ f : ℕ → Poly4, (∀ r ∈ s, IsZFree (f r)) → IsZFree (∑ r ∈ s, f r) := by
    intro s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simpa using isZFree_zero
    | insert x s hx ih =>
      rw [Finset.sum_insert hx]
      exact isZFree_add (hf x (Finset.mem_insert_self _ _)) (ih fun r hr => hf r (Finset.mem_insert_of_mem hr))
  exact hmem _ _ (fun r _ => isZFree_mul (isZFree_C _) (isZFree_clearedDerivA3 ha hF k r)) m hm

/-! #### Cap bounds for `D0_4`, `flowA3`, `prolong3`, `clearedDerivA3`, and `cutA3` -/

lemma hasCap2D_D0_4 {f : Poly4} {D U : ℕ} (hf : HasCap2D f D U) :
    HasCap2D (D0_4 f) D (U + 1) := by
  refine hasCap2D_add (hasCap2D_add ?_ ?_) ?_
  · intro m hm
    obtain ⟨h3, hD, hU⟩ := hf m (support_pderivX_subset f hm)
    exact ⟨h3, hD, by omega⟩
  · intro m hm
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
    rw [MvPolynomial.support_X, Finset.mem_singleton] at ha; subst ha
    have hb' : b + Finsupp.single (0 : Fin 4) 1 ∈ f.support := by
      rw [MvPolynomial.mem_support_iff] at hb ⊢
      rw [MvPolynomial.coeff_pderiv] at hb
      intro h0; exact hb (by simp [h0])
    obtain ⟨h3, hD, hU⟩ := hf _ hb'
    simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ite_true, ite_false] at h3 hD hU ⊢
    exact ⟨by omega, by omega, by omega⟩
  · intro m hm
    have h2eq : (2 : Poly4) * MvPolynomial.X 2 * MvPolynomial.pderiv 1 f =
        MvPolynomial.C (2 : BaseField) * (MvPolynomial.X 2 * MvPolynomial.pderiv 1 f) := by
      rw [map_ofNat]; ring
    rw [h2eq] at hm
    have hm' : m ∈ (MvPolynomial.X 2 * MvPolynomial.pderiv 1 f).support := by
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      rw [MvPolynomial.coeff_C_mul] at hm
      exact right_ne_zero_of_mul hm
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm')
    rw [MvPolynomial.support_X, Finset.mem_singleton] at ha; subst ha
    have hb' : b + Finsupp.single (1 : Fin 4) 1 ∈ f.support := by
      rw [MvPolynomial.mem_support_iff] at hb ⊢
      rw [MvPolynomial.coeff_pderiv] at hb
      intro h0; exact hb (by simp [h0])
    obtain ⟨h3, hD, hU⟩ := hf _ hb'
    simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ite_true, ite_false] at h3 hD hU ⊢
    exact ⟨by omega, by omega, by omega⟩

lemma hasCap2D_flowA3 {a Fp f : Poly4} {rb rj D U : ℕ}
    (hrb : 1 ≤ rb) (hrj : 3 ≤ rj)
    (ha : HasCap2D a (rb - 1) (rj - 3)) (hF : HasCap2D Fp rb rj) (hf : HasCap2D f D U) :
    HasCap2D (flowA3 a Fp f) (D + (rb - 1)) (U + (rj - 2)) := by
  refine hasCap2D_add ?_ ?_
  · have h1 := hasCap2D_mul ha (hasCap2D_D0_4 hf)
    exact hasCap2D_mono (by omega) (by omega) h1
  · intro m hm
    have h3eq : (3 : Poly4) * Fp * MvPolynomial.pderiv 2 f =
        MvPolynomial.C (3 : BaseField) * (Fp * MvPolynomial.pderiv 2 f) := by
      rw [map_ofNat]; ring
    rw [h3eq] at hm
    have hm' : m ∈ (Fp * MvPolynomial.pderiv 2 f).support := by
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      rw [MvPolynomial.coeff_C_mul] at hm
      exact right_ne_zero_of_mul hm
    obtain ⟨u, hu, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm')
    obtain ⟨hu3, huD, huU⟩ := hF u hu
    have hb' : b + Finsupp.single (2 : Fin 4) 1 ∈ f.support := by
      rw [MvPolynomial.mem_support_iff] at hb ⊢
      rw [MvPolynomial.coeff_pderiv] at hb
      intro h0; exact hb (by simp [h0])
    obtain ⟨hb3, hbD, hbU⟩ := hf _ hb'
    simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ite_true, ite_false] at hb3 hbD hbU ⊢
    exact ⟨by omega, by omega, by omega⟩

lemma hasCap2D_prolong3 {a Fp : Poly4} {rb rj : ℕ}
    (hrb : 1 ≤ rb) (hrj : 3 ≤ rj)
    (ha : HasCap2D a (rb - 1) (rj - 3)) (hF : HasCap2D Fp rb rj) :
    ∀ j : ℕ, 3 ≤ j →
      HasCap2D (prolong3 a Fp j) (rb + (j - 3) * (rb - 1)) (rj + (j - 3) * (rj - 2)) := by
  intro j hj
  induction j with
  | zero => omega
  | succ j ih =>
    match j with
    | 0 => omega
    | 1 => omega
    | 2 =>
      simp only [Nat.reduceAdd, Nat.sub_self, zero_mul, add_zero, prolong3]
      rw [show (6 : Poly4) * Fp = MvPolynomial.C (6 : BaseField) * Fp by rw [map_ofNat]]
      exact hasCap2D_C_mul _ hF
    | n + 3 =>
      have hprev := ih (by omega)
      simp only [prolong3]
      have h1 := hasCap2D_flowA3 hrb hrj ha hF hprev
      have h2 := hasCap2D_mul (hasCap2D_C_mul ((n + 1 : ℕ) : BaseField) (hasCap2D_D0_4 ha)) hprev
      refine hasCap2D_sub (hasCap2D_mono ?_ ?_ h1) (hasCap2D_mono ?_ ?_ h2)
      · rw [show n + 3 + 1 - 3 = (n + 3 - 3) + 1 by omega, Nat.add_mul, one_mul]; omega
      · rw [show n + 3 + 1 - 3 = (n + 3 - 3) + 1 by omega, Nat.add_mul, one_mul]; omega
      · rw [show n + 3 + 1 - 3 = (n + 3 - 3) + 1 by omega, Nat.add_mul, one_mul]; omega
      · rw [show n + 3 + 1 - 3 = (n + 3 - 3) + 1 by omega, Nat.add_mul, one_mul]; omega

lemma hasCap2D_clearedDerivA3 {a Fp : Poly4} {rb rj k : ℕ}
    (hrb : 1 ≤ rb) (hrj : 3 ≤ rj) (hk : 3 ≤ k)
    (ha : HasCap2D a (rb - 1) (rj - 3)) (hF : HasCap2D Fp rb rj)
    {r : ℕ} (hr : r ≤ k) :
    HasCap2D (clearedDerivA3 a Fp k r)
      (rb + (k - 2) * (rb - 1)) (rj + (k - 2) * (rj - 2)) := by
  match r with
  | 0 =>
    exact hasCap2D_mono (by omega) (by
      have : (k - 2) * (rj - 3) ≤ (k - 2) * (rj - 2) := Nat.mul_le_mul_left _ (by omega)
      omega) (hasCap2D_mul (hasCap2D_pow ha (k - 2)) (hasCap2D_X0 (D := 1) (U := 0) le_rfl))
  | 1 =>
    exact hasCap2D_mono (by omega) (by
      have : (k - 2) * (rj - 3) ≤ (k - 2) * (rj - 2) := Nat.mul_le_mul_left _ (by omega)
      omega) (hasCap2D_mul (hasCap2D_pow ha (k - 2)) (hasCap2D_X1 (D := 1) (U := 1) le_rfl le_rfl))
  | 2 =>
    have h2X2 : HasCap2D ((2 : Poly4) * MvPolynomial.X 2) 1 2 := by
      rw [show (2 : Poly4) * MvPolynomial.X 2 = MvPolynomial.C (2 : BaseField) * MvPolynomial.X 2 by rw [map_ofNat]]
      exact hasCap2D_C_mul _ (hasCap2D_X2 le_rfl le_rfl)
    exact hasCap2D_mono (by omega) (by
      have : (k - 2) * (rj - 3) ≤ (k - 2) * (rj - 2) := Nat.mul_le_mul_left _ (by omega)
      omega) (hasCap2D_mul (hasCap2D_pow ha (k - 2)) h2X2)
  | r + 3 =>
    have hpr := hasCap2D_prolong3 hrb hrj ha hF (r + 3) (by omega)
    have hmul := hasCap2D_mul (hasCap2D_pow ha (k - (r + 3))) hpr
    have h1 : (k - (r + 3)) * (rb - 1) + (rb + (r + 3 - 3) * (rb - 1)) ≤ rb + (k - 2) * (rb - 1) := by
      have hsum : (k - (r + 3)) * (rb - 1) + r * (rb - 1) = (k - 3) * (rb - 1) := by
        rw [← Nat.add_mul]; congr 1; omega
      have hle : (k - 3) * (rb - 1) ≤ (k - 2) * (rb - 1) := Nat.mul_le_mul_right _ (by omega)
      simp only [Nat.add_sub_cancel] at *; omega
    have h2 : (k - (r + 3)) * (rj - 3) + (rj + (r + 3 - 3) * (rj - 2)) ≤ rj + (k - 2) * (rj - 2) := by
      have hsub : (k - (r + 3)) * (rj - 3) ≤ (k - (r + 3)) * (rj - 2) := Nat.mul_le_mul_left _ (by omega)
      have hsum : (k - (r + 3)) * (rj - 2) + r * (rj - 2) = (k - 3) * (rj - 2) := by
        rw [← Nat.add_mul]; congr 1; omega
      have hle : (k - 3) * (rj - 2) ≤ (k - 2) * (rj - 2) := Nat.mul_le_mul_right _ (by omega)
      simp only [Nat.add_sub_cancel] at *; omega
    exact hasCap2D_mono h1 h2 hmul

lemma hasCap2D_cutA3 {a Fp : Poly4} {rb rj k : ℕ}
    (hrb : 1 ≤ rb) (hrj : 3 ≤ rj) (hk : 3 ≤ k)
    (ha : HasCap2D a (rb - 1) (rj - 3)) (hF : HasCap2D Fp rb rj) (t0 v0 : BaseField) :
    HasCap2D (cutA3 a Fp k t0 v0)
      (rb + (k - 2) * (rb - 1)) (rj + (k - 2) * (rj - 2)) := by
  refine hasCap2D_sub (hasCap2D_sum _ _ fun r hr => ?_) ?_
  · exact hasCap2D_C_mul _ (hasCap2D_clearedDerivA3 hrb hrj hk ha hF (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)))
  · exact hasCap2D_C_mul _ (hasCap2D_mono (by omega) (by
      have : (k - 2) * (rj - 3) ≤ (k - 2) * (rj - 2) := Nat.mul_le_mul_left _ (by omega)
      omega) (hasCap2D_pow ha (k - 2)))

/-! #### Flow identities for `clearedDerivA3` and `cutA3` -/

lemma flowA3_clearedDerivA3 {a Fp : Poly4} (haE : ∀ m ∈ a.support, m 2 = 0)
    {k : ℕ} (hk : 3 ≤ k) {r : ℕ} (hr : r ≤ k) :
    flowA3 a Fp (clearedDerivA3 a Fp k r) =
      MvPolynomial.C ((k - 2 : ℕ) : BaseField) * D0_4 a * clearedDerivA3 a Fp k r +
        if r < k then a * clearedDerivA3 a Fp k (r + 1) else prolong3 a Fp (k + 1) := by
  have ha_pow : ∀ n : ℕ, flowA3 a Fp (a ^ n) = MvPolynomial.C (n : BaseField) * D0_4 a * a ^ n := fun n => by
    rw [flowA3_pow, flowA3_self_a haE]
    cases n with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel, pow_succ a m]; ring
  match r with
  | 0 =>
    rw [ite_eq_left (by omega : 0 < k)]
    simp only [clearedDerivA3, flowA3_mul, ha_pow, flowA3_X0]; ring
  | 1 =>
    rw [ite_eq_left (by omega : 1 < k)]
    simp only [clearedDerivA3, flowA3_mul, ha_pow, flowA3_X1]; ring
  | 2 =>
    rw [ite_eq_left (by omega : 2 < k)]
    have hpow : a ^ (k - 2) = a * a ^ (k - 3) := by
      rw [← pow_succ', show (k - 3) + 1 = k - 2 by omega]
    have h2 : flowA3 a Fp ((2 : Poly4) * MvPolynomial.X 2) = 6 * Fp := by
      have hd2 : dX (2 : BaseField) = 0 := by
        rw [show (2 : BaseField) = algebraMap (Polynomial L) BaseField (Polynomial.C (2 : L)) by
          rw [Polynomial.C_ofNat, map_ofNat], dX_C]
      rw [show (2 : Poly4) * MvPolynomial.X 2 = MvPolynomial.C (2 : BaseField) * MvPolynomial.X 2 by rw [map_ofNat],
        flowA3_mul, flowA3_C, hd2, map_zero, mul_zero, mul_zero, add_zero, flowA3_X2, map_ofNat]
      ring
    change flowA3 a Fp (a ^ (k - 2) * (2 * MvPolynomial.X 2)) =
      MvPolynomial.C ((k - 2 : ℕ) : BaseField) * D0_4 a * (a ^ (k - 2) * (2 * MvPolynomial.X 2)) +
        a * (a ^ (k - 3) * (6 * Fp))
    rw [flowA3_mul, ha_pow, h2, hpow]; ring
  | r + 3 =>
    have hprol : flowA3 a Fp (prolong3 a Fp (r + 3)) =
        prolong3 a Fp (r + 4) + MvPolynomial.C ((r + 1 : ℕ) : BaseField) * D0_4 a * prolong3 a Fp (r + 3) := by
      change flowA3 a Fp (prolong3 a Fp (r + 3)) =
        (flowA3 a Fp (prolong3 a Fp (r + 3)) -
          MvPolynomial.C ((r + 1 : ℕ) : BaseField) * D0_4 a * prolong3 a Fp (r + 3)) +
        MvPolynomial.C ((r + 1 : ℕ) : BaseField) * D0_4 a * prolong3 a Fp (r + 3)
      ring
    have hcast : ((k - (r + 3) : ℕ) : BaseField) + ((r + 1 : ℕ) : BaseField) = ((k - 2 : ℕ) : BaseField) := by
      rw [← Nat.cast_add]; congr 1; omega
    simp only [clearedDerivA3, flowA3_mul, ha_pow, hprol]
    by_cases hlt : r + 3 < k
    · rw [ite_eq_left hlt]
      have hpow : a ^ (k - (r + 3)) = a * a ^ (k - (r + 4)) := by
        rw [← pow_succ', show (k - (r + 4)) + 1 = k - (r + 3) by omega]
      change _ = MvPolynomial.C ((k - 2 : ℕ) : BaseField) * D0_4 a * (a ^ (k - (r + 3)) * prolong3 a Fp (r + 3)) +
        a * (a ^ (k - (r + 4)) * prolong3 a Fp (r + 4))
      rw [← hcast, map_add, hpow]; ring
    · rw [ite_eq_right hlt]
      have h0 : k - (r + 3) = 0 := by omega
      have h4 : r + 4 = k + 1 := by omega
      rw [h0, h4, pow_zero, one_mul, Nat.cast_zero, map_zero, zero_mul, zero_mul, mul_zero, add_zero]
      rw [← hcast, h0, Nat.cast_zero, zero_add]; ring

lemma flowA3_cutA3 {a Fp : Poly4} (haE : ∀ m ∈ a.support, m 2 = 0)
    {k : ℕ} (hk : 3 ≤ k) (hkp : k < p7000) (t0 v0 : L) :
    let xB : BaseField := algebraMap (Polynomial L) BaseField Polynomial.X
    let t0B : BaseField := algebraMap L BaseField t0
    let v0B : BaseField := algebraMap L BaseField v0
    flowA3 a Fp (cutA3 a Fp k t0B v0B) =
      MvPolynomial.C ((k - 2 : ℕ) : BaseField) * D0_4 a * cutA3 a Fp k t0B v0B +
        MvPolynomial.C ((t0B - xB) ^ k * ((k.factorial : ℕ) : BaseField)⁻¹) * prolong3 a Fp (k + 1) := by
  intro xB t0B v0B
  have hdX_t0 : dX t0B = 0 := dX_C t0
  have hdX_v0 : dX v0B = 0 := dX_C v0
  have hdX_xB : dX xB = 1 := by
    dsimp only [xB]; rw [dX_algebraMap, Polynomial.derivative_X, map_one]
  have hdX_h : dX (t0B - xB) = -1 := by rw [dX_sub, hdX_t0, hdX_xB]; ring
  have hdX_fac : ∀ r : ℕ, dX (((r.factorial : ℕ) : BaseField)⁻¹) = 0 := fun r => by
    have hL : (((r.factorial : ℕ) : BaseField)⁻¹) =
        algebraMap (Polynomial L) BaseField (Polynomial.C ((r.factorial : ℕ) : L)⁻¹) := by
      change _ = algebraMap L BaseField ((r.factorial : ℕ) : L)⁻¹
      rw [map_inv₀, map_natCast]
    rw [hL, dX_C]
  have hdX_c : ∀ r : ℕ, r ≤ k →
      dX ((t0B - xB) ^ r * ((r.factorial : ℕ) : BaseField)⁻¹) =
        if r = 0 then 0 else -((t0B - xB) ^ (r - 1) * (((r - 1).factorial : ℕ) : BaseField)⁻¹) := fun r hr => by
    rw [dX_mul, dX_pow, hdX_h, hdX_fac, mul_zero, add_zero]
    cases r with
    | zero => simp
    | succ m =>
      rw [ite_eq_right (Nat.succ_ne_zero m), Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul, mul_inv]
      have hm1 : ((m + 1 : ℕ) : BaseField) ≠ 0 := natCast_ne_zero_baseField (Nat.succ_pos m) (by omega)
      field_simp [hm1]
  have ha_pow : flowA3 a Fp (a ^ (k - 2)) = MvPolynomial.C ((k - 2 : ℕ) : BaseField) * D0_4 a * a ^ (k - 2) := by
    rw [flowA3_pow, flowA3_self_a haE]
    have h1 : k - 2 = (k - 3) + 1 := by omega
    conv_lhs => rw [h1, Nat.add_sub_cancel]
    conv_rhs => rw [h1, pow_succ]
    ring
  dsimp only [cutA3]
  rw [flowA3_sub, flowA3_sum, flowA3_mul, flowA3_C, hdX_v0, map_zero, mul_zero, mul_zero, add_zero, ha_pow]
  have hterm : ∀ r ∈ Finset.range (k + 1),
      flowA3 a Fp (MvPolynomial.C ((t0B - xB) ^ r * ((r.factorial : ℕ) : BaseField)⁻¹) * clearedDerivA3 a Fp k r) =
        MvPolynomial.C ((k - 2 : ℕ) : BaseField) * D0_4 a *
          (MvPolynomial.C ((t0B - xB) ^ r * ((r.factorial : ℕ) : BaseField)⁻¹) * clearedDerivA3 a Fp k r) +
        ((if r = 0 then (0 : Poly4) else
            -(MvPolynomial.C ((t0B - xB) ^ (r - 1) * (((r - 1).factorial : ℕ) : BaseField)⁻¹) *
              (a * clearedDerivA3 a Fp k r))) +
         (if r < k then
            MvPolynomial.C ((t0B - xB) ^ r * ((r.factorial : ℕ) : BaseField)⁻¹) *
              (a * clearedDerivA3 a Fp k (r + 1))
          else
            MvPolynomial.C ((t0B - xB) ^ r * ((r.factorial : ℕ) : BaseField)⁻¹) * prolong3 a Fp (k + 1))) := by
    intro r hr
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [flowA3_mul, flowA3_C, hdX_c r hrk, flowA3_clearedDerivA3 haE hk hrk]
    split_ifs <;> simp only [map_zero, map_neg] <;> ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  let g : ℕ → Poly4 := fun r =>
    MvPolynomial.C ((t0B - xB) ^ r * ((r.factorial : ℕ) : BaseField)⁻¹) * (a * clearedDerivA3 a Fp k (r + 1))
  have hS1 : ∑ r ∈ Finset.range (k + 1),
      (if r = 0 then (0 : Poly4) else
        -(MvPolynomial.C ((t0B - xB) ^ (r - 1) * (((r - 1).factorial : ℕ) : BaseField)⁻¹) *
          (a * clearedDerivA3 a Fp k r))) = - ∑ r ∈ Finset.range k, g r := by
    rw [Finset.sum_range_succ', ite_eq_left rfl, add_zero, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => by rw [ite_eq_right (Nat.succ_ne_zero r), Nat.succ_sub_one]
  have hS2 : ∑ r ∈ Finset.range (k + 1),
      (if r < k then g r else
        MvPolynomial.C ((t0B - xB) ^ r * ((r.factorial : ℕ) : BaseField)⁻¹) * prolong3 a Fp (k + 1)) =
      (∑ r ∈ Finset.range k, g r) +
        MvPolynomial.C ((t0B - xB) ^ k * ((k.factorial : ℕ) : BaseField)⁻¹) * prolong3 a Fp (k + 1) := by
    rw [Finset.sum_range_succ, ite_eq_right (lt_irrefl k)]
    congr 1
    refine Finset.sum_congr rfl fun r hr => by rw [ite_eq_left (Finset.mem_range.mp hr)]
  rw [hS1, hS2]; ring

/-! ### Section 3: Extraction from `Poly5s` and Evaluation on `polyJetPoint` -/

/-- Drop `W = X 3` from `Poly5s` (`Y, Z, E, W, z |-> Y, Z, E, 0, z`), landing in `Poly4`. -/
def dropW54 : Poly5s →ₐ[BaseField] Poly4 :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 0, MvPolynomial.X 3]

lemma dropW54_emb4to5 (f : Poly4) : dropW54 (emb4to5 f) = f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [dropW54, emb4to5]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | mul_X a i ha =>
    rw [map_mul, map_mul, ha]; congr 1
    fin_cases i <;> simp [dropW54, emb4to5]

lemma emb4to5_dropW54_of_isFree5 {f : Poly5s} (hf : IsFree5 3 f) : emb4to5 (dropW54 f) = f := by
  conv_rhs => rw [← f.support_sum_monomial_coeff]
  conv_lhs => rw [← f.support_sum_monomial_coeff, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm3 : m 3 = 0 := hf m hm
  rw [MvPolynomial.monomial_eq, map_mul, map_mul,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
    Fin.prod_univ_five, hm3, pow_zero, mul_one]
  simp [dropW54, emb4to5]

lemma eval_polyJetPoint5_emb4to5 (g : Polynomial L) (f : Poly4) :
    MvPolynomial.eval (polyJetPoint5 g) (emb4to5 f) = MvPolynomial.eval (polyJetPoint g) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [emb4to5]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | mul_X a i ha =>
    rw [map_mul, map_mul, map_mul, ha]; congr 1
    fin_cases i <;> simp [emb4to5, polyJetPoint5, polyJetPoint]

lemma eval_polyJetPoint_dropW54 (g : Polynomial L) {f : Poly5s} (hf : IsFree5 3 f) :
    MvPolynomial.eval (polyJetPoint g) (dropW54 f) = MvPolynomial.eval (polyJetPoint5 g) f := by
  rw [← eval_polyJetPoint5_emb4to5, emb4to5_dropW54_of_isFree5 hf]

lemma hasCap2D_dropW54_of_hasCap5 {f : Poly5s} {D U C : ℕ}
    (hf3 : IsFree5 3 f) (hf : HasCap5 f ((D, U, C, 0), 0)) : HasCap2D (dropW54 f) D U := by
  have hsub : (dropW54 f).support ⊆
      f.support.image (fun m : Fin 5 →₀ ℕ =>
        Finsupp.single (0 : Fin 4) (m 0) + Finsupp.single 1 (m 1) +
        Finsupp.single 2 (m 2) + Finsupp.single 3 (m 4)) := by
    intro u hu
    by_contra hnot
    apply MvPolynomial.mem_support_iff.mp hu
    conv_lhs => rw [← f.support_sum_monomial_coeff, map_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hm3 : m 3 = 0 := hf3 m hm
    have hmon : dropW54 (MvPolynomial.monomial m (f.coeff m)) =
        MvPolynomial.monomial (Finsupp.single (0 : Fin 4) (m 0) + Finsupp.single 1 (m 1) +
          Finsupp.single 2 (m 2) + Finsupp.single 3 (m 4)) (f.coeff m) := by
      rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, map_mul,
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
        Fin.prod_univ_five, Fin.prod_univ_four, hm3, pow_zero, mul_one]
      simp [dropW54, Finsupp.add_apply, Finsupp.single_apply]
    rw [hmon, MvPolynomial.coeff_monomial]
    exact ite_eq_right fun heq => hnot (Finset.mem_image.mpr ⟨m, hm, heq⟩)
  intro u hu
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp (hsub hu)
  have hm3 : m 3 = 0 := hf3 m hm
  have hmc := hf m hm
  simp only [Support5Cap, Set.mem_ofPred_eq] at hmc
  obtain ⟨h4, hD, hU, _, _⟩ := hmc
  simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ite_true, ite_false, add_zero, zero_add]
  omega

/-- Extract `R = emb4to5 a * W - emb4to5 Fp` from any static `R : Poly5s` with `HasCap5 R ((rb, rj, rc, rd), 0)`,
`2 <= rb`, `3 <= rj <= 4`, `1 <= R.degreeOf 3`, and `TrueWeightLT5 R k p7000`. -/
lemma extract_a_F {rb rj rc rd k : ℕ} (hrb : 2 ≤ rb) (hrj3 : 3 ≤ rj) (hrj4 : rj ≤ 4)
    {R : Poly5s} (hRirr : Irreducible R) (hRcap : HasCap5 R ((rb, rj, rc, rd), 0))
    (hRW : 1 ≤ R.degreeOf 3) (hwt : TrueWeightLT5 R k p7000) :
    let a5 := varCoeff5 3 1 R
    let F5 := -varCoeff5 3 0 R
    let a := dropW54 a5
    let Fp := dropW54 F5
    a5 ≠ 0 ∧ ¬ R ∣ a5 ∧
    HasCap5 a5 ((rb - 1, rj - 3, 0, 0), 0) ∧
    TrueWeightLT5 a5 k p7000 ∧
    R = emb4to5 a * MvPolynomial.X 3 - emb4to5 Fp ∧
    HasCap2D a (rb - 1) (rj - 3) ∧
    (∀ m ∈ a.support, m 2 = 0) ∧
    HasCap2D Fp rb rj := by
  intro a5 F5 a Fp
  have hdeg3_le : R.degreeOf 3 ≤ 1 := by
    rw [MvPolynomial.degreeOf_eq_sup]
    refine Finset.sup_le fun m hm => ?_
    have hmc := hRcap m hm
    simp only [Support5Cap, Set.mem_ofPred_eq] at hmc
    omega
  have hdeg3 : R.degreeOf 3 = 1 := le_antisymm hdeg3_le hRW
  have ha5_ne : a5 ≠ 0 := by
    have hne := varCoeff5_degreeOf_ne_zero 3 hRirr.ne_zero
    rwa [hdeg3] at hne
  have ha5_free : IsFree5 3 a5 := isFree5_varCoeff5 3 1 R
  have hF5_free : IsFree5 3 F5 := fun m hm => by
    rw [MvPolynomial.support_neg] at hm; exact isFree5_varCoeff5 3 0 R m hm
  have hndvd : ¬ R ∣ a5 := by
    rintro ⟨q, hq⟩
    have hqne : q ≠ 0 := fun h0 => ha5_ne (by rw [hq, h0, mul_zero])
    have hda : a5.degreeOf 3 = 0 := by
      rw [MvPolynomial.degreeOf_eq_sup]; apply Nat.eq_zero_of_le_zero
      exact Finset.sup_le fun m hm => le_of_eq (ha5_free m hm)
    have hmul := MvPolynomial.degreeOf_mul_eq (n := (3 : Fin 5)) hRirr.ne_zero hqne
    rw [← hq, hda, hdeg3] at hmul; omega
  have ha5_cap : HasCap5 a5 ((rb - 1, rj - 3, 0, 0), 0) := by
    intro u hu
    have hu_coeff : a5.coeff u ≠ 0 := MvPolynomial.mem_support_iff.mp hu
    rw [show a5 = varCoeff5 3 1 R from rfl, coeff_varCoeff5] at hu_coeff
    have hu3 : u 3 = 0 := by by_contra h; rw [ite_eq_right h] at hu_coeff; exact hu_coeff rfl
    rw [ite_eq_left hu3] at hu_coeff
    have hm_in : u + Finsupp.single (3 : Fin 5) 1 ∈ R.support := MvPolynomial.mem_support_iff.mpr hu_coeff
    have hmc := hRcap _ hm_in
    simp only [Support5Cap, Set.mem_ofPred_eq, Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq,
      ite_true, ite_false, add_zero] at hmc ⊢
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  have hF5_cap : HasCap5 F5 ((rb, rj, rc, 0), 0) := by
    intro u hu
    rw [show F5 = -varCoeff5 3 0 R from rfl, MvPolynomial.support_neg] at hu
    have hu_coeff : (varCoeff5 3 0 R).coeff u ≠ 0 := MvPolynomial.mem_support_iff.mp hu
    rw [coeff_varCoeff5] at hu_coeff
    have hu3 : u 3 = 0 := by by_contra h; rw [ite_eq_right h] at hu_coeff; exact hu_coeff rfl
    rw [ite_eq_left hu3, Finsupp.single_zero, add_zero] at hu_coeff
    have hmc := hRcap _ (MvPolynomial.mem_support_iff.mpr hu_coeff)
    simp only [Support5Cap, Set.mem_ofPred_eq] at hmc ⊢
    exact ⟨hmc.1, hmc.2.1, hmc.2.2.1, hmc.2.2.2.1, by omega⟩
  have hReq : R = emb4to5 a * MvPolynomial.X 3 - emb4to5 Fp := by
    have hsum := eq_sum_varCoeff5 3 R
    rw [hdeg3, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, mul_one, pow_one] at hsum
    rw [emb4to5_dropW54_of_isFree5 ha5_free, emb4to5_dropW54_of_isFree5 hF5_free]
    dsimp only [a5, F5]; conv_lhs => rw [hsum]
    ring
  have hwt_a5 : TrueWeightLT5 a5 k p7000 := by
    classical
    obtain ⟨R0, cR, hcR_ne, hR_eq, hR0_wt⟩ := hwt
    let a0 : MvPolynomial (Fin 5) L :=
      ∑ u ∈ R0.support.filter (fun u => u 3 = 1),
        MvPolynomial.monomial (u - Finsupp.single 3 1) (R0.coeff u)
    have ha5_eq : a5 = MvPolynomial.C cR * embedL5 a0 := by
      have hvc_C : ∀ p : Poly5s, varCoeff5 3 1 (MvPolynomial.C cR * p) = MvPolynomial.C cR * varCoeff5 3 1 p := fun p => by
        ext u; rw [MvPolynomial.coeff_C_mul, coeff_varCoeff5, coeff_varCoeff5]
        split_ifs
        · rw [MvPolynomial.coeff_C_mul]
        · rw [mul_zero]
      have hvc_sum : ∀ (s : Finset (Fin 5 →₀ ℕ)) (g : (Fin 5 →₀ ℕ) → Poly5s),
          varCoeff5 3 1 (∑ u ∈ s, g u) = ∑ u ∈ s, varCoeff5 3 1 (g u) := fun s g => by
        ext v; rw [coeff_varCoeff5, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
        split_ifs with hv3
        · exact Finset.sum_congr rfl fun u _ => by rw [coeff_varCoeff5, ite_eq_left hv3]
        · symm; exact Finset.sum_eq_zero fun u _ => by rw [coeff_varCoeff5, ite_eq_right hv3]
      have hvc_mon : ∀ u : Fin 5 →₀ ℕ,
          varCoeff5 3 1 (embedL5 (MvPolynomial.monomial u (R0.coeff u))) =
            if u 3 = 1 then embedL5 (MvPolynomial.monomial (u - Finsupp.single 3 1) (R0.coeff u)) else 0 := fun u => by
        have hemb_mon : ∀ w : Fin 5 →₀ ℕ,
            embedL5 (MvPolynomial.monomial w (R0.coeff u)) =
              MvPolynomial.monomial (Finsupp.single (0 : Fin 5) (w 0) + Finsupp.single 1 (w 1) +
                Finsupp.single 2 (w 2) + Finsupp.single 3 (w 3))
                (algebraMap L BaseField (R0.coeff u) * (algebraMap (Polynomial L) BaseField Polynomial.X) ^ w 4) := fun w => by
          rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, map_mul,
            Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
            Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
            Fin.prod_univ_five, Fin.prod_univ_five]
          simp only [embedL5, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, map_mul, map_pow,
            MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ite_true, ite_false, add_zero, zero_add,
            pow_zero, mul_one]
          ring
        rw [hemb_mon u]
        ext v
        rw [coeff_varCoeff5]
        by_cases hu3 : u 3 = 1
        · rw [ite_eq_left hu3, hemb_mon (u - Finsupp.single 3 1), MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
          by_cases hv3 : v 3 = 0
          · rw [ite_eq_left hv3]
            let u' : Fin 5 →₀ ℕ := u - Finsupp.single (3 : Fin 5) 1
            have hiff : (Finsupp.single (0 : Fin 5) (u 0) + Finsupp.single 1 (u 1) +
                  Finsupp.single 2 (u 2) + Finsupp.single 3 (u 3) = v + Finsupp.single 3 1) ↔
                (Finsupp.single (0 : Fin 5) (u' 0) + Finsupp.single 1 (u' 1) +
                  Finsupp.single 2 (u' 2) + Finsupp.single 3 (u' 3) = v) := by
              constructor <;> intro h <;> ext j <;> have hj := congrArg (fun s : Fin 5 →₀ ℕ => s j) h <;>
                fin_cases j <;> simp [u'] at hj ⊢ <;> omega
            have hu4 : u' 4 = u 4 := by simp [u']
            change (if Finsupp.single (0 : Fin 5) (u 0) + Finsupp.single 1 (u 1) +
                Finsupp.single 2 (u 2) + Finsupp.single 3 (u 3) = v + Finsupp.single 3 1 then _ else 0) =
              if Finsupp.single (0 : Fin 5) (u' 0) + Finsupp.single 1 (u' 1) +
                Finsupp.single 2 (u' 2) + Finsupp.single 3 (u' 3) = v then
                algebraMap L BaseField (R0.coeff u) * (algebraMap (Polynomial L) BaseField Polynomial.X) ^ u' 4 else 0
            rw [hu4]
            by_cases h1 : Finsupp.single (0 : Fin 5) (u 0) + Finsupp.single 1 (u 1) +
                Finsupp.single 2 (u 2) + Finsupp.single 3 (u 3) = v + Finsupp.single 3 1
            · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
            · rw [ite_eq_right h1, ite_eq_right (mt hiff.mpr h1)]
          · rw [ite_eq_right hv3]; symm
            refine ite_eq_right fun h => hv3 ?_
            have h3 := congrArg (fun s : Fin 5 →₀ ℕ => s 3) h
            simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, Fin.reduceEq,
              ite_true, ite_false, add_zero, hu3, tsub_self] at h3
            exact h3.symm
        · rw [ite_eq_right hu3, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
          split_ifs with hv3
          · rw [MvPolynomial.coeff_monomial]; refine ite_eq_right fun h => hu3 ?_
            have h3 := congrArg (fun s : Fin 5 →₀ ℕ => s 3) h
            simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ite_true, ite_false,
              add_zero, zero_add, hv3] at h3
            exact h3
          · rfl
      change varCoeff5 3 1 R = _
      rw [hR_eq, hvc_C, ← R0.support_sum_monomial_coeff, map_sum, hvc_sum]
      congr 1
      dsimp only [a0]; rw [map_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun u _ => hvc_mon u
    refine ⟨a0, cR, hcR_ne, ha5_eq, fun v hv => ?_⟩
    have hv_in : ∃ u ∈ R0.support.filter (fun u => u 3 = 1), u - Finsupp.single 3 1 = v := by
      by_contra hnot; push Not at hnot
      apply MvPolynomial.mem_support_iff.mp hv
      dsimp only [a0]; rw [MvPolynomial.coeff_sum]
      exact Finset.sum_eq_zero fun u hu => by rw [MvPolynomial.coeff_monomial, ite_eq_right (hnot u hu)]
    obtain ⟨u, hu, rfl⟩ := hv_in
    obtain ⟨huR, hu3⟩ := Finset.mem_filter.mp hu
    have hlt := hR0_wt u huR
    simp only [Finsupp.tsub_apply, Finsupp.single_apply, Fin.reduceEq, ite_true, ite_false,
      tsub_zero, hu3, tsub_self, mul_zero, add_zero]
    omega
  have ha_cap : HasCap2D a (rb - 1) (rj - 3) := hasCap2D_dropW54_of_hasCap5 ha5_free ha5_cap
  have ha_Efree : ∀ m ∈ a.support, m 2 = 0 := fun m hm => by
    have hU := (ha_cap m hm).2.2; omega
  have hF_cap : HasCap2D Fp rb rj := hasCap2D_dropW54_of_hasCap5 hF5_free hF5_cap
  exact ⟨ha5_ne, hndvd, ha5_cap, hwt_a5, hReq, ha_cap, ha_Efree, hF_cap⟩

lemma eval_flowA3_polyJetPoint {a Fp : Poly4} (g : Polynomial L)
    (hODE : MvPolynomial.eval (polyJetPoint g) a *
      algebraMap (Polynomial L) BaseField (Polynomial.derivative^[3] g) =
      MvPolynomial.eval (polyJetPoint g) (6 * Fp))
    {f : Poly4} (hfZ : IsZFree f) :
    MvPolynomial.eval (polyJetPoint g) (flowA3 a Fp f) =
      MvPolynomial.eval (polyJetPoint g) a * dX (MvPolynomial.eval (polyJetPoint g) f) := by
  have h2ne : (2 : BaseField) ≠ 0 := two_ne_zero_baseField
  have hd2 : dX (polyJetPoint g 2) =
      (2 : BaseField)⁻¹ * algebraMap (Polynomial L) BaseField (Polynomial.derivative^[3] g) := by
    have h := dX_polyJetPoint_2 g
    apply mul_left_cancel₀ h2ne
    rw [h, ← mul_assoc, mul_inv_cancel₀ h2ne, one_mul]
  have hp3 : MvPolynomial.pderiv 3 f = 0 := by
    ext m; rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_cases hm : m + Finsupp.single 3 1 ∈ f.support
    · have := hfZ _ hm; simp at this
    · rw [MvPolynomial.notMem_support_iff.mp hm]; simp
  rw [dX_eval, Fin.sum_univ_four, dX_polyJetPoint_0, dX_polyJetPoint_1, hd2, dX_polyJetPoint_3,
    hp3, map_zero, zero_mul, add_zero]
  simp only [flowA3, D0_4, map_add, map_mul, map_ofNat, MvPolynomial.eval_X]
  simp only [map_mul, map_ofNat] at hODE
  field_simp [h2ne]
  linear_combination -MvPolynomial.eval (polyJetPoint g) (MvPolynomial.pderiv 2 f) * hODE

lemma eval_prolong3_polyJetPoint {a Fp : Poly4} (ha : IsZFree a) (hF : IsZFree Fp)
    (haE : ∀ m ∈ a.support, m 2 = 0) (g : Polynomial L)
    (hODE : MvPolynomial.eval (polyJetPoint g) a *
      algebraMap (Polynomial L) BaseField (Polynomial.derivative^[3] g) =
      MvPolynomial.eval (polyJetPoint g) (6 * Fp)) :
    ∀ j : ℕ, 3 ≤ j →
      MvPolynomial.eval (polyJetPoint g) (prolong3 a Fp j) =
        MvPolynomial.eval (polyJetPoint g) a ^ (j - 2) *
          algebraMap (Polynomial L) BaseField (Polynomial.derivative^[j] g) := by
  intro j hj
  induction j with
  | zero => omega
  | succ j ih =>
    match j with
    | 0 => omega
    | 1 => omega
    | 2 =>
      simpa [prolong3] using hODE.symm
    | n + 3 =>
      have hprev := ih (by omega)
      simp only [prolong3, map_sub, map_mul, MvPolynomial.eval_C]
      rw [eval_flowA3_polyJetPoint g hODE (isZFree_prolong3 ha hF (n + 3)), hprev,
        dX_mul, dX_pow, dX_algebraMap,
        show (Polynomial.derivative^[n + 3] g).derivative = Polynomial.derivative^[n + 4] g from
          (Function.iterate_succ_apply' Polynomial.derivative (n + 3) g).symm]
      have hdX_a : MvPolynomial.eval (polyJetPoint g) a * dX (MvPolynomial.eval (polyJetPoint g) a) =
          MvPolynomial.eval (polyJetPoint g) a * MvPolynomial.eval (polyJetPoint g) (D0_4 a) := by
        rw [← eval_flowA3_polyJetPoint g hODE ha, flowA3_self_a haE, map_mul]
      simp only [show n + 3 - 2 = n + 1 by omega, show n + 4 - 2 = n + 2 by omega, Nat.add_sub_cancel]
      rw [pow_succ _ (n + 1)]
      linear_combination
        ((n + 1 : ℕ) : BaseField) * MvPolynomial.eval (polyJetPoint g) a ^ n *
          algebraMap (Polynomial L) BaseField (Polynomial.derivative^[n + 3] g) * hdX_a

lemma eval_clearedDerivA3_polyJetPoint {a Fp : Poly4} (ha : IsZFree a) (hF : IsZFree Fp)
    (haE : ∀ m ∈ a.support, m 2 = 0) {k : ℕ} (hk : 3 ≤ k) (g : Polynomial L)
    (hODE : MvPolynomial.eval (polyJetPoint g) a *
      algebraMap (Polynomial L) BaseField (Polynomial.derivative^[3] g) =
      MvPolynomial.eval (polyJetPoint g) (6 * Fp))
    {r : ℕ} (hr : r ≤ k) :
    MvPolynomial.eval (polyJetPoint g) (clearedDerivA3 a Fp k r) =
      MvPolynomial.eval (polyJetPoint g) a ^ (k - 2) *
        algebraMap (Polynomial L) BaseField (Polynomial.derivative^[r] g) := by
  match r with
  | 0 => simp [clearedDerivA3, polyJetPoint]
  | 1 => simp [clearedDerivA3, polyJetPoint]
  | 2 =>
    simp only [clearedDerivA3, map_mul, map_pow, map_ofNat, MvPolynomial.eval_X, polyJetPoint,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Function.iterate_succ_apply',
      Function.iterate_zero, id_eq]
    have h2 : (2 : BaseField) * algebraMap (Polynomial L) BaseField (Koala6971.Order2.hasse2 g) =
        algebraMap (Polynomial L) BaseField g.derivative.derivative := by
      have h := congrArg (algebraMap (Polynomial L) BaseField) (two_mul_hasse2 g)
      simpa only [map_mul, map_ofNat] using h
    rw [h2]
  | r + 3 =>
    simp only [clearedDerivA3, map_mul, map_pow]
    rw [eval_prolong3_polyJetPoint ha hF haE g hODE (r + 3) (by omega), ← mul_assoc, ← pow_add,
      show k - (r + 3) + (r + 3 - 2) = k - 2 by omega]

lemma p7000_prime_supp : Nat.Prime p7000 :=
  (CharP.char_is_prime_or_zero K p7000).resolve_right (by decide)

/-- Polynomial Taylor evaluation identity in char `p7000`: for `U.natDegree <= k < p7000` and `t : E`,
`∑_{r=0}^k (C t - X)^r * C (r!⁻¹) * U^{(r)} = C (U.eval t)`. -/
lemma poly_taylor_eval_const {E : Type*} [Field E] [CharP E p7000]
    {k : ℕ} (hkp : k < p7000) (U : Polynomial E) (hU : U.natDegree ≤ k) (t : E) :
    ∑ r ∈ Finset.range (k + 1),
      (Polynomial.C t - Polynomial.X) ^ r * Polynomial.C ((r.factorial : ℕ) : E)⁻¹ *
        Polynomial.derivative^[r] U =
      Polynomial.C (U.eval t) := by
  have hfac_ne : ∀ n ≤ k, ((n.factorial : ℕ) : E) ≠ 0 := fun n hn h0 => by
    have := p7000_prime_supp.dvd_factorial.mp ((CharP.cast_eq_zero_iff E p7000 n.factorial).mp h0); omega
  have hmon : ∀ (d : ℕ) (a : E), d ≤ k →
      ∑ r ∈ Finset.range (k + 1),
        (Polynomial.C t - Polynomial.X) ^ r * Polynomial.C ((r.factorial : ℕ) : E)⁻¹ *
          Polynomial.derivative^[r] (Polynomial.C a * Polynomial.X ^ d) =
        Polynomial.C (a * t ^ d) := fun d a hd => by
    have hder : ∀ r : ℕ, Polynomial.derivative^[r] (Polynomial.C a * Polynomial.X ^ d) =
        if r ≤ d then Polynomial.C (a * ((d.choose r : ℕ) : E) * ((r.factorial : ℕ) : E)) * Polynomial.X ^ (d - r)
        else 0 := fun r => by
      have hhd := congrFun (Polynomial.factorial_smul_hasseDeriv (R := E) r) (Polynomial.C a * Polynomial.X ^ d)
      rw [← hhd, LinearMap.smul_apply, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.hasseDeriv_monomial, nsmul_eq_mul]
      by_cases hrd : r ≤ d
      · rw [ite_eq_left hrd, ← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_eq_natCast]; simp only [map_mul]; ring
      · rw [ite_eq_right hrd, Nat.choose_eq_zero_of_lt (by omega)]; simp
    simp_rw [hder]
    rw [← Finset.sum_subset (Finset.range_mono (show d + 1 ≤ k + 1 by omega))]
    · have hterm : ∀ r ∈ Finset.range (d + 1),
          (Polynomial.C t - Polynomial.X) ^ r * Polynomial.C ((r.factorial : ℕ) : E)⁻¹ *
            (if r ≤ d then Polynomial.C (a * ((d.choose r : ℕ) : E) * ((r.factorial : ℕ) : E)) * Polynomial.X ^ (d - r) else 0) =
          Polynomial.C a * ((Polynomial.C t - Polynomial.X) ^ r * Polynomial.X ^ (d - r) * ((d.choose r : ℕ) : Polynomial E)) := by
        intro r hr
        have hrd : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rw [ite_eq_left hrd, ← Polynomial.C_eq_natCast]
        have hfne := hfac_ne r (by omega)
        have hc : Polynomial.C ((r.factorial : ℕ) : E)⁻¹ *
            Polynomial.C (a * ((d.choose r : ℕ) : E) * ((r.factorial : ℕ) : E)) =
            Polynomial.C a * Polynomial.C ((d.choose r : ℕ) : E) := by
          rw [← map_mul, ← map_mul]; congr 1; field_simp [hfne]
        calc (Polynomial.C t - Polynomial.X) ^ r * Polynomial.C ((r.factorial : ℕ) : E)⁻¹ *
                (Polynomial.C (a * ((d.choose r : ℕ) : E) * ((r.factorial : ℕ) : E)) * Polynomial.X ^ (d - r))
            = (Polynomial.C t - Polynomial.X) ^ r *
                (Polynomial.C ((r.factorial : ℕ) : E)⁻¹ * Polynomial.C (a * ((d.choose r : ℕ) : E) * ((r.factorial : ℕ) : E))) *
                Polynomial.X ^ (d - r) := by ring
          _ = _ := by rw [hc]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← add_pow, sub_add_cancel, ← map_pow, ← map_mul]
    · intro r _ hnd; rw [Finset.mem_range] at hnd; rw [ite_eq_right (by omega), mul_zero]
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' (p := U) (Nat.lt_succ_of_le hU)]
  have hlin : ∀ r : ℕ, Polynomial.derivative^[r] (∑ d ∈ Finset.range (k + 1), Polynomial.C (U.coeff d) * Polynomial.X ^ d) =
      ∑ d ∈ Finset.range (k + 1), Polynomial.derivative^[r] (Polynomial.C (U.coeff d) * Polynomial.X ^ d) := by
    intro r; induction r with
    | zero => simp
    | succ r ih => rw [Function.iterate_succ_apply', ih, map_sum]; simp_rw [← Function.iterate_succ_apply']
  simp_rw [hlin, Finset.mul_sum]; rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun d hd => hmon d (U.coeff d) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)),
    ← map_sum, ← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hU)]

lemma eval_cutA3_polyJetPoint {a Fp : Poly4} (ha : IsZFree a) (hF : IsZFree Fp)
    (haE : ∀ m ∈ a.support, m 2 = 0) {k : ℕ} (hk : 3 ≤ k) (hkp : k < p7000)
    (g : Polynomial L) (hg_deg : g.natDegree ≤ k)
    (hODE : MvPolynomial.eval (polyJetPoint g) a *
      algebraMap (Polynomial L) BaseField (Polynomial.derivative^[3] g) =
      MvPolynomial.eval (polyJetPoint g) (6 * Fp)) (t0 v0 : L) :
    MvPolynomial.eval (polyJetPoint g) (cutA3 a Fp k (algebraMap L BaseField t0) (algebraMap L BaseField v0)) =
      MvPolynomial.eval (polyJetPoint g) a ^ (k - 2) * algebraMap L BaseField (g.eval t0 - v0) := by
  have : CharP L p7000 := charP_of_injective_algebraMap (algebraMap K L).injective p7000
  dsimp only [cutA3]
  rw [map_sub, map_sum, map_mul, map_pow, MvPolynomial.eval_C, map_sub, mul_sub]
  have hsum : ∑ r ∈ Finset.range (k + 1),
      MvPolynomial.eval (polyJetPoint g)
        (MvPolynomial.C ((algebraMap L BaseField t0 - algebraMap (Polynomial L) BaseField Polynomial.X) ^ r *
          ((r.factorial : ℕ) : BaseField)⁻¹) * clearedDerivA3 a Fp k r) =
      MvPolynomial.eval (polyJetPoint g) a ^ (k - 2) *
        algebraMap (Polynomial L) BaseField
          (∑ r ∈ Finset.range (k + 1),
            (Polynomial.C t0 - Polynomial.X) ^ r * Polynomial.C ((r.factorial : ℕ) : L)⁻¹ *
              Polynomial.derivative^[r] g) := by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [map_mul, MvPolynomial.eval_C, eval_clearedDerivA3_polyJetPoint ha hF haE hk g hODE
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)), map_mul, map_mul, map_pow, map_sub,
      show algebraMap (Polynomial L) BaseField (Polynomial.C t0) = algebraMap L BaseField t0 from rfl,
      show algebraMap (Polynomial L) BaseField (Polynomial.C ((r.factorial : ℕ) : L)⁻¹) =
        ((r.factorial : ℕ) : BaseField)⁻¹ by
        change algebraMap L BaseField ((r.factorial : ℕ) : L)⁻¹ = _; rw [map_inv₀, map_natCast]]
    ring
  rw [hsum, poly_taylor_eval_const hkp g hg_deg t0,
    show algebraMap (Polynomial L) BaseField (Polynomial.C (g.eval t0)) = algebraMap L BaseField (g.eval t0) from rfl]
  ring

end

end Koala7065.QuadSupport

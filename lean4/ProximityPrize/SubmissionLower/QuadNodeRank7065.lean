import ProximityPrize.SubmissionLower.Order2BankCore

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

/-!
# Order-3 (`QuadSupport`) 4D Box, Hasse Shift, Nominal Rank, and `mod-R` Quotient Lemma

Builds the characteristic-free algebraic core for Order-3 (`Y, Z, E, W` with `W = H_3(Y)`)
over any field `F`:

1. **Order-3 Jet Algebra & Quartic Contact (`hasse3`, `quartic_remainder_dvd`, `evalAt3_contact_mod`):**
   Defines `JetPolys3 R := MvPolynomial (Fin 4) (Polynomial R)` (`0:Y, 1:Z, 2:E, 3:W`),
   the physical Hasse shift `quadShift x r` (`X ↦ X + x`, `Y ↦ r + η + X·Z - X²·E + X³·W`),
   the contact valuation ideal `contactIdeal m` (`a + 4 e₀ ≥ m`), and exact contact along
   both direct solutions (`evalAt3_contact`) and `mod-R` quotient solutions (`evalAt3_contact_mod`).
2. **Valuation Additivity & Exact Box-Ideal Intersection (`box_inter_ideal_eq`):**
   A single domain top homogeneous-part theorem proves valuation additivity for all
   five box invariants (`degQ`, `degV`, `degC`, `degD`, `trueWt k`) and the contact valuation
   `contactVal`, yielding `V_D ∩ ⟨R⟩ = R · V_{D - R}` without Grobner bases.
3. **Orthogonal `(q, g)` Block Decomposition & Nominal Rank Bound (`rank3`, `quadLocalRank_le`):**
   Decomposes `quadTrunc m ∘ quadShift x r` via `recenter3 x r` and `pureQuadShift` into
   orthogonal `(q, g)` blocks, proving `finrank (range (Φ_i^(m)|_S)) ≤ rank3 m B J C D`.
4. **Exact `mod-R` Quotient Rank Lemma (`quotient_rank_le`, `exists_modR_interpolant`):**
   Uses `contactVal_mul` to show `ker (H ↦ Φ_i(R)·Φ_i(H) mod I_m) = ker (Φ_i^(m - o_i))`,
   proving the exact characteristic-free quotient rank inequality and interpolant existence
   criterion reused by Phase B (`QuadModR7065`), plus the `F[E, W, R]` leading-monomial
   independence lemma `linearIndependent_of_hasEWRLead`.
-/

namespace Koala7065.QuadNodeRank

open Polynomial MvPolynomial Finset
open Koala6971.Order2 (hasse2 hasse2_add hasse2_mul hasse2_C hasse2_X)
open scoped Polynomial BigOperators

/-! ### 1. Order-3 Jet Algebra, `hasse3`, and Quartic Remainder Identity -/

/-- Order-3 static jet polynomials `R[X][Y, Z, E, W]` (`X 0 = Y, X 1 = Z, X 2 = E, X 3 = W`). -/
abbrev JetPolys3 (R : Type*) [CommRing R] := MvPolynomial (Fin 4) (Polynomial R)

/-- Third Hasse derivative on univariate polynomials. -/
noncomputable def hasse3 {R : Type*} [CommRing R] (f : Polynomial R) : Polynomial R :=
  Polynomial.hasseDeriv 3 f

theorem hasse3_add {R : Type*} [CommRing R] (f g : Polynomial R) :
    hasse3 (f + g) = hasse3 f + hasse3 g :=
  map_add (Polynomial.hasseDeriv 3) f g

theorem hasse3_C {R : Type*} [CommRing R] (a : R) :
    hasse3 (Polynomial.C a) = 0 := by
  unfold hasse3
  ext n
  rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_zero, Polynomial.coeff_C]
  simp

theorem hasse3_X {R : Type*} [CommRing R] :
    hasse3 (Polynomial.X (R := R)) = 0 := by
  unfold hasse3
  ext n
  rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_zero, Polynomial.coeff_X]
  simp

theorem hasse3_natDegree_le {R : Type*} [CommRing R] (f : Polynomial R) :
    (hasse3 f).natDegree ≤ f.natDegree - 3 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [hasse3, Polynomial.hasseDeriv_coeff]
  have hgt : f.natDegree < n + 3 := by omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero]

private theorem taylorAlgHom_hasseDeriv {R : Type*} [CommRing R] (x : R) (k : ℕ)
    (f : Polynomial R) :
    Polynomial.taylorAlgHom x (Polynomial.hasseDeriv k f) =
      Polynomial.hasseDeriv k (Polynomial.taylorAlgHom x f) := by
  ext n
  change (Polynomial.taylor x (Polynomial.hasseDeriv k f)).coeff n =
    (Polynomial.hasseDeriv k (Polynomial.taylor x f)).coeff n
  rw [Polynomial.taylor_coeff, Polynomial.hasseDeriv_coeff, Polynomial.taylor_coeff]
  have hcomp : Polynomial.hasseDeriv n (Polynomial.hasseDeriv k f) =
      (((n + k).choose k : ℕ) : R) • Polynomial.hasseDeriv (n + k) f := by
    ext j
    simp only [Polynomial.hasseDeriv_coeff, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    have hch : (j + n).choose n * (j + n + k).choose k =
        (n + k).choose k * (j + (n + k)).choose (n + k) := by
      have hmul := Nat.choose_mul (n := j + n + k) (k := n + k) (s := k) (by omega)
      have hsub1 : j + n + k - k = j + n := by omega
      have hsub2 : n + k - k = n := by omega
      have hadd : j + (n + k) = j + n + k := by omega
      rw [hsub1, hsub2] at hmul
      rw [hadd]
      linarith
    have hchR : (((j + n).choose n : R) * ((j + n + k).choose k : R)) =
        (((n + k).choose k : R) * ((j + (n + k)).choose (n + k) : R)) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, hch]
    have hadd : j + n + k = j + (n + k) := by omega
    rw [hadd] at hchR ⊢
    linear_combination hchR * f.coeff (j + (n + k))
  rw [hcomp, Polynomial.eval_smul, smul_eq_mul]

/-- Core Order-3 Taylor remainder identity over any commutative ring `R`: if `f.eval x = r`, then
`(X - C x)^4 ∣ f - C r - (X - C x) * f' + (X - C x)^2 * H₂(f) - (X - C x)^3 * H₃(f)`. -/
theorem quartic_remainder_dvd {R : Type*} [CommRing R] (f : Polynomial R) (x r : R)
    (hval : f.eval x = r) :
    (Polynomial.X - Polynomial.C x) ^ 4 ∣
      f - Polynomial.C r - (Polynomial.X - Polynomial.C x) * f.derivative +
        (Polynomial.X - Polynomial.C x) ^ 2 * hasse2 f -
        (Polynomial.X - Polynomial.C x) ^ 3 * hasse3 f := by
  let g := f - Polynomial.C r - (Polynomial.X - Polynomial.C x) * f.derivative +
    (Polynomial.X - Polynomial.C x) ^ 2 * hasse2 f -
    (Polynomial.X - Polynomial.C x) ^ 3 * hasse3 f
  change (Polynomial.X - Polynomial.C x) ^ 4 ∣ g
  have hderiv : Polynomial.taylorAlgHom x f.derivative = (Polynomial.taylorAlgHom x f).derivative := by
    have h1 := taylorAlgHom_hasseDeriv x 1 f
    simpa [Polynomial.hasseDeriv_one] using h1
  have hh2 : Polynomial.taylorAlgHom x (hasse2 f) = hasse2 (Polynomial.taylorAlgHom x f) :=
    taylorAlgHom_hasseDeriv x 2 f
  have hh3 : Polynomial.taylorAlgHom x (hasse3 f) = hasse3 (Polynomial.taylorAlgHom x f) :=
    taylorAlgHom_hasseDeriv x 3 f
  have hshift : Polynomial.taylorAlgHom x g =
      Polynomial.taylorAlgHom x f - Polynomial.C r -
        Polynomial.X * (Polynomial.taylorAlgHom x f).derivative +
        Polynomial.X ^ 2 * hasse2 (Polynomial.taylorAlgHom x f) -
        Polynomial.X ^ 3 * hasse3 (Polynomial.taylorAlgHom x f) := by
    simp only [g, map_add, map_sub, map_mul, map_pow, hderiv, hh2, hh3]
    have hC : Polynomial.taylorAlgHom x (Polynomial.C r) = Polynomial.C r := Polynomial.taylor_C x r
    have hCx : Polynomial.taylorAlgHom x (Polynomial.C x) = Polynomial.C x := Polynomial.taylor_C x x
    have hX : Polynomial.taylorAlgHom x Polynomial.X = Polynomial.X + Polynomial.C x := Polynomial.taylor_X x
    rw [hC, hCx, hX, add_sub_cancel_right]
  have hX4 : Polynomial.X ^ 4 ∣ Polynomial.taylorAlgHom x g := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [hshift]
    let t := Polynomial.taylorAlgHom x f
    have ht0 : t.coeff 0 = r := by
      change (Polynomial.taylor x f).coeff 0 = r
      rw [Polynomial.taylor_coeff_zero, hval]
    have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases hd_cases with rfl | rfl | rfl | rfl
    · simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_zero,
        Polynomial.coeff_X_mul_zero]
      have hsq : (Polynomial.X ^ 2 * hasse2 t).coeff 0 = 0 := by
        rw [Polynomial.coeff_X_pow_mul']; simp
      have hcu : (Polynomial.X ^ 3 * hasse3 t).coeff 0 = 0 := by
        rw [Polynomial.coeff_X_pow_mul']; simp
      change t.coeff 0 - r - 0 + (Polynomial.X ^ 2 * hasse2 t).coeff 0 -
        (Polynomial.X ^ 3 * hasse3 t).coeff 0 = 0
      rw [ht0, hsq, hcu]; ring
    · simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C,
        Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
      have hsq : (Polynomial.X ^ 2 * hasse2 t).coeff 1 = 0 := by
        rw [Polynomial.coeff_X_pow_mul']; simp
      have hcu : (Polynomial.X ^ 3 * hasse3 t).coeff 1 = 0 := by
        rw [Polynomial.coeff_X_pow_mul']; simp
      change t.coeff 1 - 0 - (t.coeff (0 + 1) * ((0 : ℕ) + 1 : R)) +
        (Polynomial.X ^ 2 * hasse2 t).coeff 1 - (Polynomial.X ^ 3 * hasse3 t).coeff 1 = 0
      rw [hsq, hcu]; simp
    · simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C,
        Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
      have hsq : (Polynomial.X ^ 2 * hasse2 t).coeff 2 = (hasse2 t).coeff 0 := by
        simpa using Polynomial.coeff_X_pow_mul (hasse2 t) 2 0
      have hcu : (Polynomial.X ^ 3 * hasse3 t).coeff 2 = 0 := by
        rw [Polynomial.coeff_X_pow_mul']; simp
      change t.coeff 2 - 0 - (t.coeff (1 + 1) * ((1 : ℕ) + 1 : R)) +
        (Polynomial.X ^ 2 * hasse2 t).coeff 2 - (Polynomial.X ^ 3 * hasse3 t).coeff 2 = 0
      rw [hsq, hcu, hasse2, Polynomial.hasseDeriv_coeff]
      norm_num; ring
    · simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C,
        Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
      have hsq : (Polynomial.X ^ 2 * hasse2 t).coeff 3 = (hasse2 t).coeff 1 := by
        simpa using Polynomial.coeff_X_pow_mul (hasse2 t) 2 1
      have hcu : (Polynomial.X ^ 3 * hasse3 t).coeff 3 = (hasse3 t).coeff 0 := by
        simpa using Polynomial.coeff_X_pow_mul (hasse3 t) 3 0
      change t.coeff 3 - 0 - (t.coeff (2 + 1) * ((2 : ℕ) + 1 : R)) +
        (Polynomial.X ^ 2 * hasse2 t).coeff 3 - (Polynomial.X ^ 3 * hasse3 t).coeff 3 = 0
      rw [hsq, hcu, hasse2, hasse3, Polynomial.hasseDeriv_coeff, Polynomial.hasseDeriv_coeff]
      norm_num; ring
  obtain ⟨q, hq⟩ := hX4
  refine ⟨Polynomial.taylorAlgHom (-x) q, ?_⟩
  have hback := congrArg (Polynomial.taylorAlgHom (-x)) hq
  have hcancel : Polynomial.taylorAlgHom (-x) (Polynomial.taylorAlgHom x g) = g := by
    change Polynomial.taylor (-x) (Polynomial.taylor x g) = g
    rw [Polynomial.taylor_taylor, neg_add_cancel, Polynomial.taylor_zero]
  rw [hcancel, map_mul, map_pow] at hback
  have hXneg : Polynomial.taylorAlgHom (-x) Polynomial.X = Polynomial.X - Polynomial.C x := by
    change Polynomial.taylor (-x) Polynomial.X = _
    rw [Polynomial.taylor_X, map_neg, sub_eq_add_neg]
  rw [hXneg] at hback
  exact hback

/-! ### 2. 4D Exponents, Contact Weight, Hasse Shift, and Contact Ideal -/

/-- Total jet-variable degree `e₀ + e₁ + e₂ + e₃`. -/
def quadGrade (e : Fin 4 →₀ ℕ) : ℕ := e 0 + e 1 + e 2 + e 3

/-- Weighted jet order `e₁ + 2 e₂ + 3 e₃`. -/
def quadJetOrder (e : Fin 4 →₀ ℕ) : ℕ := e 1 + 2 * e 2 + 3 * e 3

/-- Local contact weight `a + 4 e₀` on `t^a η^{e₀} Z^{e₁} E^{e₂} W^{e₃}`. -/
def contactWeight (e : Fin 4 →₀ ℕ) (a : ℕ) : ℕ := a + 4 * e 0

/-- Conserved `(t - j)` block grade `(a : ℤ) - (e₁ + 2 e₂ + 3 e₃)`. -/
def quadBlockG (e : Fin 4 →₀ ℕ) (a : ℕ) : ℤ := (a : ℤ) - (quadJetOrder e : ℤ)

/-- Order-3 4D box predicate `q ≤ B, v ≤ J, e₂ ≤ C, e₃ ≤ D`. -/
def QuadBox (B J C D : ℕ) (e : Fin 4 →₀ ℕ) : Prop :=
  quadGrade e ≤ B ∧ quadJetOrder e ≤ J ∧ e 2 ≤ C ∧ e 3 ≤ D

instance instDecidableQuadBox (B J C D : ℕ) (e : Fin 4 →₀ ℕ) :
    Decidable (QuadBox B J C D e) := by
  unfold QuadBox; infer_instance

/-- Coefficient of `X^a · (Y^{e₀} Z^{e₁} E^{e₂} W^{e₃})` in `P : JetPolys3 R`. -/
def coeff3 {R : Type*} [CommRing R] (P : JetPolys3 R) (e : Fin 4 →₀ ℕ) (a : ℕ) : R :=
  (P.coeff e).coeff a

@[simp] theorem coeff3_zero {R : Type*} [CommRing R] (e : Fin 4 →₀ ℕ) (a : ℕ) :
    coeff3 (0 : JetPolys3 R) e a = 0 := by simp [coeff3]

@[simp] theorem coeff3_add {R : Type*} [CommRing R] (P Q : JetPolys3 R)
    (e : Fin 4 →₀ ℕ) (a : ℕ) :
    coeff3 (P + Q) e a = coeff3 P e a + coeff3 Q e a := by simp [coeff3]

@[simp] theorem coeff3_smul {R : Type*} [CommRing R] (c : R) (P : JetPolys3 R)
    (e : Fin 4 →₀ ℕ) (a : ℕ) :
    coeff3 (c • P) e a = c * coeff3 P e a := by
  simp [coeff3, smul_eq_mul]

theorem coeff3_sum {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι) (f : ι → JetPolys3 R)
    (e : Fin 4 →₀ ℕ) (a : ℕ) :
    coeff3 (∑ i ∈ s, f i) e a = ∑ i ∈ s, coeff3 (f i) e a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, coeff3_add, ih, Finset.sum_insert hi]

theorem jetPolys3_ext {R : Type*} [CommRing R] {P Q : JetPolys3 R}
    (h : ∀ e a, coeff3 P e a = coeff3 Q e a) : P = Q := by
  apply MvPolynomial.ext; intro e
  ext a
  exact h e a

/-- Monomial constructor `c · X^a · Y^{e₀} Z^{e₁} E^{e₂} W^{e₃}` in `JetPolys3 R`. -/
noncomputable def mono3 {R : Type*} [CommRing R] (e : Fin 4 →₀ ℕ) (a : ℕ) (c : R) : JetPolys3 R :=
  MvPolynomial.monomial e (Polynomial.monomial a c)

theorem coeff3_mono3 {R : Type*} [CommRing R] (e e' : Fin 4 →₀ ℕ) (a a' : ℕ) (c : R) :
    coeff3 (mono3 e a c) e' a' = if e = e' ∧ a = a' then c else 0 := by
  unfold coeff3 mono3
  rw [MvPolynomial.coeff_monomial]
  by_cases he : e = e'
  · subst he
    simp only [↓reduceIte, true_and, Polynomial.coeff_monomial, Finsupp.single_apply]
  · simp [he]

theorem mono3_decomp {R : Type*} [CommRing R] (e : Fin 4 →₀ ℕ) (a : ℕ) (c : R) :
    mono3 e a c = MvPolynomial.C (Polynomial.monomial a c) *
      (MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ e 1 *
       MvPolynomial.X 2 ^ e 2 * MvPolynomial.X 3 ^ e 3) := by
  unfold mono3
  rw [MvPolynomial.monomial_eq]
  congr 1
  rw [Finsupp.prod]
  have hfin : (∏ i ∈ e.support, (MvPolynomial.X i : JetPolys3 R) ^ e i) =
      ∏ i : Fin 4, (MvPolynomial.X i : JetPolys3 R) ^ e i := by
    apply Finset.prod_subset (Finset.subset_univ _)
    intro i _ hi
    rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
  rw [hfin, Fin.prod_univ_four]

noncomputable section

section ShiftAndContact

variable {R : Type*} [CommRing R]

/-- Evaluate `P : JetPolys3 R` along `(f, f', H₂(f), H₃(f))`. -/
def evalAt3 (P : JetPolys3 R) (f : Polynomial R) : Polynomial R :=
  MvPolynomial.eval₂Hom (RingHom.id (Polynomial R)) ![f, f.derivative, hasse2 f, hasse3 f] P

@[simp] theorem evalAt3_add (P Q : JetPolys3 R) (f : Polynomial R) :
    evalAt3 (P + Q) f = evalAt3 P f + evalAt3 Q f := map_add _ P Q

@[simp] theorem evalAt3_sub (P Q : JetPolys3 R) (f : Polynomial R) :
    evalAt3 (P - Q) f = evalAt3 P f - evalAt3 Q f := map_sub _ P Q

@[simp] theorem evalAt3_mul (P Q : JetPolys3 R) (f : Polynomial R) :
    evalAt3 (P * Q) f = evalAt3 P f * evalAt3 Q f := map_mul _ P Q

@[simp] theorem evalAt3_C (p : Polynomial R) (f : Polynomial R) :
    evalAt3 (MvPolynomial.C p) f = p := by simp [evalAt3]

/-- Recentering automorphism `X ↦ X + x`, `Y ↦ Y + r`, fixing `Z, E, W`. -/
def recenter3 (x r : R) : JetPolys3 R →ₐ[R] JetPolys3 R :=
  let ev : JetPolys3 R →ₐ[Polynomial R] JetPolys3 R :=
    MvPolynomial.aeval
      ![MvPolynomial.C (Polynomial.C r) + MvPolynomial.X 0,
        MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3]
  (ev.restrictScalars R).comp (MvPolynomial.mapAlgHom (R := R) (Polynomial.taylorAlgHom x))

/-- Pure Order-3 Hasse shift fixing `X, Z, E, W` and sending
`Y ↦ η + X·Z - X²·E + X³·W`. Preserves `(quadGrade, quadBlockG)` exactly! -/
def pureQuadShift : JetPolys3 R →ₐ[R] JetPolys3 R :=
  (MvPolynomial.aeval
    ![MvPolynomial.X 0 + MvPolynomial.C (Polynomial.X (R := R)) * MvPolynomial.X 1 -
        MvPolynomial.C ((Polynomial.X (R := R)) ^ 2) * MvPolynomial.X 2 +
        MvPolynomial.C ((Polynomial.X (R := R)) ^ 3) * MvPolynomial.X 3,
      MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3]).restrictScalars R

/-- Inverse of `pureQuadShift`: sends `η ↦ Y - X·Z + X²·E - X³·W`. -/
def pureQuadUnshift : JetPolys3 R →ₐ[R] JetPolys3 R :=
  (MvPolynomial.aeval
    ![MvPolynomial.X 0 - MvPolynomial.C (Polynomial.X (R := R)) * MvPolynomial.X 1 +
        MvPolynomial.C ((Polynomial.X (R := R)) ^ 2) * MvPolynomial.X 2 -
        MvPolynomial.C ((Polynomial.X (R := R)) ^ 3) * MvPolynomial.X 3,
      MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3]).restrictScalars R

/-- Full Order-3 physical Hasse shift at `(x, r)`: `quadShift x r = pureQuadShift ∘ recenter3 x r`. -/
def quadShift (x r : R) : JetPolys3 R →ₐ[R] JetPolys3 R :=
  pureQuadShift.comp (recenter3 x r)

theorem recenter3_C (x r : R) (p : Polynomial R) :
    recenter3 x r (MvPolynomial.C p) = MvPolynomial.C (Polynomial.taylor x p) := by
  simp [recenter3, Polynomial.taylorAlgHom]

theorem recenter3_X0 (x r : R) :
    recenter3 x r (MvPolynomial.X 0) = MvPolynomial.C (Polynomial.C r) + MvPolynomial.X 0 := by
  simp [recenter3]

theorem recenter3_X1 (x r : R) : recenter3 x r (MvPolynomial.X 1) = MvPolynomial.X 1 := by
  simp [recenter3]

theorem recenter3_X2 (x r : R) : recenter3 x r (MvPolynomial.X 2) = MvPolynomial.X 2 := by
  simp [recenter3]

theorem recenter3_X3 (x r : R) : recenter3 x r (MvPolynomial.X 3) = MvPolynomial.X 3 := by
  simp [recenter3]

theorem pureQuadShift_C (p : Polynomial R) :
    pureQuadShift (MvPolynomial.C p) = MvPolynomial.C p := by
  simp [pureQuadShift]

theorem pureQuadShift_X0 :
    pureQuadShift (MvPolynomial.X 0 : JetPolys3 R) =
      MvPolynomial.X 0 + MvPolynomial.C Polynomial.X * MvPolynomial.X 1 -
        MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 2 +
        MvPolynomial.C (Polynomial.X ^ 3) * MvPolynomial.X 3 := by
  simp [pureQuadShift]

theorem pureQuadShift_X1 : pureQuadShift (MvPolynomial.X 1 : JetPolys3 R) = MvPolynomial.X 1 := by
  simp [pureQuadShift]

theorem pureQuadShift_X2 : pureQuadShift (MvPolynomial.X 2 : JetPolys3 R) = MvPolynomial.X 2 := by
  simp [pureQuadShift]

theorem pureQuadShift_X3 : pureQuadShift (MvPolynomial.X 3 : JetPolys3 R) = MvPolynomial.X 3 := by
  simp [pureQuadShift]

theorem pureQuadUnshift_comp_pureQuadShift :
    (pureQuadUnshift (R := R)).comp (pureQuadShift (R := R)) = AlgHom.id R (JetPolys3 R) := by
  apply MvPolynomial.algHom_ext'
  · apply AlgHom.ext; intro p; simp [pureQuadUnshift, pureQuadShift]
  · intro i
    fin_cases i
    · simp [pureQuadUnshift, pureQuadShift]; ring
    · simp [pureQuadUnshift, pureQuadShift]
    · simp [pureQuadUnshift, pureQuadShift]
    · simp [pureQuadUnshift, pureQuadShift]

theorem pureQuadShift_comp_pureQuadUnshift :
    (pureQuadShift (R := R)).comp (pureQuadUnshift (R := R)) = AlgHom.id R (JetPolys3 R) := by
  apply MvPolynomial.algHom_ext'
  · apply AlgHom.ext; intro p; simp [pureQuadUnshift, pureQuadShift]
  · intro i
    fin_cases i
    · simp [pureQuadUnshift, pureQuadShift]; ring
    · simp [pureQuadUnshift, pureQuadShift]
    · simp [pureQuadUnshift, pureQuadShift]
    · simp [pureQuadUnshift, pureQuadShift]

theorem recenter3_comp_neg (x r : R) :
    (recenter3 (-x) (-r)).comp (recenter3 x r) = AlgHom.id R (JetPolys3 R) := by
  apply MvPolynomial.algHom_ext'
  · apply AlgHom.ext; intro p
    change recenter3 (-x) (-r) (recenter3 x r (MvPolynomial.C p)) = MvPolynomial.C p
    rw [recenter3_C, recenter3_C, Polynomial.taylor_taylor, neg_add_cancel, Polynomial.taylor_zero]
  · intro i
    change recenter3 (-x) (-r) (recenter3 x r (MvPolynomial.X i)) = MvPolynomial.X i
    fin_cases i
    · change recenter3 (-x) (-r) (recenter3 x r (MvPolynomial.X 0)) = MvPolynomial.X 0
      rw [recenter3_X0, map_add, recenter3_C, recenter3_X0, Polynomial.taylor_C, map_neg, map_neg]
      ring
    · change recenter3 (-x) (-r) (recenter3 x r (MvPolynomial.X 1)) = MvPolynomial.X 1
      rw [recenter3_X1, recenter3_X1]
    · change recenter3 (-x) (-r) (recenter3 x r (MvPolynomial.X 2)) = MvPolynomial.X 2
      rw [recenter3_X2, recenter3_X2]
    · change recenter3 (-x) (-r) (recenter3 x r (MvPolynomial.X 3)) = MvPolynomial.X 3
      rw [recenter3_X3, recenter3_X3]

theorem recenter3_neg_comp (x r : R) :
    (recenter3 x r).comp (recenter3 (-x) (-r)) = AlgHom.id R (JetPolys3 R) := by
  have h := recenter3_comp_neg (-x) (-r)
  rw [neg_neg, neg_neg] at h
  exact h

theorem quadShift_apply (x r : R) (P : JetPolys3 R) :
    quadShift x r P = pureQuadShift (recenter3 x r P) := rfl

theorem quadShift_bijective (x r : R) : Function.Bijective (quadShift x r) := by
  have hL : Function.LeftInverse (fun P => recenter3 (-x) (-r) (pureQuadUnshift P)) (quadShift x r) := by
    intro P
    dsimp only
    rw [quadShift_apply]
    have h1 := AlgHom.congr_fun (pureQuadUnshift_comp_pureQuadShift (R := R)) (recenter3 x r P)
    rw [AlgHom.comp_apply, AlgHom.id_apply] at h1
    rw [h1]
    have h2 := AlgHom.congr_fun (recenter3_comp_neg x r) P
    rw [AlgHom.comp_apply, AlgHom.id_apply] at h2
    exact h2
  have hR : Function.RightInverse (fun P => recenter3 (-x) (-r) (pureQuadUnshift P)) (quadShift x r) := by
    intro P
    dsimp only
    rw [quadShift_apply]
    have h1 := AlgHom.congr_fun (recenter3_neg_comp x r) (pureQuadUnshift P)
    rw [AlgHom.comp_apply, AlgHom.id_apply] at h1
    rw [h1]
    have h2 := AlgHom.congr_fun (pureQuadShift_comp_pureQuadUnshift (R := R)) P
    rw [AlgHom.comp_apply, AlgHom.id_apply] at h2
    exact h2
  exact ⟨hL.injective, hR.surjective⟩

theorem quadShift_injective (x r : R) : Function.Injective (quadShift x r) :=
  (quadShift_bijective x r).1

/-- Contact ideal `I_m = {P | ∀ e a, a + 4 e₀ < m → coeff3 P e a = 0}` in `JetPolys3 R`. -/
def contactIdeal (m : ℕ) : Ideal (JetPolys3 R) where
  carrier := {P | ∀ e a, contactWeight e a < m → coeff3 P e a = 0}
  zero_mem' := by intro _ _ _; exact coeff3_zero _ _
  add_mem' := by
    intro P Q hP hQ e a hlt
    rw [coeff3_add, hP e a hlt, hQ e a hlt, add_zero]
  smul_mem' := by
    intro Q P hP e a hlt
    change coeff3 (Q * P) e a = 0
    unfold coeff3
    rw [MvPolynomial.coeff_mul, Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    rintro ⟨e₁, e₂⟩ he
    rw [Finset.mem_antidiagonal] at he
    rw [Polynomial.coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨a₁, a₂⟩ ha
    rw [Finset.mem_antidiagonal] at ha
    have hlt2 : contactWeight e₂ a₂ < m := by
      unfold contactWeight at hlt ⊢
      have he0 : e₁ 0 + e₂ 0 = e 0 := by
        have := congrArg (fun f : Fin 4 →₀ ℕ => f 0) he
        simpa using this
      omega
    change coeff3 Q e₁ a₁ * coeff3 P e₂ a₂ = 0
    rw [hP e₂ a₂ hlt2, mul_zero]

theorem mem_contactIdeal_iff {m : ℕ} {P : JetPolys3 R} :
    P ∈ contactIdeal m ↔ ∀ e a, contactWeight e a < m → coeff3 P e a = 0 := Iff.rfl

theorem contactIdeal_anti {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    (contactIdeal m₂ : Ideal (JetPolys3 R)) ≤ contactIdeal m₁ :=
  fun _ hP e a hlt => hP e a (lt_of_lt_of_le hlt h)

/-- Core Order-3 contact lemma: if `quadShift x r P ∈ contactIdeal m` and `f.eval x = r`,
then `(X - C x)^m ∣ evalAt3 P f`. -/
theorem evalAt3_contact {m : ℕ} {P : JetPolys3 R} {x r : R}
    (hP : quadShift x r P ∈ contactIdeal m) (f : Polynomial R) (hval : f.eval x = r) :
    (Polynomial.X - Polynomial.C x) ^ m ∣ evalAt3 P f := by
  let t : Polynomial R := Polynomial.X - Polynomial.C x
  let η : Polynomial R := f - Polynomial.C r - t * f.derivative +
    t ^ 2 * hasse2 f - t ^ 3 * hasse3 f
  have hη : t ^ 4 ∣ η := quartic_remainder_dvd f x r hval
  let baseEv : Polynomial R →+* Polynomial R :=
    Polynomial.eval₂RingHom Polynomial.C t
  let evPhys : JetPolys3 R →+* Polynomial R :=
    MvPolynomial.eval₂Hom baseEv ![η, f.derivative, hasse2 f, hasse3 f]
  have hbase_comp : ∀ q : Polynomial R, baseEv (Polynomial.taylor x q) = q := by
    have hhom : baseEv.comp (Polynomial.taylorAlgHom x).toRingHom = RingHom.id (Polynomial R) := by
      apply Polynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.taylorAlgHom_apply, Polynomial.taylor_C, RingHom.id_apply,
          baseEv, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.taylorAlgHom_apply, Polynomial.taylor_X, map_add, RingHom.id_apply,
          baseEv, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Polynomial.eval₂_C,
          t, sub_add_cancel]
    intro q
    exact RingHom.congr_fun hhom q
  have hcomp : ∀ Q₀ : JetPolys3 R, evPhys (quadShift x r Q₀) = evalAt3 Q₀ f := by
    let evEval3 : JetPolys3 R →+* Polynomial R :=
      MvPolynomial.eval₂Hom (RingHom.id (Polynomial R)) ![f, f.derivative, hasse2 f, hasse3 f]
    have hhom : evPhys.comp (quadShift x r).toRingHom = evEval3 := by
      apply MvPolynomial.ringHom_ext
      · intro p
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [quadShift_apply, recenter3_C, pureQuadShift_C]
        change evPhys (MvPolynomial.C (Polynomial.taylor x p)) = evEval3 (MvPolynomial.C p)
        simp only [evPhys, evEval3, MvPolynomial.eval₂Hom_C, RingHom.id_apply]
        exact hbase_comp p
      · intro i
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        fin_cases i
        · change evPhys (pureQuadShift (recenter3 x r (MvPolynomial.X 0))) = evEval3 (MvPolynomial.X 0)
          rw [recenter3_X0, map_add, pureQuadShift_C, pureQuadShift_X0]
          simp only [map_add, map_sub, map_mul, evPhys, evEval3, MvPolynomial.eval₂Hom_C,
            MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
          have hC : baseEv (Polynomial.C r) = Polynomial.C r := by
            simp [baseEv, Polynomial.eval₂_C]
          have hX : baseEv Polynomial.X = t := by
            simp [baseEv, Polynomial.eval₂_X]
          have hX2 : baseEv (Polynomial.X ^ 2) = t ^ 2 := by rw [map_pow, hX]
          have hX3 : baseEv (Polynomial.X ^ 3) = t ^ 3 := by rw [map_pow, hX]
          rw [hC, hX, hX2, hX3]
          dsimp only [η]; ring
        · change evPhys (pureQuadShift (recenter3 x r (MvPolynomial.X 1))) = evEval3 (MvPolynomial.X 1)
          rw [recenter3_X1, pureQuadShift_X1]; simp [evPhys, evEval3]
        · change evPhys (pureQuadShift (recenter3 x r (MvPolynomial.X 2))) = evEval3 (MvPolynomial.X 2)
          rw [recenter3_X2, pureQuadShift_X2]; simp [evPhys, evEval3]
        · change evPhys (pureQuadShift (recenter3 x r (MvPolynomial.X 3))) = evEval3 (MvPolynomial.X 3)
          rw [recenter3_X3, pureQuadShift_X3]; simp [evPhys, evEval3]
    intro Q₀
    exact RingHom.congr_fun hhom Q₀
  rw [← hcomp P]
  set Q := quadShift x r P
  rw [Q.as_sum, map_sum]
  apply Finset.dvd_sum
  intro e _
  rw [MvPolynomial.monomial_eq, map_mul]
  have hevC : evPhys (MvPolynomial.C (Q.coeff e)) = baseEv (Q.coeff e) := by
    simp [evPhys]
  rw [hevC]
  have hpoly : baseEv (Q.coeff e) = ∑ a ∈ (Q.coeff e).support, Polynomial.C (coeff3 Q e a) * t ^ a := by
    conv_lhs => rw [(Q.coeff e).as_sum_support]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [baseEv, Polynomial.eval₂_monomial, coeff3]
  rw [hpoly, Finset.sum_mul]
  apply Finset.dvd_sum
  intro a ha
  have hnz : coeff3 Q e a ≠ 0 := Polynomial.mem_support_iff.mp ha
  have hge : m ≤ contactWeight e a := by
    by_contra hlt
    exact hnz (hP e a (not_le.mp hlt))
  have hprod : t ^ (4 * e 0) ∣ evPhys (e.prod fun j k => MvPolynomial.X j ^ k) := by
    rw [Finsupp.prod, map_prod]
    by_cases h0 : (0 : Fin 4) ∈ e.support
    · rw [← Finset.mul_prod_erase _ _ h0]
      apply dvd_mul_of_dvd_left
      rw [map_pow]
      have hX0 : evPhys (MvPolynomial.X 0) = η := by simp [evPhys]
      rw [hX0, pow_mul]
      exact pow_dvd_pow_of_dvd hη (e 0)
    · have he0 : e 0 = 0 := Finsupp.notMem_support_iff.mp h0
      simp [he0]
  have hmul : t ^ (a + 4 * e 0) ∣
      Polynomial.C (coeff3 Q e a) * t ^ a * evPhys (e.prod fun j k => MvPolynomial.X j ^ k) := by
    rw [pow_add, mul_assoc]
    exact dvd_mul_of_dvd_right (mul_dvd_mul_left (t ^ a) hprod) _
  exact dvd_trans (pow_dvd_pow t hge) hmul

/-- `mod-R` quotient contact theorem: if `Φ_{x,r}(P) ∈ I_m + ⟨Φ_{x,r}(R)⟩` and `f` satisfies
`f(x) = r` and `evalAt3 R f = 0`, then `(X - C x)^m ∣ evalAt3 P f`. -/
theorem evalAt3_contact_mod {m : ℕ} {P R₀ : JetPolys3 R} {x r : R}
    (hP : quadShift x r P ∈ contactIdeal m ⊔ Ideal.span {quadShift x r R₀})
    (f : Polynomial R) (hval : f.eval x = r) (hR : evalAt3 R₀ f = 0) :
    (Polynomial.X - Polynomial.C x) ^ m ∣ evalAt3 P f := by
  rw [Submodule.mem_sup] at hP
  obtain ⟨G, hG, H, hH, hsum⟩ := hP
  rw [Ideal.mem_span_singleton] at hH
  obtain ⟨U, rfl⟩ := hH
  obtain ⟨U₀, hU₀⟩ := (quadShift_bijective x r).2 U
  have hQ : quadShift x r (P - R₀ * U₀) = G := by
    rw [map_sub, map_mul, hU₀, ← hsum]; ring
  have hdvd : (Polynomial.X - Polynomial.C x) ^ m ∣ evalAt3 (P - R₀ * U₀) f :=
    evalAt3_contact (by rw [hQ]; exact hG) f hval
  have heq : evalAt3 (P - R₀ * U₀) f = evalAt3 P f := by
    rw [evalAt3_sub, evalAt3_mul, hR, zero_mul, sub_zero]
  rwa [heq] at hdvd

end ShiftAndContact

/-! ### 3. Domain Valuation Additivity & Exact Box-Ideal Intersection (`V_D ∩ ⟨R⟩ = R · V_{D - R}`) -/

section DomainValuations

open Classical
variable {F : Type*} [Field F]

/-- Finite support of `P : JetPolys3 F` as pairs `(e, a) : (Fin 4 →₀ ℕ) × ℕ`. -/
def supp3 (P : JetPolys3 F) : Finset ((Fin 4 →₀ ℕ) × ℕ) :=
  P.support.biUnion fun e => (P.coeff e).support.image fun a => (e, a)

theorem mem_supp3_iff {P : JetPolys3 F} {ea : (Fin 4 →₀ ℕ) × ℕ} :
    ea ∈ supp3 P ↔ coeff3 P ea.1 ea.2 ≠ 0 := by
  rcases ea with ⟨e, a⟩
  simp only [supp3, Finset.mem_biUnion, Finset.mem_image, MvPolynomial.mem_support_iff,
    Polynomial.mem_support_iff, coeff3]
  constructor
  · rintro ⟨e', _, a', ha', h⟩
    cases h
    exact ha'
  · intro hne
    refine ⟨e, ?_, a, hne, rfl⟩
    intro hc
    rw [hc, Polynomial.coeff_zero] at hne
    exact hne rfl

theorem supp3_nonempty_iff {P : JetPolys3 F} : (supp3 P).Nonempty ↔ P ≠ 0 := by
  constructor
  · rintro ⟨⟨e, a⟩, h⟩ h0
    rw [mem_supp3_iff, h0, coeff3_zero] at h
    exact h rfl
  · intro hne
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hne
    apply jetPolys3_ext
    intro e a
    by_contra h
    have hmem : (e, a) ∈ supp3 P := mem_supp3_iff.mpr h
    rw [hempty] at hmem
    exact Finset.notMem_empty _ hmem

theorem coeff3_sum_mono3 (s : Finset ((Fin 4 →₀ ℕ) × ℕ)) (c : (Fin 4 →₀ ℕ) → ℕ → F)
    (e : Fin 4 →₀ ℕ) (a : ℕ) :
    coeff3 (∑ ea ∈ s, mono3 ea.1 ea.2 (c ea.1 ea.2)) e a = if (e, a) ∈ s then c e a else 0 := by
  rw [coeff3_sum]
  by_cases hmem : (e, a) ∈ s
  · rw [ite_eq_left hmem, Finset.sum_eq_single (e, a)]
    · rw [coeff3_mono3]; simp
    · intro x _ hne
      rw [coeff3_mono3]
      split_ifs with h
      · exfalso; exact hne (Prod.ext h.1 h.2)
      · rfl
    · intro hnot; exact (hnot hmem).elim
  · rw [ite_eq_right hmem]
    apply Finset.sum_eq_zero
    intro x hx
    rw [coeff3_mono3]
    split_ifs with h
    · exfalso
      have hxEq : x = (e, a) := Prod.ext h.1 h.2
      exact hmem (hxEq ▸ hx)
    · rfl

theorem jetPolys3_as_sum (P : JetPolys3 F) :
    P = ∑ ea ∈ supp3 P, mono3 ea.1 ea.2 (coeff3 P ea.1 ea.2) := by
  apply jetPolys3_ext; intro e a
  rw [coeff3_sum_mono3]
  by_cases h : (e, a) ∈ supp3 P
  · simp [h]
  · rw [ite_eq_right h]
    by_contra hne
    exact h (mem_supp3_iff.mpr hne)

/-- Maximum of an additive integer weight `w` on `supp3 P` (for `P ≠ 0`). -/
def maxWeight (w : (Fin 4 →₀ ℕ) → ℕ → ℤ) (P : JetPolys3 F) (hP : P ≠ 0) : ℤ :=
  (supp3 P).sup' (supp3_nonempty_iff.mpr hP) fun ea => w ea.1 ea.2

theorem le_maxWeight {w : (Fin 4 →₀ ℕ) → ℕ → ℤ} {P : JetPolys3 F} (hP : P ≠ 0)
    {e : Fin 4 →₀ ℕ} {a : ℕ} (h : coeff3 P e a ≠ 0) :
    w e a ≤ maxWeight w P hP :=
  Finset.le_sup' (f := fun ea : (Fin 4 →₀ ℕ) × ℕ => w ea.1 ea.2)
    (b := (e, a)) (mem_supp3_iff.mpr h)

theorem maxWeight_le {w : (Fin 4 →₀ ℕ) → ℕ → ℤ} {P : JetPolys3 F} (hP : P ≠ 0) {M : ℤ}
    (h : ∀ e a, coeff3 P e a ≠ 0 → w e a ≤ M) :
    maxWeight w P hP ≤ M := by
  unfold maxWeight
  rw [Finset.sup'_le_iff]
  intro ea hea
  exact h ea.1 ea.2 (mem_supp3_iff.mp hea)

/-- Top homogeneous piece of `P` with respect to weight `w`. -/
def topPart (w : (Fin 4 →₀ ℕ) → ℕ → ℤ) (P : JetPolys3 F) (M : ℤ) : JetPolys3 F :=
  ∑ ea ∈ (supp3 P).filter (fun ea => w ea.1 ea.2 = M), mono3 ea.1 ea.2 (coeff3 P ea.1 ea.2)

private theorem coeff3_topPart (w : (Fin 4 →₀ ℕ) → ℕ → ℤ) (P : JetPolys3 F) (M : ℤ)
    (e : Fin 4 →₀ ℕ) (a : ℕ) :
    coeff3 (topPart w P M) e a = if w e a = M then coeff3 P e a else 0 := by
  unfold topPart
  rw [coeff3_sum_mono3]
  by_cases hw : w e a = M
  · rw [ite_eq_left hw]
    by_cases hmem : (e, a) ∈ supp3 P
    · have hf : (e, a) ∈ (supp3 P).filter (fun ea => w ea.1 ea.2 = M) :=
        Finset.mem_filter.mpr ⟨hmem, hw⟩
      rw [ite_eq_left hf]
    · have hf : (e, a) ∉ (supp3 P).filter (fun ea => w ea.1 ea.2 = M) :=
        fun h => hmem (Finset.mem_filter.mp h).1
      rw [ite_eq_right hf]
      by_contra hne
      exact hmem (mem_supp3_iff.mpr (Ne.symm hne))
  · have hf : (e, a) ∉ (supp3 P).filter (fun ea => w ea.1 ea.2 = M) :=
      fun h => hw (Finset.mem_filter.mp h).2
    rw [ite_eq_right hw, ite_eq_right hf]

/-- Universal valuation additivity on the integral domain `JetPolys3 F`: for any additive
integer weight `w`, `maxWeight w (P * Q) = maxWeight w P + maxWeight w Q`. -/
theorem maxWeight_mul (w : (Fin 4 →₀ ℕ) → ℕ → ℤ)
    (hadd : ∀ e₁ e₂ a₁ a₂, w (e₁ + e₂) (a₁ + a₂) = w e₁ a₁ + w e₂ a₂)
    {P Q : JetPolys3 F} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    maxWeight w (P * Q) (mul_ne_zero hP hQ) = maxWeight w P hP + maxWeight w Q hQ := by
  set MP := maxWeight w P hP
  set MQ := maxWeight w Q hQ
  have hle : maxWeight w (P * Q) (mul_ne_zero hP hQ) ≤ MP + MQ := by
    apply maxWeight_le
    intro e a hnz
    unfold coeff3 at hnz
    rw [MvPolynomial.coeff_mul, Polynomial.finsetSum_coeff] at hnz
    obtain ⟨⟨e₁, e₂⟩, he, hnz1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
    rw [Finset.mem_antidiagonal] at he
    rw [Polynomial.coeff_mul] at hnz1
    obtain ⟨⟨a₁, a₂⟩, ha, hnz2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz1
    rw [Finset.mem_antidiagonal] at ha
    have h1 := le_maxWeight (w := w) hP (left_ne_zero_of_mul hnz2)
    have h2 := le_maxWeight (w := w) hQ (right_ne_zero_of_mul hnz2)
    rw [← he, ← ha, hadd]
    exact add_le_add h1 h2
  have hTP : topPart w P MP ≠ 0 := by
    obtain ⟨ea, hea, hmax⟩ := Finset.exists_mem_eq_sup' (supp3_nonempty_iff.mpr hP)
      (fun ea : (Fin 4 →₀ ℕ) × ℕ => w ea.1 ea.2)
    have hmax' : w ea.1 ea.2 = MP := hmax.symm
    intro h0
    have hc := congrArg (fun P₀ => coeff3 P₀ ea.1 ea.2) h0
    rw [coeff3_topPart, ite_eq_left hmax', coeff3_zero] at hc
    exact mem_supp3_iff.mp hea hc
  have hTQ : topPart w Q MQ ≠ 0 := by
    obtain ⟨ea, hea, hmax⟩ := Finset.exists_mem_eq_sup' (supp3_nonempty_iff.mpr hQ)
      (fun ea : (Fin 4 →₀ ℕ) × ℕ => w ea.1 ea.2)
    have hmax' : w ea.1 ea.2 = MQ := hmax.symm
    intro h0
    have hc := congrArg (fun P₀ => coeff3 P₀ ea.1 ea.2) h0
    rw [coeff3_topPart, ite_eq_left hmax', coeff3_zero] at hc
    exact mem_supp3_iff.mp hea hc
  have hTmul : topPart w P MP * topPart w Q MQ ≠ 0 := mul_ne_zero hTP hTQ
  obtain ⟨ea0, hmem0⟩ := supp3_nonempty_iff.mpr hTmul
  rcases ea0 with ⟨e₀, a₀⟩
  have hnz0 : coeff3 (topPart w P MP * topPart w Q MQ) e₀ a₀ ≠ 0 := mem_supp3_iff.mp hmem0
  have hw0 : w e₀ a₀ = MP + MQ := by
    unfold coeff3 at hnz0
    rw [MvPolynomial.coeff_mul, Polynomial.finsetSum_coeff] at hnz0
    obtain ⟨⟨e₁, e₂⟩, he, hnz1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz0
    rw [Finset.mem_antidiagonal] at he
    rw [Polynomial.coeff_mul] at hnz1
    obtain ⟨⟨a₁, a₂⟩, ha, hnz2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz1
    rw [Finset.mem_antidiagonal] at ha
    have hc1 : coeff3 (topPart w P MP) e₁ a₁ ≠ 0 := left_ne_zero_of_mul hnz2
    have hc2 : coeff3 (topPart w Q MQ) e₂ a₂ ≠ 0 := right_ne_zero_of_mul hnz2
    rw [coeff3_topPart] at hc1 hc2
    have hw1 : w e₁ a₁ = MP := by by_contra h; exact hc1 (ite_eq_right h)
    have hw2 : w e₂ a₂ = MQ := by by_contra h; exact hc2 (ite_eq_right h)
    rw [← he, ← ha, hadd, hw1, hw2]
  have hcoeff_eq : coeff3 (P * Q) e₀ a₀ = coeff3 (topPart w P MP * topPart w Q MQ) e₀ a₀ := by
    unfold coeff3
    rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, Polynomial.finsetSum_coeff,
      Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun ⟨e₁, e₂⟩ he => ?_
    rw [Finset.mem_antidiagonal] at he
    rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
    refine Finset.sum_congr rfl fun ⟨a₁, a₂⟩ ha => ?_
    rw [Finset.mem_antidiagonal] at ha
    change coeff3 P e₁ a₁ * coeff3 Q e₂ a₂ =
      coeff3 (topPart w P MP) e₁ a₁ * coeff3 (topPart w Q MQ) e₂ a₂
    rw [coeff3_topPart, coeff3_topPart]
    by_cases h1 : coeff3 P e₁ a₁ = 0
    · simp [h1]
    · by_cases h2 : coeff3 Q e₂ a₂ = 0
      · simp [h2]
      · have hm1 := le_maxWeight (w := w) hP h1
        have hm2 := le_maxWeight (w := w) hQ h2
        have hsumw : w e₁ a₁ + w e₂ a₂ = MP + MQ := by rw [← hadd, he, ha, hw0]
        rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  have hge : MP + MQ ≤ maxWeight w (P * Q) (mul_ne_zero hP hQ) := by
    rw [← hw0]
    exact le_maxWeight (mul_ne_zero hP hQ) (hcoeff_eq.symm ▸ hnz0)
  exact le_antisymm hle hge

/-- Contact valuation `min {a + 4 e₀ | (e, a) ∈ supp3 P}` (or `0` when `P = 0`). -/
def contactVal (P : JetPolys3 F) : ℕ :=
  if h : P ≠ 0 then
    (-maxWeight (fun e a => -(contactWeight e a : ℤ)) P h).toNat
  else 0

theorem contactVal_le {P : JetPolys3 F} (hP : P ≠ 0) {e : Fin 4 →₀ ℕ} {a : ℕ}
    (h : coeff3 P e a ≠ 0) : contactVal P ≤ contactWeight e a := by
  unfold contactVal
  rw [dite_eq_left hP]
  have hle := le_maxWeight (w := fun e a => -(contactWeight e a : ℤ)) hP h
  omega

theorem contactVal_mul {P Q : JetPolys3 F} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    contactVal (P * Q) = contactVal P + contactVal Q := by
  have hPQ : P * Q ≠ 0 := mul_ne_zero hP hQ
  unfold contactVal
  rw [dite_eq_left hPQ, dite_eq_left hP, dite_eq_left hQ]
  have hadd : ∀ e₁ e₂ a₁ a₂,
      -(contactWeight (e₁ + e₂) (a₁ + a₂) : ℤ) =
        -(contactWeight e₁ a₁ : ℤ) + -(contactWeight e₂ a₂ : ℤ) := by
    intro e₁ e₂ a₁ a₂; unfold contactWeight; simp; ring
  have hmw := maxWeight_mul (fun e a => -(contactWeight e a : ℤ)) hadd hP hQ
  have hP0 : maxWeight (fun e a => -(contactWeight e a : ℤ)) P hP ≤ 0 :=
    maxWeight_le hP (fun _ _ _ => by omega)
  have hQ0 : maxWeight (fun e a => -(contactWeight e a : ℤ)) Q hQ ≤ 0 :=
    maxWeight_le hQ (fun _ _ _ => by omega)
  rw [hmw]; omega

theorem mem_contactIdeal_iff_contactVal {m : ℕ} {P : JetPolys3 F} (hP : P ≠ 0) :
    P ∈ contactIdeal m ↔ m ≤ contactVal P := by
  constructor
  · intro hmem
    unfold contactVal
    rw [dite_eq_left hP]
    have hle : maxWeight (fun e a => -(contactWeight e a : ℤ)) P hP ≤ -(m : ℤ) := by
      apply maxWeight_le hP
      intro e a hnz
      have hge : m ≤ contactWeight e a := by
        by_contra hlt; exact hnz (hmem e a (not_le.mp hlt))
      omega
    omega
  · intro hge e a hlt
    by_contra hnz
    have := contactVal_le hP hnz
    omega

/-- Key exactness lemma for `mod-R`: multiplying by nonzero `L_R` shifts `contactIdeal` by
exactly `contactVal L_R`. -/
theorem mul_mem_contactIdeal_iff {m : ℕ} {L_R H : JetPolys3 F} (hL : L_R ≠ 0) :
    L_R * H ∈ contactIdeal m ↔ H ∈ contactIdeal (m - contactVal L_R) := by
  by_cases hH : H = 0
  · subst hH; simp
  · rw [mem_contactIdeal_iff_contactVal (mul_ne_zero hL hH),
      mem_contactIdeal_iff_contactVal hH, contactVal_mul hL hH]
    omega

/-- Weighted degree condition `a + k · quadGrade e ≤ W + quadJetOrder e`. -/
def TrueWeightLE (k W : ℕ) (P : JetPolys3 F) : Prop :=
  ∀ e a, coeff3 P e a ≠ 0 → a + k * quadGrade e ≤ W + quadJetOrder e

/-- Finite-dimensional `F`-subspace `V_{k, W}(B, J, C, D)` of Order-3 polynomials. -/
def quadSpace (k W B J C D : ℕ) : Submodule F (JetPolys3 F) where
  carrier := {P | (∀ e a, coeff3 P e a ≠ 0 → QuadBox B J C D e) ∧ TrueWeightLE k W P}
  zero_mem' := ⟨fun _ _ h => (h (coeff3_zero _ _)).elim, fun _ _ h => (h (coeff3_zero _ _)).elim⟩
  add_mem' := by
    rintro P Q ⟨hPb, hPw⟩ ⟨hQb, hQw⟩
    refine ⟨fun e a h => ?_, fun e a h => ?_⟩
    · rw [coeff3_add] at h
      by_cases h1 : coeff3 P e a = 0
      · rw [h1, zero_add] at h; exact hQb e a h
      · exact hPb e a h1
    · rw [coeff3_add] at h
      by_cases h1 : coeff3 P e a = 0
      · rw [h1, zero_add] at h; exact hQw e a h
      · exact hPw e a h1
  smul_mem' := by
    rintro c P ⟨hPb, hPw⟩
    refine ⟨fun e a h => hPb e a (right_ne_zero_of_mul (by simpa [coeff3_smul] using h)),
      fun e a h => hPw e a (right_ne_zero_of_mul (by simpa [coeff3_smul] using h))⟩

/-- Exact five-tuple cap `(degQ, degV, degC, degD, trueWt)` of a nonzero polynomial `R`. -/
def degQ (R : JetPolys3 F) (hR : R ≠ 0) : ℕ :=
  (maxWeight (fun e _ => (quadGrade e : ℤ)) R hR).toNat
def degV (R : JetPolys3 F) (hR : R ≠ 0) : ℕ :=
  (maxWeight (fun e _ => (quadJetOrder e : ℤ)) R hR).toNat
def degC (R : JetPolys3 F) (hR : R ≠ 0) : ℕ :=
  (maxWeight (fun e _ => (e 2 : ℤ)) R hR).toNat
def degD (R : JetPolys3 F) (hR : R ≠ 0) : ℕ :=
  (maxWeight (fun e _ => (e 3 : ℤ)) R hR).toNat
def trueWt (k : ℕ) (R : JetPolys3 F) (hR : R ≠ 0) : ℤ :=
  maxWeight (fun e a => (a : ℤ) + (k : ℤ) * (quadGrade e : ℤ) - (quadJetOrder e : ℤ)) R hR

private lemma maxWeight_nonneg_of_nat (f : (Fin 4 →₀ ℕ) → ℕ → ℕ) {P : JetPolys3 F} (hP : P ≠ 0) :
    0 ≤ maxWeight (fun e a => (f e a : ℤ)) P hP := by
  obtain ⟨⟨e, a⟩, h⟩ := supp3_nonempty_iff.mpr hP
  exact le_trans (Nat.cast_nonneg _) (le_maxWeight hP (mem_supp3_iff.mp h))

theorem degQ_mul {R H : JetPolys3 F} (hR : R ≠ 0) (hH : H ≠ 0) :
    degQ (R * H) (mul_ne_zero hR hH) = degQ R hR + degQ H hH := by
  unfold degQ
  rw [maxWeight_mul (fun e _ => (quadGrade e : ℤ))
    (fun e₁ e₂ _ _ => by unfold quadGrade; simp; ring) hR hH]
  have h1 := maxWeight_nonneg_of_nat (fun e _ => quadGrade e) hR
  have h2 := maxWeight_nonneg_of_nat (fun e _ => quadGrade e) hH
  omega

theorem degV_mul {R H : JetPolys3 F} (hR : R ≠ 0) (hH : H ≠ 0) :
    degV (R * H) (mul_ne_zero hR hH) = degV R hR + degV H hH := by
  unfold degV
  rw [maxWeight_mul (fun e _ => (quadJetOrder e : ℤ))
    (fun e₁ e₂ _ _ => by unfold quadJetOrder; simp; ring) hR hH]
  have h1 := maxWeight_nonneg_of_nat (fun e _ => quadJetOrder e) hR
  have h2 := maxWeight_nonneg_of_nat (fun e _ => quadJetOrder e) hH
  omega

theorem degC_mul {R H : JetPolys3 F} (hR : R ≠ 0) (hH : H ≠ 0) :
    degC (R * H) (mul_ne_zero hR hH) = degC R hR + degC H hH := by
  unfold degC
  rw [maxWeight_mul (fun e _ => (e 2 : ℤ)) (fun e₁ e₂ _ _ => by simp) hR hH]
  have h1 := maxWeight_nonneg_of_nat (fun e _ => e 2) hR
  have h2 := maxWeight_nonneg_of_nat (fun e _ => e 2) hH
  omega

theorem degD_mul {R H : JetPolys3 F} (hR : R ≠ 0) (hH : H ≠ 0) :
    degD (R * H) (mul_ne_zero hR hH) = degD R hR + degD H hH := by
  unfold degD
  rw [maxWeight_mul (fun e _ => (e 3 : ℤ)) (fun e₁ e₂ _ _ => by simp) hR hH]
  have h1 := maxWeight_nonneg_of_nat (fun e _ => e 3) hR
  have h2 := maxWeight_nonneg_of_nat (fun e _ => e 3) hH
  omega

theorem trueWt_mul (k : ℕ) {R H : JetPolys3 F} (hR : R ≠ 0) (hH : H ≠ 0) :
    trueWt k (R * H) (mul_ne_zero hR hH) = trueWt k R hR + trueWt k H hH := by
  unfold trueWt
  exact maxWeight_mul _ (fun e₁ e₂ a₁ a₂ => by unfold quadGrade quadJetOrder; simp; ring) hR hH

theorem mem_quadSpace_iff_caps {k W B J C D : ℕ} {P : JetPolys3 F} (hP : P ≠ 0) :
    P ∈ quadSpace k W B J C D ↔
      degQ P hP ≤ B ∧ degV P hP ≤ J ∧ degC P hP ≤ C ∧ degD P hP ≤ D ∧ trueWt k P hP ≤ (W : ℤ) := by
  have hQ0 := maxWeight_nonneg_of_nat (fun e _ => quadGrade e) hP
  have hV0 := maxWeight_nonneg_of_nat (fun e _ => quadJetOrder e) hP
  have hC0 := maxWeight_nonneg_of_nat (fun e _ => e 2) hP
  have hD0 := maxWeight_nonneg_of_nat (fun e _ => e 3) hP
  constructor
  · rintro ⟨hb, hw⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold degQ
      have h1 : maxWeight (fun e _ => (quadGrade e : ℤ)) P hP ≤ (B : ℤ) :=
        maxWeight_le hP fun e a h => Int.ofNat_le.mpr (hb e a h).1
      omega
    · unfold degV
      have h1 : maxWeight (fun e _ => (quadJetOrder e : ℤ)) P hP ≤ (J : ℤ) :=
        maxWeight_le hP fun e a h => Int.ofNat_le.mpr (hb e a h).2.1
      omega
    · unfold degC
      have h1 : maxWeight (fun e _ => (e 2 : ℤ)) P hP ≤ (C : ℤ) :=
        maxWeight_le hP fun e a h => Int.ofNat_le.mpr (hb e a h).2.2.1
      omega
    · unfold degD
      have h1 : maxWeight (fun e _ => (e 3 : ℤ)) P hP ≤ (D : ℤ) :=
        maxWeight_le hP fun e a h => Int.ofNat_le.mpr (hb e a h).2.2.2
      omega
    · exact maxWeight_le hP fun e a h => by have := hw e a h; omega
  · rintro ⟨hB, hJ, hC, hD, hW⟩
    refine ⟨fun e a h => ⟨?_, ?_, ?_, ?_⟩, fun e a h => ?_⟩
    · have := le_maxWeight (w := fun e _ => (quadGrade e : ℤ)) hP h; unfold degQ at hB; omega
    · have := le_maxWeight (w := fun e _ => (quadJetOrder e : ℤ)) hP h; unfold degV at hJ; omega
    · have := le_maxWeight (w := fun e _ => (e 2 : ℤ)) hP h; unfold degC at hC; omega
    · have := le_maxWeight (w := fun e _ => (e 3 : ℤ)) hP h; unfold degD at hD; omega
    · have := le_maxWeight (w := fun e a => (a : ℤ) + (k : ℤ) * (quadGrade e : ℤ) -
        (quadJetOrder e : ℤ)) hP h
      unfold trueWt at hW; omega

/-- Exact box-ideal intersection identity `V_D ∩ ⟨R⟩ = R · V_{D - R}` (zero Grobner bases). -/
theorem box_inter_ideal_eq {k W B J C D : ℕ} {R : JetPolys3 F} (hR : R ≠ 0)
    (hB : degQ R hR ≤ B) (hJ : degV R hR ≤ J) (hC : degC R hR ≤ C) (hD : degD R hR ≤ D)
    (hW0 : 0 ≤ trueWt k R hR) (hW : trueWt k R hR ≤ (W : ℤ)) (P : JetPolys3 F) :
    (P ∈ quadSpace k W B J C D ∧ R ∣ P) ↔
      ∃ H ∈ quadSpace k (W - (trueWt k R hR).toNat) (B - degQ R hR) (J - degV R hR)
          (C - degC R hR) (D - degD R hR), P = R * H := by
  constructor
  · rintro ⟨hP, H, rfl⟩
    by_cases hH : H = 0
    · subst hH; exact ⟨0, Submodule.zero_mem _, rfl⟩
    · rw [mem_quadSpace_iff_caps (mul_ne_zero hR hH), degQ_mul hR hH, degV_mul hR hH,
        degC_mul hR hH, degD_mul hR hH, trueWt_mul k hR hH] at hP
      refine ⟨H, (mem_quadSpace_iff_caps hH).mpr ⟨?_, ?_, ?_, ?_, ?_⟩, rfl⟩ <;> omega
  · rintro ⟨H, hH, rfl⟩
    refine ⟨?_, ⟨H, rfl⟩⟩
    by_cases hH0 : H = 0
    · subst hH0; simp
    · rw [mem_quadSpace_iff_caps hH0] at hH
      rw [mem_quadSpace_iff_caps (mul_ne_zero hR hH0), degQ_mul hR hH0, degV_mul hR hH0,
        degC_mul hR hH0, degD_mul hR hH0, trueWt_mul k hR hH0]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

end DomainValuations

/-! ### 4. 4D Box Combinatorics, Orthogonal `(q, g)` Blocks, and Nominal Rank Bound (`rank3`) -/

end

/-- Exact column count in block `(q, g)` for 4D box `(B, J, C, D)`. -/
def quadColCount (B J C D q : ℕ) (g : ℤ) : ℕ :=
  if q ≤ B then
    ∑ d ∈ Finset.range (min D (min q (J / 3)) + 1),
      ∑ c ∈ Finset.range (min C (min (q - d) ((J - 3 * d) / 2)) + 1),
        let hi : ℕ := min (q - d - c) (J - 3 * d - 2 * c)
        let lo : ℕ := (-g - 2 * (c : ℤ) - 3 * (d : ℤ)).toNat
        hi + 1 - lo
  else 0

/-- Exact row count in block `(q, g)` at truncation depth `m`. -/
def quadRowCount (m q : ℕ) (g : ℤ) : ℕ :=
  let M : ℕ := ((m : ℤ) - g - (q : ℤ)).toNat
  if M = 0 then 0
  else
    ∑ r ∈ Finset.range (min q ((M - 1) / 3) + 1),
      ∑ w ∈ Finset.range (min (q - r) ((M - 1 - 3 * r) / 2) + 1),
        let hi : ℕ := min (q - r - w) (M - 1 - 3 * r - 2 * w)
        let lo : ℕ := ((r : ℤ) - 2 * (w : ℤ) - g - (q : ℤ)).toNat
        hi + 1 - lo

/-- Nominal block rank `min(rowCount, colCount)` for block `(q, g)`. -/
def quadBlockNom (m B J C D q : ℕ) (g : ℤ) : ℕ :=
  min (quadRowCount m q g) (quadColCount B J C D q g)

/-- Total Order-3 nominal local node rank `rank3 m B J C D`. -/
def rank3 (m B J C D : ℕ) : ℕ :=
  ∑ q ∈ Finset.range (B + 1),
    ∑ u ∈ Finset.range (m + J),
      quadBlockNom m B J C D q ((u : ℤ) - (J : ℤ))

/-- 4D box cardinality `∑_{d ≤ D} ∑_{c ≤ C} ∑_{b} (B - (b + c + d) + 1)`. -/
def quadCard (B J C D : ℕ) : ℕ :=
  ∑ d ∈ Finset.range (min D (min B (J / 3)) + 1),
    ∑ c ∈ Finset.range (min C (min (B - d) ((J - 3 * d) / 2)) + 1),
      ∑ b ∈ Finset.range (min (B - d - c) (J - 3 * d - 2 * c) + 1),
        (B - (b + c + d) + 1)

/-- 4D box total jet-degree sum `∑ q`. -/
def quadSumQ (B J C D : ℕ) : ℕ :=
  ∑ d ∈ Finset.range (min D (min B (J / 3)) + 1),
    ∑ c ∈ Finset.range (min C (min (B - d) ((J - 3 * d) / 2)) + 1),
      ∑ b ∈ Finset.range (min (B - d - c) (J - 3 * d - 2 * c) + 1),
        let len := B - (b + c + d) + 1
        len * (len - 1) / 2 + len * (b + c + d)

/-- 4D box weighted jet-order sum `∑ v`. -/
def quadSumV (B J C D : ℕ) : ℕ :=
  ∑ d ∈ Finset.range (min D (min B (J / 3)) + 1),
    ∑ c ∈ Finset.range (min C (min (B - d) ((J - 3 * d) / 2)) + 1),
      ∑ b ∈ Finset.range (min (B - d - c) (J - 3 * d - 2 * c) + 1),
        (B - (b + c + d) + 1) * (b + 2 * c + 3 * d)

noncomputable section

section BlockRankProof

open Classical
variable {F : Type*} [Field F]

private def quadTruncRaw (m : ℕ) (P : JetPolys3 F) : JetPolys3 F :=
  ∑ ea ∈ (supp3 P).filter (fun ea => contactWeight ea.1 ea.2 < m),
    mono3 ea.1 ea.2 (coeff3 P ea.1 ea.2)

private theorem coeff3_quadTruncRaw (m : ℕ) (P : JetPolys3 F) (e : Fin 4 →₀ ℕ) (a : ℕ) :
    coeff3 (quadTruncRaw m P) e a = if contactWeight e a < m then coeff3 P e a else 0 := by
  unfold quadTruncRaw
  rw [coeff3_sum_mono3]
  by_cases hw : contactWeight e a < m
  · rw [ite_eq_left hw]
    by_cases hmem : (e, a) ∈ supp3 P
    · rw [ite_eq_left (Finset.mem_filter.mpr ⟨hmem, hw⟩)]
    · rw [ite_eq_right (fun h => hmem (Finset.mem_filter.mp h).1)]
      by_contra hne
      exact hmem (mem_supp3_iff.mpr (Ne.symm hne))
  · have hf : (e, a) ∉ (supp3 P).filter (fun ea => contactWeight ea.1 ea.2 < m) :=
      fun h => hw (Finset.mem_filter.mp h).2
    rw [ite_eq_right hw, ite_eq_right hf]

/-- Linear truncation operator killing all monomials with `contactWeight e a ≥ m`. -/
def quadTrunc (m : ℕ) : JetPolys3 F →ₗ[F] JetPolys3 F where
  toFun := quadTruncRaw m
  map_add' P Q := by
    apply jetPolys3_ext; intro e a
    rw [coeff3_add, coeff3_quadTruncRaw, coeff3_quadTruncRaw, coeff3_quadTruncRaw, coeff3_add]
    split_ifs <;> simp
  map_smul' c P := by
    apply jetPolys3_ext; intro e a
    change coeff3 (quadTruncRaw m (c • P)) e a = coeff3 (c • quadTruncRaw m P) e a
    rw [coeff3_smul, coeff3_quadTruncRaw, coeff3_quadTruncRaw, coeff3_smul]
    split_ifs <;> ring

theorem coeff3_quadTrunc (m : ℕ) (P : JetPolys3 F) (e : Fin 4 →₀ ℕ) (a : ℕ) :
    coeff3 (quadTrunc m P) e a = if contactWeight e a < m then coeff3 P e a else 0 :=
  coeff3_quadTruncRaw m P e a

theorem ker_quadTrunc (m : ℕ) :
    LinearMap.ker (quadTrunc (F := F) m) = (contactIdeal m).restrictScalars F := by
  ext P
  simp only [LinearMap.mem_ker, Submodule.restrictScalars_mem, mem_contactIdeal_iff]
  constructor
  · intro h0 e a hlt
    have hc := congrArg (fun P₀ => coeff3 P₀ e a) h0
    rw [coeff3_quadTrunc, ite_eq_left hlt, coeff3_zero] at hc
    exact hc
  · intro hP
    apply jetPolys3_ext; intro e a
    rw [coeff3_quadTrunc, coeff3_zero]
    split_ifs with hlt
    · exact hP e a hlt
    · rfl

/-- Box submodule `quadBoxSubmodule B J C D` (all `X`-degrees, jet exponents in `QuadBox B J C D`). -/
def quadBoxSubmodule (B J C D : ℕ) : Submodule F (JetPolys3 F) where
  carrier := {P | ∀ e a, coeff3 P e a ≠ 0 → QuadBox B J C D e}
  zero_mem' := fun _ _ h => (h (coeff3_zero _ _)).elim
  add_mem' := by
    intro P Q hP hQ e a h
    rw [coeff3_add] at h
    by_cases h1 : coeff3 P e a = 0
    · rw [h1, zero_add] at h; exact hQ e a h
    · exact hP e a h1
  smul_mem' := fun c P hP e a h =>
    hP e a (right_ne_zero_of_mul (by simpa [coeff3_smul] using h))

theorem quadSpace_le_quadBoxSubmodule (k W B J C D : ℕ) :
    quadSpace (F := F) k W B J C D ≤ quadBoxSubmodule B J C D :=
  fun _ hP => hP.1

/-- Recentering `X ↦ X + x, Y ↦ Y + r` preserves `quadBoxSubmodule B J C D`. -/
theorem recenter3_mem_quadBoxSubmodule {B J C D : ℕ} (x r : F) {P : JetPolys3 F}
    (hP : P ∈ quadBoxSubmodule B J C D) :
    recenter3 x r P ∈ quadBoxSubmodule B J C D := by
  have hmono : ∀ e a c, QuadBox B J C D e →
      recenter3 x r (mono3 e a c) ∈ quadBoxSubmodule B J C D := by
    intro e a c hbox
    rw [mono3_decomp, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
      recenter3_C, recenter3_X0, recenter3_X1, recenter3_X2, recenter3_X3, add_pow]
    set q : Polynomial F := Polynomial.taylor x (Polynomial.monomial a c)
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    apply Submodule.sum_mem
    intro j hj
    rw [Finset.mem_range] at hj
    let e' : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![e 0 - j, e 1, e 2, e 3]
    have heq : MvPolynomial.C q *
        (MvPolynomial.C (Polynomial.C r) ^ j * MvPolynomial.X 0 ^ (e 0 - j) *
          ((e 0).choose j : JetPolys3 F) * MvPolynomial.X 1 ^ e 1 * MvPolynomial.X 2 ^ e 2 *
          MvPolynomial.X 3 ^ e 3) =
        MvPolynomial.monomial e' (q * Polynomial.C r ^ j * ((e 0).choose j : Polynomial F)) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod]
      have hfin : (∏ i ∈ e'.support, (MvPolynomial.X i : JetPolys3 F) ^ e' i) =
          ∏ i : Fin 4, (MvPolynomial.X i : JetPolys3 F) ^ e' i := by
        apply Finset.prod_subset (Finset.subset_univ _)
        intro i _ hi; rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
      rw [hfin, Fin.prod_univ_four]
      have he0 : e' 0 = e 0 - j := rfl
      have he1 : e' 1 = e 1 := rfl
      have he2 : e' 2 = e 2 := rfl
      have he3 : e' 3 = e 3 := rfl
      rw [he0, he1, he2, he3, map_mul, map_mul, map_pow, map_natCast]
      ring
    rw [heq]
    intro e'' a'' hnz
    unfold coeff3 at hnz
    rw [MvPolynomial.coeff_monomial] at hnz
    split_ifs at hnz with h
    · subst h
      obtain ⟨hB, hJ, hC, hD⟩ := hbox
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold quadGrade at hB ⊢; change (e 0 - j) + e 1 + e 2 + e 3 ≤ B; omega
      · unfold quadJetOrder at hJ ⊢; exact hJ
      · exact hC
      · exact hD
    · simp at hnz
  rw [jetPolys3_as_sum P, map_sum]
  apply Submodule.sum_mem
  intro ea hea
  exact hmono ea.1 ea.2 (coeff3 P ea.1 ea.2) (hP ea.1 ea.2 (mem_supp3_iff.mp hea))

/-- Pure block `(q, g)` subspace of monomials `(e, a)` with `quadGrade e = q` and `quadBlockG e a = g`. -/
def blockSubspace (q : ℕ) (g : ℤ) : Submodule F (JetPolys3 F) where
  carrier := {P | ∀ e a, coeff3 P e a ≠ 0 → quadGrade e = q ∧ quadBlockG e a = g}
  zero_mem' := fun _ _ h => (h (coeff3_zero _ _)).elim
  add_mem' := by
    intro P Q hP hQ e a h
    rw [coeff3_add] at h
    by_cases h1 : coeff3 P e a = 0
    · rw [h1, zero_add] at h; exact hQ e a h
    · exact hP e a h1
  smul_mem' := fun c P hP e a h =>
    hP e a (right_ne_zero_of_mul (by simpa [coeff3_smul] using h))

private lemma mvX_eq_mono3 (i : Fin 4) :
    (MvPolynomial.X i : JetPolys3 F) = mono3 (Finsupp.single i 1) 0 (1 : F) := by
  unfold mono3
  simp [MvPolynomial.X]

private lemma C_X_pow_mul_X_eq_mono3 (i : Fin 4) (n : ℕ) :
    MvPolynomial.C ((Polynomial.X (R := F)) ^ n) * (MvPolynomial.X i : JetPolys3 F) =
      mono3 (Finsupp.single i 1) n (1 : F) := by
  unfold mono3
  rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one, Polynomial.X_pow_eq_monomial]

/-- `pureQuadShift` preserves the exact `(q, g)` block grading on every monomial! -/
theorem pureQuadShift_mem_block {e : Fin 4 →₀ ℕ} {a : ℕ} {c : F} :
    pureQuadShift (mono3 e a c) ∈ blockSubspace (quadGrade e) (quadBlockG e a) := by
  have hmul : ∀ {q₁ q₂ : ℕ} {g₁ g₂ : ℤ} {P₁ P₂ : JetPolys3 F},
      P₁ ∈ blockSubspace q₁ g₁ → P₂ ∈ blockSubspace q₂ g₂ →
      P₁ * P₂ ∈ blockSubspace (q₁ + q₂) (g₁ + g₂) := by
    intro q₁ q₂ g₁ g₂ P₁ P₂ h₁ h₂ e' a' hnz
    unfold coeff3 at hnz
    rw [MvPolynomial.coeff_mul, Polynomial.finsetSum_coeff] at hnz
    obtain ⟨⟨e₁, e₂⟩, he, hnz1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
    rw [Finset.mem_antidiagonal] at he
    rw [Polynomial.coeff_mul] at hnz1
    obtain ⟨⟨a₁, a₂⟩, ha, hnz2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz1
    rw [Finset.mem_antidiagonal] at ha
    have hb1 := h₁ e₁ a₁ (left_ne_zero_of_mul hnz2)
    have hb2 := h₂ e₂ a₂ (right_ne_zero_of_mul hnz2)
    rw [← he, ← ha]
    constructor
    · unfold quadGrade at *; simp; omega
    · unfold quadBlockG quadJetOrder at *; simp; omega
  have hpow : ∀ {q₁ : ℕ} {g₁ : ℤ} {P₁ : JetPolys3 F} (n : ℕ),
      P₁ ∈ blockSubspace q₁ g₁ → P₁ ^ n ∈ blockSubspace (n * q₁) (n * g₁) := by
    intro q₁ g₁ P₁ n h₁
    induction n with
    | zero =>
      simp only [pow_zero, zero_mul, Nat.cast_zero]
      intro e' a' hnz
      have h1 : (1 : JetPolys3 F) = mono3 0 0 1 := by simp [mono3]
      rw [h1, coeff3_mono3] at hnz
      split_ifs at hnz with h
      · rw [← h.1, ← h.2]; simp [quadGrade, quadBlockG, quadJetOrder]
      · exact (hnz rfl).elim
    | succ n ih =>
      rw [pow_succ, Nat.succ_mul, Nat.cast_succ, add_mul, one_mul]
      exact hmul ih h₁
  have hmon_mem : ∀ (e' : Fin 4 →₀ ℕ) (a' : ℕ) (c' : F),
      mono3 e' a' c' ∈ blockSubspace (quadGrade e') (quadBlockG e' a') := by
    intro e' a' c' e'' a'' hnz
    rw [coeff3_mono3] at hnz
    split_ifs at hnz with h
    · rw [← h.1, ← h.2]; exact ⟨rfl, rfl⟩
    · exact (hnz rfl).elim
  have hX0 : pureQuadShift (MvPolynomial.X 0 : JetPolys3 F) ∈ blockSubspace 1 0 := by
    rw [pureQuadShift_X0]
    have m0 : (MvPolynomial.X 0 : JetPolys3 F) ∈ blockSubspace 1 0 := by
      rw [mvX_eq_mono3 0]
      simpa [quadGrade, quadBlockG, quadJetOrder] using hmon_mem (Finsupp.single 0 1) 0 (1 : F)
    have m1 : MvPolynomial.C (Polynomial.X (R := F)) * (MvPolynomial.X 1 : JetPolys3 F) ∈
        blockSubspace 1 0 := by
      have h1 := C_X_pow_mul_X_eq_mono3 (F := F) 1 1
      rw [pow_one] at h1; rw [h1]
      simpa [quadGrade, quadBlockG, quadJetOrder] using hmon_mem (Finsupp.single 1 1) 1 (1 : F)
    have m2 : MvPolynomial.C ((Polynomial.X (R := F)) ^ 2) * (MvPolynomial.X 2 : JetPolys3 F) ∈
        blockSubspace 1 0 := by
      rw [C_X_pow_mul_X_eq_mono3 2 2]
      simpa [quadGrade, quadBlockG, quadJetOrder] using hmon_mem (Finsupp.single 2 1) 2 (1 : F)
    have m3 : MvPolynomial.C ((Polynomial.X (R := F)) ^ 3) * (MvPolynomial.X 3 : JetPolys3 F) ∈
        blockSubspace 1 0 := by
      rw [C_X_pow_mul_X_eq_mono3 3 3]
      simpa [quadGrade, quadBlockG, quadJetOrder] using hmon_mem (Finsupp.single 3 1) 3 (1 : F)
    exact Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.add_mem _ m0 m1) m2) m3
  have hX1 : pureQuadShift (MvPolynomial.X 1 : JetPolys3 F) ∈ blockSubspace 1 (-1) := by
    rw [pureQuadShift_X1, mvX_eq_mono3 1]
    simpa [quadGrade, quadBlockG, quadJetOrder] using hmon_mem (Finsupp.single 1 1) 0 (1 : F)
  have hX2 : pureQuadShift (MvPolynomial.X 2 : JetPolys3 F) ∈ blockSubspace 1 (-2) := by
    rw [pureQuadShift_X2, mvX_eq_mono3 2]
    simpa [quadGrade, quadBlockG, quadJetOrder] using hmon_mem (Finsupp.single 2 1) 0 (1 : F)
  have hX3 : pureQuadShift (MvPolynomial.X 3 : JetPolys3 F) ∈ blockSubspace 1 (-3) := by
    rw [pureQuadShift_X3, mvX_eq_mono3 3]
    simpa [quadGrade, quadBlockG, quadJetOrder] using hmon_mem (Finsupp.single 3 1) 0 (1 : F)
  have hC : pureQuadShift (MvPolynomial.C (Polynomial.monomial a c) : JetPolys3 F) ∈
      blockSubspace 0 (a : ℤ) := by
    rw [pureQuadShift_C]
    have heq : (MvPolynomial.C (Polynomial.monomial a c) : JetPolys3 F) = mono3 0 a c := by
      unfold mono3; rfl
    rw [heq]; simpa [quadGrade, quadBlockG, quadJetOrder] using hmon_mem 0 a c
  rw [mono3_decomp, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]
  have hprod := hmul hC (hmul (hmul (hmul (hpow (e 0) hX0) (hpow (e 1) hX1))
    (hpow (e 2) hX2)) (hpow (e 3) hX3))
  have hq : 0 + (e 0 * 1 + e 1 * 1 + e 2 * 1 + e 3 * 1) = quadGrade e := by
    unfold quadGrade; ring
  have hg : (a : ℤ) + ((e 0 : ℤ) * 0 + (e 1 : ℤ) * -1 + (e 2 : ℤ) * -2 + (e 3 : ℤ) * -3) =
      quadBlockG e a := by
    unfold quadBlockG quadJetOrder; push_cast; ring
  rwa [hq, hg] at hprod

/-- Finite set of column monomials `(e, a)` in block `(q, g)` of `QuadBox B J C D`. -/
def blockColSet (B J C D q : ℕ) (g : ℤ) : Finset ((Fin 4 →₀ ℕ) × ℕ) :=
  if q ≤ B then
    (Finset.range (min D (min q (J / 3)) + 1)).biUnion fun d =>
      (Finset.range (min C (min (q - d) ((J - 3 * d) / 2)) + 1)).biUnion fun c =>
        let hi : ℕ := min (q - d - c) (J - 3 * d - 2 * c)
        let lo : ℕ := (-g - 2 * (c : ℤ) - 3 * (d : ℤ)).toNat
        (Finset.Icc lo hi).image fun b =>
          (Finsupp.equivFunOnFinite.symm ![q - b - c - d, b, c, d],
            (g + (b : ℤ) + 2 * (c : ℤ) + 3 * (d : ℤ)).toNat)
  else ∅

/-- Finite set of row monomials `(e, a)` in block `(q, g)` with `contactWeight e a < m`. -/
def blockRowSet (m q : ℕ) (g : ℤ) : Finset ((Fin 4 →₀ ℕ) × ℕ) :=
  let M : ℕ := ((m : ℤ) - g - (q : ℤ)).toNat
  if M = 0 then ∅
  else
    (Finset.range (min q ((M - 1) / 3) + 1)).biUnion fun r =>
      (Finset.range (min (q - r) ((M - 1 - 3 * r) / 2) + 1)).biUnion fun w =>
        let hi : ℕ := min (q - r - w) (M - 1 - 3 * r - 2 * w)
        let lo : ℕ := ((r : ℤ) - 2 * (w : ℤ) - g - (q : ℤ)).toNat
        (Finset.Icc lo hi).image fun e2 =>
          (Finsupp.equivFunOnFinite.symm ![r, q - r - e2 - w, e2, w],
            (g + (q : ℤ) + (e2 : ℤ) + 2 * (w : ℤ) - (r : ℤ)).toNat)

theorem card_blockColSet_le (B J C D q : ℕ) (g : ℤ) :
    (blockColSet B J C D q g).card ≤ quadColCount B J C D q g := by
  unfold blockColSet quadColCount
  split_ifs with hq
  · refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun d _ => ?_)
    refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun c _ => ?_)
    refine Finset.card_image_le.trans ?_
    rw [Nat.card_Icc]
  · simp

theorem card_blockRowSet_le (m q : ℕ) (g : ℤ) :
    (blockRowSet m q g).card ≤ quadRowCount m q g := by
  unfold blockRowSet quadRowCount
  dsimp only
  split_ifs with hM
  · simp
  · refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun r _ => ?_)
    refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun w _ => ?_)
    refine Finset.card_image_le.trans ?_
    rw [Nat.card_Icc]

theorem mem_blockColSet {B J C D q : ℕ} {g : ℤ} {e : Fin 4 →₀ ℕ} {a : ℕ}
    (hbox : QuadBox B J C D e) (hq : quadGrade e = q) (hg : quadBlockG e a = g) :
    (e, a) ∈ blockColSet B J C D q g := by
  obtain ⟨hB, hJ, hC, hD⟩ := hbox
  unfold blockColSet
  rw [ite_eq_left (by omega : q ≤ B), Finset.mem_biUnion]
  refine ⟨e 3, Finset.mem_range.mpr (by unfold quadGrade quadJetOrder at *; omega), ?_⟩
  rw [Finset.mem_biUnion]
  refine ⟨e 2, Finset.mem_range.mpr (by unfold quadGrade quadJetOrder at *; omega), ?_⟩
  rw [Finset.mem_image]
  refine ⟨e 1, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
  · unfold quadBlockG quadJetOrder at hg; omega
  · unfold quadGrade quadJetOrder at *; omega
  · refine Prod.ext ?_ ?_
    · ext j; fin_cases j <;> simp [quadGrade] at hq ⊢; omega
    · unfold quadBlockG quadJetOrder at hg; omega

theorem mem_blockRowSet {m q : ℕ} {g : ℤ} {e : Fin 4 →₀ ℕ} {a : ℕ}
    (hlt : contactWeight e a < m) (hq : quadGrade e = q) (hg : quadBlockG e a = g) :
    (e, a) ∈ blockRowSet m q g := by
  unfold blockRowSet
  dsimp only
  have hMpos : 0 < (m : ℤ) - g - (q : ℤ) := by
    unfold contactWeight quadGrade quadBlockG quadJetOrder at *; omega
  have hMne : ((m : ℤ) - g - (q : ℤ)).toNat ≠ 0 := by omega
  rw [ite_eq_right hMne, Finset.mem_biUnion]
  refine ⟨e 0, Finset.mem_range.mpr (by
    unfold contactWeight quadGrade quadBlockG quadJetOrder at *; omega), ?_⟩
  rw [Finset.mem_biUnion]
  refine ⟨e 3, Finset.mem_range.mpr (by
    unfold contactWeight quadGrade quadBlockG quadJetOrder at *; omega), ?_⟩
  rw [Finset.mem_image]
  refine ⟨e 2, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
  · unfold quadGrade quadBlockG quadJetOrder at *; omega
  · unfold contactWeight quadGrade quadBlockG quadJetOrder at *; omega
  · refine Prod.ext ?_ ?_
    · ext j; fin_cases j <;> simp [quadGrade] at hq ⊢; omega
    · unfold quadGrade quadBlockG quadJetOrder at *; omega

/-- The `(q, g)` image subspace of `quadTrunc m ∘ pureQuadShift` restricted to `QuadBox B J C D`. -/
def blockImage (m B J C D q : ℕ) (g : ℤ) : Submodule F (JetPolys3 F) :=
  Submodule.span F ((blockColSet B J C D q g).image fun ea =>
    quadTrunc m (pureQuadShift (mono3 ea.1 ea.2 (1 : F))))

theorem blockImage_le_rowSpan (m B J C D q : ℕ) (g : ℤ) :
    blockImage (F := F) m B J C D q g ≤
      Submodule.span F ((blockRowSet m q g).image fun ea => mono3 ea.1 ea.2 (1 : F)) := by
  rw [blockImage, Submodule.span_le]
  intro P hP
  rw [Finset.mem_coe, Finset.mem_image] at hP
  obtain ⟨ea, hea, rfl⟩ := hP
  have hblk : pureQuadShift (mono3 ea.1 ea.2 (1 : F)) ∈ blockSubspace q g := by
    have hq_g : quadGrade ea.1 = q ∧ quadBlockG ea.1 ea.2 = g := by
      unfold blockColSet at hea
      split_ifs at hea with hq
      · simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_Icc] at hea
        obtain ⟨d, hd, c, hc, b, ⟨hlo, hhi⟩, hEq⟩ := hea
        cases hEq
        refine ⟨by unfold quadGrade; simp; omega, by unfold quadBlockG quadJetOrder; simp; omega⟩
      · simp at hea
    rw [← hq_g.1, ← hq_g.2]
    exact pureQuadShift_mem_block
  set Q := quadTrunc m (pureQuadShift (mono3 ea.1 ea.2 (1 : F)))
  rw [jetPolys3_as_sum Q]
  apply Submodule.sum_mem
  intro xy hxy
  have hnz : coeff3 Q xy.1 xy.2 ≠ 0 := mem_supp3_iff.mp hxy
  rw [coeff3_quadTrunc] at hnz
  split_ifs at hnz with hlt
  · have hbg := hblk xy.1 xy.2 hnz
    have hmem : xy ∈ blockRowSet m q g := mem_blockRowSet hlt hbg.1 hbg.2
    have hsmul : mono3 xy.1 xy.2 (coeff3 Q xy.1 xy.2) = coeff3 Q xy.1 xy.2 • mono3 xy.1 xy.2 (1 : F) := by
      apply jetPolys3_ext; intro e' a'
      rw [coeff3_smul, coeff3_mono3, coeff3_mono3]
      split_ifs <;> simp
    rw [hsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image.mpr ⟨xy, hmem, rfl⟩))
  · exact (hnz rfl).elim

theorem finrank_blockImage_le (m B J C D q : ℕ) (g : ℤ) :
    Module.finrank F (blockImage (F := F) m B J C D q g) ≤ quadBlockNom m B J C D q g := by
  unfold quadBlockNom
  apply le_min
  · have : Module.Finite F
        (Submodule.span F (((blockRowSet m q g).image fun ea => mono3 ea.1 ea.2 (1 : F)) : Set (JetPolys3 F))) :=
      Module.Finite.span_of_finite F (Finset.finite_toSet _)
    have h1 := Submodule.finrank_mono (blockImage_le_rowSpan (F := F) m B J C D q g)
    have h2 : Module.finrank F (Submodule.span F
        (((blockRowSet m q g).image fun ea => mono3 ea.1 ea.2 (1 : F)) : Set (JetPolys3 F))) ≤
        (blockRowSet m q g).card :=
      (finrank_span_le_card _).trans (by simpa using Finset.card_image_le)
    exact h1.trans (h2.trans (card_blockRowSet_le m q g))
  · have h2 : Module.finrank F (blockImage (F := F) m B J C D q g) ≤ (blockColSet B J C D q g).card :=
      (finrank_span_le_card _).trans (by simpa using Finset.card_image_le)
    exact h2.trans (card_blockColSet_le B J C D q g)

/-- Sum of `blockImage` over all active `(q, g)` blocks (`0 ≤ q ≤ B`, `-J ≤ g < m`). -/
def totalBlockImage (m B J C D : ℕ) : Submodule F (JetPolys3 F) :=
  ⨆ p ∈ (Finset.range (B + 1)) ×ˢ (Finset.range (m + J)),
    blockImage (F := F) m B J C D p.1 ((p.2 : ℤ) - (J : ℤ))

private theorem finite_biSup {ι : Type*} (s : Finset ι) (f : ι → Submodule F (JetPolys3 F))
    (hfin : ∀ i ∈ s, Module.Finite F (f i)) :
    Module.Finite F (⨆ i ∈ s, f i : Submodule F (JetPolys3 F)) := by
  induction s using Finset.cons_induction with
  | empty =>
    have hbot : (⨆ i ∈ (∅ : Finset ι), f i : Submodule F (JetPolys3 F)) = ⊥ := by simp
    rw [hbot]; infer_instance
  | cons a s ha ih =>
    have hsup : (⨆ i ∈ Finset.cons a s ha, f i) = f a ⊔ ⨆ i ∈ s, f i := by
      rw [Finset.cons_eq_insert, Finset.iSup_insert]
    rw [hsup]
    have := hfin a (Finset.mem_cons_self a s)
    have := ih (fun i hi => hfin i (Finset.mem_cons_of_mem hi))
    infer_instance

private theorem finrank_biSup_le {ι : Type*} (s : Finset ι) (f : ι → Submodule F (JetPolys3 F))
    (hfin : ∀ i ∈ s, Module.Finite F (f i)) :
    Module.finrank F (⨆ i ∈ s, f i : Submodule F (JetPolys3 F)) ≤ ∑ i ∈ s, Module.finrank F (f i) := by
  induction s using Finset.cons_induction with
  | empty =>
    have hbot : (⨆ i ∈ (∅ : Finset ι), f i : Submodule F (JetPolys3 F)) = ⊥ := by simp
    rw [hbot, Finset.sum_empty, finrank_bot]
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    have hsup : (⨆ i ∈ Finset.cons a s ha, f i) = f a ⊔ ⨆ i ∈ s, f i := by
      rw [Finset.cons_eq_insert, Finset.iSup_insert]
    rw [hsup]
    have : Module.Finite F (f a) := hfin a (Finset.mem_cons_self a s)
    have : Module.Finite F (⨆ i ∈ s, f i : Submodule F (JetPolys3 F)) :=
      finite_biSup s f (fun i hi => hfin i (Finset.mem_cons_of_mem hi))
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (f a) (⨆ i ∈ s, f i)
    have hih := ih (fun i hi => hfin i (Finset.mem_cons_of_mem hi))
    omega

theorem finrank_totalBlockImage_le (m B J C D : ℕ) :
    Module.finrank F (totalBlockImage (F := F) m B J C D) ≤ rank3 m B J C D := by
  unfold totalBlockImage rank3
  have hfin : ∀ p ∈ (Finset.range (B + 1)) ×ˢ (Finset.range (m + J)),
      Module.Finite F (blockImage (F := F) m B J C D p.1 ((p.2 : ℤ) - (J : ℤ))) :=
    fun _ _ => Module.Finite.span_of_finite F (Finset.finite_toSet _)
  refine (finrank_biSup_le _ _ hfin).trans ?_
  rw [Finset.sum_product]
  exact Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun u _ =>
    finrank_blockImage_le m B J C D q ((u : ℤ) - (J : ℤ))

theorem finite_totalBlockImage (m B J C D : ℕ) :
    Module.Finite F (totalBlockImage (F := F) m B J C D) :=
  finite_biSup _ _ (fun _ _ => Module.Finite.span_of_finite F (Finset.finite_toSet _))

/-- Every `P ∈ quadBoxSubmodule B J C D` maps under `quadTrunc m ∘ pureQuadShift` into
`totalBlockImage m B J C D`. -/
theorem quadTrunc_pureQuadShift_mem_totalBlockImage {m B J C D : ℕ} {P : JetPolys3 F}
    (hP : P ∈ quadBoxSubmodule B J C D) :
    quadTrunc m (pureQuadShift P) ∈ totalBlockImage m B J C D := by
  rw [jetPolys3_as_sum P, map_sum, map_sum]
  apply Submodule.sum_mem
  intro ea hea
  have hbox : QuadBox B J C D ea.1 := hP ea.1 ea.2 (mem_supp3_iff.mp hea)
  have hsmul : mono3 ea.1 ea.2 (coeff3 P ea.1 ea.2) = coeff3 P ea.1 ea.2 • mono3 ea.1 ea.2 (1 : F) := by
    apply jetPolys3_ext; intro e' a'
    rw [coeff3_smul, coeff3_mono3, coeff3_mono3]; split_ifs <;> simp
  rw [hsmul, map_smul, map_smul]
  apply Submodule.smul_mem
  set q := quadGrade ea.1
  set g := quadBlockG ea.1 ea.2
  by_cases hgm : g < (m : ℤ)
  · have hqB : q ≤ B := hbox.1
    have hgJ : -(J : ℤ) ≤ g := by
      have := hbox.2.1; unfold g quadBlockG; omega
    let u : ℕ := (g + (J : ℤ)).toNat
    have hu_lt : u < m + J := by omega
    have hu_eq : (u : ℤ) - (J : ℤ) = g := by omega
    have hmem_pair : (q, u) ∈ (Finset.range (B + 1)) ×ˢ (Finset.range (m + J)) :=
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr hu_lt⟩
    refine Submodule.mem_iSup_of_mem (q, u) (Submodule.mem_iSup_of_mem hmem_pair ?_)
    rw [hu_eq]
    exact Submodule.subset_span (Finset.mem_image.mpr ⟨ea, mem_blockColSet hbox rfl rfl, rfl⟩)
  · have hzero : quadTrunc m (pureQuadShift (mono3 ea.1 ea.2 (1 : F))) = 0 := by
      apply jetPolys3_ext; intro e' a'
      rw [coeff3_quadTrunc, coeff3_zero]
      split_ifs with hlt
      · by_contra hnz
        have hblk := pureQuadShift_mem_block (F := F) (e := ea.1) (a := ea.2) (c := 1) e' a' hnz
        have hg_eq : quadBlockG e' a' = g := hblk.2
        unfold contactWeight at hlt
        unfold quadBlockG quadJetOrder at hg_eq
        omega
      · rfl
    rw [hzero]
    exact Submodule.zero_mem _

/-- **Main Order-3 Local Node Rank Bound (`quadLocalRank_le`)**:
Over EVERY field `F`, for ANY subspace `S ≤ quadBoxSubmodule B J C D` and any node `(x, r)`,
`finrank F (range ((quadTrunc m ∘ quadShift x r)|_S)) ≤ rank3 m B J C D`. -/
theorem quadLocalRank_le {m B J C D : ℕ} (x r : F) (S : Submodule F (JetPolys3 F))
    (hS : S ≤ quadBoxSubmodule B J C D) :
    Module.finrank F (LinearMap.range
      (((quadTrunc m).comp (quadShift x r).toLinearMap).domRestrict S)) ≤ rank3 m B J C D := by
  have hle : LinearMap.range (((quadTrunc m).comp (quadShift x r).toLinearMap).domRestrict S) ≤
      totalBlockImage m B J C D := by
    rintro _ ⟨⟨P, hPS⟩, rfl⟩
    exact quadTrunc_pureQuadShift_mem_totalBlockImage (recenter3_mem_quadBoxSubmodule x r (hS hPS))
  have _ : Module.Finite F (totalBlockImage (F := F) m B J C D) := finite_totalBlockImage m B J C D
  exact (Submodule.finrank_mono hle).trans (finrank_totalBlockImage_le m B J C D)

/-! ### 5. Exact `mod-R` Quotient Rank Lemma (`quotient_rank_le`) & Existence Criterion -/

/-- The node-`(x, r)` `mod-R` quotient contact map `JetPolys3 F →ₗ[F] JetPolys3 F / (I_m + ⟨Φ(R)⟩)`. -/
def modRMap (x r : F) (R : JetPolys3 F) (m : ℕ) :
    JetPolys3 F →ₗ[F] (JetPolys3 F ⧸ (contactIdeal m ⊔ Ideal.span {quadShift x r R})) :=
  ((contactIdeal m ⊔ Ideal.span {quadShift x r R}).restrictScalars F).mkQ.comp
    (quadShift x r).toLinearMap

private theorem finrank_range_add_finrank_inf_ker {N : Type*} [AddCommMonoid N] [Module F N]
    (g : JetPolys3 F →ₗ[F] N) (V : Submodule F (JetPolys3 F)) [Module.Finite F V] :
    Module.finrank F (LinearMap.range (g.domRestrict V)) +
      Module.finrank F (V ⊓ LinearMap.ker g : Submodule F (JetPolys3 F)) =
        Module.finrank F V := by
  have : IsNoetherian F V := isNoetherian_of_isNoetherianRing_of_finite F V
  let K : Submodule F (JetPolys3 F) := V ⊓ LinearMap.ker g
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl K
  let W : Submodule F (JetPolys3 F) := V ⊓ C
  have hKW_inf : K ⊓ W = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxK, hxW⟩
    have : x ∈ K ⊓ C := ⟨hxK, hxW.2⟩
    rw [hC.inf_eq_bot] at this
    exact this
  have hKW_sup : K ⊔ W = V := by
    have hmod : (K ⊔ C) ⊓ V = K ⊔ (C ⊓ V) := sup_inf_assoc_of_le C (inf_le_left : K ≤ V)
    rw [hC.sup_eq_top, top_inf_eq, inf_comm C V] at hmod
    exact hmod.symm
  have : Module.Finite F K :=
    Module.Finite.of_injective (Submodule.inclusion (inf_le_left : K ≤ V))
      (Submodule.inclusion_injective _)
  have : Module.Finite F W :=
    Module.Finite.of_injective (Submodule.inclusion (inf_le_left : W ≤ V))
      (Submodule.inclusion_injective _)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq K W
  rw [hKW_sup, hKW_inf, finrank_bot, add_zero] at hsum
  have hinj : Function.Injective (g.domRestrict W) := by
    intro w₁ w₂ heq
    apply Subtype.ext
    have hsub : w₁.1 - w₂.1 ∈ K ⊓ W := by
      refine ⟨⟨Submodule.sub_mem V w₁.2.1 w₂.2.1, ?_⟩, Submodule.sub_mem W w₁.2 w₂.2⟩
      change g (w₁.1 - w₂.1) = 0
      have h1 : g w₁.1 = g w₂.1 := heq
      calc g (w₁.1 - w₂.1) = g (w₁.1 + (-1 : F) • w₂.1) := by rw [neg_one_smul, sub_eq_add_neg]
        _ = g w₁.1 + (-1 : F) • g w₂.1 := by rw [map_add, map_smul]
        _ = (1 : F) • g w₂.1 + (-1 : F) • g w₂.1 := by rw [h1, one_smul]
        _ = ((1 : F) + (-1 : F)) • g w₂.1 := by rw [← add_smul]
        _ = 0 := by rw [add_neg_cancel, zero_smul]
    rw [hKW_inf, Submodule.mem_bot, sub_eq_zero] at hsub
    exact hsub
  have hrange : LinearMap.range (g.domRestrict W) = LinearMap.range (g.domRestrict V) := by
    apply le_antisymm
    · rintro y ⟨w, rfl⟩
      exact ⟨⟨w.1, w.2.1⟩, rfl⟩
    · rintro y ⟨v, rfl⟩
      have hv : v.1 ∈ K ⊔ W := hKW_sup.symm ▸ v.2
      rw [Submodule.mem_sup] at hv
      obtain ⟨k, hk, w, hw, hkw⟩ := hv
      refine ⟨⟨w, hw⟩, ?_⟩
      change g w = g v.1
      rw [← hkw, map_add, LinearMap.mem_ker.mp hk.2, zero_add]
  have heq_W : Module.finrank F (LinearMap.range (g.domRestrict V)) = Module.finrank F W := by
    rw [← hrange]
    exact LinearMap.finrank_range_of_inj hinj
  have hK_eq : Module.finrank F K = Module.finrank F (V ⊓ LinearMap.ker g : Submodule F (JetPolys3 F)) := rfl
  omega

/-- **Exact `mod-R` Quotient Rank Bound (`quotient_rank_le`)**:
For any nonzero `R ∈ JetPolys3 F`, any finite-dimensional `V ≤ JetPolys3 F`, and any `V_sub`
satisfying `R · V_sub ≤ V`,
`finrank(range(modRMap|_V)) + finrank(range(Φ^(m - o_R)|_{V_sub})) ≤ finrank(range(Φ^m|_V))`,
where `o_R = contactVal (quadShift x r R)`. -/
theorem quotient_rank_le (x r : F) {R : JetPolys3 F} (hR : R ≠ 0) (m : ℕ)
    (V V_sub : Submodule F (JetPolys3 F)) [Module.Finite F V]
    (hsub : ∀ H ∈ V_sub, R * H ∈ V) :
    Module.finrank F (LinearMap.range ((modRMap x r R m).domRestrict V)) +
      Module.finrank F (LinearMap.range
        (((quadTrunc (m - contactVal (quadShift x r R))).comp
          (quadShift x r).toLinearMap).domRestrict V_sub)) ≤
      Module.finrank F (LinearMap.range
        (((quadTrunc m).comp (quadShift x r).toLinearMap).domRestrict V)) := by
  let gΦ : JetPolys3 F →ₗ[F] JetPolys3 F := (quadTrunc m).comp (quadShift x r).toLinearMap
  let gΨ : JetPolys3 F →ₗ[F] (JetPolys3 F ⧸ (contactIdeal m ⊔ Ideal.span {quadShift x r R})) :=
    modRMap x r R m
  let gSub : JetPolys3 F →ₗ[F] JetPolys3 F :=
    (quadTrunc (m - contactVal (quadShift x r R))).comp (quadShift x r).toLinearMap
  have : IsNoetherian F V := isNoetherian_of_isNoetherianRing_of_finite F V
  let μV : V_sub →ₗ[F] V :=
    { toFun := fun H => ⟨R * H.1, hsub H.1 H.2⟩
      map_add' := fun H₁ H₂ => Subtype.ext (mul_add R H₁.1 H₂.1)
      map_smul' := fun c H => Subtype.ext (by simp) }
  have hμV_inj : Function.Injective μV := fun H₁ H₂ h =>
    Subtype.ext (mul_left_cancel₀ hR (congrArg Subtype.val h))
  have : Module.Finite F V_sub := Module.Finite.of_injective μV hμV_inj
  have hL_ne : quadShift x r R ≠ 0 := fun h0 =>
    hR (quadShift_injective x r (h0.trans (map_zero _).symm))
  have hker_le : (V ⊓ LinearMap.ker gΦ : Submodule F (JetPolys3 F)) ≤
      (V ⊓ LinearMap.ker gΨ : Submodule F (JetPolys3 F)) := by
    intro v ⟨hvV, hvΦ⟩
    refine ⟨hvV, ?_⟩
    change gΦ v = 0 at hvΦ
    change gΨ v = 0
    have hmem : quadShift x r v ∈ contactIdeal m := by
      have hker := ker_quadTrunc (F := F) m
      have : quadShift x r v ∈ LinearMap.ker (quadTrunc (F := F) m) := hvΦ
      rw [hker] at this; exact this
    change Submodule.Quotient.mk (quadShift x r v) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_sup_left hmem
  let RV_sub : Submodule F (JetPolys3 F) :=
    Submodule.map (LinearMap.mulLeft F R) V_sub
  have hRV_le_V : RV_sub ≤ V := by
    rintro _ ⟨H, hH, rfl⟩; exact hsub H hH
  have hRV_le_kerΨ : RV_sub ≤ (V ⊓ LinearMap.ker gΨ : Submodule F (JetPolys3 F)) := by
    rintro _ ⟨H, hH, rfl⟩
    refine ⟨hsub H hH, ?_⟩
    change Submodule.Quotient.mk (quadShift x r (R * H)) = 0
    rw [Submodule.Quotient.mk_eq_zero, map_mul]
    exact Submodule.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨quadShift x r H, rfl⟩)
  have : Module.Finite F (V ⊓ LinearMap.ker gΨ : Submodule F (JetPolys3 F)) :=
    Module.Finite.of_injective (Submodule.inclusion (inf_le_left : V ⊓ LinearMap.ker gΨ ≤ V))
      (Submodule.inclusion_injective _)
  have : Module.Finite F RV_sub :=
    Module.Finite.of_injective (Submodule.inclusion hRV_le_V) (Submodule.inclusion_injective _)
  have hker_RV : (RV_sub ⊓ LinearMap.ker gΦ : Submodule F (JetPolys3 F)) =
      Submodule.map (LinearMap.mulLeft F R) (V_sub ⊓ LinearMap.ker gSub) := by
    ext P
    simp only [Submodule.mem_inf, Submodule.mem_map, LinearMap.mulLeft_apply, LinearMap.mem_ker]
    constructor
    · rintro ⟨⟨H, hH, rfl⟩, hgΦ⟩
      refine ⟨H, ⟨hH, ?_⟩, rfl⟩
      have h1 : quadShift x r (R * H) ∈ contactIdeal m := by
        have hker := ker_quadTrunc (F := F) m
        have : quadShift x r (R * H) ∈ LinearMap.ker (quadTrunc (F := F) m) := hgΦ
        rw [hker] at this; exact this
      rw [map_mul, mul_mem_contactIdeal_iff hL_ne] at h1
      have hker2 := ker_quadTrunc (F := F) (m - contactVal (quadShift x r R))
      change quadShift x r H ∈ LinearMap.ker (quadTrunc (F := F) _)
      rw [hker2]; exact h1
    · rintro ⟨H, ⟨hH, hgSub⟩, rfl⟩
      refine ⟨⟨H, hH, rfl⟩, ?_⟩
      have h2 : quadShift x r H ∈ contactIdeal (m - contactVal (quadShift x r R)) := by
        have hker2 := ker_quadTrunc (F := F) (m - contactVal (quadShift x r R))
        have : quadShift x r H ∈ LinearMap.ker (quadTrunc (F := F) _) := hgSub
        rw [hker2] at this; exact this
      have h1 : quadShift x r (R * H) ∈ contactIdeal m := by
        rw [map_mul, mul_mem_contactIdeal_iff hL_ne]; exact h2
      have hker := ker_quadTrunc (F := F) m
      change quadShift x r (R * H) ∈ LinearMap.ker (quadTrunc (F := F) m)
      rw [hker]; exact h1
  have hmul_inj : Function.Injective (LinearMap.mulLeft F R) := fun H₁ H₂ h =>
    mul_left_cancel₀ hR h
  have hfin_RV : Module.finrank F RV_sub = Module.finrank F V_sub := by
    let e : V_sub ≃ₗ[F] RV_sub :=
      LinearEquiv.ofInjective ((LinearMap.mulLeft F R).domRestrict V_sub)
        (fun H₁ H₂ h => Subtype.ext (hmul_inj h))
        |>.trans (LinearEquiv.ofEq _ _ (by ext y; simp [RV_sub, Submodule.mem_map]))
    exact e.finrank_eq.symm
  have hfin_kerRV : Module.finrank F (RV_sub ⊓ LinearMap.ker gΦ : Submodule F (JetPolys3 F)) =
      Module.finrank F (V_sub ⊓ LinearMap.ker gSub : Submodule F (JetPolys3 F)) := by
    rw [hker_RV]
    let e : (V_sub ⊓ LinearMap.ker gSub : Submodule F (JetPolys3 F)) ≃ₗ[F]
        Submodule.map (LinearMap.mulLeft F R) (V_sub ⊓ LinearMap.ker gSub) :=
      LinearEquiv.ofInjective
        ((LinearMap.mulLeft F R).domRestrict (V_sub ⊓ LinearMap.ker gSub))
        (fun H₁ H₂ h => Subtype.ext (hmul_inj h))
        |>.trans (LinearEquiv.ofEq _ _ (by ext y; simp [Submodule.mem_map]))
    exact e.finrank_eq.symm
  have hrange_mono : Module.finrank F (LinearMap.range (gΦ.domRestrict RV_sub)) ≤
      Module.finrank F (LinearMap.range (gΦ.domRestrict (V ⊓ LinearMap.ker gΨ : Submodule F (JetPolys3 F)))) := by
    have : Module.Finite F (LinearMap.range (gΦ.domRestrict (V ⊓ LinearMap.ker gΨ : Submodule F (JetPolys3 F)))) :=
      Module.Finite.range _
    apply Submodule.finrank_mono
    rintro y ⟨v, rfl⟩
    exact ⟨⟨v.1, hRV_le_kerΨ v.2⟩, rfl⟩
  have hrn_V_Phi := finrank_range_add_finrank_inf_ker gΦ V
  have hrn_V_Psi := finrank_range_add_finrank_inf_ker gΨ V
  have hrn_kerPsi_Phi := finrank_range_add_finrank_inf_ker gΦ (V ⊓ LinearMap.ker gΨ : Submodule F (JetPolys3 F))
  have hrn_RV_Phi := finrank_range_add_finrank_inf_ker gΦ RV_sub
  have hrn_Vsub_Sub := finrank_range_add_finrank_inf_ker gSub V_sub
  have hker_inf_eq : ((V ⊓ LinearMap.ker gΨ) ⊓ LinearMap.ker gΦ : Submodule F (JetPolys3 F)) =
      (V ⊓ LinearMap.ker gΦ : Submodule F (JetPolys3 F)) := by
    apply le_antisymm
    · intro x hx; exact ⟨hx.1.1, hx.2⟩
    · intro x hx; exact ⟨hker_le hx, hx.2⟩
  rw [hker_inf_eq] at hrn_kerPsi_Phi
  rw [hfin_RV, hfin_kerRV] at hrn_RV_Phi
  change Module.finrank F (LinearMap.range (gΨ.domRestrict V)) +
      Module.finrank F (LinearMap.range (gSub.domRestrict V_sub)) ≤
      Module.finrank F (LinearMap.range (gΦ.domRestrict V))
  omega

/-- **Master `mod-R` Quotient Interpolant Existence Theorem**:
If `finrank V - finrank V_sub > ∑ i, finrank (range (modRMap (node i) (word i) R m |_V))`
where `R · V_sub = V ∩ ⟨R⟩`, then there exists `Q ∈ V` with `¬ (R ∣ Q)` satisfying the
`mod-R` contact condition at every node `i ∈ ι`. -/
theorem exists_modR_interpolant {ι : Type*} [Fintype ι] (node word : ι → F) (m : ℕ)
    {R : JetPolys3 F} (hR : R ≠ 0) (V V_sub : Submodule F (JetPolys3 F)) [Module.Finite F V]
    (hinter : ∀ P ∈ V, R ∣ P → ∃ H ∈ V_sub, P = R * H)
    (hsub : ∀ H ∈ V_sub, R * H ∈ V)
    (hgt : ∑ i : ι, Module.finrank F (LinearMap.range ((modRMap (node i) (word i) R m).domRestrict V)) +
        Module.finrank F V_sub < Module.finrank F V) :
    ∃ Q ∈ V, ¬ (R ∣ Q) ∧ ∀ i : ι,
      quadShift (node i) (word i) Q ∈ contactIdeal m ⊔ Ideal.span {quadShift (node i) (word i) R} := by
  have : IsNoetherian F V := isNoetherian_of_isNoetherianRing_of_finite F V
  let kerAt (i : ι) : Submodule F (JetPolys3 F) :=
    V ⊓ LinearMap.ker (modRMap (node i) (word i) R m)
  have hkerAt_fin : ∀ i : ι, Module.Finite F (kerAt i) := fun i =>
    Module.Finite.of_injective (Submodule.inclusion (inf_le_left : kerAt i ≤ V))
      (Submodule.inclusion_injective _)
  have hkerAt_rn : ∀ i : ι,
      Module.finrank F (LinearMap.range ((modRMap (node i) (word i) R m).domRestrict V)) +
        Module.finrank F (kerAt i) = Module.finrank F V := fun i =>
    finrank_range_add_finrank_inf_ker (modRMap (node i) (word i) R m) V
  have hcodim : ∀ s : Finset ι,
      Module.finrank F V ≤
        Module.finrank F (V ⊓ ⨅ i ∈ s, kerAt i : Submodule F (JetPolys3 F)) +
        ∑ i ∈ s, Module.finrank F (LinearMap.range ((modRMap (node i) (word i) R m).domRestrict V)) := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      have htop : (V ⊓ ⨅ i ∈ (∅ : Finset ι), kerAt i : Submodule F (JetPolys3 F)) = V := by simp
      rw [htop, Finset.sum_empty, add_zero]
    | cons a s ha ih =>
      rw [Finset.sum_cons]
      have hinf : (V ⊓ ⨅ i ∈ Finset.cons a s ha, kerAt i : Submodule F (JetPolys3 F)) =
          kerAt a ⊓ (V ⊓ ⨅ i ∈ s, kerAt i : Submodule F (JetPolys3 F)) := by
        rw [Finset.cons_eq_insert, Finset.iInf_insert]
        ext x
        simp only [Submodule.mem_inf, kerAt]
        tauto
      rw [hinf]
      set A : Submodule F (JetPolys3 F) := kerAt a
      set B : Submodule F (JetPolys3 F) := V ⊓ ⨅ i ∈ s, kerAt i
      have : Module.Finite F A := hkerAt_fin a
      have : Module.Finite F B :=
        Module.Finite.of_injective (Submodule.inclusion (inf_le_left : B ≤ V))
          (Submodule.inclusion_injective _)
      have hsup_le : Module.finrank F (A ⊔ B : Submodule F (JetPolys3 F)) ≤ Module.finrank F V :=
        Submodule.finrank_mono (sup_le inf_le_left inf_le_left)
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq A B
      have hA := hkerAt_rn a
      have hA_eq : Module.finrank F A = Module.finrank F (kerAt a) := rfl
      have hB_eq : Module.finrank F B = Module.finrank F (V ⊓ ⨅ i ∈ s, kerAt i : Submodule F (JetPolys3 F)) := rfl
      omega
  let K : Submodule F (JetPolys3 F) := V ⊓ ⨅ i ∈ (Finset.univ : Finset ι), kerAt i
  have hK_gt : Module.finrank F V_sub < Module.finrank F K := by
    have h1 := hcodim Finset.univ
    change Module.finrank F V ≤ Module.finrank F K +
      ∑ i : ι, Module.finrank F (LinearMap.range ((modRMap (node i) (word i) R m).domRestrict V)) at h1
    omega
  let μ : V_sub →ₗ[F] JetPolys3 F :=
    { toFun := fun H => R * H.1
      map_add' := fun H₁ H₂ => mul_add R H₁.1 H₂.1
      map_smul' := fun c H => by simp }
  let μV : V_sub →ₗ[F] V :=
    { toFun := fun H => ⟨R * H.1, hsub H.1 H.2⟩
      map_add' := fun H₁ H₂ => Subtype.ext (mul_add R H₁.1 H₂.1)
      map_smul' := fun c H => Subtype.ext (by simp) }
  have hμV_inj : Function.Injective μV := fun H₁ H₂ h =>
    Subtype.ext (mul_left_cancel₀ hR (congrArg Subtype.val h))
  have hμ_inj : Function.Injective μ := fun H₁ H₂ h =>
    Subtype.ext (mul_left_cancel₀ hR h)
  have : Module.Finite F V_sub := Module.Finite.of_injective μV hμV_inj
  have : Module.Finite F K :=
    Module.Finite.of_injective (Submodule.inclusion (inf_le_left : K ≤ V))
      (Submodule.inclusion_injective _)
  have : Module.Finite F (LinearMap.range μ) :=
    Module.Finite.of_injective (Submodule.inclusion (show LinearMap.range μ ≤ V by
      rintro _ ⟨H, rfl⟩; exact hsub H.1 H.2)) (Submodule.inclusion_injective _)
  have hrank_R : Module.finrank F (LinearMap.range μ) = Module.finrank F V_sub :=
    LinearMap.finrank_range_of_inj hμ_inj
  have hnot_le : ¬ (K ≤ LinearMap.range μ) := fun hle => by
    have := Submodule.finrank_mono hle
    omega
  rw [IsConcreteLE.not_le_iff_exists] at hnot_le
  obtain ⟨Q, hQK, hQnotR⟩ := hnot_le
  have hQV : Q ∈ V := hQK.1
  refine ⟨Q, hQV, ?_, ?_⟩
  · intro hdvd
    obtain ⟨H, hHV, hEq⟩ := hinter Q hQV hdvd
    exact hQnotR ⟨⟨H, hHV⟩, hEq.symm⟩
  · intro i
    have hki : Q ∈ kerAt i := by
      have := (Submodule.mem_iInf _).mp hQK.2 i
      exact (Submodule.mem_iInf _).mp this (Finset.mem_univ i)
    have hmk : modRMap (node i) (word i) R m Q = 0 := hki.2
    change Submodule.Quotient.mk (quadShift (node i) (word i) Q) = 0 at hmk
    exact (Submodule.Quotient.mk_eq_zero _).mp hmk

/-! ### 6. Direct `finrank` Formula for `quadSpace k W B J C D` & `F[E, W, R]` Independence Helper -/

/-- Exact `Finset` of exponents `e : Fin 4 →₀ ℕ` in `QuadBox B J C D`. -/
def quadBoxFinset (B J C D : ℕ) : Finset (Fin 4 →₀ ℕ) :=
  (Finset.range (min D (min B (J / 3)) + 1)).biUnion fun d =>
    (Finset.range (min C (min (B - d) ((J - 3 * d) / 2)) + 1)).biUnion fun c =>
      (Finset.range (min (B - d - c) (J - 3 * d - 2 * c) + 1)).biUnion fun b =>
        (Finset.range (B - (b + c + d) + 1)).image fun a =>
          Finsupp.equivFunOnFinite.symm ![a, b, c, d]

theorem mem_quadBoxFinset_iff {B J C D : ℕ} {e : Fin 4 →₀ ℕ} :
    e ∈ quadBoxFinset B J C D ↔ QuadBox B J C D e := by
  unfold quadBoxFinset QuadBox quadGrade quadJetOrder
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨d, hd, c, hc, b, hb, a, ha, rfl⟩
    simp; omega
  · rintro ⟨hB, hJ, hC, hD⟩
    refine ⟨e 3, by omega, e 2, by omega, e 1, by omega, e 0, by omega, ?_⟩
    ext j; fin_cases j <;> simp

/-- Exact monomial basis pairs `(e, a)` of `quadSpace k W B J C D`. -/
def quadSpacePairs (k W B J C D : ℕ) : Finset ((Fin 4 →₀ ℕ) × ℕ) :=
  (quadBoxFinset B J C D).biUnion fun e =>
    (Finset.range (W + quadJetOrder e + 1 - k * quadGrade e)).image fun a => (e, a)

theorem mem_quadSpacePairs_iff {k W B J C D : ℕ} {ea : (Fin 4 →₀ ℕ) × ℕ}
    (hWk : ∀ e, QuadBox B J C D e → k * quadGrade e ≤ W + quadJetOrder e) :
    ea ∈ quadSpacePairs k W B J C D ↔
      QuadBox B J C D ea.1 ∧ ea.2 + k * quadGrade ea.1 ≤ W + quadJetOrder ea.1 := by
  rcases ea with ⟨e, a⟩
  unfold quadSpacePairs
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range, mem_quadBoxFinset_iff]
  constructor
  · rintro ⟨e', he', a', ha', hEq⟩
    cases hEq
    have hle := hWk e he'
    exact ⟨he', by omega⟩
  · rintro ⟨he, hle⟩
    refine ⟨e, he, a, ?_, rfl⟩
    have := hWk e he
    omega

/-- Exact dimension of `quadSpace k W B J C D` when every box monomial has nonnegative `X`-degree budget. -/
theorem finrank_quadSpace {k W B J C D : ℕ}
    (hWk : ∀ e, QuadBox B J C D e → k * quadGrade e ≤ W + quadJetOrder e) :
    Module.Finite F (quadSpace (F := F) k W B J C D) ∧
    Module.finrank F (quadSpace (F := F) k W B J C D) =
      ∑ e ∈ quadBoxFinset B J C D, (W + quadJetOrder e + 1 - k * quadGrade e) := by
  let S := quadSpacePairs k W B J C D
  let v : S → JetPolys3 F := fun p => mono3 p.1.1 p.1.2 (1 : F)
  have hv_mem : ∀ p : S, v p ∈ quadSpace (F := F) k W B J C D := by
    intro ⟨⟨e, a⟩, hp⟩
    rw [mem_quadSpacePairs_iff hWk] at hp
    refine ⟨fun e' a' hnz => ?_, fun e' a' hnz => ?_⟩
    · rw [coeff3_mono3] at hnz; split_ifs at hnz with h
      · rw [← h.1]; exact hp.1
      · exact (hnz rfl).elim
    · rw [coeff3_mono3] at hnz; split_ifs at hnz with h
      · rw [← h.1, ← h.2]; exact hp.2
      · exact (hnz rfl).elim
  have hv_li : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hcoeff := congrArg (fun P₀ => coeff3 P₀ i.1.1 i.1.2) hc
    rw [coeff3_zero, coeff3_sum, Finset.sum_eq_single i] at hcoeff
    · simpa [v, coeff3_smul, coeff3_mono3] using hcoeff
    · intro j _ hne
      rw [coeff3_smul, coeff3_mono3]
      split_ifs with h
      · exfalso; exact hne (Subtype.ext (Prod.ext h.1 h.2))
      · simp
    · intro hnot; exact (hnot (Finset.mem_univ i)).elim
  have hspan : Submodule.span F (Set.range v) = quadSpace (F := F) k W B J C D := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨p, rfl⟩; exact hv_mem p
    · intro P hP
      rw [jetPolys3_as_sum P]
      apply Submodule.sum_mem
      intro ea hea
      have hnz : coeff3 P ea.1 ea.2 ≠ 0 := mem_supp3_iff.mp hea
      have hpair : ea ∈ S := (mem_quadSpacePairs_iff hWk).mpr ⟨hP.1 ea.1 ea.2 hnz, hP.2 ea.1 ea.2 hnz⟩
      have hsmul : mono3 ea.1 ea.2 (coeff3 P ea.1 ea.2) = coeff3 P ea.1 ea.2 • v ⟨ea, hpair⟩ := by
        apply jetPolys3_ext; intro e' a'
        rw [coeff3_smul, coeff3_mono3, coeff3_mono3]; split_ifs <;> simp
      rw [hsmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨ea, hpair⟩, rfl⟩)
  have hfin : Module.Finite F (quadSpace (F := F) k W B J C D) := by
    rw [← hspan]
    exact Module.Finite.span_of_finite F (Set.finite_range v)
  have hcard_S : S.card = ∑ e ∈ quadBoxFinset B J C D, (W + quadJetOrder e + 1 - k * quadGrade e) := by
    unfold S quadSpacePairs
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.card_image_of_injective _ (fun a₁ a₂ h => congrArg Prod.snd h), Finset.card_range]
    · intro e₁ _ e₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rw [Finset.mem_image] at hx₁ hx₂
      obtain ⟨_, _, rfl⟩ := hx₁
      obtain ⟨_, _, hEq⟩ := hx₂
      exact hne (congrArg Prod.fst hEq).symm
  refine ⟨hfin, ?_⟩
  rw [← hspan, finrank_span_eq_card hv_li, Fintype.card_coe, hcard_S]

/-- Closed-form moments of `quadBoxFinset B J C D`: card, `∑ q`, `∑ v`. -/
theorem quadBoxFinset_moments (B J C D : ℕ) :
    (quadBoxFinset B J C D).card = quadCard B J C D ∧
    (∑ e ∈ quadBoxFinset B J C D, quadGrade e) = quadSumQ B J C D ∧
    (∑ e ∈ quadBoxFinset B J C D, quadJetOrder e) = quadSumV B J C D := by
  have hdisj : ∀ (f : (Fin 4 →₀ ℕ) → ℕ),
      ∑ e ∈ quadBoxFinset B J C D, f e =
        ∑ d ∈ Finset.range (min D (min B (J / 3)) + 1),
          ∑ c ∈ Finset.range (min C (min (B - d) ((J - 3 * d) / 2)) + 1),
            ∑ b ∈ Finset.range (min (B - d - c) (J - 3 * d - 2 * c) + 1),
              ∑ a ∈ Finset.range (B - (b + c + d) + 1),
                f (Finsupp.equivFunOnFinite.symm ![a, b, c, d]) := by
    intro f
    unfold quadBoxFinset
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_image]
          intro a₁ _ a₂ _ hEq
          have := congrArg (fun g : Fin 4 →₀ ℕ => g 0) hEq
          simpa using this
        · intro b₁ _ b₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro x hx₁ hx₂
          rw [Finset.mem_image] at hx₁ hx₂
          obtain ⟨a₁, _, rfl⟩ := hx₁
          obtain ⟨a₂, _, hEq⟩ := hx₂
          have := congrArg (fun g : Fin 4 →₀ ℕ => g 1) hEq
          simp at this; exact hne this.symm
      · intro c₁ _ c₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        simp only [Finset.mem_biUnion, Finset.mem_image] at hx₁ hx₂
        obtain ⟨_, _, _, _, rfl⟩ := hx₁
        obtain ⟨_, _, _, _, hEq⟩ := hx₂
        have := congrArg (fun g : Fin 4 →₀ ℕ => g 2) hEq
        simp at this; exact hne this.symm
    · intro d₁ _ d₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_biUnion, Finset.mem_image] at hx₁ hx₂
      obtain ⟨_, _, _, _, _, _, rfl⟩ := hx₁
      obtain ⟨_, _, _, _, _, _, hEq⟩ := hx₂
      have := congrArg (fun g : Fin 4 →₀ ℕ => g 3) hEq
      simp at this; exact hne this.symm
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_eq_sum_ones, hdisj (fun _ => 1)]
    unfold quadCard
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun b _ => by simp
  · rw [hdisj quadGrade]
    unfold quadSumQ
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun b _ => ?_
    have hterm : ∀ a, quadGrade (Finsupp.equivFunOnFinite.symm ![a, b, c, d]) = a + (b + c + d) := by
      intro a; unfold quadGrade; simp; omega
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_range_id, Finset.sum_const,
      Finset.card_range, smul_eq_mul]
    ring
  · rw [hdisj quadJetOrder]
    unfold quadSumV
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun b _ => ?_
    have hterm : ∀ a, quadJetOrder (Finsupp.equivFunOnFinite.symm ![a, b, c, d]) = b + 2 * c + 3 * d := by
      intro a; unfold quadJetOrder; simp
    simp_rw [hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- Exact closed-form `finrank` of `quadSpace k W B J C D` when `k * B ≤ W`:
`finrank = (W + 1) * quadCard + quadSumV - k * quadSumQ`. -/
theorem finrank_quadSpace_closed {k W B J C D : ℕ} (hWB : k * B ≤ W) :
    Module.Finite F (quadSpace (F := F) k W B J C D) ∧
    Module.finrank F (quadSpace (F := F) k W B J C D) + k * quadSumQ B J C D =
      (W + 1) * quadCard B J C D + quadSumV B J C D := by
  have hWk : ∀ e, QuadBox B J C D e → k * quadGrade e ≤ W + quadJetOrder e := by
    intro e he
    have : k * quadGrade e ≤ k * B := Nat.mul_le_mul_left k he.1
    omega
  obtain ⟨hfin, hfr⟩ := finrank_quadSpace (F := F) (k := k) (W := W) (B := B) (J := J) (C := C) (D := D) hWk
  refine ⟨hfin, ?_⟩
  obtain ⟨hcard, hsumQ, hsumV⟩ := quadBoxFinset_moments B J C D
  rw [hfr, ← hsumQ, ← hsumV, ← hcard, Finset.mul_sum, ← Finset.sum_add_distrib]
  have h1 : (∑ e ∈ quadBoxFinset B J C D, (W + quadJetOrder e + 1 - k * quadGrade e + k * quadGrade e)) =
      ∑ e ∈ quadBoxFinset B J C D, ((W + 1) + quadJetOrder e) := by
    refine Finset.sum_congr rfl fun e he => ?_
    have := hWk e (mem_quadBoxFinset_iff.mp he)
    omega
  rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]

/-! ### 7. Characteristic-Free `F[E, W, R]` Leading-Monomial Independence Helper -/

/-- Polynomial ring `F[E, W, R]` (`X 0 = E`, `X 1 = W`, `X 2 = R`) for Order-3 lower bounds. -/
abbrev EWRPoly (F : Type*) [CommRing F] := MvPolynomial (Fin 3) F

/-- Weighted Order-3 degree `e + 2 w + 3 r` on `F[E, W, R]`. -/
def ewrWeight (m : Fin 3 →₀ ℕ) : ℕ := m 0 + 2 * m 1 + 3 * m 2

/-- Strict monomial ordering key `(e + 2w + 3r, (-r, -w))` on `F[E, W, R]`. -/
def ewrKey (m : Fin 3 →₀ ℕ) : Lex (ℕ × Lex (ℤ × ℤ)) :=
  toLex (ewrWeight m, toLex (-(m 2 : ℤ), -(m 1 : ℤ)))

theorem ewrKey_injective : Function.Injective ewrKey := by
  intro m₁ m₂ h
  have hp : (ewrWeight m₁, toLex (-(m₁ 2 : ℤ), -(m₁ 1 : ℤ))) =
      (ewrWeight m₂, toLex (-(m₂ 2 : ℤ), -(m₂ 1 : ℤ))) := ofLex_inj.mpr h
  have hw : m₁ 0 + 2 * m₁ 1 + 3 * m₁ 2 = m₂ 0 + 2 * m₂ 1 + 3 * m₂ 2 := congrArg Prod.fst hp
  have hp2 : (-(m₁ 2 : ℤ), -(m₁ 1 : ℤ)) = (-(m₂ 2 : ℤ), -(m₂ 1 : ℤ)) :=
    ofLex_inj.mpr (congrArg Prod.snd hp)
  have hr : -(m₁ 2 : ℤ) = -(m₂ 2 : ℤ) := congrArg Prod.fst hp2
  have hww : -(m₁ 1 : ℤ) = -(m₂ 1 : ℤ) := congrArg Prod.snd hp2
  ext j; fin_cases j <;> simp <;> omega

/-- `f ∈ F[E, W, R]` has strict minimal leading term `(m, c)` (`c ≠ 0`) under `ewrKey`. -/
def HasEWRLead (f : EWRPoly F) (m : Fin 3 →₀ ℕ) (c : F) : Prop :=
  c ≠ 0 ∧ f.coeff m = c ∧ ∀ m' ∈ f.support, m' ≠ m → ewrKey m < ewrKey m'

/-- Any family in `F[E, W, R]` with distinct `ewrKey`-leading monomials is linearly independent
over EVERY field `F` of EVERY characteristic. -/
theorem linearIndependent_of_hasEWRLead {ι : Type*} [Fintype ι]
    (v : ι → EWRPoly F) (m : ι → (Fin 3 →₀ ℕ)) (c : ι → F)
    (hlead : ∀ i, HasEWRLead (v i) (m i) (c i)) (hinj : Function.Injective m) :
    LinearIndependent F v := by
  rw [Fintype.linearIndependent_iff]
  intro coeff hsum
  by_contra hne
  push Not at hne
  obtain ⟨i₀, hi₀⟩ := hne
  let S : Finset ι := Finset.univ.filter fun i => coeff i ≠ 0
  have hSne : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  obtain ⟨im, himS, himMin⟩ := Finset.exists_min_image S (fun i => ewrKey (m i)) hSne
  have him_nz : coeff im ≠ 0 := (Finset.mem_filter.mp himS).2
  have hcoeff := congrArg (fun p : EWRPoly F => p.coeff (m im)) hsum
  rw [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_sum] at hcoeff
  have hother : ∀ i ∈ Finset.univ, i ≠ im → (coeff i • v i).coeff (m im) = 0 := by
    intro i _ hne_i
    rw [MvPolynomial.coeff_smul, smul_eq_mul]
    by_cases hci : coeff i = 0
    · rw [hci, zero_mul]
    · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩
      have hle : ewrKey (m im) ≤ ewrKey (m i) := himMin i hiS
      have hlt : ewrKey (m im) < ewrKey (m i) :=
        lt_of_le_of_ne hle (fun heq => hne_i (hinj (ewrKey_injective heq)).symm)
      have hv0 : (v i).coeff (m im) = 0 := by
        by_contra hvnz
        have hmem : m im ∈ (v i).support := MvPolynomial.mem_support_iff.mpr hvnz
        have hne_m : m im ≠ m i := fun heq => hne_i (hinj heq).symm
        exact not_lt_of_gt hlt ((hlead i).2.2 (m im) hmem hne_m)
      rw [hv0, mul_zero]
  rw [Finset.sum_eq_single im hother (fun h => (h (Finset.mem_univ _)).elim),
    MvPolynomial.coeff_smul, smul_eq_mul, (hlead im).2.1] at hcoeff
  exact mul_ne_zero him_nz (hlead im).1 hcoeff

end BlockRankProof

end

end Koala7065.QuadNodeRank

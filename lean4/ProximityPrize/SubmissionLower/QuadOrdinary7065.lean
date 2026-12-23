import ProximityPrize.SubmissionLower.GraphSurface2InA4_7065
import ProximityPrize.SubmissionLower.QuadWeightedBezout7065
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false

/-!
# Order-3 Ordinary-Node Incidence Bounds (`QuadOrdinary7065.lean`)

Formalizes the full ordinary-node incidence theorem (`ordinary.md`) across Range 2
(`201 <= M.overhead <= 3,849`) on top of `QuadWeightedBezout7065.lean` with zero scheme theory
and zero `mod-R` linear algebra:

1. **Local Taylor Series Reconstruction (`H_j / S^{2j - 7}` for `4 <= j <= M`) via `U`-indeterminate:**
   - Exact weight bound `wdeg3 1 2 3 (H_j) <= j + (2 * j - 7) * (rj - 3)`, solution uniqueness
     `coeff_eq_reconCoeff`, and universal polynomial reconstruction
     `evalJetPolyAt_recon_eq_zero_of_ideal`.
2. **Elementary Ring-Theoretic Isolation Transfer (`local_isMinimalPrime_of_generic_isolated`):**
   - Transfers `IsGenericIsolated5 R k (polyJetPoint5 g)` directly to
     `(localTestIdeal R0_E x c0 k M_lim).IsMinimalPrime (pointKer3 E q_g)` at every nonsingular
     agreeing node `i : I`.
3. **Per-Node Bound, Finite Double-Counting Incidence Theorem & Window 2 Partitions:**
   - `per_node_ordinary_card_le`: `|Gamma_iso_nonsing(i)| <= (rj * D^2) / 6`.
   - `ordinary_incidence_sum_le`: `sum_{gamma in Gamma_iso} (nonsingHits R0 M F J gamma).card <= J.card * ((rj * D^2) / 6)`.
   - `ordinary_partition_le`, `ordinary_window2_rb30_rj12_7065` (`C_hit = 15,504`, `|Gamma_ord| <= 200,000 T`,
     `>= 163,305` singular agreeing nodes on `Gamma_sing`), and `ordinary_window2_rb45_rj18_7065`
     (`C_hit = 139,294`, `|Gamma_ord| <= 200,000 T`, `>= 39,515` singular agreeing nodes on `Gamma_sing`).
-/

namespace Koala7065.QuadOrdinary

open Polynomial MvPolynomial Finset
open K1 (I K node)
open K1_14 (L liftPoly)
open K1_14_1 (nodeL)
open Koala7000.IsolatedJet22J (p7000 BaseField)
open Koala7000.StaticDiff (n7000 b7000 T7000 dX dX_mk dX_algebraMap dX_zero dX_one dX_C
  dX_add dX_mul dX_neg dX_sub dX_pow)
open Koala7065.QuadJetBase (Poly5s IsZFree5 polyJetPoint5 staticJetPoint5 six_ne_zero_baseField)
open Koala7065.GraphSurface2InA4 (pderivX5 coeff_pderivX5 D3 sep3 B3 flow3 num3
  isZFree5_pderiv isZFree5_D3 isZFree5_sep3 isZFree5_B3 isZFree5_flow3 isZFree5_num3
  embedL5 TrueWeightLT5)
open Koala7065.QuadWeightedBezout (Poly3F pointKer3 pointKer3_isMaximal pointKer3_isPrime
  pointKer3_injective pointKer3_eq_span wdeg3 wdeg3_zero wdeg3_C wdeg3_X0 wdeg3_X1 wdeg3_X2
  wdeg3_add_le wdeg3_neg wdeg3_mul_le wdeg3_C_mul_le wdeg3_pow_le wdeg3_sum_le
  weighted_iso_card_le_family weighted_iso_card_le_three)
open scoped Polynomial BigOperators

noncomputable section

local instance instCommRingPoly5sOrd : CommRing Poly5s := inferInstance

private lemma p7000_prime_ord : Nat.Prime p7000 :=
  (CharP.char_is_prime_or_zero K p7000).resolve_right (by decide)

abbrev Poly4U (E : Type*) [CommRing E] := MvPolynomial (Fin 4) E

/-! ### Section 2: Local Taylor Series Reconstruction (`H_j / S^{2j - 7}`) via `U`-Indeterminate -/

/-- Weighted degree on `Poly4U E = E[c_1, c_2, c_3, U]` with weights `(1, 2, 3, s)`. -/
def wdeg4U {E : Type*} [CommRing E] (s : ℕ) (p : Poly4U E) : ℕ :=
  p.support.sup fun m => m 0 + 2 * m 1 + 3 * m 2 + s * m 3

lemma wdeg4U_zero {E : Type*} [CommRing E] (s : ℕ) : wdeg4U s (0 : Poly4U E) = 0 := by simp [wdeg4U]

lemma wdeg4U_C {E : Type*} [CommRing E] (s : ℕ) (c : E) : wdeg4U s (MvPolynomial.C c) = 0 := by
  unfold wdeg4U; apply Nat.eq_zero_of_le_zero; refine Finset.sup_le fun m hm => ?_
  by_cases hm0 : m = 0
  · subst hm0; simp
  · exact (MvPolynomial.mem_support_iff.mp hm (by simp [MvPolynomial.coeff_C, Ne.symm hm0])).elim

lemma wdeg4U_X0 {E : Type*} [CommRing E] (s : ℕ) : wdeg4U s (MvPolynomial.X 0 : Poly4U E) ≤ 1 := by
  unfold wdeg4U; refine Finset.sup_le fun m hm => ?_
  by_cases hm0 : m = Finsupp.single 0 1
  · subst hm0; simp
  · exact (MvPolynomial.mem_support_iff.mp hm (by simp [MvPolynomial.coeff_X, Ne.symm hm0])).elim

lemma wdeg4U_X1 {E : Type*} [CommRing E] (s : ℕ) : wdeg4U s (MvPolynomial.X 1 : Poly4U E) ≤ 2 := by
  unfold wdeg4U; refine Finset.sup_le fun m hm => ?_
  by_cases hm0 : m = Finsupp.single 1 1
  · subst hm0; simp
  · exact (MvPolynomial.mem_support_iff.mp hm (by simp [MvPolynomial.coeff_X, Ne.symm hm0])).elim

lemma wdeg4U_X2 {E : Type*} [CommRing E] (s : ℕ) : wdeg4U s (MvPolynomial.X 2 : Poly4U E) ≤ 3 := by
  unfold wdeg4U; refine Finset.sup_le fun m hm => ?_
  by_cases hm0 : m = Finsupp.single 2 1
  · subst hm0; simp
  · exact (MvPolynomial.mem_support_iff.mp hm (by simp [MvPolynomial.coeff_X, Ne.symm hm0])).elim

lemma wdeg4U_X3 {E : Type*} [CommRing E] (s : ℕ) : wdeg4U s (MvPolynomial.X 3 : Poly4U E) ≤ s := by
  unfold wdeg4U; refine Finset.sup_le fun m hm => ?_
  by_cases hm0 : m = Finsupp.single 3 1
  · subst hm0; simp
  · exact (MvPolynomial.mem_support_iff.mp hm (by simp [MvPolynomial.coeff_X, Ne.symm hm0])).elim

lemma wdeg4U_add_le {E : Type*} [CommRing E] (s : ℕ) (f g : Poly4U E) :
    wdeg4U s (f + g) ≤ max (wdeg4U s f) (wdeg4U s g) := by
  unfold wdeg4U; refine Finset.sup_le fun m hm => ?_
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact le_trans (Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u 0 + 2 * u 1 + 3 * u 2 + s * u 3) h) (le_max_left _ _)
  · exact le_trans (Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u 0 + 2 * u 1 + 3 * u 2 + s * u 3) h) (le_max_right _ _)

lemma wdeg4U_mul_le {E : Type*} [CommRing E] (s : ℕ) (f g : Poly4U E) :
    wdeg4U s (f * g) ≤ wdeg4U s f + wdeg4U s g := by
  unfold wdeg4U; refine Finset.sup_le fun m hm => ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul f g hm)
  have h1 : a 0 + 2 * a 1 + 3 * a 2 + s * a 3 ≤ f.support.sup fun u => u 0 + 2 * u 1 + 3 * u 2 + s * u 3 :=
    Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u 0 + 2 * u 1 + 3 * u 2 + s * u 3) ha
  have h2 : b 0 + 2 * b 1 + 3 * b 2 + s * b 3 ≤ g.support.sup fun u => u 0 + 2 * u 1 + 3 * u 2 + s * u 3 :=
    Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u 0 + 2 * u 1 + 3 * u 2 + s * u 3) hb
  simp only [Finsupp.add_apply]; nlinarith

lemma wdeg4U_C_mul_le {E : Type*} [CommRing E] (s : ℕ) (c : E) (f : Poly4U E) :
    wdeg4U s (MvPolynomial.C c * f) ≤ wdeg4U s f := by
  simpa [wdeg4U_C] using wdeg4U_mul_le s (MvPolynomial.C c) f

lemma wdeg4U_pow_le {E : Type*} [CommRing E] (s : ℕ) (f : Poly4U E) :
    ∀ n : ℕ, wdeg4U s (f ^ n) ≤ n * wdeg4U s f
  | 0 => by
      have h1 : (1 : Poly4U E) = MvPolynomial.C 1 := (map_one MvPolynomial.C).symm
      rw [pow_zero, zero_mul, h1, wdeg4U_C]
  | n + 1 => by
      rw [pow_succ, Nat.succ_mul]
      exact (wdeg4U_mul_le s (f ^ n) f).trans (Nat.add_le_add_right (wdeg4U_pow_le s f n) _)

lemma wdeg4U_sum_le {E ι : Type*} [CommRing E] (s : ℕ) (S : Finset ι) (f : ι → Poly4U E) {D : ℕ}
    (hf : ∀ i ∈ S, wdeg4U s (f i) ≤ D) : wdeg4U s (∑ i ∈ S, f i) ≤ D := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [wdeg4U_zero]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact (wdeg4U_add_le s _ _).trans
      (max_le (hf a (Finset.mem_insert_self _ _)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Exact quotient by `U^2 = (X 3)^2` on `Poly4U E`. -/
def divU2 {E : Type*} [CommRing E] (p : Poly4U E) : Poly4U E :=
  ∑ m ∈ p.support.filter (fun m => 2 ≤ m 3), MvPolynomial.monomial (m - Finsupp.single 3 2) (p.coeff m)

lemma coeff_divU2 {E : Type*} [CommRing E] (p : Poly4U E) (v : Fin 4 →₀ ℕ) :
    (divU2 p).coeff v = p.coeff (v + Finsupp.single 3 2) := by
  classical
  unfold divU2
  rw [MvPolynomial.coeff_sum]
  by_cases hm : v + Finsupp.single 3 2 ∈ p.support
  · rw [Finset.sum_eq_single (v + Finsupp.single 3 2)]
    · rw [add_tsub_cancel_right, MvPolynomial.coeff_monomial, ite_eq_left rfl]
    · intro m hm_in hne
      rw [MvPolynomial.coeff_monomial]
      refine ite_eq_right fun heq => hne ?_
      have h2 : 2 ≤ m 3 := (Finset.mem_filter.mp hm_in).2
      ext i
      have hi := congrArg (fun u : Fin 4 →₀ ℕ => u i) heq
      fin_cases i <;> simp at hi ⊢ <;> omega
    · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨hm, by simp⟩)).elim
  · rw [MvPolynomial.notMem_support_iff.mp hm]
    refine Finset.sum_eq_zero fun m hm_in => ?_
    rw [MvPolynomial.coeff_monomial]
    refine ite_eq_right fun heq => hm ?_
    have h2 : 2 ≤ m 3 := (Finset.mem_filter.mp hm_in).2
    have hmeq : v + Finsupp.single 3 2 = m := by
      ext i
      have hi := congrArg (fun u : Fin 4 →₀ ℕ => u i) heq
      fin_cases i <;> simp at hi ⊢ <;> omega
    exact hmeq ▸ (Finset.mem_filter.mp hm_in).1

lemma mul_U2_divU2_of_dvd {E : Type*} [CommRing E] {p : Poly4U E} (hdvd : MvPolynomial.X 3 ^ 2 ∣ p) :
    MvPolynomial.X 3 ^ 2 * divU2 p = p := by
  obtain ⟨q, rfl⟩ := hdvd
  ext m
  have hX2 : (MvPolynomial.X (3 : Fin 4) : Poly4U E) ^ 2 = MvPolynomial.monomial (Finsupp.single 3 2) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial]
  rw [hX2, MvPolynomial.coeff_monomial_mul', MvPolynomial.coeff_monomial_mul', one_mul, one_mul]
  split_ifs with hle
  · rw [coeff_divU2, tsub_add_cancel_of_le hle, ← hX2, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.coeff_monomial_mul', one_mul, ite_eq_left hle]
  · rfl

lemma wdeg4U_divU2_le {E : Type*} [CommRing E] (s : ℕ) (p : Poly4U E) :
    wdeg4U s (divU2 p) ≤ wdeg4U s p - 2 * s := by
  unfold wdeg4U
  refine Finset.sup_le fun v hv => ?_
  have hc : (divU2 p).coeff v ≠ 0 := MvPolynomial.mem_support_iff.mp hv
  rw [coeff_divU2] at hc
  let u : Fin 4 →₀ ℕ := v + Finsupp.single 3 2
  have hm : u ∈ p.support := MvPolynomial.mem_support_iff.mpr hc
  have hle : u 0 + 2 * u 1 + 3 * u 2 + s * u 3 ≤
      p.support.sup fun m => m 0 + 2 * m 1 + 3 * m 2 + s * m 3 :=
    Finset.le_sup (f := fun m : Fin 4 →₀ ℕ => m 0 + 2 * m 1 + 3 * m 2 + s * m 3) hm
  have hu0 : u 0 = v 0 := by simp [u]
  have hu1 : u 1 = v 1 := by simp [u]
  have hu2 : u 2 = v 2 := by simp [u]
  have hu3 : u 3 = v 3 + 2 := by simp [u]
  rw [hu0, hu1, hu2, hu3, Nat.mul_add] at hle
  omega

/-- Substitute `U = X 3 |-> S : Poly3F E`. -/
def evalU {E : Type*} [CommRing E] (S : Poly3F E) : Poly4U E →ₐ[E] Poly3F E :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, S]

lemma wdeg3_evalU_le {E : Type*} [CommRing E] {s : ℕ} {S : Poly3F E} (hS : wdeg3 1 2 3 S ≤ s) (p : Poly4U E) :
    wdeg3 1 2 3 (evalU S p) ≤ wdeg4U s p := by
  conv_lhs => rw [← p.support_sum_monomial_coeff, map_sum]
  refine wdeg3_sum_le 1 2 3 p.support _ fun m hm => ?_
  rw [MvPolynomial.monomial_eq, map_mul,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
    Fin.prod_univ_four, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]
  simp only [evalU, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  have h1 := wdeg3_C_mul_le 1 2 3 (p.coeff m)
    ((MvPolynomial.X 0 : Poly3F E) ^ m 0 * MvPolynomial.X 1 ^ m 1 * MvPolynomial.X 2 ^ m 2 * S ^ m 3)
  have h2 := wdeg3_mul_le 1 2 3 ((MvPolynomial.X 0 : Poly3F E) ^ m 0 * MvPolynomial.X 1 ^ m 1 * MvPolynomial.X 2 ^ m 2) (S ^ m 3)
  have h3 := wdeg3_mul_le 1 2 3 ((MvPolynomial.X 0 : Poly3F E) ^ m 0 * MvPolynomial.X 1 ^ m 1) (MvPolynomial.X 2 ^ m 2)
  have h4 := wdeg3_mul_le 1 2 3 ((MvPolynomial.X 0 : Poly3F E) ^ m 0) (MvPolynomial.X 1 ^ m 1)
  have hp0 := (wdeg3_pow_le 1 2 3 (MvPolynomial.X 0 : Poly3F E) (m 0)).trans (Nat.mul_le_mul_left _ (wdeg3_X0 1 2 3))
  have hp1 := (wdeg3_pow_le 1 2 3 (MvPolynomial.X 1 : Poly3F E) (m 1)).trans (Nat.mul_le_mul_left _ (wdeg3_X1 1 2 3))
  have hp2 := (wdeg3_pow_le 1 2 3 (MvPolynomial.X 2 : Poly3F E) (m 2)).trans (Nat.mul_le_mul_left _ (wdeg3_X2 1 2 3))
  have hp3 := (wdeg3_pow_le 1 2 3 S (m 3)).trans (Nat.mul_le_mul_left _ hS)
  have hm_le : m 0 + 2 * m 1 + 3 * m 2 + s * m 3 ≤ wdeg4U s p :=
    Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u 0 + 2 * u 1 + 3 * u 2 + s * u 3) hm
  have hcomm : m 3 * s = s * m 3 := mul_comm _ _
  rw [MvPolynomial.algebraMap_eq]
  exact h1.trans (by omega)

/-- Structural polynomial weight invariant `HasPolyWt4 P w0 s`: `wdeg4U s (P.coeff d) <= w0 + d + 2 * d * s`. -/
def HasPolyWt4 {E : Type*} [CommRing E] (P : Polynomial (Poly4U E)) (w0 s : ℕ) : Prop :=
  ∀ d : ℕ, wdeg4U s (P.coeff d) ≤ w0 + d + 2 * d * s

lemma hasPolyWt4_C {E : Type*} [CommRing E] (c : E) (s : ℕ) :
    HasPolyWt4 (Polynomial.C (MvPolynomial.C c) : Polynomial (Poly4U E)) 0 s := fun d => by
  rw [Polynomial.coeff_C]; split_ifs
  · rw [wdeg4U_C]; exact Nat.zero_le _
  · rw [wdeg4U_zero]; exact Nat.zero_le _

lemma hasPolyWt4_add {E : Type*} [CommRing E] {P Q : Polynomial (Poly4U E)} {w0 s : ℕ}
    (hP : HasPolyWt4 P w0 s) (hQ : HasPolyWt4 Q w0 s) : HasPolyWt4 (P + Q) w0 s := fun d => by
  rw [Polynomial.coeff_add]
  exact (wdeg4U_add_le s _ _).trans (max_le (hP d) (hQ d))

lemma hasPolyWt4_mul {E : Type*} [CommRing E] {P Q : Polynomial (Poly4U E)} {w1 w2 s : ℕ}
    (hP : HasPolyWt4 P w1 s) (hQ : HasPolyWt4 Q w2 s) : HasPolyWt4 (P * Q) (w1 + w2) s := fun d => by
  rw [Polynomial.coeff_mul]
  refine wdeg4U_sum_le s _ _ fun x hx => ?_
  have hab : x.1 + x.2 = d := Finset.mem_antidiagonal.mp hx
  have h1 := hP x.1; have h2 := hQ x.2
  have hm := wdeg4U_mul_le s (P.coeff x.1) (Q.coeff x.2)
  nlinarith

lemma hasPolyWt4_pow {E : Type*} [CommRing E] {P : Polynomial (Poly4U E)} {w0 s : ℕ}
    (hP : HasPolyWt4 P w0 s) : ∀ n : ℕ, HasPolyWt4 (P ^ n) (n * w0) s
  | 0 => by
      have h1 : (1 : Polynomial (Poly4U E)) = Polynomial.C (MvPolynomial.C 1) := by rw [map_one, map_one]
      rw [pow_zero, zero_mul, h1]; exact hasPolyWt4_C (1 : E) s
  | n + 1 => by rw [pow_succ, Nat.succ_mul]; exact hasPolyWt4_mul (hasPolyWt4_pow hP n) hP

lemma hasPolyWt4_mono {E : Type*} [CommRing E] {P : Polynomial (Poly4U E)} {w1 w2 s : ℕ}
    (hle : w1 ≤ w2) (hP : HasPolyWt4 P w1 s) : HasPolyWt4 P w2 s := fun d => (hP d).trans (by omega)

/-- Structural `U^2`-divisibility invariant at order `r >= 1`: `U | coeff d` for all `d >= 1`,
and `U^2 | coeff r`. Closed under addition and multiplication! -/
def HasU2At {E : Type*} [CommRing E] (P : Polynomial (Poly4U E)) (r : ℕ) : Prop :=
  (∀ d : ℕ, 1 ≤ d → MvPolynomial.X 3 ∣ P.coeff d) ∧ MvPolynomial.X 3 ^ 2 ∣ P.coeff r

lemma hasU2At_C {E : Type*} [CommRing E] (c : Poly4U E) {r : ℕ} (hr : 1 ≤ r) :
    HasU2At (Polynomial.C c) r := by
  refine ⟨fun d hd => ?_, ?_⟩
  · rw [Polynomial.coeff_C, ite_eq_right (by omega)]; exact dvd_zero _
  · rw [Polynomial.coeff_C, ite_eq_right (by omega)]; exact dvd_zero _

lemma hasU2At_add {E : Type*} [CommRing E] {P Q : Polynomial (Poly4U E)} {r : ℕ}
    (hP : HasU2At P r) (hQ : HasU2At Q r) : HasU2At (P + Q) r :=
  ⟨fun d hd => by rw [Polynomial.coeff_add]; exact dvd_add (hP.1 d hd) (hQ.1 d hd),
   by rw [Polynomial.coeff_add]; exact dvd_add hP.2 hQ.2⟩

lemma hasU2At_mul {E : Type*} [CommRing E] {P Q : Polynomial (Poly4U E)} {r : ℕ}
    (hP : HasU2At P r) (hQ : HasU2At Q r) : HasU2At (P * Q) r := by
  refine ⟨fun d hd => ?_, ?_⟩
  · rw [Polynomial.coeff_mul]
    refine Finset.dvd_sum fun x hx => ?_
    have hab : x.1 + x.2 = d := Finset.mem_antidiagonal.mp hx
    by_cases hx1 : 1 ≤ x.1
    · exact dvd_mul_of_dvd_left (hP.1 x.1 hx1) _
    · exact dvd_mul_of_dvd_right (hQ.1 x.2 (by omega)) _
  · rw [Polynomial.coeff_mul]
    refine Finset.dvd_sum fun x hx => ?_
    have hab : x.1 + x.2 = r := Finset.mem_antidiagonal.mp hx
    by_cases hx1 : x.1 = 0
    · have hx2 : x.2 = r := by omega
      rw [hx2]; exact dvd_mul_of_dvd_right hQ.2 _
    · by_cases hx2 : x.2 = 0
      · have hx1' : x.1 = r := by omega
        rw [hx1']; exact dvd_mul_of_dvd_left hP.2 _
      · rw [sq]; exact mul_dvd_mul (hP.1 x.1 (by omega)) (hQ.1 x.2 (by omega))

lemma hasU2At_pow {E : Type*} [CommRing E] {P : Polynomial (Poly4U E)} {r : ℕ} (hr : 1 ≤ r)
    (hP : HasU2At P r) : ∀ n : ℕ, HasU2At (P ^ n) r
  | 0 => by
      have h1 : (1 : Polynomial (Poly4U E)) = Polynomial.C 1 := (map_one Polynomial.C).symm
      rw [pow_zero, h1]; exact hasU2At_C (1 : Poly4U E) hr
  | n + 1 => by rw [pow_succ]; exact hasU2At_mul (hasU2At_pow hr hP n) hP

/-- Local surface `R_0(c_1, c_2, c_3) = R0_E(c_0, c_1, c_2, c_3, x)` at fixed `(x, c_0)`. -/
def R0_local {E : Type*} [CommRing E] (R0_E : MvPolynomial (Fin 5) E) (x c0 : E) : Poly3F E :=
  MvPolynomial.aeval ![MvPolynomial.C c0, MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.C x] R0_E

/-- Local separant `S = dR_0 / dc_3` at fixed `(x, c_0)`. -/
def sepLocal {E : Type*} [CommRing E] (R0_E : MvPolynomial (Fin 5) E) (x c0 : E) : Poly3F E :=
  MvPolynomial.pderiv 2 (R0_local R0_E x c0)

lemma wdeg3_R0_local_le {E : Type*} [CommRing E] {R0_E : MvPolynomial (Fin 5) E} {rj : ℕ}
    (hR : ∀ m ∈ R0_E.support, m 1 + 2 * m 2 + 3 * m 3 ≤ rj) (x c0 : E) :
    wdeg3 1 2 3 (R0_local R0_E x c0) ≤ rj := by
  unfold R0_local
  conv_lhs => rw [← R0_E.support_sum_monomial_coeff, map_sum]
  refine wdeg3_sum_le 1 2 3 R0_E.support _ fun m hm => ?_
  rw [MvPolynomial.monomial_eq, map_mul,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
    Fin.prod_univ_five]
  simp only [MvPolynomial.aeval_C, MvPolynomial.aeval_X, map_mul, map_pow,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h1 := wdeg3_C_mul_le 1 2 3 (R0_E.coeff m)
    ((MvPolynomial.C c0 : Poly3F E) ^ m 0 * MvPolynomial.X 0 ^ m 1 * MvPolynomial.X 1 ^ m 2 * MvPolynomial.X 2 ^ m 3 * MvPolynomial.C x ^ m 4)
  have h2 := wdeg3_mul_le 1 2 3 (MvPolynomial.C c0 ^ m 0 * MvPolynomial.X 0 ^ m 1 * MvPolynomial.X 1 ^ m 2 * MvPolynomial.X 2 ^ m 3) (MvPolynomial.C x ^ m 4)
  have h3 := wdeg3_mul_le 1 2 3 (MvPolynomial.C c0 ^ m 0 * MvPolynomial.X 0 ^ m 1 * MvPolynomial.X 1 ^ m 2) (MvPolynomial.X 2 ^ m 3)
  have h4 := wdeg3_mul_le 1 2 3 (MvPolynomial.C c0 ^ m 0 * MvPolynomial.X 0 ^ m 1) (MvPolynomial.X 1 ^ m 2)
  have h5 := wdeg3_mul_le 1 2 3 (MvPolynomial.C c0 ^ m 0) (MvPolynomial.X 0 ^ m 1)
  have hc0 : wdeg3 1 2 3 ((MvPolynomial.C c0 : Poly3F E) ^ m 0) = 0 := by rw [← map_pow, wdeg3_C]
  have hx : wdeg3 1 2 3 ((MvPolynomial.C x : Poly3F E) ^ m 4) = 0 := by rw [← map_pow, wdeg3_C]
  have hp0 := (wdeg3_pow_le 1 2 3 (MvPolynomial.X 0 : Poly3F E) (m 1)).trans (Nat.mul_le_mul_left _ (wdeg3_X0 1 2 3))
  have hp1 := (wdeg3_pow_le 1 2 3 (MvPolynomial.X 1 : Poly3F E) (m 2)).trans (Nat.mul_le_mul_left _ (wdeg3_X1 1 2 3))
  have hp2 := (wdeg3_pow_le 1 2 3 (MvPolynomial.X 2 : Poly3F E) (m 3)).trans (Nat.mul_le_mul_left _ (wdeg3_X2 1 2 3))
  have hm_le := hR m hm
  exact h1.trans (by omega)

lemma wdeg3_sepLocal_le {E : Type*} [CommRing E] {R0_E : MvPolynomial (Fin 5) E} {rj : ℕ}
    (hR : ∀ m ∈ R0_E.support, m 1 + 2 * m 2 + 3 * m 3 ≤ rj) (x c0 : E) :
    wdeg3 1 2 3 (sepLocal R0_E x c0) ≤ rj - 3 := by
  have hle := wdeg3_R0_local_le hR x c0
  unfold sepLocal wdeg3
  refine Finset.sup_le fun m hm => ?_
  have hc : (MvPolynomial.pderiv 2 (R0_local R0_E x c0)).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_pderiv] at hc
  let u : Fin 3 →₀ ℕ := m + Finsupp.single 2 1
  have hm' : u ∈ (R0_local R0_E x c0).support :=
    MvPolynomial.mem_support_iff.mpr fun h0 => hc (by simp [u, h0])
  have hsup : 1 * u 0 + 2 * u 1 + 3 * u 2 ≤ rj :=
    (Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => 1 * s 0 + 2 * s 1 + 3 * s 2) hm').trans hle
  have hu0 : u 0 = m 0 := by simp [u]
  have hu1 : u 1 = m 1 := by simp [u]
  have hu2 : u 2 = m 2 + 1 := by simp [u]
  rw [hu0, hu1, hu2] at hsup
  omega

lemma sepLocal_eq_aeval_pderiv3 {E : Type*} [CommRing E] (R0_E : MvPolynomial (Fin 5) E) (x c0 : E) :
    sepLocal R0_E x c0 =
      MvPolynomial.aeval ![MvPolynomial.C c0, MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.C x]
        (MvPolynomial.pderiv 3 R0_E) := by
  unfold sepLocal R0_local
  induction R0_E using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | mul_X a i ha =>
    simp only [map_mul, Derivation.leibniz, map_add, smul_eq_mul, ha]
    fin_cases i <;> simp [MvPolynomial.pderiv_X]

/-- Uniform `r`-th scaled Hasse derivative coordinate (`0 <= r <= 3`) of the `U`-indeterminate jet. -/
def jetUCoord {E : Type*} [CommRing E] (h : ℕ → Poly4U E) (j r : ℕ) : Polynomial (Poly4U E) :=
  ∑ l ∈ Finset.range j, if r ≤ l then
    Polynomial.monomial (l - r)
      (((l.choose r : ℕ) : Poly4U E) *
        (if l ≤ 3 then MvPolynomial.X 3 ^ (2 * (l - r)) * h l else MvPolynomial.X 3 ^ (7 - 2 * r) * h l))
  else 0

/-- Scaled jet tuple `jetU h x j` in `Polynomial (Poly4U E)` corresponding to `t = U^2 * tau`
truncated to indices `0 <= l < j`. -/
def jetU {E : Type*} [CommRing E] (h : ℕ → Poly4U E) (x : E) (j : ℕ) (i : Fin 5) : Polynomial (Poly4U E) :=
  if i.val ≤ 3 then jetUCoord h j i.val
  else Polynomial.C (MvPolynomial.C x) + Polynomial.monomial 1 (MvPolynomial.X 3 ^ 2)

private lemma jetU_le_three {E : Type*} [CommRing E] (h : ℕ → Poly4U E) (x : E) (j : ℕ) {i : Fin 5}
    (hi : i.val ≤ 3) : jetU h x j i = jetUCoord h j i.val := by unfold jetU; exact ite_eq_left hi

private lemma jetU_four {E : Type*} [CommRing E] (h : ℕ → Poly4U E) (x : E) (j : ℕ) :
    jetU h x j 4 = Polynomial.C (MvPolynomial.C x) + Polynomial.monomial 1 (MvPolynomial.X 3 ^ 2) := by
  unfold jetU; exact ite_eq_right (by decide)

/-- Well-founded strong recursion defining `HU R0_E x c0 j : Poly4U E` (`H_j` with `U` unspecialized). -/
def HU {E : Type*} [Field E] (R0_E : MvPolynomial (Fin 5) E) (x c0 : E) : ℕ → Poly4U E
  | 0 => MvPolynomial.C c0
  | 1 => MvPolynomial.X 0
  | 2 => MvPolynomial.X 1
  | 3 => MvPolynomial.X 2
  | j + 4 =>
      let prev : ℕ → Poly4U E := fun l => if _hlt : l < j + 4 then HU R0_E x c0 l else 0
      let errU : Poly4U E :=
        (MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C) (jetU prev x (j + 4)) R0_E).coeff (j + 1)
      MvPolynomial.C (-(((j + 4).choose 3 : ℕ) : E)⁻¹) * divU2 errU
termination_by n => n

/-- Specialized local Taylor numerator `Hlocal R0_E x c0 j : Poly3F E` (`c_j = H_j / S^{2j - 7}`). -/
def Hlocal {E : Type*} [Field E] (R0_E : MvPolynomial (Fin 5) E) (x c0 : E) (j : ℕ) : Poly3F E :=
  evalU (sepLocal R0_E x c0) (HU R0_E x c0 j)

lemma jetU_hasU2At {E : Type*} [CommRing E] (h : ℕ → Poly4U E) (x : E) {j : ℕ} (hj : 4 ≤ j) :
    ∀ i : Fin 5, HasU2At (jetU h x j i) (j - 3) := by
  intro i; unfold jetU; split_ifs with hi3
  · refine ⟨fun d hd => ?_, ?_⟩
    · rw [jetUCoord, Polynomial.finsetSum_coeff]
      refine Finset.dvd_sum fun l _ => ?_
      by_cases hrl : i.val ≤ l
      · rw [ite_eq_left hrl, Polynomial.coeff_monomial, Finsupp.single_apply]
        by_cases hld : l - i.val = d
        · rw [ite_eq_left hld]
          by_cases hl3 : l ≤ 3
          · rw [ite_eq_left hl3]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _) _
          · rw [ite_eq_right hl3]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _) _
        · rw [ite_eq_right hld]; exact dvd_zero _
      · rw [ite_eq_right hrl, Polynomial.coeff_zero]; exact dvd_zero _
    · rw [jetUCoord, Polynomial.finsetSum_coeff]
      refine Finset.dvd_sum fun l hl => ?_
      have hlj : l < j := Finset.mem_range.mp hl
      by_cases hrl : i.val ≤ l
      · rw [ite_eq_left hrl, Polynomial.coeff_monomial, Finsupp.single_apply]
        by_cases hld : l - i.val = j - 3
        · rw [ite_eq_left hld]
          by_cases hl3 : l ≤ 3
          · rw [ite_eq_left hl3]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _
          · rw [ite_eq_right hl3]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _
        · rw [ite_eq_right hld]; exact dvd_zero _
      · rw [ite_eq_right hrl, Polynomial.coeff_zero]; exact dvd_zero _
  · refine ⟨fun d hd => ?_, ?_⟩
    · rw [Polynomial.coeff_add, Polynomial.coeff_C, ite_eq_right (by omega), zero_add,
        Polynomial.coeff_monomial, Finsupp.single_apply]
      split_ifs <;> [exact dvd_pow_self _ (by decide); exact dvd_zero _]
    · rw [Polynomial.coeff_add, Polynomial.coeff_C, ite_eq_right (by omega), zero_add,
        Polynomial.coeff_monomial, Finsupp.single_apply]
      split_ifs <;> [exact dvd_refl _; exact dvd_zero _]

lemma eval2_jetU_hasU2At {E : Type*} [CommRing E] (R0_E : MvPolynomial (Fin 5) E)
    (h : ℕ → Poly4U E) (x : E) {j : ℕ} (hj : 4 ≤ j) :
    HasU2At (MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C) (jetU h x j) R0_E) (j - 3) := by
  induction R0_E using MvPolynomial.induction_on with
  | C c => simpa using hasU2At_C (MvPolynomial.C c) (show 1 ≤ j - 3 by omega)
  | add a b ha hb => rw [map_add]; exact hasU2At_add ha hb
  | mul_X a i ha => rw [map_mul, MvPolynomial.eval₂Hom_X']; exact hasU2At_mul ha (jetU_hasU2At h x hj i)

lemma eval2_jetU_hasPolyWt4 {E : Type*} [CommRing E] {R0_E : MvPolynomial (Fin 5) E} {rj s : ℕ}
    (hR : ∀ m ∈ R0_E.support, m 1 + 2 * m 2 + 3 * m 3 ≤ rj)
    {h : ℕ → Poly4U E} {x : E} {j : ℕ}
    (hh_lo : ∀ l ≤ 3, l < j → wdeg4U s (h l) ≤ l)
    (hh_hi : ∀ l, 4 ≤ l → l < j → wdeg4U s (h l) ≤ l + (2 * l - 7) * s) :
    HasPolyWt4 (MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C) (jetU h x j) R0_E) rj s := by
  have hnat : ∀ (n : ℕ) (p : Poly4U E), wdeg4U s ((n : Poly4U E) * p) ≤ wdeg4U s p := fun n p => by
    rw [← MvPolynomial.C_eq_natCast]; exact wdeg4U_C_mul_le s (n : E) p
  have hJ : ∀ i : Fin 5, HasPolyWt4 (jetU h x j i) (if i.val ≤ 3 then i.val else 0) s := fun i => by
    unfold jetU
    split_ifs with hi3
    · intro d
      rw [jetUCoord, Polynomial.finsetSum_coeff]
      refine wdeg4U_sum_le s _ _ fun l hl => ?_
      have hlj := Finset.mem_range.mp hl
      by_cases hrl : i.val ≤ l
      · rw [ite_eq_left hrl, Polynomial.coeff_monomial, Finsupp.single_apply]
        by_cases hld : l - i.val = d
        · rw [ite_eq_left hld]
          refine (hnat (l.choose i.val) _).trans ?_
          by_cases hl3 : l ≤ 3
          · rw [ite_eq_left hl3]
            have h1 := wdeg4U_mul_le s (MvPolynomial.X 3 ^ (2 * (l - i.val))) (h l)
            have h2 := (wdeg4U_pow_le s (MvPolynomial.X 3 : Poly4U E) (2 * (l - i.val))).trans
              (Nat.mul_le_mul_left _ (wdeg4U_X3 s))
            have h3 := hh_lo l hl3 hlj; rw [← hld]; omega
          · rw [ite_eq_right hl3]
            have h1 := wdeg4U_mul_le s (MvPolynomial.X 3 ^ (7 - 2 * i.val)) (h l)
            have h2 := (wdeg4U_pow_le s (MvPolynomial.X 3 : Poly4U E) (7 - 2 * i.val)).trans
              (Nat.mul_le_mul_left _ (wdeg4U_X3 s))
            have h3 := hh_hi l (by omega) hlj
            have hsub : (7 - 2 * i.val) * s + (2 * l - 7) * s = 2 * d * s := by rw [← Nat.add_mul]; congr 1; omega
            omega
        · rw [ite_eq_right hld, wdeg4U_zero]; exact Nat.zero_le _
      · rw [ite_eq_right hrl, Polynomial.coeff_zero, wdeg4U_zero]; exact Nat.zero_le _
    · intro d
      rw [zero_add, Polynomial.coeff_add]
      refine (wdeg4U_add_le s _ _).trans (max_le ?_ ?_)
      · rw [Polynomial.coeff_C]; split_ifs <;> [rw [wdeg4U_C]; rw [wdeg4U_zero]] <;> exact Nat.zero_le _
      · rw [Polynomial.coeff_monomial, Finsupp.single_apply]; split_ifs with hd1
        · subst hd1
          have h2 := (wdeg4U_pow_le s (MvPolynomial.X 3 : Poly4U E) 2).trans (Nat.mul_le_mul_left 2 (wdeg4U_X3 s))
          omega
        · rw [wdeg4U_zero]; exact Nat.zero_le _
  intro d
  rw [← R0_E.support_sum_monomial_coeff, map_sum, Polynomial.finsetSum_coeff]
  refine wdeg4U_sum_le s R0_E.support _ fun m hm => ?_
  have hmon : HasPolyWt4 (MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C) (jetU h x j)
      (MvPolynomial.monomial m (R0_E.coeff m))) (m 1 + 2 * m 2 + 3 * m 3) s := by
    rw [MvPolynomial.monomial_eq, map_mul,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      Fin.prod_univ_five, MvPolynomial.eval₂Hom_C]
    simp only [map_mul, map_pow, MvPolynomial.eval₂Hom_X', RingHom.comp_apply]
    have hc := hasPolyWt4_C (R0_E.coeff m) s
    have h0 : HasPolyWt4 (jetU h x j 0 ^ m 0) 0 s := by simpa using hasPolyWt4_pow (hJ 0) (m 0)
    have h1 : HasPolyWt4 (jetU h x j 1 ^ m 1) (m 1) s := by simpa using hasPolyWt4_pow (hJ 1) (m 1)
    have h2 : HasPolyWt4 (jetU h x j 2 ^ m 2) (2 * m 2) s := by simpa [mul_comm] using hasPolyWt4_pow (hJ 2) (m 2)
    have h3 : HasPolyWt4 (jetU h x j 3 ^ m 3) (3 * m 3) s := by simpa [mul_comm] using hasPolyWt4_pow (hJ 3) (m 3)
    have h4 : HasPolyWt4 (jetU h x j 4 ^ m 4) 0 s := by simpa using hasPolyWt4_pow (hJ 4) (m 4)
    have hall := hasPolyWt4_mul hc (hasPolyWt4_mul (hasPolyWt4_mul (hasPolyWt4_mul (hasPolyWt4_mul h0 h1) h2) h3) h4)
    simpa only [zero_add, add_zero] using hall
  exact hasPolyWt4_mono (hR m hm) hmon d

/-- Exact weighted-degree bound `wdeg4U (rj - 3) (HU j) <= j + (2*j - 7)*(rj - 3)` (`4 <= j`). -/
lemma wdeg4U_HU_le {E : Type*} [Field E] {R0_E : MvPolynomial (Fin 5) E} {rj : ℕ} (hrj : 3 ≤ rj)
    (hR : ∀ m ∈ R0_E.support, m 1 + 2 * m 2 + 3 * m 3 ≤ rj) (x c0 : E) :
    ∀ j : ℕ, 4 ≤ j → wdeg4U (rj - 3) (HU R0_E x c0 j) ≤ j + (2 * j - 7) * (rj - 3) := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rw [HU]
    let prev : ℕ → Poly4U E := fun l => if hlt : l < n + 4 then HU R0_E x c0 l else 0
    have hlo : ∀ l ≤ 3, l < n + 4 → wdeg4U (rj - 3) (prev l) ≤ l := fun l hl3 hlt => by
      dsimp only [prev]; rw [dite_eq_left hlt]
      match l with
      | 0 => simp [HU, wdeg4U_C]
      | 1 => simpa [HU] using wdeg4U_X0 (E := E) (rj - 3)
      | 2 => simpa [HU] using wdeg4U_X1 (E := E) (rj - 3)
      | 3 => simpa [HU] using wdeg4U_X2 (E := E) (rj - 3)
    have hhi : ∀ l, 4 ≤ l → l < n + 4 → wdeg4U (rj - 3) (prev l) ≤ l + (2 * l - 7) * (rj - 3) := fun l hl4 hlt => by
      dsimp only [prev]; rw [dite_eq_left hlt]; exact ih l hlt hl4
    have hwt := eval2_jetU_hasPolyWt4 (x := x) hR hlo hhi (n + 1)
    have hdiv := wdeg4U_divU2_le (rj - 3)
      ((MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C) (jetU prev x (n + 4)) R0_E).coeff (n + 1))
    have hc := wdeg4U_C_mul_le (rj - 3) (-(((n + 4).choose 3 : ℕ) : E)⁻¹)
      (divU2 ((MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C) (jetU prev x (n + 4)) R0_E).coeff (n + 1)))
    have harith : rj + (n + 1) + 2 * (n + 1) * (rj - 3) - 2 * (rj - 3) =
        (n + 4) + (2 * (n + 4) - 7) * (rj - 3) := by
      have h1 : 2 * (n + 1) * (rj - 3) = (2 * n + 2) * (rj - 3) := by ring
      have h2 : (2 * (n + 4) - 7) * (rj - 3) = (2 * n + 1) * (rj - 3) := by
        have : 2 * (n + 4) - 7 = 2 * n + 1 := by omega
        rw [this]
      rw [h1, h2, show 2 * n + 2 = (2 * n) + 2 by omega, Nat.add_mul,
        show 2 * n + 1 = (2 * n) + 1 by omega, Nat.add_mul, one_mul]
      omega
    exact hc.trans (hdiv.trans ((Nat.sub_le_sub_right hwt _).trans (le_of_eq harith)))

/-- Exact `(1, 2, 3)`-weighted degree bound for `Hlocal R0_E x c0 j` (`4 <= j`). -/
lemma wdeg3_Hlocal_le {E : Type*} [Field E] {R0_E : MvPolynomial (Fin 5) E} {rj : ℕ} (hrj : 3 ≤ rj)
    (hR : ∀ m ∈ R0_E.support, m 1 + 2 * m 2 + 3 * m 3 ≤ rj) (x c0 : E) {j : ℕ} (hj : 4 ≤ j) :
    wdeg3 1 2 3 (Hlocal R0_E x c0 j) ≤ j + (2 * j - 7) * (rj - 3) :=
  (wdeg3_evalU_le (wdeg3_sepLocal_le hR x c0) (HU R0_E x c0 j)).trans (wdeg4U_HU_le hrj hR x c0 j hj)

/-- Evaluating `R0_E` on the shifted jet `(g, g', g^{[2]}, g^{[3]}, x + t)` in `Polynomial A`. -/
def evalJetPolyAt {E A : Type*} [CommRing E] [CommRing A] [Algebra E A]
    (R0_E : MvPolynomial (Fin 5) E) (x : E) (g : Polynomial A) : Polynomial A :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap E A))
    ![g, Polynomial.hasseDeriv 1 g, Polynomial.hasseDeriv 2 g, Polynomial.hasseDeriv 3 g,
      Polynomial.C (algebraMap E A x) + Polynomial.X]
    R0_E

lemma coeff_evalJetPolyAt_zero {E A : Type*} [CommRing E] [CommRing A] [Algebra E A]
    (R0_E : MvPolynomial (Fin 5) E) {x c0 : E} (g : Polynomial A) (hg0 : g.coeff 0 = algebraMap E A c0) :
    (evalJetPolyAt R0_E x g).coeff 0 =
      MvPolynomial.eval₂ (algebraMap E A) ![g.coeff 1, g.coeff 2, g.coeff 3] (R0_local R0_E x c0) := by
  have hev0 : ∀ (p : MvPolynomial (Fin 5) E) (v : Fin 5 → Polynomial A),
      (MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap E A)) v p).coeff 0 =
        MvPolynomial.eval₂ (algebraMap E A) (fun i => (v i).coeff 0) p := by
    intro p v
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add a b ha hb => rw [map_add, Polynomial.coeff_add, MvPolynomial.eval₂_add, ha, hb]
    | mul_X a i ha => rw [map_mul, MvPolynomial.eval₂_mul, Polynomial.mul_coeff_zero, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂_X, ha]
  rw [evalJetPolyAt, hev0]
  have hpt : (fun i : Fin 5 => (![g, Polynomial.hasseDeriv 1 g, Polynomial.hasseDeriv 2 g,
      Polynomial.hasseDeriv 3 g, Polynomial.C (algebraMap E A x) + Polynomial.X] i).coeff 0) =
      ![algebraMap E A c0, g.coeff 1, g.coeff 2, g.coeff 3, algebraMap E A x] := by
    funext i; fin_cases i
    · simpa using hg0
    · change (Polynomial.hasseDeriv 1 g).coeff 0 = g.coeff 1; rw [Polynomial.hasseDeriv_coeff]; simp
    · change (Polynomial.hasseDeriv 2 g).coeff 0 = g.coeff 2; rw [Polynomial.hasseDeriv_coeff]; simp
    · change (Polynomial.hasseDeriv 3 g).coeff 0 = g.coeff 3; rw [Polynomial.hasseDeriv_coeff]; simp
    · simp
  rw [hpt]
  unfold R0_local
  induction R0_E using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb => rw [map_add, MvPolynomial.eval₂_add, MvPolynomial.eval₂_add, ha, hb]
  | mul_X a i ha =>
    rw [map_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, ha]; congr 1
    fin_cases i <;> simp

/-- Key linear-in-`c_j` extraction lemma (`j >= 4`): perturbing `g` by `monomial j a` leaves
coefficients `< j - 3` unchanged and shifts coefficient `j - 3` by `(j.choose 3) * a * sepLocal`. -/
lemma coeff_evalJetPolyAt_add_monomial {E A : Type*} [CommRing E] [CommRing A] [Algebra E A]
    (R0_E : MvPolynomial (Fin 5) E) (x c0 : E) (g : Polynomial A)
    (hg0 : g.coeff 0 = algebraMap E A c0) {j : ℕ} (hj : 4 ≤ j) (a : A) :
    (evalJetPolyAt R0_E x (g + Polynomial.monomial j a)).coeff (j - 3) =
      (evalJetPolyAt R0_E x g).coeff (j - 3) +
        ((j.choose 3 : ℕ) : A) * a *
          MvPolynomial.eval₂ (algebraMap E A) ![g.coeff 1, g.coeff 2, g.coeff 3] (sepLocal R0_E x c0) := by
  have hpert : ∀ (r : ℕ), 1 ≤ r → ∀ (u : A) (v w : Fin 5 → Polynomial A),
      (∀ i : Fin 5, ∀ m < r, (w i).coeff m = (v i).coeff m) →
      (∀ i : Fin 5, i ≠ 3 → (w i).coeff r = (v i).coeff r) →
      (w 3).coeff r = (v 3).coeff r + u →
      ∀ (p : MvPolynomial (Fin 5) E),
        (∀ m < r, (MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap E A)) w p).coeff m =
          (MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap E A)) v p).coeff m) ∧
        (MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap E A)) w p).coeff r =
          (MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap E A)) v p).coeff r +
            u * MvPolynomial.eval₂Hom (algebraMap E A) (fun i => (v i).coeff 0) (MvPolynomial.pderiv 3 p) := by
    intro r hr u v w hlt hne3 heq3 p
    induction p using MvPolynomial.induction_on with
    | C c =>
      refine ⟨fun m _ => by simp, by simp⟩
    | add a b ha hb =>
      refine ⟨fun m hm => by rw [map_add, map_add, Polynomial.coeff_add, Polynomial.coeff_add, ha.1 m hm, hb.1 m hm], ?_⟩
      simp only [map_add, Polynomial.coeff_add, ha.2, hb.2]; ring
    | mul_X a i ha =>
      have h0 : (MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap E A)) v a).coeff 0 =
          MvPolynomial.eval₂Hom (algebraMap E A) (fun t => (v t).coeff 0) a := by
        clear ha
        induction a using MvPolynomial.induction_on with
        | C c => simp
        | add x y hx hy => rw [map_add, map_add, Polynomial.coeff_add, hx, hy]
        | mul_X x t hx => rw [map_mul, map_mul, Polynomial.mul_coeff_zero, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X', hx]
      constructor
      · intro m hm
        simp only [map_mul, MvPolynomial.eval₂Hom_X', Polynomial.coeff_mul]
        refine Finset.sum_congr rfl fun xy hxy => ?_
        have hsum : xy.1 + xy.2 = m := Finset.mem_antidiagonal.mp hxy
        rw [ha.1 xy.1 (by omega), hlt i xy.2 (by omega)]
      · simp only [map_mul, MvPolynomial.eval₂Hom_X', Polynomial.coeff_mul, Derivation.leibniz, smul_eq_mul, map_add, map_mul]
        have hsplit : ∀ (f1 f2 : Polynomial A),
            ∑ xy ∈ Finset.antidiagonal r, f1.coeff xy.1 * f2.coeff xy.2 =
              f1.coeff r * f2.coeff 0 + f1.coeff 0 * f2.coeff r +
                ∑ xy ∈ (Finset.antidiagonal r).filter (fun xy => xy.1 ≠ r ∧ xy.1 ≠ 0), f1.coeff xy.1 * f2.coeff xy.2 := by
          intro f1 f2
          have hr_in : (r, 0) ∈ Finset.antidiagonal r := Finset.mem_antidiagonal.mpr (add_zero r)
          have h0_in : (0, r) ∈ Finset.antidiagonal r := Finset.mem_antidiagonal.mpr (zero_add r)
          have hne0r : (0, r) ≠ (r, 0) := fun h => by have := congrArg Prod.fst h; omega
          have hfilt : (Finset.antidiagonal r).filter (fun xy => xy.1 ≠ r ∧ xy.1 ≠ 0) =
              ((Finset.antidiagonal r).erase (r, 0)).erase (0, r) := by
            ext ⟨a1, a2⟩; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_antidiagonal, ne_eq, Prod.mk.injEq]
            omega
          rw [hfilt, ← Finset.add_sum_erase _ _ hr_in,
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne0r, h0_in⟩)]
          ring
        rw [hsplit, hsplit]
        have hmid : ∑ xy ∈ (Finset.antidiagonal r).filter (fun xy => xy.1 ≠ r ∧ xy.1 ≠ 0),
              (MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap E A)) w a).coeff xy.1 * (w i).coeff xy.2 =
            ∑ xy ∈ (Finset.antidiagonal r).filter (fun xy => xy.1 ≠ r ∧ xy.1 ≠ 0),
              (MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap E A)) v a).coeff xy.1 * (v i).coeff xy.2 := by
          refine Finset.sum_congr rfl fun xy hxy => ?_
          obtain ⟨hs, h1, h2⟩ := Finset.mem_filter.mp hxy
          have hab := Finset.mem_antidiagonal.mp hs
          rw [ha.1 xy.1 (by omega), hlt i xy.2 (by omega)]
        rw [hmid, ha.2, ha.1 0 (by omega), hlt i 0 (by omega), h0]
        by_cases hi3 : i = 3
        · subst hi3; rw [heq3, MvPolynomial.pderiv_X_self, map_one, mul_one]; ring
        · rw [hne3 i hi3, MvPolynomial.pderiv_X_of_ne hi3,
            map_zero (MvPolynomial.eval₂Hom (algebraMap E A) (fun t => (v t).coeff 0)), mul_zero, zero_add]; ring
  have hres := (hpert (j - 3) (by omega) (((j.choose 3 : ℕ) : A) * a)
    ![g, Polynomial.hasseDeriv 1 g, Polynomial.hasseDeriv 2 g, Polynomial.hasseDeriv 3 g,
      Polynomial.C (algebraMap E A x) + Polynomial.X]
    ![g + Polynomial.monomial j a, Polynomial.hasseDeriv 1 (g + Polynomial.monomial j a),
      Polynomial.hasseDeriv 2 (g + Polynomial.monomial j a), Polynomial.hasseDeriv 3 (g + Polynomial.monomial j a),
      Polynomial.C (algebraMap E A x) + Polynomial.X]
    (fun i m hm => by
      fin_cases i
      · simp [Polynomial.coeff_monomial, show j ≠ m by omega]
      · change (Polynomial.hasseDeriv 1 (g + Polynomial.monomial j a)).coeff m = (Polynomial.hasseDeriv 1 g).coeff m
        rw [map_add, Polynomial.coeff_add, Polynomial.hasseDeriv_monomial, Polynomial.coeff_monomial,
          Finsupp.single_apply, ite_eq_right (by omega), add_zero]
      · change (Polynomial.hasseDeriv 2 (g + Polynomial.monomial j a)).coeff m = (Polynomial.hasseDeriv 2 g).coeff m
        rw [map_add, Polynomial.coeff_add, Polynomial.hasseDeriv_monomial, Polynomial.coeff_monomial,
          Finsupp.single_apply, ite_eq_right (by omega), add_zero]
      · change (Polynomial.hasseDeriv 3 (g + Polynomial.monomial j a)).coeff m = (Polynomial.hasseDeriv 3 g).coeff m
        rw [map_add, Polynomial.coeff_add, Polynomial.hasseDeriv_monomial, Polynomial.coeff_monomial,
          Finsupp.single_apply, ite_eq_right (by omega), add_zero]
      · rfl)
    (fun i hi3 => by
      fin_cases i
      · simp [Polynomial.coeff_monomial, show j ≠ j - 3 by omega]
      · change (Polynomial.hasseDeriv 1 (g + Polynomial.monomial j a)).coeff (j - 3) = (Polynomial.hasseDeriv 1 g).coeff (j - 3)
        rw [map_add, Polynomial.coeff_add, Polynomial.hasseDeriv_monomial, Polynomial.coeff_monomial,
          Finsupp.single_apply, ite_eq_right (by omega), add_zero]
      · change (Polynomial.hasseDeriv 2 (g + Polynomial.monomial j a)).coeff (j - 3) = (Polynomial.hasseDeriv 2 g).coeff (j - 3)
        rw [map_add, Polynomial.coeff_add, Polynomial.hasseDeriv_monomial, Polynomial.coeff_monomial,
          Finsupp.single_apply, ite_eq_right (by omega), add_zero]
      · exact (hi3 rfl).elim
      · rfl)
    (by
      change (Polynomial.hasseDeriv 3 (g + Polynomial.monomial j a)).coeff (j - 3) =
        (Polynomial.hasseDeriv 3 g).coeff (j - 3) + ((j.choose 3 : ℕ) : A) * a
      simp [Polynomial.hasseDeriv_monomial, Polynomial.coeff_monomial])
    R0_E).2
  change _ = (evalJetPolyAt R0_E x g).coeff (j - 3) + _
  rw [evalJetPolyAt, hres]; congr 2; rw [sepLocal_eq_aeval_pderiv3]
  have hpt : (fun i : Fin 5 => (![g, Polynomial.hasseDeriv 1 g, Polynomial.hasseDeriv 2 g,
      Polynomial.hasseDeriv 3 g, Polynomial.C (algebraMap E A x) + Polynomial.X] i).coeff 0) =
      ![algebraMap E A c0, g.coeff 1, g.coeff 2, g.coeff 3, algebraMap E A x] := by
    funext i; fin_cases i
    · simpa using hg0
    · change (Polynomial.hasseDeriv 1 g).coeff 0 = g.coeff 1; rw [Polynomial.hasseDeriv_coeff]; simp
    · change (Polynomial.hasseDeriv 2 g).coeff 0 = g.coeff 2; rw [Polynomial.hasseDeriv_coeff]; simp
    · change (Polynomial.hasseDeriv 3 g).coeff 0 = g.coeff 3; rw [Polynomial.hasseDeriv_coeff]; simp
    · simp
  rw [hpt]
  generalize MvPolynomial.pderiv 3 R0_E = P
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb => rw [map_add, map_add, MvPolynomial.eval₂_add, ha, hb]
  | mul_X a i ha => rw [map_mul, map_mul, MvPolynomial.eval₂_mul, ha]; congr 1; fin_cases i <;> simp

/-- Coefficient of `evalJetPolyAt` depends only on coefficients `<= r + 3` of `g`. -/
lemma coeff_evalJetPolyAt_eq_of_coeff_eq {E A : Type*} [CommRing E] [CommRing A] [Algebra E A]
    (R0_E : MvPolynomial (Fin 5) E) (x : E) {g1 g2 : Polynomial A} {r : ℕ}
    (heq : ∀ l ≤ r + 3, g1.coeff l = g2.coeff l) :
    ∀ m ≤ r, (evalJetPolyAt R0_E x g1).coeff m = (evalJetPolyAt R0_E x g2).coeff m := by
  have hgen : ∀ (v1 v2 : Fin 5 → Polynomial A), (∀ i m, m ≤ r → (v1 i).coeff m = (v2 i).coeff m) →
      ∀ (p : MvPolynomial (Fin 5) E) m, m ≤ r →
        (MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap E A)) v1 p).coeff m =
        (MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap E A)) v2 p).coeff m := by
    intro v1 v2 hv p
    induction p using MvPolynomial.induction_on with
    | C c => intro m _; simp
    | add a b ha hb => intro m hm; rw [map_add, map_add, Polynomial.coeff_add, Polynomial.coeff_add, ha m hm, hb m hm]
    | mul_X a i ha =>
      intro m hm
      simp only [map_mul, MvPolynomial.eval₂Hom_X', Polynomial.coeff_mul]
      refine Finset.sum_congr rfl fun xy hxy => ?_
      have hs := Finset.mem_antidiagonal.mp hxy
      rw [ha xy.1 (by omega), hv i xy.2 (by omega)]
  refine hgen _ _ (fun i m hm => ?_) R0_E
  fin_cases i
  · exact heq m (by omega)
  · change (Polynomial.hasseDeriv 1 g1).coeff m = (Polynomial.hasseDeriv 1 g2).coeff m
    rw [Polynomial.hasseDeriv_coeff, Polynomial.hasseDeriv_coeff, heq (m + 1) (by omega)]
  · change (Polynomial.hasseDeriv 2 g1).coeff m = (Polynomial.hasseDeriv 2 g2).coeff m
    rw [Polynomial.hasseDeriv_coeff, Polynomial.hasseDeriv_coeff, heq (m + 2) (by omega)]
  · change (Polynomial.hasseDeriv 3 g1).coeff m = (Polynomial.hasseDeriv 3 g2).coeff m
    rw [Polynomial.hasseDeriv_coeff, Polynomial.hasseDeriv_coeff, heq (m + 3) (by omega)]
  · rfl

/-- Universal reconstructed sequence `c_A j = H_j(q) * sInv^(2*j - 7)` (`j >= 4`) in any `E`-algebra `A`
where `sA = eval_q (sepLocal R0_E x c0)` has inverse `sInv`. -/
def reconCoeff {E A : Type*} [Field E] [CommRing A] [Algebra E A]
    (R0_E : MvPolynomial (Fin 5) E) (x c0 : E) (q : Fin 3 → A) (sInv : A) (j : ℕ) : A :=
  if j ≤ 3 then MvPolynomial.eval₂ (algebraMap E A) q (Hlocal R0_E x c0 j)
  else MvPolynomial.eval₂ (algebraMap E A) q (Hlocal R0_E x c0 j) * sInv ^ (2 * j - 7)

/-- Master Taylor recursion identity: in ANY `E`-algebra `A` with `sA * sInv = 1` and `4 <= j < p7000`,
the `t^{j-3}` coefficient of `evalJetPolyAt` on the reconstructed truncation `∑_{l=0}^j c_A l * t^l` vanishes! -/
lemma coeff_evalJetPolyAt_recon_eq_zero {E A : Type*} [Field E] [CharP E p7000] [CommRing A] [Algebra E A]
    (R0_E : MvPolynomial (Fin 5) E) (x c0 : E) (q : Fin 3 → A) {sInv : A}
    (hsInv : MvPolynomial.eval₂ (algebraMap E A) q (sepLocal R0_E x c0) * sInv = 1)
    {j : ℕ} (hj4 : 4 ≤ j) (hjp : j < p7000) :
    let cA := reconCoeff R0_E x c0 q sInv
    (evalJetPolyAt R0_E x (∑ l ∈ Finset.range (j + 1), Polynomial.monomial l (cA l))).coeff (j - 3) = 0 := by
  intro cA
  set sA := MvPolynomial.eval₂ (algebraMap E A) q (sepLocal R0_E x c0)
  let g_prev : Polynomial A := ∑ l ∈ Finset.range j, Polynomial.monomial l (cA l)
  have hg_split : ∑ l ∈ Finset.range (j + 1), Polynomial.monomial l (cA l) =
      g_prev + Polynomial.monomial j (cA j) := Finset.sum_range_succ _ j
  have hg_coeff : ∀ l : ℕ, g_prev.coeff l = if l < j then cA l else 0 := fun l => by
    dsimp only [g_prev]; rw [Polynomial.finsetSum_coeff]
    by_cases hlj : l < j
    · rw [ite_eq_left hlj, Finset.sum_eq_single l]
      · simp
      · intro m _ hml; simp [Polynomial.coeff_monomial, hml]
      · intro hnot; exact (hnot (Finset.mem_range.mpr hlj)).elim
    · rw [ite_eq_right hlj]
      refine Finset.sum_eq_zero fun m hm => ?_
      have hmj := Finset.mem_range.mp hm
      simp [Polynomial.coeff_monomial, show m ≠ l by omega]
  have hcA_0 : cA 0 = algebraMap E A c0 := by simp [cA, reconCoeff, Hlocal, HU, evalU]
  have hcA_1 : cA 1 = q 0 := by simp [cA, reconCoeff, Hlocal, HU, evalU]
  have hcA_2 : cA 2 = q 1 := by simp [cA, reconCoeff, Hlocal, HU, evalU]
  have hcA_3 : cA 3 = q 2 := by simp [cA, reconCoeff, Hlocal, HU, evalU]
  have hg0 : g_prev.coeff 0 = algebraMap E A c0 := by rw [hg_coeff, ite_eq_left (by omega), hcA_0]
  have hgpt : (![g_prev.coeff 1, g_prev.coeff 2, g_prev.coeff 3] : Fin 3 → A) = q := by
    funext i; fin_cases i
    · simp [hg_coeff, show 1 < j by omega, hcA_1]
    · simp [hg_coeff, show 2 < j by omega, hcA_2]
    · simp [hg_coeff, show 3 < j by omega, hcA_3]
  rw [hg_split, coeff_evalJetPolyAt_add_monomial R0_E x c0 g_prev hg0 hj4 (cA j), hgpt]
  let ev4 : Poly4U E →+* A := (MvPolynomial.eval₂Hom (algebraMap E A) q).comp (evalU (sepLocal R0_E x c0)).toRingHom
  let prev : ℕ → Poly4U E := fun l => if l < j then HU R0_E x c0 l else 0
  have hev4_U : ev4 (MvPolynomial.X 3) = sA := by
    change MvPolynomial.eval₂ (algebraMap E A) q (evalU (sepLocal R0_E x c0) (MvPolynomial.X 3)) = sA
    simp [evalU, sA]
  have hev4_prev : ∀ l < j, ev4 (prev l) = MvPolynomial.eval₂ (algebraMap E A) q (Hlocal R0_E x c0 l) := fun l hlj => by
    dsimp only [prev]; rw [ite_eq_left hlj]; rfl
  let scaleA : Polynomial A →+* Polynomial A :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.monomial 1 (sA ^ 2))
  have hscaleA_coeff : ∀ (P : Polynomial A) (d : ℕ), (scaleA P).coeff d = (sA ^ 2) ^ d * P.coeff d := by
    intro P d
    induction P using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add, Polynomial.coeff_add, ha, hb]; ring
    | monomial n c =>
      change (Polynomial.eval₂ Polynomial.C (Polynomial.monomial 1 (sA ^ 2)) (Polynomial.monomial n c)).coeff d = _
      rw [Polynomial.eval₂_monomial, Polynomial.monomial_pow,
        one_mul, ← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc, ← map_mul,
        Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial, Finsupp.single_apply]
      by_cases hnd : n = d
      · subst hnd; simp [mul_comm]
      · simp [hnd, Ne.symm hnd]
  have hpow_cancel : ∀ (a b : ℕ), b ≤ a → sInv ^ b * sA ^ a = sA ^ (a - b) := fun a b hba => by
    have h1 : sA ^ a = sA ^ b * sA ^ (a - b) := by rw [← pow_add, Nat.add_sub_cancel' hba]
    rw [h1, ← mul_assoc, ← mul_pow, mul_comm sInv sA, hsInv, one_pow, one_mul]
  have hscale_coord : ∀ r ≤ 3, (jetUCoord prev j r).map ev4 = scaleA (Polynomial.hasseDeriv r g_prev) := fun r hr => by
    ext d
    rw [Polynomial.coeff_map, hscaleA_coeff, jetUCoord, Polynomial.finsetSum_coeff, map_sum,
      Polynomial.hasseDeriv_coeff, hg_coeff]
    by_cases hdj : d + r < j
    · rw [ite_eq_left hdj, Finset.sum_eq_single (d + r)]
      · rw [ite_eq_left (by omega), Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_left (by omega),
          map_mul, map_natCast, Nat.add_sub_cancel]
        split_ifs with hd3
        · rw [map_mul, map_pow, hev4_U, hev4_prev (d + r) hdj, ← pow_mul]
          simp only [cA, reconCoeff, ite_eq_left hd3]; ring
        · rw [map_mul, map_pow, hev4_U, hev4_prev (d + r) hdj, ← pow_mul]
          simp only [cA, reconCoeff, ite_eq_right hd3]
          have hcanc := hpow_cancel (2 * d) (2 * (d + r) - 7) (by omega)
          rw [show 2 * d - (2 * (d + r) - 7) = 7 - 2 * r by omega] at hcanc
          calc (((d + r).choose r : ℕ) : A) * (sA ^ (7 - 2 * r) * MvPolynomial.eval₂ (algebraMap E A) q (Hlocal R0_E x c0 (d + r)))
              = (((d + r).choose r : ℕ) : A) * ((sInv ^ (2 * (d + r) - 7) * sA ^ (2 * d)) *
                  MvPolynomial.eval₂ (algebraMap E A) q (Hlocal R0_E x c0 (d + r))) := by rw [hcanc]
            _ = sA ^ (2 * d) * ((((d + r).choose r : ℕ) : A) * (MvPolynomial.eval₂ (algebraMap E A) q (Hlocal R0_E x c0 (d + r)) *
                  sInv ^ (2 * (d + r) - 7))) := by ring
      · intro l _ hld; by_cases hrl : r ≤ l
        · rw [ite_eq_left hrl, Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right (by omega), map_zero]
        · rw [ite_eq_right hrl, Polynomial.coeff_zero, map_zero]
      · intro hnot; exact (hnot (Finset.mem_range.mpr hdj)).elim
    · rw [ite_eq_right hdj, mul_zero, mul_zero]
      refine Finset.sum_eq_zero fun l hl => ?_
      have hlj := Finset.mem_range.mp hl
      by_cases hrl : r ≤ l
      · rw [ite_eq_left hrl, Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right (by omega), map_zero]
      · rw [ite_eq_right hrl, Polynomial.coeff_zero, map_zero]
  have hscale_jet : ∀ i : Fin 5,
      (jetU prev x j i).map ev4 =
        scaleA (![g_prev, Polynomial.hasseDeriv 1 g_prev, Polynomial.hasseDeriv 2 g_prev,
          Polynomial.hasseDeriv 3 g_prev, Polynomial.C (algebraMap E A x) + Polynomial.X] i) := by
    intro i; fin_cases i
    · rw [jetU_le_three prev x j (by decide)]
      change (jetUCoord prev j 0).map ev4 = scaleA g_prev
      rw [← LinearMap.id_apply (R := A) g_prev, ← Polynomial.hasseDeriv_zero]; exact hscale_coord 0 (by omega)
    · rw [jetU_le_three prev x j (by decide)]; exact hscale_coord 1 (by omega)
    · rw [jetU_le_three prev x j (by decide)]; exact hscale_coord 2 (by omega)
    · rw [jetU_le_three prev x j (by decide)]; exact hscale_coord 3 (by omega)
    · change (jetU prev x j 4).map ev4 = scaleA (Polynomial.C (algebraMap E A x) + Polynomial.X)
      rw [jetU_four]
      ext d
      rw [Polynomial.coeff_map, hscaleA_coeff, Polynomial.coeff_add, Polynomial.coeff_add, map_add,
        Polynomial.coeff_C, Polynomial.coeff_C, Polynomial.coeff_monomial, Finsupp.single_apply, Polynomial.coeff_X]
      by_cases hd0 : d = 0
      · subst hd0; simp [ev4, evalU]
      · by_cases hd1 : d = 1
        · subst hd1; simp [hev4_U]
        · rw [ite_eq_right hd0, ite_eq_right hd0, ite_eq_right (by omega), ite_eq_right (by omega)]; simp
  have hmap_eval : ∀ P : MvPolynomial (Fin 5) E,
      (MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C) (jetU prev x j) P).map ev4 =
        scaleA (evalJetPolyAt P x g_prev) := fun P => by
    rw [evalJetPolyAt]
    induction P using MvPolynomial.induction_on with
    | C c => simp [ev4, evalU, scaleA]
    | add a b ha hb => rw [map_add, Polynomial.map_add, map_add, map_add, ha, hb]
    | mul_X a i ha => rw [map_mul, MvPolynomial.eval₂Hom_X', Polynomial.map_mul, map_mul, map_mul, MvPolynomial.eval₂Hom_X', ha, hscale_jet i]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj4
  let errU : Poly4U E :=
    (MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C) (jetU prev x (n + 4)) R0_E).coeff (n + 1)
  have herr_eq : ev4 errU = (sA ^ 2) ^ (n + 1) * (evalJetPolyAt R0_E x g_prev).coeff (n + 1) := by
    have h1 := congrArg (fun P : Polynomial A => P.coeff (n + 1)) (hmap_eval R0_E)
    rw [Polynomial.coeff_map, hscaleA_coeff] at h1
    exact h1
  have hdvdU2 : MvPolynomial.X 3 ^ 2 ∣ errU := (eval2_jetU_hasU2At R0_E prev x (by omega)).2
  have hmulU2 : ev4 (divU2 errU) * sA ^ 2 = (sA ^ 2) ^ (n + 1) * (evalJetPolyAt R0_E x g_prev).coeff (n + 1) := by
    have h1 := congrArg ev4 (mul_U2_divU2_of_dvd hdvdU2)
    rw [map_mul, map_pow, hev4_U, herr_eq, mul_comm] at h1
    exact h1
  have hchoose_ne : (((n + 4).choose 3 : ℕ) : E) ≠ 0 := by
    intro h0
    have hdvd := (CharP.cast_eq_zero_iff E p7000 ((n + 4).choose 3)).mp h0
    have hfac : (n + 4).choose 3 ∣ (n + 4).factorial := by
      refine ⟨(3 : ℕ).factorial * ((n + 4) - 3).factorial, ?_⟩
      have := Nat.choose_mul_factorial_mul_factorial (show 3 ≤ n + 4 by omega)
      linarith
    have hle := p7000_prime_ord.dvd_factorial.mp (hdvd.trans hfac)
    omega
  have hHU_eq : HU R0_E x c0 (n + 4) = MvPolynomial.C (-(((n + 4).choose 3 : ℕ) : E)⁻¹) * divU2 errU := by
    rw [HU]; rfl
  have hcA_val : cA (n + 4) = algebraMap E A (-(((n + 4).choose 3 : ℕ) : E)⁻¹) * ev4 (divU2 errU) * sInv ^ (2 * (n + 4) - 7) := by
    dsimp only [cA, reconCoeff]
    rw [ite_eq_right (by omega), Hlocal, hHU_eq, map_mul, evalU, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]
    rfl
  rw [show n + 4 - 3 = n + 1 by omega, hcA_val]
  have hcancel_ch : (((n + 4).choose 3 : ℕ) : A) * algebraMap E A (-(((n + 4).choose 3 : ℕ) : E)⁻¹) = -1 := by
    rw [← map_natCast (algebraMap E A), ← map_mul, mul_neg, mul_inv_cancel₀ hchoose_ne, map_neg, map_one]
  have hdiv_val : ev4 (divU2 errU) * sInv ^ (2 * (n + 4) - 7) * sA = (evalJetPolyAt R0_E x g_prev).coeff (n + 1) := by
    have h1 : (ev4 (divU2 errU) * sA ^ 2) * (sInv ^ (2 * n + 3) * sA) =
        ((sA ^ 2) ^ (n + 1) * (evalJetPolyAt R0_E x g_prev).coeff (n + 1)) * (sInv ^ (2 * n + 3) * sA) :=
      congrArg (· * (sInv ^ (2 * n + 3) * sA)) hmulU2
    have hL : (ev4 (divU2 errU) * sA ^ 2) * (sInv ^ (2 * n + 3) * sA) =
        ev4 (divU2 errU) * sInv ^ (2 * (n + 4) - 7) * sA := by
      rw [show 2 * (n + 4) - 7 = 2 * n + 1 by omega, show 2 * n + 3 = 2 + (2 * n + 1) by omega, pow_add]
      calc ev4 (divU2 errU) * sA ^ 2 * (sInv ^ 2 * sInv ^ (2 * n + 1) * sA)
          = ev4 (divU2 errU) * ((sA * sInv) ^ 2) * sInv ^ (2 * n + 1) * sA := by rw [mul_pow]; ring
        _ = _ := by rw [hsInv, one_pow, mul_one]
    have hR : ((sA ^ 2) ^ (n + 1) * (evalJetPolyAt R0_E x g_prev).coeff (n + 1)) * (sInv ^ (2 * n + 3) * sA) =
        (evalJetPolyAt R0_E x g_prev).coeff (n + 1) := by
      have h2 : (sA ^ 2) ^ (n + 1) * sA = sA ^ (2 * n + 3) := by rw [← pow_mul, ← pow_succ]; congr 1
      calc (sA ^ 2) ^ (n + 1) * (evalJetPolyAt R0_E x g_prev).coeff (n + 1) * (sInv ^ (2 * n + 3) * sA)
          = ((sA ^ 2) ^ (n + 1) * sA) * sInv ^ (2 * n + 3) * (evalJetPolyAt R0_E x g_prev).coeff (n + 1) := by ring
        _ = (sA * sInv) ^ (2 * n + 3) * (evalJetPolyAt R0_E x g_prev).coeff (n + 1) := by rw [h2, mul_pow]
        _ = _ := by rw [hsInv, one_pow, one_mul]
    rw [hL, hR] at h1; exact h1
  calc (evalJetPolyAt R0_E x g_prev).coeff (n + 1) +
        (((n + 4).choose 3 : ℕ) : A) *
          (algebraMap E A (-(((n + 4).choose 3 : ℕ) : E)⁻¹) * ev4 (divU2 errU) * sInv ^ (2 * (n + 4) - 7)) * sA
      = (evalJetPolyAt R0_E x g_prev).coeff (n + 1) +
        ((((n + 4).choose 3 : ℕ) : A) * algebraMap E A (-(((n + 4).choose 3 : ℕ) : E)⁻¹)) *
          (ev4 (divU2 errU) * sInv ^ (2 * (n + 4) - 7) * sA) := by ring
    _ = 0 := by rw [hcancel_ch, hdiv_val]; ring

/-- **Corollary 2A (Solution Uniqueness):** Any polynomial `g : Polynomial E` with `g.coeff 0 = c0`,
`evalJetPolyAt R0_E x g = 0`, and `sepLocal R0_E x c0 ≠ 0` at `(g.coeff 1, g.coeff 2, g.coeff 3)`
agrees with `reconCoeff` for ALL `j < p7000`. -/
lemma coeff_eq_reconCoeff {E : Type*} [Field E] [CharP E p7000]
    (R0_E : MvPolynomial (Fin 5) E) (x c0 : E) (g : Polynomial E)
    (hg0 : g.coeff 0 = c0) (hvan : evalJetPolyAt R0_E x g = 0)
    (hsep : MvPolynomial.eval ![g.coeff 1, g.coeff 2, g.coeff 3] (sepLocal R0_E x c0) ≠ 0) :
    ∀ j < p7000, g.coeff j =
      reconCoeff R0_E x c0 ![g.coeff 1, g.coeff 2, g.coeff 3]
        (MvPolynomial.eval ![g.coeff 1, g.coeff 2, g.coeff 3] (sepLocal R0_E x c0))⁻¹ j := by
  set q : Fin 3 → E := ![g.coeff 1, g.coeff 2, g.coeff 3]
  set sE : E := MvPolynomial.eval q (sepLocal R0_E x c0)
  have hsInv : MvPolynomial.eval₂ (algebraMap E E) q (sepLocal R0_E x c0) * sE⁻¹ = 1 := by
    change sE * sE⁻¹ = 1; exact mul_inv_cancel₀ hsep
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hjp
    match j with
    | 0 => simpa [reconCoeff, Hlocal, HU, evalU] using hg0
    | 1 => simp [reconCoeff, Hlocal, HU, evalU, q]
    | 2 => simp [reconCoeff, Hlocal, HU, evalU, q]
    | 3 => simp [reconCoeff, Hlocal, HU, evalU, q]
    | n + 4 =>
      let cE := reconCoeff R0_E x c0 q sE⁻¹
      let g_prev : Polynomial E := ∑ l ∈ Finset.range (n + 4), Polynomial.monomial l (cE l)
      have hprev_eq : ∀ l ≤ n + 3, g.coeff l = g_prev.coeff l := fun l hl => by
        dsimp only [g_prev]; rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single l]
        · simp [cE]; exact ih l (by omega) (by omega)
        · intro m _ hml; simp [Polynomial.coeff_monomial, hml]
        · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
      have hg_prev0 : g_prev.coeff 0 = c0 := by rw [← hprev_eq 0 (by omega)]; exact hg0
      have hgpt : (![g_prev.coeff 1, g_prev.coeff 2, g_prev.coeff 3] : Fin 3 → E) = q := by
        funext i; fin_cases i
        · simp [← hprev_eq 1 (by omega), q]
        · simp [← hprev_eq 2 (by omega), q]
        · simp [← hprev_eq 3 (by omega), q]
      have h1 : (evalJetPolyAt R0_E x (g_prev + Polynomial.monomial (n + 4) (g.coeff (n + 4)))).coeff (n + 1) = 0 := by
        have hagree : ∀ l ≤ (n + 1) + 3, (g_prev + Polynomial.monomial (n + 4) (g.coeff (n + 4))).coeff l = g.coeff l := fun l hl => by
          rw [Polynomial.coeff_add, Polynomial.coeff_monomial, Finsupp.single_apply]
          by_cases hln : l = n + 4
          · subst hln; rw [ite_eq_left rfl]
            have h0 : g_prev.coeff (n + 4) = 0 := by
              dsimp only [g_prev]; rw [Polynomial.finsetSum_coeff]
              exact Finset.sum_eq_zero fun m hm => by simp [Polynomial.coeff_monomial, show m ≠ n + 4 by have := Finset.mem_range.mp hm; omega]
            rw [h0, zero_add]
          · rw [ite_eq_right (Ne.symm hln), add_zero]; exact (hprev_eq l (by omega)).symm
        rw [coeff_evalJetPolyAt_eq_of_coeff_eq R0_E x hagree (n + 1) le_rfl, hvan, Polynomial.coeff_zero]
      have h2 : (evalJetPolyAt R0_E x (g_prev + Polynomial.monomial (n + 4) (cE (n + 4)))).coeff (n + 1) = 0 := by
        rw [← Finset.sum_range_succ]
        exact coeff_evalJetPolyAt_recon_eq_zero R0_E x c0 q hsInv (by omega) hjp
      rw [show n + 1 = (n + 4) - 3 by omega] at h1 h2
      rw [coeff_evalJetPolyAt_add_monomial R0_E x c0 g_prev hg_prev0 (j := n + 4) (by omega)] at h1 h2
      rw [hgpt] at h1 h2
      have hdiff : (((n + 4).choose 3 : ℕ) : E) * (g.coeff (n + 4) - cE (n + 4)) * sE = 0 := by
        have h1' : (evalJetPolyAt R0_E x g_prev).coeff (n + 4 - 3) + (((n + 4).choose 3 : ℕ) : E) * g.coeff (n + 4) * sE = 0 := h1
        have h2' : (evalJetPolyAt R0_E x g_prev).coeff (n + 4 - 3) + (((n + 4).choose 3 : ℕ) : E) * cE (n + 4) * sE = 0 := h2
        linear_combination h1' - h2'
      have hch_ne : (((n + 4).choose 3 : ℕ) : E) ≠ 0 := by
        intro h0
        have hdvd := (CharP.cast_eq_zero_iff E p7000 ((n + 4).choose 3)).mp h0
        have hfac : (n + 4).choose 3 ∣ (n + 4).factorial := by
          refine ⟨(3 : ℕ).factorial * ((n + 4) - 3).factorial, ?_⟩
          have := Nat.choose_mul_factorial_mul_factorial (show 3 ≤ n + 4 by omega); linarith
        have := p7000_prime_ord.dvd_factorial.mp (hdvd.trans hfac); omega
      exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hsep)).resolve_left hch_ne)

/-- Local test ideal `I_x = ⟨R_0⟩ ⊔ span { H_j | k + 1 <= j <= M_lim }` in `Poly3F E`. -/
def localTestIdeal {E : Type*} [Field E] (R0_E : MvPolynomial (Fin 5) E) (x c0 : E) (k M_lim : ℕ) :
    Ideal (Poly3F E) :=
  Ideal.span (insert (R0_local R0_E x c0) ((fun j => Hlocal R0_E x c0 j) '' {j : ℕ | k + 1 ≤ j ∧ j ≤ M_lim}))

/-- **Corollary 2B (Universal Polynomial Reconstruction):** If `Q : Ideal (Poly3F E)` contains
`localTestIdeal R0_E x c0 k M_lim` and `sInv` inverts `sepLocal` in an `E`-algebra `A` vanishing on `Q`,
then `g_Q := ∑_{l=0}^k reconCoeff l * t^l` satisfies `evalJetPolyAt R0_E x g_Q = 0` identically in `A[t]`! -/
lemma evalJetPolyAt_recon_eq_zero_of_ideal {E A : Type*} [Field E] [CharP E p7000] [CommRing A] [Algebra E A]
    (R0_E : MvPolynomial (Fin 5) E) (x c0 : E) {k M_lim : ℕ}
    (hk3 : 3 ≤ k) (hMp : M_lim < p7000) (hM3 : 3 ≤ M_lim)
    (hwt : ∀ m ∈ R0_E.support, m 4 + k * m 0 + (k - 1) * m 1 + (k - 2) * m 2 + (k - 3) * m 3 ≤ M_lim - 3)
    (q : Fin 3 → A) {sInv : A}
    (hsInv : MvPolynomial.eval₂ (algebraMap E A) q (sepLocal R0_E x c0) * sInv = 1)
    (hvanQ : ∀ f ∈ localTestIdeal R0_E x c0 k M_lim, MvPolynomial.eval₂ (algebraMap E A) q f = 0) :
    let g_Q : Polynomial A := ∑ l ∈ Finset.range (k + 1), Polynomial.monomial l (reconCoeff R0_E x c0 q sInv l)
    evalJetPolyAt R0_E x g_Q = 0 := by
  intro g_Q
  let cA := reconCoeff R0_E x c0 q sInv
  have hgQ_coeff : ∀ l : ℕ, g_Q.coeff l = if l ≤ k then cA l else 0 := fun l => by
    dsimp only [g_Q]; rw [Polynomial.finsetSum_coeff]
    by_cases hlk : l ≤ k
    · rw [ite_eq_left hlk, Finset.sum_eq_single l]
      · simp [cA]
      · intro m _ hml; simp [Polynomial.coeff_monomial, hml]
      · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
    · rw [ite_eq_right hlk]
      refine Finset.sum_eq_zero fun m hm => ?_
      have hmk := Finset.mem_range.mp hm
      simp [Polynomial.coeff_monomial, show m ≠ l by omega]
  have hcA_hi : ∀ l, k + 1 ≤ l → l ≤ M_lim → cA l = 0 := fun l hl1 hlM => by
    dsimp only [cA, reconCoeff]; rw [ite_eq_right (by omega)]
    have hmem : Hlocal R0_E x c0 l ∈ localTestIdeal R0_E x c0 k M_lim :=
      Ideal.subset_span (Set.mem_insert_of_mem _ ⟨l, ⟨hl1, hlM⟩, rfl⟩)
    rw [hvanQ _ hmem, zero_mul]
  have hlo : ∀ r ≤ M_lim - 3, (evalJetPolyAt R0_E x g_Q).coeff r = 0 := fun r hr => by
    cases r with
    | zero =>
      have hg0 : g_Q.coeff 0 = algebraMap E A c0 := by
        rw [hgQ_coeff, ite_eq_left (by omega)]; simp [cA, reconCoeff, Hlocal, HU, evalU]
      rw [coeff_evalJetPolyAt_zero R0_E g_Q hg0]
      have hgpt : (![g_Q.coeff 1, g_Q.coeff 2, g_Q.coeff 3] : Fin 3 → A) = q := by
        funext i; fin_cases i
        · simp [hgQ_coeff, show 1 ≤ k by omega, cA, reconCoeff, Hlocal, HU, evalU]
        · simp [hgQ_coeff, show 2 ≤ k by omega, cA, reconCoeff, Hlocal, HU, evalU]
        · simp [hgQ_coeff, show 3 ≤ k by omega, cA, reconCoeff, Hlocal, HU, evalU]
      rw [hgpt]
      exact hvanQ _ (Ideal.subset_span (Set.mem_insert _ _))
    | succ r' =>
      let j := r' + 4
      let g_j : Polynomial A := ∑ l ∈ Finset.range (j + 1), Polynomial.monomial l (cA l)
      have hagree : ∀ l ≤ (r' + 1) + 3, g_Q.coeff l = g_j.coeff l := fun l hl => by
        rw [hgQ_coeff]
        have hgj : g_j.coeff l = cA l := by
          dsimp only [g_j]; rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single l]
          · simp
          · intro m _ hml; simp [Polynomial.coeff_monomial, hml]
          · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
        rw [hgj]
        split_ifs with hlk
        · rfl
        · exact (hcA_hi l (by omega) (by omega)).symm
      rw [coeff_evalJetPolyAt_eq_of_coeff_eq R0_E x hagree (r' + 1) le_rfl]
      exact coeff_evalJetPolyAt_recon_eq_zero R0_E x c0 q hsInv (j := j) (by omega) (by omega)
  have hdeg_gQ : g_Q.natDegree ≤ k :=
    (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun l hl =>
      (Polynomial.natDegree_monomial_le _).trans (by have := Finset.mem_range.mp hl; omega))
  have hdeg_hasse : ∀ i : ℕ, (Polynomial.hasseDeriv i g_Q).natDegree ≤ k - i := fun i => by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  have hhi : ∀ r, M_lim - 3 < r → (evalJetPolyAt R0_E x g_Q).coeff r = 0 := fun r hr => by
    rw [evalJetPolyAt, ← R0_E.support_sum_monomial_coeff, map_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [MvPolynomial.monomial_eq, map_mul,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      Fin.prod_univ_five, MvPolynomial.eval₂Hom_C]
    simp only [map_mul, map_pow, MvPolynomial.eval₂Hom_X', RingHom.comp_apply]
    refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    have h0 : (g_Q ^ m 0).natDegree ≤ m 0 * k := Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ hdeg_gQ)
    have h1 : (Polynomial.hasseDeriv 1 g_Q ^ m 1).natDegree ≤ m 1 * (k - 1) :=
      Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hdeg_hasse 1))
    have h2 : (Polynomial.hasseDeriv 2 g_Q ^ m 2).natDegree ≤ m 2 * (k - 2) :=
      Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hdeg_hasse 2))
    have h3 : (Polynomial.hasseDeriv 3 g_Q ^ m 3).natDegree ≤ m 3 * (k - 3) :=
      Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hdeg_hasse 3))
    have h4 : ((Polynomial.C (algebraMap E A x) + Polynomial.X) ^ m 4).natDegree ≤ m 4 :=
      Polynomial.natDegree_pow_le.trans (by
        have hd : (Polynomial.C (algebraMap E A x) + Polynomial.X).natDegree ≤ 1 :=
          (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
        simpa using Nat.mul_le_mul_left (m 4) hd)
    refine (Polynomial.natDegree_C_mul_le _ _).trans_lt ?_
    have hm1 := Polynomial.natDegree_mul_le (p := g_Q ^ m 0 * Polynomial.hasseDeriv 1 g_Q ^ m 1 *
      Polynomial.hasseDeriv 2 g_Q ^ m 2 * Polynomial.hasseDeriv 3 g_Q ^ m 3)
      (q := (Polynomial.C (algebraMap E A x) + Polynomial.X) ^ m 4)
    have hm2 := Polynomial.natDegree_mul_le (p := g_Q ^ m 0 * Polynomial.hasseDeriv 1 g_Q ^ m 1 *
      Polynomial.hasseDeriv 2 g_Q ^ m 2) (q := Polynomial.hasseDeriv 3 g_Q ^ m 3)
    have hm3 := Polynomial.natDegree_mul_le (p := g_Q ^ m 0 * Polynomial.hasseDeriv 1 g_Q ^ m 1)
      (q := Polynomial.hasseDeriv 2 g_Q ^ m 2)
    have hm4 := Polynomial.natDegree_mul_le (p := g_Q ^ m 0) (q := Polynomial.hasseDeriv 1 g_Q ^ m 1)
    have hwm := hwt m hm
    have hcomm : m 0 * k + m 1 * (k - 1) + m 2 * (k - 2) + m 3 * (k - 3) + m 4 =
        m 4 + k * m 0 + (k - 1) * m 1 + (k - 2) * m 2 + (k - 3) * m 3 := by ring
    change (g_Q ^ m 0 * Polynomial.hasseDeriv 1 g_Q ^ m 1 * Polynomial.hasseDeriv 2 g_Q ^ m 2 *
      Polynomial.hasseDeriv 3 g_Q ^ m 3 * (Polynomial.C (algebraMap E A x) + Polynomial.X) ^ m 4).natDegree < r
    omega
  ext r
  rw [Polynomial.coeff_zero]
  by_cases hle : r ≤ M_lim - 3
  · exact hlo r hle
  · exact hhi r (by omega)

/-! ### Section 3: Elementary Ring-Theoretic Isolation Transfer (`Poly5s -> Poly3F E`) -/

/-- Generic terminal ideal `⟨R, num3 R (k - 2), num3 R (k - 1), num3 R k, X 4⟩` in `Poly5s`. -/
def terminalIdeal5 (R : Poly5s) (k : ℕ) : Ideal Poly5s :=
  Ideal.span {R, num3 R (k - 2), num3 R (k - 1), num3 R k, MvPolynomial.X 4}

/-- Maximal ideal of a `BaseField`-point in `Poly5s`. -/
def pointKer5 (pt : Fin 5 → BaseField) : Ideal Poly5s :=
  RingHom.ker (MvPolynomial.eval pt)

/-- Generic isolation predicate: `pointKer5 pt` is a minimal prime of `terminalIdeal5 R k`. -/
def IsGenericIsolated5 (R : Poly5s) (k : ℕ) (pt : Fin 5 → BaseField) : Prop :=
  (terminalIdeal5 R k).IsMinimalPrime (pointKer5 pt)

/-- Canonical field embedding `BaseField = Frac(L[T]) ->+* Frac(K0[T])` for any field `K0` over `L`. -/
private def embedBaseToFracPoly {K0 : Type*} [Field K0] [Algebra L K0] :
    BaseField →+* FractionRing (Polynomial K0) :=
  IsLocalization.lift (M := nonZeroDivisors (Polynomial L))
    (g := (algebraMap (Polynomial K0) (FractionRing (Polynomial K0))).comp (Polynomial.mapRingHom (algebraMap L K0)))
    (fun b => by
      have hb_ne : b.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
      have hmap_ne : b.1.map (algebraMap L K0) ≠ 0 := fun h0 =>
        hb_ne (Polynomial.map_injective _ (RingHom.injective (algebraMap L K0)) (by rw [Polynomial.map_zero]; exact h0))
      exact isUnit_iff_ne_zero.mpr
        ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial K0) (FractionRing (Polynomial K0)))).mpr hmap_ne))

/-- Polynomial derivative `d/dT` lifted to `FractionRing (Polynomial K0)`. -/
private def dT_frac {K0 : Type*} [Field K0] (x : FractionRing (Polynomial K0)) : FractionRing (Polynomial K0) :=
  Localization.liftOn x
    (fun (a : Polynomial K0) (b : nonZeroDivisors (Polynomial K0)) =>
      (algebraMap (Polynomial K0) (FractionRing (Polynomial K0)) b.1 *
        algebraMap (Polynomial K0) (FractionRing (Polynomial K0)) a.derivative -
       algebraMap (Polynomial K0) (FractionRing (Polynomial K0)) a *
        algebraMap (Polynomial K0) (FractionRing (Polynomial K0)) b.1.derivative) *
      (algebraMap (Polynomial K0) (FractionRing (Polynomial K0)) b.1 *
        algebraMap (Polynomial K0) (FractionRing (Polynomial K0)) b.1)⁻¹)
    (fun {a1 a2 b1 b2} heq => by
      rw [Localization.r_iff_exists] at heq
      obtain ⟨c, hc⟩ := heq
      have hc_ne : c.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp c.2
      have hcross : b2.1 * a1 = b1.1 * a2 := mul_left_cancel₀ hc_ne (by linear_combination hc)
      have hb1 : algebraMap (Polynomial K0) (FractionRing (Polynomial K0)) b1.1 ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp b1.2)
      have hb2 : algebraMap (Polynomial K0) (FractionRing (Polynomial K0)) b2.1 ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp b2.2)
      have hder := congrArg (fun p : Polynomial K0 => algebraMap (Polynomial K0) (FractionRing (Polynomial K0)) p.derivative) hcross
      simp only [Polynomial.derivative_mul, map_add, map_mul] at hder
      have hcrossF : algebraMap (Polynomial K0) (FractionRing (Polynomial K0)) b2.1 *
            algebraMap (Polynomial K0) (FractionRing (Polynomial K0)) a1 =
          algebraMap (Polynomial K0) (FractionRing (Polynomial K0)) b1.1 *
            algebraMap (Polynomial K0) (FractionRing (Polynomial K0)) a2 := by
        rw [← map_mul, ← map_mul, hcross]
      field_simp [hb1, hb2]
      linear_combination
        algebraMap (Polynomial K0) (FractionRing (Polynomial K0)) b1.1 *
          algebraMap (Polynomial K0) (FractionRing (Polynomial K0)) b2.1 * hder +
        (-algebraMap (Polynomial K0) (FractionRing (Polynomial K0)) b2.1.derivative *
            algebraMap (Polynomial K0) (FractionRing (Polynomial K0)) b1.1 -
          algebraMap (Polynomial K0) (FractionRing (Polynomial K0)) b1.1.derivative *
            algebraMap (Polynomial K0) (FractionRing (Polynomial K0)) b2.1) * hcrossF)

private lemma dT_frac_algebraMap {K0 : Type*} [Field K0] (p : Polynomial K0) :
    dT_frac (algebraMap (Polynomial K0) (FractionRing (Polynomial K0)) p) =
      algebraMap (Polynomial K0) (FractionRing (Polynomial K0)) p.derivative := by
  have hmk : algebraMap (Polynomial K0) (FractionRing (Polynomial K0)) p = Localization.mk p 1 :=
    (Localization.mk_one_eq_algebraMap p).symm
  rw [hmk, dT_frac, Localization.liftOn_mk]; simp

private lemma dT_frac_add {K0 : Type*} [Field K0] (x y : FractionRing (Polynomial K0)) :
    dT_frac (x + y) = dT_frac x + dT_frac y := by
  refine Localization.induction_on₂ x y fun ⟨a1, b1⟩ ⟨a2, b2⟩ => ?_
  rw [Localization.add_mk, dT_frac, dT_frac, dT_frac, Localization.liftOn_mk, Localization.liftOn_mk,
    Localization.liftOn_mk]
  have hb1 : algebraMap (Polynomial K0) (FractionRing (Polynomial K0)) b1.1 ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp b1.2)
  have hb2 : algebraMap (Polynomial K0) (FractionRing (Polynomial K0)) b2.1 ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp b2.2)
  simp only [Submonoid.coe_mul, Polynomial.derivative_mul, map_add, map_mul]
  field_simp [hb1, hb2]; ring

private lemma dT_frac_mul {K0 : Type*} [Field K0] (x y : FractionRing (Polynomial K0)) :
    dT_frac (x * y) = x * dT_frac y + y * dT_frac x := by
  refine Localization.induction_on₂ x y fun ⟨a1, b1⟩ ⟨a2, b2⟩ => ?_
  rw [Localization.mk_mul, dT_frac, dT_frac, dT_frac, Localization.liftOn_mk, Localization.liftOn_mk,
    Localization.liftOn_mk]
  have hb1 : algebraMap (Polynomial K0) (FractionRing (Polynomial K0)) b1.1 ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp b1.2)
  have hb2 : algebraMap (Polynomial K0) (FractionRing (Polynomial K0)) b2.1 ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp b2.2)
  have hmk : ∀ (a : Polynomial K0) (b : nonZeroDivisors (Polynomial K0)),
      Localization.mk a b = algebraMap (Polynomial K0) (FractionRing (Polynomial K0)) a *
        (algebraMap (Polynomial K0) (FractionRing (Polynomial K0)) b.1)⁻¹ := fun a b => by
    have hb : algebraMap (Polynomial K0) (FractionRing (Polynomial K0)) b.1 ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp b.2)
    rw [Localization.mk_eq_mk']
    apply mul_left_cancel₀ hb
    rw [IsLocalization.mk'_spec' (FractionRing (Polynomial K0)) a b, mul_comm, mul_assoc, inv_mul_cancel₀ hb, mul_one]
  rw [hmk a1 b1, hmk a2 b2]
  simp only [Submonoid.coe_mul, Polynomial.derivative_mul, map_add, map_mul]
  field_simp [hb1, hb2]; ring

private lemma dT_frac_pow {K0 : Type*} [Field K0] (x : FractionRing (Polynomial K0)) :
    ∀ n : ℕ, dT_frac (x ^ n) = (n : FractionRing (Polynomial K0)) * x ^ (n - 1) * dT_frac x
  | 0 => by rw [pow_zero, Nat.cast_zero, zero_mul, zero_mul, ← map_one (algebraMap (Polynomial K0) _), dT_frac_algebraMap, Polynomial.derivative_one, map_zero]
  | n + 1 => by
    rw [pow_succ, dT_frac_mul, dT_frac_pow x n]
    cases n with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; rw [pow_succ x m]; ring

private lemma dT_frac_embedBase {K0 : Type*} [Field K0] [Algebra L K0] (c : BaseField) :
    dT_frac (embedBaseToFracPoly (K0 := K0) c) = embedBaseToFracPoly (K0 := K0) (dX c) := by
  refine Localization.induction_on c fun ⟨a, b⟩ => ?_
  have hbL : algebraMap (Polynomial L) BaseField b.1 ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp b.2)
  have hιb : embedBaseToFracPoly (K0 := K0) (algebraMap (Polynomial L) BaseField b.1) ≠ 0 :=
    (map_ne_zero_iff _ (RingHom.injective _)).mpr hbL
  have hmk : Localization.mk a b * algebraMap (Polynomial L) BaseField b.1 = algebraMap (Polynomial L) BaseField a := by
    rw [Localization.mk_eq_mk', mul_comm]; exact IsLocalization.mk'_spec' BaseField a b
  have hι_alg : ∀ p : Polynomial L, embedBaseToFracPoly (K0 := K0) (algebraMap (Polynomial L) BaseField p) =
      algebraMap (Polynomial K0) (FractionRing (Polynomial K0)) (p.map (algebraMap L K0)) := fun p => by
    dsimp only [embedBaseToFracPoly]; rw [IsLocalization.lift_eq]; rfl
  have h1 := congrArg (fun z => dT_frac (embedBaseToFracPoly (K0 := K0) z)) hmk
  rw [map_mul, dT_frac_mul, hι_alg b.1, hι_alg a, dT_frac_algebraMap, dT_frac_algebraMap,
    Polynomial.derivative_map, Polynomial.derivative_map, ← hι_alg b.1.derivative, ← hι_alg a.derivative] at h1
  have h2 := congrArg (fun z => embedBaseToFracPoly (K0 := K0) (dX z)) hmk
  rw [dX_mul, dX_algebraMap, dX_algebraMap, map_add, map_mul, map_mul] at h2
  rw [← hι_alg b.1] at h1
  apply mul_left_cancel₀ hιb
  linear_combination h1 - h2

/-- Evaluates `num3 R m` on any polynomial `G : Polynomial K0` (`K0` field over `L`) vanishing on `R`. -/
private lemma eval_num3_over_field {K0 : Type*} [Field K0] [Algebra L K0]
    {R : Poly5s} (hR : IsZFree5 R) (G : Polynomial K0) :
    let ι : BaseField →+* FractionRing (Polynomial K0) := embedBaseToFracPoly
    let ιP : Polynomial K0 →+* FractionRing (Polynomial K0) := algebraMap (Polynomial K0) (FractionRing (Polynomial K0))
    let Ψ : Poly5s →+* FractionRing (Polynomial K0) :=
      MvPolynomial.eval₂Hom ι ![ιP G, ιP G.derivative, ιP (Polynomial.hasseDeriv 2 G), ιP (Polynomial.hasseDeriv 3 G), 0]
    Ψ R = 0 → ∀ m : ℕ, 1 ≤ m →
      Ψ (num3 R m) = Ψ (sep3 R) ^ (2 * m - 1) * ιP (Polynomial.derivative^[m + 3] G) := by
  intro ι ιP Ψ hΨR
  have h6 : (6 : K0) ≠ 0 := by
    have hL : (6 : L) ≠ 0 := by
      have h6B := six_ne_zero_baseField
      intro h0; exact h6B (by
        have := congrArg (algebraMap L BaseField) h0
        simpa only [map_ofNat, map_zero] using this)
    intro h0; exact hL ((map_eq_zero_iff (algebraMap L K0) (RingHom.injective _)).mp (by rw [map_ofNat]; exact h0))
  have h2 : (2 : K0) ≠ 0 := fun h0 => h6 (by linear_combination 3 * h0)
  have h2_hasse : (2 : Polynomial K0) * Polynomial.hasseDeriv 2 G = G.derivative.derivative := by
    have h := congrFun (Polynomial.factorial_smul_hasseDeriv (R := K0) 2) G
    simpa [Nat.factorial, nsmul_eq_mul, Function.iterate_succ_apply'] using h
  have h6_hasse : (6 : Polynomial K0) * Polynomial.hasseDeriv 3 G = G.derivative.derivative.derivative := by
    have h := congrFun (Polynomial.factorial_smul_hasseDeriv (R := K0) 3) G
    simpa [Nat.factorial, nsmul_eq_mul, Function.iterate_succ_apply'] using h
  have hd_h2 : (Polynomial.hasseDeriv 2 G).derivative = 3 * Polynomial.hasseDeriv 3 G := by
    have h1 := congrArg Polynomial.derivative h2_hasse
    rw [Polynomial.derivative_mul, Polynomial.derivative_ofNat, zero_mul, zero_add, ← h6_hasse] at h1
    have h2P : (2 : Polynomial K0) = Polynomial.C 2 := (map_ofNat Polynomial.C 2).symm
    have h6P : (6 : Polynomial K0) = Polynomial.C 2 * 3 := by rw [map_ofNat]; norm_num
    rw [h2P, h6P, mul_assoc] at h1
    exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr h2) h1
  have hd_h3 : (6 : Polynomial K0) * (Polynomial.hasseDeriv 3 G).derivative = Polynomial.derivative^[4] G := by
    have h1 := congrArg Polynomial.derivative h6_hasse
    rw [Polynomial.derivative_mul, Polynomial.derivative_ofNat, zero_mul, zero_add] at h1
    exact h1
  have hdT_Ψ : ∀ f : Poly5s, IsZFree5 f →
      dT_frac (Ψ f) = Ψ (D3 f) + Ψ (sep3 f) * ιP (Polynomial.derivative^[4] G) := by
    intro f hf
    have hp4 : MvPolynomial.pderiv 4 f = 0 := by
      ext m; rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      by_cases hm : m + Finsupp.single 4 1 ∈ f.support
      · have := hf _ hm; simp at this
      · rw [MvPolynomial.notMem_support_iff.mp hm]; simp
    have hgen : ∀ p : Poly5s, dT_frac (Ψ p) =
        Ψ (pderivX5 p) + Ψ (MvPolynomial.pderiv 0 p) * dT_frac (Ψ (MvPolynomial.X 0)) +
          Ψ (MvPolynomial.pderiv 1 p) * dT_frac (Ψ (MvPolynomial.X 1)) +
          Ψ (MvPolynomial.pderiv 2 p) * dT_frac (Ψ (MvPolynomial.X 2)) +
          Ψ (MvPolynomial.pderiv 3 p) * dT_frac (Ψ (MvPolynomial.X 3)) +
          Ψ (MvPolynomial.pderiv 4 p) * dT_frac (Ψ (MvPolynomial.X 4)) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c =>
        simp only [Ψ, MvPolynomial.eval₂Hom_C, Koala7065.GraphSurface2InA4.pderivX5_C,
          MvPolynomial.pderiv_C, map_zero, zero_mul, add_zero]
        exact dT_frac_embedBase c
      | add a b ha hb =>
        simp only [map_add, dT_frac_add, Koala7065.GraphSurface2InA4.pderivX5_add, ha, hb]; ring
      | mul_X a i ha =>
        have hpx : pderivX5 (a * MvPolynomial.X i) = pderivX5 a * MvPolynomial.X i := by
          rw [Koala7065.GraphSurface2InA4.pderivX5_mul, Koala7065.GraphSurface2InA4.pderivX5_X, mul_zero, add_zero]
        rw [map_mul, dT_frac_mul, ha, hpx, map_mul]
        simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
        fin_cases i <;> simp [MvPolynomial.pderiv_X] <;> ring
    rw [hgen f, hp4, map_zero, zero_mul, add_zero]
    have hd0 : dT_frac (Ψ (MvPolynomial.X 0)) = ιP G.derivative := by
      rw [show Ψ (MvPolynomial.X 0) = ιP G by simp [Ψ]]; exact dT_frac_algebraMap G
    have hd1 : dT_frac (Ψ (MvPolynomial.X 1)) = 2 * ιP (Polynomial.hasseDeriv 2 G) := by
      rw [show Ψ (MvPolynomial.X 1) = ιP G.derivative by simp [Ψ]]
      rw [dT_frac_algebraMap, ← h2_hasse, map_mul, map_ofNat]
    have hd2 : dT_frac (Ψ (MvPolynomial.X 2)) = 3 * ιP (Polynomial.hasseDeriv 3 G) := by
      rw [show Ψ (MvPolynomial.X 2) = ιP (Polynomial.hasseDeriv 2 G) by simp [Ψ]]
      rw [dT_frac_algebraMap, hd_h2, map_mul, map_ofNat]
    have hd3 : dT_frac (Ψ (MvPolynomial.X 3)) = ι (6 : BaseField)⁻¹ * ιP (Polynomial.derivative^[4] G) := by
      rw [show Ψ (MvPolynomial.X 3) = ιP (Polynomial.hasseDeriv 3 G) by simp [Ψ]]
      rw [dT_frac_algebraMap]
      have h6F : (6 : FractionRing (Polynomial K0)) ≠ 0 := by
        intro h0; exact h6 (Polynomial.C_eq_zero.mp ((map_eq_zero_iff ιP (IsFractionRing.injective _ _)).mp
          (by rw [map_ofNat, map_ofNat]; exact h0)))
      have h6inv : ι (6 : BaseField)⁻¹ * (6 : FractionRing (Polynomial K0)) = 1 := by
        rw [← map_ofNat ι 6, ← map_mul, inv_mul_cancel₀ six_ne_zero_baseField, map_one]
      have hmul := congrArg ιP hd_h3
      rw [map_mul, map_ofNat] at hmul
      calc ιP (Polynomial.hasseDeriv 3 G).derivative
          = (ι (6 : BaseField)⁻¹ * 6) * ιP (Polynomial.hasseDeriv 3 G).derivative := by rw [h6inv, one_mul]
        _ = ι (6 : BaseField)⁻¹ * (6 * ιP (Polynomial.hasseDeriv 3 G).derivative) := by ring
        _ = ι (6 : BaseField)⁻¹ * ιP (Polynomial.derivative^[4] G) := by rw [hmul]
    rw [hd0, hd1, hd2, hd3]
    simp only [D3, sep3, map_add, map_mul, map_ofNat, Ψ, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hB3 : Ψ (B3 R) = Ψ (sep3 R) * ιP (Polynomial.derivative^[4] G) := by
    have h0 := hdT_Ψ R hR
    rw [hΨR, ← map_zero ιP, dT_frac_algebraMap, Polynomial.derivative_zero, map_zero] at h0
    rw [B3, map_neg]; linear_combination h0
  have hflow : ∀ f : Poly5s, IsZFree5 f → Ψ (flow3 R f) = Ψ (sep3 R) * dT_frac (Ψ f) := fun f hf => by
    rw [flow3, map_sub, map_mul, map_mul, hdT_Ψ f hf]
    have hD3R : Ψ (D3 R) = -(Ψ (sep3 R) * ιP (Polynomial.derivative^[4] G)) := by
      have := hB3; rw [B3, map_neg] at this; linear_combination -this
    rw [hD3R]; ring
  intro m hm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm; induction n with
  | zero => simpa [num3] using hB3
  | succ n ih =>
    rw [show n + 1 + 1 = n + 2 by omega, num3, map_sub, map_mul, map_mul, map_mul,
      hflow _ (isZFree5_num3 hR (n + 1)), hflow _ (isZFree5_sep3 hR), ih, dT_frac_mul,
      dT_frac_pow, dT_frac_algebraMap,
      show (Polynomial.derivative^[n + 1 + 3] G).derivative = Polynomial.derivative^[n + 2 + 3] G from
        (Function.iterate_succ_apply' Polynomial.derivative (n + 4) G).symm]
    have hC : Ψ (MvPolynomial.C ((2 * (n + 1) - 1 : ℕ) : BaseField)) = ((2 * (n + 1) - 1 : ℕ) : FractionRing (Polynomial K0)) := by
      dsimp only [Ψ]; rw [MvPolynomial.eval₂Hom_C, map_natCast]
    rw [hC, show 2 * (n + 1) - 1 - 1 = 2 * n by omega, show 2 * (n + 1) - 1 = 2 * n + 1 by omega,
      show 2 * (n + 2) - 1 = 2 * n + 3 by omega, show n + 1 + 3 = n + 4 by omega, show n + 2 + 3 = n + 5 by omega]
    rw [pow_succ _ (2 * n), show Ψ (sep3 R) ^ (2 * n + 3) = Ψ (sep3 R) ^ 2 * (Ψ (sep3 R) ^ (2 * n) * Ψ (sep3 R)) by ring]
    ring

/-- Shared helper: lifting `eval (polyJetPoint5 g) (C cR * embedL5 R0) = 0` (`cR ≠ 0`) to
shifted local vanishing `evalJetPolyAt (map ιE R0) (ιE x) ((g.map ιE).comp (C (ιE x) + X)) = 0`. -/
private lemma evalJetPolyAt_shift_eq_zero_of_onR {E : Type*} [Field E] (ιE : L →+* E)
    {R0 : MvPolynomial (Fin 5) L} {cR : BaseField} (hcR : cR ≠ 0) {g : Polynomial L} (x : L)
    (honR : MvPolynomial.eval (polyJetPoint5 g) (MvPolynomial.C cR * embedL5 R0) = 0) :
    evalJetPolyAt (MvPolynomial.map ιE R0) (ιE x)
      ((g.map ιE).comp (Polynomial.C (ιE x) + Polynomial.X)) = 0 := by
  have honR0_poly : MvPolynomial.eval₂ Polynomial.C
      ![g, g.derivative, Polynomial.hasseDeriv 2 g, Polynomial.hasseDeriv 3 g, Polynomial.X] R0 = 0 := by
    have hemb0 : MvPolynomial.eval (polyJetPoint5 g) (embedL5 R0) = 0 :=
      (mul_eq_zero.mp (by simpa only [map_mul, MvPolynomial.eval_C] using honR)).resolve_left hcR
    have heq : ∀ P : MvPolynomial (Fin 5) L, MvPolynomial.eval (polyJetPoint5 g) (embedL5 P) =
        algebraMap (Polynomial L) BaseField
          (MvPolynomial.eval₂ Polynomial.C
            ![g, g.derivative, Polynomial.hasseDeriv 2 g, Polynomial.hasseDeriv 3 g, Polynomial.X] P) := fun P => by
      induction P using MvPolynomial.induction_on with
      | C a => simp [embedL5]; rfl
      | add a b ha hb => rw [map_add, map_add, MvPolynomial.eval₂_add, map_add, ha, hb]
      | mul_X a i ha =>
        rw [map_mul, map_mul, MvPolynomial.eval₂_mul, map_mul, ha]; congr 1
        fin_cases i <;> simp [embedL5, polyJetPoint5, Koala6971.Order2.hasse2, Koala7065.QuadJetBase.hasse3]
    rw [heq R0] at hemb0
    exact (map_eq_zero_iff _ (IsFractionRing.injective (Polynomial L) BaseField)).mp hemb0
  have hcomp_hasse : ∀ l : ℕ, Polynomial.hasseDeriv l ((g.map ιE).comp (Polynomial.C (ιE x) + Polynomial.X)) =
      ((Polynomial.hasseDeriv l g).map ιE).comp (Polynomial.C (ιE x) + Polynomial.X) := fun l => by
    rw [add_comm (Polynomial.C (ιE x)) Polynomial.X,
      show (g.map ιE).comp (Polynomial.X + Polynomial.C (ιE x)) = Polynomial.taylor (ιE x) (g.map ιE) from rfl,
      Polynomial.hasseDeriv_taylor, Polynomial.hasseDeriv_map]
    rfl
  have heq_comp : ∀ P : MvPolynomial (Fin 5) L, evalJetPolyAt (MvPolynomial.map ιE P) (ιE x)
      ((g.map ιE).comp (Polynomial.C (ιE x) + Polynomial.X)) =
      ((MvPolynomial.eval₂ Polynomial.C
        ![g, g.derivative, Polynomial.hasseDeriv 2 g, Polynomial.hasseDeriv 3 g, Polynomial.X] P).map ιE).comp
        (Polynomial.C (ιE x) + Polynomial.X) := fun P => by
    dsimp only [evalJetPolyAt]
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => rw [map_add, map_add, MvPolynomial.eval₂_add, Polynomial.map_add, Polynomial.add_comp, ha, hb]
    | mul_X a i ha =>
      rw [map_mul, map_mul, MvPolynomial.eval₂_mul, Polynomial.map_mul, Polynomial.mul_comp, ha]; congr 1
      fin_cases i
      · simp
      · rw [MvPolynomial.map_X, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂_X]
        simpa [Polynomial.hasseDeriv_one] using hcomp_hasse 1
      · rw [MvPolynomial.map_X, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂_X]
        simpa using hcomp_hasse 2
      · rw [MvPolynomial.map_X, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂_X]
        simpa using hcomp_hasse 3
      · simp
  rw [heq_comp R0, honR0_poly, Polynomial.map_zero, Polynomial.zero_comp]

/-- Shared helper: relating `sepLocal` evaluation at `q_g` to `ιE (eval jet (pderiv 3 R0))`. -/
private lemma eval_sepLocal_eq_map_pderiv3 {E : Type*} [Field E] (ιE : L →+* E)
    (R0 : MvPolynomial (Fin 5) L) (g : Polynomial L) {x c0 : L} (hgx : g.eval x = c0) :
    MvPolynomial.eval
      ![ιE (g.derivative.eval x), ιE ((Polynomial.hasseDeriv 2 g).eval x), ιE ((Polynomial.hasseDeriv 3 g).eval x)]
      (sepLocal (MvPolynomial.map ιE R0) (ιE x) (ιE c0)) =
    ιE (MvPolynomial.eval ![g.eval x, g.derivative.eval x, (Polynomial.hasseDeriv 2 g).eval x,
      (Polynomial.hasseDeriv 3 g).eval x, x] (MvPolynomial.pderiv 3 R0)) := by
  rw [sepLocal_eq_aeval_pderiv3, MvPolynomial.pderiv_map]
  generalize MvPolynomial.pderiv 3 R0 = P
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, map_add, ha, hb]
  | mul_X a r ha =>
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, ha]; congr 1
    fin_cases r <;> simp [hgx]

/-- Opaque-field pullback helper: if `G_AS ∈ AS[T]` (`deg <= k`) vanishes on `R0`, maps to `g.map ιE`
under `evAS`, and embeds into a field `K0` over `L`, generic isolation forces `G_AS = g.map ...`. -/
private lemma eq_map_of_isGenericIsolated5 {E AS K0 : Type}
    [Field E] [CommRing AS] [Algebra E AS] [Field K0] [Algebra L K0]
    (ιE : L →+* E) (ιAS_K0 : AS →+* K0) (hιAS_inj : Function.Injective ιAS_K0)
    (evAS : AS →+* E) (hevAS_alg : ∀ c : E, evAS (algebraMap E AS c) = c)
    (hιL : ∀ a : L, algebraMap L K0 a = ιAS_K0 (algebraMap E AS (ιE a)))
    {R0 : MvPolynomial (Fin 5) L} {cR : BaseField} {k : ℕ} (hk3 : 3 ≤ k)
    {g : Polynomial L} (hiso : IsGenericIsolated5 (MvPolynomial.C cR * embedL5 R0) k (polyJetPoint5 g))
    {G_AS : Polynomial AS} (hG_AS_deg : G_AS.natDegree ≤ k)
    (hevAS_GAS : G_AS.map evAS = g.map ιE)
    (hR0_GAS : MvPolynomial.eval₂ (Polynomial.C.comp ((algebraMap E AS).comp ιE))
      ![G_AS, G_AS.derivative, Polynomial.hasseDeriv 2 G_AS, Polynomial.hasseDeriv 3 G_AS, Polynomial.X] R0 = 0) :
    G_AS = g.map ((algebraMap E AS).comp ιE) := by
  set R : Poly5s := MvPolynomial.C cR * embedL5 R0
  have hRZ : IsZFree5 R := Koala7065.QuadJetBase.isZFree5_mul (Koala7065.QuadJetBase.isZFree5_C _)
    (Koala7065.GraphSurface2InA4.isZFree5_embedL5 R0)
  let G_KQ : Polynomial K0 := G_AS.map ιAS_K0
  have hG_KQ_deg : G_KQ.natDegree ≤ k := Polynomial.natDegree_map_le.trans hG_AS_deg
  let ιB : BaseField →+* FractionRing (Polynomial K0) := embedBaseToFracPoly (K0 := K0)
  let ιP : Polynomial K0 →+* FractionRing (Polynomial K0) := algebraMap (Polynomial K0) (FractionRing (Polynomial K0))
  let Ψ : Poly5s →+* FractionRing (Polynomial K0) :=
    MvPolynomial.eval₂Hom ιB ![ιP G_KQ, ιP G_KQ.derivative, ιP (Polynomial.hasseDeriv 2 G_KQ), ιP (Polynomial.hasseDeriv 3 G_KQ), 0]
  let PQ : Ideal Poly5s := RingHom.ker Ψ
  have hPQ_prime : PQ.IsPrime := RingHom.ker_isPrime Ψ
  have hmap_L : ∀ p : Polynomial L, p.map (algebraMap L K0) = (p.map ((algebraMap E AS).comp ιE)).map ιAS_K0 := fun p => by
    rw [Polynomial.map_map]; congr 1; ext a; exact hιL a
  have hΨR : Ψ R = 0 := by
    dsimp only [R]; rw [map_mul]
    have hR0_0 : Ψ (embedL5 R0) = 0 := by
      have heq : ∀ P : MvPolynomial (Fin 5) L, Ψ (embedL5 P) =
          ιP ((MvPolynomial.eval₂ (Polynomial.C.comp ((algebraMap E AS).comp ιE))
            ![G_AS, G_AS.derivative, Polynomial.hasseDeriv 2 G_AS, Polynomial.hasseDeriv 3 G_AS, Polynomial.X] P).map ιAS_K0) := fun P => by
        induction P using MvPolynomial.induction_on with
        | C a =>
          simp only [embedL5, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Ψ, MvPolynomial.eval₂_C, Polynomial.map_C]
          change ιB (algebraMap (Polynomial L) BaseField (Polynomial.C a)) = _
          dsimp only [ιB, embedBaseToFracPoly]; rw [IsLocalization.lift_eq]
          change ιP ((Polynomial.C a).map (algebraMap L K0)) = _
          rw [Polynomial.map_C, hιL a]
        | add a b ha hb => rw [map_add, map_add, MvPolynomial.eval₂_add, Polynomial.map_add, map_add, ha, hb]
        | mul_X a i ha =>
          rw [map_mul, map_mul, MvPolynomial.eval₂_mul, Polynomial.map_mul, map_mul, ha]; congr 1
          fin_cases i
          · simp [embedL5, Ψ, G_KQ]
          · simp [embedL5, Ψ, G_KQ, Polynomial.derivative_map]
          · simp [embedL5, Ψ, G_KQ, Polynomial.hasseDeriv_map]
          · simp [embedL5, Ψ, G_KQ, Polynomial.hasseDeriv_map]
          · rw [embedL5, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂_X]
            change Ψ (MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X)) = ιP (Polynomial.X.map ιAS_K0)
            rw [Polynomial.map_X]; dsimp only [Ψ]; rw [MvPolynomial.eval₂Hom_C]
            dsimp only [ιB, embedBaseToFracPoly]; rw [IsLocalization.lift_eq]
            change ιP (Polynomial.X.map (algebraMap L K0)) = _; rw [Polynomial.map_X]
      rw [heq R0, hR0_GAS, Polynomial.map_zero, map_zero]
    rw [hR0_0, mul_zero]
  have hterm_PQ : terminalIdeal5 R k ≤ PQ := by
    rw [terminalIdeal5, Ideal.span_le]
    rintro _ (rfl | rfl | rfl | rfl | rfl)
    · exact RingHom.mem_ker.mpr hΨR
    · change Ψ (num3 R (k - 2)) = 0
      rw [eval_num3_over_field hRZ G_KQ hΨR (k - 2) (by omega),
        Polynomial.iterate_derivative_eq_zero (by omega), map_zero, mul_zero]
    · change Ψ (num3 R (k - 1)) = 0
      rw [eval_num3_over_field hRZ G_KQ hΨR (k - 1) (by omega),
        Polynomial.iterate_derivative_eq_zero (by omega), map_zero, mul_zero]
    · change Ψ (num3 R k) = 0
      rw [eval_num3_over_field hRZ G_KQ hΨR k (by omega),
        Polynomial.iterate_derivative_eq_zero (by omega), map_zero, mul_zero]
    · change Ψ (MvPolynomial.X 4) = 0; simp [Ψ]
  have hPQ_le : PQ ≤ pointKer5 (polyJetPoint5 g) := by
    intro f hf
    change MvPolynomial.eval (polyJetPoint5 g) f = 0
    have hcoeff_frac : ∀ u ∈ f.support, ∃ num den : Polynomial L, den ≠ 0 ∧
        algebraMap (Polynomial L) BaseField den * f.coeff u = algebraMap (Polynomial L) BaseField num := fun u _ => by
      obtain ⟨⟨num, den, hden⟩, hmk⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial L)) (f.coeff u)
      exact ⟨num, den, mem_nonZeroDivisors_iff_ne_zero.mp hden, by rw [← hmk]; exact IsLocalization.mk'_spec' BaseField num ⟨den, hden⟩⟩
    choose num den hden_ne hden_eq using fun u : f.support => hcoeff_frac u.1 u.2
    let D : Polynomial L := ∏ u ∈ f.support.attach, den u
    have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u _ => hden_ne u
    let cP (u : f.support) : Polynomial L := (∏ v ∈ f.support.attach.erase u, den v) * num u
    have hcP_eq : ∀ u : f.support,
        algebraMap (Polynomial L) BaseField D * f.coeff u.1 = algebraMap (Polynomial L) BaseField (cP u) := fun u => by
      dsimp only [D, cP]
      rw [(Finset.prod_erase_mul _ _ (Finset.mem_attach _ u)).symm, map_mul, mul_assoc, hden_eq u, ← map_mul]
    let evalPoly {B : Type} [CommRing B] (φ : L →+* B) (G : Polynomial B) : Polynomial B :=
      ∑ u ∈ f.support.attach,
        (cP u).map φ * G ^ u.1 0 * G.derivative ^ u.1 1 * Polynomial.hasseDeriv 2 G ^ u.1 2 *
          Polynomial.hasseDeriv 3 G ^ u.1 3 * (0 : Polynomial B) ^ u.1 4
    have hDf : MvPolynomial.C (algebraMap (Polynomial L) BaseField D) * f =
        ∑ u ∈ f.support.attach, MvPolynomial.monomial u.1 (algebraMap (Polynomial L) BaseField (cP u)) := by
      conv_lhs => rw [← f.support_sum_monomial_coeff, Finset.mul_sum, ← Finset.sum_attach f.support]
      exact Finset.sum_congr rfl fun u _ => by rw [MvPolynomial.C_mul_monomial, hcP_eq u]
    have hΨ_Df : Ψ (MvPolynomial.C (algebraMap (Polynomial L) BaseField D) * f) =
        ιP ((evalPoly ((algebraMap E AS).comp ιE) G_AS).map ιAS_K0) := by
      rw [hDf, map_sum, Polynomial.map_sum, map_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [MvPolynomial.monomial_eq, map_mul,
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _), Fin.prod_univ_five]
      simp only [Ψ, G_KQ, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', map_mul, map_pow,
        Polynomial.map_mul, Polynomial.map_pow, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Polynomial.map_zero, Polynomial.derivative_map, Polynomial.hasseDeriv_map, map_zero]
      have hc : ιB (algebraMap (Polynomial L) BaseField (cP u)) =
          ιP (((cP u).map ((algebraMap E AS).comp ιE)).map ιAS_K0) := by
        dsimp only [ιB, embedBaseToFracPoly]; rw [IsLocalization.lift_eq]
        change ιP ((cP u).map (algebraMap L K0)) = _; rw [hmap_L]
      rw [hc]; ring
    have h0_KQ : (evalPoly ((algebraMap E AS).comp ιE) G_AS).map ιAS_K0 = 0 := by
      have hf0 : Ψ f = 0 := RingHom.mem_ker.mp hf
      exact (map_eq_zero_iff ιP (IsFractionRing.injective _ _)).mp (by rw [← hΨ_Df, map_mul, hf0, mul_zero])
    have h0_AS : evalPoly ((algebraMap E AS).comp ιE) G_AS = 0 :=
      Polynomial.map_injective ιAS_K0 hιAS_inj (by rw [Polynomial.map_zero]; exact h0_KQ)
    have h0_E : (evalPoly (RingHom.id L) g).map ιE = 0 := by
      have hmap := congrArg (Polynomial.map evAS) h0_AS
      rw [Polynomial.map_zero] at hmap
      have hcomm : (evalPoly ((algebraMap E AS).comp ιE) G_AS).map evAS = (evalPoly (RingHom.id L) g).map ιE := by
        dsimp only [evalPoly]
        rw [Polynomial.map_sum, Polynomial.map_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_zero, Polynomial.map_id, Polynomial.map_map]
        rw [← Polynomial.derivative_map, ← Polynomial.hasseDeriv_map, ← Polynomial.hasseDeriv_map,
          hevAS_GAS, Polynomial.derivative_map, Polynomial.hasseDeriv_map, Polynomial.hasseDeriv_map]
        have hcomp_ev : evAS.comp ((algebraMap E AS).comp ιE) = ιE := by ext a; exact hevAS_alg (ιE a)
        rw [hcomp_ev]
      rwa [hcomm] at hmap
    have h0_L : evalPoly (RingHom.id L) g = 0 :=
      Polynomial.map_injective ιE (RingHom.injective ιE) (by rw [Polynomial.map_zero]; exact h0_E)
    have hev_Df : algebraMap (Polynomial L) BaseField D * MvPolynomial.eval (polyJetPoint5 g) f =
        algebraMap (Polynomial L) BaseField (evalPoly (RingHom.id L) g) := by
      have h1 := congrArg (MvPolynomial.eval (polyJetPoint5 g)) hDf
      rw [map_mul, MvPolynomial.eval_C, map_sum] at h1
      rw [h1, map_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [MvPolynomial.monomial_eq, map_mul,
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _), Fin.prod_univ_five]
      simp only [MvPolynomial.eval_C, MvPolynomial.eval_X, map_mul, map_pow, map_zero,
        Polynomial.map_id, polyJetPoint5, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Koala6971.Order2.hasse2, Koala7065.QuadJetBase.hasse3]
      ring
    rw [h0_L, map_zero] at hev_Df
    have hDB_ne : algebraMap (Polynomial L) BaseField D ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial L) BaseField)).mpr hD_ne
    exact (mul_eq_zero.mp hev_Df).resolve_left hDB_ne
  have hPQ_eq : PQ = pointKer5 (polyJetPoint5 g) :=
    le_antisymm hPQ_le (hiso.2 ⟨hPQ_prime, hterm_PQ⟩ hPQ_le)
  have hX0_mem : MvPolynomial.X 0 - MvPolynomial.C (polyJetPoint5 g 0) ∈ PQ := by
    rw [hPQ_eq]; change MvPolynomial.eval (polyJetPoint5 g) _ = 0; simp
  have hGKQ_eq : G_KQ = g.map (algebraMap L K0) := by
    have h0 : Ψ (MvPolynomial.X 0 - MvPolynomial.C (polyJetPoint5 g 0)) = 0 := RingHom.mem_ker.mp hX0_mem
    simp only [map_sub, Ψ, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, MvPolynomial.eval₂Hom_C, sub_eq_zero] at h0
    have hιg : ιB (polyJetPoint5 g 0) = ιP (g.map (algebraMap L K0)) := by
      change embedBaseToFracPoly (K0 := K0) (algebraMap (Polynomial L) BaseField g) = _
      dsimp only [embedBaseToFracPoly]; rw [IsLocalization.lift_eq]; rfl
    rw [hιg] at h0
    exact IsFractionRing.injective (Polynomial K0) (FractionRing (Polynomial K0)) h0
  apply Polynomial.map_injective ιAS_K0 hιAS_inj
  rw [← hmap_L g]; exact hGKQ_eq

/-- **Elementary Isolation Transfer (`local_isMinimalPrime_of_generic_isolated`):**
If `g : Polynomial L` (`g.natDegree <= k`) satisfies `R0(g, g', g^{[2]}, g^{[3]}, T) = 0`,
`IsGenericIsolated5 R k (polyJetPoint5 g)`, `g.eval x = c0`, and `(pderiv 3 R0)(g(x), ..., x) ≠ 0`,
then over `E := AlgebraicClosure L`, `localTestIdeal R0_E x c0 k M_lim` has `pointKer3 E q_g` as a
minimal prime! -/
theorem local_isMinimalPrime_of_generic_isolated
    {R0 : MvPolynomial (Fin 5) L} {cR : BaseField} (hcR : cR ≠ 0)
    {k M_lim : ℕ} (hk3 : 3 ≤ k) (hkp : k < p7000) (hMp : M_lim < p7000) (hM3 : 3 ≤ M_lim)
    (hwt : ∀ m ∈ R0.support, m 4 + k * m 0 + (k - 1) * m 1 + (k - 2) * m 2 + (k - 3) * m 3 ≤ M_lim - 3)
    {g : Polynomial L} (hg_deg : g.natDegree ≤ k)
    (hiso : IsGenericIsolated5 (MvPolynomial.C cR * embedL5 R0) k (polyJetPoint5 g))
    {x c0 : L} (hgx : g.eval x = c0)
    (hsep : MvPolynomial.eval
      ![g.eval x, g.derivative.eval x, (Polynomial.hasseDeriv 2 g).eval x, (Polynomial.hasseDeriv 3 g).eval x, x]
      (MvPolynomial.pderiv 3 R0) ≠ 0) :
    let E := AlgebraicClosure L
    let ιE : L →+* E := algebraMap L E
    let R0_E : MvPolynomial (Fin 5) E := MvPolynomial.map ιE R0
    let q_g : Fin 3 → E :=
      ![ιE (g.derivative.eval x), ιE ((Polynomial.hasseDeriv 2 g).eval x), ιE ((Polynomial.hasseDeriv 3 g).eval x)]
    (localTestIdeal R0_E (ιE x) (ιE c0) k M_lim).IsMinimalPrime (pointKer3 E q_g) := by
  intro E ιE R0_E q_g
  have : CharP L p7000 := charP_of_injective_algebraMap (algebraMap K L).injective p7000
  have : CharP E p7000 := charP_of_injective_algebraMap (RingHom.injective ιE) p7000
  set R : Poly5s := MvPolynomial.C cR * embedL5 R0
  have hRZ : IsZFree5 R := Koala7065.QuadJetBase.isZFree5_mul (Koala7065.QuadJetBase.isZFree5_C _)
    (Koala7065.GraphSurface2InA4.isZFree5_embedL5 R0)
  have hwtE : ∀ m ∈ R0_E.support, m 4 + k * m 0 + (k - 1) * m 1 + (k - 2) * m 2 + (k - 3) * m 3 ≤ M_lim - 3 := fun m hm =>
    hwt m (MvPolynomial.support_map_subset ιE R0 hm)
  let gE : Polynomial E := g.map ιE
  let g_shift : Polynomial E := gE.comp (Polynomial.C (ιE x) + Polynomial.X)
  have hg_shift_coeff : ∀ l : ℕ, g_shift.coeff l = ιE ((Polynomial.hasseDeriv l g).eval x) := fun l => by
    dsimp only [g_shift, gE]
    have htay := Polynomial.taylor_coeff (r := ιE x) gE l
    have hcomp : Polynomial.taylor (ιE x) gE = gE.comp (Polynomial.X + Polynomial.C (ιE x)) := rfl
    rw [add_comm (Polynomial.C (ιE x)) Polynomial.X, ← hcomp, htay, Polynomial.hasseDeriv_map, Polynomial.eval_map_apply]
  have hg_shift0 : g_shift.coeff 0 = ιE c0 := by
    rw [hg_shift_coeff 0, Polynomial.hasseDeriv_zero, LinearMap.id_apply, hgx]
  have hg_shift_pt : (![g_shift.coeff 1, g_shift.coeff 2, g_shift.coeff 3] : Fin 3 → E) = q_g := by
    funext i; fin_cases i
    · simp [hg_shift_coeff 1, Polynomial.hasseDeriv_one, q_g]
    · simp [hg_shift_coeff 2, q_g]
    · simp [hg_shift_coeff 3, q_g]
  have hg_shift_deg : g_shift.natDegree ≤ k := by
    dsimp only [g_shift, gE]
    refine Polynomial.natDegree_comp_le.trans ?_
    have hlin : (Polynomial.C (ιE x) + Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
    calc (g.map ιE).natDegree * (Polynomial.C (ιE x) + Polynomial.X).natDegree
        ≤ g.natDegree * 1 := Nat.mul_le_mul Polynomial.natDegree_map_le hlin
      _ ≤ k := by simpa using hg_deg
  have honR : MvPolynomial.eval (polyJetPoint5 g) R = 0 :=
    RingHom.mem_ker.mp (hiso.1.2 (Ideal.subset_span (Set.mem_insert _ _)))
  have hvan_shift : evalJetPolyAt R0_E (ιE x) g_shift = 0 :=
    evalJetPolyAt_shift_eq_zero_of_onR ιE hcR x honR
  have hsepE : MvPolynomial.eval q_g (sepLocal R0_E (ιE x) (ιE c0)) ≠ 0 := by
    rw [eval_sepLocal_eq_map_pderiv3 ιE R0 g hgx]
    exact (map_ne_zero_iff ιE (RingHom.injective ιE)).mpr hsep
  -- Step 1: `localTestIdeal <= pointKer3 E q_g` by `coeff_eq_reconCoeff`!
  have hIx_le : localTestIdeal R0_E (ιE x) (ιE c0) k M_lim ≤ pointKer3 E q_g := by
    rw [localTestIdeal, Ideal.span_le]
    rintro _ (rfl | ⟨j, ⟨hj1, hjM⟩, rfl⟩)
    · change MvPolynomial.eval q_g (R0_local R0_E (ιE x) (ιE c0)) = 0
      have h0 := congrArg (fun P : Polynomial E => P.coeff 0) hvan_shift
      rw [coeff_evalJetPolyAt_zero R0_E g_shift hg_shift0, hg_shift_pt, Polynomial.coeff_zero] at h0
      exact h0
    · change MvPolynomial.eval q_g (Hlocal R0_E (ιE x) (ιE c0) j) = 0
      have hc := coeff_eq_reconCoeff R0_E (ιE x) (ιE c0) g_shift hg_shift0 hvan_shift (hg_shift_pt ▸ hsepE) j (by omega)
      rw [hg_shift_pt] at hc
      have h0 : g_shift.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [h0] at hc
      dsimp only [reconCoeff] at hc
      rw [ite_eq_right (by omega)] at hc
      have hinv_ne : (MvPolynomial.eval q_g (sepLocal R0_E (ιE x) (ιE c0)))⁻¹ ^ (2 * j - 7) ≠ 0 :=
        pow_ne_zero _ (inv_ne_zero hsepE)
      exact (mul_eq_zero.mp hc.symm).resolve_right hinv_ne
  -- Step 2: Minimality! Suppose `Q` is prime with `localTestIdeal <= Q <= pointKer3 E q_g`.
  refine ⟨⟨pointKer3_isPrime q_g, hIx_le⟩, fun Q ⟨hQp, hIxQ⟩ hQq => ?_⟩
  let A := Poly3F E ⧸ Q
  have : IsDomain A := Ideal.Quotient.isDomain Q
  let KQ := FractionRing A
  let πQ : Poly3F E →+* A := Ideal.Quotient.mk Q
  let ιA : A →+* KQ := algebraMap A KQ
  let S_loc : Poly3F E := sepLocal R0_E (ιE x) (ιE c0)
  have hS_not_Q : S_loc ∉ Q := fun hmem => hsepE (RingHom.mem_ker.mp (hQq hmem))
  let sbar : A := πQ S_loc
  have hsbar_ne : sbar ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hS_not_Q
  let AS := Localization.Away sbar
  let ιAS_KQ : AS →+* KQ := IsLocalization.Away.lift (x := sbar) (g := ιA)
    (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff ιA (IsFractionRing.injective A KQ)).mpr hsbar_ne))
  have hιAS_inj : Function.Injective ιAS_KQ := by
    have hmk : ∀ (x0 : A) (s0 : Submonoid.powers sbar), ιAS_KQ (Localization.mk x0 s0) = ιA x0 * (ιA s0.1)⁻¹ := fun x0 s0 => by
      obtain ⟨n0, hn0⟩ := s0.2
      have hs0_ne : ιA s0.1 ≠ 0 := (map_ne_zero_iff ιA (IsFractionRing.injective A KQ)).mpr
        (by rw [← hn0]; exact pow_ne_zero n0 hsbar_ne)
      rw [Localization.mk_eq_mk']
      apply mul_left_cancel₀ hs0_ne
      have hspec := congrArg ιAS_KQ (IsLocalization.mk'_spec' AS x0 s0)
      rw [map_mul, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at hspec
      rw [hspec, mul_comm, mul_assoc, inv_mul_cancel₀ hs0_ne, mul_one]
    intro a b hab
    refine Localization.induction_on₂ a b (fun ⟨x1, s1⟩ ⟨x2, s2⟩ => fun h => ?_) hab
    obtain ⟨n1, hn1⟩ := s1.2; obtain ⟨n2, hn2⟩ := s2.2
    rw [hmk x1 s1, hmk x2 s2] at h
    have hs1_ne : ιA s1.1 ≠ 0 := (map_ne_zero_iff ιA (IsFractionRing.injective A KQ)).mpr (by rw [← hn1]; exact pow_ne_zero n1 hsbar_ne)
    have hs2_ne : ιA s2.1 ≠ 0 := (map_ne_zero_iff ιA (IsFractionRing.injective A KQ)).mpr (by rw [← hn2]; exact pow_ne_zero n2 hsbar_ne)
    have hcross : ιA (x1 * s2.1) = ιA (x2 * s1.1) := by
      rw [map_mul, map_mul]; apply mul_right_cancel₀ (inv_ne_zero hs1_ne); apply mul_right_cancel₀ (inv_ne_zero hs2_ne)
      calc ιA x1 * ιA s2.1 * (ιA s1.1)⁻¹ * (ιA s2.1)⁻¹
          = ιA x1 * (ιA s1.1)⁻¹ * (ιA s2.1 * (ιA s2.1)⁻¹) := by ring
        _ = ιA x2 * (ιA s2.1)⁻¹ * (ιA s1.1 * (ιA s1.1)⁻¹) := by rw [mul_inv_cancel₀ hs2_ne, mul_inv_cancel₀ hs1_ne, h]
        _ = _ := by ring
    have hcrossA : x1 * s2.1 = x2 * s1.1 := IsFractionRing.injective A KQ hcross
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp [mul_comm, hcrossA]⟩
  -- Build `ev_γ : AS ->+* E` lifting evaluation at `q_g`!
  let evA : A →+* E := Ideal.Quotient.lift Q (MvPolynomial.eval q_g) (fun f hf => RingHom.mem_ker.mp (hQq hf))
  have hevA_sbar : evA sbar ≠ 0 := by
    change MvPolynomial.eval q_g S_loc ≠ 0; exact hsepE
  let evAS : AS →+* E := IsLocalization.Away.lift (x := sbar) (g := evA) (isUnit_iff_ne_zero.mpr hevA_sbar)
  let _ : Algebra E AS := ((algebraMap A AS).comp (πQ.comp MvPolynomial.C)).toAlgebra
  let qAS : Fin 3 → AS := fun i => algebraMap A AS (πQ (MvPolynomial.X i))
  let sInvAS : AS := IsLocalization.Away.invSelf sbar
  have hev_qAS : ∀ f : Poly3F E, MvPolynomial.eval₂ (algebraMap E AS) qAS f = algebraMap A AS (πQ f) := fun f => by
    induction f using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.eval₂_C]; rfl
    | add a b ha hb => rw [MvPolynomial.eval₂_add, map_add, map_add, ha, hb]
    | mul_X a i ha => rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, map_mul, ha]
  have hsInvAS : MvPolynomial.eval₂ (algebraMap E AS) qAS S_loc * sInvAS = 1 := by
    rw [hev_qAS S_loc]; exact IsLocalization.Away.mul_invSelf sbar
  let g_AS : Polynomial AS := ∑ l ∈ Finset.range (k + 1), Polynomial.monomial l (reconCoeff R0_E (ιE x) (ιE c0) qAS sInvAS l)
  have hg_AS_van : evalJetPolyAt R0_E (ιE x) g_AS = 0 :=
    evalJetPolyAt_recon_eq_zero_of_ideal R0_E (ιE x) (ιE c0) hk3 hMp hM3 hwtE qAS hsInvAS fun f hf => by
      rw [hev_qAS f, Ideal.Quotient.eq_zero_iff_mem.mpr (hIxQ hf), map_zero]
  let G_AS : Polynomial AS := g_AS.comp (Polynomial.X - Polynomial.C (algebraMap E AS (ιE x)))
  have hG_AS_deg : G_AS.natDegree ≤ k := by
    refine Polynomial.natDegree_comp_le.trans ?_
    have hg_deg' : g_AS.natDegree ≤ k :=
      (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun l hl =>
        (Polynomial.natDegree_monomial_le _).trans (by have := Finset.mem_range.mp hl; omega))
    have hx_deg : (Polynomial.X - Polynomial.C (algebraMap E AS (ιE x))).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp))
    calc g_AS.natDegree * (Polynomial.X - Polynomial.C (algebraMap E AS (ιE x))).natDegree
        ≤ k * 1 := Nat.mul_le_mul hg_deg' hx_deg
      _ = k := mul_one k
  have hevAS_alg : ∀ c : E, evAS (algebraMap E AS c) = c := fun c => by
    change evAS (algebraMap A AS (πQ (MvPolynomial.C c))) = c
    rw [IsLocalization.Away.lift_eq]; change MvPolynomial.eval q_g (MvPolynomial.C c) = c; simp
  have hevAS_gAS : g_AS.map evAS = g_shift := by
    ext l
    rw [Polynomial.coeff_map]; dsimp only [g_AS]; rw [Polynomial.finsetSum_coeff]
    by_cases hlk : l ≤ k
    · rw [Finset.sum_eq_single l]
      · rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_left rfl]
        have hev_sInv : evAS sInvAS = (MvPolynomial.eval q_g S_loc)⁻¹ := by
          have h1 := congrArg evAS (IsLocalization.Away.mul_invSelf sbar)
          rw [map_mul, map_one, IsLocalization.Away.lift_eq] at h1
          exact (inv_eq_of_mul_eq_one_right h1).symm
        have hev_f : ∀ f : Poly3F E, evAS (MvPolynomial.eval₂ (algebraMap E AS) qAS f) = MvPolynomial.eval q_g f := fun f => by
          rw [hev_qAS f, IsLocalization.Away.lift_eq]; rfl
        have hc_eq : evAS (reconCoeff R0_E (ιE x) (ιE c0) qAS sInvAS l) =
            reconCoeff R0_E (ιE x) (ιE c0) q_g (MvPolynomial.eval q_g S_loc)⁻¹ l := by
          unfold reconCoeff; split_ifs
          · exact hev_f _
          · rw [map_mul, map_pow, hev_f _, hev_sInv]; rfl
        rw [hc_eq]
        have := coeff_eq_reconCoeff R0_E (ιE x) (ιE c0) g_shift hg_shift0 hvan_shift (hg_shift_pt ▸ hsepE) l (by omega)
        rw [hg_shift_pt] at this; exact this.symm
      · intro m _ hml; simp [Polynomial.coeff_monomial, hml]
      · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
    · rw [Finset.sum_eq_zero fun m hm => by simp [Polynomial.coeff_monomial, show m ≠ l by have := Finset.mem_range.mp hm; omega],
        map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  have hevAS_GAS : G_AS.map evAS = gE := by
    dsimp only [G_AS]
    rw [Polynomial.map_comp, hevAS_gAS, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hevAS_alg]
    dsimp only [g_shift]
    rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.C_comp, Polynomial.X_comp,
      show Polynomial.C (ιE x) + (Polynomial.X - Polynomial.C (ιE x)) = Polynomial.X by ring, Polynomial.comp_X]
  have hR0_GAS : MvPolynomial.eval₂ (Polynomial.C.comp ((algebraMap E AS).comp ιE))
      ![G_AS, G_AS.derivative, Polynomial.hasseDeriv 2 G_AS, Polynomial.hasseDeriv 3 G_AS, Polynomial.X] R0 = 0 := by
    have hhasse : ∀ l : ℕ, Polynomial.hasseDeriv l G_AS =
        (Polynomial.hasseDeriv l g_AS).comp (Polynomial.X - Polynomial.C (algebraMap E AS (ιE x))) := fun l => by
      dsimp only [G_AS]
      rw [show Polynomial.X - Polynomial.C (algebraMap E AS (ιE x)) =
          Polynomial.X + Polynomial.C (-(algebraMap E AS (ιE x))) by rw [map_neg, sub_eq_add_neg]]
      change Polynomial.hasseDeriv l (Polynomial.taylor (-(algebraMap E AS (ιE x))) g_AS) = _
      rw [Polynomial.hasseDeriv_taylor]; rfl
    have hcomp_eq : ∀ P : MvPolynomial (Fin 5) L,
        MvPolynomial.eval₂ (Polynomial.C.comp ((algebraMap E AS).comp ιE))
          ![G_AS, G_AS.derivative, Polynomial.hasseDeriv 2 G_AS, Polynomial.hasseDeriv 3 G_AS, Polynomial.X] P =
        (evalJetPolyAt (MvPolynomial.map ιE P) (ιE x) g_AS).comp (Polynomial.X - Polynomial.C (algebraMap E AS (ιE x))) := fun P => by
      dsimp only [evalJetPolyAt]
      induction P using MvPolynomial.induction_on with
      | C a => simp
      | add a b ha hb => rw [MvPolynomial.eval₂_add, map_add, map_add, Polynomial.add_comp, ha, hb]
      | mul_X a i ha =>
        rw [MvPolynomial.eval₂_mul, map_mul, map_mul, Polynomial.mul_comp, ha]; congr 1
        fin_cases i
        · rw [MvPolynomial.map_X, MvPolynomial.eval₂_X, MvPolynomial.eval₂Hom_X']; simp [G_AS]
        · rw [MvPolynomial.map_X, MvPolynomial.eval₂_X, MvPolynomial.eval₂Hom_X']
          simpa [Polynomial.hasseDeriv_one] using hhasse 1
        · rw [MvPolynomial.map_X, MvPolynomial.eval₂_X, MvPolynomial.eval₂Hom_X']; simpa using hhasse 2
        · rw [MvPolynomial.map_X, MvPolynomial.eval₂_X, MvPolynomial.eval₂Hom_X']; simpa using hhasse 3
        · rw [MvPolynomial.map_X, MvPolynomial.eval₂_X, MvPolynomial.eval₂Hom_X']
          simp [Polynomial.add_comp, Polynomial.C_comp, Polynomial.X_comp]
    rw [hcomp_eq R0, hg_AS_van, Polynomial.zero_comp]
  have hGAS_eq : G_AS = g.map ((algebraMap E AS).comp ιE) :=
    @eq_map_of_isGenericIsolated5 E AS KQ _ _ _ _ (ιAS_KQ.comp ((algebraMap E AS).comp ιE)).toAlgebra
      ιE ιAS_KQ hιAS_inj evAS hevAS_alg (fun _ => rfl) R0 cR k hk3 g hiso G_AS hG_AS_deg hevAS_GAS hR0_GAS
  have hgAS_eq : g_AS = g_shift.map (algebraMap E AS) := by
    have h1 := congrArg (fun P : Polynomial AS => P.comp (Polynomial.C (algebraMap E AS (ιE x)) + Polynomial.X)) hGAS_eq
    dsimp only [G_AS] at h1
    rw [Polynomial.comp_assoc, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
      show Polynomial.C (algebraMap E AS (ιE x)) + Polynomial.X - Polynomial.C (algebraMap E AS (ιE x)) = Polynomial.X by ring,
      Polynomial.comp_X] at h1
    rw [h1]
    dsimp only [g_shift, gE]
    rw [Polynomial.map_comp, Polynomial.map_add, Polynomial.map_C, Polynomial.map_X, Polynomial.map_map]
  have hq_eq : ∀ i : Fin 3, MvPolynomial.X i - MvPolynomial.C (q_g i) ∈ Q := by
    intro i
    have hc := congrArg (fun P : Polynomial AS => P.coeff (i.val + 1)) hgAS_eq
    rw [Polynomial.coeff_map, hg_shift_coeff (i.val + 1)] at hc
    dsimp only [g_AS] at hc
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (i.val + 1)] at hc
    · rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_left rfl] at hc
      have hrec : reconCoeff R0_E (ιE x) (ιE c0) qAS sInvAS (i.val + 1) = algebraMap A AS (πQ (MvPolynomial.X i)) := by
        fin_cases i <;> simp [reconCoeff, Hlocal, HU, evalU, qAS]
      have hqi : algebraMap E AS (ιE ((Polynomial.hasseDeriv (i.val + 1) g).eval x)) =
          algebraMap A AS (πQ (MvPolynomial.C (q_g i))) := by
        fin_cases i <;> simp [q_g, Polynomial.hasseDeriv_one] <;> rfl
      rw [hrec, hqi] at hc
      have hsub0 : algebraMap A AS (πQ (MvPolynomial.X i - MvPolynomial.C (q_g i))) = 0 := by
        rw [map_sub, map_sub, hc, sub_self]
      have hinj_A : Function.Injective (algebraMap A AS) := by
        intro a b hab
        apply IsFractionRing.injective A KQ
        have := congrArg ιAS_KQ hab
        simpa only [ιAS_KQ, IsLocalization.Away.lift_eq] using this
      exact Ideal.Quotient.eq_zero_iff_mem.mp (hinj_A (hsub0.trans (map_zero _).symm))
    · intro m _ hml; simp [Polynomial.coeff_monomial, hml]
    · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
  rw [pointKer3_eq_span, Ideal.span_le]
  rintro _ (rfl | rfl | rfl)
  · exact hq_eq 0
  · exact hq_eq 1
  · exact hq_eq 2

/-! ### Section 4: Per-Node Bound, Double-Counting Incidence Theorem & Window 2 Partitions -/

attribute [local instance] Classical.propDecidable

/-- Nonsingular agreement predicate for shift `γ` at node `i : I` with respect to `R0`. -/
def IsNonsingHit {h_cap T : ℕ} {u del} (R0 : MvPolynomial (Fin 5) L)
    (M_mod : P1.ModelAt h_cap u del) {Γ : Finset K} (F : P1.FamilyAt T M_mod Γ)
    (γ : K) (i : I) : Prop :=
  let g := liftPoly (F.scalar γ)
  g.eval (nodeL i) = algebraMap K L (M_mod.word i) ∧
  MvPolynomial.eval
    ![g.eval (nodeL i), g.derivative.eval (nodeL i),
      (Polynomial.hasseDeriv 2 g).eval (nodeL i),
      (Polynomial.hasseDeriv 3 g).eval (nodeL i), nodeL i]
    (MvPolynomial.pderiv 3 R0) ≠ 0

/-- Finset of nonsingular agreeing nodes inside `J : Finset I` for a shift `γ`. -/
def nonsingHits {h_cap T : ℕ} {u del} (R0 : MvPolynomial (Fin 5) L)
    (M_mod : P1.ModelAt h_cap u del) {Γ : Finset K} (F : P1.FamilyAt T M_mod Γ)
    (J : Finset I) (γ : K) : Finset I :=
  J.filter fun i => IsNonsingHit R0 M_mod F γ i

/-- **Per-Node Ordinary Bound (`per_node_ordinary_card_le`):**
At any fixed node `i : I`, the number of generically isolated shifts `γ ∈ Γ_iso` with a nonsingular
hit at `i` is at most `(rj * D^2) / 6`, where `D = M_lim + (2 * M_lim - 7) * (rj - 3)`. -/
theorem per_node_ordinary_card_le {h_cap T : ℕ} {u del} (M_mod : P1.ModelAt h_cap u del)
    {Γ : Finset K} (F : P1.FamilyAt T M_mod Γ)
    {R0 : MvPolynomial (Fin 5) L} {cR : BaseField} (hcR : cR ≠ 0)
    {rj M_lim : ℕ} (hrj3 : 3 ≤ rj) (hkp : b7000 + M_mod.overhead.toNat < p7000)
    (hMp : M_lim < p7000) (hM3 : 3 ≤ M_lim)
    (hRj : ∀ m ∈ R0.support, m 1 + 2 * m 2 + 3 * m 3 ≤ rj)
    (hwt : ∀ m ∈ R0.support, m 4 + (b7000 + M_mod.overhead.toNat) * m 0 +
      ((b7000 + M_mod.overhead.toNat) - 1) * m 1 + ((b7000 + M_mod.overhead.toNat) - 2) * m 2 +
      ((b7000 + M_mod.overhead.toNat) - 3) * m 3 ≤ M_lim - 3)
    {Γ_iso : Finset K} (hsub : Γ_iso ⊆ Γ)
    (hiso : ∀ γ ∈ Γ_iso, IsGenericIsolated5 (MvPolynomial.C cR * embedL5 R0)
      (b7000 + M_mod.overhead.toNat) (staticJetPoint5 M_mod F γ))
    (i : I) :
    let D := M_lim + (2 * M_lim - 7) * (rj - 3)
    (Γ_iso.filter fun γ => IsNonsingHit R0 M_mod F γ i).card ≤ (rj * D * D) / 6 := by
  classical
  intro D
  set k := b7000 + M_mod.overhead.toNat
  have hk3 : 3 ≤ k := by dsimp only [k, b7000]; omega
  let E := AlgebraicClosure L
  let ιE : L →+* E := algebraMap L E
  have : CharP L p7000 := charP_of_injective_algebraMap (algebraMap K L).injective p7000
  have : CharP E p7000 := charP_of_injective_algebraMap (RingHom.injective ιE) p7000
  let R0_E : MvPolynomial (Fin 5) E := MvPolynomial.map ιE R0
  let xE : E := ιE (nodeL i)
  let c0E : E := ιE (algebraMap K L (M_mod.word i))
  set Γ_i := Γ_iso.filter fun γ => IsNonsingHit R0 M_mod F γ i
  by_cases hemp : Γ_i = ∅
  · rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  obtain ⟨γ0, hγ0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
  have hγ0_hit : IsNonsingHit R0 M_mod F γ0 i := (Finset.mem_filter.mp hγ0).2
  have hR0_ne : R0_local R0_E xE c0E ≠ 0 := by
    intro h0
    have hsep0 : sepLocal R0_E xE c0E = 0 := by rw [sepLocal, h0, map_zero]
    let g0 := liftPoly (F.scalar γ0)
    let q0 : Fin 3 → E := ![ιE (g0.derivative.eval (nodeL i)),
      ιE ((Polynomial.hasseDeriv 2 g0).eval (nodeL i)), ιE ((Polynomial.hasseDeriv 3 g0).eval (nodeL i))]
    have hev := congrArg (MvPolynomial.eval q0) hsep0
    rw [map_zero, eval_sepLocal_eq_map_pderiv3 ιE R0 g0 hγ0_hit.1] at hev
    exact hγ0_hit.2 ((map_eq_zero_iff ιE (RingHom.injective ιE)).mp hev)
  let qMap : K → (Fin 3 → E) := fun γ =>
    let g := liftPoly (F.scalar γ)
    ![ιE (g.derivative.eval (nodeL i)), ιE ((Polynomial.hasseDeriv 2 g).eval (nodeL i)),
      ιE ((Polynomial.hasseDeriv 3 g).eval (nodeL i))]
  have hdeg_le : ∀ γ ∈ Γ, (liftPoly (F.scalar γ)).natDegree ≤ k := fun γ hγ => by
    have hm := (F.mark γ hγ).scalar_degree; rw [liftPoly, Polynomial.natDegree_map]
    rcases hm with h0 | hle
    · simp [h0]
    · have hk_val : (P1.k : ℤ) - 1 = (b7000 : ℤ) := by decide
      dsimp only [k]; omega
  have hqMap_inj : Set.InjOn qMap (Γ_i : Set K) := by
    intro γ1 hγ1 γ2 hγ2 hqeq
    obtain ⟨hγ1_iso, _⟩ := Finset.mem_filter.mp hγ1
    obtain ⟨hγ2_iso, _⟩ := Finset.mem_filter.mp hγ2
    have hreconstruct : ∀ γ ∈ Γ_i, ∀ j ≤ k,
        (((liftPoly (F.scalar γ)).map ιE).comp (Polynomial.C xE + Polynomial.X)).coeff j =
          reconCoeff R0_E xE c0E (qMap γ) (MvPolynomial.eval (qMap γ) (sepLocal R0_E xE c0E))⁻¹ j := by
      intro γ hγ j hj
      obtain ⟨hγ_iso, hhit⟩ := Finset.mem_filter.mp hγ
      set g := liftPoly (F.scalar γ)
      set gs := (g.map ιE).comp (Polynomial.C xE + Polynomial.X)
      have hgs_c : ∀ l : ℕ, gs.coeff l = ιE ((Polynomial.hasseDeriv l g).eval (nodeL i)) := fun l => by
        dsimp only [gs]
        have hcomp : Polynomial.taylor xE (g.map ιE) = (g.map ιE).comp (Polynomial.X + Polynomial.C xE) := rfl
        rw [add_comm (Polynomial.C xE) Polynomial.X, ← hcomp, Polynomial.taylor_coeff,
          Polynomial.hasseDeriv_map, Polynomial.eval_map_apply]
      have hgs0 : gs.coeff 0 = c0E := by
        rw [hgs_c 0, Polynomial.hasseDeriv_zero, LinearMap.id_apply, hhit.1]
      have hgs_pt : (![gs.coeff 1, gs.coeff 2, gs.coeff 3] : Fin 3 → E) = qMap γ := by
        funext r; fin_cases r <;> simp [hgs_c, Polynomial.hasseDeriv_one, qMap, g]
      have honR : MvPolynomial.eval (polyJetPoint5 g) (MvPolynomial.C cR * embedL5 R0) = 0 :=
        RingHom.mem_ker.mp ((hiso γ hγ_iso).1.2 (Ideal.subset_span (Set.mem_insert _ _)))
      have hvan : evalJetPolyAt R0_E xE gs = 0 :=
        evalJetPolyAt_shift_eq_zero_of_onR ιE hcR (nodeL i) honR
      have hsepE : MvPolynomial.eval (qMap γ) (sepLocal R0_E xE c0E) ≠ 0 := by
        rw [eval_sepLocal_eq_map_pderiv3 ιE R0 g hhit.1]
        exact (map_ne_zero_iff ιE (RingHom.injective ιE)).mpr hhit.2
      have := coeff_eq_reconCoeff R0_E xE c0E gs hgs0 hvan (hgs_pt ▸ hsepE) j (lt_of_le_of_lt hj hkp)
      rwa [hgs_pt] at this
    have hdeg_shift : ∀ γ ∈ Γ, (((liftPoly (F.scalar γ)).map ιE).comp (Polynomial.C xE + Polynomial.X)).natDegree ≤ k := fun γ hγ =>
      Polynomial.natDegree_comp_le.trans (by
        have hlin : (Polynomial.C xE + Polynomial.X).natDegree ≤ 1 :=
          (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
        calc ((liftPoly (F.scalar γ)).map ιE).natDegree * (Polynomial.C xE + Polynomial.X).natDegree
            ≤ (liftPoly (F.scalar γ)).natDegree * 1 := Nat.mul_le_mul Polynomial.natDegree_map_le hlin
          _ ≤ k := by simpa using hdeg_le γ hγ)
    have hgs_eq : ((liftPoly (F.scalar γ1)).map ιE).comp (Polynomial.C xE + Polynomial.X) =
        ((liftPoly (F.scalar γ2)).map ιE).comp (Polynomial.C xE + Polynomial.X) := by
      ext j
      by_cases hjk : j ≤ k
      · rw [hreconstruct γ1 hγ1 j hjk, hreconstruct γ2 hγ2 j hjk, hqeq]
      · have hd1 := hdeg_shift γ1 (hsub hγ1_iso); have hd2 := hdeg_shift γ2 (hsub hγ2_iso)
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    have hgE_eq : (liftPoly (F.scalar γ1)).map ιE = (liftPoly (F.scalar γ2)).map ιE := by
      have h1 := congrArg (fun P : Polynomial E => P.comp (Polynomial.X - Polynomial.C xE)) hgs_eq
      simpa only [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.C_comp, Polynomial.X_comp,
        show Polynomial.C xE + (Polynomial.X - Polynomial.C xE) = Polynomial.X by ring, Polynomial.comp_X] using h1
    have hlift_eq : liftPoly (F.scalar γ1) = liftPoly (F.scalar γ2) :=
      Polynomial.map_injective ιE (RingHom.injective ιE) hgE_eq
    have hsc_eq : F.scalar γ1 = F.scalar γ2 :=
      Polynomial.map_injective (algebraMap K L) (RingHom.injective _) hlift_eq
    exact F.distinct (hsub hγ1_iso) (hsub hγ2_iso) hsc_eq
  have hR0_E_j : ∀ m ∈ R0_E.support, m 1 + 2 * m 2 + 3 * m 3 ≤ rj := fun m hm =>
    hRj m (MvPolynomial.support_map_subset ιE R0 hm)
  have h1E : ((1 : ℕ) : E) ≠ 0 := by simp
  have h2E : ((2 : ℕ) : E) ≠ 0 := fun h0 => by
    have := (CharP.cast_eq_zero_iff E p7000 2).mp h0; unfold p7000 at this; omega
  have h3E : ((3 : ℕ) : E) ≠ 0 := fun h0 => by
    have := (CharP.cast_eq_zero_iff E p7000 3).mp h0; unfold p7000 at this; omega
  have hT_min : ∀ p ∈ Γ_i.image qMap,
      (localTestIdeal R0_E xE c0E k M_lim).IsMinimalPrime (pointKer3 E p) := by
    intro p hp
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hγ_iso, hhit⟩ := Finset.mem_filter.mp hγ
    exact local_isMinimalPrime_of_generic_isolated hcR hk3 hkp hMp hM3 hwt
      (hdeg_le γ (hsub hγ_iso)) (hiso γ hγ_iso) hhit.1 hhit.2
  have hℱdeg : ∀ h ∈ ((fun j => Hlocal R0_E xE c0E j) '' {j : ℕ | k + 1 ≤ j ∧ j ≤ M_lim}),
      wdeg3 1 2 3 h ≤ D := by
    rintro _ ⟨j, ⟨hj1, hjM⟩, rfl⟩
    refine (wdeg3_Hlocal_le hrj3 hR0_E_j xE c0E (by omega)).trans ?_
    have hmul : (2 * j - 7) * (rj - 3) ≤ (2 * M_lim - 7) * (rj - 3) :=
      Nat.mul_le_mul_right _ (by omega)
    dsimp only [D]; omega
  have hbez := weighted_iso_card_le_family (u := 1) (v := 2) (w := 3) (d0 := rj) (D := D)
    (by decide) (by decide) (by decide) h1E h2E h3E hR0_ne
    (wdeg3_R0_local_le hR0_E_j xE c0E)
    ((fun j => Hlocal R0_E xE c0E j) '' {j : ℕ | k + 1 ≤ j ∧ j ≤ M_lim})
    hℱdeg hT_min
  rw [Finset.card_image_of_injOn hqMap_inj] at hbez
  have h6 : 6 * Γ_i.card ≤ rj * D * D := by simpa only [one_mul] using hbez
  exact Nat.le_div_iff_mul_le (by decide : 0 < 6) |>.mpr (by linarith)

/-- **Double-Counting Ordinary Incidence Theorem (`ordinary_incidence_sum_le`):**
For any node subset `J : Finset I`,
`∑ γ ∈ Γ_iso, (nonsingHits R0 M_mod F J γ).card <= J.card * ((rj * D^2) / 6)`. -/
theorem ordinary_incidence_sum_le {h_cap T : ℕ} {u del} (M_mod : P1.ModelAt h_cap u del)
    {Γ : Finset K} (F : P1.FamilyAt T M_mod Γ)
    {R0 : MvPolynomial (Fin 5) L} {cR : BaseField} (hcR : cR ≠ 0)
    {rj M_lim : ℕ} (hrj3 : 3 ≤ rj) (hkp : b7000 + M_mod.overhead.toNat < p7000)
    (hMp : M_lim < p7000) (hM3 : 3 ≤ M_lim)
    (hRj : ∀ m ∈ R0.support, m 1 + 2 * m 2 + 3 * m 3 ≤ rj)
    (hwt : ∀ m ∈ R0.support, m 4 + (b7000 + M_mod.overhead.toNat) * m 0 +
      ((b7000 + M_mod.overhead.toNat) - 1) * m 1 + ((b7000 + M_mod.overhead.toNat) - 2) * m 2 +
      ((b7000 + M_mod.overhead.toNat) - 3) * m 3 ≤ M_lim - 3)
    {Γ_iso : Finset K} (hsub : Γ_iso ⊆ Γ)
    (hiso : ∀ γ ∈ Γ_iso, IsGenericIsolated5 (MvPolynomial.C cR * embedL5 R0)
      (b7000 + M_mod.overhead.toNat) (staticJetPoint5 M_mod F γ))
    (J : Finset I) :
    let D := M_lim + (2 * M_lim - 7) * (rj - 3)
    ∑ γ ∈ Γ_iso, (nonsingHits R0 M_mod F J γ).card ≤ J.card * ((rj * D * D) / 6) := by
  classical
  intro D
  have hswap : ∑ γ ∈ Γ_iso, (nonsingHits R0 M_mod F J γ).card =
      ∑ i ∈ J, (Γ_iso.filter fun γ => IsNonsingHit R0 M_mod F γ i).card := by
    simp only [nonsingHits, Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap]
  calc ∑ i ∈ J, (Γ_iso.filter fun γ => IsNonsingHit R0 M_mod F γ i).card
      ≤ ∑ _i ∈ J, ((rj * D * D) / 6) :=
        Finset.sum_le_sum fun i _ =>
          per_node_ordinary_card_le M_mod F hcR hrj3 hkp hMp hM3 hRj hwt hsub hiso i
    _ = J.card * ((rj * D * D) / 6) := by simp

/-- Singular agreement predicate for shift `γ` at node `i : I` (`g(x_i) = w_i` and `R_W = 0`). -/
def IsSingAgreeHit {h_cap T : ℕ} {u del} (R0 : MvPolynomial (Fin 5) L)
    (M_mod : P1.ModelAt h_cap u del) {Γ : Finset K} (F : P1.FamilyAt T M_mod Γ)
    (γ : K) (i : I) : Prop :=
  let g := liftPoly (F.scalar γ)
  g.eval (nodeL i) = algebraMap K L (M_mod.word i) ∧
  MvPolynomial.eval
    ![g.eval (nodeL i), g.derivative.eval (nodeL i),
      (Polynomial.hasseDeriv 2 g).eval (nodeL i),
      (Polynomial.hasseDeriv 3 g).eval (nodeL i), nodeL i]
    (MvPolynomial.pderiv 3 R0) = 0

/-- Finset of singular agreeing nodes in `I` for shift `γ`. -/
def singAgreeHits {h_cap T : ℕ} {u del} (R0 : MvPolynomial (Fin 5) L)
    (M_mod : P1.ModelAt h_cap u del) {Γ : Finset K} (F : P1.FamilyAt T M_mod Γ)
    (γ : K) : Finset I :=
  Finset.univ.filter fun i => IsSingAgreeHit R0 M_mod F γ i

/-- **Ordinary vs. Singular Partition Theorem (`ordinary_partition_le`):**
Splitting `Γ_iso = Γ_ord ∪ Γ_sing` at threshold `C_hit` yields:
1. `Γ_iso.card = Γ_ord.card + Γ_sing.card`,
2. `C_hit * Γ_ord.card <= n7000 * ((rj * D^2) / 6)`,
3. Every `γ ∈ Γ_sing` has `T + 1 - C_hit <= (singAgreeHits R0 M_mod F γ).card` singular agreeing nodes. -/
theorem ordinary_partition_le {h_cap T : ℕ} {u del} (M_mod : P1.ModelAt h_cap u del)
    {Γ : Finset K} (F : P1.FamilyAt T M_mod Γ)
    {R0 : MvPolynomial (Fin 5) L} {cR : BaseField} (hcR : cR ≠ 0)
    {rj M_lim : ℕ} (hrj3 : 3 ≤ rj) (hkp : b7000 + M_mod.overhead.toNat < p7000)
    (hMp : M_lim < p7000) (hM3 : 3 ≤ M_lim)
    (hRj : ∀ m ∈ R0.support, m 1 + 2 * m 2 + 3 * m 3 ≤ rj)
    (hwt : ∀ m ∈ R0.support, m 4 + (b7000 + M_mod.overhead.toNat) * m 0 +
      ((b7000 + M_mod.overhead.toNat) - 1) * m 1 + ((b7000 + M_mod.overhead.toNat) - 2) * m 2 +
      ((b7000 + M_mod.overhead.toNat) - 3) * m 3 ≤ M_lim - 3)
    {Γ_iso : Finset K} (hsub : Γ_iso ⊆ Γ)
    (hiso : ∀ γ ∈ Γ_iso, IsGenericIsolated5 (MvPolynomial.C cR * embedL5 R0)
      (b7000 + M_mod.overhead.toNat) (staticJetPoint5 M_mod F γ))
    (C_hit : ℕ) :
    let D := M_lim + (2 * M_lim - 7) * (rj - 3)
    let Γ_ord := Γ_iso.filter fun γ => C_hit ≤ (nonsingHits R0 M_mod F Finset.univ γ).card
    let Γ_sing := Γ_iso.filter fun γ => (nonsingHits R0 M_mod F Finset.univ γ).card < C_hit
    Γ_iso.card = Γ_ord.card + Γ_sing.card ∧
    C_hit * Γ_ord.card ≤ n7000 * ((rj * D * D) / 6) ∧
    ∀ γ ∈ Γ_sing, T + 1 - C_hit ≤ (singAgreeHits R0 M_mod F γ).card := by
  classical
  intro D Γ_ord Γ_sing
  refine ⟨?_, ?_, ?_⟩
  · have hpart := Finset.card_filter_add_card_filter_not (s := Γ_iso)
      (p := fun γ => C_hit ≤ (nonsingHits R0 M_mod F Finset.univ γ).card)
    simpa only [Γ_ord, Γ_sing, not_le] using hpart.symm
  · have hcard_I : (Finset.univ : Finset I).card = n7000 := by
      rw [Finset.card_univ, ProximityPrize.Benchmark.IRSProfile.card_index]
    have hsum := ordinary_incidence_sum_le M_mod F hcR hrj3 hkp hMp hM3 hRj hwt hsub hiso Finset.univ
    rw [hcard_I] at hsum
    calc C_hit * Γ_ord.card
        = ∑ _γ ∈ Γ_ord, C_hit := by simp [mul_comm]
      _ ≤ ∑ γ ∈ Γ_ord, (nonsingHits R0 M_mod F Finset.univ γ).card :=
          Finset.sum_le_sum fun γ hγ => (Finset.mem_filter.mp hγ).2
      _ ≤ ∑ γ ∈ Γ_iso, (nonsingHits R0 M_mod F Finset.univ γ).card :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ n7000 * ((rj * D * D) / 6) := hsum
  · intro γ hγ
    obtain ⟨hγ_iso, hlt⟩ := Finset.mem_filter.mp hγ
    have hagree : T ≤ (F.mark γ (hsub hγ_iso)).bad.support.card := (F.mark γ (hsub hγ_iso)).bad.agreement
    have hsub_u : (F.mark γ (hsub hγ_iso)).bad.support ⊆
        nonsingHits R0 M_mod F Finset.univ γ ∪ singAgreeHits R0 M_mod F γ := by
      intro i hi
      have hevK : (F.scalar γ).eval (node i) = M_mod.word i := (F.mark γ (hsub hγ_iso)).scalar_hits i hi
      have hevL : (liftPoly (F.scalar γ)).eval (nodeL i) = algebraMap K L (M_mod.word i) := by
        rw [liftPoly, K1_14_1.nodeL, Polynomial.eval_map_apply, hevK]
      rw [Finset.mem_union]
      by_cases h0 : MvPolynomial.eval
          ![(liftPoly (F.scalar γ)).eval (nodeL i), (liftPoly (F.scalar γ)).derivative.eval (nodeL i),
            (Polynomial.hasseDeriv 2 (liftPoly (F.scalar γ))).eval (nodeL i),
            (Polynomial.hasseDeriv 3 (liftPoly (F.scalar γ))).eval (nodeL i), nodeL i]
          (MvPolynomial.pderiv 3 R0) = 0
      · exact Or.inr (by dsimp only [singAgreeHits]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hevL, h0⟩)
      · exact Or.inl (by dsimp only [nonsingHits]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hevL, h0⟩)
    have hcard_le : (F.mark γ (hsub hγ_iso)).bad.support.card ≤
        (nonsingHits R0 M_mod F Finset.univ γ).card + (singAgreeHits R0 M_mod F γ).card :=
      (Finset.card_le_card hsub_u).trans (Finset.card_union_le _ _)
    omega

/-- **Certified Window 2 Partition (`rb <= 30, 3 <= rj <= 12`, Range 2 `M_mod.overhead <= 3,849`):**
Splits `Γ_iso = Γ_ord ∪ Γ_sing` with `Γ_ord.card <= 200,000 T` and every `γ ∈ Γ_sing` vanishing
on `pderiv 3 R0` at `>= 163,305` agreeing nodes (`91.3%` of `T7000 = 178,808`). -/
theorem ordinary_window2_rb30_rj12_7065 {u del} (M_mod : P1.ModelAt 35599 u del)
    {Γ : Finset K} (F : P1.FamilyAt T7000 M_mod Γ)
    (hhi : M_mod.overhead ≤ 3849)
    {R0 : MvPolynomial (Fin 5) L} {cR : BaseField} (hcR : cR ≠ 0)
    {rb rj : ℕ} (hrb30 : rb ≤ 30) (hrj12 : rj ≤ 12)
    (hRj : ∀ m ∈ R0.support, m 1 + 2 * m 2 + 3 * m 3 ≤ rj)
    (hwt : ∀ m ∈ R0.support, m 4 + (b7000 + M_mod.overhead.toNat) * m 0 +
      ((b7000 + M_mod.overhead.toNat) - 1) * m 1 + ((b7000 + M_mod.overhead.toNat) - 2) * m 2 +
      ((b7000 + M_mod.overhead.toNat) - 3) * m 3 ≤ rb * (b7000 + M_mod.overhead.toNat))
    {Γ_iso : Finset K} (hsub : Γ_iso ⊆ Γ)
    (hiso : ∀ γ ∈ Γ_iso, IsGenericIsolated5 (MvPolynomial.C cR * embedL5 R0)
      (b7000 + M_mod.overhead.toNat) (staticJetPoint5 M_mod F γ)) :
    let Γ_ord := Γ_iso.filter fun γ => 15504 ≤ (nonsingHits R0 M_mod F Finset.univ γ).card
    let Γ_sing := Γ_iso.filter fun γ => (nonsingHits R0 M_mod F Finset.univ γ).card < 15504
    Γ_iso.card = Γ_ord.card + Γ_sing.card ∧
    Γ_ord.card ≤ 200000000000000000 ∧
    ∀ γ ∈ Γ_sing, 163305 ≤ (singAgreeHits R0 M_mod F γ).card := by
  classical
  intro Γ_ord Γ_sing
  have hk_le : b7000 + M_mod.overhead.toNat ≤ 134920 := by dsimp only [b7000]; omega
  have hkp : b7000 + M_mod.overhead.toNat < p7000 := by dsimp only [p7000]; omega
  set M_lim := 30 * 134920 + 3
  have hMp : M_lim < p7000 := by dsimp only [M_lim, p7000]; omega
  have hM3 : 3 ≤ M_lim := by dsimp only [M_lim]; omega
  have hwt' : ∀ m ∈ R0.support, m 4 + (b7000 + M_mod.overhead.toNat) * m 0 +
      ((b7000 + M_mod.overhead.toNat) - 1) * m 1 + ((b7000 + M_mod.overhead.toNat) - 2) * m 2 +
      ((b7000 + M_mod.overhead.toNat) - 3) * m 3 ≤ M_lim - 3 := fun m hm =>
    (hwt m hm).trans (Nat.mul_le_mul hrb30 hk_le)
  have hRj12 : ∀ m ∈ R0.support, m 1 + 2 * m 2 + 3 * m 3 ≤ 12 := fun m hm => (hRj m hm).trans hrj12
  obtain ⟨hcard, hmul, hsing⟩ := ordinary_partition_le M_mod F hcR (rj := 12) (M_lim := M_lim)
    (by decide) hkp hMp hM3 hRj12 hwt' hsub hiso 15504
  refine ⟨hcard, ?_, ?_⟩
  · have hnum : n7000 * ((12 * (M_lim + (2 * M_lim - 7) * (12 - 3)) *
        (M_lim + (2 * M_lim - 7) * (12 - 3))) / 6) ≤ 15504 * 200000000000000000 := by
      dsimp only [n7000, M_lim]; norm_num
    have hle : 15504 * Γ_ord.card ≤ 15504 * 200000000000000000 := hmul.trans hnum
    exact Nat.le_of_mul_le_mul_left hle (by decide)
  · intro γ hγ
    have h1 := hsing γ hγ
    dsimp only [T7000] at h1; omega

/-- **Certified Extended Window 2 Partition (`rb <= 45, 3 <= rj <= 18`, Range 2 `M_mod.overhead <= 3,849`):**
Splits `Γ_iso = Γ_ord ∪ Γ_sing` with `Γ_ord.card <= 200,000 T` and every `γ ∈ Γ_sing` vanishing
on `pderiv 3 R0` at `>= 39,515` agreeing nodes. -/
theorem ordinary_window2_rb45_rj18_7065 {u del} (M_mod : P1.ModelAt 35599 u del)
    {Γ : Finset K} (F : P1.FamilyAt T7000 M_mod Γ)
    (hhi : M_mod.overhead ≤ 3849)
    {R0 : MvPolynomial (Fin 5) L} {cR : BaseField} (hcR : cR ≠ 0)
    {rb rj : ℕ} (hrb45 : rb ≤ 45) (hrj18 : rj ≤ 18)
    (hRj : ∀ m ∈ R0.support, m 1 + 2 * m 2 + 3 * m 3 ≤ rj)
    (hwt : ∀ m ∈ R0.support, m 4 + (b7000 + M_mod.overhead.toNat) * m 0 +
      ((b7000 + M_mod.overhead.toNat) - 1) * m 1 + ((b7000 + M_mod.overhead.toNat) - 2) * m 2 +
      ((b7000 + M_mod.overhead.toNat) - 3) * m 3 ≤ rb * (b7000 + M_mod.overhead.toNat))
    {Γ_iso : Finset K} (hsub : Γ_iso ⊆ Γ)
    (hiso : ∀ γ ∈ Γ_iso, IsGenericIsolated5 (MvPolynomial.C cR * embedL5 R0)
      (b7000 + M_mod.overhead.toNat) (staticJetPoint5 M_mod F γ)) :
    let Γ_ord := Γ_iso.filter fun γ => 139294 ≤ (nonsingHits R0 M_mod F Finset.univ γ).card
    let Γ_sing := Γ_iso.filter fun γ => (nonsingHits R0 M_mod F Finset.univ γ).card < 139294
    Γ_iso.card = Γ_ord.card + Γ_sing.card ∧
    Γ_ord.card ≤ 200000000000000000 ∧
    ∀ γ ∈ Γ_sing, 39515 ≤ (singAgreeHits R0 M_mod F γ).card := by
  classical
  intro Γ_ord Γ_sing
  have hk_le : b7000 + M_mod.overhead.toNat ≤ 134920 := by dsimp only [b7000]; omega
  have hkp : b7000 + M_mod.overhead.toNat < p7000 := by dsimp only [p7000]; omega
  set M_lim := 45 * 134920 + 3
  have hMp : M_lim < p7000 := by dsimp only [M_lim, p7000]; omega
  have hM3 : 3 ≤ M_lim := by dsimp only [M_lim]; omega
  have hwt' : ∀ m ∈ R0.support, m 4 + (b7000 + M_mod.overhead.toNat) * m 0 +
      ((b7000 + M_mod.overhead.toNat) - 1) * m 1 + ((b7000 + M_mod.overhead.toNat) - 2) * m 2 +
      ((b7000 + M_mod.overhead.toNat) - 3) * m 3 ≤ M_lim - 3 := fun m hm =>
    (hwt m hm).trans (Nat.mul_le_mul hrb45 hk_le)
  have hRj18 : ∀ m ∈ R0.support, m 1 + 2 * m 2 + 3 * m 3 ≤ 18 := fun m hm => (hRj m hm).trans hrj18
  obtain ⟨hcard, hmul, hsing⟩ := ordinary_partition_le M_mod F hcR (rj := 18) (M_lim := M_lim)
    (by decide) hkp hMp hM3 hRj18 hwt' hsub hiso 139294
  refine ⟨hcard, ?_, ?_⟩
  · have hnum : n7000 * ((18 * (M_lim + (2 * M_lim - 7) * (18 - 3)) *
        (M_lim + (2 * M_lim - 7) * (18 - 3))) / 6) ≤ 139294 * 200000000000000000 := by
      dsimp only [n7000, M_lim]; norm_num
    have hle : 139294 * Γ_ord.card ≤ 139294 * 200000000000000000 := hmul.trans hnum
    exact Nat.le_of_mul_le_mul_left hle (by decide)
  · intro γ hγ
    have h1 := hsing γ hγ
    dsimp only [T7000] at h1; omega

end

end Koala7065.QuadOrdinary

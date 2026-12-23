import ProximityPrize.SubmissionLower.QuadPlucker7065
import ProximityPrize.SubmissionLower.Bezout5Cap7065
import ProximityPrize.SubmissionLower.ProofFullDeriv7054
import ProximityPrize.SubmissionLower.ProofFullResidue7054
import ProximityPrize.SubmissionLower.Fast074
import ProximityPrize.SubmissionLower.Far7000Chart

set_option autoImplicit false
set_option Elab.async false

/-!
# Order-3 Columns, 4x4 Seed Pole-Drop, Locator Lines, and `Poly6` Contact Windows (`QuadColumns7065`)

This module builds the Order-3 contact and donor-window bridge on top of `QuadPlucker7065`:

1. **4x4 Adjugate Pole-Drop (`corner4`, `repair4`, `validAt3_seed`):**
   Each seed derivative `src3 i` (`i : Fin 2`) drops the Order-3 pole order by exactly `4` (`n - 4`),
   proved without field divisions via the exact 4x4 lower-triangular adjugate `a^4 * M^{-1}`.
2. **Order-3 Specialization, Quartic Contact Lift, and Locator Lines (`specialize3`, `contact_lift3`,
   `line_degree3`, `along3`, `one_order3`, `two_order3`):**
   Wires `QuadNodeRank7065.quartic_remainder_dvd` and `K1_13_3_1.order_of_locator_lines` (`Row 4`)
   to turn Order-3 1-pole and 2-pole donors into high-order vanishing jets `OrderAt`.
3. **`Poly6` / `Jets6` Contact Bridge (`entry6`, `mix6`, `dense6`, `Window6`, `has_window6`,
   `has_one_pole_window6`):**
   Transports `OrderAt` on `Source3` into weighted derivative vanishing on `Poly6`/`Jets6` at
   every family point `mark6 M F γ`, supplying `Window6` certificates from `exists_two_pole_donor3`
   and `exists_one_pole_donor3`.
4. **Pure-`Nat` Finset-Free Evaluators (`quadCardNat`, `quadSumQNat`, `quadSumVNat`, `rank3Nat`):**
   Proved equal to `QuadNodeRank7065.{quadCard, quadSumQ, quadSumV, rank3}` for fast kernel checking.
-/

namespace Koala7065.QuadColumns

open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open Koala6971.Order2 (hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul hasse2_map evalSeedAt)
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
  polyCoeffDeriv_coeff polyCoeffDeriv_C polyCoeffDeriv_X)
open Koala7054.Contact (varyD varyD_coeff varyD_C varyD_X partialD seedD varyD_map seedD_const
  linD plusD linD_eq plusD_eq transfer dvd_diff coeff_dvd)
open Koala7000.IsolatedJet22J (BaseField p7000)
open Koala7000.StaticDiff (b7000)
open Koala7065.QuadJetBase (Poly5s Poly6 Jets6 Cap5 Class5 Support5Cap HasCap5 pack6 pack6_C pack6_X
  hasse3 hasse3_map hasseZ5 hasseZ5_zero hasseZ5_add coeff_hasseZ5 specFrob6 jetPoint5 T7065 H7065 gap7065 Spend3 spend3Pole
  spend3Pole_fits orderCost3 orderCost3_fits)
open Koala7065.QuadNodeRank (quadGrade quadJetOrder QuadBox quadBoxFinset mem_quadBoxFinset_iff
  quadColCount quadRowCount quadBlockNom rank3 quadCard quadSumQ quadSumV quartic_remainder_dvd)
open Koala7065.QuadSource (Source3 RawSource3 TrueSource3 jetMon4 coeffAt3 sourceCoeff3
  seedHasse sourceHasse3Ring sourceHasse3 sourceHasse3_zero sourceHasse3_comm atPhysical3 physical3
  mem_physical3_sourceHasse3 evalAt3 evalAt3_contact QuadRectAmbient QuadWeightedAmbient
  quadWeightedAmbient_le_rect sourceHasse3_mem_quadWeightedAmbient
  evalAt3_natDegree_lt_of_quadWeighted forward3Raw forward3Gen
  hasseZ6 coeff_hasseZ6 seedToPoly6 polySeedToPoly6 sourceToPoly6 sourceToPoly6_ne_zero
  sourceToPoly6_caps sourceToPoly6_hasseZ sourceToPoly6_hasseV aeval_jetPoint5_specFrob6_sourceToPoly6
  hasse3_mul coeffAt3_sourceHasse3)
open Koala7065.QuadPlucker (sumRangeNat sumRangeNat_eq hasse3_C' hasse3_X' hasse3_add'
  pluckerU3 pluckerG3 pluckerU3Nat pluckerG3Nat pluckerU3_eq_nat pluckerG3_eq_nat
  atL3 atL3_liftPoly validAt3 singleBlockPoleSpace3
  singleBlockPoleSliceSpace3 sourceHasse3_other_mem_singleBlockPoleSliceSpace3
  mem_singleBlockPoleSpace3_of_sliceSpace3 shifted_pole3 evalAt3_single_pole
  exists_one_pole_donor3 exists_two_pole_donor3)
open Koala7065.Bezout5Cap (Size6)
open Koala7000.Plucker (singleLift)
open Koala7000.TriNodeRank (RectParam)
open scoped Classical Polynomial BigOperators

/-! ### Section 1: 4x4 Adjugate Pole-Drop (`validAt3_seed`, `mixed3`, `first_pole3`, `second_pole3`) -/

section SeedPoleDrop4

set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

noncomputable section

variable {R : Type} [CommRing R] {ι : Type}

/-- Order-3 seed partial derivation on `Source3` (`∂/∂z_i` on polynomial seed coefficients). -/
abbrev src3 (i : Fin 2) : RingDeriv Source3 := varyD (polyCoeffDeriv (seedD i))

/-- Order-3 seed partial derivation on `RawSource3` (lifted to `SeedField`). -/
abbrev outD3 (i : Fin 2) : RingDeriv RawSource3 :=
  varyD (polyCoeffDeriv (liftDerivFrac (seedD i)))

/-- 4-power divisibility transfer along a ring homomorphism. -/
lemma dvd_transfer4 {B : Type} [CommRing B] [IsDomain B]
    (φ : MvPolynomial ι R →+* B)
    (D : RingDeriv (MvPolynomial ι R)) (E : RingDeriv B) {H : B}
    (hD : ∀ P, H ^ 4 * φ (D P) = E (φ P))
    (hz : E H = 0) (hne : H ≠ 0)
    {P : MvPolynomial ι R} {n : ℕ} (h : H ^ n ∣ φ P) :
    H ^ (n - 4) ∣ φ (D P) := by
  by_cases ht : 4 ≤ n
  · rw [← mul_dvd_mul_iff_left (pow_ne_zero 4 hne)]
    rw [hD, ← pow_add, Nat.add_sub_of_le ht]
    exact dvd_diff E hz h
  · simp [Nat.sub_eq_zero_of_le (le_of_not_ge ht)]

/-- Columns of `a^4 * M^{-1}` for the 4x4 lower-triangular Toeplitz jet matrix
`M = [[a,0,0,0],[b,a,0,0],[c,b,a,0],[d,c,b,a]]`. -/
def corner4 (a b c d : R) : Fin 4 → RingDeriv (MvPolynomial (Fin 4) R)
  | ⟨0, _⟩ =>
      plusD (plusD (linD (MvPolynomial.C (a ^ 3)) (partialD 0))
                   (linD (-MvPolynomial.C (a ^ 2 * b)) (partialD 1)))
            (plusD (linD (MvPolynomial.C (a * (b ^ 2 - a * c))) (partialD 2))
                   (linD (-MvPolynomial.C (b ^ 3 - 2 * a * b * c + a ^ 2 * d)) (partialD 3)))
  | ⟨1, _⟩ =>
      plusD (linD (MvPolynomial.C (a ^ 3)) (partialD 1))
            (plusD (linD (-MvPolynomial.C (a ^ 2 * b)) (partialD 2))
                   (linD (MvPolynomial.C (a * (b ^ 2 - a * c))) (partialD 3)))
  | ⟨2, _⟩ =>
      plusD (linD (MvPolynomial.C (a ^ 3)) (partialD 2))
            (linD (-MvPolynomial.C (a ^ 2 * b)) (partialD 3))
  | ⟨3, _⟩ =>
      linD (MvPolynomial.C (a ^ 3)) (partialD 3)

/-- The affine 4-jet forward map on `Fin 4`. -/
def quadMap (a b c d l0 l1 l2 l3 : R) : Fin 4 → MvPolynomial (Fin 4) R
  | ⟨0, _⟩ => MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C l0
  | ⟨1, _⟩ => MvPolynomial.C a * MvPolynomial.X 1 + MvPolynomial.C b * MvPolynomial.X 0 + MvPolynomial.C l1
  | ⟨2, _⟩ => MvPolynomial.C a * MvPolynomial.X 2 + MvPolynomial.C b * MvPolynomial.X 1 +
                MvPolynomial.C c * MvPolynomial.X 0 + MvPolynomial.C l2
  | ⟨3, _⟩ => MvPolynomial.C a * MvPolynomial.X 3 + MvPolynomial.C b * MvPolynomial.X 2 +
                MvPolynomial.C c * MvPolynomial.X 1 + MvPolynomial.C d * MvPolynomial.X 0 + MvPolynomial.C l3

private lemma partialD_apply (i : Fin 4) (f : MvPolynomial (Fin 4) R) :
    partialD i f = MvPolynomial.pderiv i f := rfl

lemma corner4_C (a b c d x : R) (i : Fin 4) :
    corner4 a b c d i (MvPolynomial.C x) = 0 := by
  fin_cases i <;>
    simp [corner4, plusD_eq, linD_eq, partialD_apply, MvPolynomial.pderiv_C]

lemma corner4_quadMap (a b c d l0 l1 l2 l3 : R) (i j : Fin 4) :
    corner4 a b c d i (quadMap a b c d l0 l1 l2 l3 j) =
      if j = i then MvPolynomial.C a ^ 4 else 0 := by
  fin_cases i <;> fin_cases j <;>
    (simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
       ite_true, ite_false, corner4, quadMap, plusD_eq, linD_eq, partialD_apply,
       map_add, map_mul, map_pow, map_sub, map_ofNat, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C,
       MvPolynomial.pderiv_X, Pi.single_apply]
     ring)

/-- Repaired derivation on `MvPolynomial (Fin 4) R` that cancels the `X`-shifts `t0, t1, t2, t3`. -/
def repair4 (D : RingDeriv (MvPolynomial (Fin 4) R))
    (a b c d t0 t1 t2 t3 : R) : RingDeriv (MvPolynomial (Fin 4) R) :=
  plusD (linD (MvPolynomial.C a ^ 4) D)
    (plusD (plusD (linD (-MvPolynomial.C t0) (corner4 a b c d 0))
                  (linD (-MvPolynomial.C t1) (corner4 a b c d 1)))
           (plusD (linD (-MvPolynomial.C t2) (corner4 a b c d 2))
                  (linD (-MvPolynomial.C t3) (corner4 a b c d 3))))

lemma repair4_C (D : RingDeriv (MvPolynomial (Fin 4) R))
    (a b c d t0 t1 t2 t3 x : R) :
    repair4 D a b c d t0 t1 t2 t3 (MvPolynomial.C x) =
      MvPolynomial.C a ^ 4 * D (MvPolynomial.C x) := by
  simp [repair4, plusD_eq, linD_eq, corner4_C]

lemma repair4_quadMap (D : RingDeriv (MvPolynomial (Fin 4) R))
    (a b c d l0 l1 l2 l3 t0 t1 t2 t3 : R)
    (h0 : D (quadMap a b c d l0 l1 l2 l3 0) = MvPolynomial.C t0)
    (h1 : D (quadMap a b c d l0 l1 l2 l3 1) = MvPolynomial.C t1)
    (h2 : D (quadMap a b c d l0 l1 l2 l3 2) = MvPolynomial.C t2)
    (h3 : D (quadMap a b c d l0 l1 l2 l3 3) = MvPolynomial.C t3)
    (j : Fin 4) :
    repair4 D a b c d t0 t1 t2 t3 (quadMap a b c d l0 l1 l2 l3 j) = 0 := by
  fin_cases j
  · simp only [Fin.isValue, Fin.zero_eta, repair4, plusD_eq, linD_eq, h0, corner4_quadMap]
    norm_num; ring
  · simp only [Fin.isValue, Fin.mk_one, repair4, plusD_eq, linD_eq, h1, corner4_quadMap]
    norm_num; ring
  · simp only [Fin.isValue, Fin.reduceFinMk, repair4, plusD_eq, linD_eq, h2, corner4_quadMap]
    norm_num; ring
  · simp only [Fin.isValue, Fin.reduceFinMk, repair4, plusD_eq, linD_eq, h3, corner4_quadMap]
    norm_num; ring

lemma quad_dvd [IsDomain R] {S : Type} [CommRing S]
    (φ : MvPolynomial (Fin 4) S →+* MvPolynomial (Fin 4) R)
    (ψ : S →+* R)
    (D0 : RingDeriv (MvPolynomial (Fin 4) S))
    (D : RingDeriv (MvPolynomial (Fin 4) R))
    (a b c d l0 l1 l2 l3 t0 t1 t2 t3 : R)
    (hφC : ∀ x, φ (MvPolynomial.C x) = MvPolynomial.C (ψ x))
    (hC : ∀ x, φ (D0 (MvPolynomial.C x)) = D (φ (MvPolynomial.C x)))
    (hX0 : ∀ j, D0 (MvPolynomial.X j) = 0)
    (hX : ∀ j, φ (MvPolynomial.X j) = quadMap a b c d l0 l1 l2 l3 j)
    (h0 : D (quadMap a b c d l0 l1 l2 l3 0) = MvPolynomial.C t0)
    (h1 : D (quadMap a b c d l0 l1 l2 l3 1) = MvPolynomial.C t1)
    (h2 : D (quadMap a b c d l0 l1 l2 l3 2) = MvPolynomial.C t2)
    (h3 : D (quadMap a b c d l0 l1 l2 l3 3) = MvPolynomial.C t3)
    (ha : a ≠ 0) (hz : D (MvPolynomial.C a) = 0)
    {P : MvPolynomial (Fin 4) S} {n : ℕ}
    (hv : MvPolynomial.C a ^ n ∣ φ P) :
    MvPolynomial.C a ^ (n - 4) ∣ φ (D0 P) := by
  let E := repair4 D a b c d t0 t1 t2 t3
  apply dvd_transfer4 φ D0 E
  · intro Q
    apply transfer φ D0 E (MvPolynomial.C a ^ 4)
    · intro x
      rw [hC x, hφC x, repair4_C]
    · intro j
      rw [hX0 j, map_zero, mul_zero, hX j]
      exact (repair4_quadMap D a b c d l0 l1 l2 l3 t0 t1 t2 t3 h0 h1 h2 h3 j).symm
  · simp [E, repair4_C, hz]
  · exact MvPolynomial.C_ne_zero.mpr ha
  · exact hv

/-- Order-3 pole-drop theorem: applying a single seed derivative `src3 i` drops the pole order
of `validAt3 H l n P` by at most `4`. -/
lemma validAt3_seed {H : Polynomial L} {l : Polynomial SeedField} {n : ℕ} {P : Source3}
    (hv : validAt3 H l n P) (ha : H ≠ 0) (i : Fin 2) :
    validAt3 H l (n - 4) (src3 i P) := by
  let inc : L →+* SeedField := algebraMap L SeedField
  let a : Polynomial SeedField := H.map inc
  let b : Polynomial SeedField := a.derivative
  let c : Polynomial SeedField := hasse2 a
  let d : Polynomial SeedField := hasse3 a
  let l0 : Polynomial SeedField := l
  let l1 : Polynomial SeedField := l.derivative
  let l2 : Polynomial SeedField := hasse2 l
  let l3 : Polynomial SeedField := hasse3 l
  let δF : RingDeriv SeedField := liftDerivFrac (seedD i)
  let δP : RingDeriv (Polynomial SeedField) := polyCoeffDeriv δF
  have hδF_L : ∀ x : L, δF (inc x) = 0 := fun x => by
    have hinc : inc x = algebraMap SeedPoly SeedField (MvPolynomial.C x) := rfl
    rw [hinc, liftDerivFrac_alg, seedD_const, map_zero]
  have hδP_mapL : ∀ f : Polynomial L, δP (f.map inc) = 0 := fun f => by
    ext k
    rw [polyCoeffDeriv_coeff, Polynomial.coeff_map, hδF_L, Polynomial.coeff_zero]
  have ha0 : δP a = 0 := hδP_mapL H
  have hb0 : δP b = 0 := by
    have hb_eq : b = H.derivative.map inc := Polynomial.derivative_map (p := H) (f := inc)
    rw [hb_eq]; exact hδP_mapL H.derivative
  have hc0 : δP c = 0 := by
    have hc_eq : c = (hasse2 H).map inc := hasse2_map inc H
    rw [hc_eq]; exact hδP_mapL (hasse2 H)
  have hd0 : δP d = 0 := by
    have hd_eq : d = (hasse3 H).map inc := hasse3_map inc H
    rw [hd_eq]; exact hδP_mapL (hasse3 H)
  have hane : a ≠ 0 := by
    intro h0
    exact ha ((Polynomial.map_injective inc (algebraMap L SeedField).injective)
      (by simpa [a] using h0))
  have hv' : (MvPolynomial.C a) ^ n ∣ (forward3Gen H l).toRingHom P := by
    unfold validAt3 at hv
    change (MvPolynomial.C a) ^ n ∣ (forward3Gen H l) P
    rw [← map_pow]; exact hv
  have hφC : ∀ x : Polynomial SeedPoly,
      (forward3Gen H l).toRingHom (MvPolynomial.C x) =
        MvPolynomial.C (Polynomial.mapRingHom (algebraMap SeedPoly SeedField) x) := fun x => by
    change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C x) = _
    rw [MvPolynomial.eval₂Hom_C]; rfl
  have hres := quad_dvd
    (φ := (forward3Gen H l).toRingHom)
    (ψ := Polynomial.mapRingHom (algebraMap SeedPoly SeedField))
    (D0 := src3 i) (D := outD3 i)
    a b c d l0 l1 l2 l3 (δP l0) (δP l1) (δP l2) (δP l3)
    hφC
    (fun x => by
      rw [varyD_C, hφC, hφC, outD3, varyD_C]
      congr 1
      exact (varyD_map (seedD i) (algebraMap SeedPoly SeedField)
        (fun s => liftDerivFrac_alg (seedD i) s) x).symm)
    (fun j => varyD_X _ j)
    (fun j => by
      fin_cases j
      · change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0) = _
        rw [MvPolynomial.eval₂Hom_X']; rfl
      · change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1) = _
        rw [MvPolynomial.eval₂Hom_X']; rfl
      · change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 2) = _
        rw [MvPolynomial.eval₂Hom_X']; rfl
      · change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 3) = _
        rw [MvPolynomial.eval₂Hom_X']; rfl)
    (by simp [quadMap, outD3, (outD3 i).map_add, (outD3 i).leibniz, varyD_C, varyD_X, ha0, δP, δF])
    (by simp [quadMap, outD3, (outD3 i).map_add, (outD3 i).leibniz, varyD_C, varyD_X, ha0, hb0, δP, δF])
    (by simp [quadMap, outD3, (outD3 i).map_add, (outD3 i).leibniz, varyD_C, varyD_X, ha0, hb0, hc0, δP, δF])
    (by simp [quadMap, outD3, (outD3 i).map_add, (outD3 i).leibniz, varyD_C, varyD_X, ha0, hb0, hc0, hd0, δP, δF])
    hane
    (by rw [outD3, varyD_C, ha0, map_zero])
    hv'
  unfold validAt3
  change MvPolynomial.C (a ^ (n - 4)) ∣ (forward3Gen H l).toRingHom (src3 i P)
  rw [map_pow]; exact hres

lemma hasse3_seed (i : Fin 2) (P : Source3) : sourceHasse3 i 1 P = src3 i P := by
  apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a; apply MvPolynomial.ext; intro s
  change coeffAt3 (sourceHasse3 i 1 P) e a s = (((src3 i P).coeff e).coeff a).coeff s
  rw [coeffAt3_sourceHasse3, src3, varyD_coeff, polyCoeffDeriv_coeff]
  change ((s i + 1).choose 1 : L) * (((P.coeff e).coeff a).coeff (s + Finsupp.single i 1)) =
    (MvPolynomial.pderiv i ((P.coeff e).coeff a)).coeff s
  rw [MvPolynomial.coeff_pderiv, Nat.choose_one_right, mul_comm]
  push_cast; rfl

lemma seed3_comm (i j : Fin 2) : Function.Commute (src3 i) (src3 j) := by
  intro P
  change src3 i (src3 j P) = src3 j (src3 i P)
  rw [← hasse3_seed, ← hasse3_seed, ← hasse3_seed, ← hasse3_seed]
  exact sourceHasse3_comm i j 1 1 P

lemma src3_iterate_eq_factorial_smul (i : Fin 2) (r : ℕ) (P : Source3) :
    (src3 i)^[r] P = (r.factorial : L) • sourceHasse3 i r P := by
  induction r with
  | zero =>
    rw [Function.iterate_zero_apply, Nat.factorial_zero, Nat.cast_one, one_smul, sourceHasse3_zero]
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, ← hasse3_seed]
    apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a; apply MvPolynomial.ext; intro s
    have hcoeff_smul : ∀ (c : L) (Q : Source3) (e' : Fin 4 →₀ ℕ) (a' : ℕ) (s' : Fin 2 →₀ ℕ),
        coeffAt3 (c • Q) e' a' s' = c * coeffAt3 Q e' a' s' := fun c Q e' a' s' => by
      simp [coeffAt3, smul_eq_mul]
    change coeffAt3 (sourceHasse3 i 1 ((r.factorial : L) • sourceHasse3 i r P)) e a s =
      coeffAt3 (((r + 1).factorial : L) • sourceHasse3 i (r + 1) P) e a s
    rw [coeffAt3_sourceHasse3, hcoeff_smul, coeffAt3_sourceHasse3, hcoeff_smul,
      coeffAt3_sourceHasse3, Nat.choose_one_right]
    have hs_add : s + Finsupp.single i 1 + Finsupp.single i r = s + Finsupp.single i (r + 1) := by
      ext j
      by_cases hj : j = i
      · subst hj; simp; omega
      · simp [Finsupp.single_eq_of_ne hj]
    have hidx : ((s + Finsupp.single i 1) : Fin 2 →₀ ℕ) i + r = s i + r + 1 := by simp; omega
    have hidx2 : s i + (r + 1) = s i + r + 1 := by omega
    rw [hs_add, hidx, hidx2]
    have hcomb : (s i + 1) * r.factorial * (s i + r + 1).choose r =
        (r + 1).factorial * (s i + r + 1).choose (r + 1) := by
      rw [Nat.factorial_succ]
      have hch2 := Nat.choose_succ_right_eq (s i + r + 1) r
      have hsub : s i + r + 1 - r = s i + 1 := by omega
      rw [hsub] at hch2
      nlinarith
    have hcombL : (((s i + 1 : ℕ) : L) * (r.factorial : L) * ((s i + r + 1).choose r : L)) =
        (((r + 1).factorial : L) * ((s i + r + 1).choose (r + 1) : L)) := by
      have hcast := congr_arg (Nat.cast (R := L)) hcomb
      simpa only [Nat.cast_mul] using hcast
    linear_combination hcombL * coeffAt3 P e a (s + Finsupp.single i (r + 1))

lemma validAt3_smul {H : Polynomial L} {l : Polynomial SeedField} {n : ℕ} {P : Source3}
    (c : L) (hv : validAt3 H l n P) : validAt3 H l n (c • P) := by
  unfold validAt3 at hv ⊢
  rw [map_smul, Algebra.smul_def]
  exact dvd_mul_of_dvd_right hv _

lemma validAt3_of_slice_iterate {h n g : ℕ} {D : PoleData h} {Crt : CRTLift D} {i : Fin 2}
    {P : Source3} (hv : P ∈ singleBlockPoleSliceSpace3 Crt i n g) {r : ℕ} (hr : r ≤ g) :
    validAt3 (D.block i) (singleLift i Crt) n ((src3 i)^[r] P) := by
  rw [src3_iterate_eq_factorial_smul]
  exact validAt3_smul _ (mem_singleBlockPoleSpace3_of_sliceSpace3 Crt i n g hv r hr)

lemma validAt3_of_slice {h n g : ℕ} {D : PoleData h} {Crt : CRTLift D} {i : Fin 2} {P : Source3}
    (hv : P ∈ singleBlockPoleSliceSpace3 Crt i n g) :
    validAt3 (D.block i) (singleLift i Crt) n P := by
  simpa only [Function.iterate_zero_apply] using validAt3_of_slice_iterate hv (Nat.zero_le g)

lemma validAt3_to_pole {h n : ℕ} {D : PoleData h} {Crt : CRTLift D} {i : Fin 2} {P : Source3}
    (hv : validAt3 (D.block i) (singleLift i Crt) n P)
    {z : K} {f : Polynomial K} (hres : MarkResidues D z f) :
    (D.block i) ^ n ∣ evalAt3 P z f := by
  have hm : P ∈ singleBlockPoleSpace3 Crt i n 0 := by
    intro r hr
    rw [Nat.eq_zero_of_le_zero hr, sourceHasse3_zero]
    exact hv
  simpa only [sourceHasse3_zero] using evalAt3_single_pole Crt i hm hres 0 le_rfl

lemma validAt3_seed_pow {H : Polynomial L} {l : Polynomial SeedField} {n : ℕ} {P : Source3}
    (hv : validAt3 H l n P) (ha : H ≠ 0) (i : Fin 2) (a : ℕ) :
    validAt3 H l (n - 4 * a) ((src3 i)^[a] P) := by
  induction a with
  | zero => simpa only [mul_zero, Nat.sub_zero, Function.iterate_zero_apply] using hv
  | succ a ih =>
    rw [Function.iterate_succ_apply', Nat.mul_succ, ← Nat.sub_sub]
    exact validAt3_seed ih ha i

/-- Mixed `(a, b)` seed partial derivative `(∂/∂z_1)^b (∂/∂z_0)^a P` on `Source3`. -/
abbrev mixed3 (a b : ℕ) (P : Source3) : Source3 := (src3 1)^[b] ((src3 0)^[a] P)

lemma keep_slice3 {h n g : ℕ} {D : PoleData h} {Crt : CRTLift D} {i : Fin 2} {P : Source3}
    (hv : P ∈ singleBlockPoleSliceSpace3 Crt i n g) (a : ℕ) :
    (src3 (otherBlock i))^[a] P ∈ singleBlockPoleSliceSpace3 Crt i n g := by
  induction a with
  | zero => exact hv
  | succ a ih =>
    rw [Function.iterate_succ_apply', ← hasse3_seed]
    exact sourceHasse3_other_mem_singleBlockPoleSliceSpace3 Crt i n g 1 ih

lemma validAt3_of_slice_pow {h n g : ℕ} {D : PoleData h} {Crt : CRTLift D} {i : Fin 2}
    {P : Source3} (hv : P ∈ singleBlockPoleSliceSpace3 Crt i n g) (a : ℕ) :
    validAt3 (D.block i) (singleLift i Crt) (n - 4 * (a - g)) ((src3 i)^[a] P) := by
  have hsplit : (src3 i)^[a] P = (src3 i)^[a - g] ((src3 i)^[min a g] P) := by
    rw [← Function.iterate_add_apply, show a - g + min a g = a by omega]
  rw [hsplit]
  exact validAt3_seed_pow (validAt3_of_slice_iterate hv (Nat.min_le_right a g))
    (D.monic i).ne_zero i (a - g)

lemma first_pole3 {h n g : ℕ} {D : PoleData h} {Crt : CRTLift D} {P : Source3}
    (hv : P ∈ singleBlockPoleSliceSpace3 Crt 0 n g) (a b : ℕ) :
    validAt3 (D.block 0) (singleLift 0 Crt) (n - 4 * (a - g)) (mixed3 a b P) := by
  rw [mixed3, (seed3_comm 1 0).iterate_iterate b a P]
  have hkeep : (src3 1)^[b] P ∈ singleBlockPoleSliceSpace3 Crt 0 n g := keep_slice3 (i := 0) hv b
  exact validAt3_of_slice_pow hkeep a

lemma second_pole3 {h n g : ℕ} {D : PoleData h} {Crt : CRTLift D} {P : Source3}
    (hv : P ∈ singleBlockPoleSliceSpace3 Crt 1 n g) (a b : ℕ) :
    validAt3 (D.block 1) (singleLift 1 Crt) (n - 4 * (b - g)) (mixed3 a b P) := by
  have hkeep : (src3 0)^[a] P ∈ singleBlockPoleSliceSpace3 Crt 1 n g := keep_slice3 (i := 1) hv a
  exact validAt3_of_slice_pow hkeep b

lemma mixed3_amb {B J C D A₀ A₁ k W : ℕ} {P : Source3}
    (hP : P ∈ QuadWeightedAmbient B J C D A₀ A₁ k W) (a b : ℕ) :
    mixed3 a b P ∈ QuadWeightedAmbient B J C D A₀ A₁ k W := by
  have each (i : Fin 2) (m : ℕ) (Q : Source3)
      (hq : Q ∈ QuadWeightedAmbient B J C D A₀ A₁ k W) :
      (src3 i)^[m] Q ∈ QuadWeightedAmbient B J C D A₀ A₁ k W := by
    induction m with
    | zero => exact hq
    | succ m ih =>
      rw [Function.iterate_succ_apply', ← hasse3_seed]
      exact sourceHasse3_mem_quadWeightedAmbient i 1 ih
  exact each 1 b _ (each 0 a _ hP)

lemma mixed3_phys {word : I → L} {m : ℕ} {P : Source3}
    (hP : P ∈ physical3 word m) (a b : ℕ) :
    mixed3 a b P ∈ physical3 word m := by
  have each (i : Fin 2) (r : ℕ) (Q : Source3) (hq : Q ∈ physical3 word m) :
      (src3 i)^[r] Q ∈ physical3 word m := by
    induction r with
    | zero => exact hq
    | succ r ih =>
      rw [Function.iterate_succ_apply', ← hasse3_seed]
      exact mem_physical3_sourceHasse3 word m i 1 ih
  exact each 1 b _ (each 0 a _ hP)

end
end SeedPoleDrop4

/-! ### Section 2: Order-3 Specialization, Quartic Contact Lift, Locator Lines (`along3`, `one_order3`, `two_order3`) -/

section Order3Locator

set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

noncomputable section

open K1_13 (Geom Row jet OrderAt atJet shiftJet)
open K1_13_3_1 (line eval_line order_of_locator_lines)
open FrobeniusLocator (locator locator_natDegree locator_monic locator_eval_zero)

/-- Specialize seed variables of `P : Source3` at `(z, z^p)` to get a `Row 4` polynomial over `L[X]`. -/
abbrev specialize3 (P : Source3) (z : K) : Row 4 :=
  MvPolynomial.map (Polynomial.mapRingHom (evalSeedAt z)) P

lemma atJet3_eq (P : Source3) (z : K) (T : Polynomial L) :
    atJet (specialize3 P z) T = atL3 P z T := by
  change MvPolynomial.eval (jet T) (MvPolynomial.map _ P) = _
  rw [MvPolynomial.eval_map]
  have jets : jet T (n := 4) = ![T, T.derivative, hasse2 T, hasse3 T] := by
    funext i
    fin_cases i <;> simp [jet, hasse2, hasse3, Polynomial.hasseDeriv_one]
  rw [jets]
  rfl

/-- Quartic contact lift: if `P ∈ physical3 word m` and `S.eval (nodeL k) = word k`, then
`(X - nodeL k)^m ∣ atL3 P z S`. -/
theorem contact_lift3 {word : I → L} {m : ℕ} {P : Source3} (hP : P ∈ physical3 word m)
    (z : K) (S : Polynomial L) (k : I) (hhit : S.eval (nodeL k) = word k) :
    (Polynomial.X - Polynomial.C (nodeL k)) ^ m ∣ atL3 P z S := by
  let x := nodeL k
  let r := word k
  let t : Polynomial L := Polynomial.X - Polynomial.C x
  let η : Polynomial L := S - Polynomial.C r - t * S.derivative + t ^ 2 * hasse2 S - t ^ 3 * hasse3 S
  have hη : t ^ 4 ∣ η := quartic_remainder_dvd S x r hhit
  let baseEv : Polynomial SeedPoly →+* Polynomial L :=
    Polynomial.eval₂RingHom (Polynomial.C.comp (evalSeedAt z)) t
  let evPhys : Source3 →+* Polynomial L :=
    MvPolynomial.eval₂Hom baseEv ![η, S.derivative, hasse2 S, hasse3 S]
  have hcomp : evPhys (atPhysical3 x r P) = atL3 P z S := by
    have hbase_comp : ∀ q : Polynomial SeedPoly,
        baseEv (Polynomial.eval₂AlgHom (IsScalarTower.toAlgHom L SeedPoly (Polynomial SeedPoly))
          (Polynomial.X (R := SeedPoly) + Polynomial.C (MvPolynomial.C x))
          (fun _ => Commute.all _ _) q) = q.map (evalSeedAt z) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ => simp only [map_add, Polynomial.map_add, hp₁, hp₂]
      | monomial n c =>
        rw [Polynomial.eval₂AlgHom_apply, Polynomial.eval₂_monomial]
        change baseEv (Polynomial.C c * (Polynomial.X + Polynomial.C (MvPolynomial.C x)) ^ n) =
          (Polynomial.monomial n c).map (evalSeedAt z)
        simp only [map_mul, map_pow, map_add, baseEv, Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_C, Polynomial.eval₂_X, RingHom.comp_apply, Polynomial.map_monomial, t]
        have hce : evalSeedAt z (MvPolynomial.C x) = x := by simp [evalSeedAt]
        rw [hce, sub_add_cancel, Polynomial.C_mul_X_pow_eq_monomial]
    have hhom : evPhys.comp (atPhysical3 x r).toRingHom =
        MvPolynomial.eval₂Hom (Polynomial.mapRingHom (evalSeedAt z))
          ![S, S.derivative, hasse2 S, hasse3 S] := by
      apply MvPolynomial.ringHom_ext
      · intro q
        have h1 : atPhysical3 x r (MvPolynomial.C q) =
            MvPolynomial.C (Polynomial.eval₂AlgHom (IsScalarTower.toAlgHom L SeedPoly (Polynomial SeedPoly))
              (Polynomial.X (R := SeedPoly) + Polynomial.C (MvPolynomial.C x))
              (fun _ => Commute.all _ _) q) := by
          simp only [atPhysical3, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.mapAlgHom_apply,
            MvPolynomial.map_C, AlgHom.coe_restrictScalars', MvPolynomial.aeval_C,
            Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul, mul_one]
          rfl
        change evPhys (atPhysical3 x r (MvPolynomial.C q)) = _
        rw [h1]
        simp only [evPhys, MvPolynomial.eval₂Hom_C, Polynomial.coe_mapRingHom]
        exact hbase_comp q
      · intro j
        fin_cases j
        · have h1 : atPhysical3 x r (MvPolynomial.X 0) =
              MvPolynomial.C (Polynomial.C (MvPolynomial.C r)) + MvPolynomial.X 0 +
                MvPolynomial.C (Polynomial.X (R := SeedPoly)) * MvPolynomial.X 1 -
                MvPolynomial.C ((Polynomial.X (R := SeedPoly)) ^ 2) * MvPolynomial.X 2 +
                MvPolynomial.C ((Polynomial.X (R := SeedPoly)) ^ 3) * MvPolynomial.X 3 := by
            simp [atPhysical3]
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, MvPolynomial.eval₂Hom_X',
            Matrix.cons_val_zero]
          change evPhys (atPhysical3 x r (MvPolynomial.X 0)) = S
          rw [h1]
          simp only [evPhys, map_sub, map_add, map_mul, map_pow, MvPolynomial.eval₂Hom_C,
            MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            baseEv, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X,
            RingHom.comp_apply, η]
          have hcr : evalSeedAt z (MvPolynomial.C r) = r := by simp [evalSeedAt]
          rw [hcr]; ring
        · simp [atPhysical3, evPhys]
        · simp [atPhysical3, evPhys]
        · simp [atPhysical3, evPhys]
    exact RingHom.congr_fun hhom P
  rw [← hcomp]
  let Q := atPhysical3 x r P
  change t ^ m ∣ evPhys Q
  rw [Q.as_sum, map_sum]
  apply Finset.dvd_sum
  intro e _
  change t ^ m ∣ MvPolynomial.eval₂Hom baseEv ![η, S.derivative, hasse2 S, hasse3 S]
    (MvPolynomial.monomial e (Q.coeff e))
  rw [MvPolynomial.eval₂Hom_monomial]
  have he : baseEv (Q.coeff e) = ∑ a ∈ (Q.coeff e).support,
      Polynomial.C (evalSeedAt z ((Q.coeff e).coeff a)) * t ^ a := by
    dsimp only [baseEv]
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum]
    rfl
  rw [he, Finset.sum_mul]
  apply Finset.dvd_sum
  intro a _
  by_cases hlt : a + 4 * e 0 < m
  · have hzero : (Q.coeff e).coeff a = 0 := by
      apply MvPolynomial.ext
      intro u
      simpa [coeffAt3, Q] using hP k e a u hlt
    simp [hzero]
  · have hge : m ≤ a + 4 * e 0 := by omega
    have hprod : t ^ (4 * e 0) ∣
        e.prod (fun j n => (![η, S.derivative, hasse2 S, hasse3 S] j) ^ n) := by
      rw [Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [pow_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (pow_dvd_pow_of_dvd hη (e 0)) _) _) _
    have hmul : t ^ (a + 4 * e 0) ∣
        Polynomial.C (evalSeedAt z ((Q.coeff e).coeff a)) * t ^ a *
          e.prod (fun j n => (![η, S.derivative, hasse2 S, hasse3 S] j) ^ n) := by
      rw [pow_add, mul_assoc]
      exact dvd_mul_of_dvd_right (mul_dvd_mul_left (t ^ a) hprod) _
    exact (pow_dvd_pow t hge).trans hmul

lemma spread3 (k : ℕ) (hk : 3 ≤ k) (e : Fin 4 →₀ ℕ) :
    (∑ i ∈ e.support, (k - i.val) * e i) + quadJetOrder e = quadGrade e * k := by
  change e.sum (fun i a => (k - i.val) * a) + _ = _
  rw [Finsupp.sum_fintype _ _ (by intro i; simp), Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.sub_zero, quadJetOrder, quadGrade]
  have h1 := Nat.sub_add_cancel (show 1 ≤ k by omega)
  have h2 := Nat.sub_add_cancel (show 2 ≤ k by omega)
  have h3 := Nat.sub_add_cancel hk
  have hv3 : (3 : Fin 4).val = 3 := rfl
  rw [hv3]
  nlinarith [congrArg (fun x => x * e 1) h1, congrArg (fun x => x * e 2) h2,
    congrArg (fun x => x * e 3) h3]

lemma degree_row3 {B J C D A₀ A₁ k W : ℕ} {P : Source3}
    (hP : P ∈ QuadWeightedAmbient B J C D A₀ A₁ k W) (hk : 3 ≤ k)
    (z : K) (e : Fin 4 →₀ ℕ) (he : e ∈ (specialize3 P z).support) :
    ((specialize3 P z).coeff e).natDegree + ∑ i ∈ e.support, (k - i.val) * e i ≤ W - 1 := by
  rw [MvPolynomial.mem_support_iff, specialize3, MvPolynomial.coeff_map, Polynomial.coe_mapRingHom] at he
  rw [specialize3, MvPolynomial.coeff_map, Polynomial.coe_mapRingHom]
  set d0 := ((P.coeff e).map (evalSeedAt z)).natDegree
  have hnz : ((P.coeff e).map (evalSeedAt z)).coeff d0 ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr he
  rw [Polynomial.coeff_map] at hnz
  have hne : (P.coeff e).coeff d0 ≠ 0 := fun h => hnz (by rw [h, map_zero])
  obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hne
  have hel : QuadBox B J C D e ∧ RectParam A₀ A₁ s ∧ d0 + k * quadGrade e < W + quadJetOrder e := by
    by_contra hnot
    exact MvPolynomial.mem_support_iff.mp hs (hP e d0 s hnot)
  have hb := hel.2.2
  have hsp := spread3 k hk e
  have hcomm : k * quadGrade e = quadGrade e * k := mul_comm _ _
  omega

private def LineBound3 (τ : ℕ) (F : Polynomial (Polynomial Geom)) (b : ℕ) : Prop :=
  ∀ j, (F.coeff j).natDegree ≤ b + τ * j

private theorem lineBound3_mul {τ : ℕ} {F G : Polynomial (Polynomial Geom)} {a b : ℕ}
    (hF : LineBound3 τ F a) (hG : LineBound3 τ G b) : LineBound3 τ (F * G) (a + b) := by
  intro j
  rw [Polynomial.coeff_mul]
  apply natDegree_sum_le_of_forall_le
  intro ij hij
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  refine natDegree_mul_le.trans ((Nat.add_le_add (hF ij.1) (hG ij.2)).trans ?_)
  rw [← hsum, Nat.mul_add]
  omega

private theorem lineBound3_C {τ : ℕ} (f : Polynomial Geom) {a : ℕ} (hf : f.natDegree ≤ a) :
    LineBound3 τ (Polynomial.C f) a := by
  intro j
  by_cases h : j = 0
  · simpa [h] using hf
  · simp [Polynomial.coeff_C, h]

private theorem lineBound3_prod {τ : ℕ} {ι : Type*} (A : Finset ι)
    (f : ι → Polynomial (Polynomial Geom)) (b : ι → ℕ)
    (hf : ∀ i ∈ A, LineBound3 τ (f i) (b i)) :
    LineBound3 τ (∏ i ∈ A, f i) (∑ i ∈ A, b i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using lineBound3_C (τ := τ) (1 : Polynomial Geom) (a := 0) (by simp)
  | insert i A hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact lineBound3_mul (hf i (Finset.mem_insert_self _ _))
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private theorem lineBound3_pow {τ : ℕ} {f : Polynomial (Polynomial Geom)} {b : ℕ}
    (hf : LineBound3 τ f b) (n : ℕ) : LineBound3 τ (f ^ n) (b * n) := by
  induction n with
  | zero => simpa using lineBound3_C (τ := τ) (1 : Polynomial Geom) (a := 0) (by simp)
  | succ n ih =>
    rw [pow_succ, Nat.mul_succ]
    exact lineBound3_mul ih hf

theorem line_degree3 {τ k : ℕ} (hk : 3 ≤ k) (Q : Row 4) (T U : Polynomial Geom) (t : ℕ)
    (hQ : ∀ a ∈ Q.support, (Q.coeff a).natDegree + ∑ i ∈ a.support, (k - i.val) * a i ≤ t)
    (hT : T.natDegree ≤ k) (hU : U.natDegree ≤ k + τ) (j : ℕ) :
    ((line Q T U).coeff j).natDegree ≤ t + τ * j := by
  let b (i : Fin 4) : ℕ := k - i.val
  let F (i : Fin 4) : Polynomial (Polynomial Geom) :=
    Polynomial.C (K1_13.jet T i) + Polynomial.C (K1_13.jet U i) * Polynomial.X
  have hF (i : Fin 4) : LineBound3 τ (F i) (b i) := by
    intro j0
    have ht : (K1_13.jet T i).natDegree ≤ b i :=
      (natDegree_hasseDeriv_le T i.val).trans (Nat.sub_le_sub_right hT _)
    have hu : (K1_13.jet U i).natDegree ≤ b i + τ := by
      refine (natDegree_hasseDeriv_le U i.val).trans ((Nat.sub_le_sub_right hU _).trans ?_)
      have hi := i.isLt
      change k + τ - i.val ≤ (k - i.val) + τ
      omega
    change ((F i).coeff j0).natDegree ≤ b i + τ * j0
    rw [show F i = _ from rfl, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
    by_cases h0 : j0 = 0
    · simpa [h0] using ht
    · by_cases h1 : j0 = 1
      · simpa [h1] using hu
      · simp [h0, h1]
  unfold line
  rw [MvPolynomial.eval₂_eq, Polynomial.finsetSum_coeff]
  apply natDegree_sum_le_of_forall_le
  intro a ha
  have hterm := lineBound3_mul (lineBound3_C (Q.coeff a) le_rfl)
    (lineBound3_prod a.support (fun i => F i ^ a i) (fun i => b i * a i)
      (fun i _ => lineBound3_pow (hF i) (a i))) j
  exact hterm.trans (Nat.add_le_add_right (hQ a ha) _)

lemma loss_degree3 {B J C D A₀ A₁ k W τ : ℕ} {P : Source3}
    (hP : P ∈ QuadWeightedAmbient B J C D A₀ A₁ k W) (hk : 3 ≤ k)
    (hW : 0 < W) (z : K) {T U : Polynomial L} (hT : T.natDegree ≤ k)
    (hU : U.natDegree ≤ k + τ) (j : ℕ) :
    ((line (specialize3 P z) T U).coeff j).natDegree < W + τ * j := by
  have hq := line_degree3 hk _ T U (W - 1) (degree_row3 hP hk z) hT hU j
  omega

/-- Master Order-3 locator-line theorem: turns physical contacts + shifted pole divisibility into
`OrderAt (specialize3 P z) (liftPoly f) (m + 1)`. Note `T + H.natDegree + 3 ≤ k + τ` (since
`Row 4` locator directions have degree `≤ 3`). -/
theorem along3 {B J C D A₀ A₁ k W m τ : ℕ} {P : Source3}
    {word : I → L} {S T : ℕ} {z : K} {f : Polynomial K}
    (hP : P ∈ QuadWeightedAmbient B J C D A₀ A₁ k W) (hk : 3 ≤ k)
    (hW : 0 < W) (hp : P ∈ physical3 word S) (hdeg : (liftPoly f).natDegree ≤ k)
    (hits : Finset I) (hcard : T ≤ hits.card)
    (hhits : ∀ j ∈ hits, (liftPoly f).eval (nodeL j) = word j)
    {H Bpole : Polynomial L} (hH : H ≠ 0) (hB : Bpole ≠ 0)
    (hnode : ∀ j, Bpole.eval (nodeL j) ≠ 0)
    (hPole : ∀ F, H ∣ F - liftPoly f → Bpole ∣ atL3 P z F)
    (hsize : T + H.natDegree + 3 ≤ k + τ)
    (hcost : W + τ * m ≤ S * T + Bpole.natDegree) :
    OrderAt (specialize3 P z) (liftPoly f) (m + 1) := by
  obtain ⟨A, hsub, hcardA⟩ := Finset.exists_subset_card_eq hcard
  let R := locator nodeL A
  have hR : R ≠ 0 := (locator_monic nodeL A).ne_zero
  apply order_of_locator_lines _ _ (R * H) (mul_ne_zero hR hH)
  intro V hV j hj
  let U := R * H * V
  let F := line (specialize3 P z) (liftPoly f) U
  have hU : U.natDegree ≤ k + τ := by
    have hlen : R.natDegree = T := (locator_natDegree _ _).trans hcardA
    exact Polynomial.natDegree_mul_le.trans (by
      rw [Polynomial.natDegree_mul hR hH, hlen]
      omega)
  have hA (i : I) (hi : i ∈ A) :
      (Polynomial.X - Polynomial.C (nodeL i)) ^ S ∣ F.coeff j := by
    apply P0_9_4.coeff_contact F _ _
    intro c
    rw [show F = _ from rfl, eval_line, atJet3_eq]
    apply contact_lift3 hp
    have hzero : R.eval (nodeL i) = 0 := locator_eval_zero nodeL A i hi
    simp only [Polynomial.eval_add, Polynomial.eval_smul, U, Polynomial.eval_mul, hzero, zero_mul,
      smul_zero, add_zero]
    exact hhits i (hsub hi)
  have hpole : Bpole ∣ F.coeff j := by
    apply coeff_dvd F hB
    intro c
    rw [show F = _ from rfl, eval_line, atJet3_eq]
    apply hPole
    rw [add_sub_cancel_left, Polynomial.smul_eq_C_mul]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  change F.coeff j = 0
  by_contra hne
  have hjm : j ≤ m := Nat.le_of_lt_succ hj
  have hlt : (F.coeff j).natDegree < S * T + Bpole.natDegree :=
    (loss_degree3 hP hk hW z hdeg hU j).trans_le
      ((Nat.add_le_add_left (Nat.mul_le_mul_left τ hjm) W).trans hcost)
  obtain ⟨q, hq⟩ := hpole
  have hnq : q ≠ 0 := fun e => hne (by rw [hq, e, mul_zero])
  rw [hq, Polynomial.natDegree_mul hB hnq] at hlt
  have hinj : Function.Injective nodeL := (algebraMap K L).injective.comp node.injective
  apply hnq
  apply K1_11.eq_zero_of_many_contacts A nodeL hinj S
  · intro i hi
    have cop : IsCoprime (Polynomial.X - Polynomial.C (nodeL i)) Bpole :=
      (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr (by
        rw [Polynomial.dvd_iff_isRoot]; exact hnode i)
    exact cop.pow_left.dvd_of_dvd_mul_left (hq ▸ hA i hi)
  · rw [hcardA]; omega

/-- Single-pole Order-3 vanishing order: derivatives inside the Plucker window `a ≤ g` suffer zero
pole drop, and derivatives beyond `g` drop the pole order by `4 * h * (a - g)`. -/
theorem one_order3 {B J C D A₀ A₁ k W m τ h a g n v : ℕ} {P : Source3}
    {word : I → L} {S T : ℕ} {z : K} {f : Polynomial K}
    {Dpole : PoleData h} {Crt : CRTLift Dpole}
    (hP : P ∈ QuadWeightedAmbient B J C D A₀ A₁ k W) (hk : 3 ≤ k)
    (hW : 0 < W) (hp : P ∈ physical3 word S) (hdeg : (liftPoly f).natDegree ≤ k)
    (hits : Finset I) (hcard : T ≤ hits.card)
    (hhits : ∀ j ∈ hits, (liftPoly f).eval (nodeL j) = word j)
    (hres : MarkResidues Dpole z f) (hnode : ∀ i j, (Dpole.block i).eval (nodeL j) ≠ 0)
    (h0 : P ∈ singleBlockPoleSliceSpace3 Crt 0 n g)
    (hsize : T + h + 3 ≤ k + τ)
    (hbase : W + v ≤ S * T + h * n)
    (hcost : τ * m + 4 * h * (a - g) ≤ v) :
    OrderAt (specialize3 (mixed3 a 0 P) z) (liftPoly f) (m + 1) := by
  have m0 := (Dpole.monic 0).ne_zero
  apply along3 (τ := τ) (mixed3_amb hP a 0) hk hW (mixed3_phys hp a 0) hdeg hits hcard hhits
    m0 (pow_ne_zero (n - 4 * (a - g)) m0)
  · intro j
    rw [Polynomial.eval_pow]
    exact pow_ne_zero _ (hnode 0 j)
  · exact fun F hF => shifted_pole3 Crt 0 (first_pole3 h0 a 0) hres F hF
  · rw [Dpole.degree 0]; exact hsize
  · rw [Polynomial.natDegree_pow, Dpole.degree 0]
    have hw : h * n ≤ (n - 4 * (a - g)) * h + 4 * h * (a - g) := by
      nlinarith [Nat.mul_le_mul_right h (show n ≤ (n - 4 * (a - g)) + 4 * (a - g) by omega)]
    omega

/-- Two-pole Order-3 vanishing order: derivatives inside the Plucker window `(a ≤ g₀, b ≤ g₁)`
suffer zero pole drop, and excess derivatives drop total pole order by `4 * h * ((a - g₀) + (b - g₁))`. -/
theorem two_order3 {B J C D A₀ A₁ k W m τ h a b g₀ g₁ n v : ℕ} {P : Source3}
    {word : I → L} {S T : ℕ} {z : K} {f : Polynomial K}
    {Dpole : PoleData h} {Crt : CRTLift Dpole}
    (hP : P ∈ QuadWeightedAmbient B J C D A₀ A₁ k W) (hk : 3 ≤ k)
    (hW : 0 < W) (hp : P ∈ physical3 word S) (hdeg : (liftPoly f).natDegree ≤ k)
    (hits : Finset I) (hcard : T ≤ hits.card)
    (hhits : ∀ j ∈ hits, (liftPoly f).eval (nodeL j) = word j)
    (hres : MarkResidues Dpole z f) (hnode : ∀ i j, (Dpole.block i).eval (nodeL j) ≠ 0)
    (h0 : P ∈ singleBlockPoleSliceSpace3 Crt 0 n g₀)
    (h1 : P ∈ singleBlockPoleSliceSpace3 Crt 1 n g₁)
    (hsize : T + 2 * h + 3 ≤ k + τ)
    (hbase : W + v ≤ S * T + 2 * h * n)
    (hcost : τ * m + 4 * h * ((a - g₀) + (b - g₁)) ≤ v) :
    OrderAt (specialize3 (mixed3 a b P) z) (liftPoly f) (m + 1) := by
  have m0 := (Dpole.monic 0).ne_zero
  have m1 := (Dpole.monic 1).ne_zero
  let H := Dpole.block 0 * Dpole.block 1
  let Bpole := Dpole.block 0 ^ (n - 4 * (a - g₀)) * Dpole.block 1 ^ (n - 4 * (b - g₁))
  apply along3 (τ := τ) (H := H) (Bpole := Bpole) (mixed3_amb hP a b) hk hW (mixed3_phys hp a b) hdeg hits hcard hhits
    (mul_ne_zero m0 m1) (mul_ne_zero (pow_ne_zero (n - 4 * (a - g₀)) m0) (pow_ne_zero (n - 4 * (b - g₁)) m1))
  · intro j
    dsimp only [Bpole]
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_pow]
    exact mul_ne_zero (pow_ne_zero (n - 4 * (a - g₀)) (hnode 0 j)) (pow_ne_zero (n - 4 * (b - g₁)) (hnode 1 j))
  · intro F hF
    have hd0 : Dpole.block 0 ^ (n - 4 * (a - g₀)) ∣ atL3 (mixed3 a b P) z F :=
      shifted_pole3 Crt 0 (first_pole3 h0 a b) hres F (dvd_trans (dvd_mul_right _ _) hF)
    have hd1 : Dpole.block 1 ^ (n - 4 * (b - g₁)) ∣ atL3 (mixed3 a b P) z F :=
      shifted_pole3 Crt 1 (second_pole3 h1 a b) hres F (dvd_trans (dvd_mul_left _ _) hF)
    have hcop : IsCoprime (Dpole.block 0 ^ (n - 4 * (a - g₀))) (Dpole.block 1 ^ (n - 4 * (b - g₁))) :=
      Dpole.coprime.pow
    exact hcop.mul_dvd hd0 hd1
  · dsimp only [H]
    rw [Polynomial.natDegree_mul m0 m1, Dpole.degree 0, Dpole.degree 1]
    omega
  · dsimp only [Bpole]
    rw [Polynomial.natDegree_mul (pow_ne_zero (n - 4 * (a - g₀)) m0) (pow_ne_zero (n - 4 * (b - g₁)) m1),
      Polynomial.natDegree_pow, Polynomial.natDegree_pow, Dpole.degree 0, Dpole.degree 1]
    have hw0 : h * n ≤ (n - 4 * (a - g₀)) * h + 4 * h * (a - g₀) := by
      nlinarith [Nat.mul_le_mul_right h (show n ≤ (n - 4 * (a - g₀)) + 4 * (a - g₀) by omega)]
    have hw1 : h * n ≤ (n - 4 * (b - g₁)) * h + 4 * h * (b - g₁) := by
      nlinarith [Nat.mul_le_mul_right h (show n ≤ (n - 4 * (b - g₁)) + 4 * (b - g₁) by omega)]
    have h2 : 2 * h * n = h * n + h * n := by ring
    have h4 : 4 * h * ((a - g₀) + (b - g₁)) = 4 * h * (a - g₀) + 4 * h * (b - g₁) := by ring
    linarith

end
end Order3Locator

/-! ### Section 3: Order-3 `Poly6` / `Jets6` Contact Bridge (`entry6`, `dense6`, `Window6`, `has_window6`) -/

section Poly6Bridge

set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

noncomputable section

open K1_13 (Geom Row jet OrderAt atJet shiftJet)

/-- Coordinate step weight in `Jets6`: jet coords `0..3` `(Y, Z, E, W)` have weight `e`;
parameter coords `4, 5` `(z, v)` have weight `1`. -/
def stepWt6 (e : ℕ) (t : Fin 6) : ℕ := if t.val < 4 then e else 1

/-- Total step weight of a derivative word `w : List (Fin 6)`. -/
def wordWt6 (e : ℕ) (w : List (Fin 6)) : ℕ := (w.map (stepWt6 e)).sum

/-- Iterated partial derivative along a coordinate word in `Jets6`. -/
def iterateD6 : List (Fin 6) → Jets6 → Jets6
  | [], p => p
  | t :: w, p => MvPolynomial.pderiv t (iterateD6 w p)

lemma wordWt6_append (e : ℕ) (w w' : List (Fin 6)) :
    wordWt6 e (w ++ w') = wordWt6 e w + wordWt6 e w' := by
  simp [wordWt6, List.map_append, List.sum_append]

lemma iterateD6_append (w w' : List (Fin 6)) (f : Jets6) :
    iterateD6 (w ++ w') f = iterateD6 w (iterateD6 w' f) := by
  induction w with
  | nil => rfl
  | cons t w ih => simp [iterateD6, ih]

/-- Mixed `(a, b)` parameter partial derivative `(∂/∂v)^b (∂/∂z)^a` on `Jets6`. -/
def mix6 (a b : ℕ) (f : Jets6) : Jets6 :=
  (MvPolynomial.pderiv (5 : Fin 6))^[b] ((MvPolynomial.pderiv (4 : Fin 6))^[a] f)

lemma commute6 (i j : Fin 6) :
    Function.Commute (MvPolynomial.pderiv (R := BaseField) i) (MvPolynomial.pderiv j) := by
  intro f
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p k hp =>
    simp only [MvPolynomial.pderiv_mul, map_add, MvPolynomial.pderiv_X, Pi.single_apply]
    by_cases hki : k = i <;> by_cases hkj : k = j
    · subst hki; subst hkj; simp
    · subst hki; simp [hkj, hp]
    · subst hkj; simp [hki, hp]
    · simp [hki, hkj, hp]

lemma z_mix6 (a b : ℕ) (f : Jets6) :
    MvPolynomial.pderiv (4 : Fin 6) (mix6 a b f) = mix6 (a + 1) b f := by
  unfold mix6
  rw [(commute6 4 5).iterate_right b, ← Function.iterate_succ_apply' (MvPolynomial.pderiv (4 : Fin 6)) a f]

lemma v_mix6 (a b : ℕ) (f : Jets6) :
    MvPolynomial.pderiv (5 : Fin 6) (mix6 a b f) = mix6 a (b + 1) f := by
  unfold mix6
  rw [← Function.iterate_succ_apply' (MvPolynomial.pderiv (5 : Fin 6)) b]

lemma dmix6 (i : Fin 6) (a b : ℕ) (f : Jets6) :
    MvPolynomial.pderiv i (mix6 a b f) = mix6 a b (MvPolynomial.pderiv i f) := by
  unfold mix6
  rw [(commute6 i 5).iterate_right b, (commute6 i 4).iterate_right a]

/-- Lift a `Poly6` ideal into `Jets6` via `pack6 BaseField`. -/
def liftIdeal6 (I : Ideal Poly6) : Ideal Jets6 :=
  I.map (pack6 BaseField).toRingHom

lemma mem_pack6 {I : Ideal Poly6} {f : Poly6} :
    pack6 BaseField f ∈ liftIdeal6 I ↔ f ∈ I := by
  constructor
  · intro hf
    have hcomap := Ideal.comap_map_of_bijective (pack6 BaseField).toRingHom
      (pack6 BaseField).bijective (I := I)
    rw [← hcomap]; exact hf
  · exact Ideal.mem_map_of_mem _

/-- The Order-3 evaluation ideal `mark6 M F γ : Ideal Poly6` of a family member `γ`. -/
def mark6 {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A M Γ) (γ : K) : Ideal Poly6 :=
  RingHom.ker ((MvPolynomial.aeval (jetPoint5 M F γ)).toRingHom.comp specFrob6)

lemma mark6_isPrime {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A M Γ) (γ : K) : (mark6 M F γ).IsPrime :=
  RingHom.ker_isPrime _

/-- Order-3 dense system `dense6 M F A C b e m ⊆ Poly6`: polynomials of `Size6 f C b` whose
weighted derivatives of weight `≤ m` vanish at every `mark6 M F γ` (`γ ∈ A`). -/
def dense6 {h A_fam : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A_fam M Γ) (A : Finset K) (C : Class5) (b e m : ℕ) : Set Poly6 :=
  {f | Size6 f C b ∧
    ∀ γ ∈ A, ∀ w : List (Fin 6), wordWt6 e w ≤ m →
      iterateD6 w (pack6 BaseField f) ∈ liftIdeal6 (mark6 M F γ)}

/-- Image of `P : Source3` inside `Jets6`. -/
abbrev entry6 (P : Source3) : Jets6 := pack6 BaseField (sourceToPoly6 P)

lemma hasseZ5_one_eq_pderiv (g : Poly5s) : hasseZ5 1 g = MvPolynomial.pderiv (4 : Fin 5) g := by
  ext m
  rw [coeff_hasseZ5, MvPolynomial.coeff_pderiv, Nat.choose_one_right, mul_comm]
  push_cast; rfl

lemma pack6_hasseZ6_one (H : Poly6) :
    MvPolynomial.pderiv (4 : Fin 6) (pack6 BaseField H) = pack6 BaseField (hasseZ6 1 H) := by
  induction H using Polynomial.induction_on' with
  | add f g hf hg =>
    have hadd : hasseZ6 1 (f + g) = hasseZ6 1 f + hasseZ6 1 g := by
      apply Polynomial.ext; intro j
      rw [coeff_hasseZ6, Polynomial.coeff_add, Polynomial.coeff_add, coeff_hasseZ6, coeff_hasseZ6,
        hasseZ5_add]
    rw [map_add, map_add, hf, hg, hadd, map_add]
  | monomial n c =>
    have hmon : hasseZ6 1 (Polynomial.monomial n c) = Polynomial.monomial n (hasseZ5 1 c) := by
      apply Polynomial.ext; intro j
      rw [coeff_hasseZ6, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
      simp only [Finsupp.single_apply]
      split_ifs
      · rfl
      · ext m; simp [coeff_hasseZ5]
    rw [hmon, ← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
    rw [map_mul (pack6 BaseField), map_pow (pack6 BaseField), pack6_C, pack6_X,
      map_mul (pack6 BaseField), map_pow (pack6 BaseField), pack6_C, pack6_X]
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_X_of_ne (by decide : (5 : Fin 6) ≠ 4),
      mul_zero, mul_zero, add_zero,
      show (4 : Fin 6) = Fin.castSucc (4 : Fin 5) from rfl,
      MvPolynomial.pderiv_rename (Fin.castSucc_injective 5), hasseZ5_one_eq_pderiv]

lemma pack6_hasseV6_one (H : Poly6) :
    MvPolynomial.pderiv (5 : Fin 6) (pack6 BaseField H) =
      pack6 BaseField (Polynomial.hasseDeriv 1 H) := by
  rw [Polynomial.hasseDeriv_one]
  induction H using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, hf, hg, Polynomial.derivative_add, map_add]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.derivative_C_mul_X_pow]
    rw [map_mul (pack6 BaseField), map_pow (pack6 BaseField), pack6_C, pack6_X,
      MvPolynomial.pderiv_mul]
    have hC0 : MvPolynomial.pderiv (5 : Fin 6) (MvPolynomial.rename Fin.castSucc c) = 0 := by
      induction c using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p k hp =>
        rw [map_mul, MvPolynomial.rename_X, MvPolynomial.pderiv_mul, hp,
          show (5 : Fin 6) = Fin.last 5 from rfl,
          MvPolynomial.pderiv_X_of_ne (Fin.castSucc_ne_last k), mul_zero, zero_mul, add_zero]
    rw [hC0, zero_mul, zero_add, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one,
      map_mul (pack6 BaseField), pack6_C, map_mul, map_natCast, map_pow (pack6 BaseField), pack6_X]
    ring

lemma label_z6 (P : Source3) : MvPolynomial.pderiv (4 : Fin 6) (entry6 P) = entry6 (src3 0 P) := by
  rw [entry6, pack6_hasseZ6_one, ← sourceToPoly6_hasseZ, hasse3_seed]

lemma label_v6 (P : Source3) : MvPolynomial.pderiv (5 : Fin 6) (entry6 P) = entry6 (src3 1 P) := by
  rw [entry6, pack6_hasseV6_one, ← sourceToPoly6_hasseV, hasse3_seed]

/-- Embedding of the 4 jet coordinates `Fin 4` into `Fin 6` (slots `0..3`). -/
def head4 (i : Fin 4) : Fin 6 := i.castSucc.castSucc

lemma on_seed6 (i : Fin 4) (u : SeedPoly) :
    MvPolynomial.pderiv (head4 i) (pack6 BaseField (seedToPoly6 u)) = 0 := by
  induction u using MvPolynomial.induction_on with
  | C c => simp [seedToPoly6, pack6_C]
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg, add_zero]
  | mul_X f j hf =>
    have he : MvPolynomial.pderiv (head4 i) (pack6 BaseField (seedToPoly6 (MvPolynomial.X j))) = 0 := by
      fin_cases j <;> fin_cases i <;>
        simp [seedToPoly6, pack6_X, pack6_C, head4, MvPolynomial.pderiv_X]
    rw [map_mul, map_mul, MvPolynomial.pderiv_mul, hf, he]
    simp

lemma on_coefficient6 (i : Fin 4) (v : Polynomial SeedPoly) :
    MvPolynomial.pderiv (head4 i) (pack6 BaseField (polySeedToPoly6 v)) = 0 := by
  induction v using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg, add_zero]
  | monomial m r =>
    have hc : polySeedToPoly6 (Polynomial.C r) = seedToPoly6 r := by simp [polySeedToPoly6]
    have hx : polySeedToPoly6 Polynomial.X =
        Polynomial.C (MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X)) := by
      simp [polySeedToPoly6]
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, hc, hx, map_mul, map_pow,
      MvPolynomial.pderiv_mul, on_seed6, pack6_C]
    simp [MvPolynomial.pderiv_pow]

lemma head_entry6 (j : Fin 4) : entry6 (MvPolynomial.X j) = MvPolynomial.X (head4 j) := by
  fin_cases j <;> simp [entry6, head4, sourceToPoly6, pack6_C]

lemma head_partial6 (i : Fin 4) (P : Source3) :
    MvPolynomial.pderiv (head4 i) (entry6 P) = entry6 (MvPolynomial.pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simpa [entry6, sourceToPoly6] using on_coefficient6 i r
  | add f g hf hg =>
    unfold entry6 at *
    rw [map_add, map_add, map_add, map_add, map_add, map_add, hf, hg]
  | mul_X f j hf =>
    have he : MvPolynomial.pderiv (head4 i) (entry6 (MvPolynomial.X j)) =
        entry6 (MvPolynomial.pderiv i (MvPolynomial.X j)) := by
      rw [head_entry6]
      by_cases h : j = i
      · subst j; simp [entry6]
      have hj : head4 j ≠ head4 i :=
        fun eq => h (Fin.castSucc_injective 4 (Fin.castSucc_injective 5 eq))
      rw [MvPolynomial.pderiv_X_of_ne h, MvPolynomial.pderiv_X_of_ne hj]
      simp [entry6]
    unfold entry6 at *
    rw [map_mul, map_mul, MvPolynomial.pderiv_mul, hf, he, MvPolynomial.pderiv_mul, map_add,
      map_add, map_mul, map_mul, map_mul, map_mul]

lemma entry6_steps (P : Source3) (a b : ℕ) :
    entry6 (mixed3 a b P) = mix6 a b (entry6 P) := by
  induction b with
  | zero =>
    simp only [mixed3, mix6, Function.iterate_zero_apply]
    induction a with
    | zero => rfl
    | succ a ha => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ha, label_z6]
  | succ b hb =>
    rw [← v_mix6, ← hb, label_v6]
    simp [mixed3, Function.iterate_succ_apply']

private def shiftMap4 (S : Polynomial Geom) : Row 4 →+* Row 4 :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i => MvPolynomial.X i + MvPolynomial.C (jet S i))

private theorem shift_partial4 (S : Polynomial Geom) (i : Fin 4) (P : Row 4) :
    shiftJet (MvPolynomial.pderiv i P) S = MvPolynomial.pderiv i (shiftJet P S) := by
  classical
  change shiftMap4 S (MvPolynomial.pderiv i P) = MvPolynomial.pderiv i (shiftMap4 S P)
  induction P using MvPolynomial.induction_on with
  | C c => simp [shiftMap4]
  | add P Q hP hQ => simp [map_add, hP, hQ]
  | mul_X P j ih =>
    rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, ih, map_mul, MvPolynomial.pderiv_mul]
    by_cases hj : j = i
    · subst j; simp [shiftMap4, map_add]
    · simp [shiftMap4, map_add, MvPolynomial.pderiv_X_of_ne hj]

private theorem atJet4_eq_shift_constant (P : Row 4) (S : Polynomial Geom) :
    atJet P S = (shiftJet P S).coeff 0 := by
  let f := MvPolynomial.C (σ := Fin 4) (R := Polynomial Geom)
  let g : Fin 4 → Row 4 := fun i => MvPolynomial.X i + MvPolynomial.C (jet S i)
  change (MvPolynomial.eval (jet S)) P =
    (MvPolynomial.constantCoeff.comp (MvPolynomial.eval₂Hom f g)) P
  congr 1
  ext <;> simp [f, g]

theorem orderAt4_vanishes {P : Row 4} {S : Polynomial Geom} {l : ℕ}
    (hl : 0 < l) (h : OrderAt P S l) : atJet P S = 0 := by
  rw [atJet4_eq_shift_constant]
  by_contra he
  have h0 := h 0 (MvPolynomial.mem_support_iff.mpr he)
  simp at h0
  omega

lemma step_vanish4 (i : Fin 4) {T : Row 4} {S : Polynomial Geom} {m : ℕ}
    (h : OrderAt T S (m + 1)) : OrderAt (MvPolynomial.pderiv i T) S m := by
  intro t ht
  rw [shift_partial4, MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at ht
  have ht' : (shiftJet T S).coeff (t + Finsupp.single i 1) ≠ 0 :=
    fun hz => ht (by simp [hz])
  have hl := h _ (MvPolynomial.mem_support_iff.mpr ht')
  rw [Finsupp.sum_add_index' (by simp) (by simp), Finsupp.sum_single_index (by simp)] at hl
  omega

lemma row_partial4 (P : Source3) (i : Fin 4) (z : K) :
    specialize3 (MvPolynomial.pderiv i P) z = MvPolynomial.pderiv i (specialize3 P z) := by
  unfold specialize3
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
  | mul_X f j ih =>
    rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, ih, map_mul, MvPolynomial.pderiv_mul]
    by_cases hj : j = i
    · subst j; simp
    · simp [MvPolynomial.pderiv_X_of_ne hj]

lemma zero_at3 (P : Source3) (z : K) (σ : Polynomial K)
    (h : OrderAt (specialize3 P z) (liftPoly σ) 1) : evalAt3 P z σ = 0 := by
  have h0 := orderAt4_vanishes (by decide) h
  rwa [atJet3_eq, atL3_liftPoly] at h0

/-- Propagation invariant for weighted partial derivatives on `Jets6`. -/
def Propagates6 (z : K) (σ : Polynomial K) (e m : ℕ) (q : Jets6) : Prop :=
  ∀ a b d : ℕ, e * d + a + b ≤ m → ∃ P : Source3, mix6 a b q = entry6 P ∧
    OrderAt (specialize3 P z) (liftPoly σ) (d + 1)

lemma Propagates6.down {z : K} {σ : Polynomial K} {e m n : ℕ} {q : Jets6}
    (hP : Propagates6 z σ e m q) (i : Fin 6) (hn : stepWt6 e i + n ≤ m) :
    Propagates6 z σ e n (MvPolynomial.pderiv i q) := by
  intro a b d h
  rw [← dmix6]
  by_cases hi : i.val < 4
  · let j : Fin 4 := ⟨i.val, hi⟩
    have he : i = head4 j := Fin.ext rfl
    rw [stepWt6, if_pos hi] at hn
    obtain ⟨P, heq, hord⟩ := hP a b (d + 1) (by rw [Nat.mul_succ]; omega)
    refine ⟨MvPolynomial.pderiv j P, by rw [heq, he, head_partial6], ?_⟩
    rw [row_partial4]
    exact step_vanish4 _ hord
  rw [stepWt6, if_neg hi] at hn
  have he : i = 4 ∨ i = 5 := by omega
  rcases he with rfl | rfl
  · rw [z_mix6]
    exact hP _ _ _ (by omega)
  · rw [v_mix6]
    exact hP _ _ _ (by omega)

lemma Propagates6.word {z : K} {σ : Polynomial K} {e m n : ℕ} {q : Jets6}
    (hP : Propagates6 z σ e m q) (w : List (Fin 6)) (hn : wordWt6 e w + n ≤ m) :
    Propagates6 z σ e n (iterateD6 w q) := by
  induction w generalizing n with
  | nil => exact fun a b d h => hP a b d (by omega)
  | cons i w hw =>
    rw [iterateD6]
    have he : wordWt6 e (i :: w) = stepWt6 e i + wordWt6 e w := by simp [wordWt6]
    exact (hw (n := stepWt6 e i + n) (by omega)).down i le_rfl

lemma Propagates6.here {h A_fam : ℕ} {u del} {M : P1.ModelAt h u del} {Γ : Finset K}
    {F : P1.FamilyAt A_fam M Γ} {γ : K} {e m : ℕ} {q : Jets6}
    (hP : Propagates6 (M.label γ) (F.scalar γ) e m q) :
    q ∈ liftIdeal6 (mark6 M F γ) := by
  obtain ⟨P, he, hord⟩ := hP 0 0 0 (by simp)
  change q = entry6 P at he
  rw [he, entry6, mem_pack6, mark6]
  apply RingHom.mem_ker.mpr
  change MvPolynomial.aeval (jetPoint5 M F γ) (specFrob6 (sourceToPoly6 P)) = 0
  rw [aeval_jetPoint5_specFrob6_sourceToPoly6 M F γ P, zero_at3 _ _ _ hord, map_zero]

/-- Transport Order-3 `OrderAt` bounds across `(i, j, d)` into membership in `dense6`. -/
theorem dense6_of_order {h A_fam : ℕ} {u del} {M : P1.ModelAt h u del} {Γ : Finset K}
    {F : P1.FamilyAt A_fam M Γ} {A : Finset K} {P : Source3}
    {C : Class5} {b e m : ℕ}
    (hs : Size6 (sourceToPoly6 P) C b)
    (hc : ∀ γ ∈ A, ∀ i j d : ℕ, e * d + i + j ≤ m →
      OrderAt (specialize3 (mixed3 i j P) (M.label γ)) (liftPoly (F.scalar γ)) (d + 1)) :
    sourceToPoly6 P ∈ dense6 M F A C b e m := by
  refine ⟨hs, ?_⟩
  intro γ hγ w hw
  have hp : Propagates6 (M.label γ) (F.scalar γ) e m (entry6 P) :=
    fun i j d h => ⟨_, (entry6_steps P i j).symm, hc γ hγ i j d h⟩
  exact (hp.word w (n := 0) (by omega)).here

/-- An Order-3 donor window `(g₀, g₁)` inside a system `U ⊆ Poly6`. -/
def Window6 (U : Set Poly6) (g₀ g₁ : ℕ) : Prop :=
  ∃ Q : Poly6, Q ≠ 0 ∧ Q ∈ U ∧
    ∀ i ≤ g₀, ∀ j ≤ g₁, ∃ r ∈ U, pack6 BaseField r = mix6 i j (pack6 BaseField Q)

/-- Exact 2-pole Order-3 donor budget predicate (arbitrary `(B, J, C, D, Lpole, g₀, g₁, A₀, A₁, W)`). -/
def BudgetTwo3 (h S k B J C D Lpole g₀ g₁ A₀ A₁ W : ℕ) : Prop :=
  0 < (A₀ + 1 : ℤ) * (A₁ + 1 : ℤ) *
        ((W : ℤ) * quadCard B J C D - (k : ℤ) * quadSumQ B J C D + quadSumV B J C D -
          (Fintype.card I : ℤ) * rank3 S B J C D) -
      (A₁ + 1 : ℤ) * (h : ℤ) * ((A₀ + 1 : ℤ) * Lpole * quadCard B J C D -
        ((A₀ + 1 : ℤ) * pluckerU3 B J C D Lpole g₀ - pluckerG3 B J C D Lpole g₀)) -
      (A₀ + 1 : ℤ) * (h : ℤ) * ((A₁ + 1 : ℤ) * Lpole * quadCard B J C D -
        ((A₁ + 1 : ℤ) * pluckerU3 B J C D Lpole g₁ - pluckerG3 B J C D Lpole g₁))

/-- Exact 1-pole Order-3 donor budget predicate (with `A₁ = 0`). -/
def BudgetOne3 (h S k B J C D Lpole g₀ A₀ W : ℕ) : Prop :=
  0 < (A₀ + 1 : ℤ) *
        ((W : ℤ) * quadCard B J C D - (k : ℤ) * quadSumQ B J C D + quadSumV B J C D -
          (Fintype.card I : ℤ) * rank3 S B J C D) -
      (h : ℤ) * ((A₀ + 1 : ℤ) * Lpole * quadCard B J C D -
        ((A₀ + 1 : ℤ) * pluckerU3 B J C D Lpole g₀ - pluckerG3 B J C D Lpole g₀))

/-- **Order-3 2-Pole Window Constructor (`has_window6`):**
From `BudgetTwo3` and pole/weight inequalities, produces a nonzero `Window6` `(g₀, g₁)` inside
`dense6 M F Γ ((B, J, C, D), A₀) A₁ e m`. Works for any `0 < M.overhead < p` and any `H_fam, A_fam`! -/
theorem has_window6 {H_fam A_fam : ℕ} {u del} (M : P1.ModelAt H_fam u del) {Γ : Finset K}
    (F : P1.FamilyAt A_fam M Γ)
    (hlo : 0 < M.overhead.toNat) (hhi : M.overhead.toNat < K1.p)
    {S B J C D Lpole g₀ g₁ A₀ A₁ e m W τ v : ℕ}
    (he : 0 < e) (hW : 0 < W)
    (hsize : A_fam + 2 * M.overhead.toNat + 3 ≤ b7000 + M.overhead.toNat + τ)
    (hbase : W + v ≤ S * A_fam + 2 * M.overhead.toNat * Lpole)
    (hcost : ∀ i j d : ℕ, e * d + i + j ≤ m →
      τ * d + 4 * M.overhead.toNat * (i + j) ≤ v)
    (hp : BudgetTwo3 M.overhead.toNat S (b7000 + M.overhead.toNat) B J C D Lpole g₀ g₁ A₀ A₁ W) :
    Window6 (dense6 M F Γ ((B, J, C, D), A₀) A₁ e m) g₀ g₁ := by
  set h := M.overhead.toNat
  obtain ⟨Dpole, ⟨Crt⟩, hnode, hres⟩ := Lower6960.Far7000PoleChart.of_family M F
  let wordL : I → L := fun i => algebraMap K L (M.word i)
  have hdeg_mark : ∀ γ ∈ Γ, (liftPoly (F.scalar γ)).natDegree ≤ b7000 + h := by
    intro γ hγ
    have hm := (F.mark γ hγ).scalar_degree
    rw [liftPoly, Polynomial.natDegree_map]
    rcases hm with h0 | hle
    · simp [h0]
    · have hk_val : (P1.k : ℤ) - 1 = (b7000 : ℤ) := by decide
      omega
  have hhits_mark : ∀ γ (hγ : γ ∈ Γ), ∀ j ∈ (F.mark γ hγ).bad.support,
      (liftPoly (F.scalar γ)).eval (nodeL j) = wordL j := by
    intro γ hγ j hj
    dsimp only [liftPoly, nodeL, wordL]
    rw [Polynomial.eval_map_apply, (F.mark γ hγ).scalar_hits j hj]
  obtain ⟨P, hpne, hamb, hphys, h0, h1⟩ := exists_two_pole_donor3 hlo hhi Dpole Crt wordL
    S (b7000 + h) B J C D Lpole g₀ g₁ A₀ A₁ W hp
  have hall (a : ℕ) (ha : a ≤ g₀) (b : ℕ) (hb : b ≤ g₁) :
      sourceToPoly6 (mixed3 a b P) ∈ dense6 M F Γ ((B, J, C, D), A₀) A₁ e m := by
    have hcaps : Size6 (sourceToPoly6 (mixed3 a b P)) ((B, J, C, D), A₀) A₁ :=
      sourceToPoly6_caps (quadWeightedAmbient_le_rect _ _ _ _ _ _ _ _ (mixed3_amb hamb a b))
    apply dense6_of_order hcaps
    intro γ hγ i j d hle
    have hmix_eq : mixed3 i j (mixed3 a b P) = mixed3 (a + i) (b + j) P := by
      unfold mixed3
      rw [(seed3_comm 0 1).iterate_iterate i b ((src3 0)^[a] P),
        ← Function.iterate_add_apply (src3 0), ← Function.iterate_add_apply (src3 1),
        Nat.add_comm i a, Nat.add_comm j b]
    rw [hmix_eq]
    have hk3 : 3 ≤ b7000 + h := by
      have : b7000 = 131071 := rfl; omega
    have hstep : τ * d + 4 * h * ((a + i - g₀) + (b + j - g₁)) ≤ v := by
      have h1 := hcost i j d hle
      have h2 : (a + i - g₀) + (b + j - g₁) ≤ i + j := by omega
      nlinarith
    exact two_order3 (τ := τ) (v := v) hamb hk3 hW hphys (hdeg_mark γ hγ)
      (F.mark γ hγ).bad.support (F.mark γ hγ).bad.agreement (hhits_mark γ hγ)
      (hres γ hγ) hnode h0 h1 hsize hbase hstep
  refine ⟨sourceToPoly6 P, sourceToPoly6_ne_zero hpne,
    by simpa [mixed3] using hall 0 (Nat.zero_le _) 0 (Nat.zero_le _), ?_⟩
  intro a ha b hb
  exact ⟨sourceToPoly6 (mixed3 a b P), hall a ha b hb, entry6_steps P a b⟩

/-- **Order-3 1-Pole Window Constructor (`has_one_pole_window6`):**
From `BudgetOne3`, produces a nonzero `Window6` `(g₀, 0)` inside
`dense6 M F Γ ((B, J, C, D), A₀) 0 e m` (note `A₁ = 0`, so every polynomial is `v`-constant!). -/
theorem has_one_pole_window6 {H_fam A_fam : ℕ} {u del} (M : P1.ModelAt H_fam u del) {Γ : Finset K}
    (F : P1.FamilyAt A_fam M Γ)
    (hlo : 0 < M.overhead.toNat) (hhi : M.overhead.toNat < K1.p)
    {S B J C D Lpole g₀ A₀ e m W τ v : ℕ}
    (hW : 0 < W)
    (hsize : A_fam + M.overhead.toNat + 3 ≤ b7000 + M.overhead.toNat + τ)
    (hbase : W + v ≤ S * A_fam + M.overhead.toNat * Lpole)
    (hcost : ∀ i d : ℕ, e * d + i ≤ m →
      τ * d + 4 * M.overhead.toNat * i ≤ v)
    (hp : BudgetOne3 M.overhead.toNat S (b7000 + M.overhead.toNat) B J C D Lpole g₀ A₀ W) :
    Window6 (dense6 M F Γ ((B, J, C, D), A₀) 0 e m) g₀ 0 := by
  set h := M.overhead.toNat
  obtain ⟨Dpole, ⟨Crt⟩, hnode, hres⟩ := Lower6960.Far7000PoleChart.of_family M F
  let wordL : I → L := fun i => algebraMap K L (M.word i)
  have hdeg_mark : ∀ γ ∈ Γ, (liftPoly (F.scalar γ)).natDegree ≤ b7000 + h := by
    intro γ hγ
    have hm := (F.mark γ hγ).scalar_degree
    rw [liftPoly, Polynomial.natDegree_map]
    rcases hm with h0 | hle
    · simp [h0]
    · have hk_val : (P1.k : ℤ) - 1 = (b7000 : ℤ) := by decide
      omega
  have hhits_mark : ∀ γ (hγ : γ ∈ Γ), ∀ j ∈ (F.mark γ hγ).bad.support,
      (liftPoly (F.scalar γ)).eval (nodeL j) = wordL j := by
    intro γ hγ j hj
    dsimp only [liftPoly, nodeL, wordL]
    rw [Polynomial.eval_map_apply, (F.mark γ hγ).scalar_hits j hj]
  obtain ⟨P, hpne, hamb, hphys, h0⟩ := exists_one_pole_donor3 hlo hhi Dpole Crt wordL
    S (b7000 + h) B J C D Lpole g₀ A₀ W hp
  have hv_zero (Q : Source3) (hQ : Q ∈ QuadWeightedAmbient B J C D A₀ 0 (b7000 + h) W) :
      src3 1 Q = 0 := by
    apply MvPolynomial.ext; intro e'; apply Polynomial.ext; intro a'; apply MvPolynomial.ext; intro s'
    rw [← hasse3_seed]
    change coeffAt3 (sourceHasse3 1 1 Q) e' a' s' = 0
    rw [coeffAt3_sourceHasse3]
    have hnot : ¬ (QuadBox B J C D e' ∧ RectParam A₀ 0 (s' + Finsupp.single 1 1) ∧
        a' + (b7000 + h) * quadGrade e' < W + quadJetOrder e') := by
      rintro ⟨_, hrect, _⟩
      have h1 := hrect.2
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at h1
      omega
    rw [hQ e' a' (s' + Finsupp.single 1 1) hnot, mul_zero]
  have hall (a : ℕ) (ha : a ≤ g₀) :
      sourceToPoly6 (mixed3 a 0 P) ∈ dense6 M F Γ ((B, J, C, D), A₀) 0 e m := by
    have hcaps : Size6 (sourceToPoly6 (mixed3 a 0 P)) ((B, J, C, D), A₀) 0 :=
      sourceToPoly6_caps (quadWeightedAmbient_le_rect _ _ _ _ _ _ _ _ (mixed3_amb hamb a 0))
    apply dense6_of_order hcaps
    intro γ hγ i j d hle
    by_cases hj : j = 0
    · subst hj
      have hmix_eq : mixed3 i 0 (mixed3 a 0 P) = mixed3 (a + i) 0 P := by
        simp only [mixed3, Function.iterate_zero_apply, ← Function.iterate_add_apply, Nat.add_comm i a]
      rw [hmix_eq]
      have hk3 : 3 ≤ b7000 + h := by
        have : b7000 = 131071 := rfl; omega
      have hstep : τ * d + 4 * h * (a + i - g₀) ≤ v := by
        have h1 := hcost i d (by omega)
        have h2 : a + i - g₀ ≤ i := by omega
        nlinarith
      exact one_order3 (τ := τ) (v := v) hamb hk3 hW hphys (hdeg_mark γ hγ)
        (F.mark γ hγ).bad.support (F.mark γ hγ).bad.agreement (hhits_mark γ hγ)
        (hres γ hγ) hnode h0 hsize hbase hstep
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
      have hzero_mix : mixed3 i (j' + 1) (mixed3 a 0 P) = 0 := by
        unfold mixed3
        rw [Function.iterate_succ_apply]
        have hQ : (src3 0)^[i] ((src3 0)^[a] P) ∈ QuadWeightedAmbient B J C D A₀ 0 (b7000 + h) W := by
          rw [← Function.iterate_add_apply]
          simpa [mixed3] using mixed3_amb hamb (i + a) 0
        have h1 : src3 1 ((src3 0)^[i] ((src3 0)^[a] P)) = 0 := hv_zero _ hQ
        simp only [Function.iterate_zero_apply, h1]
        clear hQ h1 hle hj
        induction j' with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', ih]; exact (src3 1).map_zero
      rw [hzero_mix]
      intro m' hm'
      exfalso
      have hspec0 : specialize3 (0 : Source3) (M.label γ) = 0 := map_zero _
      have hsh0 : shiftJet (0 : Row 4) (liftPoly (F.scalar γ)) = 0 := by
        unfold shiftJet; simp
      rw [hspec0, hsh0, MvPolynomial.support_zero] at hm'
      exact Finset.notMem_empty m' hm'
  refine ⟨sourceToPoly6 P, sourceToPoly6_ne_zero hpne,
    by simpa [mixed3] using hall 0 (Nat.zero_le _), ?_⟩
  intro a ha b hb
  rw [Nat.eq_zero_of_le_zero hb]
  exact ⟨sourceToPoly6 (mixed3 a 0 P), hall a ha, entry6_steps P a 0⟩

end
end Poly6Bridge

/-! ### Section 4: Pure-`Nat` Finset-Free Evaluators for `QuadNodeRank7065` & Budget Positivity -/

section FastNatEvaluators

/-- Finset-free pure-`Nat` evaluator for `quadColCount B J C D q g`. -/
def quadColCountNat (B J C D q : ℕ) (g : ℤ) : ℕ :=
  if q ≤ B then
    sumRangeNat (fun d =>
      sumRangeNat (fun c =>
        let hi : ℕ := min (q - d - c) (J - 3 * d - 2 * c)
        let lo : ℕ := (-g - 2 * (c : ℤ) - 3 * (d : ℤ)).toNat
        hi + 1 - lo)
        (min C (min (q - d) ((J - 3 * d) / 2)) + 1))
      (min D (min q (J / 3)) + 1)
  else 0

/-- Finset-free pure-`Nat` evaluator for `quadRowCount m q g`. -/
def quadRowCountNat (m q : ℕ) (g : ℤ) : ℕ :=
  let M : ℕ := ((m : ℤ) - g - (q : ℤ)).toNat
  if M = 0 then 0
  else
    sumRangeNat (fun r =>
      sumRangeNat (fun w =>
        let hi : ℕ := min (q - r - w) (M - 1 - 3 * r - 2 * w)
        let lo : ℕ := ((r : ℤ) - 2 * (w : ℤ) - g - (q : ℤ)).toNat
        hi + 1 - lo)
        (min (q - r) ((M - 1 - 3 * r) / 2) + 1))
      (min q ((M - 1) / 3) + 1)

/-- Finset-free pure-`Nat` evaluator for `rank3 m B J C D`. -/
def rank3Nat (m B J C D : ℕ) : ℕ :=
  sumRangeNat (fun q =>
    sumRangeNat (fun u =>
      min (quadRowCountNat m q ((u : ℤ) - (J : ℤ)))
          (quadColCountNat B J C D q ((u : ℤ) - (J : ℤ))))
      (m + J))
    (B + 1)

/-- Finset-free pure-`Nat` evaluator for `quadCard B J C D`. -/
def quadCardNat (B J C D : ℕ) : ℕ :=
  sumRangeNat (fun d =>
    sumRangeNat (fun c =>
      sumRangeNat (fun b =>
        B - (b + c + d) + 1)
        (min (B - d - c) (J - 3 * d - 2 * c) + 1))
      (min C (min (B - d) ((J - 3 * d) / 2)) + 1))
    (min D (min B (J / 3)) + 1)

/-- Finset-free pure-`Nat` evaluator for `quadSumQ B J C D`. -/
def quadSumQNat (B J C D : ℕ) : ℕ :=
  sumRangeNat (fun d =>
    sumRangeNat (fun c =>
      sumRangeNat (fun b =>
        let len := B - (b + c + d) + 1
        len * (len - 1) / 2 + len * (b + c + d))
        (min (B - d - c) (J - 3 * d - 2 * c) + 1))
      (min C (min (B - d) ((J - 3 * d) / 2)) + 1))
    (min D (min B (J / 3)) + 1)

/-- Finset-free pure-`Nat` evaluator for `quadSumV B J C D`. -/
def quadSumVNat (B J C D : ℕ) : ℕ :=
  sumRangeNat (fun d =>
    sumRangeNat (fun c =>
      sumRangeNat (fun b =>
        (B - (b + c + d) + 1) * (b + 2 * c + 3 * d))
        (min (B - d - c) (J - 3 * d - 2 * c) + 1))
      (min C (min (B - d) ((J - 3 * d) / 2)) + 1))
    (min D (min B (J / 3)) + 1)

lemma quadColCount_eq_nat (B J C D q : ℕ) (g : ℤ) :
    quadColCount B J C D q g = quadColCountNat B J C D q g := by
  unfold quadColCount quadColCountNat
  split_ifs
  · simp_rw [← sumRangeNat_eq]
  · rfl

lemma quadRowCount_eq_nat (m q : ℕ) (g : ℤ) :
    quadRowCount m q g = quadRowCountNat m q g := by
  unfold quadRowCount quadRowCountNat
  dsimp only
  split_ifs
  · rfl
  · simp_rw [← sumRangeNat_eq]

lemma rank3_eq_nat (m B J C D : ℕ) : rank3 m B J C D = rank3Nat m B J C D := by
  unfold rank3 rank3Nat quadBlockNom
  simp_rw [quadRowCount_eq_nat, quadColCount_eq_nat, ← sumRangeNat_eq]

lemma quadCard_eq_nat (B J C D : ℕ) : quadCard B J C D = quadCardNat B J C D := by
  unfold quadCard quadCardNat
  simp_rw [← sumRangeNat_eq]

lemma quadSumQ_eq_nat (B J C D : ℕ) : quadSumQ B J C D = quadSumQNat B J C D := by
  unfold quadSumQ quadSumQNat
  simp_rw [← sumRangeNat_eq]

lemma quadSumV_eq_nat (B J C D : ℕ) : quadSumV B J C D = quadSumVNat B J C D := by
  unfold quadSumV quadSumVNat
  simp_rw [← sumRangeNat_eq]

/-- Precomputed Order-3 4D box + Plucker summary for fast `decide +kernel` budget checks. -/
structure BoxStats3 where
  card : ℕ
  sumQ : ℕ
  sumV : ℕ
  rk : ℕ
  u0 : ℕ
  g0 : ℕ
  u1 : ℕ
  g1 : ℕ
deriving DecidableEq

/-- Exact integer balance for 2-pole Order-3 donors (`W = S * T + 2 * h * Lpole - v_h`),
where `v_h = v0 + v1 * h` is affine in `h`. -/
def twoPoleGain3 (st : BoxStats3) (S T A₀ A₁ v0 v1 h : ℕ) : ℤ :=
  (A₀ + 1 : ℤ) * (A₁ + 1 : ℤ) *
      (((S : ℤ) * T - v0 - (v1 : ℤ) * h) * st.card - ((b7000 : ℤ) + h) * st.sumQ + st.sumV -
        (262144 : ℤ) * st.rk) +
    (A₁ + 1 : ℤ) * (h : ℤ) * ((A₀ + 1 : ℤ) * st.u0 - st.g0) +
    (A₀ + 1 : ℤ) * (h : ℤ) * ((A₁ + 1 : ℤ) * st.u1 - st.g1)

/-- Because `twoPoleGain3` is affine in `h`, positivity at endpoints `[lo, hi]` implies
positivity for all `h ∈ [lo, hi]`. -/
lemma twoPoleGain3_min {st : BoxStats3} {S T A₀ A₁ v0 v1 lo hi h : ℕ}
    (hl : lo ≤ h) (hr : h ≤ hi)
    (hlo : 0 < twoPoleGain3 st S T A₀ A₁ v0 v1 lo)
    (hhi : 0 < twoPoleGain3 st S T A₀ A₁ v0 v1 hi) :
    0 < twoPoleGain3 st S T A₀ A₁ v0 v1 h := by
  let slope : ℤ :=
    (A₀ + 1 : ℤ) * (A₁ + 1 : ℤ) * (-(v1 : ℤ) * st.card - st.sumQ) +
      (A₁ + 1 : ℤ) * ((A₀ + 1 : ℤ) * st.u0 - st.g0) +
      (A₀ + 1 : ℤ) * ((A₁ + 1 : ℤ) * st.u1 - st.g1)
  have hdiff (i j : ℕ) :
      twoPoleGain3 st S T A₀ A₁ v0 v1 i - twoPoleGain3 st S T A₀ A₁ v0 v1 j =
        ((i : ℤ) - j) * slope := by
    unfold twoPoleGain3 slope
    ring
  rcases le_total 0 slope with hx | hx
  · refine hlo.trans_le ?_
    rw [← sub_nonneg, hdiff]
    exact mul_nonneg (by omega) hx
  · refine hhi.trans_le ?_
    rw [← sub_nonneg, hdiff]
    exact mul_nonneg_of_nonpos_of_nonpos (by omega) hx

/-- Bridge from `0 < twoPoleGain3` to `BudgetTwo3` with `W = S * T + 2 * h * Lpole - (v0 + v1 * h)`. -/
lemma budgetTwo3_of_gain {h S T B J C D Lpole g₀ g₁ A₀ A₁ v0 v1 : ℕ}
    {st : BoxStats3}
    (hcard : quadCardNat B J C D = st.card)
    (hsumQ : quadSumQNat B J C D = st.sumQ)
    (hsumV : quadSumVNat B J C D = st.sumV)
    (hrk : rank3Nat S B J C D = st.rk)
    (hu0 : pluckerU3Nat B J C D Lpole g₀ = st.u0)
    (hg0 : pluckerG3Nat B J C D Lpole g₀ = st.g0)
    (hu1 : pluckerU3Nat B J C D Lpole g₁ = st.u1)
    (hg1 : pluckerG3Nat B J C D Lpole g₁ = st.g1)
    (hv_le : v0 + v1 * h ≤ S * T + 2 * h * Lpole)
    (hpos : 0 < twoPoleGain3 st S T A₀ A₁ v0 v1 h) :
    BudgetTwo3 h S (b7000 + h) B J C D Lpole g₀ g₁ A₀ A₁ (S * T + 2 * h * Lpole - (v0 + v1 * h)) := by
  unfold BudgetTwo3
  rw [quadCard_eq_nat, quadSumQ_eq_nat, quadSumV_eq_nat, rank3_eq_nat,
    pluckerU3_eq_nat, pluckerG3_eq_nat, pluckerU3_eq_nat, pluckerG3_eq_nat,
    hcard, hsumQ, hsumV, hrk, hu0, hg0, hu1, hg1,
    show Fintype.card I = 262144 from ProximityPrize.Benchmark.IRSProfile.card_index]
  have hWcast : ((S * T + 2 * h * Lpole - (v0 + v1 * h) : ℕ) : ℤ) =
      (S : ℤ) * T + 2 * (h : ℤ) * Lpole - v0 - (v1 : ℤ) * h := by
    rw [Nat.cast_sub hv_le]; push_cast; ring
  rw [hWcast]
  have heq :
      (A₀ + 1 : ℤ) * (A₁ + 1 : ℤ) *
            (((S : ℤ) * T + 2 * (h : ℤ) * Lpole - v0 - (v1 : ℤ) * h) * st.card -
              ((b7000 + h : ℕ) : ℤ) * st.sumQ + st.sumV - (262144 : ℕ) * st.rk) -
          (A₁ + 1 : ℤ) * (h : ℤ) * ((A₀ + 1 : ℤ) * Lpole * st.card -
            ((A₀ + 1 : ℤ) * st.u0 - st.g0)) -
          (A₀ + 1 : ℤ) * (h : ℤ) * ((A₁ + 1 : ℤ) * Lpole * st.card -
            ((A₁ + 1 : ℤ) * st.u1 - st.g1)) =
        twoPoleGain3 st S T A₀ A₁ v0 v1 h := by
    unfold twoPoleGain3; push_cast; ring
  linarith only [hpos, heq]

/-- Exact integer balance for 1-pole Order-3 donors (`W = S * T + h * Lpole - (v0 + v1 * h)`). -/
def onePoleGain3 (st : BoxStats3) (S T A₀ v0 v1 h : ℕ) : ℤ :=
  (A₀ + 1 : ℤ) *
      (((S : ℤ) * T - v0 - (v1 : ℤ) * h) * st.card - ((b7000 : ℤ) + h) * st.sumQ + st.sumV -
        (262144 : ℤ) * st.rk) +
    (h : ℤ) * ((A₀ + 1 : ℤ) * st.u0 - st.g0)

lemma onePoleGain3_min {st : BoxStats3} {S T A₀ v0 v1 lo hi h : ℕ}
    (hl : lo ≤ h) (hr : h ≤ hi)
    (hlo : 0 < onePoleGain3 st S T A₀ v0 v1 lo)
    (hhi : 0 < onePoleGain3 st S T A₀ v0 v1 hi) :
    0 < onePoleGain3 st S T A₀ v0 v1 h := by
  let slope : ℤ :=
    (A₀ + 1 : ℤ) * (-(v1 : ℤ) * st.card - st.sumQ) + ((A₀ + 1 : ℤ) * st.u0 - st.g0)
  have hdiff (i j : ℕ) :
      onePoleGain3 st S T A₀ v0 v1 i - onePoleGain3 st S T A₀ v0 v1 j =
        ((i : ℤ) - j) * slope := by
    unfold onePoleGain3 slope
    ring
  rcases le_total 0 slope with hx | hx
  · refine hlo.trans_le ?_
    rw [← sub_nonneg, hdiff]
    exact mul_nonneg (by omega) hx
  · refine hhi.trans_le ?_
    rw [← sub_nonneg, hdiff]
    exact mul_nonneg_of_nonpos_of_nonpos (by omega) hx

lemma budgetOne3_of_gain {h S T B J C D Lpole g₀ A₀ v0 v1 : ℕ}
    {st : BoxStats3}
    (hcard : quadCardNat B J C D = st.card)
    (hsumQ : quadSumQNat B J C D = st.sumQ)
    (hsumV : quadSumVNat B J C D = st.sumV)
    (hrk : rank3Nat S B J C D = st.rk)
    (hu0 : pluckerU3Nat B J C D Lpole g₀ = st.u0)
    (hg0 : pluckerG3Nat B J C D Lpole g₀ = st.g0)
    (hv_le : v0 + v1 * h ≤ S * T + h * Lpole)
    (hpos : 0 < onePoleGain3 st S T A₀ v0 v1 h) :
    BudgetOne3 h S (b7000 + h) B J C D Lpole g₀ A₀ (S * T + h * Lpole - (v0 + v1 * h)) := by
  unfold BudgetOne3
  rw [quadCard_eq_nat, quadSumQ_eq_nat, quadSumV_eq_nat, rank3_eq_nat,
    pluckerU3_eq_nat, pluckerG3_eq_nat,
    hcard, hsumQ, hsumV, hrk, hu0, hg0,
    show Fintype.card I = 262144 from ProximityPrize.Benchmark.IRSProfile.card_index]
  have hWcast : ((S * T + h * Lpole - (v0 + v1 * h) : ℕ) : ℤ) =
      (S : ℤ) * T + (h : ℤ) * Lpole - v0 - (v1 : ℤ) * h := by
    rw [Nat.cast_sub hv_le]; push_cast; ring
  rw [hWcast]
  have heq :
      (A₀ + 1 : ℤ) *
            (((S : ℤ) * T + (h : ℤ) * Lpole - v0 - (v1 : ℤ) * h) * st.card -
              ((b7000 + h : ℕ) : ℤ) * st.sumQ + st.sumV - (262144 : ℕ) * st.rk) -
          (h : ℤ) * ((A₀ + 1 : ℤ) * Lpole * st.card - ((A₀ + 1 : ℤ) * st.u0 - st.g0)) =
        onePoleGain3 st S T A₀ v0 v1 h := by
    unfold onePoleGain3; push_cast; ring
  linarith only [hpos, heq]

end FastNatEvaluators

end Koala7065.QuadColumns

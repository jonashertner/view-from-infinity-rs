import ProximityPrize.SubmissionLower.QuadNodeRank7065
import ProximityPrize.SubmissionLower.QuadJetBase7065
import ProximityPrize.SubmissionLower.Plucker25P

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000

/-!
# Order-3 Source Ring, Physical Contact Codimension, and `Poly6` Bridge (`QuadSource7065.lean`)

Lifts the Order-2 `Source2` / `TriRectAmbient` / `TriWeightedAmbient` / `physical2` /
`sourceToPoly5` foundation from `Fin 3` (`Y, Z, E`) to Order-3 `Fin 4` (`Y, Z, E, W`),
wired directly into Phase A's `QuadNodeRank7065` and Phase B Vanguard's `QuadJetBase7065`:

1. **Order-3 Source Rings & Hasse Operators:**
   - `Source3 := MvPolynomial (Fin 4) (Polynomial SeedPoly)`
   - `RawSource3 := MvPolynomial (Fin 4) (Polynomial SeedField)`
   - `TrueSource3 F := MvPolynomial (Fin 4) (Polynomial (Seed F))`
   - `coeffAt3`, `sourceCoeff3`, `seedSlice3`, `sourceHasse3`, `sourceHasse3Ring`,
     and commutativity `sourceHasse3_comm`.
2. **Physical Taylor Shift, `evalAt3`, and Quartic Contact (`evalAt3_contact`):**
   - `atPhysical3`, `physical3`, `evalAt3`, `mem_physical3_sourceHasse3`,
     and `evalAt3_contact` wired directly to `QuadNodeRank7065.quartic_remainder_dvd`.
3. **Rectangular & Weighted Order-3 Ambient Spaces (`QuadRectAmbient`, `QuadWeightedAmbient`):**
   - `quadWeightedAmbient_finite_and_finrank`, `sourceHasse3_mem_quadWeightedAmbient`,
     `evalAt3_natDegree_lt_of_quadWeighted`, and `quadPhysical_codim_le` wired directly
     to `QuadNodeRank7065.totalBlockImage` / `finrank_totalBlockImage_le`.
4. **Order-3 Forward CRT Pole Map (`forward3Raw`, `forward3Gen`) & `Poly6` Embedding (`sourceToPoly6`):**
   - `hasse3_mul`, `forward3Raw`, `forward3Gen`, `postgraph3`, `postgraph3_ne_zero`,
     `hasseZ6`, `sourceToPoly6`, `sourceToPoly6_ne_zero`, `sourceToPoly6_caps`,
     `sourceToPoly6_hasseZ`, `sourceToPoly6_hasseV`, and `aeval_jetPoint5_specFrob6_sourceToPoly6`.
-/

namespace Koala7065.QuadSource

noncomputable section

open Polynomial MvPolynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open K1_14_1_7 (Seed SeedFrac Exponent)
open Koala6971.Order2 (hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul hasse2_map hasse2_natDegree_le
  evalSeedAt)
open Koala7000.TriNodeRank (RectParam)
open Koala7000.Plucker (postgraphSeed postgraphSeed_ne_zero)
open Koala7000.IsolatedJet22J (p7000 BaseField)
open Koala7065.QuadNodeRank (JetPolys3 quadGrade quadJetOrder QuadBox contactWeight
  quadCard quadSumQ quadSumV rank3 quadBoxFinset mem_quadBoxFinset_iff quadBoxFinset_moments
  quadBoxSubmodule coeff3 recenter3 pureQuadShift quadShift quadShift_apply quadTrunc
  totalBlockImage finite_totalBlockImage finrank_totalBlockImage_le
  quadTrunc_pureQuadShift_mem_totalBlockImage recenter3_mem_quadBoxSubmodule coeff3_quadTrunc
  quartic_remainder_dvd)
open Koala7065.QuadJetBase (Poly5s Poly6 Cap5 Class5 Support5Cap HasCap5 hasse3
  zCoeff5 coeff_zCoeff5 hasseZ5 zCoeff5_hasseZ5 specFrob6 specFrob6_C specFrob6_X jetPoint5)
open scoped Polynomial BigOperators Classical

lemma hasse3_natDegree_le {R : Type*} [CommRing R] (f : Polynomial R) :
    (hasse3 f).natDegree ≤ f.natDegree - 3 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
  rw [hasse3, Polynomial.hasseDeriv_coeff]
  have hgt : f.natDegree < n + 3 := by omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero]

/-! ### Section 1: Order-3 Source Rings, Coefficient Readout, and Hasse Seed Operators -/

/-- Order-3 jet source polynomials: `Y, Z, E, W` (`Fin 4`) over `(L[z₀, z₁])[X]`. -/
abbrev Source3 := MvPolynomial (Fin 4) (Polynomial SeedPoly)

/-- Order-3 jet polynomials over `(FractionRing L[z₀, z₁])[X]`. -/
abbrev RawSource3 := MvPolynomial (Fin 4) (Polynomial SeedField)

/-- Generic order-3 jet polynomials over any base field `F` with `Seed F = MvPolynomial (Fin 2) F`. -/
abbrev TrueSource3 (F : Type) [CommSemiring F] :=
  MvPolynomial (Fin 4) (Polynomial (Seed F))

/-- Jet exponent `(a, b, c, d) : Fin 4 →₀ ℕ`. -/
def jetMon4 (a b c d : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![a, b, c, d]

@[simp] lemma jetMon4_zero (a b c d : ℕ) : jetMon4 a b c d 0 = a := rfl
@[simp] lemma jetMon4_one (a b c d : ℕ) : jetMon4 a b c d 1 = b := rfl
@[simp] lemma jetMon4_two (a b c d : ℕ) : jetMon4 a b c d 2 = c := rfl
@[simp] lemma jetMon4_three (a b c d : ℕ) : jetMon4 a b c d 3 = d := rfl

/-- Coefficient extraction on `Source3`. -/
def coeffAt3 (P : Source3) (e : Fin 4 →₀ ℕ) (a : ℕ) (u : Exponent) : L :=
  ((P.coeff e).coeff a).coeff u

/-- Generic coefficient extraction on `TrueSource3 R`. -/
def sourceCoeff3 {R : Type} [CommSemiring R] (P : TrueSource3 R)
    (e : Fin 4 →₀ ℕ) (a : ℕ) (u : Exponent) : R :=
  ((P.coeff e).coeff a).coeff u

@[simp] lemma coeffAt3_zero (e : Fin 4 →₀ ℕ) (a : ℕ) (u : Exponent) :
    coeffAt3 0 e a u = 0 := by simp [coeffAt3]

@[simp] lemma coeffAt3_add (P Q : Source3) (e : Fin 4 →₀ ℕ) (a : ℕ) (u : Exponent) :
    coeffAt3 (P + Q) e a u = coeffAt3 P e a u + coeffAt3 Q e a u := by simp [coeffAt3]

@[simp] lemma coeffAt3_smul (b : L) (P : Source3) (e : Fin 4 →₀ ℕ) (a : ℕ) (u : Exponent) :
    coeffAt3 (b • P) e a u = b * coeffAt3 P e a u := by
  simp [coeffAt3, smul_eq_mul]

local instance : CommRing Source3 := inferInstance

lemma coeffAt3_monomial (e0 : Fin 4 →₀ ℕ) (a0 : ℕ) (u0 : Exponent) (c : L)
    (e : Fin 4 →₀ ℕ) (a : ℕ) (u : Exponent) :
    coeffAt3 (MvPolynomial.monomial e0 (Polynomial.monomial a0 (MvPolynomial.monomial u0 c))) e a u =
      if e0 = e ∧ a0 = a ∧ u0 = u then c else 0 := by
  by_cases h1 : e0 = e
  · subst h1
    by_cases h2 : a0 = a
    · subst h2
      by_cases h3 : u0 = u
      · subst h3
        simp [coeffAt3, Polynomial.coeff_monomial, Finsupp.single_apply, MvPolynomial.coeff_monomial]
      · simp [coeffAt3, h3, Polynomial.coeff_monomial, Finsupp.single_apply, MvPolynomial.coeff_monomial]
    · simp [coeffAt3, h2, Polynomial.coeff_monomial, Finsupp.single_apply, MvPolynomial.coeff_monomial]
  · simp [coeffAt3, h1, MvPolynomial.coeff_monomial]

lemma source3_ext {P Q : Source3} (h : ∀ e a u, coeffAt3 P e a u = coeffAt3 Q e a u) :
    P = Q := by
  apply MvPolynomial.ext; intro e
  apply Polynomial.ext; intro a
  apply MvPolynomial.ext; intro u
  exact h e a u

private lemma coeff_slicePoly (u : Exponent) (f : Polynomial SeedPoly) (a : ℕ) :
    (∑ x ∈ f.support, Polynomial.monomial x ((f.coeff x).coeff u)).coeff a = (f.coeff a).coeff u := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq']
  split_ifs with ha
  · rfl
  · rw [Polynomial.notMem_support_iff.mp ha]; simp

/-- Extract the `u`-th seed-monomial slice of `P : Source3` as an element of `JetPolys3 L`. -/
def seedSlice3 (u : Exponent) : Source3 →ₗ[L] JetPolys3 L :=
  let coeffPoly : Polynomial SeedPoly →ₗ[L] Polynomial L :=
    { toFun := fun f => ∑ a ∈ f.support, Polynomial.monomial a ((f.coeff a).coeff u)
      map_add' := fun f g => by
        apply Polynomial.ext; intro a
        rw [Polynomial.coeff_add, coeff_slicePoly, coeff_slicePoly, coeff_slicePoly,
          Polynomial.coeff_add, MvPolynomial.coeff_add]
      map_smul' := fun c f => by
        apply Polynomial.ext; intro a
        simp only [RingHom.id_apply]
        rw [coeff_slicePoly, Polynomial.coeff_smul, MvPolynomial.coeff_smul, Polynomial.coeff_smul,
          coeff_slicePoly] }
  have hcoeffPoly_zero : coeffPoly 0 = 0 := map_zero coeffPoly
  have hslice_coeff : ∀ (P : Source3) (e : Fin 4 →₀ ℕ),
      (∑ x ∈ P.support, MvPolynomial.monomial x (coeffPoly (P.coeff x))).coeff e =
        coeffPoly (P.coeff e) := by
    intro P e
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    split_ifs with he
    · rfl
    · rw [MvPolynomial.notMem_support_iff.mp he, hcoeffPoly_zero]
  { toFun := fun P => ∑ e ∈ P.support, MvPolynomial.monomial e (coeffPoly (P.coeff e))
    map_add' := fun P Q => by
      apply MvPolynomial.ext; intro e
      rw [MvPolynomial.coeff_add, hslice_coeff, hslice_coeff, hslice_coeff,
        MvPolynomial.coeff_add, map_add]
    map_smul' := fun c P => by
      apply MvPolynomial.ext; intro e
      simp only [RingHom.id_apply]
      rw [hslice_coeff, MvPolynomial.coeff_smul, map_smul, MvPolynomial.coeff_smul, hslice_coeff] }

lemma coeff3_seedSlice3 (u : Exponent) (P : Source3) (e : Fin 4 →₀ ℕ) (a : ℕ) :
    coeff3 (seedSlice3 u P) e a = coeffAt3 P e a u := by
  unfold coeff3 coeffAt3 seedSlice3
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
  split_ifs with he
  · exact coeff_slicePoly u (P.coeff e) a
  · rw [MvPolynomial.notMem_support_iff.mp he, Polynomial.coeff_zero]; simp

private lemma coeff_seedHasse_sum {R : Type} [CommRing R] (i : Fin 2) (r : ℕ) (s : Seed R)
    (v : Exponent) :
    (∑ u ∈ s.support,
      if r ≤ u i then
        ((u i).choose r : R) • MvPolynomial.monomial (u - Finsupp.single i r) (s.coeff u)
      else 0).coeff v =
      ((v i + r).choose r : R) * s.coeff (v + Finsupp.single i r) := by
  rw [MvPolynomial.coeff_sum]
  by_cases hmem : v + Finsupp.single i r ∈ s.support
  · rw [Finset.sum_eq_single (v + Finsupp.single i r)]
    · have hle : r ≤ (v + Finsupp.single i r) i := by simp
      have hsub : v + Finsupp.single i r - Finsupp.single i r = v := by ext k; simp
      have hvi : (v + Finsupp.single i r) i = v i + r := by simp
      rw [if_pos hle, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, if_pos hsub,
        hvi, smul_eq_mul]
    · intro u _ hne
      split_ifs with hle
      · rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul]
        split_ifs with heq
        · exfalso; apply hne; rw [← heq]
          ext k; by_cases hk : k = i
          · subst hk; simp; omega
          · simp [hk]
        · rw [mul_zero]
      · simp
    · intro h'; exact (h' hmem).elim
  · rw [MvPolynomial.notMem_support_iff.mp hmem, mul_zero]
    refine Finset.sum_eq_zero fun u hu => ?_
    split_ifs with hle
    · rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul]
      split_ifs with heq
      · exfalso; apply hmem; rw [← heq]
        have : u - Finsupp.single i r + Finsupp.single i r = u := by
          ext k; by_cases hk : k = i
          · subst hk; simp; omega
          · simp [hk]
        rwa [this]
      · rw [mul_zero]
    · simp

/-- Hasse derivative of order `r` in seed variable `i : Fin 2` on `Seed R`. -/
def seedHasse {R : Type} [CommRing R] (i : Fin 2) (r : ℕ) : Seed R →ₗ[R] Seed R where
  toFun s := ∑ u ∈ s.support,
    if r ≤ u i then
      ((u i).choose r : R) • MvPolynomial.monomial (u - Finsupp.single i r) (s.coeff u)
    else 0
  map_add' s₁ s₂ := by
    apply MvPolynomial.ext; intro v
    rw [MvPolynomial.coeff_add, coeff_seedHasse_sum, coeff_seedHasse_sum, coeff_seedHasse_sum,
      MvPolynomial.coeff_add, mul_add]
  map_smul' c s := by
    apply MvPolynomial.ext; intro v
    simp only [RingHom.id_apply]
    rw [MvPolynomial.coeff_smul, coeff_seedHasse_sum, coeff_seedHasse_sum, MvPolynomial.coeff_smul,
      smul_eq_mul, smul_eq_mul]
    ring

lemma coeff_seedHasse {R : Type} [CommRing R] (i : Fin 2) (r : ℕ) (s : Seed R) (v : Exponent) :
    (seedHasse i r s).coeff v = ((v i + r).choose r : R) * s.coeff (v + Finsupp.single i r) :=
  coeff_seedHasse_sum i r s v

private lemma coeff_polyHasse {R : Type} [CommRing R] (i : Fin 2) (r : ℕ)
    (f : Polynomial (Seed R)) (a : ℕ) :
    (∑ x ∈ f.support, Polynomial.monomial x (seedHasse i r (f.coeff x))).coeff a =
      seedHasse i r (f.coeff a) := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq']
  split_ifs with ha
  · rfl
  · rw [Polynomial.notMem_support_iff.mp ha, map_zero]

/-- Hasse derivative of order `r` in seed variable `i : Fin 2` on `TrueSource3 R`. -/
def sourceHasse3Ring {R : Type} [CommRing R] (i : Fin 2) (r : ℕ) :
    TrueSource3 R →ₗ[R] TrueSource3 R :=
  let polyHasse : Polynomial (Seed R) →ₗ[R] Polynomial (Seed R) :=
    { toFun := fun f => ∑ a ∈ f.support, Polynomial.monomial a (seedHasse i r (f.coeff a))
      map_add' := fun f g => by
        apply Polynomial.ext; intro a
        rw [Polynomial.coeff_add, coeff_polyHasse, coeff_polyHasse, coeff_polyHasse,
          Polynomial.coeff_add, map_add]
      map_smul' := fun c f => by
        apply Polynomial.ext; intro a
        simp only [RingHom.id_apply]
        rw [coeff_polyHasse, Polynomial.coeff_smul, map_smul, Polynomial.coeff_smul, coeff_polyHasse] }
  have hpolyHasse_zero : polyHasse 0 = 0 := map_zero polyHasse
  have hsrc_coeff : ∀ (P : TrueSource3 R) (e : Fin 4 →₀ ℕ),
      (∑ x ∈ P.support, MvPolynomial.monomial x (polyHasse (P.coeff x))).coeff e =
        polyHasse (P.coeff e) := by
    intro P e
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    split_ifs with he
    · rfl
    · rw [MvPolynomial.notMem_support_iff.mp he, hpolyHasse_zero]
  { toFun := fun P => ∑ e ∈ P.support, MvPolynomial.monomial e (polyHasse (P.coeff e))
    map_add' := fun P Q => by
      apply MvPolynomial.ext; intro e
      rw [MvPolynomial.coeff_add, hsrc_coeff, hsrc_coeff, hsrc_coeff,
        MvPolynomial.coeff_add, map_add]
    map_smul' := fun c P => by
      apply MvPolynomial.ext; intro e
      simp only [RingHom.id_apply]
      rw [hsrc_coeff, MvPolynomial.coeff_smul, map_smul, MvPolynomial.coeff_smul, hsrc_coeff] }

/-- Hasse derivative of order `r` in seed variable `i : Fin 2` on `Source3`. -/
def sourceHasse3 (i : Fin 2) (r : ℕ) : Source3 →ₗ[L] Source3 :=
  sourceHasse3Ring (R := L) i r

lemma sourceCoeff3_sourceHasse3Ring {R : Type} [CommRing R] (i : Fin 2) (r : ℕ)
    (P : TrueSource3 R) (e : Fin 4 →₀ ℕ) (a : ℕ) (u : Exponent) :
    sourceCoeff3 (sourceHasse3Ring i r P) e a u =
      ((u i + r).choose r : R) * sourceCoeff3 P e a (u + Finsupp.single i r) := by
  unfold sourceCoeff3 sourceHasse3Ring
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
  split_ifs with he
  · rw [coeff_polyHasse, coeff_seedHasse]
  · rw [MvPolynomial.notMem_support_iff.mp he, Polynomial.coeff_zero]; simp

lemma coeffAt3_sourceHasse3 (i : Fin 2) (r : ℕ) (P : Source3)
    (e : Fin 4 →₀ ℕ) (a : ℕ) (u : Exponent) :
    coeffAt3 (sourceHasse3 i r P) e a u =
      ((u i + r).choose r : L) * coeffAt3 P e a (u + Finsupp.single i r) :=
  sourceCoeff3_sourceHasse3Ring (R := L) i r P e a u

lemma sourceHasse3_zero (i : Fin 2) (P : Source3) : sourceHasse3 i 0 P = P := by
  apply source3_ext; intro e a u
  rw [coeffAt3_sourceHasse3]; simp

lemma sourceHasse3_comm (i j : Fin 2) (r1 r2 : ℕ) (P : Source3) :
    sourceHasse3 i r1 (sourceHasse3 j r2 P) = sourceHasse3 j r2 (sourceHasse3 i r1 P) := by
  apply source3_ext; intro e a u
  rw [coeffAt3_sourceHasse3, coeffAt3_sourceHasse3, coeffAt3_sourceHasse3, coeffAt3_sourceHasse3]
  have hadd : u + Finsupp.single i r1 + Finsupp.single j r2 =
      u + Finsupp.single j r2 + Finsupp.single i r1 := by abel
  rw [hadd]
  by_cases hij : i = j
  · subst hij
    have h1 : (u + Finsupp.single i r1) i = u i + r1 := by simp
    have h2 : (u + Finsupp.single i r2) i = u i + r2 := by simp
    rw [h1, h2]
    have hbin : (u i + r1).choose r1 * (u i + r1 + r2).choose r2 =
        (u i + r2).choose r2 * (u i + r2 + r1).choose r1 := by
      have ha := Nat.choose_mul (n := u i + r1 + r2) (k := r1 + r2) (s := r1) (by omega)
      have hb := Nat.choose_mul (n := u i + r1 + r2) (k := r1 + r2) (s := r2) (by omega)
      have hc : (r1 + r2).choose r1 = (r1 + r2).choose r2 := by rw [Nat.choose_symm_add]
      have h1' : u i + r1 + r2 - r1 = u i + r2 := by omega
      have h2' : u i + r1 + r2 - r2 = u i + r1 := by omega
      have h3' : r1 + r2 - r1 = r2 := by omega
      have h4' : r1 + r2 - r2 = r1 := by omega
      rw [h1', h3'] at ha
      rw [h2', h4', ← hc] at hb
      have heq : u i + r2 + r1 = u i + r1 + r2 := by omega
      rw [heq]; linarith
    have hcast : (((u i + r1).choose r1 * (u i + r1 + r2).choose r2 : ℕ) : L) =
        (((u i + r2).choose r2 * (u i + r2 + r1).choose r1 : ℕ) : L) := congrArg Nat.cast hbin
    push_cast at hcast
    linear_combination hcast * coeffAt3 P e a (u + Finsupp.single i r2 + Finsupp.single i r1)
  · have h1 : (u + Finsupp.single i r1) j = u j := by
      simp [Finsupp.single_eq_of_ne (Ne.symm hij)]
    have h2 : (u + Finsupp.single j r2) i = u i := by
      simp [Finsupp.single_eq_of_ne hij]
    rw [h1, h2]; ring

/-! ### Section 2: Physical Order-3 Shift, `physical3`, `evalAt3`, and Quartic Contact -/

/-- Order-3 physical Taylor shift at `(x, r)` on `Source3`:
`X ↦ X + x`, `Y ↦ r + η + X·Z - X²·E + X³·W`, fixing `Z, E, W, z₀, z₁`. -/
def atPhysical3 (x r : L) : Source3 →ₐ[L] Source3 :=
  let base : Polynomial SeedPoly →ₐ[L] Polynomial SeedPoly :=
    Polynomial.eval₂AlgHom (IsScalarTower.toAlgHom L SeedPoly (Polynomial SeedPoly))
      (Polynomial.X (R := SeedPoly) + Polynomial.C (MvPolynomial.C x))
      (fun _ => Commute.all _ _)
  let ev : Source3 →ₐ[Polynomial SeedPoly] Source3 :=
    MvPolynomial.aeval
      ![MvPolynomial.C (Polynomial.C (MvPolynomial.C r)) + MvPolynomial.X 0 +
          MvPolynomial.C (Polynomial.X (R := SeedPoly)) * MvPolynomial.X 1 -
          MvPolynomial.C ((Polynomial.X (R := SeedPoly)) ^ 2) * MvPolynomial.X 2 +
          MvPolynomial.C ((Polynomial.X (R := SeedPoly)) ^ 3) * MvPolynomial.X 3,
        MvPolynomial.X 1,
        MvPolynomial.X 2,
        MvPolynomial.X 3]
  (ev.restrictScalars L).comp (MvPolynomial.mapAlgHom (R := L) base)

/-- `seedSlice3 u` commutes with `atPhysical3 x r` and `quadShift x r`! -/
lemma seedSlice3_atPhysical3 (u : Exponent) (x r : L) (P : Source3) :
    seedSlice3 u (atPhysical3 x r P) = quadShift x r (seedSlice3 u P) := by
  let coeffSeed : SeedPoly →ₗ[L] L :=
    { toFun := fun s => s.coeff u
      map_add' := fun s₁ s₂ => MvPolynomial.coeff_add _ _ _
      map_smul' := fun c s => by simp [MvPolynomial.coeff_smul] }
  have hbase_slice (p : Polynomial SeedPoly) :
      seedSlice3 u (MvPolynomial.C (Polynomial.eval₂AlgHom
        (IsScalarTower.toAlgHom L SeedPoly (Polynomial SeedPoly))
        (Polynomial.X (R := SeedPoly) + Polynomial.C (MvPolynomial.C x))
        (fun _ => Commute.all _ _) p)) =
      MvPolynomial.C (Polynomial.taylorAlgHom x
        (∑ a ∈ p.support, Polynomial.monomial a ((p.coeff a).coeff u))) := by
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      have hlin : (∑ a ∈ (p₁ + p₂).support, Polynomial.monomial a (((p₁ + p₂).coeff a).coeff u)) =
          (∑ a ∈ p₁.support, Polynomial.monomial a ((p₁.coeff a).coeff u)) +
          (∑ a ∈ p₂.support, Polynomial.monomial a ((p₂.coeff a).coeff u)) := by
        apply Polynomial.ext; intro a
        rw [Polynomial.coeff_add, coeff_slicePoly, coeff_slicePoly, coeff_slicePoly,
          Polynomial.coeff_add, MvPolynomial.coeff_add]
      rw [map_add, map_add, map_add, hp₁, hp₂, hlin, map_add, map_add]
    | monomial n c =>
      by_cases hc : c = 0
      · subst hc; simp
      · have hsup : (Polynomial.monomial n c).support = {n} := Polynomial.support_monomial n hc
        rw [hsup, Finset.sum_singleton, Polynomial.coeff_monomial_same]
        apply MvPolynomial.ext; intro e
        apply Polynomial.ext; intro a
        change coeff3 (seedSlice3 u _) e a = _
        rw [coeff3_seedSlice3]
        simp only [coeffAt3, MvPolynomial.coeff_C]
        split_ifs with he
        · subst he
          rw [Polynomial.eval₂AlgHom_apply, Polynomial.eval₂_monomial]
          change (((Polynomial.C c * (Polynomial.X + Polynomial.C (MvPolynomial.C x)) ^ n).coeff a).coeff u) =
            (Polynomial.taylorAlgHom x (Polynomial.monomial n (c.coeff u))).coeff a
          rw [Polynomial.coeff_C_mul, add_pow, Polynomial.finsetSum_coeff]
          have hsum_coeff :
              (∑ k ∈ Finset.range (n + 1),
                ((Polynomial.X (R := SeedPoly)) ^ k * (Polynomial.C (MvPolynomial.C x)) ^ (n - k) *
                  (n.choose k : Polynomial SeedPoly)).coeff a) =
              if a < n + 1 then MvPolynomial.C (x ^ (n - a) * (n.choose a : L)) else 0 := by
            have hterm : ∀ k ∈ Finset.range (n + 1),
                ((Polynomial.X (R := SeedPoly)) ^ k * (Polynomial.C (MvPolynomial.C x)) ^ (n - k) *
                  (n.choose k : Polynomial SeedPoly)).coeff a =
                if k = a then MvPolynomial.C (x ^ (n - k) * (n.choose k : L)) else 0 := by
              intro k _
              rw [← Polynomial.C_pow, show (n.choose k : Polynomial SeedPoly) =
                Polynomial.C (MvPolynomial.C (n.choose k : L)) by simp,
                mul_assoc, ← Polynomial.C_mul, mul_comm (Polynomial.X ^ k),
                Polynomial.coeff_C_mul_X_pow]
              split_ifs with h1 h2
              · simp [map_mul, map_pow]
              · omega
              · omega
              · rfl
            rw [Finset.sum_congr rfl hterm]
            simp only [Finset.sum_ite_eq', Finset.mem_range]
          rw [hsum_coeff]
          have htay : (Polynomial.taylorAlgHom x (Polynomial.monomial n (c.coeff u))).coeff a =
              if a < n + 1 then c.coeff u * (x ^ (n - a) * (n.choose a : L)) else 0 := by
            change (Polynomial.taylor x (Polynomial.monomial n (c.coeff u))).coeff a = _
            rw [Polynomial.taylor_coeff, Polynomial.hasseDeriv_monomial]
            split_ifs with hlt
            · rw [Polynomial.eval_monomial]; ring
            · have hgt : n < a := by omega
              rw [Nat.choose_eq_zero_of_lt hgt]; simp
          rw [htay]
          split_ifs with hlt
          · rw [mul_comm c, MvPolynomial.coeff_C_mul]; ring
          · simp
        · rfl
  -- Check by induction on `P : Source3` using `MvPolynomial.induction_on'` (monomials)!
  have hmul_X_slice (q : Source3) (k : Fin 4) :
      seedSlice3 u (q * MvPolynomial.X k) = seedSlice3 u q * MvPolynomial.X k := by
    apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a
    change coeff3 (seedSlice3 u (q * MvPolynomial.X k)) e a =
      coeff3 (seedSlice3 u q * MvPolynomial.X k) e a
    rw [coeff3_seedSlice3, coeffAt3, coeff3, MvPolynomial.coeff_mul_X', MvPolynomial.coeff_mul_X']
    split_ifs with hk
    · exact (coeff3_seedSlice3 u q _ a).symm
    · simp
  have hmul_poly_slice (p : Polynomial L) (q : Source3) :
      seedSlice3 u (MvPolynomial.C (p.map (MvPolynomial.C (R := L) (σ := Fin 2))) * q) =
      MvPolynomial.C p * seedSlice3 u q := by
    apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a
    change coeff3 (seedSlice3 u _) e a = coeff3 _ e a
    rw [coeff3_seedSlice3, coeffAt3, coeff3, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
      Polynomial.coeff_mul, Polynomial.coeff_mul, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [Polynomial.coeff_map, MvPolynomial.coeff_C_mul]
    exact congrArg (p.coeff ij.1 * ·) (coeff3_seedSlice3 u q e ij.2).symm
  have hshift_Y (q : Source3) :
      seedSlice3 u (atPhysical3 x r (MvPolynomial.X 0) * q) =
      quadShift x r (MvPolynomial.X 0) * seedSlice3 u q := by
    have hL : atPhysical3 x r (MvPolynomial.X 0) =
        MvPolynomial.C ((Polynomial.C r).map MvPolynomial.C) + MvPolynomial.X 0 +
          MvPolynomial.C ((Polynomial.X : Polynomial L).map MvPolynomial.C) * MvPolynomial.X 1 -
          MvPolynomial.C (((Polynomial.X : Polynomial L) ^ 2).map MvPolynomial.C) * MvPolynomial.X 2 +
          MvPolynomial.C (((Polynomial.X : Polynomial L) ^ 3).map MvPolynomial.C) * MvPolynomial.X 3 := by
      simp [atPhysical3, Polynomial.map_C, Polynomial.map_X, Polynomial.map_pow]
    have hR : quadShift x r (MvPolynomial.X 0) =
        MvPolynomial.C (Polynomial.C r) + MvPolynomial.X 0 +
          MvPolynomial.C Polynomial.X * MvPolynomial.X 1 -
          MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 2 +
          MvPolynomial.C (Polynomial.X ^ 3) * MvPolynomial.X 3 := by
      rw [quadShift_apply, Koala7065.QuadNodeRank.recenter3_X0, map_add,
        Koala7065.QuadNodeRank.pureQuadShift_C, Koala7065.QuadNodeRank.pureQuadShift_X0,
        map_pow, map_pow]
      ring
    rw [hL, hR]
    have h1 := hmul_poly_slice (Polynomial.C r) q
    have h2 : seedSlice3 u (MvPolynomial.X 0 * q) = MvPolynomial.X 0 * seedSlice3 u q := by
      rw [mul_comm, hmul_X_slice, mul_comm]
    have h3 : seedSlice3 u (MvPolynomial.C (Polynomial.X.map MvPolynomial.C) * MvPolynomial.X 1 * q) =
        MvPolynomial.C Polynomial.X * MvPolynomial.X 1 * seedSlice3 u q := by
      rw [mul_assoc, hmul_poly_slice, mul_comm (MvPolynomial.X 1), hmul_X_slice]; ring
    have h4 : seedSlice3 u (MvPolynomial.C ((Polynomial.X ^ 2).map MvPolynomial.C) * MvPolynomial.X 2 * q) =
        MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 2 * seedSlice3 u q := by
      rw [mul_assoc, hmul_poly_slice, mul_comm (MvPolynomial.X 2), hmul_X_slice]; ring
    have h5 : seedSlice3 u (MvPolynomial.C ((Polynomial.X ^ 3).map MvPolynomial.C) * MvPolynomial.X 3 * q) =
        MvPolynomial.C (Polynomial.X ^ 3) * MvPolynomial.X 3 * seedSlice3 u q := by
      rw [mul_assoc, hmul_poly_slice, mul_comm (MvPolynomial.X 3), hmul_X_slice]; ring
    simp only [add_mul, sub_mul, map_add, map_sub, h1, h2, h3, h4, h5]
  induction P using MvPolynomial.induction_on with
  | C p =>
    have h1 : atPhysical3 x r (MvPolynomial.C p) =
        MvPolynomial.C (Polynomial.eval₂AlgHom
          (IsScalarTower.toAlgHom L SeedPoly (Polynomial SeedPoly))
          (Polynomial.X (R := SeedPoly) + Polynomial.C (MvPolynomial.C x))
          (fun _ => Commute.all _ _) p) := by
      simp [atPhysical3]
    rw [h1, hbase_slice p]
    have h2 : seedSlice3 u (MvPolynomial.C p) =
        MvPolynomial.C (∑ a ∈ p.support, Polynomial.monomial a ((p.coeff a).coeff u)) := by
      apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a
      change coeff3 (seedSlice3 u (MvPolynomial.C p)) e a = _
      rw [coeff3_seedSlice3, coeffAt3, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
      split_ifs with he
      · exact (coeff_slicePoly u p a).symm
      · rfl
    rw [h2, quadShift_apply, Koala7065.QuadNodeRank.recenter3_C,
      Koala7065.QuadNodeRank.pureQuadShift_C]
    rfl
  | add P₁ P₂ h₁ h₂ =>
    rw [map_add, map_add, map_add, map_add, h₁, h₂]
  | mul_X P₁ k h₁ =>
    fin_cases k
    · change seedSlice3 u (atPhysical3 x r (P₁ * MvPolynomial.X 0)) =
        quadShift x r (seedSlice3 u (P₁ * MvPolynomial.X 0))
      rw [map_mul, mul_comm (atPhysical3 x r P₁), hshift_Y, h₁, hmul_X_slice, map_mul, mul_comm]
    · change seedSlice3 u (atPhysical3 x r (P₁ * MvPolynomial.X 1)) =
        quadShift x r (seedSlice3 u (P₁ * MvPolynomial.X 1))
      have hX : atPhysical3 x r (MvPolynomial.X (1 : Fin 4)) = MvPolynomial.X 1 := by simp [atPhysical3]
      have hX' : quadShift x r (MvPolynomial.X (1 : Fin 4)) = MvPolynomial.X 1 := by
        rw [quadShift_apply, Koala7065.QuadNodeRank.recenter3_X1, Koala7065.QuadNodeRank.pureQuadShift_X1]
      rw [map_mul, hX, hmul_X_slice, h₁, hmul_X_slice, map_mul, hX']
    · change seedSlice3 u (atPhysical3 x r (P₁ * MvPolynomial.X 2)) =
        quadShift x r (seedSlice3 u (P₁ * MvPolynomial.X 2))
      have hX : atPhysical3 x r (MvPolynomial.X (2 : Fin 4)) = MvPolynomial.X 2 := by simp [atPhysical3]
      have hX' : quadShift x r (MvPolynomial.X (2 : Fin 4)) = MvPolynomial.X 2 := by
        rw [quadShift_apply, Koala7065.QuadNodeRank.recenter3_X2, Koala7065.QuadNodeRank.pureQuadShift_X2]
      rw [map_mul, hX, hmul_X_slice, h₁, hmul_X_slice, map_mul, hX']
    · change seedSlice3 u (atPhysical3 x r (P₁ * MvPolynomial.X 3)) =
        quadShift x r (seedSlice3 u (P₁ * MvPolynomial.X 3))
      have hX : atPhysical3 x r (MvPolynomial.X (3 : Fin 4)) = MvPolynomial.X 3 := by simp [atPhysical3]
      have hX' : quadShift x r (MvPolynomial.X (3 : Fin 4)) = MvPolynomial.X 3 := by
        rw [quadShift_apply, Koala7065.QuadNodeRank.recenter3_X3, Koala7065.QuadNodeRank.pureQuadShift_X3]
      rw [map_mul, hX, hmul_X_slice, h₁, hmul_X_slice, map_mul, hX']

/-- Order-3 physical node contact subspace on `Source3`: contact weight `a + 4 * e 0 < m`. -/
def physical3 (word : I → L) (m : ℕ) : Submodule L Source3 where
  carrier := {P | ∀ i e a u, contactWeight e a < m →
    coeffAt3 (atPhysical3 (nodeL i) (word i) P) e a u = 0}
  zero_mem' := by intro _ _ _ _ _; simp [coeffAt3]
  add_mem' := by
    intro P Q hP hQ i e a u hlt
    rw [map_add, coeffAt3_add, hP i e a u hlt, hQ i e a u hlt, add_zero]
  smul_mem' := by
    intro b P hP i e a u hlt
    rw [map_smul, coeffAt3_smul, hP i e a u hlt, mul_zero]

lemma coeffAt3_atPhysical3_sourceHasse3 (i : Fin 2) (r : ℕ) (x y : L) (P : Source3)
    (e : Fin 4 →₀ ℕ) (a : ℕ) (u : Exponent) :
    coeffAt3 (atPhysical3 x y (sourceHasse3 i r P)) e a u =
      ((u i + r).choose r : L) * coeffAt3 (atPhysical3 x y P) e a (u + Finsupp.single i r) := by
  have h1 := coeff3_seedSlice3 u (atPhysical3 x y (sourceHasse3 i r P)) e a
  rw [seedSlice3_atPhysical3] at h1
  have hslice : seedSlice3 u (sourceHasse3 i r P) =
      ((u i + r).choose r : L) • seedSlice3 (u + Finsupp.single i r) P := by
    apply Koala7065.QuadNodeRank.jetPolys3_ext; intro d b
    rw [Koala7065.QuadNodeRank.coeff3_smul, coeff3_seedSlice3, coeff3_seedSlice3,
      coeffAt3_sourceHasse3]
  rw [hslice, map_smul, Koala7065.QuadNodeRank.coeff3_smul, ← seedSlice3_atPhysical3,
    coeff3_seedSlice3] at h1
  exact h1.symm

lemma mem_physical3_sourceHasse3 (word : I → L) (m : ℕ) (i : Fin 2) (r : ℕ)
    {P : Source3} (hP : P ∈ physical3 word m) :
    sourceHasse3 i r P ∈ physical3 word m := by
  intro j e a u hlt
  rw [coeffAt3_atPhysical3_sourceHasse3, hP j e a (u + Finsupp.single i r) hlt, mul_zero]

/-- Evaluate `Source3` at `(z, S)` by setting `z ↦ seedPair z` and
`(Y, Z, E, W) ↦ (liftPoly S, (liftPoly S)', H₂(liftPoly S), H₃(liftPoly S))`. -/
def evalAt3 (P : Source3) (z : K) (S : Polynomial K) : Polynomial L :=
  let base : Polynomial SeedPoly →+* Polynomial L := Polynomial.mapRingHom (evalSeedAt z)
  let sL := liftPoly S
  MvPolynomial.eval₂Hom base ![sL, sL.derivative, hasse2 sL, hasse3 sL] P

@[simp] lemma evalAt3_add (P Q : Source3) (z : K) (S : Polynomial K) :
    evalAt3 (P + Q) z S = evalAt3 P z S + evalAt3 Q z S := map_add _ P Q

@[simp] lemma evalAt3_mul (P Q : Source3) (z : K) (S : Polynomial K) :
    evalAt3 (P * Q) z S = evalAt3 P z S * evalAt3 Q z S := map_mul _ P Q

@[simp] lemma evalAt3_C (f : Polynomial SeedPoly) (z : K) (S : Polynomial K) :
    evalAt3 (MvPolynomial.C f) z S = f.map (evalSeedAt z) := by simp [evalAt3]

/-- Contact at a single agreed node `k`: `P ∈ physical3 word m` implies
`(X - C (nodeL k))^m ∣ evalAt3 P z S`. -/
theorem evalAt3_contact {word : I → L} {m : ℕ} {P : Source3} (hP : P ∈ physical3 word m)
    (z : K) (S : Polynomial K) (k : I) (hhit : (liftPoly S).eval (nodeL k) = word k) :
    (Polynomial.X - Polynomial.C (nodeL k)) ^ m ∣ evalAt3 P z S := by
  let x := nodeL k
  let r := word k
  let sL := liftPoly S
  let t : Polynomial L := Polynomial.X - Polynomial.C x
  let η : Polynomial L :=
    sL - Polynomial.C r - t * sL.derivative + t ^ 2 * hasse2 sL - t ^ 3 * hasse3 sL
  have hη : t ^ 4 ∣ η := quartic_remainder_dvd sL x r hhit
  let baseEv : Polynomial SeedPoly →+* Polynomial L :=
    Polynomial.eval₂RingHom (Polynomial.C.comp (evalSeedAt z)) t
  let evPhys : Source3 →+* Polynomial L :=
    MvPolynomial.eval₂Hom baseEv ![η, sL.derivative, hasse2 sL, hasse3 sL]
  have hcomp : evPhys (atPhysical3 x r P) = evalAt3 P z S := by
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
          ![sL, sL.derivative, hasse2 sL, hasse3 sL] := by
      apply MvPolynomial.ringHom_ext
      · intro q
        have h1 : atPhysical3 x r (MvPolynomial.C q) =
            MvPolynomial.C (Polynomial.eval₂AlgHom (IsScalarTower.toAlgHom L SeedPoly (Polynomial SeedPoly))
              (Polynomial.X (R := SeedPoly) + Polynomial.C (MvPolynomial.C x))
              (fun _ => Commute.all _ _) q) := by simp [atPhysical3]
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h1, evPhys,
          MvPolynomial.eval₂Hom_C, Polynomial.coe_mapRingHom]
        exact hbase_comp q
      · intro j
        fin_cases j
        · dsimp only [Fin.mk_zero]
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, atPhysical3,
            evPhys, MvPolynomial.eval₂Hom_X', AlgHom.comp_apply, AlgHom.coe_restrictScalars',
            MvPolynomial.mapAlgHom_apply, MvPolynomial.map_X, MvPolynomial.aeval_X,
            Matrix.cons_val_zero, map_add, map_sub, map_mul, map_pow, MvPolynomial.eval₂Hom_C,
            baseEv, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X,
            RingHom.comp_apply]
          have hcr : evalSeedAt z (MvPolynomial.C r) = r := by simp [evalSeedAt]
          rw [hcr]
          simp only [Matrix.cons_val_one, Matrix.cons_val, η]
          ring
        · simp [atPhysical3, evPhys]
        · simp [atPhysical3, evPhys]
        · simp [atPhysical3, evPhys]
    exact RingHom.congr_fun hhom P
  rw [← hcomp]
  set Q := atPhysical3 x r P
  rw [Q.as_sum, map_sum]
  refine Finset.dvd_sum fun e _ => ?_
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
    (fun _ _ => pow_zero _), Fin.prod_univ_four]
  simp only [evPhys, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_mul, map_pow]
  rw [(Q.coeff e).as_sum_support_C_mul_X_pow, map_sum, Finset.sum_mul]
  refine Finset.dvd_sum fun a ha => ?_
  have hge : m ≤ contactWeight e a := by
    by_contra hlt
    push Not at hlt
    have hcoeff0 : (Q.coeff e).coeff a = 0 := by
      apply MvPolynomial.ext; intro u
      exact hP k e a u hlt
    exact Polynomial.mem_support_iff.mp ha hcoeff0
  rw [map_mul, map_pow]
  have hbaseX : baseEv Polynomial.X = t := by simp [baseEv]
  rw [hbaseX]
  have hpow : t ^ m ∣ t ^ a * η ^ e 0 := by
    have h1 : t ^ (4 * e 0) ∣ η ^ e 0 := by
      rw [pow_mul]; exact pow_dvd_pow_of_dvd hη (e 0)
    have h2 : t ^ (a + 4 * e 0) ∣ t ^ a * η ^ e 0 := by
      rw [pow_add]; exact mul_dvd_mul_left (t ^ a) h1
    exact (pow_dvd_pow t hge).trans h2
  have hre : baseEv (Polynomial.C ((Q.coeff e).coeff a)) * t ^ a *
      (η ^ e 0 * sL.derivative ^ e 1 * hasse2 sL ^ e 2 * hasse3 sL ^ e 3) =
      (t ^ a * η ^ e 0) * (baseEv (Polynomial.C ((Q.coeff e).coeff a)) *
        (sL.derivative ^ e 1 * hasse2 sL ^ e 2 * hasse3 sL ^ e 3)) := by ring
  rw [hre]
  exact dvd_mul_of_dvd_left hpow _

/-! ### Section 3: Order-3 Rectangular & Weighted Ambient Spaces and Physical Codimension -/

/-- Rectangular ambient subspace of `Source3` supported on `QuadBox B J C D` and `RectParam A₀ A₁`. -/
def QuadRectAmbient (B J C D A₀ A₁ : ℕ) : Submodule L Source3 where
  carrier := {P | ∀ e a u, ¬ (QuadBox B J C D e ∧ RectParam A₀ A₁ u) → coeffAt3 P e a u = 0}
  zero_mem' := by intro _ _ _ _; simp
  add_mem' := by
    intro P Q hP hQ e a u hne
    rw [coeffAt3_add, hP e a u hne, hQ e a u hne, add_zero]
  smul_mem' := by
    intro b P hP e a u hne
    rw [coeffAt3_smul, hP e a u hne, mul_zero]

/-- Weighted ambient subspace of `Source3`: `QuadBox B J C D`, `RectParam A₀ A₁`, and
`a + k * quadGrade e < W + quadJetOrder e`. -/
def QuadWeightedAmbient (B J C D A₀ A₁ k W : ℕ) : Submodule L Source3 where
  carrier := {P | ∀ e a u,
    ¬ (QuadBox B J C D e ∧ RectParam A₀ A₁ u ∧ a + k * quadGrade e < W + quadJetOrder e) →
      coeffAt3 P e a u = 0}
  zero_mem' := by intro _ _ _ _; simp
  add_mem' := by
    intro P Q hP hQ e a u hne
    rw [coeffAt3_add, hP e a u hne, hQ e a u hne, add_zero]
  smul_mem' := by
    intro b P hP e a u hne
    rw [coeffAt3_smul, hP e a u hne, mul_zero]

lemma quadWeightedAmbient_le_rect (B J C D A₀ A₁ k W : ℕ) :
    QuadWeightedAmbient B J C D A₀ A₁ k W ≤ QuadRectAmbient B J C D A₀ A₁ :=
  fun _ hP e a u hne => hP e a u (fun h => hne ⟨h.1, h.2.1⟩)

lemma sourceHasse3_mem_quadWeightedAmbient (i : Fin 2) (r : ℕ) {B J C D A₀ A₁ k W : ℕ}
    {P : Source3} (hP : P ∈ QuadWeightedAmbient B J C D A₀ A₁ k W) :
    sourceHasse3 i r P ∈ QuadWeightedAmbient B J C D A₀ A₁ k W := by
  intro e a u hne
  rw [coeffAt3_sourceHasse3]
  have hne' : ¬ (QuadBox B J C D e ∧ RectParam A₀ A₁ (u + Finsupp.single i r) ∧
      a + k * quadGrade e < W + quadJetOrder e) := by
    rintro ⟨h1, ⟨h20, h21⟩, h3⟩
    apply hne
    refine ⟨h1, ⟨?_, ?_⟩, h3⟩
    · have : u 0 ≤ (u + Finsupp.single i r) 0 := by simp
      omega
    · have : u 1 ≤ (u + Finsupp.single i r) 1 := by simp
      omega
  rw [hP e a (u + Finsupp.single i r) hne', mul_zero]

/-- Exact finite-dimensionality and `finrank` lower bound for `QuadWeightedAmbient`. -/
theorem quadWeightedAmbient_finite_and_finrank (B J C D A₀ A₁ k W : ℕ) :
    Module.Finite L (QuadWeightedAmbient B J C D A₀ A₁ k W) ∧
    ((A₀ + 1 : ℤ) * (A₁ + 1 : ℤ)) *
      ((W : ℤ) * (quadCard B J C D : ℤ) - (k : ℤ) * (quadSumQ B J C D : ℤ) +
        (quadSumV B J C D : ℤ)) ≤
      (Module.finrank L (QuadWeightedAmbient B J C D A₀ A₁ k W) : ℤ) := by
  let RectSet : Finset Exponent :=
    ((Finset.range (A₀ + 1)) ×ˢ (Finset.range (A₁ + 1))).map
      ⟨fun p => Finsupp.equivFunOnFinite.symm ![p.1, p.2], by
        intro p₁ p₂ h
        have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
        have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
        ext <;> simpa using (by first | exact h0 | exact h1)⟩
  have hRect_card : RectSet.card = (A₀ + 1) * (A₁ + 1) := by simp [RectSet]
  have hRect_mem (u : Exponent) : u ∈ RectSet ↔ RectParam A₀ A₁ u := by
    simp only [RectSet, Finset.mem_map, Finset.mem_product, Finset.mem_range, RectParam]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      exact ⟨by change a ≤ A₀; omega, by change b ≤ A₁; omega⟩
    · rintro ⟨h0, h1⟩; refine ⟨(u 0, u 1), ⟨by omega, by omega⟩, ?_⟩
      ext j; fin_cases j <;> rfl
  let idxSet : Finset ((Fin 4 →₀ ℕ) × ℕ × Exponent) :=
    (quadBoxFinset B J C D).biUnion fun e =>
      (Finset.range (W + quadJetOrder e - k * quadGrade e)).biUnion fun a =>
        RectSet.image fun u => (e, a, u)
  have hidx_mem (eau : (Fin 4 →₀ ℕ) × ℕ × Exponent) :
      eau ∈ idxSet ↔ QuadBox B J C D eau.1 ∧ RectParam A₀ A₁ eau.2.2 ∧
        eau.2.1 + k * quadGrade eau.1 < W + quadJetOrder eau.1 := by
    rcases eau with ⟨e, a, u⟩
    simp only [idxSet, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range,
      mem_quadBoxFinset_iff, hRect_mem, Prod.mk.injEq]
    constructor
    · rintro ⟨e', he', a', ha', u', hu', rfl, rfl, rfl⟩
      exact ⟨he', hu', by omega⟩
    · rintro ⟨he, hu, hlt⟩
      exact ⟨e, he, a, by omega, u, hu, rfl, rfl, rfl⟩
  let basisFun (eau : idxSet) : QuadWeightedAmbient B J C D A₀ A₁ k W :=
    ⟨MvPolynomial.monomial eau.1.1 (Polynomial.monomial eau.1.2.1 (MvPolynomial.monomial eau.1.2.2 (1 : L))),
      by
        intro e a u hne
        rw [coeffAt3_monomial]
        split_ifs with h
        · rcases h with ⟨rfl, rfl, rfl⟩
          exact (hne ((hidx_mem _).mp eau.2)).elim
        · rfl⟩
  have hli : LinearIndependent L basisFun := by
    rw [Fintype.linearIndependent_iff]
    intro g hsum eau
    have hc := congrArg (fun P : QuadWeightedAmbient B J C D A₀ A₁ k W =>
      coeffAt3 P.1 eau.1.1 eau.1.2.1 eau.1.2.2) hsum
    rw [ZeroMemClass.coe_zero, coeffAt3_zero, Submodule.coe_sum] at hc
    have hcoeff_sum (s : Finset idxSet) :
        coeffAt3 (∑ x ∈ s, (g x • basisFun x : QuadWeightedAmbient B J C D A₀ A₁ k W).1)
            eau.1.1 eau.1.2.1 eau.1.2.2 =
          ∑ x ∈ s, g x * coeffAt3 (basisFun x).1 eau.1.1 eau.1.2.1 eau.1.2.2 := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert x s hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx, coeffAt3_add, SetLike.val_smul,
          coeffAt3_smul, ih]
    rw [hcoeff_sum, Finset.sum_eq_single eau] at hc
    · have h1 : coeffAt3 (basisFun eau).1 eau.1.1 eau.1.2.1 eau.1.2.2 = 1 := by
        simp [basisFun, coeffAt3_monomial]
      simpa [h1] using hc
    · intro x _ hne
      have h0 : coeffAt3 (basisFun x).1 eau.1.1 eau.1.2.1 eau.1.2.2 = 0 := by
        rw [show (basisFun x).1 = _ from rfl, coeffAt3_monomial, if_neg]
        rintro ⟨h1, h2, h3⟩
        exact hne (Subtype.ext (Prod.ext h1 (Prod.ext h2 h3)))
      rw [h0, mul_zero]
    · intro h'; exact (h' (Finset.mem_univ _)).elim
  have hspan : Submodule.span L (Set.range basisFun) = ⊤ := by
    rw [eq_top_iff]
    intro ⟨P, hP⟩ _
    have hsum : (⟨P, hP⟩ : QuadWeightedAmbient B J C D A₀ A₁ k W) =
        ∑ eau : idxSet, coeffAt3 P eau.1.1 eau.1.2.1 eau.1.2.2 • basisFun eau := by
      apply Subtype.ext
      apply source3_ext; intro e a u
      rw [Submodule.coe_sum]
      have hcoeff_sum (s : Finset idxSet) :
          coeffAt3 (∑ x ∈ s, (coeffAt3 P x.1.1 x.1.2.1 x.1.2.2 • basisFun x :
              QuadWeightedAmbient B J C D A₀ A₁ k W).1) e a u =
            ∑ x ∈ s, coeffAt3 P x.1.1 x.1.2.1 x.1.2.2 * coeffAt3 (basisFun x).1 e a u := by
        induction s using Finset.induction_on with
        | empty => simp
        | insert x s hx ih =>
          rw [Finset.sum_insert hx, Finset.sum_insert hx, coeffAt3_add, SetLike.val_smul,
            coeffAt3_smul, ih]
      rw [hcoeff_sum]
      by_cases hmem : (e, a, u) ∈ idxSet
      · rw [Finset.sum_eq_single ⟨(e, a, u), hmem⟩]
        · simp [basisFun, coeffAt3_monomial]
        · intro x _ hne
          have h0 : coeffAt3 (basisFun x).1 e a u = 0 := by
            rw [show (basisFun x).1 = _ from rfl, coeffAt3_monomial, if_neg]
            rintro ⟨h1, h2, h3⟩
            exact hne (Subtype.ext (Prod.ext h1 (Prod.ext h2 h3)))
          rw [h0, mul_zero]
        · intro h'; exact (h' (Finset.mem_univ _)).elim
      · rw [Finset.sum_eq_zero]
        · exact hP e a u (fun hc => hmem ((hidx_mem (e, a, u)).mpr hc))
        · intro x _
          have h0 : coeffAt3 (basisFun x).1 e a u = 0 := by
            rw [show (basisFun x).1 = _ from rfl, coeffAt3_monomial, if_neg]
            rintro ⟨h1, h2, h3⟩
            exact hmem (by rw [← h1, ← h2, ← h3]; exact x.2)
          rw [h0, mul_zero]
    rw [hsum]
    exact Submodule.sum_mem _ fun eau _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨eau, rfl⟩)
  let b := Module.Basis.mk hli (le_of_eq hspan.symm)
  have hfin : Module.Finite L (QuadWeightedAmbient B J C D A₀ A₁ k W) := Module.Finite.of_basis b
  have hfr : Module.finrank L (QuadWeightedAmbient B J C D A₀ A₁ k W) = idxSet.card := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_coe]
  have hcard : idxSet.card =
      ((A₀ + 1) * (A₁ + 1)) * ∑ e ∈ quadBoxFinset B J C D, (W + quadJetOrder e - k * quadGrade e) := by
    unfold idxSet
    rw [Finset.card_biUnion]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.card_biUnion]
      · have hinner : ∀ a ∈ Finset.range (W + quadJetOrder e - k * quadGrade e),
            (Finset.image (fun u => (e, a, u)) RectSet).card = (A₀ + 1) * (A₁ + 1) := by
          intro a _
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2),
            hRect_card]
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
      · intro a₁ _ a₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro x hx₁ hx₂
        simp only [Finset.mem_image] at hx₁ hx₂
        obtain ⟨_, _, rfl⟩ := hx₁; obtain ⟨_, _, hEq⟩ := hx₂
        exact hne (Prod.mk.inj (Prod.mk.inj hEq).2).1.symm
    · intro e₁ _ e₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro x hx₁ hx₂
      simp only [Finset.mem_biUnion, Finset.mem_image] at hx₁ hx₂
      obtain ⟨_, _, _, _, rfl⟩ := hx₁; obtain ⟨_, _, _, _, hEq⟩ := hx₂
      exact hne (Prod.mk.inj hEq).1.symm
  refine ⟨hfin, ?_⟩
  rw [hfr, hcard]
  obtain ⟨hc, hsq, hsv⟩ := quadBoxFinset_moments B J C D
  have hsum_ge :
      (W : ℤ) * (quadCard B J C D : ℤ) - (k : ℤ) * (quadSumQ B J C D : ℤ) + (quadSumV B J C D : ℤ) ≤
      ((∑ e ∈ quadBoxFinset B J C D, (W + quadJetOrder e - k * quadGrade e) : ℕ) : ℤ) := by
    rw [← hc, ← hsq, ← hsv, Finset.card_eq_sum_ones]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    simp only [mul_one]
    omega
  have hnonneg : (0 : ℤ) ≤ (((A₀ + 1) * (A₁ + 1) : ℕ) : ℤ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hsum_ge hnonneg
  simpa [Nat.cast_mul, Nat.cast_add] using hmul

/-- Evaluation degree bound for `QuadWeightedAmbient`: `(evalAt3 P z S).natDegree < W`. -/
theorem evalAt3_natDegree_lt_of_quadWeighted {B J C D A₀ A₁ k W : ℕ} (hk : 3 ≤ k) (hW : 0 < W)
    {P : Source3} (hP : P ∈ QuadWeightedAmbient B J C D A₀ A₁ k W)
    (z : K) (S : Polynomial K) (hdeg : (liftPoly S).natDegree ≤ k) :
    (evalAt3 P z S).natDegree < W := by
  set sL := liftPoly S
  have h1 : sL.derivative.natDegree ≤ k - 1 :=
    (Polynomial.natDegree_derivative_le (p := sL)).trans (by omega)
  have h2 : (hasse2 sL).natDegree ≤ k - 2 := (hasse2_natDegree_le sL).trans (by omega)
  have h3 : (hasse3 sL).natDegree ≤ k - 3 := (hasse3_natDegree_le sL).trans (by omega)
  have hterm : ∀ e ∈ P.support,
      ((P.coeff e).map (evalSeedAt z) *
        (sL ^ e 0 * sL.derivative ^ e 1 * hasse2 sL ^ e 2 * hasse3 sL ^ e 3)).natDegree < W := by
    intro e he
    have hcoeff_lt : ∀ a ∈ (P.coeff e).support, a + k * quadGrade e < W + quadJetOrder e := by
      intro a ha
      by_contra hnot
      have h0 : (P.coeff e).coeff a = 0 := by
        apply MvPolynomial.ext; intro u
        exact hP e a u (fun hc => hnot hc.2.2)
      exact Polynomial.mem_support_iff.mp ha h0
    have hmap_deg : ((P.coeff e).map (evalSeedAt z)).natDegree + k * quadGrade e < W + quadJetOrder e := by
      have hne_ce : P.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
      have hle_ce : ((P.coeff e).map (evalSeedAt z)).natDegree ≤ (P.coeff e).natDegree :=
        Polynomial.natDegree_map_le
      have hmem_deg : (P.coeff e).natDegree ∈ (P.coeff e).support :=
        Polynomial.mem_support_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hne_ce)
      have := hcoeff_lt _ hmem_deg
      omega
    have hjet_deg : (sL ^ e 0 * sL.derivative ^ e 1 * hasse2 sL ^ e 2 * hasse3 sL ^ e 3).natDegree +
        quadJetOrder e ≤ k * quadGrade e := by
      have d0 : (sL ^ e 0).natDegree ≤ e 0 * k :=
        (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left _ hdeg)
      have d1 : (sL.derivative ^ e 1).natDegree ≤ e 1 * (k - 1) :=
        (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left _ h1)
      have d2 : (hasse2 sL ^ e 2).natDegree ≤ e 2 * (k - 2) :=
        (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left _ h2)
      have d3 : (hasse3 sL ^ e 3).natDegree ≤ e 3 * (k - 3) :=
        (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left _ h3)
      have hmul := (Polynomial.natDegree_mul_le).trans (Nat.add_le_add
        ((Polynomial.natDegree_mul_le).trans (Nat.add_le_add
          ((Polynomial.natDegree_mul_le).trans (Nat.add_le_add d0 d1)) d2)) d3)
      unfold quadGrade quadJetOrder
      have hk1 : e 1 * (k - 1) + e 1 = e 1 * k := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
      have hk2 : e 2 * (k - 2) + 2 * e 2 = e 2 * k := by
        calc e 2 * (k - 2) + 2 * e 2 = e 2 * (k - 2) + e 2 * 2 := by ring
          _ = e 2 * ((k - 2) + 2) := (Nat.mul_add _ _ _).symm
          _ = e 2 * k := by rw [Nat.sub_add_cancel (by omega)]
      have hk3 : e 3 * (k - 3) + 3 * e 3 = e 3 * k := by
        calc e 3 * (k - 3) + 3 * e 3 = e 3 * (k - 3) + e 3 * 3 := by ring
          _ = e 3 * ((k - 3) + 3) := (Nat.mul_add _ _ _).symm
          _ = e 3 * k := by rw [Nat.sub_add_cancel hk]
      have hmul_sum : k * (e 0 + e 1 + e 2 + e 3) = e 0 * k + e 1 * k + e 2 * k + e 3 * k := by ring
      omega
    have hprod := Polynomial.natDegree_mul_le
      (p := (P.coeff e).map (evalSeedAt z))
      (q := sL ^ e 0 * sL.derivative ^ e 1 * hasse2 sL ^ e 2 * hasse3 sL ^ e 3)
    omega
  rw [evalAt3, P.as_sum, map_sum]
  refine (Polynomial.natDegree_sum_le_of_forall_le P.support _ fun e he => ?_).trans_lt (by omega : W - 1 < W)
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
    (fun _ _ => pow_zero _), Fin.prod_univ_four]
  simp only [MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', Polynomial.coe_mapRingHom,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_mul, map_pow]
  have := hterm e he
  dsimp only [sL] at this
  omega

set_option maxSynthPendingDepth 16 in
/-- **Global Order-3 Physical Node Codimension Bound (`quadPhysical_codim_le`):**
Wired directly to Phase A's `QuadNodeRank7065.totalBlockImage` and `finrank_totalBlockImage_le`. -/
theorem quadPhysical_codim_le {B J C D A₀ A₁ m : ℕ} {U : Submodule L Source3}
    [Module.Finite L U] (hU : U ≤ QuadRectAmbient B J C D A₀ A₁) (word : I → L) :
    Module.finrank L U ≤
      Fintype.card I * ((A₀ + 1) * (A₁ + 1) * rank3 m B J C D) +
        Module.finrank L (U ⊓ physical3 word m : Submodule L Source3) := by
  let RectSet : Finset Exponent :=
    ((Finset.range (A₀ + 1)) ×ˢ (Finset.range (A₁ + 1))).map
      ⟨fun p => Finsupp.equivFunOnFinite.symm ![p.1, p.2], by
        intro p₁ p₂ h
        have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
        have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
        ext <;> simpa using (by first | exact h0 | exact h1)⟩
  have hRect_card : RectSet.card = (A₀ + 1) * (A₁ + 1) := by simp [RectSet]
  have hRect_mem (u : Exponent) : u ∈ RectSet ↔ RectParam A₀ A₁ u := by
    simp only [RectSet, Finset.mem_map, Finset.mem_product, Finset.mem_range, RectParam]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      exact ⟨by change a ≤ A₀; omega, by change b ≤ A₁; omega⟩
    · rintro ⟨h0, h1⟩; refine ⟨(u 0, u 1), ⟨by omega, by omega⟩, ?_⟩
      ext j; fin_cases j <;> rfl
  let ImType := totalBlockImage (F := L) m B J C D
  haveI : Module.Finite L ImType := finite_totalBlockImage m B J C D
  let φ_single (i : I) (u : RectSet) : U →ₗ[L] ImType :=
    { toFun := fun P =>
        have hmem : seedSlice3 u.1 P.1 ∈ quadBoxSubmodule B J C D := by
          intro e a hnz
          by_contra hnot
          apply hnz
          rw [coeff3_seedSlice3]
          exact hU P.2 e a u.1 (fun hc => hnot hc.1)
        ⟨quadTrunc m (quadShift (nodeL i) (word i) (seedSlice3 u.1 P.1)), by
          rw [quadShift_apply]
          exact quadTrunc_pureQuadShift_mem_totalBlockImage (recenter3_mem_quadBoxSubmodule _ _ hmem)⟩
      map_add' := fun P Q => by
        apply Subtype.ext
        change quadTrunc m (quadShift (nodeL i) (word i) (seedSlice3 u.1 (P.1 + Q.1))) = _
        simp only [map_add]; rfl
      map_smul' := fun c P => by
        apply Subtype.ext
        change quadTrunc m (quadShift (nodeL i) (word i) (seedSlice3 u.1 (c • P.1))) = _
        simp only [map_smul]; rfl }
  let Φ : U →ₗ[L] ((I × RectSet) → ImType) :=
    LinearMap.pi fun p => φ_single p.1 p.2
  have hker_le : Module.finrank L (LinearMap.ker Φ) ≤
      Module.finrank L (U ⊓ physical3 word m : Submodule L Source3) := by
    let incl : LinearMap.ker Φ →ₗ[L] (U ⊓ physical3 word m : Submodule L Source3) :=
      { toFun := fun x => ⟨x.1.1, x.1.2, by
          intro i e a u hlt
          by_cases hu : RectParam A₀ A₁ u
          · have hzero := congrFun (LinearMap.mem_ker.mp x.2) (i, ⟨u, (hRect_mem u).mpr hu⟩)
            have hval : quadTrunc m (quadShift (nodeL i) (word i) (seedSlice3 u x.1.1)) = 0 :=
              congrArg Subtype.val hzero
            have hc := congrArg (fun H : JetPolys3 L => coeff3 H e a) hval
            rw [coeff3_quadTrunc, if_pos hlt, ← seedSlice3_atPhysical3, coeff3_seedSlice3] at hc
            simpa using hc
          · have hslice0 : seedSlice3 u x.1.1 = 0 := by
              apply Koala7065.QuadNodeRank.jetPolys3_ext; intro d b
              rw [coeff3_seedSlice3]
              simpa using hU x.1.2 d b u (fun hc => hu hc.2)
            rw [← coeff3_seedSlice3, seedSlice3_atPhysical3, hslice0, map_zero]
            simp⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective incl := fun x y h => by
      apply Subtype.ext; apply Subtype.ext
      exact congrArg (fun z : (U ⊓ physical3 word m : Submodule L Source3) => (z : Source3)) h
    have : Module.Finite L (U ⊓ physical3 word m : Submodule L Source3) :=
      Module.Finite.of_injective (Submodule.inclusion (inf_le_left : U ⊓ physical3 word m ≤ U))
        (Submodule.inclusion_injective _)
    exact LinearMap.finrank_le_finrank_of_injective hinj
  have htarget : Module.finrank L ((I × RectSet) → ImType) ≤
      Fintype.card I * ((A₀ + 1) * (A₁ + 1) * rank3 m B J C D) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_coe, hRect_card, smul_eq_mul, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (finrank_totalBlockImage_le m B J C D))
  have hnull := Φ.finrank_range_add_finrank_ker
  have hrange_le : Module.finrank L (LinearMap.range Φ) ≤
      Fintype.card I * ((A₀ + 1) * (A₁ + 1) * rank3 m B J C D) :=
    (LinearMap.range Φ).finrank_le.trans htarget
  omega

/-! ### Section 4: Order-3 Forward CRT Pole Map, Postgraph, and `sourceToPoly6` -/

theorem hasse3_mul {R : Type*} [CommRing R] (f g : Polynomial R) :
    hasse3 (f * g) =
      f * hasse3 g + f.derivative * hasse2 g + hasse2 f * g.derivative + hasse3 f * g := by
  unfold hasse3 hasse2
  rw [Polynomial.hasseDeriv_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
    Polynomial.hasseDeriv_zero, Polynomial.hasseDeriv_one, LinearMap.id_apply]

theorem hasse3_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f : Polynomial R) :
    hasse3 (f.map φ) = (hasse3 f).map φ := by
  unfold hasse3
  ext n
  simp [Polynomial.hasseDeriv_coeff, Polynomial.coeff_map]

/-- Order-3 forward CRT pole map over any commutative ring `R`:
`Y ↦ H·Y + lift`, `Z ↦ H·Z + H'·Y + lift'`,
`E ↦ H·E + H'·Z + H₂(H)·Y + H₂(lift)`,
`W ↦ H·W + H'·E + H₂(H)·Z + H₃(H)·Y + H₃(lift)`. -/
def forward3Raw {R : Type*} [CommRing R] (H lift : Polynomial R) :
    MvPolynomial (Fin 4) (Polynomial R) →ₐ[Polynomial R] MvPolynomial (Fin 4) (Polynomial R) :=
  MvPolynomial.aeval
    ![MvPolynomial.C H * MvPolynomial.X 0 + MvPolynomial.C lift,
      MvPolynomial.C H * MvPolynomial.X 1 + MvPolynomial.C H.derivative * MvPolynomial.X 0 +
        MvPolynomial.C lift.derivative,
      MvPolynomial.C H * MvPolynomial.X 2 + MvPolynomial.C H.derivative * MvPolynomial.X 1 +
        MvPolynomial.C (hasse2 H) * MvPolynomial.X 0 + MvPolynomial.C (hasse2 lift),
      MvPolynomial.C H * MvPolynomial.X 3 + MvPolynomial.C H.derivative * MvPolynomial.X 2 +
        MvPolynomial.C (hasse2 H) * MvPolynomial.X 1 + MvPolynomial.C (hasse3 H) * MvPolynomial.X 0 +
        MvPolynomial.C (hasse3 lift)]

/-- Generalized Order-3 CRT forward map over any field `F`. -/
def forward3Gen {F : Type} [Field F] (H : Polynomial F) (lift : Polynomial (SeedFrac F)) :
    TrueSource3 F →ₐ[F] JetPolys3 (SeedFrac F) :=
  let h : Polynomial (SeedFrac F) := H.map (algebraMap F (SeedFrac F))
  { toRingHom := MvPolynomial.eval₂Hom
      (MvPolynomial.C.comp (Polynomial.mapRingHom (algebraMap (Seed F) (SeedFrac F))))
      (fun j : Fin 4 =>
        ![MvPolynomial.C h * MvPolynomial.X 0 + MvPolynomial.C lift,
          MvPolynomial.C h * MvPolynomial.X 1 + MvPolynomial.C h.derivative * MvPolynomial.X 0 +
            MvPolynomial.C lift.derivative,
          MvPolynomial.C h * MvPolynomial.X 2 + MvPolynomial.C h.derivative * MvPolynomial.X 1 +
            MvPolynomial.C (hasse2 h) * MvPolynomial.X 0 + MvPolynomial.C (hasse2 lift),
          MvPolynomial.C h * MvPolynomial.X 3 + MvPolynomial.C h.derivative * MvPolynomial.X 2 +
            MvPolynomial.C (hasse2 h) * MvPolynomial.X 1 + MvPolynomial.C (hasse3 h) * MvPolynomial.X 0 +
            MvPolynomial.C (hasse3 lift)] j)
    commutes' := fun c => by
      change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C (Polynomial.C (MvPolynomial.C c))) = _
      rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C]
      change MvPolynomial.C (Polynomial.C (algebraMap (Seed F) (SeedFrac F) (MvPolynomial.C c))) =
        MvPolynomial.C (Polynomial.C (algebraMap F (SeedFrac F) c))
      rw [IsScalarTower.algebraMap_apply F (Seed F) (SeedFrac F), MvPolynomial.algebraMap_eq] }

/-- Postgraph Frobenius specialization `z₀ ↦ Z, z₁ ↦ Z^p` on `Source3`. -/
def postgraph3 : Source3 →+* MvPolynomial (Fin 4) (Polynomial (Polynomial L)) :=
  MvPolynomial.map (Polynomial.mapRingHom postgraphSeed)

/-- Any nonzero `P ∈ QuadRectAmbient B J C D A₀ A₁` with `A₀ < K1.p` has nonzero postgraph image. -/
theorem postgraph3_ne_zero {B J C D A₀ A₁ : ℕ} (hA : A₀ < K1.p)
    {P : Source3} (hP_ne : P ≠ 0) (hP : P ∈ QuadRectAmbient B J C D A₀ A₁) :
    postgraph3 P ≠ 0 := by
  obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hP_ne
  obtain ⟨a, ha⟩ := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp he)
  intro hzero
  have h1 := congrArg (fun X0 : MvPolynomial (Fin 4) (Polynomial (Polynomial L)) => (X0.coeff e).coeff a) hzero
  simp only [postgraph3, MvPolynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
    MvPolynomial.coeff_zero, Polynomial.coeff_zero] at h1
  have hne_a : (P.coeff e).coeff a ≠ 0 := by simpa using Polynomial.mem_support_iff.mp ha
  apply postgraphSeed_ne_zero hne_a _ h1
  intro s hs
  have hel : QuadBox B J C D e ∧ RectParam A₀ A₁ s := by
    by_contra hnot; exact hs (hP e a s hnot)
  have hr := hel.2.1
  omega

/-- Coefficient-wise `z`-Hasse derivative on `Poly6 = (Poly5s)[v]`. -/
def hasseZ6 (r : ℕ) (H : Poly6) : Poly6 :=
  ∑ j ∈ H.support, Polynomial.monomial j (hasseZ5 r (H.coeff j))

lemma coeff_hasseZ6 (r : ℕ) (H : Poly6) (j : ℕ) :
    (hasseZ6 r H).coeff j = hasseZ5 r (H.coeff j) := by
  unfold hasseZ6
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq']
  split_ifs with hj
  · rfl
  · rw [Polynomial.notMem_support_iff.mp hj, hasseZ5, map_zero, map_zero, map_zero]

/-- Embed `SeedPoly = L[z, v]` into `Poly6 = (K_X[Y, Z, E, W, z])[v]`. -/
def seedToPoly6 : SeedPoly →+* Poly6 :=
  MvPolynomial.eval₂Hom
    (Polynomial.C.comp (MvPolynomial.C.comp ((algebraMap (Polynomial L) BaseField).comp Polynomial.C)))
    ![Polynomial.C (MvPolynomial.X (4 : Fin 5)), Polynomial.X]

/-- Embed `(SeedPoly)[X]` into `Poly6`. -/
def polySeedToPoly6 : Polynomial SeedPoly →+* Poly6 :=
  Polynomial.eval₂RingHom seedToPoly6
    (Polynomial.C (MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X)))

/-- Embed any two-pole Order-3 `Source3` polynomial into `Poly6 = (K_X[Y, Z, E, W, z])[v]`. -/
def sourceToPoly6 : Source3 →+* Poly6 :=
  MvPolynomial.eval₂Hom polySeedToPoly6
    ![Polynomial.C (MvPolynomial.X 0), Polynomial.C (MvPolynomial.X 1),
      Polynomial.C (MvPolynomial.X 2), Polynomial.C (MvPolynomial.X 3)]

/-- Extract the `(i, j)`-th `(z, v)` slice of `P : Source3` as a polynomial in `L[Y, Z, E, W, X]`. -/
def zvCoeff5 (P : Source3) (i j : ℕ) : MvPolynomial (Fin 5) L :=
  let u0 : Exponent := Finsupp.single 0 i + Finsupp.single 1 j
  ∑ e ∈ P.support, ∑ a ∈ (P.coeff e).support,
    MvPolynomial.monomial
      (Finsupp.single (0 : Fin 5) (e 0) + Finsupp.single 1 (e 1) +
        Finsupp.single 2 (e 2) + Finsupp.single 3 (e 3) + Finsupp.single 4 a)
      (coeffAt3 P e a u0)

lemma coeff_zvCoeff5 (P : Source3) (i j : ℕ) (m : Fin 5 →₀ ℕ) :
    (zvCoeff5 P i j).coeff m =
      coeffAt3 P (jetMon4 (m 0) (m 1) (m 2) (m 3)) (m 4)
        (Finsupp.single 0 i + Finsupp.single 1 j) := by
  unfold zvCoeff5
  rw [MvPolynomial.coeff_sum]
  let e0 : Fin 4 →₀ ℕ := jetMon4 (m 0) (m 1) (m 2) (m 3)
  have hmk : ∀ e a,
      (Finsupp.single (0 : Fin 5) (e 0) + Finsupp.single 1 (e 1) +
        Finsupp.single 2 (e 2) + Finsupp.single 3 (e 3) + Finsupp.single 4 a = m) ↔
      (e = e0 ∧ a = m 4) := by
    intro e a
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · ext k
        fin_cases k
        · have := congrArg (fun f : Fin 5 →₀ ℕ => f 0) h; simpa [e0, jetMon4] using this
        · have := congrArg (fun f : Fin 5 →₀ ℕ => f 1) h; simpa [e0, jetMon4] using this
        · have := congrArg (fun f : Fin 5 →₀ ℕ => f 2) h; simpa [e0, jetMon4] using this
        · have := congrArg (fun f : Fin 5 →₀ ℕ => f 3) h; simpa [e0, jetMon4] using this
      · have := congrArg (fun f : Fin 5 →₀ ℕ => f 4) h; simpa using this
    · rintro ⟨rfl, rfl⟩
      ext k; fin_cases k <;> simp [e0, jetMon4]
  by_cases he : e0 ∈ P.support
  · rw [Finset.sum_eq_single e0]
    · rw [MvPolynomial.coeff_sum]
      by_cases ha : m 4 ∈ (P.coeff e0).support
      · rw [Finset.sum_eq_single (m 4)]
        · rw [MvPolynomial.coeff_monomial, if_pos ((hmk e0 (m 4)).mpr ⟨rfl, rfl⟩)]
        · intro a _ hne
          rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne ((hmk e0 a).mp h).2)]
        · intro h'; exact (h' ha).elim
      · rw [Finset.sum_eq_zero]
        · symm; unfold coeffAt3; rw [Polynomial.notMem_support_iff.mp ha]; simp
        · intro a ha'
          rw [MvPolynomial.coeff_monomial, if_neg (fun h => ha (((hmk e0 a).mp h).2 ▸ ha'))]
    · intro e _ hne
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne ((hmk e a).mp h).1)]
    · intro h'; exact (h' he).elim
  · rw [Finset.sum_eq_zero]
    · symm; unfold coeffAt3
      rw [MvPolynomial.notMem_support_iff.mp he, Polynomial.coeff_zero]; simp
    · intro e he'
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [MvPolynomial.coeff_monomial, if_neg (fun h => he (((hmk e a).mp h).1 ▸ he'))]

/-- Embed `L[Y, Z, E, W, X]` into `z`-free `Poly5s = K_X[Y, Z, E, W, z]`. -/
def embedL5 : MvPolynomial (Fin 5) L →+* Poly5s :=
  MvPolynomial.eval₂Hom
    (MvPolynomial.C.comp ((algebraMap (Polynomial L) BaseField).comp Polynomial.C))
    ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3,
      MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X)]

lemma embedL5_monomial (w : Fin 5 →₀ ℕ) (c : L) :
    embedL5 (MvPolynomial.monomial w c) =
      MvPolynomial.monomial
        (Finsupp.single (0 : Fin 5) (w 0) + Finsupp.single 1 (w 1) +
          Finsupp.single 2 (w 2) + Finsupp.single 3 (w 3))
        (algebraMap (Polynomial L) BaseField (Polynomial.monomial (w 4) c)) := by
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
    (fun _ _ => pow_zero _), Fin.prod_univ_five]
  simp only [embedL5, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', RingHom.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_mul, map_pow]
  rw [MvPolynomial.monomial_eq, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
    (fun _ _ => pow_zero _), Fin.prod_univ_five, ← Polynomial.C_mul_X_pow_eq_monomial,
    map_mul, map_pow, MvPolynomial.C_mul, MvPolynomial.C_pow]
  simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ite_true, ite_false,
    add_zero, zero_add, pow_zero, mul_one]
  ring

lemma embedL5_injective : Function.Injective embedL5 := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra hne
  obtain ⟨w0, hw0⟩ := MvPolynomial.support_nonempty.mpr hne
  let m0 : Fin 5 →₀ ℕ :=
    Finsupp.single (0 : Fin 5) (w0 0) + Finsupp.single 1 (w0 1) +
      Finsupp.single 2 (w0 2) + Finsupp.single 3 (w0 3)
  have hcm := congrArg (fun g : Poly5s => g.coeff m0) hf
  rw [f.as_sum, map_sum, MvPolynomial.coeff_sum] at hcm
  have hcm0 : (∑ x ∈ f.support, (embedL5 (MvPolynomial.monomial x (f.coeff x))).coeff m0) = 0 := by
    simpa using hcm
  have hpoly : algebraMap (Polynomial L) BaseField
      (∑ w ∈ f.support.filter (fun w => w 0 = w0 0 ∧ w 1 = w0 1 ∧ w 2 = w0 2 ∧ w 3 = w0 3),
        Polynomial.monomial (w 4) (f.coeff w)) = 0 := by
    rw [map_sum, ← hcm0, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [embedL5_monomial, MvPolynomial.coeff_monomial]
    have hiff : (Finsupp.single (0 : Fin 5) (w 0) + Finsupp.single 1 (w 1) +
        Finsupp.single 2 (w 2) + Finsupp.single 3 (w 3) = m0) ↔
        (w 0 = w0 0 ∧ w 1 = w0 1 ∧ w 2 = w0 2 ∧ w 3 = w0 3) := by
      constructor
      · intro h
        exact ⟨by simpa [m0] using congrArg (fun s : Fin 5 →₀ ℕ => s 0) h,
          by simpa [m0] using congrArg (fun s : Fin 5 →₀ ℕ => s 1) h,
          by simpa [m0] using congrArg (fun s : Fin 5 →₀ ℕ => s 2) h,
          by simpa [m0] using congrArg (fun s : Fin 5 →₀ ℕ => s 3) h⟩
      · rintro ⟨h0, h1, h2, h3⟩; ext k; fin_cases k <;> simp [m0, h0, h1, h2, h3]
    by_cases hcond : w 0 = w0 0 ∧ w 1 = w0 1 ∧ w 2 = w0 2 ∧ w 3 = w0 3
    · rw [if_pos hcond, if_pos (hiff.mpr hcond)]
    · rw [if_neg hcond, if_neg (fun h => hcond (hiff.mp h))]
  have hzero := IsFractionRing.injective (Polynomial L) BaseField (hpoly.trans (map_zero _).symm)
  have hcw := congrArg (fun p : Polynomial L => p.coeff (w0 4)) hzero
  rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hcw
  rw [Finset.sum_eq_single w0] at hcw
  · rw [Polynomial.coeff_monomial_same] at hcw
    exact MvPolynomial.mem_support_iff.mp hw0 hcw
  · intro w hw hne_w
    have hfl := (Finset.mem_filter.mp hw).2
    rw [Polynomial.coeff_monomial, Finsupp.single_apply, if_neg]
    intro h4; apply hne_w
    ext k; fin_cases k <;> [exact hfl.1; exact hfl.2.1; exact hfl.2.2.1; exact hfl.2.2.2; exact h4]
  · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨hw0, rfl, rfl, rfl, rfl⟩)).elim

lemma zCoeff5_coeff_sourceToPoly6 (P : Source3) (i j : ℕ) :
    zCoeff5 i ((sourceToPoly6 P).coeff j) = embedL5 (zvCoeff5 P i j) := by
  have hsrc : sourceToPoly6 P =
      ∑ e ∈ P.support, ∑ a ∈ (P.coeff e).support, ∑ u ∈ ((P.coeff e).coeff a).support,
        Polynomial.monomial (u 1)
          (MvPolynomial.monomial
            (Finsupp.single (0 : Fin 5) (e 0) + Finsupp.single 1 (e 1) +
              Finsupp.single 2 (e 2) + Finsupp.single 3 (e 3) + Finsupp.single 4 (u 0))
            (algebraMap (Polynomial L) BaseField
              (Polynomial.monomial a (coeffAt3 P e a u)))) := by
    conv_lhs => rw [P.as_sum, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
      (fun _ _ => pow_zero _), Fin.prod_univ_four]
    simp only [sourceToPoly6, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_mul, map_pow]
    conv_lhs => rw [(P.coeff e).as_sum_support_C_mul_X_pow]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, map_pow, polySeedToPoly6, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X]
    conv_lhs => rw [((P.coeff e).coeff a).as_sum]
    rw [map_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
      (fun _ _ => pow_zero _), Fin.prod_univ_two]
    simp only [seedToPoly6, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', RingHom.comp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_pow]
    simp only [← Polynomial.C_pow, Polynomial.C_mul]
    trans ((Polynomial.C (MvPolynomial.C (algebraMap (Polynomial L) BaseField (Polynomial.C (coeffAt3 P e a u)))) *
        Polynomial.C (MvPolynomial.X 4 ^ u 0) *
        Polynomial.C (MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X) ^ a) *
        Polynomial.C (MvPolynomial.X 0 ^ e 0) * Polynomial.C (MvPolynomial.X 1 ^ e 1) *
        Polynomial.C (MvPolynomial.X 2 ^ e 2) * Polynomial.C (MvPolynomial.X 3 ^ e 3)) * Polynomial.X ^ u 1)
    · unfold coeffAt3; ring
    rw [← Polynomial.C_mul, ← Polynomial.C_mul, ← Polynomial.C_mul, ← Polynomial.C_mul,
      ← Polynomial.C_mul, ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial]
    congr 1
    rw [MvPolynomial.monomial_eq, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
      (fun _ _ => pow_zero _), Fin.prod_univ_five, ← Polynomial.C_mul_X_pow_eq_monomial,
      map_mul, map_pow, MvPolynomial.C_mul, MvPolynomial.C_pow]
    simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ite_true, ite_false,
      add_zero, zero_add]
    ring
  ext m
  rw [coeff_zCoeff5]
  by_cases hm4 : m 4 = 0
  · rw [if_pos hm4, hsrc, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
    let e0 : Fin 4 →₀ ℕ := jetMon4 (m 0) (m 1) (m 2) (m 3)
    let u0 : Exponent := Finsupp.single 0 i + Finsupp.single 1 j
    have hRHS : (embedL5 (zvCoeff5 P i j)).coeff m =
        ∑ e ∈ P.support, ∑ a ∈ (P.coeff e).support,
          if e = e0 then algebraMap (Polynomial L) BaseField (Polynomial.monomial a (coeffAt3 P e a u0))
          else 0 := by
      unfold zvCoeff5
      rw [map_sum, MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [map_sum, MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [embedL5_monomial, MvPolynomial.coeff_monomial]
      have h4 : ((Finsupp.single (0 : Fin 5) (e 0) + Finsupp.single 1 (e 1) +
          Finsupp.single 2 (e 2) + Finsupp.single 3 (e 3) + Finsupp.single 4 a : Fin 5 →₀ ℕ)) 4 = a := by
        simp
      have h0 : ((Finsupp.single (0 : Fin 5) (e 0) + Finsupp.single 1 (e 1) +
          Finsupp.single 2 (e 2) + Finsupp.single 3 (e 3) + Finsupp.single 4 a : Fin 5 →₀ ℕ)) 0 = e 0 := by
        simp
      have h1 : ((Finsupp.single (0 : Fin 5) (e 0) + Finsupp.single 1 (e 1) +
          Finsupp.single 2 (e 2) + Finsupp.single 3 (e 3) + Finsupp.single 4 a : Fin 5 →₀ ℕ)) 1 = e 1 := by
        simp
      have h2 : ((Finsupp.single (0 : Fin 5) (e 0) + Finsupp.single 1 (e 1) +
          Finsupp.single 2 (e 2) + Finsupp.single 3 (e 3) + Finsupp.single 4 a : Fin 5 →₀ ℕ)) 2 = e 2 := by
        simp
      have h3 : ((Finsupp.single (0 : Fin 5) (e 0) + Finsupp.single 1 (e 1) +
          Finsupp.single 2 (e 2) + Finsupp.single 3 (e 3) + Finsupp.single 4 a : Fin 5 →₀ ℕ)) 3 = e 3 := by
        simp
      have hiff : (Finsupp.single (0 : Fin 5) (e 0) + Finsupp.single 1 (e 1) +
          Finsupp.single 2 (e 2) + Finsupp.single 3 (e 3) = m) ↔ e = e0 := by
        constructor
        · intro h
          ext k; fin_cases k
          · have := congrArg (fun f : Fin 5 →₀ ℕ => f 0) h; simpa [e0, jetMon4] using this
          · have := congrArg (fun f : Fin 5 →₀ ℕ => f 1) h; simpa [e0, jetMon4] using this
          · have := congrArg (fun f : Fin 5 →₀ ℕ => f 2) h; simpa [e0, jetMon4] using this
          · have := congrArg (fun f : Fin 5 →₀ ℕ => f 3) h; simpa [e0, jetMon4] using this
        · rintro rfl; ext k; fin_cases k <;> simp [e0, jetMon4, hm4]
      rw [h4, h0, h1, h2, h3]
      by_cases he : e = e0
      · rw [if_pos he, if_pos (hiff.mpr he)]
      · rw [if_neg he, if_neg (fun h => he (hiff.mp h))]
    rw [hRHS]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
    by_cases hu0 : u0 ∈ ((P.coeff e).coeff a).support
    · rw [Finset.sum_eq_single u0]
      · have h1 : u0 1 = j := by simp [u0]
        have h0 : u0 0 = i := by simp [u0]
        rw [h1, Polynomial.coeff_monomial_same, MvPolynomial.coeff_monomial, h0]
        have hiff : (Finsupp.single (0 : Fin 5) (e 0) + Finsupp.single 1 (e 1) +
            Finsupp.single 2 (e 2) + Finsupp.single 3 (e 3) + Finsupp.single 4 i =
            m + Finsupp.single 4 i) ↔ e = e0 := by
          constructor
          · intro h
            ext k; fin_cases k
            · have := congrArg (fun f : Fin 5 →₀ ℕ => f 0) h; simpa [e0, jetMon4] using this
            · have := congrArg (fun f : Fin 5 →₀ ℕ => f 1) h; simpa [e0, jetMon4] using this
            · have := congrArg (fun f : Fin 5 →₀ ℕ => f 2) h; simpa [e0, jetMon4] using this
            · have := congrArg (fun f : Fin 5 →₀ ℕ => f 3) h; simpa [e0, jetMon4] using this
          · rintro rfl; ext k; fin_cases k <;> simp [e0, jetMon4, hm4]
        by_cases he : e = e0
        · rw [if_pos he, if_pos (hiff.mpr he)]
        · rw [if_neg he, if_neg (fun h => he (hiff.mp h))]
      · intro u _ hne
        rw [Polynomial.coeff_monomial, Finsupp.single_apply]
        split_ifs with hu1
        · rw [MvPolynomial.coeff_monomial, if_neg]
          intro hm_eq; apply hne
          have hu0_eq : u 0 = i := by
            have := congrArg (fun f : Fin 5 →₀ ℕ => f 4) hm_eq; simpa [hm4] using this
          ext k; fin_cases k <;> simp [u0, hu0_eq, hu1]
        · simp
      · intro h'; exact (h' hu0).elim
    · rw [Finset.sum_eq_zero]
      · have hc0 : coeffAt3 P e a u0 = 0 := MvPolynomial.notMem_support_iff.mp hu0
        rw [hc0, Polynomial.monomial_zero_right, map_zero, ite_self]
      · intro u hu
        rw [Polynomial.coeff_monomial, Finsupp.single_apply]
        split_ifs with hu1
        · rw [MvPolynomial.coeff_monomial, if_neg]
          intro hm_eq; apply hu0
          have hu0_eq : u 0 = i := by
            have := congrArg (fun f : Fin 5 →₀ ℕ => f 4) hm_eq; simpa [hm4] using this
          have hu_eq : u = u0 := by ext k; fin_cases k <;> simp [u0, hu0_eq, hu1]
          rwa [← hu_eq]
        · simp
  · rw [if_neg hm4]
    symm
    unfold zvCoeff5
    rw [map_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [map_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [embedL5_monomial, MvPolynomial.coeff_monomial, if_neg]
    intro h; exact hm4 (by simpa using (congrArg (fun s : Fin 5 →₀ ℕ => s 4) h).symm)

lemma sourceToPoly6_ne_zero {P : Source3} (hP : P ≠ 0) : sourceToPoly6 P ≠ 0 := by
  intro h0
  apply hP
  apply source3_ext; intro e a u
  have hz : zCoeff5 (u 0) ((sourceToPoly6 P).coeff (u 1)) = 0 := by
    rw [h0, Polynomial.coeff_zero]
    ext m; rw [coeff_zCoeff5]; simp
  rw [zCoeff5_coeff_sourceToPoly6] at hz
  have hzv0 : zvCoeff5 P (u 0) (u 1) = 0 := embedL5_injective (hz.trans (map_zero _).symm)
  let m0 : Fin 5 →₀ ℕ :=
    Finsupp.single (0 : Fin 5) (e 0) + Finsupp.single 1 (e 1) +
      Finsupp.single 2 (e 2) + Finsupp.single 3 (e 3) + Finsupp.single 4 a
  have hc := congrArg (fun g : MvPolynomial (Fin 5) L => g.coeff m0) hzv0
  rw [coeff_zvCoeff5] at hc
  have he_eq : jetMon4 (m0 0) (m0 1) (m0 2) (m0 3) = e := by
    ext k; fin_cases k <;> simp [m0, jetMon4]
  have hm4 : m0 4 = a := by simp [m0]
  have hu_eq : Finsupp.single (0 : Fin 2) (u 0) + Finsupp.single 1 (u 1) = u := by
    ext k; fin_cases k <;> simp
  simpa [he_eq, hm4, hu_eq] using hc

lemma sourceToPoly6_caps {B J C D A₀ A₁ : ℕ} {P : Source3}
    (hP : P ∈ QuadRectAmbient B J C D A₀ A₁) :
    (sourceToPoly6 P).natDegree ≤ A₁ ∧
      ∀ j, HasCap5 ((sourceToPoly6 P).coeff j) ((B, J, C, D), A₀) := by
  have hzero : ∀ j i, (A₁ < j ∨ A₀ < i) → zCoeff5 i ((sourceToPoly6 P).coeff j) = 0 := by
    intro j i hgt
    rw [zCoeff5_coeff_sourceToPoly6]
    suffices hzv : zvCoeff5 P i j = 0 by rw [hzv, map_zero]
    ext m; rw [coeff_zvCoeff5]
    apply hP _ (m 4) _; rintro ⟨_, hA0, hA1⟩; simp at hA0 hA1; omega
  constructor
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    ext m
    have hm_eq : ((sourceToPoly6 P).coeff j).coeff m =
        (zCoeff5 (m 4) ((sourceToPoly6 P).coeff j)).coeff (m - Finsupp.single (4 : Fin 5) (m 4)) := by
      rw [coeff_zCoeff5, if_pos (by simp)]
      congr 1; ext k; by_cases hk : k = 4 <;> simp [hk]
    rw [hm_eq, hzero j (m 4) (Or.inl hj)]; simp
  · intro j m hm
    have hm_z : m - Finsupp.single (4 : Fin 5) (m 4) ∈
        (zCoeff5 (m 4) ((sourceToPoly6 P).coeff j)).support := by
      rw [MvPolynomial.mem_support_iff, coeff_zCoeff5, if_pos (by simp)]
      have hadd : m - Finsupp.single (4 : Fin 5) (m 4) + Finsupp.single (4 : Fin 5) (m 4) = m := by
        ext k; by_cases hk : k = 4 <;> simp [hk]
      rw [hadd]; exact MvPolynomial.mem_support_iff.mp hm
    have hnz : zCoeff5 (m 4) ((sourceToPoly6 P).coeff j) ≠ 0 :=
      MvPolynomial.support_nonempty.mp ⟨_, hm_z⟩
    have hm4_le : m 4 ≤ A₀ := by
      by_contra hgt; exact hnz (hzero j (m 4) (Or.inr (by omega)))
    rw [zCoeff5_coeff_sourceToPoly6] at hm_z
    have hsupp_zv : ∃ a, coeffAt3 P (jetMon4 (m 0) (m 1) (m 2) (m 3)) a
        (Finsupp.single (0 : Fin 2) (m 4) + Finsupp.single 1 j) ≠ 0 := by
      by_contra! hall
      apply MvPolynomial.mem_support_iff.mp hm_z
      conv_lhs => rw [(zvCoeff5 P (m 4) j).as_sum, map_sum, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun w _ => ?_
      rw [embedL5_monomial, MvPolynomial.coeff_monomial]
      split_ifs with heq
      · have hw0 : w 0 = m 0 := by simpa using congrArg (fun s : Fin 5 →₀ ℕ => s 0) heq
        have hw1 : w 1 = m 1 := by simpa using congrArg (fun s : Fin 5 →₀ ℕ => s 1) heq
        have hw2 : w 2 = m 2 := by simpa using congrArg (fun s : Fin 5 →₀ ℕ => s 2) heq
        have hw3 : w 3 = m 3 := by simpa using congrArg (fun s : Fin 5 →₀ ℕ => s 3) heq
        rw [coeff_zvCoeff5, hw0, hw1, hw2, hw3, hall (w 4), Polynomial.monomial_zero_right, map_zero]
      · rfl
    obtain ⟨a, ha⟩ := hsupp_zv
    by_contra hnot
    apply ha; apply hP _ a _
    rintro ⟨⟨hB, hJ, hC, hD⟩, _⟩
    apply hnot
    refine ⟨hm4_le, ?_, ?_, ?_, ?_⟩
    · simpa [quadGrade, jetMon4] using hB
    · simpa [quadJetOrder, jetMon4] using hJ
    · simpa [jetMon4] using hC
    · simpa [jetMon4] using hD

lemma sourceToPoly6_hasseZ (r : ℕ) (P : Source3) :
    sourceToPoly6 (sourceHasse3 0 r P) = hasseZ6 r (sourceToPoly6 P) := by
  apply Polynomial.ext; intro j
  rw [coeff_hasseZ6]
  ext m
  have hL : ((sourceToPoly6 (sourceHasse3 0 r P)).coeff j).coeff m =
      (zCoeff5 (m 4) ((sourceToPoly6 (sourceHasse3 0 r P)).coeff j)).coeff
        (m - Finsupp.single (4 : Fin 5) (m 4)) := by
    rw [coeff_zCoeff5, if_pos (by simp)]
    congr 1; ext k; by_cases hk : k = 4 <;> simp [hk]
  have hR : (hasseZ5 r ((sourceToPoly6 P).coeff j)).coeff m =
      (zCoeff5 (m 4) (hasseZ5 r ((sourceToPoly6 P).coeff j))).coeff
        (m - Finsupp.single (4 : Fin 5) (m 4)) := by
    rw [coeff_zCoeff5, if_pos (by simp)]
    congr 1; ext k; by_cases hk : k = 4 <;> simp [hk]
  rw [hL, hR]
  refine congrArg (fun q : Poly5s => q.coeff (m - Finsupp.single (4 : Fin 5) (m 4))) ?_
  rw [zCoeff5_coeff_sourceToPoly6, zCoeff5_hasseZ5, zCoeff5_coeff_sourceToPoly6]
  have hzv : zvCoeff5 (sourceHasse3 0 r P) (m 4) j =
      (((m 4 + r).choose r : ℕ) : L) • zvCoeff5 P (m 4 + r) j := by
    ext w
    rw [MvPolynomial.coeff_smul, coeff_zvCoeff5, coeff_zvCoeff5, coeffAt3_sourceHasse3]
    have hadd : Finsupp.single (0 : Fin 2) (m 4) + Finsupp.single 1 j + Finsupp.single 0 r =
        Finsupp.single 0 (m 4 + r) + Finsupp.single 1 j := by ext k; fin_cases k <;> simp
    have h0 : (Finsupp.single (0 : Fin 2) (m 4) + Finsupp.single (1 : Fin 2) j : Fin 2 →₀ ℕ) 0 = m 4 := by simp
    rw [h0, hadd, smul_eq_mul]
  rw [hzv, show (((m 4 + r).choose r : ℕ) : L) • zvCoeff5 P (m 4 + r) j =
      MvPolynomial.C (((m 4 + r).choose r : ℕ) : L) * zvCoeff5 P (m 4 + r) j by simp [Algebra.smul_def],
    map_mul, embedL5, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, map_natCast, map_natCast]

lemma sourceToPoly6_hasseV (r : ℕ) (P : Source3) :
    sourceToPoly6 (sourceHasse3 1 r P) = Polynomial.hasseDeriv r (sourceToPoly6 P) := by
  apply Polynomial.ext; intro j
  rw [Polynomial.hasseDeriv_coeff]
  ext m
  have hL : ((sourceToPoly6 (sourceHasse3 1 r P)).coeff j).coeff m =
      (zCoeff5 (m 4) ((sourceToPoly6 (sourceHasse3 1 r P)).coeff j)).coeff
        (m - Finsupp.single (4 : Fin 5) (m 4)) := by
    rw [coeff_zCoeff5, if_pos (by simp)]
    congr 1; ext k; by_cases hk : k = 4 <;> simp [hk]
  have hR : ((((j + r).choose r : ℕ) : Poly5s) * (sourceToPoly6 P).coeff (j + r)).coeff m =
      (MvPolynomial.C (((j + r).choose r : ℕ) : BaseField) *
        zCoeff5 (m 4) ((sourceToPoly6 P).coeff (j + r))).coeff
        (m - Finsupp.single (4 : Fin 5) (m 4)) := by
    rw [MvPolynomial.coeff_C_mul, coeff_zCoeff5, if_pos (by simp)]
    have hadd : m - Finsupp.single (4 : Fin 5) (m 4) + Finsupp.single (4 : Fin 5) (m 4) = m := by
      ext k; by_cases hk : k = 4 <;> simp [hk]
    rw [hadd, show (((j + r).choose r : ℕ) : Poly5s) =
      MvPolynomial.C (((j + r).choose r : ℕ) : BaseField) by simp, MvPolynomial.coeff_C_mul]
  rw [hL, hR]
  refine congrArg (fun q : Poly5s => q.coeff (m - Finsupp.single (4 : Fin 5) (m 4))) ?_
  rw [zCoeff5_coeff_sourceToPoly6, zCoeff5_coeff_sourceToPoly6]
  have hzv : zvCoeff5 (sourceHasse3 1 r P) (m 4) j =
      (((j + r).choose r : ℕ) : L) • zvCoeff5 P (m 4) (j + r) := by
    ext w
    rw [MvPolynomial.coeff_smul, coeff_zvCoeff5, coeff_zvCoeff5, coeffAt3_sourceHasse3]
    have hadd : Finsupp.single (0 : Fin 2) (m 4) + Finsupp.single 1 j + Finsupp.single 1 r =
        Finsupp.single 0 (m 4) + Finsupp.single 1 (j + r) := by ext k; fin_cases k <;> simp
    have h1 : (Finsupp.single (0 : Fin 2) (m 4) + Finsupp.single (1 : Fin 2) j : Fin 2 →₀ ℕ) 1 = j := by simp
    rw [h1, hadd, smul_eq_mul]
  rw [hzv, show (((j + r).choose r : ℕ) : L) • zvCoeff5 P (m 4) (j + r) =
      MvPolynomial.C (((j + r).choose r : ℕ) : L) * zvCoeff5 P (m 4) (j + r) by simp [Algebra.smul_def],
    map_mul, embedL5, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, map_natCast, map_natCast]

/-- Exact bridge between `evalAt3 P (M.label γ) (F.scalar γ)` and
`aeval (jetPoint5 M F γ) (specFrob6 (sourceToPoly6 P))`. -/
theorem aeval_jetPoint5_specFrob6_sourceToPoly6 {h A : ℕ} {u : P0.Words} {del : Finset P0.I}
    (M : P1.ModelAt h u del) {Γ : Finset K} (F : P1.FamilyAt A M Γ) (γ : K)
    (P : Source3) :
    MvPolynomial.aeval (jetPoint5 M F γ) (specFrob6 (sourceToPoly6 P)) =
      algebraMap (Polynomial L) BaseField (evalAt3 P (M.label γ) (F.scalar γ)) := by
  let lhsHom : Source3 →+* BaseField :=
    (MvPolynomial.aeval (jetPoint5 M F γ)).toRingHom.comp (specFrob6.comp sourceToPoly6)
  let rhsHom : Source3 →+* BaseField :=
    (algebraMap (Polynomial L) BaseField).comp
      (MvPolynomial.eval₂Hom (Polynomial.mapRingHom (evalSeedAt (M.label γ)))
        ![liftPoly (F.scalar γ), (liftPoly (F.scalar γ)).derivative,
          hasse2 (liftPoly (F.scalar γ)), hasse3 (liftPoly (F.scalar γ))])
  suffices heq : lhsHom = rhsHom from RingHom.congr_fun heq P
  apply MvPolynomial.ringHom_ext
  · intro q
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ hq₁ hq₂ =>
      simp only [map_add, MvPolynomial.C_add, hq₁, hq₂]
    | monomial n s =>
      have hseed : ∀ t : SeedPoly,
          MvPolynomial.aeval (jetPoint5 M F γ) (specFrob6 (seedToPoly6 t)) =
            algebraMap (Polynomial L) BaseField (Polynomial.C (evalSeedAt (M.label γ) t)) := by
        intro t
        induction t using MvPolynomial.induction_on with
        | C c =>
          simp [seedToPoly6, specFrob6_C, evalSeedAt]
        | add t₁ t₂ ht₁ ht₂ =>
          simp only [map_add, ht₁, ht₂]
        | mul_X t₁ k ht₁ =>
          rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, ht₁]
          congr 1
          fin_cases k
          · simp [seedToPoly6, specFrob6_C, jetPoint5, evalSeedAt, seedPair]
          · have hp : p7000 = K1.p := rfl
            simp [seedToPoly6, specFrob6_X, jetPoint5, evalSeedAt, seedPair, hp, map_pow]
      simp only [lhsHom, rhsHom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        sourceToPoly6, MvPolynomial.eval₂Hom_C, polySeedToPoly6, Polynomial.coe_eval₂RingHom,
        Polynomial.coe_mapRingHom, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
        Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.map_C, Polynomial.map_X,
        specFrob6_C, MvPolynomial.aeval_C, hseed]
      rfl
  · intro j
    fin_cases j <;>
      simp [lhsHom, rhsHom, sourceToPoly6, specFrob6_C, jetPoint5]

end

end Koala7065.QuadSource

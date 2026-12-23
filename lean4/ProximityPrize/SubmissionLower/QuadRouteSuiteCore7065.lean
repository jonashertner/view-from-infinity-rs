import ProximityPrize.SubmissionLower.QuadPoolTower7065
import ProximityPrize.SubmissionLower.GraphSurface2InA4_7065
import ProximityPrize.SubmissionLower.LiftDegree7049
import ProximityPrize.SubmissionLower.ProofRectRay7054
import ProximityPrize.SubmissionLower.ProofRectLadder7054

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

/-!
# Order-3 `Suite_3 + SubT` Routing Tower, 4D `BookSpring` Bridge & Range-2 `70.65` Closure (`QuadRouteSuite7065.lean`)

1. **Section 1 (`BookSpringBridge6`):** Computable `card4BJNat <= count4BJ`, `FiniteAt5`,
   `finrank_le_curveDeg5_UClass5`, `rank_at5`, `Deep6Q.jetpow5`, `clearOn6` / `clearOn6Pair`,
   `Iso6` / `Iso6OK`, `bookspring_from_clearOn6`, and `bookspring_from_clearOn6Pair`.
2. **Section 2 (`SmallCapAndHyp6`):** Small-cap `d_p = 0` exit (`qmov_deg0_bound_7065`),
   `w_p = 0` box lift (`qmov_w0_size6_mono`), and `d6 = 5` `NoStaticFactor6` power divisibility
   (`dim5_awake_pow_bound6`).
3. **Section 3 (`SuiteTower6`):** Unified `d6 = 2 -> 1 -> 0` cutting tower (`Slab6`, `frame6`,
   `Deep6Q.fee4_plain`, `Deep6Q.fee3_awake`, `Pilot6`, `freeze6`, `axes6_of_proper4_graph6`,
   `mass6_graph_ge_p7000`, `mass6_sp_ge_deg6`, `flat6_bound`, `pillar6_bound`, `Wall6`, `Covering6`).
4. **Section 4 (`Suite6TariffAndRange2`):** Exact `Panel6`, `Suite6`, `Sound6` (`decide +kernel`),
   parameterized `suite3_subT_count_7065`, and certified 24-band Range-2 theorem
   `suite3_subT_range2_7065` (`<= 269,648 T`, peak `259,055 T`).
-/

namespace Koala7065.QuadRouteSuite

noncomputable section

open Finset MvPolynomial
open K1 (I K node)
open K1_13_6 (GeoField)
open K1_14 (L liftPoly)
open Koala7000.IsolatedJet22J (p7000 BaseField RatZ Poly4)
open Koala7000.StaticDiff (n7000 b7000)
open Koala7044.Seed (localLength)
open Koala6978.Jet4.AlgGeo (cycleLength cycleWeight)
open Koala6979.Solve15 (branches branch_mem cut cut_le)
open Koala7054.Rect (Axes movingAt liftIdeal)
open Koala7065.QuadJetBase
open Koala7065.Bezout5Cap
open Koala7065.IsolatedJet33J (Poly4Z toPoly4Z toPoly4Z_injective toPoly4Z_aeval_X4
  toPoly4Z_monomial_embed4 toPoly4Z_coeff_eq isLocalization_poly4Z proj4 embed4 poly5SubmonoidZ
  lamMode1_5 Kcost1_5 IsolatedCurve33J_7065 filteredJet5
  filtered_jet_7065 room4BJ room4BJ_iff count4BJ)
open Koala7065.QuadSlim (box5 chamber5_box5 grad4 reduce6 reduce6_pack6 reduce6_xyzw
  reduce6_zz reduce6_vv red6_D pass_in_power4)
open Koala7065.QuadBookSpring (Estimate twice card4BJDiff11 card4BJDiff11_add_le cardYW
  isPrime_map_toPoly4Z_of_dom_z mem_map_toPoly4Z_iff_of_dom_z bookspring_price_7065)
open Koala7065.QuadColumns (entry6 mix6 dense6 liftIdeal6 mem_pack6 mark6 mark6_isPrime Window6 stepWt6 wordWt6 iterateD6)
open Koala7065.QuadO2Tuned (O2BandCert)
open Koala7065.QuadSubT (FreeYZV6 embPoly56 embJets56 subT_escape6 subTBands7065
  subTBands7065_valid subTBands7065_covers subT_escape6_range2_7065)
open Koala7065.QuadPoolField
open Koala7065.QuadPoolHasse
open Koala7065.QuadPoolTower
open Koala7065.GraphSurface2InA4 (G5 static_curve_count_A4 curve_proper_cut_count_A4)
open scoped Classical BigOperators Pointwise ENat

local instance : Field BaseField := inferInstance
local instance : CommRing Poly5s := inferInstance
local instance : CommRing Poly6 := inferInstance
local instance : CommRing Jets6 := inferInstance
local instance : CommRing Poly4Z := inferInstance
local instance : CharP RatZ p7000 := Bezoutian3Cap7000.charP_ratZ
local instance : Infinite BaseField :=
  Infinite.of_injective _ (IsFractionRing.injective (Polynomial L) BaseField)

/-! ### Section 1: 4D `BookSpring` Bridge (`rank_at5`, `Deep6Q.jetpow5`, `bookspring_from_clearOn6Pair`) -/

section BookSpringBridge6

/-- Computable lower bound for `count4BJ B J` obtained by telescoping `card4BJDiff11`. -/
def card4BJNat (B J : ℕ) : ℕ :=
  if B < J then 0 else ∑ k ∈ Finset.range J, card4BJDiff11 (B - k) (J - k)

lemma card4BJNat_le_count4BJ (B J : ℕ) : card4BJNat B J ≤ count4BJ B J := by
  unfold card4BJNat
  split_ifs with hlt
  · exact Nat.zero_le _
  have hle : J ≤ B := Nat.le_of_not_lt hlt; clear hlt
  induction J generalizing B with
  | zero => simp
  | succ J ih =>
    have hsum : ∑ k ∈ Finset.range (J + 1), card4BJDiff11 (B - k) (J + 1 - k) =
        card4BJDiff11 B (J + 1) + ∑ k ∈ Finset.range J, card4BJDiff11 (B - 1 - k) (J - k) := by
      rw [Finset.sum_range_succ']; simp only [Nat.sub_zero, add_comm]; congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show B - (k + 1) = B - 1 - k by omega, show J + 1 - (k + 1) = J - k by omega]
    rw [hsum]
    have h1 := ih (B - 1) (by omega)
    have h2 := card4BJDiff11_add_le (B := B) (J := J + 1) (by omega) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at h2; omega

/-- Coordinate `i : Fin 5` is algebraically free modulo `C : Ideal Poly5s`. -/
def variesAt5 (C : Ideal Poly5s) (i : Fin 5) : Prop :=
  ∀ p : Polynomial BaseField, p ≠ 0 → Polynomial.aeval (MvPolynomial.X i) p ∉ C

lemma exists_clear_denom_toPoly4Z (g : Poly4Z) :
    ∃ (d : Polynomial BaseField) (f : Poly5s),
      d ≠ 0 ∧ toPoly4Z f = MvPolynomial.C (algebraMap (Polynomial BaseField) RatZ d) * g := by
  let : Algebra Poly5s Poly4Z := toPoly4Z.toAlgebra
  have : IsLocalization poly5SubmonoidZ Poly4Z := isLocalization_poly4Z
  obtain ⟨⟨f, ⟨_, d, hd, rfl⟩⟩, hq⟩ := IsLocalization.surj poly5SubmonoidZ g
  change g * toPoly4Z (Polynomial.aeval (MvPolynomial.X 4) d) = toPoly4Z f at hq
  rw [toPoly4Z_aeval_X4, mul_comm] at hq
  exact ⟨d, f, hd, hq.symm⟩

/-- If `HasCap5 f (box5 D w, A)`, then `toPoly4Z f ∈ room4BJ D w`. -/
lemma toPoly4Z_mem_room4BJ {f : Poly5s} {D w A : ℕ} (hf : HasCap5 f (box5 D w, A)) :
    toPoly4Z f ∈ room4BJ D w := by
  rw [room4BJ_iff]
  intro m hm
  have hne : (toPoly4Z f).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  rw [toPoly4Z_coeff_eq] at hne
  have hne_filt : (f.support.filter fun a => proj4 a = m).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty, map_zero] at hne
    exact hne rfl
  obtain ⟨a, ha_filt⟩ := hne_filt
  obtain ⟨ha, hproj⟩ := Finset.mem_filter.mp ha_filt
  have hs := hf a ha
  have h0 : m 0 = a 0 := by rw [← hproj]; simp [proj4]
  have h1 : m 1 = a 1 := by rw [← hproj]; simp [proj4]
  have h2 : m 2 = a 2 := by rw [← hproj]; simp [proj4]
  have h3 : m 3 = a 3 := by rw [← hproj]; simp [proj4]
  simp only [Support5Cap, box5, Set.mem_ofPred_eq] at hs
  simp only [Support5BJ4, Set.mem_ofPred_eq]
  omega

structure FiniteAt5 (C : Ideal Poly5s) : Prop where
  prime : (C.map toPoly4Z).IsPrime
  finite : Module.Finite RatZ (Poly4Z ⧸ C.map toPoly4Z)
  positive : 1 ≤ Module.finrank RatZ (Poly4Z ⧸ C.map toPoly4Z)
  small : Module.finrank RatZ (Poly4Z ⧸ C.map toPoly4Z) < p7000
  price : (Module.finrank RatZ (Poly4Z ⧸ C.map toPoly4Z) : ℚ) ≤ curveDeg5 C UClass5

lemma FiniteAt5.isMaximal {C : Ideal Poly5s} (h : FiniteAt5 C) : (C.map toPoly4Z).IsMaximal := by
  have : Module.Finite RatZ (Poly4Z ⧸ C.map toPoly4Z) := h.finite
  have : IsArtinianRing (Poly4Z ⧸ C.map toPoly4Z) := IsArtinianRing.of_finite RatZ _
  have : (C.map toPoly4Z).IsPrime := h.prime
  exact Ideal.Quotient.maximal_of_isField _ (IsArtinianRing.isField_of_isDomain _)

lemma slope_le_of_ev {x y a b : ℚ} (N : ℕ) (h : ∀ n : ℕ, N ≤ n → a + x * n ≤ b + y * n) :
    x ≤ y := by
  by_contra hlt; push Not at hlt
  obtain ⟨k, hk⟩ := exists_nat_gt ((b - a) / (x - y))
  have h1 := h (max N k) (le_max_left N k)
  have h2 : (b - a) / (x - y) < ((max N k : ℕ) : ℚ) := lt_of_lt_of_le hk (Nat.cast_le.mpr (le_max_right N k))
  have h3 : b - a < (x - y) * (max N k : ℕ) := (div_lt_iff₀' (sub_pos.mpr hlt)).mp h2
  linarith

lemma exists_represents6_local (B : Family6) [∀ i, Finite (B i)] (P : Ideal GeoJets6) :
    ∃ p : Form6, Represents6 p (fun t => gradedHilbert6 (slot6 B) (gradedIdeal6 B P) t) := by
  classical
  let σ := Generator6 B
  let s := slot6 B
  let I := gradedIdeal6 B P
  let _ : GradedRing (piece6 s) := MvPolynomial.weightedGradedAlgebra GeoField (slotWeight6 s)
  have hI : I.IsHomogeneous (piece6 s) := gradedIdeal6_homogeneous B P
  let _ := Fintype.ofFinite σ
  let _ : LinearOrder σ := LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  let m : MonomialOrder σ := MonomialOrder.degLex
  obtain ⟨A, hA⟩ := m.exists_finset_standardExponents_iff I
  have hrank : ∀ t : Grade6, (gradedHilbert6 s I t : ℚ) = K1_13_6_2_3_2.sliceCount s A (fun j => t j) := fun t => by
    have hw_eq : ∀ a : σ →₀ ℕ,
        Finsupp.weight (K1_13_6_2_3_2.step ∘ s) a = (fun j => t j) ↔
        Finsupp.weight (slotWeight6 s) a = t := fun a => by
      constructor
      · intro h; ext j; have hj := congrFun h j
        simpa [Finsupp.weight_apply, Finsupp.sum, Finsupp.finsetSum_apply, slotWeight6, unitGrade6,
          K1_13_6_2_3_2.step, Pi.single_apply, Finsupp.single_apply, eq_comm] using hj
      · intro h; funext j; have hj := congrArg (fun g : Grade6 => g j) h
        simpa [Finsupp.weight_apply, Finsupp.sum, Finsupp.finsetSum_apply, slotWeight6, unitGrade6,
          K1_13_6_2_3_2.step, Pi.single_apply, Finsupp.single_apply, eq_comm] using hj
    have hset : {a | a ∈ K1_13_6_2_3_2.outside A ∧ Finsupp.weight (K1_13_6_2_3_2.step ∘ s) a = (fun j => t j)} =
        {a ∈ m.standardExponents I | Finsupp.weight (slotWeight6 s) a = t} := by
      ext a; simp only [Set.mem_ofPred_eq, hA, hw_eq, K1_13_6_2_3_2.outside]
    rw [K1_13_6_2_3_2.sliceCount, hset]; congr 1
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
        rw [MvPolynomial.support_weightedHomogeneousComponent] at ha; exact (Finset.mem_filter.mp ha).1
      have hbr : b - r ∈ I := by
        have hc := MvPolynomial.weightedHomogeneousComponent_mem_of_mem _ _ hI hbq t
        rwa [map_sub, MvPolynomial.weightedHomogeneousComponent_eq_self (show b.IsWeightedHomogeneous (slotWeight6 s) t from hb)] at hc
      exact ⟨⟨r, hr⟩, Subtype.ext ((Ideal.Quotient.eq.mpr hbr).symm.trans hby)⟩
    let e := LinearEquiv.ofBijective L ⟨hinj, hsurj⟩
    change Module.finrank GeoField T = _
    rw [← e.finrank_eq, Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport GeoField _),
      Nat.card_coe_set_eq]
  have h0sub : K1_13_6_2_3_2.outside ({0} : Finset (σ →₀ ℕ)) ⊆ K1_13_6_2_3_2.outside A := fun a ha =>
    (ha 0 (Finset.mem_singleton_self 0) (zero_le (a := a))).elim
  have hz0 : ∀ a, K1_13_6_2_3_2.sliceCount s ({0} : Finset (σ →₀ ℕ)) a = 0 := fun a => by
    have hemp : {e : σ →₀ ℕ | e ∈ K1_13_6_2_3_2.outside ({0} : Finset (σ →₀ ℕ)) ∧
        Finsupp.weight (K1_13_6_2_3_2.step ∘ s) e = a} = ∅ := by
      ext e; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro he; exact (he 0 (Finset.mem_singleton_self 0) (zero_le (a := e))).elim
    rw [K1_13_6_2_3_2.sliceCount, hemp]; simp
  obtain ⟨⟨p, hp⟩, _⟩ := K1_13_6_2_3_2_1.proof s A {0} h0sub
  obtain ⟨a0, ha0⟩ := Filter.eventually_atTop.mp (hp.mono fun a ha => by simpa [hz0 a] using ha)
  refine ⟨p, Finset.univ.sup a0, fun t ht => ?_⟩
  dsimp only; rw [hrank t]
  exact ha0 (fun j => t j) fun j => (Finset.le_sup (Finset.mem_univ j)).trans (ht j)

lemma gradedHilbert6_eq_finrank_restrict (B : Family6) [∀ i, Finite (B i)] (h0 : ∀ i, 0 ∈ B i)
    (P : Ideal GeoJets6) (t : Grade6) :
    gradedHilbert6 (slot6 B) (gradedIdeal6 B P) t =
      Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField (diagonalExponents6 B t)).map
        (Ideal.Quotient.mkₐ GeoField P).toLinearMap) := by
  let S := diagonalExponents6 B t
  have h0S : (0 : Exponent6) ∈ S := ⟨fun _ _ => 0, fun i _ => h0 i, by simp⟩
  have h1 := diagonal_hilbert6 B h0 P t 1
  rw [one_smul] at h1; rw [h1]
  let φ := Ideal.quotientMapₐ P (MvPolynomial.monomialMap GeoField S) le_rfl
  have hφ_inj : Function.Injective φ := Ideal.quotientMap_injective
  let sub1 : Submodule GeoField (MvPolynomial S GeoField ⧸ diagonalIdeal6 B P t) :=
    (MvPolynomial.restrictTotalDegree S GeoField 1).map (Ideal.Quotient.mkₐ GeoField (diagonalIdeal6 B P t)).toLinearMap
  have h_eq_img : sub1.map φ.toLinearMap =
      (MvPolynomial.restrictSupport GeoField S).map (Ideal.Quotient.mkₐ GeoField P).toLinearMap := by
    dsimp only [sub1]
    rw [← Submodule.map_comp]
    have hcomp : φ.toLinearMap.comp (Ideal.Quotient.mkₐ GeoField (diagonalIdeal6 B P t)).toLinearMap =
        (Ideal.Quotient.mkₐ GeoField P).toLinearMap.comp (MvPolynomial.monomialMap GeoField S).toLinearMap := by
      ext x; rfl
    rw [hcomp, Submodule.map_comp]
    congr 1
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap, MvPolynomial.restrictTotalDegree, MvPolynomial.restrictSupport_eq_span, Submodule.span_le]
      rintro _ ⟨d, hd, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply, MvPolynomial.monomialMap]
      dsimp only
      rw [MvPolynomial.aeval_monomial]
      have hd_sum : d.sum (fun _ k => k) ≤ 1 := hd
      by_cases hd0 : d = 0
      · subst hd0; simp only [Finsupp.prod_zero_index, MvPolynomial.algebraMap_eq, map_one, mul_one]
        rw [show (1 : GeoJets6) = MvPolynomial.monomial 0 1 by simp, MvPolynomial.monomial_mem_restrictSupport]
        exact Or.inl h0S
      · obtain ⟨v, hv⟩ : ∃ v : S, d v ≠ 0 := by by_contra! h; exact hd0 (Finsupp.ext h)
        rw [Finsupp.sum] at hd_sum
        have hdv : d = Finsupp.single v 1 := by
          ext u; by_cases huv : u = v
          · subst huv
            have := Finset.single_le_sum (f := fun k => d k) (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hv)
            simp; omega
          · by_cases hu : d u = 0
            · simp [huv, hu]
            · have := Finset.add_le_sum (f := fun k => d k) (fun _ _ => Nat.zero_le _)
                (Finsupp.mem_support_iff.mpr hv) (Finsupp.mem_support_iff.mpr hu) (Ne.symm huv)
              omega
        subst hdv
        rw [Finsupp.prod_single_index (h := fun (i : S) (k : ℕ) => (MvPolynomial.monomial i.val (1 : GeoField)) ^ k) (pow_zero _)]
        simp only [pow_one, MvPolynomial.algebraMap_eq, map_one, one_mul]
        rw [MvPolynomial.monomial_mem_restrictSupport]; exact Or.inl v.2
    · rw [MvPolynomial.restrictSupport_eq_span, Submodule.span_le]
      rintro _ ⟨m, hm, rfl⟩
      refine ⟨MvPolynomial.X ⟨m, hm⟩, ?_, ?_⟩
      · rw [SetLike.mem_coe, MvPolynomial.mem_restrictTotalDegree]; simp [MvPolynomial.totalDegree_X]
      · change (MvPolynomial.monomialMap GeoField S) (MvPolynomial.X ⟨m, hm⟩) = MvPolynomial.monomial m 1
        rw [MvPolynomial.monomialMap, MvPolynomial.aeval_X]
  change Module.finrank GeoField sub1 = _
  rw [← h_eq_img]
  have heq_range : LinearMap.range (φ.toLinearMap.comp sub1.subtype) = sub1.map φ.toLinearMap := by
    ext x; simp only [Submodule.mem_map, LinearMap.mem_range, LinearMap.comp_apply, Subtype.exists]
    exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩⟩
  rw [← heq_range]
  exact LinearEquiv.finrank_eq (LinearEquiv.ofInjective (φ.toLinearMap.comp sub1.subtype)
    (hφ_inj.comp Subtype.val_injective))

private lemma line_of_diagonal6_local (B : Family6) [∀ i, Finite (B i)] (h0 : ∀ i, 0 ∈ B i)
    (P : Ideal GeoJets6) {p : Form6}
    (hp : Represents6 p (fun t => gradedHilbert6 (slot6 B) (gradedIdeal6 B P) t))
    (t : Grade6) (ht : ∀ j, 0 < t j) :
    line6 t p = MvPolynomial.affineHilbertPolynomial (diagonalIdeal6 B P t) := by
  have hline : ∀ (q : Form6) (N : ℕ), (line6 t q).eval (N : ℚ) = MvPolynomial.eval (fun j => ((N • t) j : ℚ)) q := by
    intro q N
    induction q using MvPolynomial.induction_on with
    | C a => simp [line6]
    | add a b ha hb => rw [map_add, Polynomial.eval_add, map_add, ha, hb]
    | mul_X a j ha =>
      rw [map_mul, Polynomial.eval_mul, map_mul, ha]; congr 1
      simp only [line6, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        Nat.cast_mul, mul_comm]
  obtain ⟨N0, hN0⟩ := hp
  refine MvPolynomial.eq_affineHilbertPolynomial_of_eval_eq (N₀ := N0) fun N hN => ?_
  rw [hline p N, hN0 _ (fun j => hN.trans (Nat.le_mul_of_pos_right N (ht j)))]
  dsimp only; rw [diagonal_hilbert6 B h0]

lemma totalDegree_le_of_represents6 (B : Family6) [∀ i, Finite (B i)] (h0 : ∀ i, 0 ∈ B i)
    (P : Ideal GeoJets6) {d : ℕ} (hd : DimLE6 P d) {p : Form6}
    (hp : Represents6 p (fun t => gradedHilbert6 (slot6 B) (gradedIdeal6 B P) t)) :
    p.totalDegree ≤ d := by
  have hline_deg : ∀ t : Grade6, (∀ j, 0 < t j) → (line6 t p).natDegree ≤ d := fun t ht => by
    rw [line_of_diagonal6_local B h0 P hp t ht]
    let φ := Ideal.quotientMapₐ P (MvPolynomial.monomialMap GeoField (diagonalExponents6 B t)) le_rfl
    exact (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_injective φ Ideal.quotientMap_injective).trans
      (K1_13_6_2_4_2.hilbert_degree_le hd)
  by_contra hlt; push Not at hlt
  set k := p.totalDegree
  let top : Form6 := ∑ e ∈ p.support.filter (fun e => e.sum (fun _ n => n) = k), MvPolynomial.monomial e (p.coeff e)
  have htop_ne : top ≠ 0 := by
    have hsupp_ne : p.support.Nonempty := MvPolynomial.support_nonempty.mpr (fun h0 => by
      have hk0 : k = 0 := by simp [k, h0]
      omega)
    obtain ⟨e0, he0, hdeg0⟩ := Finset.exists_mem_eq_sup p.support hsupp_ne (fun e => e.sum fun _ n => n)
    have hdeg0' : e0.sum (fun _ n => n) = k := hdeg0.symm
    intro hz
    have hc := congrArg (fun q : Form6 => q.coeff e0) hz
    rw [show (0 : Form6).coeff e0 = 0 from rfl, MvPolynomial.coeff_sum, Finset.sum_eq_single e0] at hc
    · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl] at hc; exact MvPolynomial.mem_support_iff.mp he0 hc
    · intro e _ hne; rw [MvPolynomial.coeff_monomial, ite_eq_right hne]
    · exact fun hnot => absurd (Finset.mem_filter.mpr ⟨he0, hdeg0'⟩) hnot
  have hcoeff_k : ∀ t : Grade6, (line6 t p).coeff k = MvPolynomial.eval (fun j => (t j : ℚ)) top := fun t => by
    conv_lhs => rw [p.as_sum, map_sum, ← Polynomial.lcoeff_apply, map_sum]
    dsimp only [top]; rw [map_sum]
    have hmon (e : Grade6) (c : ℚ) : line6 t (MvPolynomial.monomial e c) =
        Polynomial.C (c * e.prod fun j n => (t j : ℚ) ^ n) * Polynomial.X ^ (e.sum fun _ n => n) := by
      rw [MvPolynomial.monomial_eq, map_mul, line6, MvPolynomial.eval₂Hom_C, map_finsuppProd, Finsupp.prod,
        Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
      simp only [map_pow, MvPolynomial.eval₂Hom_X', mul_pow, Finset.prod_mul_distrib, map_mul]
      simp_rw [← Polynomial.C_pow]
      rw [← mul_assoc]; congr 1
      rw [← map_prod]; rfl
    simp_rw [Polynomial.lcoeff_apply, hmon, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : e.sum (fun _ n => n) = k
    · rw [ite_eq_left he.symm, ite_eq_left he, MvPolynomial.eval_monomial]
    · rw [ite_eq_right (Ne.symm he), ite_eq_right he]
  have hvan_pos : ∀ t : Fin 6 → ℕ, (∀ j, 0 < t j) → MvPolynomial.eval (fun j => (t j : ℚ)) top = 0 := fun t ht => by
    let tg : Grade6 := Finsupp.equivFunOnFinite.symm t
    have htg : ∀ j, 0 < tg j := fun j => by simpa [tg] using ht j
    have heq := hcoeff_k tg
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hline_deg tg htg) hlt)] at heq
    have hfun : (fun j => (tg j : ℚ)) = (fun j => (t j : ℚ)) := by funext j; simp [tg]
    rw [hfun] at heq; exact heq.symm
  have hpos_nonvan : ∀ {n : ℕ} (q : MvPolynomial (Fin n) ℚ),
      (∀ t : Fin n → ℕ, (∀ j, 0 < t j) → MvPolynomial.eval (fun j => (t j : ℚ)) q = 0) → q = 0 := by
    intro n; induction n with
    | zero =>
      intro q hq
      have h0 := hq Fin.elim0 (fun j => j.elim0)
      rw [MvPolynomial.eq_C_of_isEmpty q] at h0 ⊢
      rw [MvPolynomial.eval_C] at h0; simp [h0]
    | succ n ih =>
      intro q hq
      let e_fin := MvPolynomial.finSuccEquiv ℚ n
      apply e_fin.injective; rw [map_zero]
      refine AddMonoidAlgebra.ext (Finsupp.ext fun d => ?_)
      rw [Polynomial.coeff_zero]
      refine ih ((e_fin q).coeff d) fun t ht => ?_
      have hpoly0 : Polynomial.map (MvPolynomial.eval (fun j : Fin n => (t j : ℚ))) (e_fin q) = 0 := by
        apply Polynomial.eq_zero_of_infinite_isRoot
        refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective
          (f := fun a : ℕ => ((a + 1 : ℕ) : ℚ)) (fun a b h => by
            have h' : a + 1 = b + 1 := Nat.cast_injective h; omega))
        rintro _ ⟨a, rfl⟩
        rw [Set.mem_ofPred_eq, Polynomial.IsRoot]
        have h := hq (Fin.cons (α := fun _ => ℕ) (a + 1) t) (Fin.cases (Nat.succ_pos a) ht)
        have hcons : (fun j : Fin (n + 1) => ((Fin.cons (α := fun _ => ℕ) (a + 1) t j : ℕ) : ℚ)) =
            Fin.cons (α := fun _ => ℚ) ((a + 1 : ℕ) : ℚ) (fun j => (t j : ℚ)) := by
          funext j; refine Fin.cases ?_ ?_ j <;> simp
        rw [hcons, MvPolynomial.eval_eq_eval_mv_eval'] at h
        exact h
      have hc := congrArg (fun p : Polynomial ℚ => p.coeff d) hpoly0
      simpa [Polynomial.coeff_map] using hc
  exact htop_ne (hpos_nonvan top hvan_pos)

/-- Coordinate extraction for `ext6 C` along a `BaseField`-basis of `GeoField` (via `mem_ext6_iff`). -/
private lemma mem_ext6_coord_of_bas {ιB : Type*} (b : Module.Basis ιB BaseField GeoField)
    {C : Ideal Poly5s} {ι : Type*} [Fintype ι] (g : ι → GeoField) (f : ι → Poly5s)
    (hmem : (∑ k : ι, MvPolynomial.C (g k) * toGeo6 (f k)) ∈ ext6 C) (α : ιB) :
    (∑ k : ι, MvPolynomial.C (b.repr (g k) α) * f k) ∈ C := by
  rw [mem_ext6_iff] at hmem
  have hproj : proj65 (∑ k : ι, MvPolynomial.C (g k) * toGeo6 (f k)) =
      ∑ k : ι, MvPolynomial.C (g k) * MvPolynomial.map (algebraMap BaseField GeoField) (f k) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun k _ => by
      rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq, proj65_toGeo6]
  rw [hproj] at hmem
  let coordFun (β : ιB) (p : MvPolynomial (Fin 5) GeoField) : Poly5s :=
    ∑ m ∈ p.support, MvPolynomial.monomial m (b.repr (p.coeff m) β)
  have hcoord_coeff (β : ιB) (p : MvPolynomial (Fin 5) GeoField) (m : Fin 5 →₀ ℕ) :
      (coordFun β p).coeff m = b.repr (p.coeff m) β := by
    simp only [coordFun, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hm : m ∈ p.support
    · rw [Finset.sum_eq_single m (fun _ _ h => ite_eq_right h) (fun h => absurd hm h), ite_eq_left rfl]
    · rw [Finset.sum_eq_zero (fun u hu => ite_eq_right (fun h => by subst h; exact hm hu)),
        MvPolynomial.notMem_support_iff.mp hm, map_zero]; rfl
  let coord (β : ιB) : MvPolynomial (Fin 5) GeoField →ₗ[BaseField] Poly5s :=
    { toFun := coordFun β
      map_add' := fun p q => by ext m; simp [hcoord_coeff, map_add]
      map_smul' := fun c p => by ext m; simp [hcoord_coeff, map_smul] }
  have hcoord_mul (β : ιB) (p : MvPolynomial (Fin 5) GeoField) (a : Poly5s) :
      coord β (p * MvPolynomial.map (algebraMap BaseField GeoField) a) = coord β p * a := by
    ext m; change (coordFun β _).coeff m = _
    rw [hcoord_coeff, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun xy _ => ?_
    rw [MvPolynomial.coeff_map, mul_comm (p.coeff xy.1), ← Algebra.smul_def, map_smul, Finsupp.smul_apply,
      smul_eq_mul, mul_comm]; exact congrArg (· * _) (hcoord_coeff β p xy.1).symm
  let Jb : Ideal (MvPolynomial (Fin 5) GeoField) :=
    { carrier := {q | ∀ β, coord β q ∈ C}
      add_mem' := fun hx hy β => by rw [map_add]; exact C.add_mem (hx β) (hy β)
      zero_mem' := fun β => by simp [map_zero]
      smul_mem' := fun r x hx β => by
        let S : Finset ιB := x.support.biUnion fun m => (b.repr (x.coeff m)).support
        have hx_eq : x = ∑ γ ∈ S, MvPolynomial.C (b γ) * MvPolynomial.map (algebraMap BaseField GeoField) (coord γ x) := by
          ext m; rw [MvPolynomial.coeff_sum]
          have hs : ∑ γ ∈ S, (MvPolynomial.C (b γ) * MvPolynomial.map (algebraMap BaseField GeoField) (coord γ x)).coeff m =
              ∑ γ ∈ S, (b.repr (x.coeff m) γ) • b γ := Finset.sum_congr rfl fun γ _ => by
            rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, show (coord γ x).coeff m = b.repr (x.coeff m) γ from hcoord_coeff γ x m,
              Algebra.smul_def, mul_comm]
          rw [hs]; by_cases hm : m ∈ x.support
          · rw [← Finset.sum_subset (Finset.subset_biUnion_of_mem _ hm) (fun γ _ hγ => by rw [Finsupp.notMem_support_iff.mp hγ, zero_smul])]
            exact (b.linearCombination_repr (x.coeff m)).symm
          · rw [MvPolynomial.notMem_support_iff.mp hm, map_zero]; simp
        change coord β (r * x) ∈ C
        rw [hx_eq, Finset.mul_sum, map_sum]
        refine C.sum_mem fun γ _ => by rw [← mul_assoc, hcoord_mul]; exact C.mul_mem_left _ (hx γ) }
  have hle : C.map (MvPolynomial.map (algebraMap BaseField GeoField)) ≤ Jb := by
    rw [Ideal.map_le_iff_le_comap]; intro a ha β
    change coord β (MvPolynomial.map (algebraMap BaseField GeoField) a) ∈ C
    have h1 := hcoord_mul β 1 a; rw [one_mul] at h1; rw [h1]; exact C.mul_mem_left _ ha
  have hα := hle hmem α
  change coord α (∑ k : ι, MvPolynomial.C (g k) * MvPolynomial.map (algebraMap BaseField GeoField) (f k)) ∈ C at hα
  rw [map_sum] at hα
  convert hα using 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hcoord_mul]; congr 1; ext m
  rw [show (coord α (MvPolynomial.C (g k))).coeff m = b.repr ((MvPolynomial.C (g k)).coeff m) α from hcoord_coeff α _ m,
    MvPolynomial.coeff_C, MvPolynomial.coeff_C]
  split_ifs <;> simp

/-- Any `m` `RatZ`-independent classes in `Poly4Z ⧸ C.map toPoly4Z` satisfy `m ≤ curveDeg5 C UClass5`. -/
lemma finrank_le_curveDeg5_UClass5 {C : Ideal Poly5s} (_hC : C.IsPrime) (hdim : DimLE5 C 1)
    (_hdomZ : variesAt5 C 4) {m : ℕ} (v : Fin m → Poly4Z ⧸ C.map toPoly4Z)
    (hv : LinearIndependent RatZ v) : (m : ℚ) ≤ curveDeg5 C UClass5 := by
  classical
  choose gOf hgOf using fun j : Fin m => Ideal.Quotient.mk_surjective (v j)
  choose dOf fOf hd_ne hf_eq using fun j : Fin m => exists_clear_denom_toPoly4Z (gOf j)
  have hind : ∀ c : Fin m → Polynomial BaseField,
      (∑ j : Fin m, Polynomial.aeval (MvPolynomial.X (4 : Fin 5)) (c j) * fOf j) ∈ C → ∀ j, c j = 0 := by
    intro c hc
    have hsum0 : ∑ j : Fin m, (algebraMap (Polynomial BaseField) RatZ (c j * dOf j)) • v j = 0 := by
      have h1 : toPoly4Z (∑ j : Fin m, Polynomial.aeval (MvPolynomial.X (4 : Fin 5)) (c j) * fOf j) ∈ C.map toPoly4Z :=
        Ideal.mem_map_of_mem toPoly4Z hc
      rw [map_sum] at h1
      have h2 : (∑ j : Fin m, MvPolynomial.C (algebraMap (Polynomial BaseField) RatZ (c j * dOf j)) * gOf j) ∈ C.map toPoly4Z := by
        convert h1 using 1
        refine Finset.sum_congr rfl fun j _ => ?_
        symm; rw [map_mul, toPoly4Z_aeval_X4, hf_eq j, ← mul_assoc, ← MvPolynomial.C_mul, ← map_mul]
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum] at h2
      convert h2 using 1
      refine Finset.sum_congr rfl fun j _ => by rw [← hgOf j, ← MvPolynomial.smul_eq_C_mul]; rfl
    have h0 := Fintype.linearIndependent_iff.mp hv (fun j => algebraMap (Polynomial BaseField) RatZ (c j * dOf j)) hsum0
    intro j
    exact (mul_eq_zero.mp ((map_eq_zero_iff _ (IsFractionRing.injective (Polynomial BaseField) RatZ)).mp (h0 j))).resolve_right (hd_ne j)
  let cs : Fin 5 → Class5 := ![UClass5, unitClass5, unitClass5, unitClass5, unitClass5]
  have hcs : ∀ j : Fin 5, Chamber5 (cs j).1 := fun j => by
    fin_cases j <;> simp [cs, UClass5, unitClass5, Chamber5, zeroCap5, unitCap5]
  let B := family5 cs
  have h0B : ∀ i, 0 ∈ B i := zero_mem_family5 cs
  obtain ⟨p, hp⟩ := exists_represents6_local B (ext6 C)
  have hdeg_p : p.totalDegree ≤ 1 := totalDegree_le_of_represents6 B h0B (ext6 C) hdim hp
  have hcurv : curveDeg5 C UClass5 = p.coeff (squarefree6 {0}) / 6 := by
    have h1 := mixedDeg5_curve_eq_curveDeg5_at hdim hcs (i := 0) (by decide) (by decide) (by decide)
    have h2 := mixedDegree6_eq 6 B h0B (ext6 C) {0} hp
    change curveDeg5 C (cs 0) = _
    rw [← h1, mixedDeg5, Finset.image_singleton, show ({Fin.castSucc (0 : Fin 5)} : Finset (Fin 6)) = {0} by decide]
    change mixedDegree6 6 B (ext6 C) {0} = _; rw [h2]; simp
  obtain ⟨N0, hN0⟩ := hp
  let dmax : ℕ := Finset.univ.sup fun j : Fin m => (fOf j).totalDegree + 3 * (fOf j).totalDegree
  let M0 : ℕ := max (max N0 1) (dmax + 1)
  have hf_supp : ∀ (j : Fin m) (a : Fin 5 →₀ ℕ), a ∈ (fOf j).support → emb56Exp a ∈ M0 • (B 1) := fun j a ha => by
    have htd : a 0 + a 1 + a 2 + a 3 + a 4 ≤ (fOf j).totalDegree := by
      have := MvPolynomial.le_totalDegree ha; rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_five] at this; exact this
    have hle_M : (fOf j).totalDegree ≤ M0 := by
      have : (fOf j).totalDegree ≤ dmax := le_trans (Nat.le_add_right _ _)
        (Finset.le_sup (f := fun j : Fin m => (fOf j).totalDegree + 3 * (fOf j).totalDegree) (Finset.mem_univ j))
      omega
    have hmem : emb56Exp a ∈ Support5BJ6 (scaleClass5 (M0 * 6) unitClass5) := by
      refine ⟨a, ?_, rfl⟩
      simp only [Support5BJ, scaleClass5, scaleCap5, unitClass5, unitCap5, Set.mem_ofPred_eq]
      omega
    have hB1 : B 1 = Support5BJ6 (scaleClass5 6 unitClass5) := rfl
    rw [hB1, Support5BJ6_nsmul_scale6 (by simp [Chamber5, unitClass5, unitCap5])]
    convert hmem using 2
    simp only [scaleClass5, scaleCap5, Prod.mk.injEq]; refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> ring
  rw [hcurv]
  have hbase_lin : ∀ n : ℕ, M0 ≤ n →
      (m : ℚ) * ((6 * n + 1 : ℕ) : ℚ) ≤
        p.coeff 0 + ∑ i : Fin 6, p.coeff (Finsupp.single i 1) * (if i = 0 then (n : ℚ) else (M0 : ℚ)) := by
    intro n hn
    let t : Grade6 := Finsupp.equivFunOnFinite.symm ![n, M0, M0, M0, M0, M0]
    have hval := hN0 t (fun i => by fin_cases i <;> simp [t] <;> omega)
    have hp_eval : MvPolynomial.eval (fun i => (t i : ℚ)) p =
        p.coeff 0 + ∑ i : Fin 6, p.coeff (Finsupp.single i 1) * (if i = 0 then (n : ℚ) else (M0 : ℚ)) := by
      conv_lhs => rw [p.as_sum, map_sum]
      have hsupp : p.support ⊆ insert (0 : Fin 6 →₀ ℕ) (Finset.univ.image fun i : Fin 6 => Finsupp.single i 1) := by
        intro e he
        have hd : e.sum (fun _ k => k) ≤ 1 := (MvPolynomial.le_totalDegree he).trans hdeg_p
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hd
        by_cases h0 : e = 0
        · exact h0.symm ▸ Finset.mem_insert_self _ _
        · obtain ⟨i, hi⟩ : ∃ i : Fin 6, e i ≠ 0 := by by_contra! h; exact h0 (Finsupp.ext h)
          have h1 : e = Finsupp.single i 1 := by
            ext j; by_cases hji : j = i
            · subst hji
              have := Finset.single_le_sum (f := fun k => e k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
              simp; omega
            · have := Finset.add_le_sum (f := fun k => e k) (fun _ _ => Nat.zero_le _)
                (Finset.mem_univ i) (Finset.mem_univ j) (Ne.symm hji)
              simp [hji]; omega
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h1.symm⟩)
      rw [Finset.sum_subset hsupp (fun e _ he => by rw [MvPolynomial.notMem_support_iff.mp he, MvPolynomial.monomial_zero, map_zero]),
        Finset.sum_insert (by simp [Finsupp.single_eq_zero]),
        Finset.sum_image (by intro a _ b _ h; exact (Finsupp.single_left_inj (by omega)).mp h)]
      simp only [MvPolynomial.eval_monomial, Finsupp.prod_zero_index, mul_one]
      congr 1; refine Finset.sum_congr rfl fun i _ => by fin_cases i <;> simp [t]
    dsimp only at hval
    rw [hp_eval, gradedHilbert6_eq_finrank_restrict B h0B (ext6 C) t] at hval
    let V : Submodule GeoField (GeoJets6 ⧸ ext6 C) :=
      (MvPolynomial.restrictSupport GeoField (diagonalExponents6 B t)).map
        (Ideal.Quotient.mkₐ GeoField (ext6 C)).toLinearMap
    have hcard : m * (6 * n + 1) ≤ Module.finrank GeoField V := by
      have hmemV : ∀ (j : Fin m) (k : Fin (6 * n + 1)),
          Ideal.Quotient.mk (ext6 C) (toGeo6 (MvPolynomial.X (4 : Fin 5) ^ k.val * fOf j)) ∈ V := fun j k => by
        refine ⟨toGeo6 (MvPolynomial.X (4 : Fin 5) ^ k.val * fOf j), ?_, rfl⟩
        rw [SetLike.mem_coe, MvPolynomial.mem_restrictSupport_iff]; intro e he
        have he' : e ∈ Finset.image emb56Exp (MvPolynomial.X (4 : Fin 5) ^ k.val * fOf j).support := by
          change e ∈ (MvPolynomial.rename Fin.castSucc
            (MvPolynomial.map (algebraMap BaseField GeoField) (MvPolynomial.X (4 : Fin 5) ^ k.val * fOf j))).support at he
          rw [MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 5)] at he
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he
          exact Finset.mem_image.mpr ⟨w, MvPolynomial.support_map_subset _ _ hw, rfl⟩
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he'
        obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hu)
        rw [MvPolynomial.support_X_pow, Finset.mem_singleton] at ha; subst ha
        rw [map_add, diagonal_sum6]
        have ha0 : emb56Exp (Finsupp.single (4 : Fin 5) k.val) ∈ t 0 • B 0 := by
          have hB0 : B 0 = Support5BJ6 (scaleClass5 6 UClass5) := rfl
          rw [hB0, Support5BJ6_nsmul_scale6 (by simp [Chamber5, UClass5, zeroCap5]), show t 0 = n by simp [t]]
          refine ⟨Finsupp.single 4 k.val, ?_, rfl⟩
          simp only [Support5BJ, scaleClass5, scaleCap5, UClass5, zeroCap5, Set.mem_ofPred_eq]
          simp; omega
        have hb1 : emb56Exp b ∈ t 1 • B 1 := by rw [show t 1 = M0 by simp [t]]; exact hf_supp j b hb
        have hz (i : Fin 6) : (0 : Exponent6) ∈ t i • B i := by
          have haux : ∀ r : ℕ, (0 : Exponent6) ∈ r • B i := fun r => by
            induction r with
            | zero => simp
            | succ r ihr => rw [succ_nsmul, show (0 : Exponent6) = 0 + 0 by simp]; exact Set.add_mem_add ihr (h0B i)
          exact haux (t i)
        rw [Fin.sum_univ_six, show emb56Exp (Finsupp.single 4 k.val) + emb56Exp b =
          emb56Exp (Finsupp.single 4 k.val) + emb56Exp b + 0 + 0 + 0 + 0 by simp]
        exact Set.add_mem_add (Set.add_mem_add (Set.add_mem_add (Set.add_mem_add
          (Set.add_mem_add ha0 hb1) (hz 2)) (hz 3)) (hz 4)) (hz 5)
      let fam : Fin m × Fin (6 * n + 1) → V := fun jk =>
        ⟨Ideal.Quotient.mk (ext6 C) (toGeo6 (MvPolynomial.X (4 : Fin 5) ^ jk.2.val * fOf jk.1)), hmemV jk.1 jk.2⟩
      have hli : LinearIndependent GeoField fam := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        let bas := Module.Basis.ofVectorSpace BaseField GeoField
        have hsum_mem : (∑ jk : Fin m × Fin (6 * n + 1),
            MvPolynomial.C (g jk) * toGeo6 (MvPolynomial.X (4 : Fin 5) ^ jk.2.val * fOf jk.1)) ∈ ext6 C := by
          have h0 := congrArg Subtype.val hg
          simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero, fam] at h0
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
          convert h0 using 1
          refine Finset.sum_congr rfl fun jk _ => by rw [← MvPolynomial.smul_eq_C_mul]; rfl
        have hcoord : ∀ ι0, (∑ j : Fin m, Polynomial.aeval (MvPolynomial.X (4 : Fin 5))
            (∑ k : Fin (6 * n + 1), Polynomial.monomial k.val (bas.repr (g (j, k)) ι0)) * fOf j) ∈ C := fun ι0 => by
          have hmem_i := mem_ext6_coord_of_bas bas g (fun jk => MvPolynomial.X (4 : Fin 5) ^ jk.2.val * fOf jk.1) hsum_mem ι0
          convert hmem_i using 1
          simp only [map_sum, Finset.sum_mul, Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
        intro ⟨j, k⟩
        have hrepr0 : ∀ ι0, bas.repr (g (j, k)) ι0 = 0 := fun ι0 => by
          have hc := congrArg (fun q : Polynomial BaseField => q.coeff k.val) (hind _ (hcoord ι0) j)
          rw [Polynomial.coeff_zero, ← Polynomial.lcoeff_apply, map_sum] at hc
          simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply] at hc
          rw [Finset.sum_eq_single k (fun k' _ hk' => ite_eq_right (fun h => hk' (Fin.ext h)))
            (fun h => absurd (Finset.mem_univ k) h), ite_eq_left rfl] at hc
          exact hc
        exact bas.repr.injective (by ext ι0; simp [hrepr0 ι0])
      have : Module.Finite GeoField (MvPolynomial.restrictSupport GeoField (diagonalExponents6 B t)) :=
        Module.Finite.of_basis (MvPolynomial.basisRestrictSupport GeoField _)
      have : Module.Finite GeoField V := Module.Finite.map _ _
      simpa [Fintype.card_prod, Fintype.card_fin] using hli.fintype_card_le_finrank
    rw [hval]; exact_mod_cast hcard
  have hslope : (6 : ℚ) * (m : ℚ) ≤ p.coeff (squarefree6 {0}) := by
    have hsq : Finsupp.single (0 : Fin 6) 1 = squarefree6 {0} := by
      ext i; fin_cases i <;> simp [squarefree6, unitGrade6]
    refine slope_le_of_ev (a := (m : ℚ))
      (b := p.coeff 0 + ∑ i ∈ Finset.univ.erase (0 : Fin 6), p.coeff (Finsupp.single i 1) * (M0 : ℚ)) M0 ?_
    intro n hn; have h1 := hbase_lin n hn
    have hsplit : ∑ i : Fin 6, p.coeff (Finsupp.single i 1) * (if i = 0 then (n : ℚ) else (M0 : ℚ)) =
        p.coeff (squarefree6 {0}) * (n : ℚ) +
        ∑ i ∈ Finset.univ.erase (0 : Fin 6), p.coeff (Finsupp.single i 1) * (M0 : ℚ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 6))]; simp only [ite_true, hsq]
      congr 1
    rw [hsplit] at h1; push_cast at h1; linarith
  linarith

theorem rank_at5 {C : Ideal Poly5s} (hC : C.IsPrime) (hdim : DimLE5 C 1)
    (hdomZ : variesAt5 C 4) (hdegU : curveDeg5 C UClass5 < (p7000 : ℚ)) : FiniteAt5 C := by
  classical
  have hP : (C.map toPoly4Z).IsPrime := isPrime_map_toPoly4Z_of_dom_z hC hdomZ
  let M4 := Poly4Z ⧸ C.map toPoly4Z
  let b := Module.Basis.ofVectorSpace RatZ M4
  have hfin_idx : Finite (Module.Basis.ofVectorSpaceIndex RatZ M4) := by
    by_contra hinf
    have : Infinite (Module.Basis.ofVectorSpaceIndex RatZ M4) := not_finite_iff_infinite.mp hinf
    obtain ⟨N, hN⟩ := exists_nat_gt (curveDeg5 C UClass5)
    let emb : Fin N ↪ Module.Basis.ofVectorSpaceIndex RatZ M4 :=
      (Function.Embedding.mk Fin.val Fin.val_injective).trans (Infinite.natEmbedding _)
    exact hN.not_ge (finrank_le_curveDeg5_UClass5 hC hdim hdomZ (b ∘ emb) (b.linearIndependent.comp emb emb.injective))
  let _ : Fintype (Module.Basis.ofVectorSpaceIndex RatZ M4) := Fintype.ofFinite _
  have : Module.Finite RatZ M4 := Module.Finite.of_basis b
  have hpos : 1 ≤ Module.finrank RatZ M4 := by
    have : Nontrivial M4 := Ideal.Quotient.nontrivial_iff.mpr hP.ne_top
    exact Module.finrank_pos.nat_succ_le
  have hprice : (Module.finrank RatZ M4 : ℚ) ≤ curveDeg5 C UClass5 := by
    let e := Fintype.equivFin (Module.Basis.ofVectorSpaceIndex RatZ M4)
    have hbd := finrank_le_curveDeg5_UClass5 hC hdim hdomZ (b ∘ e.symm) (b.linearIndependent.comp e.symm e.symm.injective)
    rwa [(Module.finrank_eq_card_basis b).symm] at hbd
  exact ⟨hP, inferInstance, hpos, Nat.cast_lt.mp (hprice.trans_lt hdegU), hprice⟩

lemma reduce6_send {C : Ideal Poly5s} {q : Jets6} (hq : q ∈ liftIdeal6 (locus6 parameter5 C)) :
    reduce6 q ∈ C.map toPoly4Z := by
  obtain ⟨f, rfl⟩ := (pack6 BaseField).surjective q
  rw [mem_pack6] at hq; rw [reduce6_pack6]; exact Ideal.mem_map_of_mem toPoly4Z hq

lemma jet_project6Q {R₀ : Ramp6} {e q0 m n i r : ℕ} {W : Ideal Poly6} {C : Ideal Poly5s} {f : Poly6}
    (hh : Deep6Q R₀ e q0 m) (hn : n ≤ m) (hb : baseOf6 (R₀.floor n : Set Poly6) W)
    (hf : f ∈ R₀.floor i) (hr : i + e * r ≤ n) (hx : W ≤ locus6 parameter5 C) :
    Koala7054.Slim.pass (grad4 (L := RatZ)) (C.map toPoly4Z) r (reduce6 (pack6 BaseField f)) := by
  have haux : ∀ (r' : ℕ) (g : Jets6),
      (∀ w : List (Fin 6), (∀ t ∈ w, t.val < 4) → w.length ≤ r' → iterateD6 w g ∈ liftIdeal6 (locus6 parameter5 C)) →
      Koala7054.Slim.pass (grad4 (L := RatZ)) (C.map toPoly4Z) r' (reduce6 g) := by
    intro r'; induction r' with
    | zero => intro g hg; exact reduce6_send (hg [] (by simp) (Nat.zero_le _))
    | succ r' ih =>
      intro g hg; rw [Koala7054.Slim.pass]
      refine ⟨ih g fun w hw hl => hg w hw (by omega), fun t => ?_⟩
      rw [← red6_D t g]
      refine ih (MvPolynomial.pderiv t.castSucc.castSucc g) fun w hw hl => ?_
      have hw' : ∀ u ∈ w ++ [t.castSucc.castSucc], u.val < 4 := fun u hu => by
        rcases List.mem_append.mp hu with h1 | h2
        · exact hw u h1
        · simp only [List.mem_singleton] at h2; subst h2; exact t.isLt
      have happ : ∀ (w1 w2 : List (Fin 6)) (q : Jets6), iterateD6 (w1 ++ w2) q = iterateD6 w1 (iterateD6 w2 q) :=
        fun w1 w2 q => by induction w1 with | nil => rfl | cons a w1 ih1 => simp [iterateD6, ih1]
      have heq := hg (w ++ [t.castSucc.castSucc]) hw' (by simp; omega)
      rwa [happ, iterateD6, iterateD6] at heq
  have hwt_all : ∀ w : List (Fin 6), (∀ t ∈ w, t.val < 4) → wordWt6Q e q0 w = e * w.length := fun w => by
    induction w with
    | nil => intro _; simp [wordWt6Q]
    | cons a w ih =>
      intro hw
      simp only [wordWt6Q, List.map_cons, List.sum_cons, List.length_cons, stepWt6Q,
        ite_eq_left (hw a List.mem_cons_self)]
      rw [show (w.map (stepWt6Q e q0)).sum = wordWt6Q e q0 w from rfl,
        ih fun u hu => hw u (List.mem_cons_of_mem _ hu)]; ring
  refine haux r (pack6 BaseField f) fun w hw hl => ?_
  exact Ideal.map_mono hx (hh hn hb hf w (by rw [hwt_all w hw]; nlinarith))

theorem Deep6Q.jetpow5 {R₀ : Ramp6} {e q0 m n i r : ℕ} {W : Ideal Poly6} {C : Ideal Poly5s} {f : Poly6}
    (hh : Deep6Q R₀ e q0 m) (hn : n ≤ m) (hb : baseOf6 (R₀.floor n : Set Poly6) W)
    (hf : f ∈ R₀.floor i) (hr : i + e * r ≤ n) (hx : W ≤ locus6 parameter5 C)
    (hfin : FiniteAt5 C) (hr_lt : r < p7000) :
    toPoly4Z (specFrob6 f) ∈ (C.map toPoly4Z) ^ (r + 1) := by
  have : Module.Finite RatZ (Poly4Z ⧸ C.map toPoly4Z) := hfin.finite
  have : (C.map toPoly4Z).IsMaximal := hfin.isMaximal
  let _ : Field (Poly4Z ⧸ C.map toPoly4Z) := Ideal.Quotient.field _
  have hsep : Algebra.IsSeparable RatZ (Poly4Z ⧸ C.map toPoly4Z) :=
    Bezoutian3Cap7000.CurveK.isSeparable_of_finrank_lt_char Bezoutian3Cap7000.prime_p7000 hfin.small
  have : Algebra.FormallyEtale RatZ (Poly4Z ⧸ C.map toPoly4Z) :=
    Algebra.FormallyEtale.of_isSeparable RatZ (Poly4Z ⧸ C.map toPoly4Z)
  have hpow := pass_in_power4 (L := RatZ) (p := p7000) hfin.prime hr_lt (jet_project6Q hh hn hb hf hr hx)
  rw [reduce6_pack6] at hpow
  have hev : Polynomial.eval (QuadSlim.powZ5 p7000) f = specFrob6 f := by
    rw [specFrob6_eq_eval]; rfl
  rwa [hev] at hpow

/-- Single-ramp clearance on `C ≤ Poly5s`. -/
def clearOn6 (R₀ : Ramp6) (i : ℕ) (C : Ideal Poly5s) : Prop :=
  ∀ Q : Ideal Poly5s, Q.IsPrime → Q ≤ C → baseOf6 (R₀.floor i : Set Poly6) (locus6 parameter5 Q) → C ≤ Q

/-- Two-ramp clearance on `C ≤ Poly5s` (for mixed-ramp `SubT`: no `Q < C` traps BOTH `R₀.floor j0` and `R₁.floor j1`). -/
def clearOn6Pair (R₀ : Ramp6) (j0 : ℕ) (R₁ : Ramp6) (j1 : ℕ) (C : Ideal Poly5s) : Prop :=
  ∀ Q : Ideal Poly5s, Q.IsPrime → Q ≤ C →
    baseOf6 (R₀.floor j0 : Set Poly6) (locus6 parameter5 Q) →
    baseOf6 (R₁.floor j1 : Set Poly6) (locus6 parameter5 Q) → C ≤ Q

structure Iso6 where
  n : ℕ
  j_step : ℕ
  b_deg : ℕ
  d_bs : ℕ
  k_bs : ℕ
  B0 : ℕ
  J0 : ℕ
  B1 : ℕ
  J1 : ℕ
  B2 : ℕ
  J2 : ℕ
  D : ℕ
  W : ℕ
deriving DecidableEq

def Iso6.cap (z : Iso6) : Cap5 := box5 z.D z.W
def Iso6.K (z : Iso6) (hi : ℕ) : ℕ := Kcost1_5 T7065 (b7065 + hi) z.cap

structure Iso6OK (D_in w_in marks hi : ℕ) (z : Iso6) : Prop where
  n_lt : z.n < p7000
  chamber : z.W ≤ z.D
  D_pos : 1 ≤ z.D
  eps : 1000 * lamMode1_5 T7065 (b7065 + hi) z.cap < 129 * p7000
  j3 : 3 ≤ z.j_step
  bB : D_in ≤ z.b_deg * z.j_step
  bJ : w_in / 2 + 1 ≤ z.b_deg
  k_pos : 0 < z.k_bs
  k_le : z.k_bs ≤ z.j_step * z.d_bs
  space : 2 * z.n < (z.d_bs + 1) * (z.j_step * z.d_bs + 2)
  high : 2 * z.n < twice z.j_step z.d_bs (z.k_bs + 1)
  low : 2 * z.b_deg * z.k_bs < (marks + 1) * twice z.j_step z.d_bs z.k_bs
  d_lt : z.d_bs < p7000
  J0B0 : z.J0 ≤ z.B0
  B1_pos : 1 ≤ z.B1
  J1_pos : 1 ≤ z.J1
  J1B1 : z.J1 ≤ z.B1
  J2B2 : z.J2 ≤ z.B2
  DY_lt : max z.B0 (max z.B2 (z.j_step * z.d_bs)) < p7000
  DY_L : max z.B0 (max z.B2 (z.j_step * z.d_bs)) + 2 ≤ z.D
  h1 : z.n < card4BJNat z.B0 z.J0
  h2 : z.n < card4BJDiff11 z.B1 z.J1
  h3 : z.n < cardYW z.B2 z.J2
  sumB : z.B0 + z.B1 + z.B2 + z.d_bs * z.j_step ≤ z.D + 4
  sumJ : z.J0 + z.J1 + z.J2 + z.d_bs * 3 ≤ z.W + 6

instance (D_in w_in marks hi : ℕ) (z : Iso6) : Decidable (Iso6OK D_in w_in marks hi z) := by
  refine decidable_of_iff
    (z.n < p7000 ∧ z.W ≤ z.D ∧ 1 ≤ z.D ∧ 1000 * lamMode1_5 T7065 (b7065 + hi) z.cap < 129 * p7000 ∧
     3 ≤ z.j_step ∧ D_in ≤ z.b_deg * z.j_step ∧ w_in / 2 + 1 ≤ z.b_deg ∧
     0 < z.k_bs ∧ z.k_bs ≤ z.j_step * z.d_bs ∧ 2 * z.n < (z.d_bs + 1) * (z.j_step * z.d_bs + 2) ∧
     2 * z.n < twice z.j_step z.d_bs (z.k_bs + 1) ∧ 2 * z.b_deg * z.k_bs < (marks + 1) * twice z.j_step z.d_bs z.k_bs ∧
     z.d_bs < p7000 ∧ z.J0 ≤ z.B0 ∧ 1 ≤ z.B1 ∧ 1 ≤ z.J1 ∧ z.J1 ≤ z.B1 ∧ z.J2 ≤ z.B2 ∧
     max z.B0 (max z.B2 (z.j_step * z.d_bs)) < p7000 ∧ max z.B0 (max z.B2 (z.j_step * z.d_bs)) + 2 ≤ z.D ∧
     z.n < card4BJNat z.B0 z.J0 ∧ z.n < card4BJDiff11 z.B1 z.J1 ∧ z.n < cardYW z.B2 z.J2 ∧
     z.B0 + z.B1 + z.B2 + z.d_bs * z.j_step ≤ z.D + 4 ∧ z.J0 + z.J1 + z.J2 + z.d_bs * 3 ≤ z.W + 6) ?_
  constructor
  · rintro ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24,a25⟩
    exact ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24,a25⟩
  · intro h; exact ⟨h.1,h.2,h.3,h.4,h.5,h.6,h.7,h.8,h.9,h.10,h.11,h.12,h.13,h.14,h.15,h.16,h.17,h.18,h.19,h.20,h.21,h.22,h.23,h.24,h.25⟩

lemma lamMode1_5_mono_k {T k1 k2 : ℕ} {L0 : Cap5} (hk : k1 ≤ k2) :
    lamMode1_5 T k1 L0 ≤ lamMode1_5 T k2 L0 := by
  unfold lamMode1_5; exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ hk)

lemma Kcost1_5_mono_k {T k1 k2 : ℕ} {L0 : Cap5} (hk : k1 ≤ k2)
    (hguard : 1000 * lamMode1_5 T k2 L0 < 129 * p7000) :
    Kcost1_5 T k1 L0 ≤ Kcost1_5 T k2 L0 := by
  unfold Kcost1_5
  set D : ℕ := 129 * p7000
  set n1 : ℕ := D - 1000 * lamMode1_5 T k1 L0
  set n2 : ℕ := D - 1000 * lamMode1_5 T k2 L0
  have hn_le : n2 ≤ n1 := Nat.sub_le_sub_left (Nat.mul_le_mul_left 1000 (lamMode1_5_mono_k hk)) D
  have hn2_pos : 0 < n2 := Nat.sub_pos_of_lt hguard
  have hn1_pos : 0 < n1 := lt_of_lt_of_le hn2_pos hn_le
  apply max_le_max_left
  have h1sq : 0 < n1 * n1 := Nat.mul_pos hn1_pos hn1_pos
  have h2sq : 0 < n2 * n2 := Nat.mul_pos hn2_pos hn2_pos
  have hcross : (40000 * D * (D + n1)) * (n2 * n2) ≤ (40000 * D * (D + n2)) * (n1 * n1) := by
    have h1 : n2 * n2 ≤ n1 * n1 := Nat.mul_le_mul hn_le hn_le
    have h2 : n2 * (n1 * n2) ≤ n1 * (n1 * n2) := Nat.mul_le_mul_right _ hn_le
    have h3 : (D + n1) * (n2 * n2) ≤ (D + n2) * (n1 * n1) := by nlinarith
    calc (40000 * D * (D + n1)) * (n2 * n2) = (40000 * D) * ((D + n1) * (n2 * n2)) := by ring
      _ ≤ (40000 * D) * ((D + n2) * (n1 * n1)) := Nat.mul_le_mul_left _ h3
      _ = (40000 * D * (D + n2)) * (n1 * n1) := by ring
  set M2 := 40000 * D * (D + n2); set m2 := n2 * n2; set q2 := (M2 + m2 - 1) / m2
  have hq2_ge : M2 ≤ q2 * m2 := by
    have h1 := Nat.div_add_mod (M2 + m2 - 1) m2; have h2 := Nat.mod_lt (M2 + m2 - 1) h2sq
    rw [mul_comm] at h1; change q2 * m2 + (M2 + m2 - 1) % m2 = M2 + m2 - 1 at h1; omega
  have hmul2 : 40000 * D * (D + n1) ≤ q2 * (n1 * n1) :=
    Nat.le_of_mul_le_mul_right (hcross.trans ((Nat.mul_le_mul_right _ hq2_ge).trans_eq (by ring))) h2sq
  rw [Nat.div_le_iff_le_mul_add_pred h1sq, show 40000 * D * (D + n1) + n1 * n1 - 1 = 40000 * D * (D + n1) + (n1 * n1 - 1) by omega,
    mul_comm (n1 * n1) q2]
  exact Nat.add_le_add_right hmul2 (n1 * n1 - 1)

/-- Master two-ramp power-lifted `BookSpring` pricing theorem (`bookspring_from_clearOn6Pair`):
works for BOTH single-ramp `Suite_3` (`R₁ = R₀, s0 = s1 = 1`) and mixed-ramp `SubT` (`s0, s1` power-lift)! -/
theorem bookspring_from_clearOn6Pair {u del} (M : P1.ModelAt H7065 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7065 M Γ) {lo hi : ℕ} (hlo_ge : 201 ≤ lo) (hhi_le : hi ≤ 3849)
    (hoh_lo : lo ≤ M.overhead.toNat) (hoh_hi : M.overhead.toNat ≤ hi)
    {R₀ R₁ : Ramp6} {e q0 m0 m1 n0 n1 j0 j1 marks0 marks1 s0 s1 D0 w0 A0 B0 D1 w1 A1 B1 : ℕ}
    {W : Ideal Poly6} {C : Ideal Poly5s} {z : Iso6}
    (hh0 : Deep6Q R₀ e q0 m0) (hn0 : n0 ≤ m0) (hb0 : baseOf6 (R₀.floor n0 : Set Poly6) W)
    (hr0 : j0 + e * marks0 ≤ n0) (hm0_lt : marks0 < p7000) (_hs0_pos : 0 < s0)
    (hsz0 : ∀ f ∈ R₀.floor j0, Size6 f (box5 D0 w0, A0) B0)
    (hh1 : Deep6Q R₁ e q0 m1) (hn1 : n1 ≤ m1) (hb1 : baseOf6 (R₁.floor n1 : Set Poly6) W)
    (hr1 : j1 + e * marks1 ≤ n1) (hm1_lt : marks1 < p7000) (_hs1_pos : 0 < s1)
    (hsz1 : ∀ f ∈ R₁.floor j1, Size6 f (box5 D1 w1, A1) B1)
    (hW : W ≤ locus6 parameter5 C) (hC : C.IsPrime) (hdim : DimLE5 C 1)
    (hz : variesAt5 C 4) (hy : variesAt5 C 0) (hdeg : curveDeg5 C UClass5 ≤ (z.n : ℚ))
    (hclear : clearOn6Pair R₀ j0 R₁ j1 C)
    {D_hs w_hs m_hs : ℕ} (hD0 : s0 * D0 ≤ D_hs) (hw0 : s0 * w0 ≤ w_hs)
    (hD1 : s1 * D1 ≤ D_hs) (hw1 : s1 * w1 ≤ w_hs)
    (hm0 : m_hs + 1 ≤ s0 * (marks0 + 1)) (hm1 : m_hs + 1 ≤ s1 * (marks1 + 1))
    (hok : Iso6OK D_hs w_hs m_hs hi z)
    {Γ_C : Finset K} (hΓ_sub : Γ_C ⊆ Γ)
    (hΓ_vanish : ∀ γ ∈ Γ_C, ∀ p ∈ C, MvPolynomial.aeval (jetPoint5 M F γ) p = 0) :
    ((10000 * Γ_C.card : ℕ) : ℚ) ≤ (z.K hi : ℚ) * deg5Cap C z.cap := by
  have hfin := rank_at5 hC hdim hz (hdeg.trans_lt (Nat.cast_lt.mpr hok.n_lt))
  have : Module.Finite RatZ (Poly4Z ⧸ C.map toPoly4Z) := hfin.finite
  have hoh_loZ : (lo : ℤ) ≤ M.overhead := by omega
  have hoh_hiZ : M.overhead ≤ (hi : ℤ) := by omega
  have hlam_mono : lamMode1_5 T7065 (b7065 + M.overhead.toNat) z.cap ≤ lamMode1_5 T7065 (b7065 + hi) z.cap :=
    lamMode1_5_mono_k (by omega)
  have heps_cur : 1000 * lamMode1_5 T7065 (b7065 + M.overhead.toNat) z.cap < 129 * p7000 :=
    (Nat.mul_le_mul_left 1000 hlam_mono).trans_lt hok.eps
  have hK_le : Kcost1_5 T7065 (b7065 + M.overhead.toNat) z.cap ≤ z.K hi :=
    Kcost1_5_mono_k (by omega) hok.eps
  have hdeg_nn : (0 : ℚ) ≤ deg5Cap C z.cap := by
    dsimp only [Iso6.cap]; rw [deg5Cap_eq_curveDeg5 hdim (chamber5_box5 hok.chamber)]; exact curveDeg5_nonneg hdim _
  have hest : Estimate z.j_step z.b_deg (m_hs + 1) z.n z.d_bs z.k_bs :=
    ⟨by have := hok.j3; omega, hok.k_pos, hok.k_le, hok.space, hok.high, hok.low⟩
  have hroom_mono : ∀ {B J B' J' : ℕ} {q : Poly4Z}, B ≤ B' → J ≤ J' → q ∈ room4BJ B J → q ∈ room4BJ B' J' :=
    fun hB hJ hq => room4BJ_iff.mpr fun m hm => by
      have hs := room4BJ_iff.mp hq m hm; simp only [Support5BJ4, Set.mem_ofPred_eq] at hs ⊢; omega
  have hhs : ∀ I : Ideal Poly4Z, I.IsPrime → I < C.map toPoly4Z →
      ∃ q : Poly4Z, q ∉ I ∧ q ∈ (C.map toPoly4Z) ^ (m_hs + 1) ∧ q ∈ room4BJ D_hs w_hs := by
    intro I hI hlt
    have hQle : I.comap toPoly4Z ≤ C := fun f hf =>
      (mem_map_toPoly4Z_iff_of_dom_z hC hz f).mp (hlt.le (Ideal.mem_comap.mp hf))
    by_cases h0 : baseOf6 (R₀.floor j0 : Set Poly6) (locus6 parameter5 (I.comap toPoly4Z))
    · by_cases h1 : baseOf6 (R₁.floor j1 : Set Poly6) (locus6 parameter5 (I.comap toPoly4Z))
      · exact (hlt.not_ge (Ideal.map_le_iff_le_comap.mpr (hclear _ (hI.comap _) hQle h0 h1))).elim
      · unfold baseOf6 at h1; push Not at h1; obtain ⟨f, hf, hnot⟩ := h1
        have hq_not : toPoly4Z (specFrob6 f) ∉ I := hnot
        have hq_pow := Deep6Q.jetpow5 hh1 hn1 hb1 hf hr1 hW hfin hm1_lt
        have hq_rm := toPoly4Z_mem_room4BJ (hasCap5_specFrob6 (hsz1 f hf).1 (hsz1 f hf).2)
        obtain ⟨hn', hp', hr'⟩ := bookspring_hs_pow hI hq_not hq_pow hq_rm s1
        exact ⟨_, hn', Ideal.pow_le_pow_right hm1 hp', hroom_mono hD1 hw1 hr'⟩
    · unfold baseOf6 at h0; push Not at h0; obtain ⟨f, hf, hnot⟩ := h0
      have hq_not : toPoly4Z (specFrob6 f) ∉ I := hnot
      have hq_pow := Deep6Q.jetpow5 hh0 hn0 hb0 hf hr0 hW hfin hm0_lt
      have hq_rm := toPoly4Z_mem_room4BJ (hasCap5_specFrob6 (hsz0 f hf).1 (hsz0 f hf).2)
      obtain ⟨hn', hp', hr'⟩ := bookspring_hs_pow hI hq_not hq_pow hq_rm s0
      exact ⟨_, hn', Ideal.pow_le_pow_right hm0 hp', hroom_mono hD0 hw0 hr'⟩
  have hprice := bookspring_price_7065 T7065 H7065 (lo : ℤ) (hi : ℤ) (Int.natCast_nonneg lo)
    (by unfold n7065 T7065 b7065; omega) (by unfold T7065 b7065; omega)
    (by unfold n7065 T7065 b7065; omega) (by unfold n7065 T7065; omega)
    M F hoh_loZ hoh_hiZ hC hdim hz hy hfin.positive
    (Nat.cast_le.mp (hfin.price.trans hdeg)) hok.n_lt
    (chamber5_box5 hok.chamber) hok.D_pos heps_cur hok.j3 hok.bB hok.bJ hest hok.d_lt (Nat.succ_pos m_hs)
    hok.J0B0 hok.B1_pos hok.J1_pos hok.J1B1 hok.J2B2 hok.DY_lt hok.DY_L
    (hok.h1.trans_le (card4BJNat_le_count4BJ z.B0 z.J0)) hok.h2 hok.h3
    (by simpa [Iso6.cap, box5] using hok.sumB) (by simpa [Iso6.cap, box5] using hok.sumJ)
    hhs hΓ_sub hΓ_vanish
  exact hprice.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hK_le) hdeg_nn)

theorem bookspring_from_clearOn6 {u del} (M : P1.ModelAt H7065 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7065 M Γ) {lo hi : ℕ} (hlo_ge : 201 ≤ lo) (hhi_le : hi ≤ 3849)
    (hoh_lo : lo ≤ M.overhead.toNat) (hoh_hi : M.overhead.toNat ≤ hi)
    {R₀ : Ramp6} {e q0 m n i marks D_in w_in A_in B_in : ℕ} {W : Ideal Poly6} {C : Ideal Poly5s} {z : Iso6}
    (hh : Deep6Q R₀ e q0 m) (hn : n ≤ m) (hb : baseOf6 (R₀.floor n : Set Poly6) W)
    (hr : i + e * marks ≤ n) (hm_lt : marks < p7000)
    (hsz : ∀ f ∈ R₀.floor i, Size6 f (box5 D_in w_in, A_in) B_in)
    (hW : W ≤ locus6 parameter5 C) (hC : C.IsPrime) (hdim : DimLE5 C 1)
    (hz : variesAt5 C 4) (hy : variesAt5 C 0) (hdeg : curveDeg5 C UClass5 ≤ (z.n : ℚ))
    (hclear : clearOn6 R₀ i C) (hok : Iso6OK D_in w_in marks hi z)
    {Γ_C : Finset K} (hΓ_sub : Γ_C ⊆ Γ)
    (hΓ_vanish : ∀ γ ∈ Γ_C, ∀ p ∈ C, MvPolynomial.aeval (jetPoint5 M F γ) p = 0) :
    ((10000 * Γ_C.card : ℕ) : ℚ) ≤ (z.K hi : ℚ) * deg5Cap C z.cap :=
  bookspring_from_clearOn6Pair M F hlo_ge hhi_le hoh_lo hoh_hi
    hh hn hb hr hm_lt Nat.one_pos hsz hh hn hb hr hm_lt Nat.one_pos hsz
    hW hC hdim hz hy hdeg (fun Q hQ hle h0 _ => hclear Q hQ hle h0)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hok hΓ_sub hΓ_vanish

end BookSpringBridge6

/-! ### Section 2: Small-Cap Exits (`d_p = 0`, `w_p = 0` Box Lift) & `d6 = 5` Power Divisibility -/

section SmallCapAndHyp6

private def toZ5 : Poly5s →+* Polynomial BaseField :=
  MvPolynomial.eval₂Hom Polynomial.C ![0, 0, 0, 0, Polynomial.X]

private lemma toZ5_monomial_of_zOnly {a : Fin 5 →₀ ℕ} {c : BaseField}
    (h0 : a 0 = 0) (h1 : a 1 = 0) (h2 : a 2 = 0) (h3 : a 3 = 0) :
    toZ5 (MvPolynomial.monomial a c) = Polynomial.C c * Polynomial.X ^ (a 4) := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_five]
  simp [toZ5, h0, h1, h2, h3]

private lemma specFrob6_ne_zero_of_A0_lt {Q : Poly6} {C : Cap5} {A0 A1 : ℕ}
    (hQ0 : Q ≠ 0) (hA0 : A0 < p7000) (hsz : Size6 Q (C, A0) A1) : specFrob6 Q ≠ 0 := by
  obtain ⟨k0, hk0⟩ := Polynomial.support_nonempty.mpr hQ0
  obtain ⟨a0, ha0⟩ := MvPolynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hk0)
  have ha0_4 : a0 4 ≤ A0 := (hsz.2 k0 a0 ha0).1
  intro h0
  let e0 : Fin 5 →₀ ℕ := a0 + Finsupp.single 4 (k0 * p7000)
  have hsum : specFrob6 Q = ∑ k ∈ Q.support, Q.coeff k * (MvPolynomial.X 4) ^ (k * p7000) := by
    conv_lhs => rw [Q.as_sum_support_C_mul_X_pow]
    rw [map_sum]; refine Finset.sum_congr rfl fun k _ => by
      rw [map_mul, map_pow, specFrob6_C, specFrob6_X, ← pow_mul, mul_comm p7000 k]
  have hc := congrArg (fun p : Poly5s => p.coeff e0) h0
  rw [show (0 : Poly5s).coeff e0 = 0 from rfl, hsum, MvPolynomial.coeff_sum, Finset.sum_eq_single k0] at hc
  · rw [MvPolynomial.X_pow_eq_monomial, mul_comm, MvPolynomial.coeff_monomial_mul'] at hc
    simp only [e0, le_add_iff_nonneg_left, zero_le, ite_true, add_tsub_cancel_right, one_mul] at hc
    exact MvPolynomial.mem_support_iff.mp ha0 hc
  · intro k _ hkk0
    rw [MvPolynomial.X_pow_eq_monomial, mul_comm, MvPolynomial.coeff_monomial_mul']
    split_ifs with hle
    · rw [one_mul]; apply MvPolynomial.notMem_support_iff.mp; intro hmem
      have h4 : (e0 - Finsupp.single (4 : Fin 5) (k * p7000)) 4 ≤ A0 := (hsz.2 k _ hmem).1
      have hle4 := hle 4; simp [e0] at hle4
      have hsub : (e0 - Finsupp.single (4 : Fin 5) (k * p7000)) 4 = a0 4 + k0 * p7000 - k * p7000 := by simp [e0]
      have hlt : k < k0 := by by_contra! hge; have : k0 + 1 ≤ k := Nat.lt_of_le_of_ne hge (Ne.symm hkk0); nlinarith
      have hstep : k * p7000 + p7000 ≤ k0 * p7000 := by
        simpa [Nat.add_mul, one_mul] using Nat.mul_le_mul_right p7000 hlt
      omega
    · rfl
  · exact fun hnot => absurd hk0 hnot

private lemma toZ5_deriv_spec6 (f : Poly6) :
    toZ5 (specFrob6 ((pack6 BaseField).symm (MvPolynomial.pderiv 4 (pack6 BaseField f)))) =
      (toZ5 (specFrob6 f)).derivative := by
  have hX_p : (Polynomial.X ^ p7000 : Polynomial BaseField).derivative = 0 := by
    rw [Polynomial.derivative_pow, Polynomial.derivative_X, mul_one,
      CharP.cast_eq_zero BaseField p7000, map_zero, zero_mul]
  have htoZ_pd : ∀ g : Poly5s, toZ5 (MvPolynomial.pderiv 4 g) = (toZ5 g).derivative := fun g => by
    induction g using MvPolynomial.induction_on with
    | C c => simp [toZ5]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul,
        Polynomial.derivative_mul, hp]; fin_cases i <;> simp [toZ5, MvPolynomial.pderiv_X]; ring
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add, hf, hg]
  | monomial k g =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, pack6_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne (by decide), mul_zero, mul_zero, zero_add]
    have hpd_C : MvPolynomial.pderiv (4 : Fin 6) (pack6 BaseField (Polynomial.C g)) =
        pack6 BaseField (Polynomial.C (MvPolynomial.pderiv (4 : Fin 5) g)) := by
      rw [pack6_C, pack6_C]; exact MvPolynomial.pderiv_rename (Fin.castSucc_injective 5) (4 : Fin 5) g
    rw [hpd_C, ← pack6_X, ← map_pow, ← map_mul, AlgEquiv.symm_apply_apply]
    simp only [map_mul, map_pow, specFrob6_C, specFrob6_X, htoZ_pd,
      show toZ5 (MvPolynomial.X (4 : Fin 5)) = Polynomial.X by simp [toZ5],
      Polynomial.derivative_mul, Polynomial.derivative_pow, hX_p, mul_zero, add_zero]
    exact mul_comm _ _

private lemma poly_dvd_pow_of_deriv_eval (Pz : Polynomial BaseField) (z0 : BaseField) {m : ℕ}
    (hm : m < p7000) (hvan : ∀ j ≤ m, (Polynomial.derivative^[j] Pz).eval z0 = 0) :
    (Polynomial.X - Polynomial.C z0) ^ (m + 1) ∣ Pz := by
  have hderiv_k : ∀ r : ℕ, ∀ b : Polynomial BaseField,
      (Polynomial.derivative^[r] ((Polynomial.X - Polynomial.C z0) ^ r * b)).eval z0 =
        (r.factorial : BaseField) * b.eval z0 := fun r => by
    induction r with
    | zero => intro b; simp
    | succ r ihr =>
      intro b
      have hder : Polynomial.derivative ((Polynomial.X - Polynomial.C z0) ^ (r + 1) * b) =
          (Polynomial.X - Polynomial.C z0) ^ r *
            (((r + 1 : ℕ) : Polynomial BaseField) * b + (Polynomial.X - Polynomial.C z0) * b.derivative) := by
        rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
          Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one,
          Nat.add_sub_cancel, Polynomial.C_eq_natCast]; ring
      rw [Function.iterate_succ_apply, hder, ihr]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero, Nat.factorial_succ, Nat.cast_mul]; ring
  have haux : ∀ k ≤ m + 1, (Polynomial.X - Polynomial.C z0) ^ k ∣ Pz := fun k => by
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk; obtain ⟨q, hq⟩ := ih (by omega)
      have hk0 := hvan k (by omega)
      rw [hq, hderiv_k k q] at hk0
      have hfac : (k.factorial : BaseField) ≠ 0 := fun hf => by
        have := (Bezoutian3Cap7000.prime_p7000.dvd_factorial).mp ((CharP.cast_eq_zero_iff BaseField p7000 _).mp hf); omega
      obtain ⟨q', hq'⟩ := Polynomial.dvd_iff_isRoot.mpr ((mul_eq_zero.mp hk0).resolve_left hfac)
      exact ⟨q', by rw [hq, hq', pow_succ]; ring⟩
  exact haux (m + 1) le_rfl

private lemma toZ5_ne_zero_of_zOnly {F0 : Poly5s} (hF0_ne : F0 ≠ 0)
    (hF0_deg : ∀ a ∈ F0.support, a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 0) : toZ5 F0 ≠ 0 := by
  obtain ⟨a, ha⟩ := MvPolynomial.support_nonempty.mpr hF0_ne
  obtain ⟨ha0, ha1, ha2, ha3⟩ := hF0_deg a ha
  intro htz
  have hc := congrArg (fun q : Polynomial BaseField => q.coeff (a 4)) htz
  rw [Polynomial.coeff_zero, F0.as_sum, map_sum, ← Polynomial.lcoeff_apply, map_sum,
    Finset.sum_eq_single a] at hc
  · rw [Polynomial.lcoeff_apply, toZ5_monomial_of_zOnly ha0 ha1 ha2 ha3, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl] at hc
    exact MvPolynomial.mem_support_iff.mp ha hc
  · intro b hb hba
    obtain ⟨hb0, hb1, hb2, hb3⟩ := hF0_deg b hb
    rw [Polynomial.lcoeff_apply, toZ5_monomial_of_zOnly hb0 hb1 hb2 hb3, Polynomial.coeff_C_mul_X_pow, ite_eq_right]
    intro heq; apply hba; ext i; fin_cases i <;> simp [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3, heq]
  · exact fun hnot => absurd ha hnot

private lemma toZ5_natDegree_le_of_zOnly {F0 : Poly5s} {D : ℕ}
    (hF0_deg : ∀ a ∈ F0.support, a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 0 ∧ a 4 ≤ D) :
    (toZ5 F0).natDegree ≤ D := by
  rw [Polynomial.natDegree_le_iff_degree_le, F0.as_sum, map_sum]
  refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun a ha => ?_)
  obtain ⟨h0, h1, h2, h3, h4⟩ := hF0_deg a ha
  rw [toZ5_monomial_of_zOnly h0 h1 h2 h3]
  exact (Polynomial.degree_C_mul_X_pow_le _ _).trans (WithBot.coe_le_coe.mpr h4)

private lemma zOnly_of_hasCap5_zero {F0 : Poly5s} {D : ℕ} (hF0_cap : HasCap5 F0 (zeroCap5, D)) :
    ∀ a ∈ F0.support, a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 0 ∧ a 4 ≤ D := fun a ha => by
  have h := hF0_cap a ha
  simp only [Support5Cap, zeroCap5, Set.mem_ofPred_eq] at h; omega

/-- **Small-Cap Exit 1 (`d_p = 0`):** A nonzero `Q_mov ∈ dense6 M F A (zeroCap5, A0) A1 e m`
(`A0 < p7000, m < p7000`) satisfies `(m + 1) * A.card ≤ A0 + A1 * p7000`. -/
theorem qmov_deg0_bound_7065 {h_fam A_fam : ℕ} {u del} (M : P1.ModelAt h_fam u del) {Γ : Finset K}
    (F : P1.FamilyAt A_fam M Γ) {A : Finset K} {A0 A1 e m : ℕ} {Q_mov : Poly6}
    (hQ0 : Q_mov ≠ 0) (hA0 : A0 < p7000) (hm : m < p7000)
    (hQd : Q_mov ∈ dense6 M F A (zeroCap5, A0) A1 e m) :
    (m + 1) * A.card ≤ A0 + A1 * p7000 := by
  have hF0_deg := zOnly_of_hasCap5_zero (hasCap5_specFrob6 hQd.1.1 hQd.1.2)
  have hPz_ne : toZ5 (specFrob6 Q_mov) ≠ 0 :=
    toZ5_ne_zero_of_zOnly (specFrob6_ne_zero_of_A0_lt hQ0 hA0 hQd.1) fun a ha => by
      obtain ⟨h0, h1, h2, h3, _⟩ := hF0_deg a ha; exact ⟨h0, h1, h2, h3⟩
  have hPz_deg : (toZ5 (specFrob6 Q_mov)).natDegree ≤ A0 + A1 * p7000 :=
    toZ5_natDegree_le_of_zOnly hF0_deg
  have hiter_deriv : ∀ j : ℕ, toZ5 (specFrob6 ((pack6 BaseField).symm ((MvPolynomial.pderiv 4)^[j] (pack6 BaseField Q_mov)))) =
      Polynomial.derivative^[j] (toZ5 (specFrob6 Q_mov)) := fun j => by
    induction j with
    | zero => rw [Function.iterate_zero_apply, Function.iterate_zero_apply, AlgEquiv.symm_apply_apply]
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, ← toZ5_deriv_spec6,
        (pack6 BaseField).apply_symm_apply]
  have hz_inj : Set.InjOn (fun γ => jetPoint5 M F γ 4) (A : Set K) := fun γ1 _ γ2 _ heq => by
    change algebraMap (Polynomial L) BaseField (Polynomial.C (algebraMap K L (M.label γ1))) =
      algebraMap (Polynomial L) BaseField (Polynomial.C (algebraMap K L (M.label γ2))) at heq
    have h1 := (algebraMap K L).injective (Polynomial.C_injective (IsFractionRing.injective (Polynomial L) BaseField heq))
    change γ1 - M.shift = γ2 - M.shift at h1
    exact sub_left_inj.mp h1
  have hrep_all : ∀ j : ℕ, iterateD6 (List.replicate j (4 : Fin 6)) (pack6 BaseField Q_mov) =
      (MvPolynomial.pderiv (4 : Fin 6))^[j] (pack6 BaseField Q_mov) := fun j => by
    induction j with | zero => rfl | succ k ih => rw [List.replicate_succ, iterateD6, ih, Function.iterate_succ_apply']
  have hwt_all : ∀ j : ℕ, wordWt6 e (List.replicate j (4 : Fin 6)) = j := fun j => by
    induction j with | zero => simp [wordWt6] | succ k _ => simp [wordWt6, stepWt6]
  have hsz_all : ∀ j : ℕ, Size6 ((pack6 BaseField).symm ((MvPolynomial.pderiv (4 : Fin 6))^[j] (pack6 BaseField Q_mov))) (zeroCap5, A0) A1 := fun j => by
    induction j with
    | zero => simpa using hQd.1
    | succ r ihr =>
      rw [Function.iterate_succ_apply']
      have h1 := pderiv_size6_z ihr; rw [AlgEquiv.apply_symm_apply] at h1
      exact size6_mono (c1 := (zeroCap5, A0 - 1)) (c2 := (zeroCap5, A0))
        ⟨⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, Nat.sub_le A0 1⟩ le_rfl h1
  have hvan_all : ∀ γ ∈ A, ∀ j ≤ m, (Polynomial.derivative^[j] (toZ5 (specFrob6 Q_mov))).eval (jetPoint5 M F γ 4) = 0 := fun γ hγ j hj => by
    rw [← hiter_deriv j]
    have hmem := hQd.2 γ hγ (List.replicate j (4 : Fin 6)) (by rw [hwt_all]; exact hj)
    rw [hrep_all] at hmem
    have hmem' : (pack6 BaseField).symm ((MvPolynomial.pderiv (4 : Fin 6))^[j] (pack6 BaseField Q_mov)) ∈ mark6 M F γ :=
      mem_pack6_symm.mpr hmem
    rw [mark6_eq_locus6, mem_locus6_parameter5] at hmem'
    have hev0 : MvPolynomial.aeval (jetPoint5 M F γ) (specFrob6 ((pack6 BaseField).symm ((MvPolynomial.pderiv (4 : Fin 6))^[j] (pack6 BaseField Q_mov)))) = 0 :=
      RingHom.mem_ker.mp hmem'
    have hcap_j := zOnly_of_hasCap5_zero (hasCap5_specFrob6 (hsz_all j).1 (hsz_all j).2)
    have heq_ev : (toZ5 (specFrob6 ((pack6 BaseField).symm ((MvPolynomial.pderiv (4 : Fin 6))^[j] (pack6 BaseField Q_mov))))).eval (jetPoint5 M F γ 4) =
        MvPolynomial.aeval (jetPoint5 M F γ) (specFrob6 ((pack6 BaseField).symm ((MvPolynomial.pderiv (4 : Fin 6))^[j] (pack6 BaseField Q_mov)))) := by
      set gj := specFrob6 ((pack6 BaseField).symm ((MvPolynomial.pderiv (4 : Fin 6))^[j] (pack6 BaseField Q_mov)))
      conv_lhs => rw [gj.as_sum, map_sum, ← Polynomial.coe_evalRingHom, map_sum]
      conv_rhs => rw [gj.as_sum, map_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      obtain ⟨h0, h1, h2, h3, _⟩ := hcap_j a ha
      rw [Polynomial.coe_evalRingHom, toZ5_monomial_of_zOnly h0 h1 h2 h3,
        MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_five]
      simp [h0, h1, h2, h3]
    rw [heq_ev, hev0]
  have hprod_dvd : (∏ γ ∈ A, (Polynomial.X - Polynomial.C (jetPoint5 M F γ 4)) ^ (m + 1)) ∣ toZ5 (specFrob6 Q_mov) :=
    Finset.prod_dvd_of_coprime (fun γ1 h1 γ2 h2 hne => IsCoprime.pow (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun h => hne (hz_inj h1 h2 h)))))
      (fun γ hγ => poly_dvd_pow_of_deriv_eval _ _ hm (hvan_all γ hγ))
  have hdeg_prod : (∏ γ ∈ A, (Polynomial.X - Polynomial.C (jetPoint5 M F γ 4)) ^ (m + 1)).natDegree = (m + 1) * A.card := by
    rw [Polynomial.natDegree_prod _ _ (fun γ _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))]
    simp [mul_comm]
  rw [← hdeg_prod]; exact (Polynomial.natDegree_le_of_dvd hprod_dvd hPz_ne).trans hPz_deg

/-- **Small-Cap Exit 2 (`w_p = 0` Box Monotonicity):** Any `Q_mov ∈ dense6 M F A ((d_p, 0, 0, 0), A0) A1 e m`
with `d_p ≤ D`, `A0 ≤ a`, `A1 ≤ b` lifts directly into `dense6 M F A (box5 D w, a) b e m` for any `w`
(so `suite3_subT_range2_7065` closes `w_p = 0` automatically!). -/
lemma qmov_w0_dense6_mono {h_fam A_fam : ℕ} {u del} {M : P1.ModelAt h_fam u del} {Γ : Finset K}
    {F : P1.FamilyAt A_fam M Γ} {A : Finset K} {d_p D w A0 a A1 b e m : ℕ} {Q_mov : Poly6}
    (hd : d_p ≤ D) (ha : A0 ≤ a) (hb : A1 ≤ b)
    (hQd : Q_mov ∈ dense6 M F A ((d_p, 0, 0, 0), A0) A1 e m) :
    Q_mov ∈ dense6 M F A (box5 D w, a) b e m :=
  ⟨size6_mono ⟨⟨hd, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩, ha⟩ hb hQd.1, hQd.2⟩

/-- **`d6 = 5` `NoStaticFactor6` Power-Divisibility Wrapper (`dim5_awake_pow_bound6`):**
Any `d6 H = 5` prime trapping `R₀.floor i1` (`Q_mov ∈ R₀.floor 0`, `NoStaticFactor6 Q_mov`, `A0, A1 < p7000`)
is generated by an irreducible `q` with `q^(i1 + 1) ∣ pack6 Q_mov` and `awake6 (liftIdeal6 H)`. -/
lemma dense6Q_mono_q0 {h A_fam : ℕ} {u del} {M : P1.ModelAt h u del} {Γ : Finset K}
    {F : P1.FamilyAt A_fam M Γ} {A : Finset K} {C : Class5} {b e q1 q2 m : ℕ}
    (hq : q1 ≤ q2) {f : Poly6} (hf : f ∈ dense6Q M F A C b e q1 m) :
    f ∈ dense6Q M F A C b e q2 m := by
  refine ⟨hf.1, fun γ hγ w hw => hf.2 γ hγ w (le_trans ?_ hw)⟩
  have hwt : ∀ l : List (Fin 6), wordWt6Q e q1 l ≤ wordWt6Q e q2 l := fun l => by
    induction l with
    | nil => simp [wordWt6Q]
    | cons t l ih =>
      simp only [wordWt6Q, List.map_cons, List.sum_cons]
      have hs : stepWt6Q e q1 t ≤ stepWt6Q e q2 t := by unfold stepWt6Q; split_ifs <;> omega
      exact Nat.add_le_add hs ih
  exact hwt w

/-- **`d6 = 5` `NoStaticFactor6` Power-Divisibility Wrapper (`dim5_awake_pow_bound6`):**
Any `d6 H = 5` prime trapping `R₀.floor i1` (`Q_mov ∈ R₀.floor 0`, `NoStaticFactor6 Q_mov`, `A0, A1 < p7000`, `0 < q0`)
is generated by an irreducible `q` with `q^(i1 / q0 + 1) ∣ pack6 Q_mov` and `awake6 (liftIdeal6 H)`. -/
theorem dim5_awake_pow_bound6 {R₀ : Ramp6} {e q0 m i1 : ℕ} {C : Cap5} {A0 A1 : ℕ} {Q_mov : Poly6}
    {H : Ideal Poly6} (hH : H.IsPrime) (hdim : d6 H = 5)
    (hQ0 : Q_mov ≠ 0) (hnsf : NoStaticFactor6 Q_mov) (hsz : Size6 Q_mov (C, A0) A1)
    (hA0 : A0 < p7000) (hA1 : A1 < p7000) (hi1_le : i1 ≤ m) (hi1_lt : i1 / q0 + 1 ≤ p7000) (hq0 : 0 < q0)
    (hQ_mem : Q_mov ∈ R₀.floor 0) (hh : Deep6Q R₀ e q0 m) (hb : baseOf6 (R₀.floor i1 : Set Poly6) H) :
    awake6 (liftIdeal6 H) ∧
      ∃ q : Jets6, liftIdeal6 H = Ideal.span {q} ∧ q ^ (i1 / q0 + 1) ∣ pack6 BaseField Q_mov := by
  have hHP := liftIdeal6_isPrime hH
  have hQ_H : Q_mov ∈ H := hb Q_mov (R₀.rises (Nat.zero_le i1) hQ_mem)
  have haw := NoStaticFactor6.awake_of_dim5 hQ0 hnsf hsz hA0 hA1 hH hdim hQ_H
  obtain ⟨q, hq⟩ := height_generator6 hHP hdim
  have hdvd : q ^ (i1 / q0 + 1) ∣ pack6 BaseField Q_mov := by
    have hrep_t : ∀ (t : Fin 6) (k : ℕ), (MvPolynomial.pderiv t)^[k] (pack6 BaseField Q_mov) =
        iterateD6 (List.replicate k t) (pack6 BaseField Q_mov) := fun t k => by
      induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', List.replicate_succ, iterateD6, ih]
    have hgo : ∀ t : Fin 6, t = 4 ∨ t = 5 → movingAt6 (liftIdeal6 H) t → q ^ (i1 / q0 + 1) ∣ pack6 BaseField Q_mov := fun t ht hm => by
      refine hyper_pow6 hHP hq hm hi1_lt fun k hk => ?_
      rw [hrep_t t k]
      have hwt : wordWt6Q e q0 (List.replicate k t) = k * q0 := by
        rw [wordWt6Q_copies]; rcases ht with rfl | rfl <;> simp [stepWt6Q]
      have hkle : k * q0 ≤ i1 := (Nat.mul_le_mul_right q0 (Nat.le_of_lt_succ hk)).trans (Nat.div_mul_le_self i1 q0)
      exact hh hi1_le hb hQ_mem (List.replicate k t) (by rw [hwt]; omega)
    exact haw.elim (hgo 4 (Or.inl rfl)) (hgo 5 (Or.inr rfl))
  exact ⟨haw, q, hq, hdvd⟩

end SmallCapAndHyp6

/-! ### Section 3: Order-3 2-Branch Power-Ray Cutting Tower (`SuiteTower6`) -/

section SuiteTower6

/-! #### 3A. Polymorphic `Orders6`, `interchange6`, `March6.perm` & `March6.cost_invariant` -/

section Orders6Sec
open Koala6979 Koala6979.Solve15
open Koala6978.Jet4.AlgGeo (cycleLength cycleWeight cycleLength_step cycleLength_pos
  cycleLength_eq_zero_of_not_le cycleLength_self exists_prime_colon)

private lemma len_anti6 {R : Type*} [CommRing R] (M : Ideal R) [M.IsPrime] {A B : Ideal R}
    (h : A ≤ B) : cycleLength B M ≤ cycleLength A M := by
  exact Koala6979.Solve15.len_anti M h

private lemma stabilize6 {R : Type*} [CommRing R] [IsNoetherianRing R] (A : Ideal R) (x : R) :
    ∃ d : ℕ, ∀ n : ℕ, ∀ t, x ^ (n + d) * t ∈ A → x ^ d * t ∈ A := by
  let C : ℕ →o Submodule R R :=
    ⟨fun i => A.colon {x ^ i}, fun i j hij t ht => by
      simp only [Submodule.mem_colon_singleton, smul_eq_mul] at ht ⊢
      rw [show j = j - i + i by omega, pow_add]
      simpa only [mul_comm t, mul_assoc] using A.mul_mem_left (x ^ (j - i))
        (by simpa only [mul_comm t] using ht : x ^ i * t ∈ A)⟩
  obtain ⟨d, hd⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian R R) C
  refine ⟨d, fun n t ht => ?_⟩
  have he : C (n + d) ≤ C d := (hd (n + d) (Nat.le_add_left _ _)).ge
  have hh : t ∈ C (n + d) := Submodule.mem_colon_singleton.mpr (by rw [smul_eq_mul, mul_comm]; exact ht)
  rw [mul_comm]; exact Submodule.mem_colon_singleton.mp (he hh)

private lemma change_power6 {R : Type*} [CommRing R] [IsNoetherianRing R] {P : Ideal R} {y : R}
    (hp : P.IsPrime) (hy : y ∉ P) (x : R) :
    ∃ d : ℕ, ∀ n l : ℕ,
      (cut (cut P (y ^ (l + 1))) (x ^ (n + d))).colon {y} ≤ cut (cut P (y ^ l)) (x ^ n) := by
  obtain ⟨d, hd⟩ := stabilize6 (cut P y) x
  refine ⟨d, fun n l t ht => ?_⟩
  rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm t] at ht
  obtain ⟨u, hu, v, hv, e⟩ := Submodule.mem_sup.mp ht
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hv
  have drop : cut P (y ^ (l + 1)) ≤ cut P y := by rw [← pow_drop P y l]; exact le_sup_left
  have hq : x ^ d * q ∈ cut P y := hd n q (by
    rw [← add_sub_cancel_left u (x ^ (n + d) * q), e]
    exact (cut P y).sub_mem ((cut P y).mul_mem_right t (here _ _)) (drop hu))
  obtain ⟨a, ha, b, hb, eq⟩ := Submodule.mem_sup.mp hq
  obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp hb
  have hz : t - x ^ n * z ∈ cut P (y ^ l) := by
    rw [cut, ← (Part23.RegularMod.of_prime hp hy).pow_colon l, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm,
      show y * (t - x ^ n * z) = u + x ^ n * a by rw [mul_sub, ← e, pow_add, mul_assoc (x ^ n), ← eq]; ring]
    exact Ideal.add_mem _ hu (Ideal.mem_sup_left (P.mul_mem_left _ ha))
  exact Submodule.mem_sup.mpr ⟨_, hz, _, Ideal.mem_span_singleton.mpr ⟨z, rfl⟩, sub_add_cancel _ _⟩

private lemma pause_filtration6 {R : Type*} [CommRing R] [IsNoetherianRing R] (I : Ideal R) (y g : R) :
    ∃ d : ℕ, ∀ n, (cut I (y ^ (n + d))).colon {g} ≤ cut (I.colon {g}) (y ^ n) := by
  obtain ⟨d, hd⟩ := stabilize6 (cut I g) y
  refine ⟨d, fun n t ht => ?_⟩
  rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] at ht
  obtain ⟨u, hu, v, hv, he⟩ := Submodule.mem_sup.mp ht
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hv
  have hh : y ^ d * q ∈ cut I g := hd n q (by
    rw [← add_sub_cancel_left u (y ^ (n + d) * q), he]
    exact (cut I g).sub_mem ((cut I g).mul_mem_right t (here _ _)) (Ideal.mem_sup_left hu))
  obtain ⟨a, ha, b, hb, eq⟩ := Submodule.mem_sup.mp hh
  obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp hb
  have hz : t - y ^ n * z ∈ I.colon {g} := by
    rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm,
      show g * (t - y ^ n * z) = u + y ^ n * a by rw [mul_sub, ← he, pow_add, mul_assoc (y ^ n), ← eq]; ring]
    exact I.add_mem hu (I.mul_mem_left _ ha)
  exact Submodule.mem_sup.mpr ⟨_, hz, _, Ideal.mem_span_singleton.mpr ⟨z, rfl⟩, sub_add_cancel _ _⟩

private lemma power_anti6 {R : Type*} [CommRing R] (M : Ideal R) [M.IsPrime] (A : Ideal R) (y : R)
    {i j : ℕ} (h : i ≤ j) : cycleLength (cut A (y ^ i)) M ≤ cycleLength (cut A (y ^ j)) M :=
  len_anti6 M (sup_le_sup le_rfl (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ h)))

private lemma bill_power6 {k R : Type*} [Field k] [CommRing R] [Algebra k R] [IsNoetherianRing R]
    {P M : Ideal R} [M.IsPrime] {y : R} (V : Part23.Slices k R) (hp : P.IsPrime) (hn : y ∉ P)
    (hs : (cut P y).IsMinimalPrime M) (n : ℕ) :
    (↑(n * cycleWeight (cut P y) M) : ℕ∞) ≤ cycleLength (cut P (y ^ n)) M := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [cycleLength_step _ M y, (Part23.RegularMod.of_prime hp hn).pow_colon,
      show _ ⊔ Ideal.span {y} = _ from pow_drop P y n, Nat.succ_mul, Nat.cast_add]
    exact add_le_add ih (wt_eq V hs).le

private lemma lower_filtration6 {k R : Type*} [Field k] [CommRing R] [Algebra k R] [IsNoetherianRing R]
    (V : Part23.Slices k R) (M : Ideal R) [M.IsPrime] (J : Ideal R) (y : R)
    (off : ∀ A ∈ branches J M, y ∉ A) (sect : ∀ A ∈ branches J M, (cut A y).IsMinimalPrime M) :
    ∃ c : ℕ, ∀ n : ℕ,
      (↑(n * (∑ A ∈ branches J M, cycleWeight J A * cycleWeight (cut A y) M)) : ℕ∞) ≤
        cycleLength (cut J (y ^ (n + c))) M := by
  let T := branches J M
  let mF : Ideal R → ℕ := fun Q => cycleWeight (cut Q y) M
  let bill : Ideal R → ℕ := fun D => ∑ Q ∈ T, cycleWeight D Q * mF Q
  have hT (Q : Ideal R) (hQ : Q ∈ T) : J.IsMinimalPrime Q := (branch_mem.mp hQ).1
  suffices aux : ∀ I : Ideal R, J ≤ I → ∃ c : ℕ, ∀ n : ℕ, (↑(n * bill I) : ℕ∞) ≤ cycleLength (cut I (y ^ (n + c))) M from
    aux J le_rfl
  intro I
  induction I using WellFounded.induction (wellFounded_gt (α := Ideal R)) with
  | h I ih =>
    intro hji
    by_cases ht : I = ⊤
    · subst I; refine ⟨0, fun n => ?_⟩
      have h1 : bill ⊤ = 0 := sum_eq_zero fun A hA => by
        have h := hT A hA; let _ := h.isPrime
        have he : cycleLength ⊤ A = 0 := cycleLength_eq_zero_of_not_le fun e => h.isPrime.ne_top (top_unique e)
        simp [cycleWeight, dite_eq_left h.isPrime, he]
      simp [h1]
    obtain ⟨g, hg, hp⟩ := exists_prime_colon I ht
    let A := I.colon {g}; let B := cut I g
    have hia : I ≤ A := Ideal.le_colon
    have hib : I < B := lt_of_le_not_ge le_sup_left fun h => hg (h (here _ _))
    obtain ⟨c, hc⟩ := ih B hib (hji.trans hib.le)
    have fin (Q) (h : J.IsMinimalPrime Q) : @cycleLength R _ B Q h.isPrime ≠ ⊤ := by
      let _ := h.isPrime
      have hfin := (Part23.prime_filtration V J ∅ (by simp)).1 Q h
      exact ((len_anti6 Q (hji.trans hib.le)).trans_lt (lt_top_iff_ne_top.mpr hfin)).ne
    have wt (Q) (hQ : Q ∈ T) : cycleWeight I Q = cycleWeight B Q + (if Q = A then 1 else 0) := by
      have h := hT Q hQ; let _ := h.isPrime
      have term : cycleLength A Q = if Q = A then 1 else 0 := by
        split_ifs with e
        · subst Q; exact cycleLength_self A
        · exact cycleLength_eq_zero_of_not_le fun h' => e (le_antisymm (h.2 ⟨hp, hji.trans hia⟩ h') h')
      have hf : cycleLength A Q ≠ ⊤ := by rw [term]; split <;> simp
      simp only [cycleWeight, dite_eq_left h.isPrime]
      rw [cycleLength_step I Q g, ENat.toNat_add hf (fin Q h)]
      change (cycleLength A Q).toNat + (cycleLength B Q).toNat = _
      rw [term]; split_ifs <;> simp [add_comm]
    have cost : bill I = bill B + (if A ∈ T then mF A else 0) := by
      unfold bill; rw [← Finset.sum_ite_eq' T A mF, ← sum_add_distrib]
      refine sum_congr rfl fun Q hQ => by rw [wt Q hQ, add_mul, ite_mul, one_mul, zero_mul]
    obtain ⟨d, hd⟩ := pause_filtration6 I y g
    refine ⟨c + d, fun n => ?_⟩
    have htA : (↑(n * (if A ∈ T then mF A else 0)) : ℕ∞) ≤ cycleLength (cut A (y ^ (n + c))) M := by
      by_cases ha : A ∈ T
      · rw [ite_eq_left ha]; exact (bill_power6 V hp (off _ ha) (sect _ ha) n).trans (power_anti6 M A y (Nat.le_add_right ..))
      · simp [ha]
    have eq : cut (cut I (y ^ (n + (c + d)))) g = cut B (y ^ (n + (c + d))) := sup_right_comm _ _ _
    rw [cycleLength_step _ M g, show _ ⊔ Ideal.span {g} = _ from eq, cost, Nat.mul_add, Nat.cast_add, add_comm, ← Nat.add_assoc]
    exact add_le_add (htA.trans (len_anti6 M (hd (n + c)))) ((hc n).trans (power_anti6 M B y (by omega)))

private lemma scale_cross6 {R : Type*} [CommRing R] [IsNoetherianRing R]
    {P M : Ideal R} [M.IsPrime] {x y : R} {r : ℕ} (hp : P.IsPrime) (hy : y ∉ P)
    (low : ∃ d : ℕ, ∀ n : ℕ, (↑(n * r) : ℕ∞) ≤ cycleLength (cut (cut P y) (x ^ (n + d))) M) (n : ℕ) :
    (↑(n * r) : ℕ∞) ≤ cycleLength (cut (cut P x) (y ^ n)) M := by
  obtain ⟨b, hb⟩ := low
  have growth (l : ℕ) : ∃ c : ℕ, ∀ N : ℕ, (↑(N * (l * r)) : ℕ∞) ≤ cycleLength (cut (cut P (y ^ l)) (x ^ (N + c))) M := by
    induction l with
    | zero => exact ⟨0, fun _ => by simp⟩
    | succ l ih =>
      obtain ⟨d, hd⟩ := change_power6 hp hy x
      obtain ⟨c, hc⟩ := ih
      let B := c + b
      refine ⟨B + d, fun N => ?_⟩
      have inc : cut (cut (cut P (y ^ (l + 1))) (x ^ (N + B + d))) y ≤ cut (cut P y) (x ^ (N + b)) := by
        rw [show cut (cut (cut P (y ^ (l + 1))) (x ^ (N + B + d))) y =
              cut (cut (cut P (y ^ (l + 1))) y) (x ^ (N + B + d)) from sup_right_comm _ _ _, pow_drop]
        exact sup_le_sup le_rfl (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ (by unfold B; omega)))
      rw [← Nat.add_assoc, cycleLength_step _ M y, Nat.succ_mul l, Nat.mul_add, Nat.cast_add]
      exact add_le_add (((hc N).trans (power_anti6 M _ x (by unfold B; omega))).trans (len_anti6 M (hd (N + B) l)))
        ((hb N).trans (len_anti6 M inc))
  obtain ⟨c, hc⟩ := growth n
  let L := cycleLength (cut (cut P x) (y ^ n)) M
  change (↑(n * r) : ℕ∞) ≤ L
  by_cases ht : L = ⊤
  · rw [ht]; exact le_top
  have ee : (L.toNat : ℕ∞) = L := ENat.natCast_toNat ht
  have bound (N : ℕ) : N * (n * r) ≤ (N + c) * L.toNat := by
    apply ENat.natCast_le_natCast.mp
    rw [Nat.cast_mul (N + c), ee]
    have eq : cut (cut P x) (y ^ n) = cut (cut P (y ^ n)) x := sup_right_comm _ _ _
    unfold L; rw [eq]; exact (hc N).trans (len_power M _ x (N + c))
  rw [← ee]; apply ENat.natCast_le_natCast.mpr; by_contra! h
  let N := c * L.toNat + 1
  have e := (Nat.mul_le_mul_left N (show L.toNat + 1 ≤ n * r from h)).trans (bound N)
  rw [Nat.mul_add, Nat.mul_one, Nat.add_mul N c] at e; unfold N at e; omega

lemma ofList_perm6 {l₁ l₂ : List Poly6} (hp : l₁.Perm l₂) : Ideal.ofList l₁ = Ideal.ofList l₂ := by
  induction hp with
  | nil => rfl
  | cons a _ ih => rw [Ideal.ofList_cons, Ideal.ofList_cons, ih]
  | swap a b l => simp only [Ideal.ofList_cons]; exact sup_left_comm _ _ _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

lemma march6_perm {V P : Ideal Poly6} {l₁ l₂ : List Poly6} (h : March6 V P l₁) (hp : l₁.Perm l₂) :
    March6 V P l₂ := by
  refine ⟨h.start, h.stop, h.low, ?_, ?_, ?_⟩
  · rw [← ofList_perm6 hp]; exact h.through
  · rw [← hp.length_eq]; exact h.rank
  · rw [← ofList_perm6 hp]; exact h.final

lemma interchange6 {V P : Ideal Poly6} {a b : Poly6} (h : March6 V P [a, b]) :
    cost6 V P [a, b] = cost6 V P [b, a] := by
  have hb : March6 V P [b, a] := march6_perm h (List.Perm.swap b a [])
  have hcost_pair : ∀ (x y : Poly6) (hm : March6 V P [x, y]),
      cost6 V P [x, y] = ∑ W ∈ branches (cut V x) P, cycleWeight (cut V x) W * cycleWeight (cut W y) P := fun x y hm => by
    have := hm.stop
    simp only [cost6]; refine Finset.sum_congr rfl fun W hW => ?_
    congr 1
    have hs := (hm.down hW).single
    have hbr : branches (cut W y) P = {P} := by
      ext Q; rw [branch_mem, Finset.mem_singleton]
      exact ⟨fun ⟨hQ, hQP⟩ => le_antisymm hQP (hs.2 ⟨hQ.isPrime, hQ.le⟩ hQP),
        fun hQ => by subst hQ; exact ⟨hs, le_rfl⟩⟩
    rw [hbr, Finset.sum_singleton]; simp
  have hle : ∀ (x y : Poly6) (hxy : March6 V P [x, y]) (hyx : March6 V P [y, x]),
      cost6 V P [x, y] ≤ cost6 V P [y, x] := fun x y hxy hyx => by
    have := hxy.stop
    rw [hcost_pair x y hxy, hcost_pair y x hyx]
    have hcap : CapAt6 (cut V y) P (d6 P + 1) := by simpa using hyx.reduce
    obtain ⟨c, hc⟩ := local_upper zeroSpace6 P (cut V y) x (hcap.pure hxy.stop rfl)
      (fun W hW => (hyx.down hW).single)
    have hl : (c + 1) * (∑ W ∈ branches (cut V x) P, cycleWeight (cut V x) W * cycleWeight (cut W y) P) ≤
        c + (c + 1) * (∑ W ∈ branches (cut V y) P, cycleWeight (cut V y) W * cycleWeight (cut W x) P) := by
      apply ENat.natCast_le_natCast.mp
      exact (scale_cross6 hxy.start hxy.off (lower_filtration6 zeroSpace6 P (cut V x) y
        (fun W hW => (hxy.down hW).off) (fun W hW => (hxy.down hW).single)) (c + 1)).trans (hc (c + 1))
    by_contra! hlt
    have h1 := (Nat.mul_le_mul_left (c + 1) (Nat.succ_le_of_lt hlt)).trans hl
    rw [Nat.mul_succ] at h1; omega
  exact le_antisymm (hle a b h hb) (hle b a hb h)

lemma march6_cost_invariant {V P : Ideal Poly6} {l₁ l₂ : List Poly6}
    (h : March6 V P l₁) (hp : l₁.Perm l₂) : cost6 V P l₁ = cost6 V P l₂ := by
  induction hp generalizing V with
  | nil => rfl
  | cons a _ ih =>
    simp only [cost6]
    exact Finset.sum_congr rfl fun W hW => by rw [ih (h.down hW)]
  | swap b a l =>
    have hstep : ∀ (x y : Poly6) (hm : March6 V P (x :: y :: l)),
        cost6 V P (x :: y :: l) = ∑ U ∈ branches (V ⊔ Ideal.ofList [x, y]) P, cost6 V U [x, y] * cost6 U P l := by
      intro x y hm
      have := hm.stop
      have hsub : ∀ W ∈ branches (cut V x) P, branches (cut W y) P ⊆ branches (V ⊔ Ideal.ofList [x, y]) P := fun W hW U hU => by
        obtain ⟨hWmin, _⟩ := branch_mem.mp hW; obtain ⟨hUmin, hUP⟩ := branch_mem.mp hU
        have hU_dim : d6 U = d6 P + l.length := ((hm.down hW).down hU).rank
        rw [branch_mem]; refine ⟨⟨⟨hUmin.isPrime, ?_⟩, fun Q hQ hQU => ?_⟩, hUP⟩
        · rw [Ideal.ofList_cons, Ideal.ofList_singleton, ← sup_assoc]
          exact (sup_le_sup_right hWmin.le _).trans hUmin.le
        · have hQ_le : d6 Q ≤ d6 P + l.length := by
            have hth := hm.through; rw [Ideal.ofList_cons, Ideal.ofList_cons] at hth
            have hcap2 : CapAt6 (V ⊔ Ideal.ofList [x, y]) P (d6 P + l.length) :=
              cap_unwind6 (I := V ⊔ Ideal.ofList [x, y]) (l := l) (by
                have h1 : V ⊔ Ideal.ofList [x, y] ⊔ Ideal.ofList l = V ⊔ Ideal.ofList (x :: y :: l) := by
                  simp only [Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq]; ac_rfl
                rw [h1]; exact hm.final) hm.stop (le_sup_right.trans (le_sup_right.trans hth))
            exact hcap2 Q hQ.1 hQ.2 (hQU.trans hUP)
          by_contra hnot; have := strict_dim6 hQ.1 hUmin.isPrime (lt_of_le_not_ge hQU hnot); omega
      simp only [cost6]
      have h1 : ∀ W ∈ branches (cut V x) P,
          cycleWeight (cut V x) W * (∑ U ∈ branches (cut W y) P, cycleWeight (cut W y) U * cost6 U P l) =
          ∑ U ∈ branches (V ⊔ Ideal.ofList [x, y]) P, if U ∈ branches (cut W y) P then
            cycleWeight (cut V x) W * cycleWeight (cut W y) U * cost6 U P l else 0 := fun W hW => by
        rw [Finset.mul_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hsub W hW)]
        exact Finset.sum_congr rfl fun U _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun U hU => ?_
      rw [← Finset.sum_filter, ← Finset.sum_mul]; congr 1
      obtain ⟨hUmin, hUP⟩ := branch_mem.mp hU; have := hUmin.isPrime
      have hfil : (branches (cut V x) P).filter (fun W => U ∈ branches (cut W y) P) = branches (cut V x) U := by
        ext W; rw [Finset.mem_filter, branch_mem, branch_mem, branch_mem]
        constructor
        · rintro ⟨⟨hWmin, _⟩, hUminW, _⟩; exact ⟨hWmin, le_sup_left.trans hUminW.le⟩
        · rintro ⟨hWmin, hWU⟩
          refine ⟨⟨hWmin, hWU.trans hUP⟩, ⟨⟨hUmin.isPrime, sup_le hWU ?_⟩, fun Q hQ hQU => ?_⟩, hUP⟩
          · have := hUmin.le; rw [Ideal.ofList_cons, Ideal.ofList_singleton, ← sup_assoc] at this
            exact le_sup_right.trans this
          · apply hUmin.2 ⟨hQ.1, ?_⟩ hQU
            rw [Ideal.ofList_cons, Ideal.ofList_singleton, ← sup_assoc]
            exact sup_le (hWmin.le.trans (le_sup_left.trans hQ.2)) (le_sup_right.trans hQ.2)
      rw [hfil]
      refine Finset.sum_congr rfl fun W hW => ?_
      have hW_mem : W ∈ (branches (cut V x) P).filter (fun W => U ∈ branches (cut W y) P) := hfil.symm ▸ hW
      have hU_mem : U ∈ branches (cut W y) P := (Finset.mem_filter.mp hW_mem).2
      have hUminW := (branch_mem.mp hU_mem).1
      have hbrU : branches (cut W y) U = {U} := by
        ext Q; rw [branch_mem, Finset.mem_singleton]
        exact ⟨fun ⟨hQ, hQU⟩ => le_antisymm hQU (hUminW.2 ⟨hQ.isPrime, hQ.le⟩ hQU),
          fun hQ => by subst hQ; exact ⟨hUminW, le_rfl⟩⟩
      simp [hbrU]
    rw [hstep a b h, hstep b a (march6_perm h (List.Perm.swap b a l))]
    have hIeq : V ⊔ Ideal.ofList [a, b] = V ⊔ Ideal.ofList [b, a] := by
      rw [ofList_perm6 (List.Perm.swap b a [])]
    rw [hIeq]
    have := h.stop
    refine Finset.sum_congr rfl fun U hU => ?_
    congr 1
    have hUmin := (branch_mem.mp hU).1
    have hUP := (branch_mem.mp hU).2
    have hU_dim : d6 U = d6 P + l.length := by
      have hba := march6_perm h (List.Perm.swap b a l)
      have hth := hba.through; rw [Ideal.ofList_cons, Ideal.ofList_cons] at hth
      have hcap2 : CapAt6 (V ⊔ Ideal.ofList [b, a]) P (d6 P + l.length) :=
        cap_unwind6 (I := V ⊔ Ideal.ofList [b, a]) (l := l) (by
          have h1 : V ⊔ Ideal.ofList [b, a] ⊔ Ideal.ofList l = V ⊔ Ideal.ofList (b :: a :: l) := by
            simp only [Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq]; ac_rfl
          rw [h1]; exact hba.final) hba.stop (le_sup_right.trans (le_sup_right.trans hth))
      exact cap_dim6 hcap2 (fun Q hQ => under_branch6 h.start (by have := h.rank; simp at this; omega) hQ) hUmin hUP
    have hMab : March6 V U [a, b] := by
      refine ⟨h.start, hUmin.isPrime, le_sup_left.trans hUmin.le, ?_, ?_, fun J hJ hle hJU => ?_⟩
      · rw [ofList_perm6 (List.Perm.swap b a [])]; exact le_sup_right.trans hUmin.le
      · have := h.rank; simp at this ⊢; omega
      · rw [le_antisymm hJU (hUmin.2 ⟨hJ, by rwa [← hIeq]⟩ hJU)]
    exact interchange6 hMab
  | trans hp1 hp2 ih1 ih2 => exact (ih1 h).trans (ih2 (march6_perm h hp1))

end Orders6Sec

/-! #### 3B. `Slab6`, `frame6`, `i6Z`, `Deep6Q.fee4_plain`, `ray_collapse6`, `fiber_charge2` -/

section RayCollapse6Sec
open Koala6979 Koala6979.Solve15
open Koala7054.Rect (ray ray_generic ray_out)

/-- Compact 4-parameter slab `(d, w, a, b)` for `Poly6` (`box5 d w`, `deg_z ≤ a`, `deg_v ≤ b`). -/
structure Slab6 where
  d : ℕ
  w : ℕ
  a : ℕ
  b : ℕ
  hw : w ≤ d
deriving DecidableEq

def mkSlab (d w a b : ℕ) : Slab6 := ⟨max d w, w, a, b, le_max_right d w⟩

def Slab6.cls (s : Slab6) : Class5 := (box5 s.d s.w, s.a)

def slabRAY4 : Slab6 := ⟨3, 3, 0, 0, le_rfl⟩
def slabUNIT : Slab6 := ⟨3, 3, 1, 1, le_rfl⟩
def slabZ1 : Slab6 := ⟨0, 0, 1, 0, le_rfl⟩
def slabV1 : Slab6 := ⟨0, 0, 0, 1, le_rfl⟩
def slabGRAPH : Slab6 := ⟨0, 0, p7000, 1, le_rfl⟩

def i5Z (s : Fin 5 → Slab6) : ℤ :=
  ((s 0).a : ℤ) * MV4Z (s 1).cls.1 (s 2).cls.1 (s 3).cls.1 (s 4).cls.1 +
  ((s 1).a : ℤ) * MV4Z (s 0).cls.1 (s 2).cls.1 (s 3).cls.1 (s 4).cls.1 +
  ((s 2).a : ℤ) * MV4Z (s 0).cls.1 (s 1).cls.1 (s 3).cls.1 (s 4).cls.1 +
  ((s 3).a : ℤ) * MV4Z (s 0).cls.1 (s 1).cls.1 (s 2).cls.1 (s 4).cls.1 +
  ((s 4).a : ℤ) * MV4Z (s 0).cls.1 (s 1).cls.1 (s 2).cls.1 (s 3).cls.1

def i6ZTuple (s : Fin 6 → Slab6) : ℤ :=
  ∑ i : Fin 6, ((s i).b : ℤ) * i5Z (fun j : Fin 5 => s (i.succAbove j))

lemma I6_eq_i6ZTuple (s : Fin 6 → Slab6) :
    I6 (fun i => (s i).cls) (fun i => (s i).b) = (i6ZTuple s : ℚ) / 36 := by
  unfold I6 i6ZTuple I5Tuple I5 i5Z MV4 Slab6.cls
  push_cast
  simp only [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

def frame6 (s : Fin 6 → Slab6)
    (hc : ∀ v : Fin 6, ∃ i, Finsupp.single v 1 ∈ layers6 (fun k => (s k).cls) (fun k => (s k).b) i) :
    Bounds6 where
  c := fun i => (s i).cls
  b := fun i => (s i).b
  valid := fun i => chamber5_box5 (s i).hw
  coords := hc

lemma area6_frame6 (s : Fin 6 → Slab6) (hc) :
    area6 (frame6 s hc) = (i6ZTuple s : ℚ) / 36 :=
  I6_eq_i6ZTuple s

lemma single_mem_layers6_spatial {s : Fin 6 → Slab6} {i : Fin 6}
    (hd : 3 ≤ (s i).d) (hw : 3 ≤ (s i).w) {v : Fin 6} (hv : v.val < 4) :
    Finsupp.single v 1 ∈ layers6 (fun k => (s k).cls) (fun k => (s k).b) i := by
  refine ⟨Finsupp.single v 1, ?_, 0, zero_mem_nsmul_lastSlotSet6 _, add_zero _⟩
  refine ⟨Finsupp.single ⟨v.val, by omega⟩ 1, ?_, by ext k; fin_cases v <;> fin_cases k <;> simp [emb56Exp] at hv ⊢⟩
  simp only [Slab6.cls, scaleClass5, scaleCap5, box5, Support5BJ, Set.mem_ofPred_eq]
  fin_cases v <;> simp at hv ⊢ <;> omega

lemma single_mem_layers6_z {s : Fin 6 → Slab6} {i : Fin 6} (ha : 1 ≤ (s i).a) :
    Finsupp.single (4 : Fin 6) 1 ∈ layers6 (fun k => (s k).cls) (fun k => (s k).b) i := by
  refine ⟨Finsupp.single (4 : Fin 6) 1, ?_, 0, zero_mem_nsmul_lastSlotSet6 _, add_zero _⟩
  refine ⟨Finsupp.single (4 : Fin 5) 1, ?_, by ext k; fin_cases k <;> simp [emb56Exp]⟩
  simp only [Slab6.cls, scaleClass5, scaleCap5, box5, Support5BJ, Set.mem_ofPred_eq]
  simp; omega

lemma single_mem_layers6_v {s : Fin 6 → Slab6} {i : Fin 6} (hb : 1 ≤ (s i).b) :
    Finsupp.single (5 : Fin 6) 1 ∈ layers6 (fun k => (s k).cls) (fun k => (s k).b) i :=
  ⟨0, zero_mem_Support5BJ6 _, Finsupp.single (5 : Fin 6) 1,
    (mem_nsmul_lastSlotSet6_iff (6 * (s i).b) _).mpr ⟨1, by omega, rfl⟩, zero_add _⟩

lemma coords_of_slot0 {s : Fin 6 → Slab6} (hd : 3 ≤ (s 0).d) (hw : 3 ≤ (s 0).w)
    (ha : 1 ≤ (s 0).a) (hb : 1 ≤ (s 0).b) :
    ∀ v : Fin 6, ∃ i, Finsupp.single v 1 ∈ layers6 (fun k => (s k).cls) (fun k => (s k).b) i := fun v => by
  fin_cases v
  · exact ⟨0, single_mem_layers6_spatial hd hw (by decide)⟩
  · exact ⟨0, single_mem_layers6_spatial hd hw (by decide)⟩
  · exact ⟨0, single_mem_layers6_spatial hd hw (by decide)⟩
  · exact ⟨0, single_mem_layers6_spatial hd hw (by decide)⟩
  · exact ⟨0, single_mem_layers6_z ha⟩
  · exact ⟨0, single_mem_layers6_v hb⟩

/-- Any `dim 2` prime `W` (no `awake6` needed): 4-cut multiplicity fee (`e^4`). -/
theorem Deep6Q.fee4_plain {R₀ R₁ : Ramp6} {e q0 m m1 n n1 k0 k1 k2 k3 w : ℕ} {W : Ideal Poly6}
    {f0 f1 f2 f3 : Poly6} (hp : W.IsPrime) (he : 0 < e) (hd : d6 W ≤ 2)
    (hh0 : Deep6Q R₀ e q0 m) (hs0 : Strong6Q R₀ e m) (hn0 : n ≤ m) (hb0 : baseOf6 (R₀.floor n : Set Poly6) W)
    (hh1 : Deep6Q R₁ e q0 m1) (hs1 : Strong6Q R₁ e m1) (hn1 : n1 ≤ m1) (hb1 : baseOf6 (R₁.floor n1 : Set Poly6) W)
    (hf0 : f0 ∈ R₀.floor k0) (hf1 : f1 ∈ R₀.floor k1) (hf2 : f2 ∈ R₀.floor k2) (hf3 : f3 ∈ R₁.floor k3)
    (hk0 : k0 ≤ n) (hk1 : k1 ≤ n) (hk2 : k2 ≤ n) (hk3 : k3 ≤ n1)
    (hsum : (n1 + 1 - k3) + (n + 1 - k2) + (n + 1 - k1) + (n + 1 - k0) ≤ 425000)
    (hw : 1001 * (e ^ 4) * w ≤ 1000 * ((n + 1 - k0) * (n + 1 - k1) * (n + 1 - k2) * (n1 + 1 - k3))) :
    (w : ℕ∞) ≤ localLength (Ideal.ofList [f0, f1, f2, f3]) W hp := by
  have hpL := liftIdeal6_isPrime hp
  have hdL : dim6 (liftIdeal6 W) ≤ 2 := hd
  have hcard2 (a b : Fin 6) : ({a, b} : Finset (Fin 6)).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  have hcard3 (a b c : Fin 6) : ({a, b, c} : Finset (Fin 6)).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hcard2 b c) 1)
  obtain ⟨t0, _, q0', hq0W, _, hq0live⟩ := climb_basic6 hpL (∅ : Finset (Fin 6)) (by simp; omega)
  have h0 := (ready6 hpL).lift he (unlimited6 hpL hq0W) hq0live
  obtain ⟨t1, _, q1, hq1W, hq1S, hq1live⟩ := climb_basic6 hpL ({t0} : Finset (Fin 6)) (by simp; omega)
  have h1 := h0.lift he (preserve6 (unlimited6 hpL hq1W) (hq1S t0 (by simp)) e) hq1live
  obtain ⟨t2, _, q2, hq2W, hq2S, hq2live⟩ := climb_basic6 hpL ({t0, t1} : Finset (Fin 6)) (by have := hcard2 t0 t1; omega)
  have h2 := h1.lift he (preserve6 (preserve6 (unlimited6 hpL hq2W) (hq2S t0 (by simp)) e) (hq2S t1 (by simp)) e) hq2live
  obtain ⟨D3, hD3, q3, hq3W, hq3S, hq3live⟩ := climb_final6 hpL ({t0, t1, t2} : Finset (Fin 6)) (by have := hcard3 t0 t1 t2; omega)
  have h3 := h2.lift he (preserve6 (preserve6 (preserve6 (unlimited6 hpL hq3W) (hq3S t0 (by simp)) e) (hq3S t1 (by simp)) e) (hq3S t2 (by simp)) e) hq3live
  rw [show (3 + 1) * e * ((2 + 1) * e * ((1 + 1) * e * ((0 + 1) * e * 1))) = 24 * e ^ 4 by ring] at h3
  have ha0 : At6 _ R₀ n := At6.push (At6.push (At6.push (At6.push (hh0.at_start hpL hn0 hb0) hs0 hn0 (Or.inr ⟨t0, rfl⟩)) hs0 hn0 (Or.inr ⟨t1, rfl⟩)) hs0 hn0 (Or.inr ⟨t2, rfl⟩)) hs0 hn0 hD3
  have ha1 : At6 _ R₁ n1 := At6.push (At6.push (At6.push (At6.push (hh1.at_start hpL hn1 hb1) hs1 hn1 (Or.inr ⟨t0, rfl⟩)) hs1 hn1 (Or.inr ⟨t1, rfl⟩)) hs1 hn1 (Or.inr ⟨t2, rfl⟩)) hs1 hn1 hD3
  rw [pack6_length _ W hp, liftIdeal6_ofList_eq]
  exact Paid6.fee4_1001 h3 (by positivity) (ha0 hf0 (by omega)) (by omega) (ha0 hf1 (by omega)) (by omega)
    (ha0 hf2 (by omega)) (by omega) (ha1 hf3 (by omega)) (by omega) hsum hw

/-- Power multiplicity identity on a prime cut: `cycleWeight (cut W (f ^ p)) P = p * cycleWeight (cut W f) P`. -/
lemma cycleWeight_cut_pow6 {W P : Ideal Poly6} {f : Poly6} {p : ℕ}
    (hW : W.IsPrime) (hf : f ∉ W) (hp : 0 < p) (hm : (cut W f).IsMinimalPrime P) :
    (cut W (f ^ p)).IsMinimalPrime P ∧ cycleWeight (cut W (f ^ p)) P = p * cycleWeight (cut W f) P := by
  have hm' : (cut W (f ^ p)).IsMinimalPrime P :=
    ⟨⟨hm.isPrime, sup_le (le_sup_left.trans hm.le)
        ((Ideal.span_singleton_le_iff_mem _).mpr (P.pow_mem_of_mem (hm.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self f))) p hp))⟩,
     fun Q hQ hQP => hm.2 ⟨hQ.1, sup_le (le_sup_left.trans hQ.2)
        ((Ideal.span_singleton_le_iff_mem _).mpr (hQ.1.mem_of_pow_mem p (hQ.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))))⟩ hQP⟩
  refine ⟨hm', ?_⟩
  have hreg : Koala6979.Part24.Regular W f := fun x =>
    ⟨fun hx => (hW.mem_or_mem hx).resolve_right hf, fun hx => W.mul_mem_right f hx⟩
  apply Nat.cast_injective (R := ℕ∞)
  rw [cycles6 hm', Nat.cast_mul, cycles6 hm]
  exact Koala6979.Part24.length_cut_pow hreg p ⟨P, hm.isPrime⟩

lemma cut_ray_of_mem6 {W : Ideal Poly6} {a b : Poly6} {c : BaseField}
    (ha : a ∈ W) (hc : c ≠ 0) : cut W (ray a b c) = cut W b := by
  apply le_antisymm
  · refine sup_le le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    exact (cut W b).add_mem (Ideal.mem_sup_left ha)
      (((cut W b).restrictScalars BaseField).smul_mem c (Ideal.mem_sup_right (Ideal.mem_span_singleton_self b)))
  · refine sup_le le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    have hb : c • b = ray a b c - a := by simp [ray]
    have hm : c • b ∈ (cut W (ray a b c)).restrictScalars BaseField := by
      rw [hb]; exact (cut W (ray a b c)).sub_mem (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)) (Ideal.mem_sup_left ha)
    change b ∈ (cut W (ray a b c)).restrictScalars BaseField
    simpa [inv_smul_smul₀ hc] using ((cut W (ray a b c)).restrictScalars BaseField).smul_mem c⁻¹ hm

lemma exists_not_mem_finset_baseField (s : Finset BaseField) : ∃ c : BaseField, c ∉ s := by
  have hinf : Infinite BaseField := Infinite.of_injective (algebraMap (Polynomial L) BaseField)
    (IsFractionRing.injective (Polynomial L) BaseField)
  exact Infinite.exists_notMem_finset s

/-- `BaseField`-algebra ray collapse on a single step: given `f0, f1` and `p0, p1 ≥ 1`, for any finite
set of primes `W` with `flag W → f0 ∈ W ∧ f1 ∉ W` and `¬ flag W → f0 ∉ W`, there exists `c ≠ 0` such that
`h = f0^p0 + c • f1^p1` avoids all `W` and bounds `cycleWeight (cut W h) P ≤ (if flag W then p1 * cw(f1) else p0 * cw(f0))`. -/
lemma exists_ray_step6 {P : Ideal Poly6} (hP : P.IsPrime) (U : Finset (Ideal Poly6))
    (flag : Ideal Poly6 → Prop) {f0 f1 : Poly6} {p0 p1 : ℕ} (hp0 : 0 < p0) (hp1 : 0 < p1)
    (hf0P : f0 ∈ P) (hf1P : f1 ∈ P)
    (hU : ∀ W ∈ U, W.IsPrime ∧ (flag W → f0 ∈ W ∧ f1 ∉ W ∧ (cut W f1).IsMinimalPrime P) ∧
      (¬ flag W → f0 ∉ W ∧ (cut W f0).IsMinimalPrime P)) :
    ∃ c : BaseField, c ≠ 0 ∧ ∀ W ∈ U,
      ray (f0 ^ p0) (f1 ^ p1) c ∉ W ∧
      (cut W (ray (f0 ^ p0) (f1 ^ p1) c)).IsMinimalPrime P ∧
      cycleWeight (cut W (ray (f0 ^ p0) (f1 ^ p1) c)) P ≤
        if flag W then p1 * cycleWeight (cut W f1) P else p0 * cycleWeight (cut W f0) P := by
  have hbad : ∀ W ∈ U, ∃ s : Finset BaseField, ∀ c ∉ s,
      ray (f0 ^ p0) (f1 ^ p1) c ∉ W ∧
      localLength (cut W (ray (f0 ^ p0) (f1 ^ p1) c)) P hP ≤
        if flag W then ((p1 * cycleWeight (cut W f1) P : ℕ) : ℕ∞) else ((p0 * cycleWeight (cut W f0) P : ℕ) : ℕ∞) := fun W hW => by
    obtain ⟨hWp, ht, hf⟩ := hU W hW
    by_cases hfl : flag W
    · obtain ⟨hf0W, hf1n, hmin1⟩ := ht hfl
      refine ⟨{0}, fun c hc => ?_⟩
      have hc0 : c ≠ 0 := by simpa using hc
      have hpow0 : f0 ^ p0 ∈ W := W.pow_mem_of_mem hf0W p0 hp0
      have hpow1 : f1 ^ p1 ∉ W := fun h => hf1n (hWp.mem_of_pow_mem p1 h)
      have heq := cut_ray_of_mem6 (b := f1 ^ p1) hpow0 hc0
      obtain ⟨hmin', hcw'⟩ := cycleWeight_cut_pow6 hWp hf1n hp1 hmin1
      refine ⟨fun hmem => hpow1 ?_, ?_⟩
      · have hsm : c • (f1 ^ p1) ∈ W.restrictScalars BaseField := by
          have : c • (f1 ^ p1) = ray (f0 ^ p0) (f1 ^ p1) c - f0 ^ p0 := by simp [ray]
          rw [this]; exact W.sub_mem hmem hpow0
        change f1 ^ p1 ∈ W.restrictScalars BaseField
        simpa [inv_smul_smul₀ hc0] using (W.restrictScalars BaseField).smul_mem c⁻¹ hsm
      · rw [ite_eq_left hfl, heq, ← cycles6 hmin', hcw']
    · obtain ⟨hf0n, hmin0⟩ := hf hfl
      have hpow0 : f0 ^ p0 ∉ W := fun h => hf0n (hWp.mem_of_pow_mem p0 h)
      obtain ⟨s1, hs1⟩ := ray_out hWp hpow0 (f1 ^ p1) BaseField
      obtain ⟨s2, hs2⟩ := ray_generic hP W (f0 ^ p0) (f1 ^ p1) BaseField
      obtain ⟨hmin', hcw'⟩ := cycleWeight_cut_pow6 hWp hf0n hp0 hmin0
      refine ⟨s1 ∪ s2, fun c hc => ?_⟩
      rw [Finset.mem_union, not_or] at hc
      refine ⟨hs1 c hc.1, ?_⟩
      rw [ite_eq_right hfl, ← hcw', cycles6 hmin']
      exact hs2 c hc.2
  choose sOf hsOf using hbad
  obtain ⟨c, hc⟩ := exists_not_mem_finset_baseField (insert 0 (U.attach.biUnion fun W => sOf W.1 W.2))
  rw [Finset.mem_insert, not_or] at hc
  refine ⟨c, hc.1, fun W hW => ?_⟩
  have hnc : c ∉ sOf W hW := fun hm => hc.2 (Finset.mem_biUnion.mpr ⟨⟨W, hW⟩, Finset.mem_attach _ _, hm⟩)
  obtain ⟨hnot, hlen⟩ := hsOf W hW c hnc
  obtain ⟨hWp, ht, hf⟩ := hU W hW
  have hWP : W ≤ P := by
    by_cases hfl : flag W
    · exact le_sup_left.trans (ht hfl).2.2.le
    · exact le_sup_left.trans (hf hfl).2.le
  have hPmem : ray (f0 ^ p0) (f1 ^ p1) c ∈ P :=
    P.add_mem (P.pow_mem_of_mem hf0P p0 hp0)
      ((P.restrictScalars BaseField).smul_mem c (P.pow_mem_of_mem hf1P p1 hp1))
  have hdimW : d6 W = d6 P + 1 := by
    by_cases hfl : flag W
    · exact (next_dim6 hWp (ht hfl).2.1 (ht hfl).2.2).symm
    · exact (next_dim6 hWp (hf hfl).1 (hf hfl).2).symm
  have hmin : (cut W (ray (f0 ^ p0) (f1 ^ p1) c)).IsMinimalPrime P := by
    refine ⟨⟨hP, cut_le.mpr ⟨hWP, hPmem⟩⟩, fun Q hQ hQP => ?_⟩
    by_contra hne
    have hlt := strict_dim6 hQ.1 hP (lt_of_le_not_ge hQP hne)
    have := hQ.1
    obtain ⟨Q0, hQ0, hQ0Q⟩ := Ideal.exists_minimalPrimes_le hQ.2
    have := next_dim6 hWp hnot hQ0
    have hQ0le : d6 Q ≤ d6 Q0 := hQ0Q.eq_or_lt.elim (fun h => by rw [h]) (fun h => (strict_dim6 hQ0.isPrime hQ.1 h).le)
    omega
  refine ⟨hnot, hmin, ?_⟩
  apply ENat.natCast_le_natCast.mp
  rw [cycles6 hmin]
  split_ifs at hlen ⊢ <;> exact hlen

/-- Fractional 2-branch fiber charge (`v0 / w0 + v1 / w1 ≥ 1` on every `W ∈ T`). -/
lemma fiber_charge2 {α : Type*} (Δ : Finset K) (H : α → Prop) (inc : α → K → Prop)
    (v0 v1 u0 u1 : α → ℚ) (w0 w1 B0 B1 : ℚ) (hw0 : 0 < w0) (hw1 : 0 < w1)
    (hcov : ∀ γ ∈ Δ, ∃ W, H W ∧ inc W γ)
    (hwt : ∀ W, H W → 1 ≤ v0 W / w0 + v1 W / w1)
    (hpt : ∀ W, H W → ∀ E : Finset K, E ⊆ Δ → (∀ γ ∈ E, inc W γ) →
      (E.card : ℚ) ≤ u0 W ∧ (E.card : ℚ) ≤ u1 W)
    (hnn0 : ∀ W, H W → 0 ≤ v0 W ∧ 0 ≤ u0 W) (hnn1 : ∀ W, H W → 0 ≤ v1 W ∧ 0 ≤ u1 W)
    (hB0 : ∀ T : Finset α, (∀ W ∈ T, H W) → (∑ W ∈ T, v0 W * u0 W) ≤ B0)
    (hB1 : ∀ T : Finset α, (∀ W ∈ T, H W) → (∑ W ∈ T, v1 W * u1 W) ≤ B1) :
    (Δ.card : ℚ) ≤ B0 / w0 + B1 / w1 := by
  choose Wof hWof using fun γ (hγ : γ ∈ Δ) => hcov γ hγ
  let T : Finset α := Δ.attach.image fun γ => Wof γ.1 γ.2
  have hHT : ∀ W ∈ T, H W := fun W hW => by
    obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hW; exact (hWof γ.1 γ.2).1
  have hcard : (Δ.card : ℚ) ≤ ∑ W ∈ T, ((Δ.filter fun γ => inc W γ).card : ℚ) := by
    have hsub : Δ ⊆ T.biUnion fun W => Δ.filter fun γ => inc W γ := fun γ hγ =>
      Finset.mem_biUnion.mpr ⟨Wof γ hγ, Finset.mem_image.mpr ⟨⟨γ, hγ⟩, Finset.mem_attach _ _, rfl⟩,
        Finset.mem_filter.mpr ⟨hγ, (hWof γ hγ).2⟩⟩
    calc (Δ.card : ℚ) ≤ ((T.biUnion fun W => Δ.filter fun γ => inc W γ).card : ℚ) :=
          Nat.cast_le.mpr (Finset.card_le_card hsub)
      _ ≤ _ := by exact_mod_cast Finset.card_biUnion_le
  refine hcard.trans ?_
  calc ∑ W ∈ T, ((Δ.filter fun γ => inc W γ).card : ℚ)
      ≤ ∑ W ∈ T, (v0 W / w0 + v1 W / w1) * ((Δ.filter fun γ => inc W γ).card : ℚ) :=
        Finset.sum_le_sum fun W hW => le_mul_of_one_le_left (Nat.cast_nonneg _) (hwt W (hHT W hW))
    _ ≤ ∑ W ∈ T, (v0 W * u0 W / w0 + v1 W * u1 W / w1) := Finset.sum_le_sum fun W hW => by
        obtain ⟨hE0, hE1⟩ := hpt W (hHT W hW) _ (Finset.filter_subset _ _) (fun γ hγ => (Finset.mem_filter.mp hγ).2)
        rw [add_mul]
        refine add_le_add ?_ ?_
        · rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE0 (hnn0 W (hHT W hW)).1) hw0.le
        · rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE1 (hnn1 W (hHT W hW)).1) hw1.le
    _ = (∑ W ∈ T, v0 W * u0 W) / w0 + (∑ W ∈ T, v1 W * u1 W) / w1 := by
        rw [Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div]
    _ ≤ B0 / w0 + B1 / w1 := add_le_add (div_le_div_of_nonneg_right (hB0 T hHT) hw0.le)
        (div_le_div_of_nonneg_right (hB1 T hHT) hw1.le)

end RayCollapse6Sec

end SuiteTower6

end
end Koala7065.QuadRouteSuite

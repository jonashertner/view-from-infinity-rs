import ProximityPrize.SubmissionLower.HybridScalar7065
import ProximityPrize.SubmissionLower.ScalarTraj7065
import ProximityPrize.SubmissionLower.GraphDegree7044

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

/-!
# Unconditional GraphSurface7044 Scalar Closure at 70.65 (`ScalarGraph7065.lean`)
Closes the unconditional scalar list-decoding bound at `A = 178,808` (`70.65` bits)
by replacing the regular common-factor bound `ceY_7065` with the Order-2
`GraphSurface7044` regular surface bound `4 * Cstat(k) * J4(P) + (k + 1) * k * mix(P)`
powered by `Koala7065.ScalarTraj.invariant_trajectory_char_p_poly`.
Exports:
- `finalListCap7065 = 5218167651431844` and `listCap7065_5219T = 5219000000000000`.
- `scalar_list_7065_final : CJ0.ScalarList A7065 finalListCap7065`.
- `scalar_list_7065_5219T : CJ0.ScalarList A7065 listCap7065_5219T`.
-/

namespace Koala7065.ScalarGraph

open Polynomial MvPolynomial Finset
open K1 (I K node)
open K1_14 (L liftPoly)
open K1_14_1 (nodeL)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7000.Bezout3Cap (LengthAt4 DimLE4 dimLE4_of_le dimLE4_after_section
  one_le_lengthAt4 pointKer4 pointKer4_injective)
open Koala7014.Bezout4Cap
open Koala7000.StaticDiff
open Koala7000.StaticSurface
open Koala7044.Graph (G S B rel entry active W raised jump old_eval on_rel eval_raised
  cut eval_cut high tilt mix sum_degrees cap_raised cap_cut proper_image proper_rel
  active_min active_le inside contains_rel lift_iff W_stable high_unit
  oldLocus locus project project_min project_flow project_point wt)
open Koala7014.CascadePair (minimalPrime_pair_dim2 minimalPrime_surfCut_dim1)
open Koala7065.ScalarTraj (coeffPointPoly invariant_trajectory_char_p_poly)
open Koala7065.HybridScalar (A7065 donorMargin7065 small7065 small7065_shape
  small7065Core_shape prefix_bound_small7065 moments_small7065 smallCaps7065
  properDegree7065 componentCap7065 agreement_ok_7065 exact_chart_7065
  lowFee7065 offCommonFee7065 nonregularLadderFee7065 nonregularLadderFee7065_eq
  nonregular_count_7065 no_regular_of_zero_top_7065 nonregular_ladder_7065
  Allocation7065 Companion7065 companion_exists_7065 factor_charts_7065
  off_common_count_7065 tariff_shape_7065 cutoff7065 limits7065 allLt allLt_sound)
open scoped Polynomial BigOperators Classical

noncomputable section

noncomputable local instance : CommRing Poly4 := inferInstance

private lemma natDegree_cut_le_pred_scalar {F σ : Type*} [Field F] [Finite σ]
    {I : Ideal (MvPolynomial σ F)} {r : ℕ} (hr : 1 ≤ r)
    (hI : (MvPolynomial.affineHilbertPolynomial I).natDegree ≤ r)
    {H : MvPolynomial σ F} (hH : ∀ P ∈ I.minimalPrimes, H ∉ P) :
    (MvPolynomial.affineHilbertPolynomial (I ⊔ Ideal.span {H})).natDegree ≤ r - 1 := by
  classical
  let J := I ⊔ Ideal.span {H}
  by_cases hJ : J = ⊤
  · change (MvPolynomial.affineHilbertPolynomial J).natDegree ≤ r - 1
    rw [hJ, MvPolynomial.affineHilbertPolynomial_top, Polynomial.natDegree_zero]; exact Nat.zero_le _
  let Sf := J.minimalPrimesFinset
  have hQ_deg : ∀ Q ∈ Sf, (MvPolynomial.affineHilbertPolynomial Q).natDegree ≤ r - 1 := fun Q hQ => by
    have hQm : J.IsMinimalPrime Q := Ideal.mem_minimalPrimesFinset.mp hQ
    have : Q.IsPrime := hQm.1.1
    obtain ⟨P, hPmin, hPQ⟩ := Ideal.exists_minimalPrimes_le (show I ≤ Q from le_sup_left.trans hQm.1.2)
    have hPH_le : P ⊔ Ideal.span {H} ≤ Q :=
      sup_le hPQ ((Ideal.span_singleton_le_iff_mem _).mpr
        (hQm.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self H))))
    have hP_deg : (MvPolynomial.affineHilbertPolynomial P).natDegree ≤ r :=
      (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hPmin.1.2).trans hI
    have hcut := (MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
      hPmin.1.1 (hH P hPmin) (b := H.totalDegree) le_rfl).1
    exact (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hPH_le).trans (by omega)
  have hrad_eq : J.radical = ⨅ Q ∈ Sf, Q := by
    apply le_antisymm
    · refine le_iInf₂ fun Q hQ => ?_
      have hQm := Ideal.mem_minimalPrimesFinset.mp hQ
      exact hQm.1.1.radical_le_iff.mpr hQm.1.2
    · rw [Ideal.radical_eq_sInf]
      refine le_sInf fun Q hQ => ?_
      have : Q.IsPrime := hQ.2
      obtain ⟨P, hPmin, hPQ⟩ := Ideal.exists_minimalPrimes_le hQ.1
      exact (iInf₂_le P (Ideal.mem_minimalPrimesFinset.mpr hPmin)).trans hPQ
  have hfunc_le : ∀ N : ℕ, MvPolynomial.affineHilbertFunction J.radical N ≤
      ∑ Q ∈ Sf, MvPolynomial.affineHilbertFunction Q N := fun N => by
    let φ : MvPolynomial.quotientDegreeLE J.radical N →ₗ[F] (Q : Sf) → MvPolynomial.quotientDegreeLE Q.1 N :=
      { toFun := fun x Q =>
          ⟨Ideal.Quotient.factor (hrad_eq ▸ iInf₂_le Q.1 Q.2) x.1, by
            obtain ⟨p, hp, hpx⟩ := x.2
            exact ⟨p, hp, by rw [← hpx]; rfl⟩⟩
        map_add' := fun x y => by ext Q; exact map_add _ _ _
        map_smul' := fun c x => by
          ext Q
          change Ideal.Quotient.factor _ (c • x.1) = c • Ideal.Quotient.factor _ x.1
          rw [Algebra.smul_def, Algebra.smul_def, map_mul]; rfl }
    have hφ_inj : Function.Injective φ := by
      intro x y hxy
      apply Subtype.ext
      obtain ⟨px, hpx⟩ := Ideal.Quotient.mk_surjective x.1
      obtain ⟨py, hpy⟩ := Ideal.Quotient.mk_surjective y.1
      rw [← hpx, ← hpy, Ideal.Quotient.eq, hrad_eq, Ideal.mem_iInf]
      intro Q
      rw [Ideal.mem_iInf]
      intro hQ
      have hQeq := congrArg (fun f : (Q : Sf) → MvPolynomial.quotientDegreeLE Q.1 N => (f ⟨Q, hQ⟩).1) hxy
      change Ideal.Quotient.factor _ x.1 = Ideal.Quotient.factor _ y.1 at hQeq
      rw [← hpx, ← hpy] at hQeq
      exact Ideal.Quotient.eq.mp hQeq
    have : ∀ Q : Sf, Module.Free F (MvPolynomial.quotientDegreeLE Q.1 N) :=
      fun _ => Module.Free.of_divisionRing _ _
    have hfin := LinearMap.finrank_le_finrank_of_injective hφ_inj
    rw [Module.finrank_pi_fintype] at hfin
    exact hfin.trans_eq (Finset.sum_coe_sort Sf (fun Q => Module.finrank F (MvPolynomial.quotientDegreeLE Q N)))
  rw [← MvPolynomial.natDegree_affineHilbertPolynomial_radical J]
  have hrad_ne_top : J.radical ≠ ⊤ := fun htop => hJ (Ideal.radical_eq_top.mp htop)
  let PR := MvPolynomial.affineHilbertPolynomial J.radical
  let PS := ∑ Q ∈ Sf, MvPolynomial.affineHilbertPolynomial Q
  have hPS_deg : PS.natDegree ≤ r - 1 :=
    (Polynomial.natDegree_sum_le Sf _).trans (Finset.sup_le fun Q hQ => hQ_deg Q hQ)
  have hev_PR := MvPolynomial.eventually_eval_affineHilbertPolynomial J.radical
  have hev_PS : ∀ᶠ N : ℕ in Filter.atTop,
      PS.eval (N : ℚ) = ∑ Q ∈ Sf, (MvPolynomial.affineHilbertFunction Q N : ℚ) := by
    have hall : ∀ᶠ N : ℕ in Filter.atTop, ∀ Q ∈ Sf,
        (MvPolynomial.affineHilbertPolynomial Q).eval (N : ℚ) = (MvPolynomial.affineHilbertFunction Q N : ℚ) :=
      Filter.eventually_all_finset Sf |>.mpr fun Q _ => MvPolynomial.eventually_eval_affineHilbertPolynomial Q
    filter_upwards [hall] with N hN
    dsimp only [PS]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    exact Finset.sum_congr rfl fun Q hQ => hN Q hQ
  have hev_le : ∀ᶠ N : ℕ in Filter.atTop, PR.eval (N : ℚ) ≤ PS.eval (N : ℚ) := by
    filter_upwards [hev_PR, hev_PS] with N hPR hPS
    rw [hPR, hPS]
    exact_mod_cast hfunc_le N
  by_contra hgt
  push Not at hgt
  change r - 1 < PR.natDegree at hgt
  have hlt_deg : PS.degree < PR.degree := Polynomial.degree_lt_degree (by omega)
  have hdiff_lc : (PR - PS).leadingCoeff = PR.leadingCoeff := Polynomial.leadingCoeff_sub_of_degree_lt hlt_deg
  have hdiff_pos : 0 < (PR - PS).leadingCoeff := hdiff_lc ▸ MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos hrad_ne_top
  have hdiff_natDeg : (PR - PS).natDegree = PR.natDegree :=
    Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega)
  have htend : Filter.Tendsto (fun N : ℕ => (PR - PS).eval (N : ℚ)) Filter.atTop Filter.atTop :=
    (Polynomial.tendsto_atTop_of_leadingCoeff_nonneg (P := PR - PS) (by
      rw [Polynomial.degree_eq_natDegree (fun h0 => by rw [h0, Polynomial.leadingCoeff_zero] at hdiff_pos; linarith),
        hdiff_natDeg]; exact_mod_cast (show 1 ≤ PR.natDegree by omega)) hdiff_pos.le).comp
      (Filter.tendsto_atTop_atTop.mpr fun q : ℚ => ⟨Nat.ceil q, fun n hn => (Nat.le_ceil q).trans (by exact_mod_cast hn)⟩)
  have hev_pos : ∀ᶠ N : ℕ in Filter.atTop, (0 : ℚ) < (PR - PS).eval (N : ℚ) :=
    htend.eventually (Filter.eventually_gt_atTop 0)
  obtain ⟨N, hNle, hNpos⟩ := (hev_le.and hev_pos).exists
  rw [Polynomial.eval_sub] at hNpos
  linarith

private lemma exists_scalar_avoiding_primes_scalar {F σ : Type*} [Field F] [Infinite F]
    (Ps : Finset (Ideal (MvPolynomial σ F))) (hPs : ∀ P ∈ Ps, P.IsPrime)
    (L0 s : MvPolynomial σ F) (hs : ∀ P ∈ Ps, s ∉ P) :
    ∃ bad : Finset F, ∀ a : F, a ∉ bad → ∀ P ∈ Ps, L0 - MvPolynomial.C a * s ∉ P := by
  classical
  have huniq : ∀ P ∈ Ps, ∀ a1 a2 : F, L0 - MvPolynomial.C a1 * s ∈ P → L0 - MvPolynomial.C a2 * s ∈ P → a1 = a2 := by
    intro P hP a1 a2 h1 h2
    have hdiff : MvPolynomial.C (a2 - a1) * s ∈ P := by
      have : MvPolynomial.C (a2 - a1) * s = (L0 - MvPolynomial.C a1 * s) - (L0 - MvPolynomial.C a2 * s) := by
        rw [map_sub]; ring
      rw [this]; exact Ideal.sub_mem P h1 h2
    rcases (hPs P hP).mem_or_mem hdiff with hC | hsP
    · by_contra hne
      have hu : IsUnit (MvPolynomial.C (a2 - a1) : MvPolynomial σ F) :=
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hne))).map MvPolynomial.C
      exact (hPs P hP).ne_top (Ideal.eq_top_of_isUnit_mem P hC hu)
    · exact (hs P hP hsP).elim
  let pick (P : Ideal (MvPolynomial σ F)) : Finset F :=
    if h : ∃ a : F, L0 - MvPolynomial.C a * s ∈ P then {Classical.choose h} else ∅
  refine ⟨Ps.biUnion pick, fun a ha P hP hmem => ha ?_⟩
  refine Finset.mem_biUnion.mpr ⟨P, hP, ?_⟩
  have hex : ∃ b : F, L0 - MvPolynomial.C b * s ∈ P := ⟨a, hmem⟩
  dsimp only [pick]
  rw [dite_eq_left hex, Finset.mem_singleton]
  exact huniq P hP a (Classical.choose hex) hmem (Classical.choose_spec hex)

private lemma close_natDegree_le {w : I → K} {f : Polynomial K} (hf : f ∈ i4.close A7065 w) :
    f.natDegree ≤ b7000 := by
  have hdeg : f.degree < (131072 : ℕ) := hf.1
  by_cases h0 : f = 0
  · simp [h0]
  · rw [Polynomial.degree_eq_natDegree h0] at hdeg
    have hlt : f.natDegree < 131072 := WithBot.coe_lt_coe.mp hdeg
    dsimp only [b7000]; omega

private lemma close_hits_ge {w : I → K} {f : Polynomial K} (hf : f ∈ i4.close A7065 w) :
    A7065 ≤ (Finset.univ.filter fun i : I => f.eval (node i) = w i).card :=
  hf.2

private lemma liftPoly_natDegree_le {w : I → K} {f : Polynomial K} (hf : f ∈ i4.close A7065 w) :
    (liftPoly f).natDegree ≤ b7000 := by
  rw [liftPoly, Polynomial.natDegree_map]
  exact close_natDegree_le hf

private lemma jump_liftPoly_injective : Function.Injective (fun f : Polynomial K => jump (liftPoly f)) := by
  intro f1 f2 heq
  have h0 := congrFun heq 0
  dsimp only [jump, Matrix.cons_val_zero] at h0
  have hL : liftPoly f1 = liftPoly f2 := IsFractionRing.injective (Polynomial L) BaseField h0
  exact Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL

private lemma incidence_bound_poly {w : I → K} {T : Finset (Polynomial K)}
    (ht : (T : Set (Polynomial K)) ⊆ i4.close A7065 w) (d : ℕ)
    (hfib : ∀ i : I, (∃ f ∈ T, f.eval (node i) ≠ w i) →
      (T.filter fun f => f.eval (node i) = w i).card ≤ d) :
    47737 * (T.card - 1) ≤ 83336 * d := by
  classical
  rcases Finset.eq_empty_or_nonempty T with rfl | ⟨f0, hf0⟩
  · simp
  let hits (f : Polynomial K) : Finset I := Finset.univ.filter fun i : I => f.eval (node i) = w i
  let misses : Finset I := Finset.univ \ hits f0
  have hmiss_card : misses.card ≤ 83336 := by
    dsimp only [misses, hits]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      ProximityPrize.Benchmark.IRSProfile.card_index]
    have := close_hits_ge (ht hf0)
    change 262144 - _ ≤ 83336
    dsimp only [A7065] at this
    omega
  have hrow : ∀ f ∈ T.erase f0, 47737 ≤ (misses.filter fun i => i ∈ hits f).card := by
    intro f hf
    have hfT := Finset.mem_of_mem_erase hf
    have hne : f ≠ f0 := Finset.ne_of_mem_erase hf
    have hsne : f - f0 ≠ 0 := sub_ne_zero.mpr hne
    have hover : (hits f ∩ hits f0).card ≤ b7000 := by
      have hsub : (hits f ∩ hits f0).image node ⊆ (f - f0).roots.toFinset := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hsne, Polynomial.IsRoot, Polynomial.eval_sub]
        have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
        rw [h1, h2, sub_self]
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ node.injective] at hcard
      have hroots := (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (f - f0))
      have hdsub : (f - f0).natDegree ≤ b7000 :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le (close_natDegree_le (ht hfT)) (close_natDegree_le (ht hf0)))
      omega
    have heq : misses.filter (fun i => i ∈ hits f) = hits f \ hits f0 := by
      ext i; simp [misses, and_comm]
    rw [heq]
    have hsplit := Finset.card_sdiff_add_card_inter (hits f) (hits f0)
    have hh : A7065 ≤ (hits f).card := close_hits_ge (ht hfT)
    dsimp only [A7065, b7000] at hh hover
    omega
  have hcol : ∀ i ∈ misses, ((T.erase f0).filter fun f => i ∈ hits f).card ≤ d := by
    intro i hi
    have hmiss : f0.eval (node i) ≠ w i :=
      fun heq => (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
    refine (Finset.card_le_card ?_).trans (hfib i ⟨f0, hf0, hmiss⟩)
    intro f hf
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase h1, (Finset.mem_filter.mp h2).2⟩
  calc 47737 * (T.card - 1)
      = ∑ _f ∈ T.erase f0, 47737 := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hf0, mul_comm]
    _ ≤ ∑ f ∈ T.erase f0, (misses.filter fun i => i ∈ hits f).card := Finset.sum_le_sum hrow
    _ = ∑ i ∈ misses, ((T.erase f0).filter fun f => i ∈ hits f).card := by
        simp only [Finset.card_filter]; rw [Finset.sum_comm]
    _ ≤ ∑ _i ∈ misses, d := Finset.sum_le_sum hcol
    _ = misses.card * d := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 83336 * d := Nat.mul_le_mul_right d hmiss_card

private lemma family_incidence_bound_poly {w : I → K} {T0 : Finset (Polynomial K)}
    (ht : (T0 : Set (Polynomial K)) ⊆ i4.close A7065 w) {B0 : ℚ} (hB0 : 0 ≤ B0)
    (hfiber : ∀ (x a : L), (∃ f0 ∈ T0, (liftPoly f0).eval x ≠ a) →
      ((T0.filter fun f => (liftPoly f).eval x = a).card : ℚ) ≤ B0) :
    (T0.card : ℚ) ≤ 1 + 2 * B0 := by
  classical
  have hinc := incidence_bound_poly ht ⌊B0⌋₊ fun i ⟨f0, hf0, hne⟩ => by
    have hneL : (liftPoly f0).eval (nodeL i) ≠ algebraMap K L (w i) := by
      intro heq
      rw [liftPoly, nodeL, Polynomial.eval_map_apply] at heq
      exact hne ((algebraMap K L).injective heq)
    have hcard := hfiber (nodeL i) (algebraMap K L (w i)) ⟨f0, hf0, hneL⟩
    have hfilt : (T0.filter fun f => f.eval (node i) = w i) =
        (T0.filter fun f => (liftPoly f).eval (nodeL i) = algebraMap K L (w i)) := by
      ext f; simp only [Finset.mem_filter, liftPoly, nodeL, Polynomial.eval_map_apply,
        (algebraMap K L).injective.eq_iff]
    rw [hfilt]
    exact Nat.le_floor hcard
  rcases Nat.eq_zero_or_pos T0.card with h0 | hpos
  · rw [h0, Nat.cast_zero]; linarith
  · have hq : (47737 : ℚ) * ((T0.card : ℚ) - 1) ≤ (83336 : ℚ) * (⌊B0⌋₊ : ℚ) := by
      have h2 : ((47737 * (T0.card - 1) : ℕ) : ℚ) ≤ ((83336 * ⌊B0⌋₊ : ℕ) : ℚ) := by exact_mod_cast hinc
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hpos, Nat.cast_one] at h2
      exact h2
    have hfl : (⌊B0⌋₊ : ℚ) ≤ B0 := Nat.floor_le hB0
    nlinarith

private lemma eval_fixedCoefficientEvaluation_coeffPointPoly {k : ℕ} (g : Polynomial L)
    (hdeg : g.natDegree ≤ k) (x a : L) :
    MvPolynomial.eval (coeffPointPoly k g)
      (MvPolynomial.fixedCoefficientEvaluation (k + 1) (algebraMap L BaseField x) (algebraMap L BaseField a)) =
      algebraMap L BaseField (g.eval x - a) := by
  unfold MvPolynomial.fixedCoefficientEvaluation coeffPointPoly
  rw [map_sub, map_sum, MvPolynomial.eval_C, map_sub]
  congr 1
  have hev := Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) (x := x)
  rw [hev, map_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, map_mul, map_pow, mul_comm]

private lemma curve_family_count_poly {w : I → K} {k : ℕ}
    {A : Ideal (MvPolynomial (Fin (k + 1)) BaseField)}
    (hA : A.IsPrime) (hdim : (MvPolynomial.affineHilbertPolynomial A).natDegree ≤ 1)
    {T0 : Finset (Polynomial K)} (ht : (T0 : Set (Polynomial K)) ⊆ i4.close A7065 w)
    (hdeg : ∀ f ∈ T0, (liftPoly f).natDegree ≤ k)
    (honA : ∀ f ∈ T0, coeffPointPoly k (liftPoly f) ∈ MvPolynomial.zeroLocus BaseField A) :
    (T0.card : ℚ) ≤ 3 * MvPolynomial.affineDegree A := by
  classical
  have hinj : Set.InjOn (fun f : Polynomial K => coeffPointPoly k (liftPoly f)) (T0 : Set (Polynomial K)) := by
    intro f1 h1 f2 h2 heq
    have hpoly : liftPoly f1 = liftPoly f2 := by
      apply AddMonoidAlgebra.ext; ext j
      by_cases hj : j ≤ k
      · have hc := congrFun heq ⟨j, Nat.lt_succ_of_le hj⟩
        exact RingHom.injective (algebraMap L BaseField) hc
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg f1 h1) (not_le.mp hj)),
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg f2 h2) (not_le.mp hj))]
    exact Polynomial.map_injective (algebraMap K L) (RingHom.injective _) hpoly
  rcases Nat.eq_zero_or_pos (MvPolynomial.affineHilbertPolynomial A).natDegree with hd0 | hdpos
  · obtain ⟨hfin, hcard⟩ := MvPolynomial.finite_zeroLocus_and_ncard_le_affineDegree (K := BaseField) A hd0
    have hsub_z : (T0.image (fun f => coeffPointPoly k (liftPoly f)) : Set _) ⊆ MvPolynomial.zeroLocus BaseField A := by
      intro x hx
      rw [Finset.mem_coe, Finset.mem_image] at hx
      obtain ⟨f, hf, rfl⟩ := hx
      exact honA f hf
    have hc := Set.ncard_le_ncard hsub_z hfin
    rw [Set.ncard_coe_finset, Finset.card_image_of_injOn hinj] at hc
    have hq : (T0.card : ℚ) ≤ MvPolynomial.affineDegree A := (Nat.cast_le.mpr hc).trans hcard
    have hnonneg := MvPolynomial.affineDegree_nonneg A
    linarith
  · have hd1 : (MvPolynomial.affineHilbertPolynomial A).natDegree = 1 := by omega
    have h1_le : (1 : ℚ) ≤ MvPolynomial.affineDegree A :=
      one_le_affineDegree_of_natDegree_le_one hA.ne_top hdim
    have hinc := family_incidence_bound_poly ht (MvPolynomial.affineDegree_nonneg A) fun x a ⟨f0, hf0, hne⟩ => by
      let cpol := MvPolynomial.fixedCoefficientEvaluation (k + 1) (algebraMap L BaseField x) (algebraMap L BaseField a)
      have hcut_not : cpol ∉ A := fun hmem => by
        have h0 := honA f0 hf0 cpol hmem
        change MvPolynomial.eval (coeffPointPoly k (liftPoly f0)) cpol = 0 at h0
        rw [eval_fixedCoefficientEvaluation_coeffPointPoly (liftPoly f0) (hdeg f0 hf0) x a] at h0
        exact hne (sub_eq_zero.mp ((map_eq_zero_iff _ (RingHom.injective (algebraMap L BaseField))).mp h0))
      let J := A ⊔ Ideal.span {cpol}
      have hcut_deg : cpol.totalDegree ≤ 1 := MvPolynomial.totalDegree_fixedCoefficientEvaluation_le _ _ _
      obtain ⟨hJ1, hJ2⟩ :=
        MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime hA hcut_not hcut_deg
      change (MvPolynomial.affineHilbertPolynomial J).natDegree ≤ (MvPolynomial.affineHilbertPolynomial A).natDegree - 1 at hJ1
      have hJ0 : (MvPolynomial.affineHilbertPolynomial J).natDegree = 0 := by omega
      have hJdeg : MvPolynomial.affineDegree J ≤ MvPolynomial.affineDegree A := by
        rw [MvPolynomial.affineDegree, MvPolynomial.affineDegree, hJ0, hd1, Nat.factorial_zero,
          Nat.factorial_one, Nat.cast_one, one_mul, one_mul, Polynomial.leadingCoeff, Polynomial.leadingCoeff,
          hJ0, hd1]
        rw [hd1, Polynomial.leadingCoeff, hd1] at hJ2
        simpa [J, cpol] using hJ2
      obtain ⟨hfin, hcard⟩ := MvPolynomial.finite_zeroLocus_and_ncard_le_affineDegree (K := BaseField) J hJ0
      let H := T0.filter fun f => (liftPoly f).eval x = a
      have hsub_z : (H.image (fun f => coeffPointPoly k (liftPoly f)) : Set _) ⊆ MvPolynomial.zeroLocus BaseField J := by
        intro pt hpt
        rw [Finset.mem_coe, Finset.mem_image] at hpt
        obtain ⟨f, hf, rfl⟩ := hpt
        obtain ⟨hf0', hev⟩ := Finset.mem_filter.mp hf
        rw [MvPolynomial.mem_zeroLocus_sup_span_singleton_iff]
        refine ⟨honA f hf0', ?_⟩
        change MvPolynomial.eval (coeffPointPoly k (liftPoly f)) cpol = 0
        rw [eval_fixedCoefficientEvaluation_coeffPointPoly (liftPoly f) (hdeg f hf0') x a,
          hev, sub_self, map_zero]
      have hc := Set.ncard_le_ncard hsub_z hfin
      rw [Set.ncard_coe_finset, Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))] at hc
      exact (Nat.cast_le.mpr hc).trans (hcard.trans hJdeg)
    linarith

private lemma surface_family_count_poly {w : I → K} {k : ℕ}
    {A : Ideal (MvPolynomial (Fin (k + 1)) BaseField)}
    (hA : A.IsPrime) (hdim : (MvPolynomial.affineHilbertPolynomial A).natDegree = 2)
    {T0 : Finset (Polynomial K)} (ht : (T0 : Set (Polynomial K)) ⊆ i4.close A7065 w)
    (hdeg : ∀ f ∈ T0, (liftPoly f).natDegree ≤ k)
    (honA : ∀ f ∈ T0, coeffPointPoly k (liftPoly f) ∈ MvPolynomial.zeroLocus BaseField A) :
    (T0.card : ℚ) ≤ 1 + 6 * MvPolynomial.affineDegree A := by
  classical
  have hinc := family_incidence_bound_poly ht (by linarith [MvPolynomial.affineDegree_nonneg A])
    (B0 := 3 * MvPolynomial.affineDegree A) fun x a ⟨f0, hf0, hne⟩ => by
    let cpol := MvPolynomial.fixedCoefficientEvaluation (k + 1) (algebraMap L BaseField x) (algebraMap L BaseField a)
    have hcut_not : cpol ∉ A := fun hmem => by
      have h0 := honA f0 hf0 cpol hmem
      change MvPolynomial.eval (coeffPointPoly k (liftPoly f0)) cpol = 0 at h0
      rw [eval_fixedCoefficientEvaluation_coeffPointPoly (liftPoly f0) (hdeg f0 hf0) x a] at h0
      exact hne (sub_eq_zero.mp ((map_eq_zero_iff _ (RingHom.injective (algebraMap L BaseField))).mp h0))
    let J := A ⊔ Ideal.span {cpol}
    have hcut_deg : cpol.totalDegree ≤ 1 := MvPolynomial.totalDegree_fixedCoefficientEvaluation_le _ _ _
    let H := T0.filter fun f => (liftPoly f).eval x = a
    let Ts := J.minimalPrimesFinset
    have hcov : H ⊆ Ts.biUnion fun B => H.filter fun f => coeffPointPoly k (liftPoly f) ∈ MvPolynomial.zeroLocus BaseField B := by
      intro f hf
      obtain ⟨hf0', hev⟩ := Finset.mem_filter.mp hf
      have hzero : coeffPointPoly k (liftPoly f) ∈ MvPolynomial.zeroLocus BaseField J := by
        rw [MvPolynomial.mem_zeroLocus_sup_span_singleton_iff]
        refine ⟨honA f hf0', ?_⟩
        change MvPolynomial.eval (coeffPointPoly k (liftPoly f)) cpol = 0
        rw [eval_fixedCoefficientEvaluation_coeffPointPoly (liftPoly f) (hdeg f hf0') x a,
          hev, sub_self, map_zero]
      obtain ⟨B, hB, hxB⟩ := MvPolynomial.exists_retainedMinimalPrime_of_mem_zeroLocus J 1 _ hzero (by simp)
      exact Finset.mem_biUnion.mpr ⟨B, Ideal.mem_minimalPrimesFinset.mpr (Ideal.mem_retainedMinimalPrimes.mp hB).1,
        Finset.mem_filter.mpr ⟨hf, hxB⟩⟩
    have hcard_le : (H.card : ℚ) ≤
        ∑ B ∈ Ts, ((H.filter fun f => coeffPointPoly k (liftPoly f) ∈ MvPolynomial.zeroLocus BaseField B).card : ℚ) := by
      exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    refine hcard_le.trans ?_
    calc ∑ B ∈ Ts, ((H.filter fun f => coeffPointPoly k (liftPoly f) ∈ MvPolynomial.zeroLocus BaseField B).card : ℚ)
        ≤ ∑ B ∈ Ts, 3 * MvPolynomial.affineDegree B := by
          refine Finset.sum_le_sum fun B hB => ?_
          have hBm : J.IsMinimalPrime B := Ideal.mem_minimalPrimesFinset.mp hB
          have hdB := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hcut_not hBm
          exact curve_family_count_poly hBm.isPrime (by omega)
            (fun f hf => ht (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1)
            (fun f hf => hdeg f (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1)
            fun f hf => (Finset.mem_filter.mp hf).2
      _ = 3 * ∑ B ∈ Ts, MvPolynomial.affineDegree B := (Finset.mul_sum _ _ _).symm
      _ ≤ 3 * MvPolynomial.affineDegree A := by
          have hsum := MvPolynomial.principalCut_sum_affineDegree_minimalPrimes_le hcut_not hcut_deg
          simpa using mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℚ) ≤ 3)
  linarith

private lemma curve_proper_cut_count_poly {C : Ideal Poly4} (hP : C.IsPrime) (hdim : DimLE4 C 1)
    {c : Class4} {D : Poly4} (hD : HasCap4 D c) (hprop : D ∉ C)
    (pt : Polynomial K → Fin 4 → BaseField) (hinj : Function.Injective pt)
    {T_C : Finset (Polynomial K)}
    (honC : ∀ f ∈ T_C, C ≤ pointKer4 (pt f))
    (honD : ∀ f ∈ T_C, MvPolynomial.eval (pt f) D = 0) :
    (T_C.card : ℚ) ≤ curveDeg4 C c := by
  classical
  let cs : Fin 4 → Class4 := ![c, unitClass4, unitClass4, unitClass4]
  have hcov : CoversCoords4 cs := coversCoords4_of_unit (i := 1) (by simp [cs, leClass4, leCap4, unitClass4, unitCap4])
  have hdiv := divisorBound4_poly4 hcov C ∅ 0 hP (by simp) (by simpa using hdim) D
    (by simpa [cs] using hD) hprop T_C (fun f => pointKer4 (pt f)) (fun _ => 1)
    (fun a _ b _ heq => hinj (pointKer4_injective heq))
    (fun f hf => point_component4_poly4 hP hdim (honC f hf) hprop (honD f hf))
  have hsum : ∑ f ∈ T_C, ((1 : ℕ) : ℚ) * mixedDeg4 cs (pointKer4 (pt f)) ∅ = (T_C.card : ℚ) := by
    simp [mixedDeg4_pointKer4]
  rw [hsum] at hdiv
  simpa [cs, curveDeg4] using hdiv

private lemma deg_pos_scalar {C : Ideal Poly4} (hP : C.IsPrime) (hdim : DimLE4 C 1)
    (hnd0 : ¬ DimLE4 C 0) {pt : Fin 4 → BaseField} (hon : C ≤ pointKer4 pt)
    {P : Cap4} (hc : Chamber4 P) (hu : 1 ≤ P.2.2.1) :
    1 ≤ curveDeg4 C (high P) := by
  by_cases h : MvPolynomial.X 3 - MvPolynomial.C (pt 3) ∈ C
  · refine (one_le_curveDeg4_J0_of_vertical hP hdim hnd0 hon h).trans
      (curveDeg4_mono hdim chamber4_J0 hc (c2 := high P) ?_)
    exact ⟨(high_unit hc hu).1, Nat.zero_le _⟩
  · exact (one_le_curveDeg4_U_of_domZ hP hdim hon h).trans
      (curveDeg4_mono hdim chamber4_U hc (leClass4_trans (by unfold leClass4 leCap4; decide)
        (high_unit hc hu)))

private lemma curve_count_poly {w : I → K} {k : ℕ} (hk4 : 4 ≤ k) (hkp : k < p7000)
    {C : Ideal Poly4} (hP : C.IsPrime) (hdim : DimLE4 C 1)
    {P : Cap4} (hc : Chamber4 P) (hu : 1 ≤ P.2.2.1)
    {R : Poly4} (hR : HasCap4 R (P, 0))
    (hdeg : 1 ≤ curveDeg4 C (high P))
    {T : Finset (Polynomial K)} (ht : (T : Set (Polynomial K)) ⊆ i4.close A7065 w)
    (hdegT : ∀ f ∈ T, (liftPoly f).natDegree ≤ k)
    (honC : ∀ f ∈ T, C ≤ pointKer4 (jump (liftPoly f)))
    (honR : ∀ f ∈ T, MvPolynomial.eval (polyJetPoint (liftPoly f)) R = 0)
    (hsep : ∀ f ∈ T, MvPolynomial.eval (polyJetPoint (liftPoly f)) (S R) ≠ 0) :
    (T.card : ℚ) ≤ 2 * (k : ℚ) * curveDeg4 C (high P) := by
  classical
  have hk : 3 ≤ k := by omega
  have hRZ := isZFree_of_hasCap4 hR
  have hfib : ∀ i : I, (∃ f ∈ T, f.eval (node i) ≠ w i) →
      ((T.filter fun f => f.eval (node i) = w i).card : ℚ) ≤
        (k : ℚ) * curveDeg4 C (high P) := by
    intro i ⟨f0, hf0, hmiss⟩
    let Q := cut R k (nodeL i) (algebraMap K L (w i))
    have hev : ∀ f ∈ T, MvPolynomial.eval (jump (liftPoly f)) Q = 0 ↔
        f.eval (node i) = w i := by
      intro f hf
      have hdl : (liftPoly f).natDegree ≤ k := hdegT f hf
      have hr := honR f hf
      have hs := hsep f hf
      have hv : (liftPoly f).eval (nodeL i) = algebraMap K L (f.eval (node i)) := by
        rw [liftPoly, nodeL, Polynomial.eval_map_apply]
      dsimp only [Q]
      rw [eval_cut hRZ hr hs hkp _ _ hdl, hv, mul_eq_zero, or_iff_right (pow_ne_zero _ hs)]
      constructor
      · intro hz
        have he := IsFractionRing.injective (Polynomial L) BaseField (hz.trans (map_zero _).symm)
        exact (algebraMap K L).injective (sub_eq_zero.mp (Polynomial.C_eq_zero.mp he))
      · intro he
        rw [he, sub_self, map_zero, map_zero]
    have hn : Q ∉ C := fun h => hmiss ((hev f0 hf0).mp (RingHom.mem_ker.mp (honC f0 hf0 h)))
    have hcut := curve_proper_cut_count_poly hP hdim
      (cap_cut hc hu hR hk (nodeL i) (algebraMap K L (w i))) hn
      (fun f => jump (liftPoly f)) jump_liftPoly_injective
      (T_C := T.filter fun f => f.eval (node i) = w i)
      (fun f hf => honC f (Finset.mem_filter.mp hf).1)
      (fun f hf => (hev f (Finset.mem_filter.mp hf).1).mpr (Finset.mem_filter.mp hf).2)
    exact hcut.trans_eq (curveDeg4_scale hdim hc (c := high P) k)
  let D := (k : ℚ) * curveDeg4 C (high P)
  have hinc := incidence_bound_poly ht ⌊D⌋₊ fun i hi => Nat.le_floor (hfib i hi)
  have hdk : (4 : ℚ) ≤ D := by
    have hk4q : (4 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk4
    dsimp only [D]
    nlinarith
  have hDnn : 0 ≤ D := by linarith
  have hfl : (⌊D⌋₊ : ℚ) ≤ D := Nat.floor_le hDnn
  rcases Nat.eq_zero_or_pos T.card with h0 | hpos
  · rw [h0, Nat.cast_zero]; linarith
  · have hq : (47737 : ℚ) * ((T.card : ℚ) - 1) ≤ (83336 : ℚ) * (⌊D⌋₊ : ℚ) := by
      have h2 : ((47737 * (T.card - 1) : ℕ) : ℚ) ≤ ((83336 * ⌊D⌋₊ : ℕ) : ℚ) := by exact_mod_cast hinc
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hpos, Nat.cast_one] at h2
      exact h2
    change (T.card : ℚ) ≤ 2 * (k : ℚ) * curveDeg4 C (high P)
    rw [mul_assoc]
    change (T.card : ℚ) ≤ 2 * D
    nlinarith

private def exceptionalScalar (R : Poly4) (j : ℕ) (pt : Fin 4 → BaseField) : Prop :=
  ∃ D : Ideal Poly4, (oldLocus R j).IsMinimalPrime D ∧ (∀ f ∈ D, flowH 2 R f ∈ D) ∧ D ≤ pointKer4 pt

private lemma graph_count_poly {w : I → K} {k : ℕ} (hk4 : 4 ≤ k) (hkp : k < p7000)
    {P : Cap4} (hc : Chamber4 P) (hu : 1 ≤ P.2.2.1)
    {R : Poly4} (hir : Irreducible R) (hR : HasCap4 R (P, 0))
    (hs : S R ∉ staticSurfaceIdeal R)
    (hproper : numH 2 R (k - 1) ∉ staticSurfaceIdeal R)
    {T : Finset (Polynomial K)} (ht : (T : Set (Polynomial K)) ⊆ i4.close A7065 w)
    (hdegT : ∀ f ∈ T, (liftPoly f).natDegree ≤ k)
    (honR : ∀ f ∈ T, MvPolynomial.eval (polyJetPoint (liftPoly f)) R = 0)
    (hsep : ∀ f ∈ T, MvPolynomial.eval (polyJetPoint (liftPoly f)) (S R) ≠ 0)
    (hgood : ∀ f ∈ T, ¬ exceptionalScalar R (k - 2) (polyJetPoint (liftPoly f))) :
    (T.card : ℚ) ≤ ((k : ℚ) + 1) * (k : ℚ) * (mix P : ℚ) := by
  classical
  let j := k - 2
  have hej : j + 2 = k := by dsimp [j]; omega
  have hj1 : j + 1 = k - 1 := by dsimp [j]; omega
  have hZ := isZFree_of_hasCap4 hR
  obtain ⟨ha, hsA, hfree⟩ := proper_image hir hZ hs
  have hnd := proper_rel hZ hs
  have hd : raised R j ∉ active R := fun h =>
    hproper (hj1 ▸ (hfree _ (isZFree_numH 2 hZ _)).mp ((lift_iff hZ ha (inside R (contains_rel R)) hsA j).mpr h))
  obtain ⟨hd2, hnd1⟩ := minimalPrime_pair_dim2 hir hnd (active_min ha hsA)
  have hsum := sum_degrees hc hu hir hR hnd ha hsA hd
  rw [hej] at hsum
  have hse : ∀ f ∈ T, S R ∉ pointKer4 (jump (liftPoly f)) := by
    intro f hf hm
    have he : MvPolynomial.eval (jump (liftPoly f)) (S R) = 0 := RingHom.mem_ker.mp hm
    rw [old_eval (isZFree_sepH 2 hZ)] at he
    exact hsep f hf he
  have hz : ∀ f ∈ T, ∀ m, j ≤ m → MvPolynomial.eval (jump (liftPoly f)) (raised R m) = 0 := by
    intro f hf m hm
    have hlt := hdegT f hf
    rw [eval_raised hZ (p := liftPoly f) (honR f hf) (hsep f hf),
      Polynomial.iterate_derivative_eq_zero (by dsimp only [j] at hm; omega), map_zero, mul_zero]
  let J := locus R j
  let Bs := J.minimalPrimesFinset
  let fibre := fun C : Ideal Poly4 => T.filter fun f => C ≤ pointKer4 (jump (liftPoly f))
  have hcov : T ⊆ Bs.biUnion fibre := by
    intro f hf
    have hp : (pointKer4 (jump (liftPoly f))).IsPrime := RingHom.ker_isPrime _
    have he : entry R ≤ pointKer4 (jump (liftPoly f)) := by
      rw [entry, Ideal.span_le]
      intro g hg
      rcases hg with e | e
      · subst g
        apply RingHom.mem_ker.mpr
        rw [old_eval hZ]
        exact honR f hf
      · change g = rel R at e
        subst g
        exact RingHom.mem_ker.mpr (on_rel hZ (p := liftPoly f) (honR f hf))
    have hle : J ≤ pointKer4 (jump (liftPoly f)) := sup_le (active_le hp (hse f hf) he)
      ((Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mp (hz f hf j le_rfl)))
    obtain ⟨C, hC, hpt⟩ := Ideal.exists_minimalPrimes_le hle
    exact Finset.mem_biUnion.mpr ⟨C, Ideal.mem_minimalPrimesFinset.mpr hC, Finset.mem_filter.mpr ⟨hf, hpt⟩⟩
  have hb : (T.card : ℚ) ≤ ∑ C ∈ Bs, ((fibre C).card : ℚ) := by
    exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  refine hb.trans ?_
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun C hC => ?_
  have hm : J.IsMinimalPrime C := Ideal.mem_minimalPrimesFinset.mp hC
  obtain ⟨hdim, hnd0⟩ := minimalPrime_surfCut_dim1 ha hd2 hnd1 hd hm
  have hn : 0 ≤ curveDeg4 C (high P) := mixedDeg4_nonneg _ C {0} (by simpa using hdim)
  by_cases hemp : fibre C = ∅
  · rw [hemp, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) hn)
  obtain ⟨f0, hf0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
  have hT : fibre C ⊆ T := Finset.filter_subset _ _
  have hpt : ∀ f ∈ fibre C, C ≤ pointKer4 (jump (liftPoly f)) := fun f hf => (Finset.mem_filter.mp hf).2
  have hsC : S R ∉ C := fun h => hse _ (hT hf0) (hpt _ hf0 h)
  by_cases h2 : (2 : ℕ∞) ≤ LengthAt4 J C hm.isPrime
  · have hw : (wt J C : ℚ) = 2 := by dsimp only [wt]; rw [dite_eq_left hm, ite_eq_left h2]; norm_num
    have hcnt := curve_count_poly hk4 hkp hm.isPrime hdim hc hu hR
      (deg_pos_scalar hm.isPrime hdim hnd0 (hpt _ hf0) hc hu)
      (fun f hf => ht (hT hf)) (fun f hf => hdegT f (hT hf)) hpt
      (fun f hf => honR f (hT hf)) (fun f hf => hsep f (hT hf))
    change ((fibre C).card : ℚ) ≤ ((k : ℚ) + 1) * ((wt J C : ℚ) * curveDeg4 C (high P))
    rw [hw]; linarith
  have h1 : LengthAt4 J C hm.isPrime = 1 := by
    have hge := one_le_lengthAt4 hm
    cases e : LengthAt4 J C hm.isPrime with
    | top => rw [e] at h2; exact (h2 le_top).elim
    | coe n =>
      rw [e] at h2 hge
      have hge' : 1 ≤ n := by exact_mod_cast hge
      have hlt' : ¬ 2 ≤ n := fun h => h2 (by exact_mod_cast h)
      have : n = 1 := by omega
      subst n; rfl
  have hcut : raised R (j + 1) ∉ C := by
    intro h
    have he : entry R ≤ C := (inside R).trans (le_sup_left.trans hm.1.2)
    have hflow := W_stable hZ hm.isPrime hsC hm.1.2 h1 h
    exact hgood f0 (hT hf0) ⟨project C, project_min hZ hm hsC,
      project_flow hZ (he (contains_rel R)) hflow, project_point (hpt _ hf0)⟩
  have hw : (wt J C : ℚ) = 1 := by dsimp only [wt]; rw [dite_eq_left hm, ite_eq_right h2]; norm_num
  have hcnt := curve_proper_cut_count_poly hm.isPrime hdim
    (cap_raised hc hu hR (j + 1)) hcut (fun f => jump (liftPoly f)) jump_liftPoly_injective
    (T_C := fibre C) hpt (fun f hf => hz f (hT hf) _ (by omega))
  rw [curveDeg4_scale hdim hc (c := high P), show j + 1 + 2 = k + 1 by dsimp [j]; omega] at hcnt
  change ((fibre C).card : ℚ) ≤ ((k : ℚ) + 1) * ((wt J C : ℚ) * curveDeg4 C (high P))
  rw [hw, one_mul]
  simpa using hcnt

private lemma ev3_zfree_fixed (f : Poly4) (hf : IsZFree f) :
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, (0 : Poly4)] f = f := by
  conv_rhs => rw [← f.support_sum_monomial_coeff]
  conv_lhs => rw [← f.support_sum_monomial_coeff, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm3 : m 3 = 0 := hf m hm
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
    Fin.prod_univ_four, hm3, pow_zero, mul_one]; simp

private lemma linEval_isHomogeneous (k : ℕ) (t : BaseField) :
    (∑ j : Fin (k + 1), MvPolynomial.C (t ^ (j : ℕ)) * MvPolynomial.X j).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => by
    simpa using (MvPolynomial.isHomogeneous_C (Fin (k + 1)) (t ^ (j : ℕ))).mul
      (MvPolynomial.isHomogeneous_X BaseField j)

private lemma infinite_baseField : Infinite BaseField :=
  Infinite.of_injective (algebraMap L BaseField)
    ((IsFractionRing.injective (Polynomial L) BaseField).comp Polynomial.C_injective)

private lemma graph_surface_case_in {w : I → K} {k : ℕ} (hk4 : 4 ≤ k) (hkp : k < p7000)
    {P : Cap4} (hCh : Chamber4 P) (hd1 : 1 ≤ P.1) (ht1 : 1 ≤ P.2.1) (hu1 : 1 ≤ P.2.2.1) (hw1 : 1 ≤ P.2.2.2)
    (hJ4_pos : (1 : ℚ) ≤ (J4 P : ℚ)) (h4k_le : (4 * k : ℚ) ≤ (Cstat k : ℚ))
    (hmix : 0 ≤ ((k : ℚ) + 1) * k * (mix P : ℚ))
    {R : Poly4} (hRirr : Irreducible R) (hRZ : IsZFree R) (hRcap : HasCap4 R (P, 0))
    (hRE : 1 ≤ R.degreeOf 2) (hwt : TrueWeightLT R k p7000)
    (hSR_prime : (staticSurfaceIdeal R).IsPrime)
    (hSR_dim : (MvPolynomial.affineHilbertPolynomial (staticSurfaceIdeal R)).natDegree = 2)
    (hSR_dimLE : DimLE4 (staticSurfaceIdeal R) 2)
    (hS_not_SR : sepH 2 R ∉ staticSurfaceIdeal R)
    (hBk1_in : numH 2 R (k - 1) ∈ staticSurfaceIdeal R)
    {T : Finset (Polynomial K)} (ht : (T : Set (Polynomial K)) ⊆ i4.close A7065 w)
    (hdegT : ∀ f ∈ T, (liftPoly f).natDegree ≤ k)
    (honSR : ∀ f ∈ T, staticSurfaceIdeal R ≤ pointKer4 (polyJetPoint (liftPoly f)))
    (hsep : ∀ f ∈ T, MvPolynomial.eval (polyJetPoint (liftPoly f)) (sepH 2 R) ≠ 0) :
    (T.card : ℚ) ≤ 4 * (Cstat k : ℚ) * (J4 P : ℚ) +
      ((k : ℚ) + 1) * (k : ℚ) * (mix P : ℚ) := by
  classical
  have hk3 : 3 ≤ k := by omega
  let SR := staticSurfaceIdeal R
  let SR_sep := sepH 2 R
  obtain ⟨A_L, hA_prime, hA_dim, hS_not_A, honA, _, hfin_cut2⟩ :=
    invariant_trajectory_char_p_poly hk3 hkp hRirr hRZ hwt hSR_prime le_rfl hS_not_SR hBk1_in
      (flowH_preserves_staticSurfaceIdeal R) (Or.inr rfl) hSR_dim (fun h => by omega)
  let xB : BaseField := algebraMap (Polynomial L) BaseField Polynomial.X
  let LX : MvPolynomial (Fin (k + 1)) BaseField :=
    ∑ j : Fin (k + 1), MvPolynomial.C (xB ^ (j : ℕ)) * MvPolynomial.X j
  let A := A_L.map (MvPolynomial.map (algebraMap L BaseField))
  have hLX_hom : LX.IsHomogeneous 1 := linEval_isHomogeneous k xB
  have hInf_B : Infinite BaseField := infinite_baseField
  have hX0_not_SR : ∀ a1 : BaseField, MvPolynomial.X 0 - MvPolynomial.C a1 ∉ SR := by
    intro a1 hmem
    let ev3 : Poly4 →ₐ[BaseField] Poly4 := MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 0]
    have hev3_zf : ∀ f : Poly4, IsZFree f → ev3 f = f := fun f hf => ev3_zfree_fixed f hf
    dsimp only [SR] at hmem
    rw [staticSurfaceIdeal, Ideal.mem_span_pair] at hmem
    obtain ⟨a, b, hab⟩ := hmem
    have hdiv := congrArg ev3 hab
    have hX0_zf : IsZFree (MvPolynomial.X 0 - MvPolynomial.C a1) :=
      isZFree_sub (fun m hm => by rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; simp) (isZFree_C _)
    rw [hev3_zf _ hX0_zf, map_add, map_mul, map_mul, hev3_zf R hRZ,
      show ev3 (MvPolynomial.X 3) = 0 by simp [ev3], mul_zero, add_zero] at hdiv
    have hX0_ne : (MvPolynomial.X 0 - MvPolynomial.C a1 : Poly4) ≠ 0 := fun h0 => by
      have hc := congrArg (fun p : Poly4 => p.coeff (Finsupp.single 0 1)) h0
      rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_C, ite_eq_left rfl,
        ite_eq_right (Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)), sub_zero,
        AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
      exact one_ne_zero hc
    have ha_ne : ev3 a ≠ 0 := fun h0 => hX0_ne (by rw [← hdiv, h0, zero_mul])
    have hmul := MvPolynomial.degreeOf_mul_eq (n := (2 : Fin 4)) ha_ne hRirr.ne_zero
    have hdeg0 : (MvPolynomial.X 0 - MvPolynomial.C a1 : Poly4).degreeOf 2 = 0 := by
      rw [MvPolynomial.degreeOf_eq_sup]; apply Nat.eq_zero_of_le_zero; apply Finset.sup_le; intro m hm
      by_contra hm2
      have hm_neX : m ≠ Finsupp.single 0 1 := fun h => hm2 (by rw [h]; simp)
      have hm_ne0 : m ≠ 0 := fun h => hm2 (by rw [h]; simp)
      exact MvPolynomial.mem_support_iff.mp hm (by
        rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_C,
          ite_eq_right (Ne.symm hm_neX), ite_eq_right (Ne.symm hm_ne0), sub_self])
    rw [hdiv, hdeg0] at hmul; omega
  let PsA1 : Finset (Ideal (MvPolynomial (Fin (k + 1)) BaseField)) :=
    insert A (A ⊔ Ideal.span {jetCoeffAlgHom k SR_sep}).minimalPrimesFinset
  obtain ⟨badA1, hbadA1⟩ := exists_scalar_avoiding_primes_scalar PsA1
    (fun Q hQ => by
      rcases Finset.mem_insert.mp hQ with rfl | hQm
      · exact hA_prime
      · exact (Ideal.mem_minimalPrimesFinset.mp hQm).isPrime)
    LX 1 (fun Q hQ h1 => (by
      rcases Finset.mem_insert.mp hQ with rfl | hQm
      · exact hA_prime.ne_top (Ideal.eq_top_of_isUnit_mem A h1 isUnit_one)
      · exact (Ideal.mem_minimalPrimesFinset.mp hQm).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem Q h1 isUnit_one)))
  obtain ⟨a1, ha1⟩ := Set.Infinite.nonempty (Set.infinite_univ.sdiff badA1.finite_toSet)
  have ha1_not : a1 ∉ badA1 := ha1.2
  have hLX_nA : LX - MvPolynomial.C a1 ∉ A := by
    simpa [mul_one] using hbadA1 a1 ha1_not A (Finset.mem_insert_self _ _)
  have hLX_nAS : ∀ Q ∈ (A ⊔ Ideal.span {jetCoeffAlgHom k SR_sep}).minimalPrimes, LX - MvPolynomial.C a1 ∉ Q :=
    fun Q hQ => by simpa [mul_one] using hbadA1 a1 ha1_not Q (Finset.mem_insert_of_mem (Ideal.mem_minimalPrimesFinset.mpr hQ))
  obtain ⟨D1_LX, hnzd_LX⟩ := mccoy_nzd_LX k A_L
  let A1 := A ⊔ Ideal.span {LX - MvPolynomial.C a1}
  have hA1_drop : (MvPolynomial.affineHilbertPolynomial A1).natDegree ≤ 1 := by
    have hdeg1 : (LX - MvPolynomial.C a1).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_sub _ _).trans (max_le hLX_hom.totalDegree_le (by simp))
    have hcut := (MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
      hA_prime hLX_nA hdeg1).1
    rw [show (MvPolynomial.affineHilbertPolynomial A).natDegree = 2 from hA_dim] at hcut
    dsimp only [A1]; omega
  obtain ⟨hA1_dim, hA_le_A1⟩ := affineDegree_le_linear_cut_of_nzd hA_prime.ne_top hLX_hom a1
    (by rw [hA_dim]; exact hA1_drop) hnzd_LX (by rw [hA_dim]; omega)
  rw [hA_dim] at hA1_dim
  have hA1_dim1 : (MvPolynomial.affineHilbertPolynomial A1).natDegree = 1 := hA1_dim
  have hA1S_dim0 : (MvPolynomial.affineHilbertPolynomial (A1 ⊔ Ideal.span {jetCoeffAlgHom k SR_sep})).natDegree = 0 := by
    have hAS_le1 : (MvPolynomial.affineHilbertPolynomial (A ⊔ Ideal.span {jetCoeffAlgHom k SR_sep})).natDegree ≤ 1 := by
      have hcut := (MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
        hA_prime hS_not_A (b := (jetCoeffAlgHom k SR_sep).totalDegree) le_rfl).1
      dsimp only [A, SR_sep] at hcut hA_dim ⊢; omega
    have heq_sup : A1 ⊔ Ideal.span {jetCoeffAlgHom k SR_sep} =
        (A ⊔ Ideal.span {jetCoeffAlgHom k SR_sep}) ⊔ Ideal.span {LX - MvPolynomial.C a1} := by
      dsimp only [A1]; rw [sup_assoc, sup_comm (Ideal.span {LX - MvPolynomial.C a1}), ← sup_assoc]
    rw [heq_sup]
    exact Nat.eq_zero_of_le_zero (natDegree_cut_le_pred_scalar (r := 1) le_rfl hAS_le1 hLX_nAS)
  have hfin_A1S : Module.Finite BaseField (MvPolynomial (Fin (k + 1)) BaseField ⧸ (A1 ⊔ Ideal.span {jetCoeffAlgHom k SR_sep})) :=
    MvPolynomial.moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hA1S_dim0
  obtain ⟨t2, D1_Lt2, hnzd_Lt2⟩ := exists_t2_nzd_Lt k A1
  let Lt2 : MvPolynomial (Fin (k + 1)) BaseField :=
    ∑ j : Fin (k + 1), MvPolynomial.C (t2 ^ (j : ℕ)) * MvPolynomial.X j
  have hLt2_hom : Lt2.IsHomogeneous 1 := linEval_isHomogeneous k t2
  let I01 := SR ⊔ Ideal.span {MvPolynomial.X 0 - MvPolynomial.C a1}
  let I1 := satBy I01 SR_sep
  have hAss_fin : (associatedPrimes Poly4 (Poly4 ⧸ I1)).Finite := associatedPrimes.finite Poly4 (Poly4 ⧸ I1)
  let AssI1 : Finset (Ideal Poly4) := hAss_fin.toFinset
  obtain ⟨badA2_A, hbadA2_A⟩ := exists_scalar_avoiding_primes_scalar A1.minimalPrimesFinset
    (fun Q hQ => (Ideal.mem_minimalPrimesFinset.mp hQ).isPrime) Lt2 1
    (fun Q hQ h1 => (Ideal.mem_minimalPrimesFinset.mp hQ).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem Q h1 isUnit_one))
  let T0 := ∑ r ∈ Finset.range (k + 1),
    MvPolynomial.C ((t2 - xB) ^ r * ((r.factorial : ℕ) : BaseField)⁻¹) * clearedDeriv 2 R k r
  obtain ⟨badA2_I, hbadA2_I⟩ := exists_scalar_avoiding_primes_scalar AssI1
    (fun Q hQ => (hAss_fin.mem_toFinset.mp hQ).1) T0 (SR_sep ^ (2 * (k - 2) - 1))
    (fun Q hQ hpow =>
      not_mem_associatedPrimes_satBy I01 SR_sep (hAss_fin.mem_toFinset.mp hQ)
        ((hAss_fin.mem_toFinset.mp hQ).1.mem_of_pow_mem _ hpow))
  obtain ⟨a2, ha2_not, huS_A2⟩ := exists_scalar_making_unit A1 (jetCoeffAlgHom k SR_sep) Lt2 hfin_A1S (badA2_A ∪ badA2_I)
  have ha2_A : a2 ∉ badA2_A := fun h => ha2_not (Finset.mem_union_left _ h)
  have ha2_I : a2 ∉ badA2_I := fun h => ha2_not (Finset.mem_union_right _ h)
  let A2 := A1 ⊔ Ideal.span {Lt2 - MvPolynomial.C a2}
  have hA2_eq : A2 = A ⊔ Ideal.span {LX - MvPolynomial.C a1, Lt2 - MvPolynomial.C a2} := by
    dsimp only [A2, A1]; rw [sup_assoc, ← Ideal.span_union, Set.union_singleton, Set.pair_comm]
  have hA2_dim0 : (MvPolynomial.affineHilbertPolynomial A2).natDegree = 0 :=
    Nat.eq_zero_of_le_zero (natDegree_cut_le_pred_scalar (r := 1) le_rfl (le_of_eq hA1_dim1)
      (fun Q hQ => by simpa [mul_one] using hbadA2_A a2 ha2_A Q (Ideal.mem_minimalPrimesFinset.mpr hQ)))
  have hA1_ne_top : A1 ≠ ⊤ := fun htop => by
    rw [htop, MvPolynomial.affineHilbertPolynomial_top, Polynomial.natDegree_zero] at hA1_dim1; omega
  have hA1_le_A2 : MvPolynomial.affineDegree A1 ≤ MvPolynomial.affineDegree A2 :=
    (affineDegree_le_linear_cut_of_nzd hA1_ne_top hLt2_hom a2
      (by rw [hA1_dim1, hA2_dim0]) hnzd_Lt2 (by rw [hA1_dim1])).2
  have : Module.Finite BaseField (MvPolynomial (Fin (k + 1)) BaseField ⧸ A2) :=
    MvPolynomial.moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hA2_dim0
  have hA2_deg_eq : MvPolynomial.affineDegree A2 =
      (Module.finrank BaseField (MvPolynomial (Fin (k + 1)) BaseField ⧸ A2) : ℚ) :=
    MvPolynomial.affineDegree_eq_finrank A2
  have htay_reg : IsLeftRegular (Ideal.Quotient.mk I1 (taylorCutB 2 R k t2 a2)) := by
    intro u v huv
    dsimp only at huv
    have hsub0 : Ideal.Quotient.mk I1 (taylorCutB 2 R k t2 a2) * (u - v) = 0 := by rw [mul_sub, huv, sub_self]
    by_contra hne
    have hsub_ne : u - v ≠ 0 := sub_ne_zero.mpr hne
    have hzd : taylorCutB 2 R k t2 a2 ∈ ⋃ Q ∈ associatedPrimes Poly4 (Poly4 ⧸ I1), (Q : Set Poly4) := by
      rw [biUnion_associatedPrimes_eq_zero_divisors]
      exact ⟨u - v, hsub_ne, hsub0⟩
    obtain ⟨Q, hQ, hmem⟩ := Set.mem_iUnion₂.mp hzd
    exact hbadA2_I a2 ha2_I Q (hAss_fin.mem_toFinset.mpr hQ) hmem
  have hX0_reg : IsLeftRegular (Ideal.Quotient.mk SR (MvPolynomial.X 0 - MvPolynomial.C a1)) := by
    have : IsDomain (Poly4 ⧸ SR) := Ideal.Quotient.isDomain SR
    intro a b hab
    exact mul_left_cancel₀ (mt Ideal.Quotient.eq_zero_iff_mem.mp (hX0_not_SR a1)) hab
  have hdim_I01 : DimLE4 I01 1 := dimLE4_after_section hX0_reg hSR_dimLE
  have hdim_I1 : DimLE4 I1 1 := dimLE4_of_le (le_satBy I01 SR_sep) hdim_I01
  let I2 := I1 ⊔ Ideal.span {taylorCutB 2 R k t2 a2}
  have hdim_I2 : DimLE4 I2 0 := dimLE4_after_section htay_reg hdim_I1
  have hfin_I2 : Module.Finite BaseField (Poly4 ⧸ I2) := by
    by_cases htop : I2 = ⊤
    · rw [htop]; have : Subsingleton (Poly4 ⧸ (⊤ : Ideal Poly4)) := Ideal.Quotient.subsingleton_iff.mpr rfl
      infer_instance
    · have h0 := (dimLE4_iff_hilbert_le htop 0).mp hdim_I2
      rw [natDegree_affineHilbertPolynomial_ext5_eq] at h0
      exact MvPolynomial.moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero (Nat.eq_zero_of_le_zero h0)
  let cs2 : Fin 4 → Class4 := ![(P, 0), (P, 0), scaleClass4 (2 * k) (P, 0), UClass4]
  have hcs2_ch : ∀ i, Chamber4 (cs2 i).1 := fun i => by
    fin_cases i
    · exact hCh
    · exact hCh
    · exact chamber4_scale hCh (2 * k)
    · exact chamber4_U
  have hcs2_cov : CoversCoords4 cs2 := ⟨⟨0, hd1⟩, ⟨0, ht1, hw1, hd1⟩, ⟨0, hu1, ht1, hw1, hd1⟩, ⟨3, by simp [cs2, UClass4]⟩⟩
  have hX0_cap : HasCap4 (MvPolynomial.X 0 - MvPolynomial.C a1) (P, 0) :=
    hasCap4_sub (hasCap4_mono (leClass4_mk hd1 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) le_rfl) hasCap4_X_0) (hasCap4_C _ _)
  have htay_cap : HasCap4 (taylorCutB 2 R k t2 a2) (scaleClass4 (2 * k) (P, 0)) :=
    hasCap4_taylorCutB hCh 2 (Or.inr rfl) ⟨fun h => by omega, fun _ => hu1⟩ hRcap k hk3 t2 a2
  have hI2_deg : (Module.finrank BaseField (Poly4 ⧸ I2) : ℚ) ≤ (2 * k : ℚ) * (J4 P : ℚ) := by
    rw [← mixedDeg4_empty_eq_finrank hcs2_cov hdim_I2]
    have hcut2 := properCut4_poly4 cs2 I1 ∅ 2 (by decide) (by simpa using hdim_I1)
      (taylorCutB 2 R k t2 a2) (by simpa [cs2] using htay_cap) htay_reg
    have hsat := mixedDeg4_satBy_le hcs2_cov (S := {2}) (by simpa using hdim_I01) SR_sep
    have hcut1 := properCut4_poly4 cs2 SR {2} 1 (by decide) (by simpa using hSR_dimLE)
      (MvPolynomial.X 0 - MvPolynomial.C a1) (by simpa [cs2] using hX0_cap) hX0_reg
    have hsurf := mixedDeg4_staticSurfaceIdeal_le hcs2_ch hRirr hRZ (by simpa [cs2] using hRcap)
      (by simpa [cs2] using hasCap4_X_3)
    have hI4_eq : (I4 (cs2 0) (cs2 1) (cs2 2) (cs2 3) : ℚ) = (2 * k : ℚ) * (J4 P : ℚ) := by
      have h1 := I4_static_U P (2 * k)
      change (I4 (P, 0) (P, 0) (scaleClass4 (2 * k) (P, 0)) UClass4 : ℚ) = (2 * k : ℚ) * (J4 P : ℚ)
      exact_mod_cast h1
    have hset1 : insert (1 : Fin 4) ({2} : Finset (Fin 4)) = {1, 2} := by decide
    rw [hset1] at hcut1
    exact hcut2.trans (hsat.trans (hcut1.trans (hsurf.trans (le_of_eq hI4_eq))))
  have hfin_cmp : Module.finrank BaseField (MvPolynomial (Fin (k + 1)) BaseField ⧸ A2) ≤
      Module.finrank BaseField (Poly4 ⧸ I2) := by
    have h := hfin_cut2 a1 t2 a2 I1 (le_satBy I01 SR_sep) le_rfl (hA2_eq ▸ huS_A2) hfin_I2
    rwa [← hA2_eq] at h
  have hA_deg_le : MvPolynomial.affineDegree A ≤ (2 * k : ℚ) * (J4 P : ℚ) := by
    calc MvPolynomial.affineDegree A
        ≤ MvPolynomial.affineDegree A1 := hA_le_A1
      _ ≤ MvPolynomial.affineDegree A2 := hA1_le_A2
      _ = (Module.finrank BaseField (MvPolynomial (Fin (k + 1)) BaseField ⧸ A2) : ℚ) := hA2_deg_eq
      _ ≤ (Module.finrank BaseField (Poly4 ⧸ I2) : ℚ) := by exact_mod_cast hfin_cmp
      _ ≤ (2 * k : ℚ) * (J4 P : ℚ) := hI2_deg
  have hcnt := surface_family_count_poly hA_prime hA_dim ht hdegT
    (fun f hf => honA (liftPoly f) (hdegT f hf) (honSR f hf) (hsep f hf))
  have hk4_q : (4 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk4
  nlinarith [mul_le_mul_of_nonneg_right h4k_le (show (0 : ℚ) ≤ J4 P by linarith)]

private lemma graph_surface_curve_bound {w : I → K} {k : ℕ} (hk3 : 3 ≤ k) (hkp : k < p7000)
    {P : Cap4} (hd1 : 1 ≤ P.1)
    {R : Poly4} (hRirr : Irreducible R) (hRZ : IsZFree R) (hwt : TrueWeightLT R k p7000)
    (hBk1_in : numH 2 R (k - 1) ∉ staticSurfaceIdeal R)
    {C : Ideal Poly4} (hCm : (staticSurfaceIdeal R ⊔ Ideal.span {numH 2 R (k - 1)}).IsMinimalPrime C)
    (hC_dim1 : (MvPolynomial.affineHilbertPolynomial C).natDegree = 1)
    (hdimC : DimLE4 C 1) (hS_nC : sepH 2 R ∉ C) (hdeg1 : 1 ≤ curveDeg4 C (P, 0))
    (hflowC : ∀ f ∈ C, flowH 2 R f ∈ C)
    {T : Finset (Polynomial K)} (ht : (T : Set (Polynomial K)) ⊆ i4.close A7065 w)
    (hdegT : ∀ f ∈ T, (liftPoly f).natDegree ≤ k)
    (hsep : ∀ f ∈ T, MvPolynomial.eval (polyJetPoint (liftPoly f)) (sepH 2 R) ≠ 0) :
    ((T.filter fun f => C ≤ pointKer4 (polyJetPoint (liftPoly f))).card : ℚ) ≤ 3 * curveDeg4 C (P, 0) := by
  classical
  let SR_sep := sepH 2 R
  let T_C := T.filter fun f => C ≤ pointKer4 (polyJetPoint (liftPoly f))
  change (T_C.card : ℚ) ≤ 3 * curveDeg4 C (P, 0)
  by_cases hconstY : ∃ c0 : BaseField, MvPolynomial.X 0 - MvPolynomial.C c0 ∈ C
  · obtain ⟨c0, hc0⟩ := hconstY
    have hle1 : T_C.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro f1 hf1 f2 hf2
      have h1 : MvPolynomial.eval (polyJetPoint (liftPoly f1)) (MvPolynomial.X 0 - MvPolynomial.C c0) = 0 :=
        RingHom.mem_ker.mp ((Finset.mem_filter.mp hf1).2 hc0)
      have h2 : MvPolynomial.eval (polyJetPoint (liftPoly f2)) (MvPolynomial.X 0 - MvPolynomial.C c0) = 0 :=
        RingHom.mem_ker.mp ((Finset.mem_filter.mp hf2).2 hc0)
      simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero, polyJetPoint,
        Matrix.cons_val_zero] at h1 h2
      have hL : liftPoly f1 = liftPoly f2 :=
        IsFractionRing.injective (Polynomial L) BaseField (h1.trans h2.symm)
      exact Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL
    have hq : (T_C.card : ℚ) ≤ 1 := by exact_mod_cast hle1
    linarith
  · push Not at hconstY
    obtain ⟨A_L, hA_prime, hA_dim, hS_not_A, honA, hfin_cut1, _⟩ :=
      invariant_trajectory_char_p_poly hk3 hkp hRirr hRZ hwt hCm.isPrime
        (le_sup_left.trans hCm.1.2) hS_nC
        (hCm.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
        hflowC (Or.inl rfl) hC_dim1 (fun _ => hBk1_in)
    let xB : BaseField := algebraMap (Polynomial L) BaseField Polynomial.X
    let LX : MvPolynomial (Fin (k + 1)) BaseField :=
      ∑ j : Fin (k + 1), MvPolynomial.C (xB ^ (j : ℕ)) * MvPolynomial.X j
    let A := A_L.map (MvPolynomial.map (algebraMap L BaseField))
    have hLX_hom : LX.IsHomogeneous 1 := linEval_isHomogeneous k xB
    have hInf_B : Infinite BaseField := infinite_baseField
    have hAS_dim0 : (MvPolynomial.affineHilbertPolynomial (A ⊔ Ideal.span {jetCoeffAlgHom k SR_sep})).natDegree = 0 := by
      have hcut := (MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
        hA_prime hS_not_A (b := (jetCoeffAlgHom k SR_sep).totalDegree) le_rfl).1
      rw [show (MvPolynomial.affineHilbertPolynomial A).natDegree = 1 from hA_dim] at hcut
      dsimp only [A, SR_sep] at hcut ⊢; omega
    have hfin_AS : Module.Finite BaseField (MvPolynomial (Fin (k + 1)) BaseField ⧸ (A ⊔ Ideal.span {jetCoeffAlgHom k SR_sep})) :=
      MvPolynomial.moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hAS_dim0
    obtain ⟨bad1, hbad1⟩ := exists_scalar_avoiding_primes_scalar ({A} : Finset _)
      (fun Q hQ => by rw [Finset.mem_singleton.mp hQ]; exact hA_prime) LX 1
      (fun Q hQ h1 => by rcases Finset.mem_singleton.mp hQ with rfl; exact hA_prime.ne_top (Ideal.eq_top_of_isUnit_mem A h1 isUnit_one))
    obtain ⟨a1, ha1_not, huS_A1⟩ := exists_scalar_making_unit A (jetCoeffAlgHom k SR_sep) LX hfin_AS bad1
    have hLX_nA : LX - MvPolynomial.C a1 ∉ A := by
      simpa [mul_one] using hbad1 a1 ha1_not A (Finset.mem_singleton_self _)
    obtain ⟨D1_LX, hnzd_LX⟩ := mccoy_nzd_LX k A_L
    let A1 := A ⊔ Ideal.span {LX - MvPolynomial.C a1}
    have hA1_dim0 : (MvPolynomial.affineHilbertPolynomial A1).natDegree = 0 := by
      have hdeg1 : (LX - MvPolynomial.C a1).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_sub _ _).trans (max_le hLX_hom.totalDegree_le (by simp))
      have hcut := (MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
        hA_prime hLX_nA hdeg1).1
      rw [show (MvPolynomial.affineHilbertPolynomial A).natDegree = 1 from hA_dim] at hcut
      dsimp only [A1, A]; omega
    have hA_le_A1 : MvPolynomial.affineDegree A ≤ MvPolynomial.affineDegree A1 :=
      (affineDegree_le_linear_cut_of_nzd hA_prime.ne_top hLX_hom a1
        (by rw [hA_dim, hA1_dim0]) hnzd_LX (by rw [hA_dim])).2
    have : Module.Finite BaseField (MvPolynomial (Fin (k + 1)) BaseField ⧸ A1) :=
      MvPolynomial.moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hA1_dim0
    let I1 := C ⊔ Ideal.span {MvPolynomial.X 0 - MvPolynomial.C a1}
    have hX0_reg : IsLeftRegular (Ideal.Quotient.mk C (MvPolynomial.X 0 - MvPolynomial.C a1)) := by
      have := hCm.isPrime
      have : IsDomain (Poly4 ⧸ C) := Ideal.Quotient.isDomain C
      intro a b hab
      exact mul_left_cancel₀ (mt Ideal.Quotient.eq_zero_iff_mem.mp (hconstY a1)) hab
    have hdim_I1 : DimLE4 I1 0 := dimLE4_after_section hX0_reg hdimC
    have hfin_I1 : Module.Finite BaseField (Poly4 ⧸ I1) := by
      by_cases htop : I1 = ⊤
      · rw [htop]; have : Subsingleton (Poly4 ⧸ (⊤ : Ideal Poly4)) := Ideal.Quotient.subsingleton_iff.mpr rfl
        infer_instance
      · have h0 := (dimLE4_iff_hilbert_le htop 0).mp hdim_I1
        rw [natDegree_affineHilbertPolynomial_ext5_eq] at h0
        exact MvPolynomial.moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero (Nat.eq_zero_of_le_zero h0)
    let cs0 : Fin 4 → Class4 := ![(P, 0), unitClass4, unitClass4, unitClass4]
    have hcs0_cov : CoversCoords4 cs0 := coversCoords4_of_unit (i := 1) (by simp [cs0, leClass4, leCap4, unitClass4, unitCap4])
    have hX0_cap : HasCap4 (MvPolynomial.X 0 - MvPolynomial.C a1) (P, 0) :=
      hasCap4_sub (hasCap4_mono (leClass4_mk hd1 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) le_rfl) hasCap4_X_0) (hasCap4_C _ _)
    have hI1_deg : (Module.finrank BaseField (Poly4 ⧸ I1) : ℚ) ≤ curveDeg4 C (P, 0) := by
      rw [← mixedDeg4_empty_eq_finrank hcs0_cov hdim_I1]
      have hcut1 := properCut4_poly4 cs0 C ∅ 0 (by decide) (by simpa using hdimC)
        (MvPolynomial.X 0 - MvPolynomial.C a1) (by simpa [cs0] using hX0_cap) hX0_reg
      simpa [cs0, curveDeg4] using hcut1
    have hA_deg_le : MvPolynomial.affineDegree A ≤ curveDeg4 C (P, 0) := by
      calc MvPolynomial.affineDegree A
          ≤ MvPolynomial.affineDegree A1 := hA_le_A1
        _ = (Module.finrank BaseField (MvPolynomial (Fin (k + 1)) BaseField ⧸ A1) : ℚ) :=
            MvPolynomial.affineDegree_eq_finrank A1
        _ ≤ (Module.finrank BaseField (Poly4 ⧸ I1) : ℚ) := by exact_mod_cast hfin_cut1 a1 huS_A1 hfin_I1
        _ ≤ curveDeg4 C (P, 0) := hI1_deg
    have hcnt := curve_family_count_poly hA_prime (le_of_eq hA_dim)
      (fun f hf => ht (Finset.mem_filter.mp hf).1)
      (fun f hf => hdegT f (Finset.mem_filter.mp hf).1)
      (fun f hf => honA (liftPoly f) (hdegT f (Finset.mem_filter.mp hf).1)
        (Finset.mem_filter.mp hf).2 (hsep f (Finset.mem_filter.mp hf).1))
    linarith

private lemma graph_surface_case_notin {w : I → K} {k : ℕ} (hk4 : 4 ≤ k) (hkp : k < p7000)
    {P : Cap4} (hCh : Chamber4 P) (hd1 : 1 ≤ P.1) (ht1 : 1 ≤ P.2.1) (hu1 : 1 ≤ P.2.2.1)
    (hw2 : 2 ≤ P.2.2.2) (hw1 : 1 ≤ P.2.2.2)
    (hJ4_pos : (1 : ℚ) ≤ (J4 P : ℚ)) (h4k_le : (4 * k : ℚ) ≤ (Cstat k : ℚ))
    {R : Poly4} (hRirr : Irreducible R) (hRZ : IsZFree R) (hRcap : HasCap4 R (P, 0))
    (hwt : TrueWeightLT R k p7000)
    (hSR_prime : (staticSurfaceIdeal R).IsPrime)
    (hSR_dim : (MvPolynomial.affineHilbertPolynomial (staticSurfaceIdeal R)).natDegree = 2)
    (hSR_dimLE : DimLE4 (staticSurfaceIdeal R) 2)
    (hS_not_SR : sepH 2 R ∉ staticSurfaceIdeal R)
    (hBk1_in : numH 2 R (k - 1) ∉ staticSurfaceIdeal R)
    (hBk1_cap : HasCap4 (numH 2 R (k - 1)) (scaleClass4 (2 * (k - 1)) (P, 0)))
    {T : Finset (Polynomial K)} (ht : (T : Set (Polynomial K)) ⊆ i4.close A7065 w)
    (hdegT : ∀ f ∈ T, (liftPoly f).natDegree ≤ k)
    (honR : ∀ f ∈ T, MvPolynomial.eval (polyJetPoint (liftPoly f)) R = 0)
    (hsep : ∀ f ∈ T, MvPolynomial.eval (polyJetPoint (liftPoly f)) (sepH 2 R) ≠ 0) :
    (T.card : ℚ) ≤ 4 * (Cstat k : ℚ) * (J4 P : ℚ) +
      ((k : ℚ) + 1) * (k : ℚ) * (mix P : ℚ) := by
  classical
  have hk3 : 3 ≤ k := by omega
  let SR := staticSurfaceIdeal R
  let SR_sep := sepH 2 R
  let Bk1 := numH 2 R (k - 1)
  let j := k - 2
  have hj' : j + 1 = k - 1 := by omega
  let bad := fun f : Polynomial K => exceptionalScalar R j (polyJetPoint (liftPoly f))
  let T_good := T.filter fun f => ¬ bad f
  let T_bad := T.filter bad
  have hTE : (T.card : ℚ) = (T_bad.card : ℚ) + (T_good.card : ℚ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := T) (p := bad)).symm
  have hTg : T_good ⊆ T := Finset.filter_subset _ _
  have hcnt := graph_count_poly hk4 hkp hCh hu1 hRirr hRcap hS_not_SR hBk1_in
    (fun f hf => ht (hTg hf)) (fun f hf => hdegT f (hTg hf))
    (fun f hf => honR f (hTg hf)) (fun f hf => hsep f (hTg hf))
    (fun f hf => (Finset.mem_filter.mp hf).2)
  rw [hTE]
  refine add_le_add ?_ hcnt
  let Jb := SR ⊔ Ideal.span {Bk1}
  let Tb := Jb.minimalPrimesFinset.filter fun C => ∀ f ∈ C, flowH 2 R f ∈ C
  have hcov : T_bad ⊆ Tb.biUnion fun C => T.filter fun f => C ≤ pointKer4 (polyJetPoint (liftPoly f)) := by
    intro f hf
    obtain ⟨hf', C, hCm, hflow, hpt⟩ := Finset.mem_filter.mp hf
    rw [oldLocus, hj'] at hCm
    exact Finset.mem_biUnion.mpr ⟨C, Finset.mem_filter.mpr
      ⟨Ideal.mem_minimalPrimesFinset.mpr hCm, hflow⟩, Finset.mem_filter.mpr ⟨hf', hpt⟩⟩
  have hcard_le : (T_bad.card : ℚ) ≤
      ∑ C ∈ Tb, ((T.filter fun f => C ≤ pointKer4 (polyJetPoint (liftPoly f))).card : ℚ) := by
    exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  let wC := fun _ : Ideal Poly4 => (1 : ℕ)
  let cs1 : Fin 4 → Class4 := ![(P, 0), (P, 0), scaleClass4 (2 * (k - 1)) (P, 0), UClass4]
  have hcs1_ch : ∀ i, Chamber4 (cs1 i).1 := fun i => by
    fin_cases i
    · exact hCh
    · exact hCh
    · exact chamber4_scale hCh (2 * (k - 1))
    · exact chamber4_U
  have hcs1_cov : CoversCoords4 cs1 := ⟨⟨0, hd1⟩, ⟨0, ht1, hw1, hd1⟩, ⟨0, hu1, ht1, hw1, hd1⟩, ⟨3, by simp [cs1, UClass4]⟩⟩
  have hdiv := divisorBound4_poly4 hcs1_cov SR {1} 2 hSR_prime (by decide) (by simpa using hSR_dimLE)
    Bk1 (by simpa [cs1] using hBk1_cap) hBk1_in Tb id wC (Set.injOn_id _)
    (fun C hC => by
      have hCm : Jb.IsMinimalPrime C := Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hC).1
      exact ⟨hCm, one_le_lengthAt4 hCm⟩)
  have hsurf := mixedDeg4_staticSurfaceIdeal_le hcs1_ch hRirr hRZ (by simpa [cs1] using hRcap)
    (by simpa [cs1] using hasCap4_X_3)
  have hI4_eq : (I4 (cs1 0) (cs1 1) (cs1 2) (cs1 3) : ℚ) = ((2 * (k - 1) : ℕ) : ℚ) * (J4 P : ℚ) := by
    have h1 := I4_static_U P (2 * (k - 1))
    change (I4 (P, 0) (P, 0) (scaleClass4 (2 * (k - 1)) (P, 0)) UClass4 : ℚ) = ((2 * (k - 1) : ℕ) : ℚ) * (J4 P : ℚ)
    exact_mod_cast h1
  have hsum_w : ∑ C ∈ Tb, (wC C : ℚ) * curveDeg4 C (P, 0) ≤ ((2 * (k - 1) : ℕ) : ℚ) * (J4 P : ℚ) := by
    have h1 : ∑ C ∈ Tb, (wC C : ℚ) * mixedDeg4 cs1 C {1} = ∑ C ∈ Tb, (wC C : ℚ) * curveDeg4 C (P, 0) := by
      refine Finset.sum_congr rfl fun C hC => ?_
      have hCm := Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hC).1
      have hcut := natDegree_ext5_principalCut hSR_prime hBk1_in hCm
      rw [natDegree_affineHilbertPolynomial_ext5_eq SR, hSR_dim] at hcut
      have hdimC : DimLE4 C 1 := (dimLE4_iff_hilbert_le hCm.isPrime.ne_top 1).mpr (by omega)
      rw [mixedDeg4_curve_eq_curveDeg4_at hdimC hcs1_ch (i := 1) (by
        simp only [cs1, Equiv.swap_apply_def, Fin.reduceEq, ite_true, ite_false, leClass4, leCap4,
          addClass4, addCap4, unitClass4, unitCap4, UClass4, scaleClass4, scaleCap4,
          Matrix.cons_val_zero, Matrix.cons_val]
        have h2k1 : 1 ≤ 2 * (k - 1) := by omega
        refine ⟨⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩, by omega⟩)]; rfl
    simp only [id_eq] at hdiv
    rw [h1] at hdiv
    have hset : insert (2 : Fin 4) ({1} : Finset (Fin 4)) = {1, 2} := by decide
    rw [hset] at hdiv
    exact hdiv.trans (hsurf.trans (le_of_eq hI4_eq))
  refine hcard_le.trans ?_
  calc ∑ C ∈ Tb, ((T.filter fun f => C ≤ pointKer4 (polyJetPoint (liftPoly f))).card : ℚ)
      ≤ ∑ C ∈ Tb, (3 : ℚ) * ((wC C : ℚ) * curveDeg4 C (P, 0)) := by
        refine Finset.sum_le_sum fun C hC => ?_
        have hCm : Jb.IsMinimalPrime C := Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hC).1
        have hcut := natDegree_ext5_principalCut hSR_prime hBk1_in hCm
        rw [natDegree_affineHilbertPolynomial_ext5_eq SR, hSR_dim] at hcut
        have hC_dim1 : (MvPolynomial.affineHilbertPolynomial C).natDegree = 1 := by
          rw [natDegree_affineHilbertPolynomial_ext5_eq C] at hcut; omega
        have hdimC : DimLE4 C 1 := (dimLE4_iff_hilbert_le hCm.isPrime.ne_top 1).mpr
          (by rw [natDegree_affineHilbertPolynomial_ext5_eq]; omega)
        have hnd0 : ¬ DimLE4 C 0 := fun h0 => by
          have := (dimLE4_iff_hilbert_le hCm.isPrime.ne_top 0).mp h0
          rw [natDegree_affineHilbertPolynomial_ext5_eq] at this; omega
        let T_C := T.filter fun f => C ≤ pointKer4 (polyJetPoint (liftPoly f))
        by_cases hemp : T_C = ∅
        · change (T_C.card : ℚ) ≤ _
          rw [hemp, Finset.card_empty, Nat.cast_zero]
          exact mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (mixedDeg4_nonneg _ C {0} (by simpa using hdimC)))
        · obtain ⟨f0, hf0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
          have hS_nC : SR_sep ∉ C := fun hSC =>
            hsep f0 (Finset.mem_filter.mp hf0).1 (RingHom.mem_ker.mp ((Finset.mem_filter.mp hf0).2 hSC))
          have hdeg1 : 1 ≤ curveDeg4 C (P, 0) := by
            have hJ0 : 1 ≤ curveDeg4 C J0Class4 :=
              one_le_curveDeg4_J0_of_vertical hCm.isPrime hdimC hnd0 (Finset.mem_filter.mp hf0).2 (by
                have hX3 : MvPolynomial.X 3 ∈ C :=
                  hCm.1.2 (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
                simpa [polyJetPoint] using hX3)
            exact hJ0.trans (curveDeg4_mono hdimC chamber4_J0 hCh (leClass4_mk hd1 ht1 hu1 hw2 le_rfl))
          have hw : (wC C : ℚ) = 1 := by simp [wC]
          rw [hw, one_mul]
          have hflowC := (Finset.mem_filter.mp hC).2
          exact graph_surface_curve_bound hk3 hkp hd1 hRirr hRZ hwt hBk1_in hCm hC_dim1 hdimC hS_nC hdeg1 hflowC ht hdegT hsep
    _ = (3 : ℚ) * ∑ C ∈ Tb, (wC C : ℚ) * curveDeg4 C (P, 0) := (Finset.mul_sum _ _ _).symm
    _ ≤ (3 : ℚ) * (((2 * (k - 1) : ℕ) : ℚ) * (J4 P : ℚ)) := mul_le_mul_of_nonneg_left hsum_w (by positivity)
    _ ≤ 4 * (Cstat k : ℚ) * (J4 P : ℚ) := by
        have hle : ((2 * (k - 1) : ℕ) : ℚ) ≤ (2 * k : ℚ) := by
          exact_mod_cast (show 2 * (k - 1) ≤ 2 * k by omega)
        nlinarith [mul_le_mul_of_nonneg_right h4k_le (show (0 : ℚ) ≤ J4 P by linarith),
          mul_le_mul_of_nonneg_right hle (show (0 : ℚ) ≤ J4 P by linarith)]

private theorem graph_surface_reg_scalar_of_k {w : I → K} {k : ℕ} (hk4 : 4 ≤ k) (hkp : k < p7000)
    {P : Cap4} (hCh : Chamber4 P) (hu1 : 1 ≤ P.2.2.1) (hPlt : P.1 < p7000)
    {R : Poly4} (hRirr : Irreducible R) (hRcap : HasCap4 R (P, 0))
    (hRE : 1 ≤ R.degreeOf 2) (hwt : TrueWeightLT R k p7000)
    {T : Finset (Polynomial K)}
    (ht : (T : Set (Polynomial K)) ⊆ i4.close A7065 w)
    (hdegT : ∀ f ∈ T, (liftPoly f).natDegree ≤ k)
    (honR : ∀ f ∈ T, MvPolynomial.eval (polyJetPoint (liftPoly f)) R = 0)
    (hsep : ∀ f ∈ T, MvPolynomial.eval (polyJetPoint (liftPoly f)) (sepH 2 R) ≠ 0) :
    (T.card : ℚ) ≤ 4 * (Cstat k : ℚ) * (J4 P : ℚ) +
      ((k : ℚ) + 1) * (k : ℚ) * (mix P : ℚ) := by
  classical
  have hk3 : 3 ≤ k := by omega
  have hRZ : IsZFree R := isZFree_of_hasCap4 hRcap
  have hd1 : 1 ≤ P.1 := by rcases P with ⟨d, t, u, w0⟩; unfold Chamber4 at hCh; dsimp only at hu1 hCh ⊢; omega
  have ht1 : 1 ≤ P.2.1 := by rcases P with ⟨d, t, u, w0⟩; unfold Chamber4 at hCh; dsimp only at hu1 hCh ⊢; omega
  have hw2 : 2 ≤ P.2.2.2 := by rcases P with ⟨d, t, u, w0⟩; unfold Chamber4 at hCh; dsimp only at hu1 hCh ⊢; omega
  have hw1 : 1 ≤ P.2.2.2 := by omega
  have hJ4_pos : (1 : ℚ) ≤ (J4 P : ℚ) := by
    have hle : leCap4 ray3 P := ⟨hd1, ht1, hu1, hw2⟩
    have hmono := J4_mono chamber4_ray3 hCh hle
    have hray3 : J4 ray3 = 1 := by decide
    rw [hray3] at hmono
    exact_mod_cast hmono
  have h4k_le : (4 * k : ℚ) ≤ (Cstat k : ℚ) := by
    have : 4 * k ≤ Cstat k := le_max_left _ _
    exact_mod_cast this
  obtain ⟨hSR_prime, hSR_dim, hSR_dimLE, _⟩ := staticSurfaceIdeal_isPrime_and_dim hRirr hRZ
  let SR := staticSurfaceIdeal R
  let SR_sep := sepH 2 R
  have hS_not_SR : SR_sep ∉ SR := by
    have hRdeg2_lt : R.degreeOf 2 < p7000 := by
      have hle : R.degreeOf 2 ≤ P.2.2.1 := by
        rw [MvPolynomial.degreeOf_eq_sup]; apply Finset.sup_le; intro m hm; exact (hRcap m hm).2.1
      have : P.2.2.1 ≤ P.1 := by rcases P with ⟨d, t, u, w0⟩; unfold Chamber4 at hCh; dsimp only at *; omega
      omega
    have hcharB : CharP BaseField p7000 := by
      have hK : CharP K p7000 := by unfold p7000; infer_instance
      have hL : CharP L p7000 := charP_of_injective_algebraMap (algebraMap K L).injective p7000
      have hLP : CharP (Polynomial L) p7000 := inferInstance
      exact charP_of_injective_algebraMap (IsFractionRing.injective (Polynomial L) BaseField) p7000
    have hp2_ne : MvPolynomial.pderiv 2 R ≠ 0 := by
      have hne_s : R.support.Nonempty := MvPolynomial.support_nonempty.mpr hRirr.ne_zero
      obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup' hne_s (fun m : Fin 4 →₀ ℕ => m 2)
      have hm2 : m 2 = R.degreeOf 2 := by rw [MvPolynomial.degreeOf_eq_sup, ← Finset.sup'_eq_sup hne_s]; exact hmax.symm
      intro h0
      have hc := congrArg (fun p : Poly4 => p.coeff (m - Finsupp.single 2 1)) h0
      rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_pderiv] at hc
      have hsub : m - Finsupp.single 2 1 + Finsupp.single 2 1 = m := by
        ext j; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hj : (2 : Fin 4) = j
        · subst hj; rw [ite_eq_left rfl]; omega
        · rw [ite_eq_right hj]; omega
      rw [hsub] at hc
      have hm2_cast : ((m 2 : ℕ) : BaseField) ≠ 0 := by
        intro hz
        have hdvd := (CharP.cast_eq_zero_iff BaseField p7000 (m 2)).mp hz
        have := Nat.le_of_dvd (by omega) hdvd; omega
      have hne_m : R.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
      have hmul0 : R.coeff m * (((m - Finsupp.single (2 : Fin 4) 1 : Fin 4 →₀ ℕ) 2 + 1 : ℕ) : BaseField) = 0 := by
        simpa using hc
      have hstep : (m - Finsupp.single (2 : Fin 4) 1 : Fin 4 →₀ ℕ) 2 + 1 = m 2 := by simp; omega
      rw [hstep] at hmul0
      exact (mul_eq_zero.mp hmul0).elim hne_m hm2_cast
    have hS_ne : SR_sep ≠ 0 := by
      dsimp only [SR_sep, sepH]; rw [ite_eq_right (by decide)]
      intro h0
      have := congrArg (MvPolynomial.C (2 : BaseField) * ·) h0
      rw [mul_zero, ← mul_assoc, ← map_mul, mul_inv_cancel₀ two_ne_zero_baseField, map_one, one_mul] at this
      exact hp2_ne this
    have hS_deg2 : SR_sep.degreeOf 2 < R.degreeOf 2 := by
      rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_lt_iff (show (0 : ℕ) < R.degreeOf 2 by omega)]
      intro m hm
      dsimp only [SR_sep, sepH] at hm; rw [ite_eq_right (by decide)] at hm
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_pderiv] at hm
      have hmem : m + Finsupp.single 2 1 ∈ R.support := MvPolynomial.mem_support_iff.mpr fun h0 => hm (by simp [h0])
      have hle : (m + Finsupp.single (2 : Fin 4) 1 : Fin 4 →₀ ℕ) 2 ≤ R.degreeOf 2 := by
        rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 2) hmem
      simp at hle; omega
    intro hS_in
    let ev3 : Poly4 →ₐ[BaseField] Poly4 := MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 0]
    have hev3_zf : ∀ f : Poly4, IsZFree f → ev3 f = f := fun f hf => ev3_zfree_fixed f hf
    dsimp only [SR] at hS_in
    rw [staticSurfaceIdeal, Ideal.mem_span_pair] at hS_in
    obtain ⟨a, b, hab⟩ := hS_in
    have hdiv := congrArg ev3 hab
    rw [hev3_zf SR_sep (isZFree_sepH 2 hRZ), map_add, map_mul, map_mul, hev3_zf R hRZ,
      show ev3 (MvPolynomial.X 3) = 0 by simp [ev3], mul_zero, add_zero] at hdiv
    have ha_ne : ev3 a ≠ 0 := fun h0 => hS_ne (by rw [← hdiv, h0, zero_mul])
    have hmul := MvPolynomial.degreeOf_mul_eq (n := (2 : Fin 4)) ha_ne hRirr.ne_zero
    rw [hdiv] at hmul; omega
  have honSR : ∀ f ∈ T, SR ≤ pointKer4 (polyJetPoint (liftPoly f)) := fun f hf => by
    dsimp only [SR]
    rw [staticSurfaceIdeal, Ideal.span_le]
    rintro _ (rfl | rfl)
    · exact RingHom.mem_ker.mpr (honR f hf)
    · exact RingHom.mem_ker.mpr (by simp [polyJetPoint])
  let Bk1 := numH 2 R (k - 1)
  have hBk1_cap : HasCap4 Bk1 (scaleClass4 (2 * (k - 1)) (P, 0)) := by
    rcases P with ⟨d, t, u, w0⟩
    dsimp only at hd1 ht1 hu1 hw1
    exact hasCap4_mono
      (leClass4_mk
        (by
          dsimp only [scaleClass4, scaleCap4]
          have h1 : 2 * (k - 1) - 1 ≤ 2 * (k - 1) := by omega
          exact Nat.mul_le_mul_right d h1)
        (by
          dsimp only [scaleClass4, scaleCap4]
          have h1 : (2 * (k - 1) - 1) + 1 = 2 * (k - 1) := by omega
          nlinarith)
        (by
          dsimp only [scaleClass4, scaleCap4]
          have h1 : (2 * (k - 1) - 1) + 1 = 2 * (k - 1) := by omega
          nlinarith)
        (by
          dsimp only [scaleClass4, scaleCap4]
          have h1 : (2 * (k - 1) - 1) + 1 = 2 * (k - 1) := by omega
          nlinarith) le_rfl)
      (hasCap4_numH_2 hd1 ht1 hu1 hw1 hRcap (k - 1) (by omega))
  have hmpos : 0 ≤ (mix P : ℚ) := by
    have hn : (0 : ℚ) ≤ M4 P P ray3 := by exact_mod_cast M4_nonneg hCh hCh chamber4_ray3
    unfold mix
    push_cast
    linarith
  have hmix : 0 ≤ ((k : ℚ) + 1) * k * (mix P : ℚ) := by positivity
  by_cases hBk1_in : Bk1 ∈ SR
  · exact graph_surface_case_in hk4 hkp hCh hd1 ht1 hu1 hw1 hJ4_pos h4k_le hmix
      hRirr hRZ hRcap hRE hwt hSR_prime hSR_dim hSR_dimLE hS_not_SR hBk1_in ht hdegT honSR hsep
  · exact graph_surface_case_notin hk4 hkp hCh hd1 ht1 hu1 hw2 hw1 hJ4_pos h4k_le
      hRirr hRZ hRcap hwt hSR_prime hSR_dim hSR_dimLE hS_not_SR hBk1_in hBk1_cap ht hdegT honR hsep

/-- Master `GraphSurface7044` regular surface bound for scalar list decoding at `k = 131,071`, `A = 178,808`. -/
private theorem graph_surface_reg_scalar {w : I → K} {P : Cap4}
    (hCh : Chamber4 P) (hu1 : 1 ≤ P.2.2.1) (hPlt : P.1 < p7000)
    {R : Poly4} (hRirr : Irreducible R) (hRcap : HasCap4 R (P, 0))
    (hRE : 1 ≤ R.degreeOf 2) (hwt : TrueWeightLT R b7000 p7000)
    {T : Finset (Polynomial K)}
    (ht : (T : Set (Polynomial K)) ⊆ i4.close A7065 w)
    (honR : ∀ f ∈ T, MvPolynomial.eval (polyJetPoint (liftPoly f)) R = 0)
    (hsep : ∀ f ∈ T, MvPolynomial.eval (polyJetPoint (liftPoly f)) (sepH 2 R) ≠ 0) :
    (T.card : ℚ) ≤ 4 * (Cstat b7000 : ℚ) * (J4 P : ℚ) +
      ((b7000 : ℚ) + 1) * (b7000 : ℚ) * (mix P : ℚ) :=
  graph_surface_reg_scalar_of_k (by decide) (by decide) hCh hu1 hPlt hRirr hRcap hRE hwt ht
    (fun _ hf => liftPoly_natDegree_le (ht hf)) honR hsep

set_option backward.isDefEq.respectTransparency true

private theorem small_equation_weighted_7065 (w : i4.Node → i4.K) :
    ∃ Q : P5_8.Equation, i4.ato small7065 Q ∧
      PolynomialDifferential.differentialWeightedDegree i4.N Q < p7000 ∧
      ∀ f ∈ i4.close A7065 w, PolynomialDifferential.differentialSpecialization Q f = 0 := by
  have hs : i4.Rz small7065 := small7065_shape
  have hw : small7065.m ≤ small7065.m * A7065 - i4.N * small7065.B := by decide
  have silent : i4.axY small7065 1142 := by
    intro x hx hq
    have hb : x.q ≤ 1141 := (small7065Core_shape.support x hx).1
    omega
  have hrank := (a9M.proof A7065 small7065 1142 hs hw le_rfl silent).trans prefix_bound_small7065
  have hr := (cw9.proof A7065 small7065 hs hw w).trans (Nat.mul_le_mul_left i4.n hrank)
  have hdim := i4.cqa A7065 small7065 hs hw
  have hc : small7065.E.card = 33008815 := moments_small7065.1
  have hq : (∑ j ∈ small7065.E, j.q) = 21792288525 := moments_small7065.2.1
  have hv : (∑ j ∈ small7065.E, j.v) = 7927577020 := moments_small7065.2.2
  have hm : small7065.m = 838 := rfl
  have surplus : i4.n * 7971748597 + i4.N * (∑ j ∈ small7065.E, j.q) <
      small7065.m * A7065 * small7065.E.card + ∑ j ∈ small7065.E, j.v := by
    rw [hc, hq, hv, hm]; decide +kernel
  rw [← hdim] at surplus
  obtain ⟨Q, hQ, hwt, hlocal⟩ := i4.interpolant hs hw w (hr.trans_lt (Nat.lt_of_add_lt_add_right surplus))
  have hwt_p : PolynomialDifferential.differentialWeightedDegree i4.N Q < p7000 :=
    hwt.trans (by rw [hm]; decide)
  exact ⟨Q, hQ, hwt_p, i4.specializes (A := A7065) (s := small7065) (w := w) hwt hlocal⟩

/-! ### Bridge from `P5_8.Equation` (`DifferentialPolynomial K 2`) to `Poly4` -/

private def jetVarEquiv : PolynomialDifferential.JetVariable 2 ≃ Fin 4 where
  toFun
    | none => 3
    | some 0 => 0
    | some 1 => 1
    | some 2 => 2
  invFun
    | 0 => some 0
    | 1 => some 1
    | 2 => some 2
    | 3 => none
  left_inv := by rintro (_ | i); rfl; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def eqToL4 : P5_8.Equation →+* MvPolynomial (Fin 4) L :=
  (MvPolynomial.rename jetVarEquiv).toRingHom.comp (MvPolynomial.map (algebraMap K L))

private def eqToPoly4 : P5_8.Equation →+* Poly4 :=
  embedL4.comp eqToL4

private lemma isZFree_eqToPoly4 (G : P5_8.Equation) : IsZFree (eqToPoly4 G) :=
  isZFree_embedL4 (eqToL4 G)

private lemma embedL4_injective : Function.Injective embedL4 := by
  let φ : MvPolynomial (Fin 4) L →+* MvPolynomial (Fin 3) (Polynomial L) :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp Polynomial.C)
      ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.C Polynomial.X]
  let ψ : MvPolynomial (Fin 3) (Polynomial L) →+* Poly4 :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap (Polynomial L) BaseField))
      ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2]
  have hcomp : embedL4 = ψ.comp φ := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [embedL4, ψ, φ]; rfl
    · intro i; fin_cases i <;> simp [embedL4, ψ, φ]
  have hψ_inj : Function.Injective ψ := by
    let ψ_map : MvPolynomial (Fin 3) (Polynomial L) →+* MvPolynomial (Fin 3) BaseField :=
      MvPolynomial.map (algebraMap (Polynomial L) BaseField)
    let emb34 : MvPolynomial (Fin 3) BaseField →+* Poly4 :=
      (MvPolynomial.rename (![0, 1, 2] : Fin 3 → Fin 4)).toRingHom
    have hψ_eq : ψ = emb34.comp ψ_map := by
      apply MvPolynomial.ringHom_ext
      · intro p; simp [ψ, emb34, ψ_map]
      · intro i; fin_cases i <;> simp [ψ, emb34, ψ_map]
    rw [hψ_eq]
    have hren_inj : Function.Injective (![0, 1, 2] : Fin 3 → Fin 4) := by
      intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
    exact (MvPolynomial.rename_injective _ hren_inj).comp
      (MvPolynomial.map_injective _ (IsFractionRing.injective (Polynomial L) BaseField))
  have hφ_inj : Function.Injective φ := by
    let back : MvPolynomial (Fin 3) (Polynomial L) →+* MvPolynomial (Fin 4) L :=
      MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 3))
        ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2]
    have hleft : ∀ p : MvPolynomial (Fin 4) L, back (φ p) = p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c => simp [φ, back]
      | add a b ha hb => rw [map_add, map_add, ha, hb]
      | mul_X a i ha =>
        rw [map_mul, map_mul, ha]; refine congrArg (_ * ·) ?_
        fin_cases i <;> simp [φ, back]
    exact Function.LeftInverse.injective hleft
  rw [hcomp]
  exact hψ_inj.comp hφ_inj

private lemma eqToPoly4_injective : Function.Injective eqToPoly4 :=
  embedL4_injective.comp
    ((MvPolynomial.rename_injective _ jetVarEquiv.injective).comp
      (MvPolynomial.map_injective _ (algebraMap K L).injective))

private lemma eval_polyJetPoint_eqToPoly4 (G : P5_8.Equation) (f : Polynomial K) :
    MvPolynomial.eval (polyJetPoint (liftPoly f)) (eqToPoly4 G) =
      algebraMap (Polynomial L) BaseField (liftPoly (PolynomialDifferential.differentialSpecialization G f)) := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    simp only [eqToPoly4, eqToL4, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.map_C, MvPolynomial.rename_C, embedL4, MvPolynomial.eval₂Hom_C,
      MvPolynomial.eval_C, PolynomialDifferential.differentialSpecialization_C, liftPoly,
      Polynomial.map_C]
    rfl
  | add p q hp hq =>
    dsimp only [PolynomialDifferential.differentialSpecialization, liftPoly] at hp hq ⊢
    rw [map_add, map_add, map_add, Polynomial.map_add, map_add, hp, hq]
  | mul_X p v hp =>
    dsimp only [PolynomialDifferential.differentialSpecialization, liftPoly] at hp ⊢
    rw [map_mul, map_mul, map_mul, Polynomial.map_mul, map_mul, hp]
    refine congrArg (_ * ·) ?_
    cases v with
    | none =>
      simp only [eqToPoly4, eqToL4, jetVarEquiv, embedL4, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, Equiv.coe_fn_mk, MvPolynomial.map_X, MvPolynomial.rename_X,
        MvPolynomial.eval₂Hom_X', Matrix.cons_val, MvPolynomial.eval_C]
      have hvar : (PolynomialDifferential.differentialSpecializationHom (d := 2) f)
          (MvPolynomial.X (none : PolynomialDifferential.JetVariable 2)) = Polynomial.X := by
        simp [PolynomialDifferential.differentialSpecializationHom]
      rw [hvar, Polynomial.map_X]
    | some j =>
      fin_cases j
      · change MvPolynomial.eval (polyJetPoint (Polynomial.map (algebraMap K L) f))
            (eqToPoly4 (MvPolynomial.X (some (0 : Fin 3)))) =
          algebraMap (Polynomial L) BaseField (Polynomial.map (algebraMap K L)
            ((PolynomialDifferential.differentialSpecializationHom (d := 2) f) (MvPolynomial.X (some (0 : Fin 3)))))
        simp only [eqToPoly4, eqToL4, jetVarEquiv, embedL4, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, Equiv.coe_fn_mk, MvPolynomial.map_X, MvPolynomial.rename_X,
          MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, MvPolynomial.eval_X, polyJetPoint]
        have hj0 : (PolynomialDifferential.differentialSpecializationHom (d := 2) f)
            (MvPolynomial.X (some (0 : Fin 3))) = f := by
          change PolynomialDifferential.differentialSpecialization (MvPolynomial.X (some (0 : Fin 3))) f = f
          rw [PolynomialDifferential.differentialSpecialization_jet, Fin.val_zero, Polynomial.hasseDeriv_zero]
          rfl
        rw [hj0]
      · change MvPolynomial.eval (polyJetPoint (Polynomial.map (algebraMap K L) f))
            (eqToPoly4 (MvPolynomial.X (some (1 : Fin 3)))) =
          algebraMap (Polynomial L) BaseField (Polynomial.map (algebraMap K L)
            ((PolynomialDifferential.differentialSpecializationHom (d := 2) f) (MvPolynomial.X (some (1 : Fin 3)))))
        simp only [eqToPoly4, eqToL4, jetVarEquiv, embedL4, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, Equiv.coe_fn_mk, MvPolynomial.map_X, MvPolynomial.rename_X,
          MvPolynomial.eval₂Hom_X', Matrix.cons_val_one, Matrix.cons_val_zero, MvPolynomial.eval_X,
          polyJetPoint]
        have hj1 : (PolynomialDifferential.differentialSpecializationHom (d := 2) f)
            (MvPolynomial.X (some (1 : Fin 3))) = Polynomial.derivative f := by
          change PolynomialDifferential.differentialSpecialization (MvPolynomial.X (some (1 : Fin 3))) f = _
          rw [PolynomialDifferential.differentialSpecialization_jet, Fin.val_one, Polynomial.hasseDeriv_one]
        rw [hj1, Polynomial.derivative_map]
      · change MvPolynomial.eval (polyJetPoint (Polynomial.map (algebraMap K L) f))
            (eqToPoly4 (MvPolynomial.X (some (2 : Fin 3)))) =
          algebraMap (Polynomial L) BaseField (Polynomial.map (algebraMap K L)
            ((PolynomialDifferential.differentialSpecializationHom (d := 2) f) (MvPolynomial.X (some (2 : Fin 3)))))
        simp only [eqToPoly4, eqToL4, jetVarEquiv, embedL4, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, Equiv.coe_fn_mk, MvPolynomial.map_X, MvPolynomial.rename_X,
          MvPolynomial.eval₂Hom_X', Matrix.cons_val, MvPolynomial.eval_X, polyJetPoint]
        have hj2 : (PolynomialDifferential.differentialSpecializationHom (d := 2) f)
            (MvPolynomial.X (some (2 : Fin 3))) = Polynomial.hasseDeriv 2 f :=
          PolynomialDifferential.differentialSpecialization_jet (2 : Fin 3) f
        rw [hj2]
        exact congrArg (algebraMap (Polynomial L) BaseField) (Koala6971.Order2.hasse2_map (algebraMap K L) f)

private lemma pderiv_two_eqToPoly4 (G : P5_8.Equation) :
    MvPolynomial.pderiv 2 (eqToPoly4 G) = eqToPoly4 (PolynomialDifferential.separant G (Fin.last 2)) := by
  unfold PolynomialDifferential.separant
  induction G using MvPolynomial.induction_on with
  | C a =>
    simp only [eqToPoly4, eqToL4, embedL4, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.map_C, MvPolynomial.rename_C, MvPolynomial.eval₂Hom_C, MvPolynomial.pderiv_C, map_zero]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hp]
    refine congrArg (fun t => _ + eqToPoly4 p * t) ?_
    cases v with
    | none =>
      have hl : eqToPoly4 (MvPolynomial.X none) = MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X) := by
        simp only [eqToPoly4, eqToL4, jetVarEquiv, embedL4, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, Equiv.coe_fn_mk, MvPolynomial.map_X, MvPolynomial.rename_X,
          MvPolynomial.eval₂Hom_X', Matrix.cons_val]
      have hr : MvPolynomial.pderiv (some (Fin.last 2)) (MvPolynomial.X none : P5_8.Equation) = 0 := by
        rw [MvPolynomial.pderiv_X]; simp
      rw [hl, MvPolynomial.pderiv_C, hr, map_zero]
    | some j =>
      fin_cases j
      · change MvPolynomial.pderiv 2 (eqToPoly4 (MvPolynomial.X (some (0 : Fin 3)))) =
          eqToPoly4 (MvPolynomial.pderiv (some (Fin.last 2)) (MvPolynomial.X (some (0 : Fin 3)) : P5_8.Equation))
        have hl : eqToPoly4 (MvPolynomial.X (some (0 : Fin 3))) = MvPolynomial.X 0 := by
          simp only [eqToPoly4, eqToL4, jetVarEquiv, embedL4, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
            RingHom.coe_coe, Equiv.coe_fn_mk, MvPolynomial.map_X, MvPolynomial.rename_X,
            MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero]
        have hr : MvPolynomial.pderiv (some (Fin.last 2)) (MvPolynomial.X (some (0 : Fin 3)) : P5_8.Equation) = 0 := by
          rw [MvPolynomial.pderiv_X]; simp [Fin.last]
        rw [hl, MvPolynomial.pderiv_X, hr, map_zero]; simp
      · change MvPolynomial.pderiv 2 (eqToPoly4 (MvPolynomial.X (some (1 : Fin 3)))) =
          eqToPoly4 (MvPolynomial.pderiv (some (Fin.last 2)) (MvPolynomial.X (some (1 : Fin 3)) : P5_8.Equation))
        have hl : eqToPoly4 (MvPolynomial.X (some (1 : Fin 3))) = MvPolynomial.X 1 := by
          simp only [eqToPoly4, eqToL4, jetVarEquiv, embedL4, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
            RingHom.coe_coe, Equiv.coe_fn_mk, MvPolynomial.map_X, MvPolynomial.rename_X,
            MvPolynomial.eval₂Hom_X', Matrix.cons_val_one, Matrix.cons_val_zero]
        have hr : MvPolynomial.pderiv (some (Fin.last 2)) (MvPolynomial.X (some (1 : Fin 3)) : P5_8.Equation) = 0 := by
          rw [MvPolynomial.pderiv_X]; simp [Fin.last]
        rw [hl, MvPolynomial.pderiv_X, hr, map_zero]; simp
      · change MvPolynomial.pderiv 2 (eqToPoly4 (MvPolynomial.X (some (2 : Fin 3)))) =
          eqToPoly4 (MvPolynomial.pderiv (some (Fin.last 2)) (MvPolynomial.X (some (2 : Fin 3)) : P5_8.Equation))
        have hl : eqToPoly4 (MvPolynomial.X (some (2 : Fin 3))) = MvPolynomial.X 2 := by
          simp only [eqToPoly4, eqToL4, jetVarEquiv, embedL4, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
            RingHom.coe_coe, Equiv.coe_fn_mk, MvPolynomial.map_X, MvPolynomial.rename_X,
            MvPolynomial.eval₂Hom_X', Matrix.cons_val]
        have hr : MvPolynomial.pderiv (some (Fin.last 2)) (MvPolynomial.X (some (2 : Fin 3)) : P5_8.Equation) = 1 := by
          rw [MvPolynomial.pderiv_X]; simp [Fin.last]
        rw [hl, MvPolynomial.pderiv_X, hr, map_one]; simp

private lemma trueWeightLT_eqToPoly4 {G : P5_8.Equation}
    (hG : PolynomialDifferential.differentialWeightedDegree i4.N G < p7000) :
    TrueWeightLT (eqToPoly4 G) b7000 p7000 := by
  refine ⟨eqToL4 G, 1, one_ne_zero, by simp [eqToPoly4], ?_⟩
  intro m hm
  have hm_map : m ∈ (MvPolynomial.rename jetVarEquiv (MvPolynomial.map (algebraMap K L) G)).support := hm
  rw [MvPolynomial.support_rename_of_injective jetVarEquiv.injective, Finset.mem_image] at hm_map
  obtain ⟨e, he, rfl⟩ := hm_map
  rw [MvPolynomial.support_map_of_injective G (algebraMap K L).injective] at he
  have hle : Finsupp.weight (PolynomialDifferential.differentialWeight i4.N) e ≤
      PolynomialDifferential.differentialWeightedDegree i4.N G :=
    MvPolynomial.le_weightedTotalDegree (PolynomialDifferential.differentialWeight i4.N) he
  simp only [Finsupp.weight_apply, smul_eq_mul] at hle
  rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _)] at hle
  have h3 : (Finsupp.mapDomain jetVarEquiv e) 3 = e none := Finsupp.mapDomain_equiv_apply e 3
  have h0 : (Finsupp.mapDomain jetVarEquiv e) 0 = e (some 0) := Finsupp.mapDomain_equiv_apply e 0
  have h1 : (Finsupp.mapDomain jetVarEquiv e) 1 = e (some 1) := Finsupp.mapDomain_equiv_apply e 1
  have h2 : (Finsupp.mapDomain jetVarEquiv e) 2 = e (some 2) := Finsupp.mapDomain_equiv_apply e 2
  rw [Fintype.sum_option, Fin.sum_univ_three] at hle
  simp only [PolynomialDifferential.differentialWeight_none,
    PolynomialDifferential.differentialWeight_some, Fin.val_zero, Fin.val_one, Fin.val_two,
    Nat.sub_zero, mul_one] at hle
  rw [h3, h0, h1, h2]
  dsimp only [b7000] at hle ⊢
  change e none + 131071 * e (some 0) + 131070 * e (some 1) + 131069 * e (some 2) < p7000
  have hle' : e none + (e (some 0) * 131071 + e (some 1) * 131070 + e (some 2) * 131069) ≤
      PolynomialDifferential.differentialWeightedDegree i4.N G := hle
  omega

private def jnToCap4 (a : P5_8.Jn) : Cap4 :=
  (a.B, min a.B a.J, a.C, a.J)

private lemma chamber4_jnToCap4 {a : P5_8.Jn}
    (h2c : 2 * a.C ≤ a.J) (hcb : a.C ≤ a.B) (hjbc : a.J ≤ a.B + a.C) :
    Chamber4 (jnToCap4 a) := by
  unfold Chamber4 jnToCap4
  dsimp only
  omega

private lemma hasCap4_eqToPoly4 (G : P5_8.Equation) :
    HasCap4 (eqToPoly4 G) (jnToCap4 (P5_8.caps G), 0) := by
  intro m hm
  have hsum_eq : eqToPoly4 G = ∑ e ∈ (eqToL4 G).support, embedL4 (MvPolynomial.monomial e ((eqToL4 G).coeff e)) := by
    conv_lhs => rw [eqToPoly4, RingHom.comp_apply, ← (eqToL4 G).support_sum_monomial_coeff, map_sum]
  rw [hsum_eq] at hm
  obtain ⟨e, he, hme⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
  have hmon : embedL4 (MvPolynomial.monomial e ((eqToL4 G).coeff e)) =
      MvPolynomial.monomial (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) + Finsupp.single 2 (e 2))
        (algebraMap L BaseField ((eqToL4 G).coeff e) *
          algebraMap (Polynomial L) BaseField Polynomial.X ^ (e 3)) := by
    rw [MvPolynomial.monomial_eq, map_mul, embedL4, MvPolynomial.eval₂Hom_C,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      Fin.prod_univ_four, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
      MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, RingHom.comp_apply]
    rw [MvPolynomial.monomial_eq, map_mul, map_pow,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      Fin.prod_univ_four]
    simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ite_true, ite_false,
      add_zero, zero_add, pow_zero, mul_one]
    ring
  rw [hmon] at hme
  have hm_eq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hme)
  subst hm_eq
  have he_map : e ∈ (MvPolynomial.rename jetVarEquiv (MvPolynomial.map (algebraMap K L) G)).support := he
  rw [MvPolynomial.support_rename_of_injective jetVarEquiv.injective, Finset.mem_image] at he_map
  obtain ⟨e0, he0, rfl⟩ := he_map
  rw [MvPolynomial.support_map_of_injective G (algebraMap K L).injective] at he0
  have h0 : (Finsupp.mapDomain jetVarEquiv e0) 0 = e0 (some 0) := Finsupp.mapDomain_equiv_apply e0 0
  have h1 : (Finsupp.mapDomain jetVarEquiv e0) 1 = e0 (some 1) := Finsupp.mapDomain_equiv_apply e0 1
  have h2 : (Finsupp.mapDomain jetVarEquiv e0) 2 = e0 (some 2) := Finsupp.mapDomain_equiv_apply e0 2
  have hB : e0 (some 0) + e0 (some 1) + e0 (some 2) ≤ (P5_8.caps G).B := by
    have hle := MvPolynomial.le_weightedTotalDegree (PolynomialDifferential.jetDegreeWeight (d := 2)) he0
    simp only [Finsupp.weight_apply, smul_eq_mul] at hle
    rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _),
      Fintype.sum_option, Fin.sum_univ_three] at hle
    simp only [PolynomialDifferential.jetDegreeWeight, mul_zero, mul_one, zero_add] at hle
    change _ ≤ PolynomialDifferential.jetTotalDegree G
    unfold PolynomialDifferential.jetTotalDegree
    omega
  have hJ : e0 (some 1) + 2 * e0 (some 2) ≤ (P5_8.caps G).J := by
    have hle := MvPolynomial.le_weightedTotalDegree i4.indexWeight he0
    simp only [Finsupp.weight_apply, smul_eq_mul] at hle
    rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _),
      Fintype.sum_option, Fin.sum_univ_three] at hle
    simp only [i4.indexWeight, Option.elim, Fin.val_zero, Fin.val_one, Fin.val_two,
      mul_zero, mul_one, zero_add] at hle
    change _ ≤ G.weightedTotalDegree i4.indexWeight
    omega
  have hC : e0 (some 2) ≤ (P5_8.caps G).C := by
    change e0 (some 2) ≤ G.degreeOf (some (Fin.last 2))
    rw [MvPolynomial.degreeOf_eq_sup]
    exact Finset.le_sup (f := fun s : PolynomialDifferential.JetVariable 2 →₀ ℕ => s (some (Fin.last 2))) he0
  refine ⟨by simp, ?_, ?_, ?_, ?_⟩
  · simp [jnToCap4, h2]; exact hC
  · simp [jnToCap4, h1, h2]; omega
  · simp [jnToCap4, h1, h2]; exact hJ
  · simp [jnToCap4, h0, h1, h2]; omega

private lemma isZFree_of_dvd_poly4 {f g : Poly4} (hg : g ≠ 0) (hgZ : IsZFree g) (hdvd : f ∣ g) :
    IsZFree f := by
  obtain ⟨q, rfl⟩ := hdvd
  have hf : f ≠ 0 := left_ne_zero_of_mul hg
  have hq : q ≠ 0 := right_ne_zero_of_mul hg
  have hdeg_g : (f * q).degreeOf 3 = 0 := by
    rw [MvPolynomial.degreeOf_eq_sup]
    exact Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => le_of_eq (hgZ m hm))
  rw [MvPolynomial.degreeOf_mul_eq hf hq] at hdeg_g
  intro m hm
  have hle : m 3 ≤ f.degreeOf 3 := by
    rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 3) hm
  omega

private lemma pderiv_unit_eq_zero {u : Poly4} (hu : IsUnit u) (i : Fin 4) :
    MvPolynomial.pderiv i u = 0 := by
  obtain ⟨v, huv⟩ := isUnit_iff_exists_inv.mp hu
  have hne_u : u ≠ 0 := hu.ne_zero
  have hne_v : v ≠ 0 := fun h => by rw [h, mul_zero] at huv; exact one_ne_zero huv.symm
  have htd : (u * v).totalDegree = 0 := by rw [huv, MvPolynomial.totalDegree_one]
  have hdeg_u : u.totalDegree = 0 := by
    have hmul := MvPolynomial.totalDegree_mul_of_isDomain hne_u hne_v
    omega
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg_u, MvPolynomial.pderiv_C]

private lemma totalDegree_eq_zero_of_isUnit {u : Poly4} (hu : IsUnit u) : u.totalDegree = 0 := by
  obtain ⟨v, huv⟩ := isUnit_iff_exists_inv.mp hu
  have hne_u : u ≠ 0 := hu.ne_zero
  have hne_v : v ≠ 0 := fun h => by rw [h, mul_zero] at huv; exact one_ne_zero huv.symm
  have htd : (u * v).totalDegree = 0 := by rw [huv, MvPolynomial.totalDegree_one]
  have hmul := MvPolynomial.totalDegree_mul_of_isDomain hne_u hne_v
  omega

private lemma isUnit_of_totalDegree_eq_zero {u : Poly4} (hne : u ≠ 0) (htd : u.totalDegree = 0) :
    IsUnit u := by
  have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd
  have hc0 : u.coeff 0 ≠ 0 := fun h => hne (by rw [hC, h, map_zero])
  exact hC ▸ (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C

private lemma exists_irred_reg_factor {pt : Fin 4 → BaseField} :
    ∀ (D : ℕ) (q : Poly4), q ≠ 0 → q.totalDegree ≤ D →
      MvPolynomial.eval pt q = 0 → MvPolynomial.eval pt (MvPolynomial.pderiv 2 q) ≠ 0 →
      ∃ H : Poly4, Irreducible H ∧ H ∣ q ∧
        MvPolynomial.eval pt H = 0 ∧ MvPolynomial.eval pt (MvPolynomial.pderiv 2 H) ≠ 0 := by
  intro D
  induction D using Nat.strong_induction_on with
  | ind D ih =>
    intro q hqne hqtd hq0 hqS
    by_cases htd0 : q.totalDegree = 0
    · exfalso
      exact ((isUnit_of_totalDegree_eq_zero hqne htd0).map (MvPolynomial.eval pt)).ne_zero hq0
    · by_cases hirr : Irreducible q
      · exact ⟨q, hirr, dvd_refl q, hq0, hqS⟩
      · have hnu : ¬ IsUnit q := fun hu => htd0 (totalDegree_eq_zero_of_isUnit hu)
        rw [irreducible_iff] at hirr
        push Not at hirr
        obtain ⟨q1, q2, hfac, hq1_nu, hq2_nu⟩ := hirr hnu
        have hq1_ne : q1 ≠ 0 := fun h0 => hqne (by rw [hfac, h0, zero_mul])
        have hq2_ne : q2 ≠ 0 := fun h0 => hqne (by rw [hfac, h0, mul_zero])
        have hq1_pos : 0 < q1.totalDegree := by
          by_contra h0; exact hq1_nu (isUnit_of_totalDegree_eq_zero hq1_ne (by omega))
        have hq2_pos : 0 < q2.totalDegree := by
          by_contra h0; exact hq2_nu (isUnit_of_totalDegree_eq_zero hq2_ne (by omega))
        have htd_eq : q.totalDegree = q1.totalDegree + q2.totalDegree := by
          rw [hfac]; exact MvPolynomial.totalDegree_mul_of_isDomain hq1_ne hq2_ne
        rw [hfac, map_mul] at hq0
        rw [hfac, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul] at hqS
        by_cases h1 : MvPolynomial.eval pt q1 = 0
        · rw [h1, zero_mul, add_zero] at hqS
          obtain ⟨H, hHirr, hHdvd, hH0, hHS⟩ :=
            ih q1.totalDegree (by omega) q1 hq1_ne le_rfl h1 (left_ne_zero_of_mul hqS)
          exact ⟨H, hHirr, hHdvd.trans ⟨q2, hfac⟩, hH0, hHS⟩
        · have h2 : MvPolynomial.eval pt q2 = 0 := (mul_eq_zero.mp hq0).resolve_left h1
          rw [h2, mul_zero, zero_add] at hqS
          obtain ⟨H, hHirr, hHdvd, hH0, hHS⟩ :=
            ih q2.totalDegree (by omega) q2 hq2_ne le_rfl h2 (right_ne_zero_of_mul hqS)
          exact ⟨H, hHirr, hHdvd.trans ⟨q1, by rw [mul_comm, hfac]⟩, hH0, hHS⟩

private lemma mix_superadd {P1 P2 : Cap4} (h1 : Chamber4 P1) (h2 : Chamber4 P2) :
    mix P1 + mix P2 ≤ mix (addCap4 P1 P2) := by
  have hJ := J4_superadd h1 h2
  have hM_exp : M4 (addCap4 P1 P2) (addCap4 P1 P2) ray3 =
      M4 P1 P1 ray3 + M4 P2 P1 ray3 + (M4 P1 P2 ray3 + M4 P2 P2 ray3) := by
    rw [M4_add_left, M4_symm12 P1 (addCap4 P1 P2) ray3, M4_add_left,
      M4_symm12 P2 (addCap4 P1 P2) ray3, M4_add_left]
  have hc1 := M4_nonneg h2 h1 chamber4_ray3
  have hc2 := M4_nonneg h1 h2 chamber4_ray3
  unfold mix
  linarith

private def regRootPoly4 (R : Poly4) (f : Polynomial K) : Prop :=
  ∃ H : Poly4, Irreducible H ∧ H ∣ R ∧
    MvPolynomial.eval (polyJetPoint (liftPoly f)) H = 0 ∧
    MvPolynomial.eval (polyJetPoint (liftPoly f)) (sepH 2 H) ≠ 0

private lemma graph_surface_reg_product_scalar {w : I → K} :
    ∀ (D : ℕ) (R : Poly4) (U : Finset (Polynomial K)),
      R ≠ 0 → IsZFree R → R.totalDegree ≤ D → (exactCap4 R).1 < p7000 →
      TrueWeightLT R b7000 p7000 →
      (U : Set (Polynomial K)) ⊆ i4.close A7065 w →
      (∀ f ∈ U, regRootPoly4 R f) →
      (U.card : ℚ) ≤ 4 * (Cstat b7000 : ℚ) * (J4 (exactCap4 R) : ℚ) +
        ((b7000 : ℚ) + 1) * (b7000 : ℚ) * (mix (exactCap4 R) : ℚ) := by
  classical
  intro D
  induction D using Nat.strong_induction_on with
  | ind D ih =>
    intro R U hRne hRZ hRtd hRlt hRwt ht hreg
    have hChR : Chamber4 (exactCap4 R) := chamber4_exactCap4 R
    have hJ4_nn : (0 : ℚ) ≤ (J4 (exactCap4 R) : ℚ) := by exact_mod_cast J4_nonneg hChR
    have hmix_nn : (0 : ℚ) ≤ (mix (exactCap4 R) : ℚ) := by
      have hm : (0 : ℚ) ≤ (M4 (exactCap4 R) (exactCap4 R) ray3 : ℚ) := by
        exact_mod_cast M4_nonneg hChR hChR chamber4_ray3
      unfold mix; push_cast; linarith
    by_cases htd0 : R.totalDegree = 0
    · have hemp : U = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro f hf
        obtain ⟨H, hHirr, hHdvd, _, _⟩ := hreg f hf
        exact hHirr.not_isUnit (isUnit_of_dvd_unit hHdvd (isUnit_of_totalDegree_eq_zero hRne htd0))
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      positivity
    · by_cases hirr : Irreducible R
      · by_cases hdeg2 : R.degreeOf 2 = 0
        · have hemp : U = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro f hf
            obtain ⟨H, hHirr, hHdvd, _, hHS⟩ := hreg f hf
            have hassoc : Associated H R := ((hirr.dvd_iff.mp hHdvd).resolve_left hHirr.not_isUnit).symm
            obtain ⟨u, rfl⟩ := hassoc
            have hdegH2 : H.degreeOf 2 = 0 := by
              have hmul := MvPolynomial.degreeOf_mul_eq (n := (2 : Fin 4)) hHirr.ne_zero u.isUnit.ne_zero
              omega
            have hp0 : MvPolynomial.pderiv 2 H = 0 := by
              ext m; rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_pderiv]
              have hnot : m + Finsupp.single (2 : Fin 4) 1 ∉ H.support := fun hm => by
                have hle : (m + Finsupp.single (2 : Fin 4) 1 : Fin 4 →₀ ℕ) 2 ≤ H.degreeOf 2 := by
                  rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 2) hm
                simp [hdegH2] at hle
              rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]
            have hS0 : sepH 2 H = 0 := by dsimp only [sepH]; rw [ite_eq_right (by decide), hp0, mul_zero]
            rw [hS0, map_zero] at hHS
            exact hHS rfl
          rw [hemp, Finset.card_empty, Nat.cast_zero]
          positivity
        · have hRE : 1 ≤ R.degreeOf 2 := Nat.pos_of_ne_zero hdeg2
          have hu1 : 1 ≤ (exactCap4 R).2.2.1 := by
            change 1 ≤ R.support.sup fun s => s 2
            rwa [← MvPolynomial.degreeOf_eq_sup]
          have honR : ∀ f ∈ U, MvPolynomial.eval (polyJetPoint (liftPoly f)) R = 0 := by
            intro f hf
            obtain ⟨H, hHirr, hHdvd, hH0, _⟩ := hreg f hf
            obtain ⟨q, rfl⟩ := hHdvd
            rw [map_mul, hH0, zero_mul]
          have hsepR : ∀ f ∈ U, MvPolynomial.eval (polyJetPoint (liftPoly f)) (sepH 2 R) ≠ 0 := by
            intro f hf
            obtain ⟨H, hHirr, hHdvd, _, hHS⟩ := hreg f hf
            have hassoc : Associated H R := ((hirr.dvd_iff.mp hHdvd).resolve_left hHirr.not_isUnit).symm
            obtain ⟨u, rfl⟩ := hassoc
            have hu_ev : MvPolynomial.eval (polyJetPoint (liftPoly f)) (u : Poly4) ≠ 0 :=
              (u.isUnit.map (MvPolynomial.eval (polyJetPoint (liftPoly f)))).ne_zero
            dsimp only [sepH] at hHS ⊢
            rw [ite_eq_right (by decide)] at hHS ⊢
            rw [MvPolynomial.pderiv_mul, pderiv_unit_eq_zero u.isUnit 2, mul_zero, add_zero,
              map_mul, map_mul]
            rw [map_mul] at hHS
            rw [← mul_assoc]
            exact mul_ne_zero hHS hu_ev
          exact graph_surface_reg_scalar hChR hu1 hRlt hirr (hasCap4_exactCap4 hRZ) hRE hRwt ht honR hsepR
      · have hnu : ¬ IsUnit R := fun hu => htd0 (totalDegree_eq_zero_of_isUnit hu)
        rw [irreducible_iff] at hirr
        push Not at hirr
        obtain ⟨R1, R2, hfac, hR1_nu, hR2_nu⟩ := hirr hnu
        have hR1_ne : R1 ≠ 0 := fun h0 => hRne (by rw [hfac, h0, zero_mul])
        have hR2_ne : R2 ≠ 0 := fun h0 => hRne (by rw [hfac, h0, mul_zero])
        have hR1_pos : 0 < R1.totalDegree := by
          by_contra h0; exact hR1_nu (isUnit_of_totalDegree_eq_zero hR1_ne (by omega))
        have hR2_pos : 0 < R2.totalDegree := by
          by_contra h0; exact hR2_nu (isUnit_of_totalDegree_eq_zero hR2_ne (by omega))
        have htd_eq : R.totalDegree = R1.totalDegree + R2.totalDegree := by
          rw [hfac]; exact MvPolynomial.totalDegree_mul_of_isDomain hR1_ne hR2_ne
        have hR1Z : IsZFree R1 := isZFree_of_dvd_poly4 hRne hRZ ⟨R2, hfac⟩
        have hR2Z : IsZFree R2 := isZFree_of_dvd_poly4 hRne hRZ ⟨R1, by rw [mul_comm, hfac]⟩
        have hex_mul : exactCap4 R = addCap4 (exactCap4 R1) (exactCap4 R2) := by
          rw [hfac]; exact exactCap4_mul hR1_ne hR2_ne
        have hR1_lt : (exactCap4 R1).1 < p7000 := by
          have : (exactCap4 R1).1 ≤ (exactCap4 R).1 := by rw [hex_mul]; exact Nat.le_add_right _ _
          omega
        have hR2_lt : (exactCap4 R2).1 < p7000 := by
          have : (exactCap4 R2).1 ≤ (exactCap4 R).1 := by rw [hex_mul]; exact Nat.le_add_left _ _
          omega
        obtain ⟨hwt1, hwt2⟩ := trueWeightLT_of_dvd hR1Z hR2Z hR1_ne hR2_ne (hfac ▸ hRwt)
        let U1 := U.filter (regRootPoly4 R1)
        let U2 := U.filter (regRootPoly4 R2)
        have hcov : U ⊆ U1 ∪ U2 := by
          intro f hf
          obtain ⟨H, hHirr, hHdvd, hH0, hHS⟩ := hreg f hf
          have hHp : Prime H := UniqueFactorizationMonoid.irreducible_iff_prime.mp hHirr
          rw [hfac] at hHdvd
          rcases hHp.dvd_or_dvd hHdvd with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hf, H, hHirr, h1, hH0, hHS⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf, H, hHirr, h2, hH0, hHS⟩)
        have hcard_le : (U.card : ℚ) ≤ (U1.card : ℚ) + (U2.card : ℚ) := by
          exact_mod_cast (Finset.card_le_card hcov).trans (Finset.card_union_le U1 U2)
        have hb1 := ih R1.totalDegree (by omega) R1 U1 hR1_ne hR1Z le_rfl hR1_lt hwt1
          (fun f hf => ht (Finset.mem_filter.mp hf).1) (fun f hf => (Finset.mem_filter.mp hf).2)
        have hb2 := ih R2.totalDegree (by omega) R2 U2 hR2_ne hR2Z le_rfl hR2_lt hwt2
          (fun f hf => ht (Finset.mem_filter.mp hf).1) (fun f hf => (Finset.mem_filter.mp hf).2)
        have hJ_sup : (J4 (exactCap4 R1) : ℚ) + (J4 (exactCap4 R2) : ℚ) ≤ (J4 (exactCap4 R) : ℚ) := by
          rw [hex_mul]
          exact_mod_cast J4_superadd (chamber4_exactCap4 R1) (chamber4_exactCap4 R2)
        have hM_sup : (mix (exactCap4 R1) : ℚ) + (mix (exactCap4 R2) : ℚ) ≤ (mix (exactCap4 R) : ℚ) := by
          rw [hex_mul]
          exact_mod_cast mix_superadd (chamber4_exactCap4 R1) (chamber4_exactCap4 R2)
        have hC_nn : (0 : ℚ) ≤ 4 * (Cstat b7000 : ℚ) := by positivity
        have hB_nn : (0 : ℚ) ≤ ((b7000 : ℚ) + 1) * (b7000 : ℚ) := by positivity
        calc (U.card : ℚ)
            ≤ (U1.card : ℚ) + (U2.card : ℚ) := hcard_le
          _ ≤ (4 * (Cstat b7000 : ℚ) * (J4 (exactCap4 R1) : ℚ) +
                ((b7000 : ℚ) + 1) * (b7000 : ℚ) * (mix (exactCap4 R1) : ℚ)) +
              (4 * (Cstat b7000 : ℚ) * (J4 (exactCap4 R2) : ℚ) +
                ((b7000 : ℚ) + 1) * (b7000 : ℚ) * (mix (exactCap4 R2) : ℚ)) := add_le_add hb1 hb2
          _ = 4 * (Cstat b7000 : ℚ) * ((J4 (exactCap4 R1) : ℚ) + (J4 (exactCap4 R2) : ℚ)) +
              ((b7000 : ℚ) + 1) * (b7000 : ℚ) * ((mix (exactCap4 R1) : ℚ) + (mix (exactCap4 R2) : ℚ)) := by ring
          _ ≤ 4 * (Cstat b7000 : ℚ) * (J4 (exactCap4 R) : ℚ) +
              ((b7000 : ℚ) + 1) * (b7000 : ℚ) * (mix (exactCap4 R) : ℚ) :=
            add_le_add (mul_le_mul_of_nonneg_left hJ_sup hC_nn) (mul_le_mul_of_nonneg_left hM_sup hB_nn)

def graphRegCard7065 (a : P5_8.Jn) : ℕ :=
  if a.C = 0 then 0
  else
    let P := jnToCap4 a
    (4 * (Cstat b7000 : ℤ) * J4 P + ((b7000 : ℤ) + 1) * (b7000 : ℤ) * mix P).toNat

def commonFeeGraph7065 (a : P5_8.Jn) : ℕ :=
  lowFee7065 (P5_8.tariffShape a) + i4.gap A7065 * graphRegCard7065 a

private lemma common_regular_graph_7065 {w : I → K} {Q G : P5_8.Equation}
    (hQ_ne : Q ≠ 0)
    (hQ_wt_lt : PolynomialDifferential.differentialWeightedDegree i4.N Q < p7000)
    (hGne : G ≠ 0) (hGdvd : G ∣ Q) (halloc : Allocation7065 (P5_8.caps G))
    (hc_pos : 0 < (P5_8.caps G).C)
    {U : Finset (Polynomial K)} (ht : (U : Set (Polynomial K)) ⊆ i4.close A7065 w)
    (hreg : ∀ f ∈ U, i4.ae8 G f) :
    U.card ≤ graphRegCard7065 (P5_8.caps G) := by
  classical
  let R_all := eqToPoly4 G
  have hR_all_ne : R_all ≠ 0 := fun h => hGne (eqToPoly4_injective (h.trans (map_zero eqToPoly4).symm))
  have hR_all_Z : IsZFree R_all := isZFree_eqToPoly4 G
  have hG_wt_le : PolynomialDifferential.differentialWeightedDegree i4.N G ≤
      PolynomialDifferential.differentialWeightedDegree i4.N Q :=
    MvPolynomial.weightedTotalDegree_le_of_dvd (PolynomialDifferential.differentialWeight i4.N) hGdvd hQ_ne
  have hwt_all : TrueWeightLT R_all b7000 p7000 := trueWeightLT_eqToPoly4 (hG_wt_le.trans_lt hQ_wt_lt)
  let P_all := jnToCap4 (P5_8.caps G)
  have hCh_all : Chamber4 P_all := chamber4_jnToCap4 halloc.top_index halloc.top_total halloc.index_total
  have hcap_all : HasCap4 R_all (P_all, 0) := hasCap4_eqToPoly4 G
  have hle_all : leCap4 (exactCap4 R_all) P_all := leCap4_exactCap4_of_hasCap4 hcap_all
  have hlt_all : (exactCap4 R_all).1 < p7000 := by
    have h1 : (exactCap4 R_all).1 ≤ P_all.1 := hle_all.1
    have h2 : P_all.1 ≤ 1141 := halloc.total
    dsimp only [p7000]; omega
  have hreg_poly : ∀ f ∈ U, regRootPoly4 R_all f := by
    intro f hf
    obtain ⟨g, hgi, hgd, hgr, hgs⟩ := hreg f hf
    have hg_ne : g ≠ 0 := hgi.ne_zero
    have hRg_ne : eqToPoly4 g ≠ 0 := fun h => hg_ne (eqToPoly4_injective (h.trans (map_zero eqToPoly4).symm))
    have hRg_0 : MvPolynomial.eval (polyJetPoint (liftPoly f)) (eqToPoly4 g) = 0 := by
      rw [eval_polyJetPoint_eqToPoly4, hgr, liftPoly, Polynomial.map_zero, map_zero]
    have hRg_S : MvPolynomial.eval (polyJetPoint (liftPoly f)) (MvPolynomial.pderiv 2 (eqToPoly4 g)) ≠ 0 := by
      rw [pderiv_two_eqToPoly4, eval_polyJetPoint_eqToPoly4]
      intro h0
      have h1 := IsFractionRing.injective (Polynomial L) BaseField (h0.trans (map_zero _).symm)
      have h2 := Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective
        (h1.trans (Polynomial.map_zero (algebraMap K L)).symm)
      exact hgs h2
    obtain ⟨H, hHirr, hHdvd, hH0, hHpd⟩ :=
      exists_irred_reg_factor (eqToPoly4 g).totalDegree (eqToPoly4 g) hRg_ne le_rfl hRg_0 hRg_S
    have hHsep : MvPolynomial.eval (polyJetPoint (liftPoly f)) (sepH 2 H) ≠ 0 := by
      dsimp only [sepH]; rw [ite_eq_right (by decide), map_mul, MvPolynomial.eval_C]
      exact mul_ne_zero (inv_ne_zero two_ne_zero_baseField) hHpd
    exact ⟨H, hHirr, hHdvd.trans (map_dvd eqToPoly4 hgd), hH0, hHsep⟩
  have hprod := graph_surface_reg_product_scalar R_all.totalDegree R_all U hR_all_ne hR_all_Z le_rfl
    hlt_all hwt_all ht hreg_poly
  have hJ_le : (J4 (exactCap4 R_all) : ℚ) ≤ (J4 P_all : ℚ) := by
    exact_mod_cast J4_mono (chamber4_exactCap4 R_all) hCh_all hle_all
  have hM_le : (mix (exactCap4 R_all) : ℚ) ≤ (mix P_all : ℚ) := by
    have h1 : mix (exactCap4 R_all) ≤ mix P_all := by
      unfold mix
      have hJ := J4_mono (chamber4_exactCap4 R_all) hCh_all hle_all
      have hM := M4_mono (chamber4_exactCap4 R_all) hCh_all (chamber4_exactCap4 R_all) hCh_all
        chamber4_ray3 chamber4_ray3 hle_all hle_all ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
      linarith
    exact_mod_cast h1
  have hC_nn : (0 : ℚ) ≤ 4 * (Cstat b7000 : ℚ) :=
    mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  have hB_nn : (0 : ℚ) ≤ ((b7000 : ℚ) + 1) * (b7000 : ℚ) :=
    mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) (Nat.cast_nonneg _)
  have hcard_q : (U.card : ℚ) ≤
      4 * (Cstat b7000 : ℚ) * (J4 P_all : ℚ) +
        ((b7000 : ℚ) + 1) * (b7000 : ℚ) * (mix P_all : ℚ) :=
    hprod.trans (add_le_add (mul_le_mul_of_nonneg_left hJ_le hC_nn)
      (mul_le_mul_of_nonneg_left hM_le hB_nn))
  have hnonneg : (0 : ℤ) ≤ 4 * (Cstat b7000 : ℤ) * J4 P_all +
      ((b7000 : ℤ) + 1) * (b7000 : ℤ) * mix P_all := by
    have hJ0 := J4_nonneg hCh_all
    have hM0 := M4_nonneg hCh_all hCh_all chamber4_ray3
    have hmix0 : 0 ≤ mix P_all := by unfold mix; linarith
    have hc0 : (0 : ℤ) ≤ Cstat b7000 := Int.natCast_nonneg _
    have hb0 : (0 : ℤ) ≤ b7000 := Int.natCast_nonneg _
    exact add_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hc0) hJ0)
      (mul_nonneg (mul_nonneg (add_nonneg hb0 zero_le_one) hb0) hmix0)
  unfold graphRegCard7065
  rw [ite_eq_right (Nat.ne_of_gt hc_pos)]
  have hz : (U.card : ℤ) ≤ 4 * (Cstat b7000 : ℤ) * J4 P_all +
      ((b7000 : ℤ) + 1) * (b7000 : ℤ) * mix P_all := by
    have hcast : ((4 * (Cstat b7000 : ℤ) * J4 P_all +
        ((b7000 : ℤ) + 1) * (b7000 : ℤ) * mix P_all : ℤ) : ℚ) =
        4 * (Cstat b7000 : ℚ) * (J4 P_all : ℚ) +
          ((b7000 : ℚ) + 1) * (b7000 : ℚ) * (mix P_all : ℚ) := by
      push_cast; norm_num
    exact (Int.cast_le (R := ℚ)).mp (by rw [Int.cast_natCast, hcast]; exact hcard_q)
  exact Int.ofNat_le.mp (hz.trans_eq (Int.toNat_of_nonneg hnonneg).symm)

private theorem common_count_graph_7065 {w : I → K} {T : Finset (Polynomial K)}
    (ht : (T : Set (Polynomial K)) ⊆ i4.close A7065 w)
    {Q G : P5_8.Equation} (hQ_ne : Q ≠ 0)
    (hQ_wt : PolynomialDifferential.differentialWeightedDegree i4.N Q < p7000)
    (hGne : G ≠ 0) (hGdvd : G ∣ Q)
    (halloc : Allocation7065 (P5_8.caps G))
    (hroot : ∀ f ∈ T, PolynomialDifferential.differentialSpecialization G f = 0) :
    i4.gap A7065 * T.card ≤ commonFeeGraph7065 (P5_8.caps G) := by
  classical
  let a := P5_8.caps G
  let s := P5_8.tariffShape a
  have hshape : i4.Rz s := tariff_shape_7065 halloc
  have horder : i4.ato s G := by
    refine ⟨hGne, ?_, le_max_right 2 a.J, le_max_right 1 a.C⟩
    change a.B ≤ max 2 (max a.B a.J); omega
  by_cases hz : a.C = 0
  · rw [commonFeeGraph7065, graphRegCard7065, ite_eq_left hz, mul_zero, add_zero]
    exact nonregular_count_7065 hshape ht horder
      (fun f hf => ⟨hroot f hf, no_regular_of_zero_top_7065 hGne hz f⟩)
  · let U := T.filter (i4.ae8 G)
    let V := T.filter fun f => ¬ i4.ae8 G f
    have hU := Nat.mul_le_mul_left (i4.gap A7065)
      (common_regular_graph_7065 hQ_ne hQ_wt hGne hGdvd halloc (Nat.pos_of_ne_zero hz)
        (fun _ hf => ht (Finset.mem_filter.mp hf).1) (fun _ hf => (Finset.mem_filter.mp hf).2))
    have hV := nonregular_count_7065 (T := V) hshape (fun _ hf => ht (Finset.mem_filter.mp hf).1) horder
      (fun f hf => ⟨hroot f (Finset.mem_filter.mp hf).1, (Finset.mem_filter.mp hf).2⟩)
    have hsizes : U.card + V.card = T.card := Finset.card_filter_add_card_filter_not ..
    rw [← hsizes, Nat.mul_add, commonFeeGraph7065, add_comm (lowFee7065 s)]
    exact Nat.add_le_add hU hV

/-- Exact unconditional `ScalarList` cap at `70.65` (`A = 178,808`), powered by
Order-2 `small7065`, `P5_8.bo8`, `nonregular_ladder_7065`, and `GraphSurface7044` (`<= 5,219 T`). -/
abbrev finalListCap7065 : ℕ := 5218167651431844

private def j4Nat (d t u w : ℕ) : ℕ :=
  let a := t + u - w
  u * (6 * d * t + u * u) - (u * (3 * d * u + 3 * t * t) + a * a * (3 * (d - t) + a))

private def graphRegCardNat (a : P5_8.Jn) : ℕ :=
  if a.C = 0 then 0
  else
    let d := a.B
    let t := min a.B a.J
    let u := a.C
    let w := a.J
    let j4 := j4Nat d t u w
    2097136 * j4 + 17179738112 * (3 * j4 + 2 * (t * (2 * d - t)))

private lemma j4Nat_eq_J4 {P : Cap4} (hCh : Chamber4 P) : (j4Nat P.1 P.2.1 P.2.2.1 P.2.2.2 : ℤ) = J4 P := by
  rcases P with ⟨d, t, u, w⟩
  have hnn : 0 ≤ J4 (d, t, u, w) := J4_nonneg hCh
  unfold Chamber4 at hCh
  dsimp only at hCh hnn ⊢
  have h1 : w ≤ t + u := hCh.2.2.2
  have h2 : t ≤ d := hCh.2.1
  unfold j4Nat J4 J4Z at hnn ⊢
  dsimp only at hnn ⊢
  have ha : ((t + u - w : ℕ) : ℤ) = (t : ℤ) + (u : ℤ) - (w : ℤ) := by omega
  have hdt : ((d - t : ℕ) : ℤ) = (d : ℤ) - (t : ℤ) := by omega
  have hle : (u * (3 * d * u + 3 * t * t) + (t + u - w) * (t + u - w) * (3 * (d - t) + (t + u - w))) ≤
      u * (6 * d * t + u * u) := by
    have hdiff : ((u * (6 * d * t + u * u) : ℕ) : ℤ) -
        ((u * (3 * d * u + 3 * t * t) + (t + u - w) * (t + u - w) * (3 * (d - t) + (t + u - w)) : ℕ) : ℤ) =
        (u : ℤ) * (6 * (d : ℤ) * (t : ℤ) - 3 * (d : ℤ) * (u : ℤ) - 3 * (t : ℤ) * (t : ℤ) + (u : ℤ) * (u : ℤ)) -
          ((t : ℤ) + (u : ℤ) - (w : ℤ)) * ((t : ℤ) + (u : ℤ) - (w : ℤ)) *
            (3 * ((d : ℤ) - (t : ℤ)) + ((t : ℤ) + (u : ℤ) - (w : ℤ))) := by
      push_cast
      rw [ha, hdt]
      ring
    have hz : (0 : ℤ) ≤ ((u * (6 * d * t + u * u) : ℕ) : ℤ) -
        ((u * (3 * d * u + 3 * t * t) + (t + u - w) * (t + u - w) * (3 * (d - t) + (t + u - w)) : ℕ) : ℤ) := by
      rw [hdiff]; exact hnn
    exact_mod_cast (sub_nonneg.mp hz)
  rw [Nat.cast_sub hle]
  push_cast
  rw [ha, hdt]
  ring

private lemma M4_ray3_eq {P : Cap4} (hCh : Chamber4 P) :
    M4 P P ray3 = ((P.2.1 * (2 * P.1 - P.2.1) : ℕ) : ℤ) := by
  rcases P with ⟨d, t, u, w⟩
  unfold Chamber4 at hCh
  dsimp only at hCh ⊢
  have hle : t ≤ 2 * d := by omega
  rw [Nat.cast_mul, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat]
  unfold M4 M4Z cap4Z ray3
  dsimp only
  ring

private lemma graphRegCard7065_eq_nat {a : P5_8.Jn}
    (h2c : 2 * a.C ≤ a.J) (hcb : a.C ≤ a.B) (hjbc : a.J ≤ a.B + a.C) :
    graphRegCard7065 a = graphRegCardNat a := by
  unfold graphRegCard7065 graphRegCardNat
  by_cases hc : a.C = 0
  · simp [hc]
  · simp only [ite_eq_right hc]
    have hCh : Chamber4 (jnToCap4 a) := chamber4_jnToCap4 h2c hcb hjbc
    have hCstat : (4 * (Cstat b7000 : ℤ)) = 2097136 := by decide
    have hb2 : (((b7000 : ℤ) + 1) * (b7000 : ℤ)) = 17179738112 := by decide
    have hj4 := j4Nat_eq_J4 hCh
    have hm4 := M4_ray3_eq hCh
    have heq : (4 * (Cstat b7000 : ℤ) * J4 (jnToCap4 a) +
        ((b7000 : ℤ) + 1) * (b7000 : ℤ) * mix (jnToCap4 a)) =
        ((2097136 * j4Nat a.B (min a.B a.J) a.C a.J +
          17179738112 * (3 * j4Nat a.B (min a.B a.J) a.C a.J +
            2 * (min a.B a.J * (2 * a.B - min a.B a.J))) : ℕ) : ℤ) := by
      unfold mix
      rw [hCstat, hb2, ← hj4, hm4]
      dsimp only [jnToCap4]
      push_cast
      ring
    rw [heq, Int.toNat_natCast]

private def totalGraph7065 (a : P5_8.Jn) : ℕ :=
  let s := P5_8.tariffShape a
  (83336 * i4.R₁ s + 47737 * i4.H s ^ 2) +
    47737 * graphRegCardNat a +
    (83336 * P5_8.tW (smallCaps7065.wD a).repair (P5_8.donorCaps.wD a).repair ⟨298836181, 96859624, 44170086⟩ +
      47737 * componentCap7065 a) +
    4263885177757456805

private theorem totalGraph7065_eq (a : P5_8.Jn)
    (h2c : 2 * a.C ≤ a.J) (hcb : a.C ≤ a.B) (hjbc : a.J ≤ a.B + a.C) :
    commonFeeGraph7065 a + offCommonFee7065 a + nonregularLadderFee7065 = totalGraph7065 a := by
  have herr : i4.errors A7065 = 83336 := rfl
  have hgap : i4.gap A7065 = 47737 := rfl
  rw [nonregularLadderFee7065_eq]
  simp only [totalGraph7065, commonFeeGraph7065, offCommonFee7065, properDegree7065, exact_chart_7065,
    lowFee7065, herr, hgap, graphRegCard7065_eq_nat h2c hcb hjbc]

private def checkBFinal (bLo stop j c cap : ℕ) : Bool :=
  allLt (fun i => Nat.ble (totalGraph7065 ⟨bLo + i, j, c⟩) cap) (stop - bLo)

private def checkJFinal (j : ℕ) : Bool :=
  allLt (fun c =>
    checkBFinal (max c (j - c)) (cutoff7065 j) j c 249099669176401959313) (j / 2 + 1)

private def checkJRangeFinal (start len : ℕ) : Bool :=
  allLt (fun i => checkJFinal (start + i)) len

private theorem checkJRangeFinal_sound (start len : ℕ) (h : checkJRangeFinal start len = true)
    (j : ℕ) (hlo : start ≤ j) (hhi : j < start + len) :
    ∀ c b, 2 * c ≤ j → c ≤ b → j ≤ b + c → b < cutoff7065 j →
      totalGraph7065 ⟨b, j, c⟩ ≤ 249099669176401959313 := by
  have hj_ok : checkJFinal j = true := by
    have hall := allLt_sound h (j - start) (by omega)
    simpa only [Nat.add_sub_of_le hlo] using hall
  intro c b h2c hcb hjbc hblt
  have hc_ok : checkBFinal (max c (j - c)) (cutoff7065 j) j c 249099669176401959313 = true :=
    allLt_sound hj_ok c (by omega)
  have hb_lo : max c (j - c) ≤ b := max_le hcb (by omega)
  have hble := allLt_sound hc_ok (b - max c (j - c)) (by omega)
  have heq : max c (j - c) + (b - max c (j - c)) = b := Nat.add_sub_of_le hb_lo
  rw [heq] at hble
  exact Nat.le_of_ble_eq_true hble

/-- Clean rounded `<= 5,219 T` cap wrapper directly compatible with
`Koala7065.Switch.protocol_7065_of_scalar_and_range2` once `nominalListCap7065` is adjusted. -/
abbrev listCap7065_5219T : ℕ := 5219000000000000

private theorem tariff_final_0 : checkJRangeFinal 0 5 = true := by decide +kernel
private theorem tariff_final_5 : checkJRangeFinal 5 5 = true := by decide +kernel
private theorem tariff_final_10 : checkJRangeFinal 10 5 = true := by decide +kernel
private theorem tariff_final_15 : checkJRangeFinal 15 5 = true := by decide +kernel
private theorem tariff_final_20 : checkJRangeFinal 20 5 = true := by decide +kernel
private theorem tariff_final_25 : checkJRangeFinal 25 5 = true := by decide +kernel
private theorem tariff_final_30 : checkJRangeFinal 30 5 = true := by decide +kernel
private theorem tariff_final_35 : checkJRangeFinal 35 3 = true := by decide +kernel

theorem list_tariff_final_7065 (a : P5_8.Jn)
    (capacity : 0 < a.B → donorMargin7065 ≤ (i4.gap A7065 + 2) * P5_8.Gq a)
    (top_index : 2 * a.C ≤ a.J) (top_total : a.C ≤ a.B) (index_total : a.J ≤ a.B + a.C) :
    commonFeeGraph7065 a + offCommonFee7065 a + nonregularLadderFee7065 <
      i4.gap A7065 * (finalListCap7065 + 1) := by
  rcases a with ⟨b, j, c⟩
  obtain ⟨hj, hb⟩ := limits7065 capacity top_total index_total
  rw [totalGraph7065_eq ⟨b, j, c⟩ top_index top_total index_total]
  have hle : totalGraph7065 ⟨b, j, c⟩ ≤ 249099669176401959313 := by
    by_cases h5 : j < 5
    · exact checkJRangeFinal_sound 0 5 tariff_final_0 j (by omega) h5 c b top_index top_total index_total hb
    · by_cases h10 : j < 10
      · exact checkJRangeFinal_sound 5 5 tariff_final_5 j (by omega) h10 c b top_index top_total index_total hb
      · by_cases h15 : j < 15
        · exact checkJRangeFinal_sound 10 5 tariff_final_10 j (by omega) h15 c b top_index top_total index_total hb
        · by_cases h20 : j < 20
          · exact checkJRangeFinal_sound 15 5 tariff_final_15 j (by omega) h20 c b top_index top_total index_total hb
          · by_cases h25 : j < 25
            · exact checkJRangeFinal_sound 20 5 tariff_final_20 j (by omega) h25 c b top_index top_total index_total hb
            · by_cases h30 : j < 30
              · exact checkJRangeFinal_sound 25 5 tariff_final_25 j (by omega) h30 c b top_index top_total index_total hb
              · by_cases h35 : j < 35
                · exact checkJRangeFinal_sound 30 5 tariff_final_30 j (by omega) h35 c b top_index top_total index_total hb
                · exact checkJRangeFinal_sound 35 3 tariff_final_35 j (by omega) (by omega) c b top_index top_total index_total hb
  exact hle.trans_lt (by decide)

/-- **Unconditional Final `ScalarList` Theorem at `70.65` (`A = 178,808`)**:
`CJ0.ScalarList 178808 5218167651431844` (`<= 5,219 T`), powered unconditionally by
`small7065`, `P5_8.bo8`, `nonregular_ladder_7065`, and `GraphSurface7044`. -/
theorem scalar_list_7065_final : CJ0.ScalarList A7065 finalListCap7065 := by
  change i4.axW A7065 finalListCap7065
  classical
  intro w
  have hfin : (i4.close A7065 w).Finite :=
    ReedSolomon.closePolynomialSet_finite node w (show i4.k ≤ A7065 from agreement_ok_7065.gt_degree)
  obtain ⟨Q, hQ, hQ_wt, hroot⟩ := small_equation_weighted_7065 w
  obtain ⟨d⟩ := companion_exists_7065 w Q hQ hroot
  obtain ⟨F, hF⟩ := factor_charts_7065 hQ d
  let T := hfin.toFinset
  let commonMarks := T.filter fun f => PolynomialDifferential.differentialSpecialization d.common f = 0
  let offCommon := T.filter fun f => PolynomialDifferential.differentialSpecialization d.common f ≠ 0
  let U := offCommon.filter (i4.ae8 Q)
  let V := offCommon.filter fun f => ¬ i4.ae8 Q f
  have ht (f : Polynomial K) (hf : f ∈ T) : f ∈ i4.close A7065 w := hfin.mem_toFinset.mp hf
  have hs (f : Polynomial K) (hf : f ∈ offCommon) : f ∈ i4.close A7065 w := ht f (Finset.mem_filter.mp hf).1
  have hz := common_count_graph_7065 (T := commonMarks) (fun f hf => ht f (Finset.mem_filter.mp hf).1)
    hQ.1 hQ_wt d.common_ne d.common_dvd d.allocation (fun _ hf => (Finset.mem_filter.mp hf).2)
  have hu := off_common_count_7065 hQ.1 d (F := F) (T := U) (fun f hf => hs f (Finset.mem_filter.mp hf).1)
    (fun f hf => hF f (hs f (Finset.mem_filter.mp hf).1) (Finset.mem_filter.mp hf).2
      (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2)
  have hv := nonregular_ladder_7065 (T := V) (fun f hf => hs f (Finset.mem_filter.mp hf).1)
    hQ (fun f hf => ⟨hroot f (hs f (Finset.mem_filter.mp hf).1), (Finset.mem_filter.mp hf).2⟩)
  have hzs : commonMarks.card + offCommon.card = T.card := Finset.card_filter_add_card_filter_not ..
  have huv : U.card + V.card = offCommon.card := Finset.card_filter_add_card_filter_not ..
  have hcard : i4.gap A7065 * T.card < i4.gap A7065 * (finalListCap7065 + 1) := by
    rw [← hzs, ← huv, ← add_assoc, Nat.mul_add, Nat.mul_add]
    exact (Nat.add_le_add (Nat.add_le_add hz hu) hv).trans_lt
      (list_tariff_final_7065 _ d.allocation.capacity d.allocation.top_index
        d.allocation.top_total d.allocation.index_total)
  exact ⟨hfin, by
    rw [Set.ncard_eq_toFinset_card _ hfin]
    by_contra! h
    exact (Nat.not_lt_of_ge (Nat.mul_le_mul_left (i4.gap A7065) (Nat.succ_le_of_lt h))) hcard⟩

/-- Unconditional rounded wrapper `CJ0.ScalarList A7065 5219000000000000` (`5,219 T`)
for direct wiring into `Koala7065.Switch.protocol_7065_of_scalar_and_range2`. -/
theorem scalar_list_7065_5219T : CJ0.ScalarList A7065 listCap7065_5219T := by
  change i4.axW A7065 listCap7065_5219T
  intro w
  obtain ⟨hfin, hcard⟩ := scalar_list_7065_final w
  exact ⟨hfin, hcard.trans (by decide)⟩

end
end Koala7065.ScalarGraph

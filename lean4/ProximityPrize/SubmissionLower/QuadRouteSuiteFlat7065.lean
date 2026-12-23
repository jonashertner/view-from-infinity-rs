import ProximityPrize.SubmissionLower.QuadRouteSuiteGeo7065

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

/-!
# Order-3 Flat/A^4 Counting, Power-Ray Fees & `Suite6Cfg`/`Sound6` (`QuadRouteSuiteFlat7065.lean`)

1. Flat/A^4 static curve counting (`flat6_cut_z`, `flat6_count_A4`), coordinate mass bounds, and
   general-`q0` 2-branch power-ray multiplicity fees (`fee4_*_ray6`, `fee5_*_ray6`, `fee6_mark_ray6`).
2. General `(D2, w2, A2, B2, e, q0, m2, lo, hi, c)` 2-branch power-ray cutting tower
   (`Suite6Cfg`, `Sound6`, `SuiteTower6.count`, `suite3_subT_count_7065`, `suite3_subT_of_cert_7065`).
3. Certified 36-band Range-2 (`201 ≤ h ≤ 3849`) closure (`suite6Bands7065`, `suite3_subT_range2_7065`,
   peak `262,314 T <= 269,648 T`).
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
open Koala6979 Koala6979.Solve15
open Koala7054.Rect (Axes movingAt liftIdeal ray ray_generic ray_out)
open Koala7054.Rect.Ladder (shadow shadow_change lift_row shiftD limit)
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

section SuiteTower6

section PowerRayAndGeo6Sec
set_option synthInstance.maxHeartbeats 100000
/-- **Case 3 (Flat `d6 S = 2`, `dim (flatIdeal6 S) = 1`, `S ≠ C_S.map C`):**
Cuts `S` by a generic `z - c ∈ Z1` (slot 5) while keeping `(liftIdeal6 (cut S (z - c))) ∩ BaseField[Y,Z,E,W] = flatIdeal6 S`,
yielding BOTH `affineDegree (flatIdeal6 S) ≤ mass6 D S {4, 5}` (Case 3a) AND
`¬ movingAt6 (liftIdeal6 S) 5 → p7000 * affineDegree (flatIdeal6 S) ≤ mass6 D S {4, 5}` (Case 3b)! -/
lemma flat6_cut_z {S : Ideal Poly6} {D : Bounds6}
    (hS : S.IsPrime) (hdimS : d6 S = 2) (hBS : Bound6 S 2)
    (hne : S ≠ (S.comap Polynomial.C).map Polynomial.C)
    (hFdim : (MvPolynomial.affineHilbertPolynomial (flatIdeal6 S)).natDegree = 1)
    (hD4 : D.c 4 = (box5 3 3, 0) ∧ D.b 4 = 0)
    (hD5 : leClass5 (zeroCap5, 1) (D.c 5)) :
    MvPolynomial.affineDegree (flatIdeal6 S) ≤ mass6 D S {4, 5} ∧
    (¬ movingAt6 (liftIdeal6 S) 5 → (p7000 : ℚ) * MvPolynomial.affineDegree (flatIdeal6 S) ≤ mass6 D S {4, 5}) := by
  set F_S := flatIdeal6 S
  set C_S := S.comap Polynomial.C
  have hFp : F_S.IsPrime := flatIdeal6_isPrime hS
  have hCp : C_S.IsPrime := Ideal.IsPrime.comap Polynomial.C
  have : IsDomain (MvPolynomial (Fin 4) BaseField ⧸ F_S) := Ideal.Quotient.isDomain F_S
  -- Step 1: `C_S = F_S.map emb45`!
  have hF_comap : C_S.comap emb45.toRingHom = F_S := by
    ext f; change Polynomial.C (emb45 f) ∈ S ↔ MvPolynomial.rename front4 f ∈ liftIdeal6 S
    have hpk : pack6 BaseField (Polynomial.C (emb45 f)) = MvPolynomial.rename front4 f := by
      rw [pack6_C, emb45, MvPolynomial.rename_rename]; rfl
    rw [← mem_pack6, hpk]
  have hmap_le : F_S.map emb45.toRingHom ≤ C_S := Ideal.map_le_iff_le_comap.mpr hF_comap.ge
  have he45_emb : ∀ f : MvPolynomial (Fin 4) BaseField, e45 (emb45 f) = Polynomial.C f := fun f => by
    induction f using MvPolynomial.induction_on with
    | C c => simp [e45, emb45]
    | add a b ha hb => rw [map_add, map_add, ha, hb, Polynomial.C_add]
    | mul_X a j ha => rw [map_mul, map_mul, ha, Polynomial.C_mul]; congr 1; fin_cases j <;> simp [e45, emb45]
  have hmap_e45 : (F_S.map emb45.toRingHom).map e45.toRingHom = F_S.map Polynomial.C := by
    rw [Ideal.map_map]; congr 1; exact RingHom.ext fun f => he45_emb f
  have hmap_prime : (F_S.map emb45.toRingHom).IsPrime := by
    have hCpr : (F_S.map (Polynomial.C : MvPolynomial (Fin 4) BaseField →+* Polynomial (MvPolynomial (Fin 4) BaseField))).IsPrime := by
      rw [← ker_mapRingHom_quotient]; exact RingHom.ker_isPrime _
    have hback := Ideal.IsPrime.comap e45.toRingHom (hK := hCpr)
    rwa [← hmap_e45, Ideal.comap_map_of_bijective e45.toRingHom e45.bijective] at hback
  have hdim_CS : 2 ≤ (MvPolynomial.affineHilbertPolynomial C_S).natDegree := by
    obtain ⟨hpr_map, hdim_map⟩ := dim_map_C6 hCp
    have hlt := strict_dim6 hpr_map hS (lt_of_le_of_ne (Ideal.map_le_iff_le_comap.mpr le_rfl) hne.symm)
    omega
  have hdim_Fmap : (MvPolynomial.affineHilbertPolynomial (F_S.map emb45.toRingHom)).natDegree = 2 := by
    -- `Poly5s ⧸ F_S.map emb45` has `e45`-image `(Poly4_0 ⧸ F_S)[z]`, cut by `X 4` gives `Poly4_0 ⧸ F_S` of dim 1!
    have hX4not : MvPolynomial.X (4 : Fin 5) ∉ F_S.map emb45.toRingHom := fun hm => by
      have hmC : Polynomial.X ∈ F_S.map (Polynomial.C : _ →+* Polynomial _) := by
        rw [show (Polynomial.X : Polynomial _) = e45 (MvPolynomial.X 4) by simp [e45], ← hmap_e45]; exact Ideal.mem_map_of_mem _ hm
      rw [← ker_mapRingHom_quotient, RingHom.mem_ker, Polynomial.coe_mapRingHom] at hmC
      have h1 := congrArg (fun p : Polynomial (MvPolynomial (Fin 4) BaseField ⧸ F_S) => p.coeff 1) hmC
      rw [Polynomial.coeff_map, Polynomial.coeff_X_one, Polynomial.coeff_zero, map_one] at h1; exact one_ne_zero h1
    let ev0 : Poly5s →ₐ[BaseField] (MvPolynomial (Fin 4) BaseField ⧸ F_S) :=
      ((Ideal.Quotient.mkₐ BaseField F_S).comp (Polynomial.eval₂AlgHom (AlgHom.id BaseField _) 0
        (fun _ => Commute.all _ _))).comp e45.toAlgHom
    have hsurj : Function.Surjective ev0 := fun y => by
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨emb45 f, by simp [ev0, he45_emb]⟩
    have hker : RingHom.ker ev0.toRingHom = F_S.map emb45.toRingHom ⊔ Ideal.span {MvPolynomial.X (4 : Fin 5)} := by
      apply le_antisymm
      · intro q hq
        have hsub : e45 q - Polynomial.C (Polynomial.eval 0 (e45 q)) ∈ Ideal.span {Polynomial.X} :=
          Ideal.mem_span_singleton.mpr (by simpa using Polynomial.X_sub_C_dvd_sub_C_eval (p := e45 q) (a := (0 : MvPolynomial (Fin 4) BaseField)))
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hsub
        have h0m : Polynomial.eval 0 (e45 q) ∈ F_S := Ideal.Quotient.eq_zero_iff_mem.mp (RingHom.mem_ker.mp hq)
        have hq_eq : q = emb45 (Polynomial.eval 0 (e45 q)) + MvPolynomial.X 4 * e45.symm r := by
          apply e45.injective; rw [map_add, he45_emb, map_mul, show e45 (MvPolynomial.X 4) = Polynomial.X by simp [e45],
            AlgEquiv.apply_symm_apply]; linear_combination hr
        rw [hq_eq]; exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ h0m))
          (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨e45.symm r, rfl⟩))
      · refine sup_le (Ideal.map_le_iff_le_comap.mpr fun f hf => by
          rw [Ideal.mem_comap, RingHom.mem_ker]; change Ideal.Quotient.mk F_S (Polynomial.eval 0 (e45 (emb45 f))) = 0
          rw [he45_emb, Polynomial.eval_C]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hf)
          ((Ideal.span_singleton_le_iff_mem _).mpr (by
            rw [RingHom.mem_ker]; change Ideal.Quotient.mk F_S (Polynomial.eval 0 (e45 (MvPolynomial.X 4))) = 0
            rw [show e45 (MvPolynomial.X 4) = Polynomial.X by simp [e45], Polynomial.eval_X, map_zero]))
    have hcut_pr : (F_S.map emb45.toRingHom ⊔ Ideal.span {MvPolynomial.X (4 : Fin 5)}).IsPrime := by
      rw [← hker]; exact RingHom.ker_isPrime _
    have hcut_dim : (MvPolynomial.affineHilbertPolynomial (F_S.map emb45.toRingHom ⊔ Ideal.span {MvPolynomial.X (4 : Fin 5)})).natDegree = 1 := by
      let eQ := (Ideal.quotientEquivAlgOfEq BaseField hker.symm).trans (Ideal.quotientKerAlgEquivOfSurjective hsurj)
      rw [← hFdim]; exact le_antisymm
        (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_injective eQ.toAlgHom eQ.injective)
        (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_injective eQ.symm.toAlgHom eQ.symm.injective)
    obtain ⟨hM1, hD1⟩ := dim_map_C6 hmap_prime
    obtain ⟨hM2, hD2⟩ := dim_map_C6 hcut_pr
    have hX4C_not : Polynomial.C (MvPolynomial.X (4 : Fin 5)) ∉ (F_S.map emb45.toRingHom).map Polynomial.C := fun hm => by
      rw [← ker_mapRingHom_quotient, RingHom.mem_ker, Polynomial.coe_mapRingHom] at hm
      have h0 := congrArg (fun p : Polynomial _ => p.coeff 0) hm
      rw [Polynomial.coeff_map, Polynomial.coeff_C_zero, Polynomial.coeff_zero, Ideal.Quotient.eq_zero_iff_mem] at h0
      exact hX4not h0
    have hcut6 : cut ((F_S.map emb45.toRingHom).map Polynomial.C) (Polynomial.C (MvPolynomial.X (4 : Fin 5))) =
        (F_S.map emb45.toRingHom ⊔ Ideal.span {MvPolynomial.X (4 : Fin 5)}).map Polynomial.C := by
      rw [cut, Ideal.map_sup, Ideal.map_span, Set.image_singleton]
    have hmin6 : (cut ((F_S.map emb45.toRingHom).map Polynomial.C) (Polynomial.C (MvPolynomial.X (4 : Fin 5)))).IsMinimalPrime
        ((F_S.map emb45.toRingHom ⊔ Ideal.span {MvPolynomial.X (4 : Fin 5)}).map Polynomial.C) := by
      rw [hcut6]; exact ⟨⟨hM2, le_rfl⟩, fun _ h _ => h.2⟩
    have hnext := next_dim6 hM1 hX4C_not hmin6
    omega
  have hCS_eq : C_S = F_S.map emb45.toRingHom := by
    by_contra hne_C
    obtain ⟨hM1, hD1⟩ := dim_map_C6 hmap_prime
    obtain ⟨hM2, hD2⟩ := dim_map_C6 hCp
    have hlt := strict_dim6 hM1 hM2 (lt_of_le_of_ne (Ideal.map_mono hmap_le) fun heq_m => hne_C (by
      ext f; have h := congrArg (fun J : Ideal Poly6 => Polynomial.C f ∈ J) heq_m
      have := hmap_prime; have := hCp
      have hmemC (I : Ideal Poly5s) [I.IsPrime] : Polynomial.C f ∈ I.map Polynomial.C ↔ f ∈ I := by
        rw [← ker_mapRingHom_quotient, RingHom.mem_ker, Polynomial.coe_mapRingHom]
        exact ⟨fun h0 => by
          have := congrArg (fun p : Polynomial (Poly5s ⧸ I) => p.coeff 0) h0
          simpa [Ideal.Quotient.eq_zero_iff_mem] using this,
          fun hf => by ext k; rw [Polynomial.coeff_map, Polynomial.coeff_C, Polynomial.coeff_zero]; split_ifs; exact Ideal.Quotient.eq_zero_iff_mem.mpr hf; rfl⟩
      simp only [hmemC] at h; exact iff_of_eq h.symm))
    omega
  -- Step 2: Pick `P ∈ S \ C_S.map C` of minimal `v`-degree `r ≥ 1`, leading coeff `a ∉ C_S`, and clear denominators!
  have hexP : ∃ P : Poly6, P ∈ S ∧ P ∉ C_S.map Polynomial.C := by
    by_contra hall; push Not at hall
    exact hne (le_antisymm hall (Ideal.map_le_iff_le_comap.mpr le_rfl))
  have hexD : ∃ d, ∃ P : Poly6, P ∈ S ∧ P ∉ C_S.map Polynomial.C ∧ P.natDegree = d :=
    let ⟨P, h1, h2⟩ := hexP; ⟨P.natDegree, P, h1, h2, rfl⟩
  set r := Nat.find hexD
  obtain ⟨P, hPS, hPnot, hPdeg⟩ := Nat.find_spec hexD
  change P.natDegree = r at hPdeg
  have hPmin : ∀ Q : Poly6, Q ∈ S → Q ∉ C_S.map Polynomial.C → r ≤ Q.natDegree := fun Q h1 h2 =>
    Nat.find_min' hexD ⟨Q, h1, h2, rfl⟩
  have hr_pos : 1 ≤ r := by
    by_contra h0; have hr0 : r = 0 := by omega
    rw [hr0] at hPdeg
    have hPC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hPdeg
    have hP0C : P.coeff 0 ∈ C_S := by change Polynomial.C (P.coeff 0) ∈ S; rwa [← hPC]
    exact hPnot (by rw [hPC]; exact Ideal.mem_map_of_mem _ hP0C)
  set a : Poly5s := P.leadingCoeff
  have ha_not : a ∉ C_S := fun haC => by
    let P' := P - Polynomial.C a * Polynomial.X ^ r
    have hP'S : P' ∈ S := S.sub_mem hPS (S.mul_mem_right _ haC)
    have hP'not : P' ∉ C_S.map Polynomial.C := fun hm =>
      hPnot (by rw [show P = P' + Polynomial.C a * Polynomial.X ^ r by ring]; exact Ideal.add_mem _ hm (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ haC)))
    have hlt_deg : P'.natDegree < r := by
      have h1 : P'.coeff r = 0 := by simp [P', a, Polynomial.leadingCoeff, hPdeg]
      have hle : P'.natDegree ≤ r := (Polynomial.natDegree_sub_le _ _).trans (max_le hPdeg.le
        ((Polynomial.natDegree_mul_le).trans (by simp [Polynomial.natDegree_C])))
      rcases lt_or_eq_of_le hle with hlt | heq'
      · exact hlt
      · exfalso
        have hP'0 : P' ≠ 0 := fun h0 => hP'not (by rw [h0]; exact Ideal.zero_mem _)
        have hnz := Polynomial.leadingCoeff_ne_zero.mpr hP'0
        rw [Polynomial.leadingCoeff, heq'] at hnz; exact hnz h1
    exact absurd (hPmin P' hP'S hP'not) (not_le_of_gt hlt_deg)
  have hdiv_all : ∀ Q : Poly6, Q ∈ S → ∃ k : ℕ, Polynomial.C a ^ k * Q ∈ C_S.map Polynomial.C ⊔ Ideal.span {P} := by
    intro Q
    induction hd : Q.natDegree using Nat.strong_induction_on generalizing Q with
    | ind d ih =>
      intro hQS
      by_cases hQ0 : Q ∈ C_S.map Polynomial.C
      · exact ⟨0, by simpa using Ideal.mem_sup_left hQ0⟩
      · have hd_ge : r ≤ d := hd ▸ hPmin Q hQS hQ0
        let Q' := Polynomial.C a * Q - Polynomial.C (Q.leadingCoeff) * Polynomial.X ^ (d - r) * P
        have hQ'S : Q' ∈ S := S.sub_mem (S.mul_mem_left _ hQS) (S.mul_mem_left _ hPS)
        have hQ'deg : Q'.natDegree < d := by
          have hle1 : (Polynomial.C a * Q).natDegree ≤ d :=
            Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C, zero_add, hd])
          have hle2 : (Polynomial.C Q.leadingCoeff * Polynomial.X ^ (d - r) * P).natDegree ≤ d :=
            Polynomial.natDegree_mul_le.trans (by
              have h1 := Polynomial.natDegree_mul_le (p := Polynomial.C Q.leadingCoeff) (q := Polynomial.X ^ (d - r))
              rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow] at h1
              rw [hPdeg]; omega)
          have hle : Q'.natDegree ≤ d := (Polynomial.natDegree_sub_le _ _).trans (max_le hle1 hle2)
          by_cases hQ'0 : Q' = 0
          · rw [hQ'0, Polynomial.natDegree_zero]; omega
          · rcases lt_or_eq_of_le hle with hlt | heq'
            · exact hlt
            · exfalso; have hnz := Polynomial.leadingCoeff_ne_zero.mpr hQ'0
              rw [Polynomial.leadingCoeff, heq'] at hnz
              apply hnz; simp only [Q', Polynomial.coeff_sub, Polynomial.coeff_C_mul]
              rw [show Polynomial.C Q.leadingCoeff * Polynomial.X ^ (d - r) * P =
                Polynomial.C Q.leadingCoeff * (Polynomial.X ^ (d - r) * P) by ring,
                Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', ite_eq_left (Nat.sub_le d r),
                show d - (d - r) = r by omega, ← hPdeg, ← Polynomial.leadingCoeff, ← hd, ← Polynomial.leadingCoeff]
              ring
        obtain ⟨k, hk⟩ := ih Q'.natDegree hQ'deg Q' rfl hQ'S
        refine ⟨k + 1, ?_⟩
        rw [pow_succ, mul_assoc, show Polynomial.C a * Q = Q' + Polynomial.C Q.leadingCoeff * Polynomial.X ^ (d - r) * P by ring, mul_add]
        exact Ideal.add_mem _ hk (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self P))))
  obtain ⟨G, hG⟩ := IsNoetherian.noetherian S
  choose kOf hkOf using fun g : G => hdiv_all g.1 (by rw [← hG]; exact Ideal.subset_span g.2)
  let N := G.attach.sup kOf
  have hunif : ∀ s ∈ S, Polynomial.C a ^ N * s ∈ C_S.map Polynomial.C ⊔ Ideal.span {P} := fun s hs => by
    rw [← hG] at hs
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy => by rw [mul_add]; exact Ideal.add_mem _ hx hy)
      (fun r0 x _ hx => by rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ hx) hs
    · intro g hg
      have hleN : kOf ⟨g, hg⟩ ≤ N := Finset.le_sup (f := kOf) (Finset.mem_attach _ ⟨g, hg⟩)
      rw [show N = (N - kOf ⟨g, hg⟩) + kOf ⟨g, hg⟩ by omega, pow_add, mul_assoc]
      exact Ideal.mul_mem_left _ _ (hkOf ⟨g, hg⟩)
  -- Step 3: Evaluate `a` in `(Poly4_0 ⧸ F_S)[z]`; since `a ∉ C_S = F_S.map emb45`, pick `c : BaseField` with `ā(c) ≠ 0`!
  let Q4 := MvPolynomial (Fin 4) BaseField ⧸ F_S
  let πF : MvPolynomial (Fin 4) BaseField →+* Q4 := Ideal.Quotient.mk F_S
  let φz : Poly5s →+* Polynomial Q4 := (Polynomial.mapRingHom πF).comp e45.toRingHom
  have hker_φz : RingHom.ker φz = C_S := by
    rw [hCS_eq]; ext q; rw [RingHom.mem_ker]; change Polynomial.mapRingHom πF (e45 q) = 0 ↔ _
    rw [← RingHom.mem_ker, ker_mapRingHom_quotient, ← hmap_e45]
    exact ⟨fun h => by
        have hcm := Ideal.comap_map_of_bijective e45.toRingHom e45.bijective (I := F_S.map emb45.toRingHom)
        rw [← hcm]; exact h,
      fun h => Ideal.mem_map_of_mem _ h⟩
  have hφa_ne : φz a ≠ 0 := fun h0 => ha_not (hker_φz ▸ RingHom.mem_ker.mpr h0)
  have hex_c : ∃ c : BaseField, (φz a).eval (algebraMap BaseField Q4 c) ≠ 0 := by
    have hinjD : Function.Injective (algebraMap BaseField Q4) := RingHom.injective _
    let bad : Finset BaseField := (φz a).roots.toFinset.preimage (algebraMap BaseField Q4) (fun _ _ _ _ h => hinjD h)
    obtain ⟨c, hc⟩ := exists_not_mem_finset_baseField bad
    exact ⟨c, fun h0 => hc (Finset.mem_preimage.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hφa_ne).mpr h0)))⟩
  obtain ⟨c, hc_ne⟩ := hex_c
  let dz : Poly6 := Polynomial.C (MvPolynomial.X (4 : Fin 5) - MvPolynomial.C c)
  have hdz_not : dz ∉ S := fun hm => by
    have h5 : MvPolynomial.X (4 : Fin 5) - MvPolynomial.C c ∈ C_S := hm
    have h0 : φz (MvPolynomial.X (4 : Fin 5) - MvPolynomial.C c) = 0 := RingHom.mem_ker.mp (hker_φz.symm ▸ h5)
    have h1 : φz (MvPolynomial.X (4 : Fin 5) - MvPolynomial.C c) = Polynomial.X - Polynomial.C (algebraMap BaseField Q4 c) := by
      simp [φz, e45, πF, map_sub]; rfl
    rw [h1] at h0; exact Polynomial.X_sub_C_ne_zero _ h0
  -- Evaluate `Poly6 →+* Polynomial Q4` at `z = c`!
  let ev5 : Poly5s →+* Q4 :=
    (Polynomial.evalRingHom (algebraMap BaseField Q4 c)).comp φz
  let ev6 : Poly6 →+* Polynomial Q4 := Polynomial.mapRingHom ev5
  have hev5_CS : ∀ u ∈ C_S, ev5 u = 0 := fun u hu => by
    change (φz u).eval (algebraMap BaseField Q4 c) = 0
    have h0 : φz u = 0 := RingHom.mem_ker.mp (by rw [hker_φz]; exact hu)
    rw [h0, Polynomial.eval_zero]
  have hev5_dz : ev5 (MvPolynomial.X (4 : Fin 5) - MvPolynomial.C c) = 0 := by
    change (φz (MvPolynomial.X (4 : Fin 5) - MvPolynomial.C c)).eval (algebraMap BaseField Q4 c) = 0
    have h1 : φz (MvPolynomial.X (4 : Fin 5) - MvPolynomial.C c) = Polynomial.X - Polynomial.C (algebraMap BaseField Q4 c) := by
      simp [φz, e45, πF, map_sub]; rfl
    rw [h1, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
  have hev5_emb : ∀ f : MvPolynomial (Fin 4) BaseField, ev5 (emb45 f) = πF f := fun f => by
    change (Polynomial.map πF (e45 (emb45 f))).eval _ = πF f
    rw [he45_emb, Polynomial.map_C, Polynomial.eval_C]
  have hev6_P_deg : (ev6 P).natDegree = r := by
    have hlc : ev5 (P.coeff r) ≠ 0 := by rwa [← hPdeg, ← Polynomial.leadingCoeff]
    refine le_antisymm (Polynomial.natDegree_map_le.trans hPdeg.le) (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map]; exact hlc
  -- Show `(liftIdeal6 (cut S dz)).comap (rename front4) = F_S`!
  have hcomap : ∀ f : MvPolynomial (Fin 4) BaseField,
      MvPolynomial.rename front4 f ∈ liftIdeal6 (cut S dz) ↔ f ∈ F_S := fun f => by
    have hpk : MvPolynomial.rename front4 f = pack6 BaseField (Polynomial.C (emb45 f)) := by
      rw [pack6_C, emb45, MvPolynomial.rename_rename]; rfl
    rw [hpk, mem_pack6]
    constructor
    · intro hm
      obtain ⟨s, hs, t, ht, heqt⟩ := Submodule.mem_sup.mp hm
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp ht
      have hmul : Polynomial.C a ^ N * Polynomial.C (emb45 f) =
          Polynomial.C a ^ N * s + (Polynomial.C a ^ N * q) * dz := by rw [← heqt]; ring
      obtain ⟨u, hu, v, hv, hequ⟩ := Submodule.mem_sup.mp (hunif s hs)
      obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hv
      have hev6_C (g : Poly5s) : ev6 (Polynomial.C g) = Polynomial.C (ev5 g) := Polynomial.map_C _
      have hev_u : ev6 u = 0 := by
        refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy => by rw [map_add, hx, hy, add_zero])
          (fun r0 x _ hx => by rw [smul_eq_mul, map_mul, hx, mul_zero]) hu
        rintro _ ⟨g, hg, rfl⟩; rw [hev6_C, hev5_CS g hg, map_zero]
      have hev_dz : ev6 dz = 0 := by rw [show dz = Polynomial.C (MvPolynomial.X (4 : Fin 5) - MvPolynomial.C c) from rfl, hev6_C, hev5_dz, map_zero]
      have hC_eq : Polynomial.C (ev5 a ^ N * πF f) = ev6 P * ev6 w := by
        have h1 := congrArg ev6 hmul
        rw [← hequ, map_add, map_add, map_mul, map_mul, map_pow, map_mul, hev_u, zero_add, hev_dz, mul_zero, add_zero,
          hev6_C, hev6_C, hev5_emb, ← map_pow, ← map_mul] at h1
        exact h1
      have hw0 : ev6 w = 0 := by
        by_contra hne_w
        have hPne : ev6 P ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hev6_P_deg; omega
        have hd_rhs := congrArg Polynomial.natDegree hC_eq
        rw [Polynomial.natDegree_C, Polynomial.natDegree_mul hPne hne_w, hev6_P_deg] at hd_rhs; omega
      rw [hw0, mul_zero] at hC_eq
      have hzero : ev5 a ^ N * πF f = 0 := Polynomial.C_eq_zero.mp hC_eq
      exact Ideal.Quotient.eq_zero_iff_mem.mp ((mul_eq_zero.mp hzero).resolve_left (pow_ne_zero N hc_ne))
    · intro hf; exact Ideal.mem_sup_left (mem_pack6.mp (by rw [← hpk]; exact hf))
  -- Apply `cut_mass6` + `Separate6.price` (both Case 3a and Case 3b)!
  have := hS
  have hreg : IsLeftRegular (Ideal.Quotient.mk S dz) :=
    IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hdz_not)
  have hBcut : Bound6 (cut S dz) 1 := after_section6 hreg hBS
  have hdz_sz : Size6 dz (D.c 5) (D.b 5) :=
    size6_mono hD5 (Nat.zero_le _) (size6_C_X_sub_C 4 c ⟨fun h => by simp at h, fun _ => le_rfl⟩)
  have hcut_le : mass6 D (cut S dz) {4} ≤ mass6 D S {4, 5} := by
    have h := cut_mass6 D S {4} 5 (by decide) (by simpa using hBS) dz hdz_sz hreg
    rwa [show insert (5 : Fin 6) ({4} : Finset (Fin 6)) = {4, 5} by decide] at h
  have hfits : FitsProjection6 D {4} front4 :=
    fitsProjection6_spatial ⟨4, by simp⟩ (fun i hi => by rw [Finset.mem_singleton.mp hi]; exact hD4)
  refine ⟨?_, fun hn5 => ?_⟩
  · have hsep1 : Separate6 F_S (liftIdeal6 (cut S dz)) (MvPolynomial.rename front4) (fun _ : Fin 1 => 1) :=
      fun g hg i => by fin_cases i; simp only [Fin.sum_univ_one, one_mul] at hg; exact (hcomap _).mp hg
    have h1 := hsep1.price hfits (by simpa using hBcut) (by simpa using hFdim)
    rw [Nat.cast_one, one_mul] at h1; exact h1.trans hcut_le
  · have hsimp : simple6 (liftIdeal6 (cut S dz)) 5 4 := fun g hg _ => by
      have hsup : liftIdeal6 (cut S dz) = liftIdeal6 S ⊔ Ideal.span {pack6 BaseField dz} := by
        rw [cut, liftIdeal6, Ideal.map_sup, Ideal.map_span, Set.image_singleton]; rfl
      rw [hsup] at hg ⊢
      obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.mp hg
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp ht
      have hpdz : MvPolynomial.pderiv (5 : Fin 6) (pack6 BaseField dz) = 0 := by
        dsimp only [dz]; rw [pack6_C, map_sub, MvPolynomial.rename_X, MvPolynomial.rename_C,
          map_sub, MvPolynomial.pderiv_X_of_ne (by decide), MvPolynomial.pderiv_C, sub_zero]
      rw [map_add, Derivation.leibniz, hpdz, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
      refine Ideal.add_mem _ (Ideal.mem_sup_left (Classical.byContradiction fun h => hn5 ⟨s, hs, h⟩))
        (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨MvPolynomial.pderiv 5 q, rfl⟩))
    have hsep := hsimp.separate6 (by decide) (free_deriv6 fun i => by fin_cases i <;> decide)
      (free_deriv6 fun i => by fin_cases i <;> decide) hcomap le_rfl
    exact (hsep.price hfits (by simpa using hBcut) (by simpa using hFdim)).trans hcut_le

private def simplex4Raw : ℕ → Finset (ℕ × ℕ × ℕ × ℕ) := fun d =>
  (Finset.range (d + 1)).biUnion fun a =>
    (Finset.range (d + 1 - a)).biUnion fun b =>
      (Finset.range (d + 1 - a - b)).biUnion fun c =>
        (Finset.range (d + 1 - a - b - c)).image fun e => (a, b, c, e)

private lemma card_simplex4Raw (d : ℕ) :
    24 * (simplex4Raw d).card = (d + 1) * (d + 2) * (d + 3) * (d + 4) := by
  have h1 (n : ℕ) : 2 * (∑ c ∈ Finset.range (n + 1), (n + 1 - c)) = (n + 1) * (n + 2) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ']; simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
      rw [mul_add, ih]; ring
  have h2' (n : ℕ) : 6 * (∑ b ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1 - b), (n + 1 - b - c)) =
      (n + 1) * (n + 2) * (n + 3) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ']; simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
      have h0 := h1 (n + 1)
      calc 6 * ((∑ b ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1 - b), (n + 1 - b - c)) +
              ∑ c ∈ Finset.range (n + 2), (n + 2 - c))
          = 6 * (∑ b ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1 - b), (n + 1 - b - c)) +
            3 * (2 * ∑ c ∈ Finset.range (n + 2), (n + 2 - c)) := by ring
        _ = (n + 1) * (n + 2) * (n + 3) + 3 * ((n + 2) * (n + 3)) := by rw [ih, h0]
        _ = (n + 2) * (n + 3) * (n + 4) := by ring
  have h3 (n : ℕ) : 24 * (∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 - a),
      ∑ c ∈ Finset.range (n + 1 - a - b), (n + 1 - a - b - c)) =
      (n + 1) * (n + 2) * (n + 3) * (n + 4) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ']; simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
      have h0 := h2' (n + 1)
      calc 24 * ((∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 - a),
                ∑ c ∈ Finset.range (n + 1 - a - b), (n + 1 - a - b - c)) +
              ∑ b ∈ Finset.range (n + 2), ∑ c ∈ Finset.range (n + 2 - b), (n + 2 - b - c))
          = 24 * (∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 - a),
                ∑ c ∈ Finset.range (n + 1 - a - b), (n + 1 - a - b - c)) +
            4 * (6 * ∑ b ∈ Finset.range (n + 2), ∑ c ∈ Finset.range (n + 2 - b), (n + 2 - b - c)) := by ring
        _ = (n + 1) * (n + 2) * (n + 3) * (n + 4) + 4 * ((n + 2) * (n + 3) * (n + 4)) := by rw [ih, h0]
        _ = (n + 2) * (n + 3) * (n + 4) * (n + 5) := by ring
  have hcard : (simplex4Raw d).card = ∑ a ∈ Finset.range (d + 1), ∑ b ∈ Finset.range (d + 1 - a),
      ∑ c ∈ Finset.range (d + 1 - a - b), (d + 1 - a - b - c) := by
    unfold simplex4Raw
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.card_image_of_injective _ (fun x y h => by simpa using h), Finset.card_range]
        · intro c1 _ c2 _ hne; refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
          exact hne (by simpa using congrArg (fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1) heq.symm)
      · intro b1 _ b2 _ hne; refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
        obtain ⟨_, _, hx1⟩ := Finset.mem_biUnion.mp h1; obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨_, _, hx2⟩ := Finset.mem_biUnion.mp h2; obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hx2
        exact hne (by simpa using congrArg (fun p : ℕ × ℕ × ℕ × ℕ => p.2.1) heq.symm)
    · intro a1 _ a2 _ hne; refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
      obtain ⟨_, _, hx1⟩ := Finset.mem_biUnion.mp h1; obtain ⟨_, _, hy1⟩ := Finset.mem_biUnion.mp hx1
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hy1
      obtain ⟨_, _, hx2⟩ := Finset.mem_biUnion.mp h2; obtain ⟨_, _, hy2⟩ := Finset.mem_biUnion.mp hx2
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hy2
      exact hne (by simpa using congrArg (fun p : ℕ × ℕ × ℕ × ℕ => p.1) heq.symm)
  rw [hcard]; exact h3 d

private def toExp5 (t : ℕ × ℕ × ℕ × ℕ) : Fin 5 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![t.1, t.2.1, t.2.2.1, t.2.2.2, 0]

private lemma toExp5_inj : Function.Injective toExp5 := fun x y h => by
  have h0 := congrArg (fun m : Fin 5 →₀ ℕ => m 0) h
  have h1 := congrArg (fun m : Fin 5 →₀ ℕ => m 1) h
  have h2 := congrArg (fun m : Fin 5 →₀ ℕ => m 2) h
  have h3 := congrArg (fun m : Fin 5 →₀ ℕ => m 3) h
  simp [toExp5] at h0 h1 h2 h3
  ext <;> assumption

private def laid5 (R : Ideal (MvPolynomial (Fin 4) BaseField)) : Ideal Poly5s :=
  R.comap proj54.toRingHom

private lemma laid5_props {R : Ideal (MvPolynomial (Fin 4) BaseField)} (hR : R.IsPrime)
    (hd1 : (MvPolynomial.affineHilbertPolynomial R).natDegree = 1) :
    (laid5 R).IsPrime ∧ G5 ∈ laid5 R ∧ DimLE5 (laid5 R) 1 ∧ ¬ DimLE5 (laid5 R) 0 ∧
    curveDeg5 (laid5 R) (box5 3 3, 0) ≤ 3 * MvPolynomial.affineDegree R := by
  have hLp : (laid5 R).IsPrime := Ideal.IsPrime.comap proj54.toRingHom
  have hG5 : G5 ∈ laid5 R := by
    change proj54 (MvPolynomial.X 4) ∈ R; simp [proj54]
  have hproj_emb : ∀ f : MvPolynomial (Fin 4) BaseField, proj54 (emb45 f) = f := fun f => by
    induction f using MvPolynomial.induction_on with
    | C c => simp [proj54, emb45]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | mul_X a j ha => rw [map_mul, map_mul, ha]; congr 1; fin_cases j <;> simp [proj54, emb45]
  have hsurj : Function.Surjective ((Ideal.Quotient.mkₐ BaseField R).comp proj54) := fun y => by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨emb45 f, by simp [hproj_emb]⟩
  have hker : RingHom.ker (((Ideal.Quotient.mkₐ BaseField R).comp proj54).toRingHom) = laid5 R := by
    ext p; simp [laid5, RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
  let eQ := (Ideal.quotientEquivAlgOfEq BaseField hker.symm).trans (Ideal.quotientKerAlgEquivOfSurjective hsurj)
  have hnat : (MvPolynomial.affineHilbertPolynomial (laid5 R)).natDegree = 1 := by
    rw [← hd1]; exact le_antisymm
      (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_injective eQ.toAlgHom eQ.injective)
      (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_injective eQ.symm.toAlgHom eQ.symm.injective)
  have hD1 : DimLE5 (laid5 R) 1 := (dimLE5_iff_hilbert_le hLp.ne_top 1).mpr hnat.le
  have hnd0 : ¬ DimLE5 (laid5 R) 0 := fun h0 => by
    have := (dimLE5_iff_hilbert_le hLp.ne_top 0).mp h0; omega
  -- Prove `curveDeg5 (laid5 R) (box5 3 3, 0) ≤ 3 * affineDegree R` via `gradedHilbert6_curve_linear_pub`!
  have hdeg_le : curveDeg5 (laid5 R) (box5 3 3, 0) ≤ 3 * MvPolynomial.affineDegree R := by
    let cs : Fin 5 → Class5 := ![(box5 3 3, 0), unitClass5, unitClass5, unitClass5, unitClass5]
    have hcs : ∀ j : Fin 5, Chamber5 (cs j).1 := fun j => by
      fin_cases j <;> simp [cs, box5, unitClass5, unitCap5, Chamber5]
    let B := family5 cs
    have h0B : ∀ i, 0 ∈ B i := zero_mem_family5 cs
    obtain ⟨p, hp⟩ := exists_represents6_local B (ext6 (laid5 R))
    have hdeg_p : p.totalDegree ≤ 1 := totalDegree_le_of_represents6 B h0B (ext6 (laid5 R)) hD1 hp
    have hcurv : curveDeg5 (laid5 R) (box5 3 3, 0) = p.coeff (squarefree6 {0}) / 6 := by
      have h1 := mixedDeg5_curve_eq_curveDeg5_at hD1 hcs (i := 0) (by decide) (by decide) (by decide)
      have h2 := mixedDegree6_eq 6 B h0B (ext6 (laid5 R)) {0} hp
      change curveDeg5 (laid5 R) (cs 0) = _
      rw [← h1, mixedDeg5, Finset.image_singleton, show ({Fin.castSucc (0 : Fin 5)} : Finset (Fin 6)) = {0} by decide]
      change mixedDegree6 6 B (ext6 (laid5 R)) {0} = _; rw [h2]; simp
    obtain ⟨N1, hN1⟩ := hp
    have hp_lin (t : Grade6) : MvPolynomial.eval (fun i => (t i : ℚ)) p =
        p.coeff 0 + ∑ i : Fin 6, p.coeff (Finsupp.single i 1) * (t i : ℚ) := by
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
            · subst hji; have := Finset.single_le_sum (f := fun k => e k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j); simp; omega
            · have := Finset.add_le_sum (f := fun k => e k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i) (Finset.mem_univ j) (Ne.symm hji); simp [hji]; omega
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h1.symm⟩)
      rw [Finset.sum_subset hsupp (fun e _ he => by rw [MvPolynomial.notMem_support_iff.mp he, MvPolynomial.monomial_zero, map_zero]),
        Finset.sum_insert (by simp [Finsupp.single_eq_zero]),
        Finset.sum_image (by intro a _ b _ h; exact (Finsupp.single_left_inj (by omega)).mp h)]
      simp only [MvPolynomial.eval_monomial, Finsupp.prod_zero_index, mul_one]
      congr 1; refine Finset.sum_congr rfl fun i _ => by simp
    let x : Fin 6 → ℚ := fun i => p.coeff (Finsupp.single i 1)
    have hx0 : p.coeff (squarefree6 {0}) = x 0 := by simp [x, squarefree6, unitGrade6]
    rw [hcurv, hx0, div_le_iff₀ (by norm_num)]
    obtain ⟨NR, hNR⟩ := Filter.eventually_atTop.1 (MvPolynomial.eventually_eval_affineHilbertPolynomial R)
    set HR := MvPolynomial.affineHilbertPolynomial R
    have hevR (n : ℕ) : HR.eval (n : ℚ) = HR.coeff 0 + MvPolynomial.affineDegree R * (n : ℚ) := by
      rw [Polynomial.eval_eq_sum_range' (n := 2) (by omega), Finset.sum_range_succ, Finset.sum_range_one,
        MvPolynomial.affineDegree, Polynomial.leadingCoeff]; dsimp only [HR] at hd1 ⊢; rw [hd1]; simp
    let M0 := max N1 NR
    refine slope_le_of_ev (a := p.coeff 0 + x 1 * M0 + x 2 * M0 + x 3 * M0 + x 4 * M0 + x 5 * M0)
      (b := HR.coeff 0 + MvPolynomial.affineDegree R * (72 * M0 : ℕ)) M0 fun n hn => ?_
    let t : Grade6 := Finsupp.equivFunOnFinite.symm ![n, M0, M0, M0, M0, M0]
    have ht_ge : ∀ j, N1 ≤ t j := fun j => by fin_cases j <;> simp [t, M0] <;> omega
    have hval := hN1 t ht_ge
    dsimp only at hval
    rw [hp_lin t, Fin.sum_univ_six] at hval
    have hlhs : p.coeff 0 + x 1 * M0 + x 2 * M0 + x 3 * M0 + x 4 * M0 + x 5 * M0 + x 0 * (n : ℚ) =
        (gradedHilbert6 (slot6 B) (gradedIdeal6 B (ext6 (laid5 R))) t : ℚ) := by
      rw [← hval]; simp [t, x]; ring
    rw [hlhs, gradedHilbert6_eq_finrank_restrict B h0B (ext6 (laid5 R)) t]
    -- Drop from `GeoField` to `BaseField` via `shadow_change`!
    let J0 : Ideal Jets6 := (laid5 R).map (MvPolynomial.rename Fin.castSucc).toRingHom ⊔ Ideal.span {MvPolynomial.X (5 : Fin 6)}
    have hext_eq : ext6 (laid5 R) = J0.map (MvPolynomial.map (algebraMap BaseField GeoField)) := by
      unfold ext6 J0
      rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, MvPolynomial.map_X, Ideal.map_map]
      congr 1; exact congrArg (Ideal.map · (laid5 R)) (RingHom.ext fun p => by
        change MvPolynomial.rename Fin.castSucc (MvPolynomial.map (algebraMap BaseField GeoField) p) =
          MvPolynomial.map (algebraMap BaseField GeoField) (MvPolynomial.rename Fin.castSucc p)
        induction p using MvPolynomial.induction_on with
        | C c => simp
        | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
        | mul_X a j ha => rw [map_mul, map_mul, map_mul, map_mul, ha, MvPolynomial.map_X, MvPolynomial.rename_X, MvPolynomial.rename_X, MvPolynomial.map_X])
    have hfin_drop : Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField (diagonalExponents6 B t)).map
        (Ideal.Quotient.mkₐ GeoField (ext6 (laid5 R))).toLinearMap) =
        Module.finrank BaseField (shadow J0 (diagonalExponents6 B t)) := by
      rw [hext_eq]; exact shadow_change (E := GeoField) J0 (diagonalExponents6 B t)
    rw [hfin_drop]
    -- Map `Jets6 ⧸ J0 →ₐ MvPolynomial (Fin 4) BaseField ⧸ R` via `proj64`!
    let proj64 : Jets6 →ₐ[BaseField] MvPolynomial (Fin 4) BaseField :=
      MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3, 0, 0]
    let π64 : Jets6 →ₐ[BaseField] MvPolynomial (Fin 4) BaseField ⧸ R :=
      (Ideal.Quotient.mkₐ BaseField R).comp proj64
    let ev5 : Jets6 →ₐ[BaseField] Poly5s :=
      MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3, MvPolynomial.X 4, 0]
    have hproj_ev5 : ∀ p : Jets6, proj54 (ev5 p) = proj64 p := fun p => by
      induction p using MvPolynomial.induction_on with
      | C c => simp [proj54, ev5, proj64]
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | mul_X a j ha => rw [map_mul, map_mul, map_mul, ha]; congr 1; fin_cases j <;> simp [proj54, ev5, proj64]
    have hproj_ren : ∀ g : Poly5s, proj64 (MvPolynomial.rename Fin.castSucc g) = proj54 g := fun g => by
      induction g using MvPolynomial.induction_on with
      | C c => simp [proj64, proj54]
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | mul_X a j ha => rw [map_mul, map_mul, map_mul, ha]; congr 1; fin_cases j <;> simp [proj64, proj54]
    have hker64 : RingHom.ker π64.toRingHom = J0 := by
      apply le_antisymm
      · intro q hq
        have hdecomp : q - MvPolynomial.rename Fin.castSucc (ev5 q) ∈ Ideal.span {MvPolynomial.X (5 : Fin 6)} := by
          have hsub : ∀ p : Jets6, p - MvPolynomial.rename Fin.castSucc (ev5 p) ∈ Ideal.span {MvPolynomial.X (5 : Fin 6)} := fun p => by
            induction p using MvPolynomial.induction_on with
            | C c => simp [ev5]
            | add a b ha hb =>
              rw [map_add, map_add,
                show a + b - (MvPolynomial.rename Fin.castSucc (ev5 a) + MvPolynomial.rename Fin.castSucc (ev5 b)) =
                  (a - MvPolynomial.rename Fin.castSucc (ev5 a)) + (b - MvPolynomial.rename Fin.castSucc (ev5 b)) by ring]
              exact Ideal.add_mem _ ha hb
            | mul_X a j ha =>
              rw [map_mul, map_mul]
              have hj (k : Fin 5) : a * MvPolynomial.X k.castSucc -
                  MvPolynomial.rename Fin.castSucc (ev5 a) * MvPolynomial.X k.castSucc ∈
                  Ideal.span {MvPolynomial.X (5 : Fin 6)} := by
                rw [← sub_mul]; exact Ideal.mul_mem_right _ _ ha
              fin_cases j
              · simpa [ev5] using hj 0
              · simpa [ev5] using hj 1
              · simpa [ev5] using hj 2
              · simpa [ev5] using hj 3
              · simpa [ev5] using hj 4
              · change a * MvPolynomial.X (5 : Fin 6) - MvPolynomial.rename Fin.castSucc (ev5 a) *
                  MvPolynomial.rename Fin.castSucc (ev5 (MvPolynomial.X (5 : Fin 6))) ∈ Ideal.span {MvPolynomial.X (5 : Fin 6)}
                have h5 : ev5 (MvPolynomial.X (5 : Fin 6)) = 0 := by simp [ev5]
                rw [h5, map_zero, mul_zero, sub_zero]
                exact Ideal.mem_span_singleton.mpr ⟨a, mul_comm _ _⟩
          exact hsub q
        have hq5_in : ev5 q ∈ laid5 R := by
          change proj54 (ev5 q) ∈ R
          rw [hproj_ev5 q]; exact Ideal.Quotient.eq_zero_iff_mem.mp (RingHom.mem_ker.mp hq)
        rw [show q = MvPolynomial.rename Fin.castSucc (ev5 q) + (q - MvPolynomial.rename Fin.castSucc (ev5 q)) by ring]
        exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hq5_in)) (Ideal.mem_sup_right hdecomp)
      · refine sup_le (Ideal.map_le_iff_le_comap.mpr fun f hf => by
          rw [Ideal.mem_comap, RingHom.mem_ker]; change Ideal.Quotient.mk R (proj64 (MvPolynomial.rename Fin.castSucc f)) = 0
          rw [hproj_ren f]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hf)
          ((Ideal.span_singleton_le_iff_mem _).mpr (by rw [RingHom.mem_ker]; simp [π64, proj64]))
    let injQ : (Jets6 ⧸ J0) →ₐ[BaseField] MvPolynomial (Fin 4) BaseField ⧸ R :=
      Ideal.Quotient.liftₐ J0 π64 (fun a ha => by rw [← hker64] at ha; exact RingHom.mem_ker.mp ha)
    have hinjQ : Function.Injective injQ := fun x y hxy => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x; obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      apply Ideal.Quotient.eq.mpr; rw [← hker64, RingHom.mem_ker, map_sub]; exact sub_eq_zero.mpr hxy
    -- Every `m ∈ diagonalExponents6 B t` has `m 0 + m 1 + m 2 + m 3 ≤ 18 * n + 72 * M0`!
    have hdeg_diag : ∀ m ∈ diagonalExponents6 B t, m 0 + m 1 + m 2 + m 3 ≤ 18 * n + 72 * M0 := fun m hm => by
      rw [diagonal_sum6] at hm
      have hcast : ∀ (a : Fin 5 →₀ ℕ) (j : Fin 5), emb56Exp a j.castSucc = a j := fun a j =>
        Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 5) a j
      have hbd_slot : ∀ (i : Fin 6) (k : ℕ) (x : Exponent6), x ∈ k • B i →
          x 0 + x 1 + x 2 + x 3 ≤ (if i = 0 then 18 else if i = 5 then 0 else 18) * k := fun i k => by
        induction k with
        | zero => intro x hx; rw [zero_smul, Set.mem_zero] at hx; subst hx; simp
        | succ k ih =>
          intro x hx; rw [succ_nsmul] at hx; obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_add.mp hx
          have hu' := ih u hu
          have hv' : v 0 + v 1 + v 2 + v 3 ≤ if i = 0 then 18 else if i = 5 then 0 else 18 := by
            fin_cases i
            · obtain ⟨a, ha, rfl⟩ := hv; simp [Support5BJ, scaleClass5, scaleCap5, cs, box5] at ha
              change emb56Exp a (0 : Fin 5).castSucc + emb56Exp a (1 : Fin 5).castSucc + emb56Exp a (2 : Fin 5).castSucc + emb56Exp a (3 : Fin 5).castSucc ≤ _
              rw [hcast, hcast, hcast, hcast]; simp; omega
            · obtain ⟨a, ha, rfl⟩ := hv; simp [Support5BJ, scaleClass5, scaleCap5, cs, unitClass5, unitCap5] at ha
              change emb56Exp a (0 : Fin 5).castSucc + emb56Exp a (1 : Fin 5).castSucc + emb56Exp a (2 : Fin 5).castSucc + emb56Exp a (3 : Fin 5).castSucc ≤ _
              rw [hcast, hcast, hcast, hcast]; simp; omega
            · obtain ⟨a, ha, rfl⟩ := hv; simp [Support5BJ, scaleClass5, scaleCap5, cs, unitClass5, unitCap5] at ha
              change emb56Exp a (0 : Fin 5).castSucc + emb56Exp a (1 : Fin 5).castSucc + emb56Exp a (2 : Fin 5).castSucc + emb56Exp a (3 : Fin 5).castSucc ≤ _
              rw [hcast, hcast, hcast, hcast]; simp; omega
            · obtain ⟨a, ha, rfl⟩ := hv; simp [Support5BJ, scaleClass5, scaleCap5, cs, unitClass5, unitCap5] at ha
              change emb56Exp a (0 : Fin 5).castSucc + emb56Exp a (1 : Fin 5).castSucc + emb56Exp a (2 : Fin 5).castSucc + emb56Exp a (3 : Fin 5).castSucc ≤ _
              rw [hcast, hcast, hcast, hcast]; simp; omega
            · obtain ⟨a, ha, rfl⟩ := hv; simp [Support5BJ, scaleClass5, scaleCap5, cs, unitClass5, unitCap5] at ha
              change emb56Exp a (0 : Fin 5).castSucc + emb56Exp a (1 : Fin 5).castSucc + emb56Exp a (2 : Fin 5).castSucc + emb56Exp a (3 : Fin 5).castSucc ≤ _
              rw [hcast, hcast, hcast, hcast]; simp; omega
            · change v ∈ lastSlotSet6 at hv
              rcases hv with rfl | rfl <;> simp
          simp only [Finsupp.add_apply]; rw [Nat.mul_succ]; omega
      rw [Fin.sum_univ_six] at hm
      obtain ⟨a01234, ha01234, a5, ha5, rfl⟩ := Set.mem_add.mp hm
      obtain ⟨a0123, ha0123, a4, ha4, rfl⟩ := Set.mem_add.mp ha01234
      obtain ⟨a012, ha012, a3, ha3, rfl⟩ := Set.mem_add.mp ha0123
      obtain ⟨a01, ha01, a2, ha2, rfl⟩ := Set.mem_add.mp ha012
      obtain ⟨a0, ha0, a1', ha1', rfl⟩ := Set.mem_add.mp ha01
      have h0' := hbd_slot 0 (t 0) a0 ha0; have h1' := hbd_slot 1 (t 1) a1' ha1'
      have h2' := hbd_slot 2 (t 2) a2 ha2; have h3' := hbd_slot 3 (t 3) a3 ha3
      have h4' := hbd_slot 4 (t 4) a4 ha4; have h5' := hbd_slot 5 (t 5) a5 ha5
      simp only [t, Finsupp.add_apply] at h0' h1' h2' h3' h4' h5' ⊢
      simp at h0' h1' h2' h3' h4' h5'
      omega
    have hmap_le : (shadow J0 (diagonalExponents6 B t)).map injQ.toLinearMap ≤
        MvPolynomial.quotientDegreeLE R (18 * n + 72 * M0) := by
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      change Ideal.Quotient.mk R (proj64 p) ∈ MvPolynomial.quotientDegreeLE R (18 * n + 72 * M0)
      apply MvPolynomial.mk_mem_quotientDegreeLE
      rw [p.as_sum, map_sum]
      refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
      have hmd := hdeg_diag m (hp hm)
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_six]
      simp only [proj64, map_mul, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      by_cases h45 : m 4 = 0 ∧ m 5 = 0
      · simp only [h45.1, h45.2, pow_zero, mul_one]
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add]
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have hXp : ∀ (j : Fin 4) (k : ℕ), (MvPolynomial.X j ^ k : MvPolynomial (Fin 4) BaseField).totalDegree ≤ k := fun j k => by
          rw [MvPolynomial.X_pow_eq_monomial]; exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
        refine le_trans (add_le_add ((MvPolynomial.totalDegree_mul _ _).trans
          (add_le_add ((MvPolynomial.totalDegree_mul _ _).trans (add_le_add (hXp 0 _) (hXp 1 _)))
            (hXp 2 _))) (hXp 3 _)) (by omega)
      · rcases not_and_or.mp h45 with h4 | h5
        · simp [zero_pow h4]
        · simp [zero_pow h5]
    have hfin_le : Module.finrank BaseField (shadow J0 (diagonalExponents6 B t)) ≤
        MvPolynomial.affineHilbertFunction R (18 * n + 72 * M0) := by
      have heq := LinearEquiv.finrank_eq (LinearEquiv.ofInjective
        (injQ.toLinearMap.domRestrict (shadow J0 (diagonalExponents6 B t)))
        (fun x y h => Subtype.ext (hinjQ h)))
      rw [heq]
      have hrg : LinearMap.range (injQ.toLinearMap.domRestrict (shadow J0 (diagonalExponents6 B t))) =
          (shadow J0 (diagonalExponents6 B t)).map injQ.toLinearMap := by
        ext y; simp [Submodule.mem_map]
      rw [hrg]; exact Submodule.finrank_mono hmap_le
    have hcast : (Module.finrank BaseField (shadow J0 (diagonalExponents6 B t)) : ℚ) ≤
        (MvPolynomial.affineHilbertFunction R (18 * n + 72 * M0) : ℚ) := Nat.cast_le.mpr hfin_le
    refine hcast.trans ?_
    rw [← hNR (18 * n + 72 * M0) (by omega), hevR (18 * n + 72 * M0), Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    ring_nf; exact le_rfl
  exact ⟨hLp, hG5, hD1, hnd0, hdeg_le⟩

/-- **6D -> A^4 Static Curve Count (`flat6_count_A4`):**
For any `dim 1` prime `R : Ideal (MvPolynomial (Fin 4) BaseField)`, `df ≥ 1` with `3 * df < p7000`,
and `24 * (3 * df + 1) * affineDegree R < (df + 1)*(df + 2)*(df + 3)*(df + 4)`:
any `E ⊆ Γ` lying over `R` satisfies `|E| ≤ 3 * (4 * (b7000 + h) + 2) * df * affineDegree R`! -/
theorem flat6_count_A4 {u del} (M : P1.ModelAt H7065 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7065 M Γ) (hhi : M.overhead.toNat ≤ 3849)
    {R : Ideal (MvPolynomial (Fin 4) BaseField)} (hR : R.IsPrime)
    (hd1 : (MvPolynomial.affineHilbertPolynomial R).natDegree = 1)
    {df : ℕ} (hdf : 1 ≤ df) (h3df : 3 * df < p7000)
    (hbud : (24 : ℚ) * (3 * (df : ℚ) + 1) * MvPolynomial.affineDegree R <
      ((df + 1) * (df + 2) * (df + 3) * (df + 4) : ℕ))
    {E : Finset K} (hE_sub : E ⊆ Γ)
    (hE_on : ∀ γ ∈ E, R ≤ flatIdeal6 (mark6 M F γ)) :
    (E.card : ℚ) ≤ 3 * (4 * ((b7000 + M.overhead.toNat : ℕ) : ℚ) + 2) * (df : ℚ) * MvPolynomial.affineDegree R := by
  obtain ⟨hLp, hG5, hD1, hnd0, hdeg_le⟩ := laid5_props hR hd1
  have h1deg : (1 : ℚ) ≤ MvPolynomial.affineDegree R := one_le_affineDegree_le2 hR.ne_top (Or.inl hd1)
  have h0deg : (0 : ℚ) ≤ 3 * (df : ℚ) * MvPolynomial.affineDegree R := by positivity
  -- Check `laid5 R ≤ pointKer5 (staticJetPoint5 M F γ)` for all `γ ∈ E`!
  have hon_laid : ∀ γ ∈ E, laid5 R ≤ pointKer5 (staticJetPoint5 M F γ) := fun γ hγ f hf => by
    rw [pointKer5, RingHom.mem_ker]
    have hev_eq : ∀ g : Poly5s, MvPolynomial.eval (staticJetPoint5 M F γ) g = MvPolynomial.eval (jetPoint5 M F γ) (emb45 (proj54 g)) := fun g => by
      induction g using MvPolynomial.induction_on with
      | C c => simp [emb45, proj54]
      | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
      | mul_X a j ha =>
        rw [map_mul, map_mul, map_mul, map_mul, ha]; congr 1
        fin_cases j <;> simp [staticJetPoint5, polyJetPoint5, jetPoint5, emb45, proj54]
    have hproj_mem : proj54 f ∈ flatIdeal6 (mark6 M F γ) := hE_on γ hγ hf
    have hpk : pack6 BaseField (Polynomial.C (emb45 (proj54 f))) = MvPolynomial.rename front4 (proj54 f) := by
      rw [pack6_C, emb45, MvPolynomial.rename_rename]; rfl
    have hmark : Polynomial.C (emb45 (proj54 f)) ∈ mark6 M F γ := mem_pack6.mp (hpk.symm ▸ hproj_mem)
    rw [mark6_eq_locus6, mem_locus6_parameter5, specFrob6_C, pointKer5, RingHom.mem_ker] at hmark
    change MvPolynomial.eval (staticJetPoint5 M F γ) f = 0
    rw [hev_eq f]; exact hmark
  rcases le_or_gt (E.card : ℚ) (3 * (df : ℚ) * MvPolynomial.affineDegree R) with hsmall | hbig
  · refine hsmall.trans ?_
    have hk : (1 : ℚ) ≤ 4 * ((b7000 + M.overhead.toNat : ℕ) : ℚ) + 2 := by
      linarith [Nat.cast_nonneg (α := ℚ) (b7000 + M.overhead.toNat)]
    calc 3 * (df : ℚ) * MvPolynomial.affineDegree R
        = 3 * 1 * (df : ℚ) * MvPolynomial.affineDegree R := by ring
      _ ≤ 3 * (4 * ((b7000 + M.overhead.toNat : ℕ) : ℚ) + 2) * (df : ℚ) * MvPolynomial.affineDegree R := by
          gcongr
  · let t := ⌊3 * (df : ℚ) * MvPolynomial.affineDegree R⌋₊ + 1
    have ht_le : t ≤ E.card := Nat.succ_le_of_lt ((Nat.floor_lt h0deg).mpr hbig)
    have ht_lt : t < (simplex4Raw df).card := by
      have ht_q : (t : ℚ) ≤ (3 * (df : ℚ) + 1) * MvPolynomial.affineDegree R := by
        dsimp only [t]; rw [Nat.cast_add, Nat.cast_one]
        have hfl := Nat.floor_le h0deg; linarith
      have h24 : (24 * t : ℚ) < (24 * (simplex4Raw df).card : ℚ) := by
        rw [show (24 : ℚ) * ((simplex4Raw df).card : ℚ) = ((24 * (simplex4Raw df).card : ℕ) : ℚ) by push_cast; ring, card_simplex4Raw df]
        calc (24 * t : ℚ) ≤ 24 * ((3 * (df : ℚ) + 1) * MvPolynomial.affineDegree R) := by linarith
          _ = 24 * (3 * (df : ℚ) + 1) * MvPolynomial.affineDegree R := by ring
          _ < _ := hbud
      exact_mod_cast (by linarith : (t : ℚ) < ((simplex4Raw df).card : ℚ))
    obtain ⟨A, hAE, hAcard⟩ := Finset.exists_subset_card_eq ht_le
    let φ : (simplex4Raw df → BaseField) →ₗ[BaseField] (A → BaseField) :=
      { toFun := fun c γ => ∑ m : simplex4Raw df, c m * MvPolynomial.eval (staticJetPoint5 M F γ.1) (MvPolynomial.monomial (toExp5 m.1) 1)
        map_add' := fun c1 c2 => by ext γ; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun r c => by ext γ; simp [mul_assoc, Finset.mul_sum] }
    have hnot_inj : ¬ Function.Injective φ := fun hinj => by
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        smul_eq_mul, mul_one] at hle
      omega
    rw [injective_iff_map_eq_zero] at hnot_inj; push Not at hnot_inj
    obtain ⟨c, hc0, hc_ne⟩ := hnot_inj
    let H : Poly5s := ∑ m : simplex4Raw df, MvPolynomial.monomial (toExp5 m.1) (c m)
    have hH_ne : H ≠ 0 := fun h0 => hc_ne (funext fun m => by
      have hcoeff := congrArg (fun p : Poly5s => p.coeff (toExp5 m.1)) h0
      rw [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_sum, Finset.sum_eq_single m] at hcoeff
      · simpa using hcoeff
      · intro u _ hum; rw [MvPolynomial.coeff_monomial, ite_eq_right (fun h => hum (Subtype.ext (toExp5_inj h)))]
      · intro hn; exact (hn (Finset.mem_univ m)).elim)
    have hH_cap : HasCap5BJ H (3 * df) (3 * df) 0 := fun e he => by
      obtain ⟨m, _, hme⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum he)
      rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hme)]
      have hm := m.2
      unfold simplex4Raw at hm
      obtain ⟨a, ha, hm1⟩ := Finset.mem_biUnion.mp hm
      obtain ⟨b, hb, hm2⟩ := Finset.mem_biUnion.mp hm1
      obtain ⟨c', hc', hm3⟩ := Finset.mem_biUnion.mp hm2
      obtain ⟨e', he', heq_m⟩ := Finset.mem_image.mp hm3
      rw [← heq_m]
      rw [Finset.mem_range] at ha hb hc' he'
      simp [Support5BJ, toExp5]
      omega
    have hH_van : ∀ γ ∈ A, MvPolynomial.eval (staticJetPoint5 M F γ) H = 0 := fun γ hγ => by
      have h0 := congrFun hc0 ⟨γ, hγ⟩
      dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h0
      dsimp only [H]; rw [map_sum]
      convert h0 using 1
      refine Finset.sum_congr rfl fun m _ => by
        rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, one_mul]
    have hH_in : H ∈ laid5 R := by
      by_contra hHnot
      have hcut := curve_proper_cut_count_A4 hLp hD1 (c := scaleClass5 df (box5 3 3, 0))
        (by simpa [scaleClass5, scaleCap5, box5, mul_comm] using hH_cap) hHnot (staticJetPoint5 M F)
        (fun γ1 h1 γ2 h2 heq => by
          have h0 := congrFun heq 0; simp only [staticJetPoint5, polyJetPoint5, Matrix.cons_val_zero] at h0
          exact F.distinct (hE_sub (hAE h1)) (hE_sub (hAE h2))
            (Polynomial.map_injective (algebraMap K L) (RingHom.injective _)
              (IsFractionRing.injective (Polynomial L) BaseField h0)))
        (fun γ hγ => hon_laid γ (hAE hγ)) hH_van
      rw [hAcard, curveDeg5_scale hD1 (chamber5_box5 le_rfl)] at hcut
      have hu := Nat.le_floor (hcut.trans (by
        calc (df : ℚ) * curveDeg5 (laid5 R) (box5 3 3, 0) ≤ (df : ℚ) * (3 * MvPolynomial.affineDegree R) :=
              mul_le_mul_of_nonneg_left hdeg_le (Nat.cast_nonneg _)
          _ = 3 * (df : ℚ) * MvPolynomial.affineDegree R := by ring))
      dsimp only [t] at hu; omega
    have hstat := static_curve_count_A4 M F (by unfold n7000 b7000 T7065; omega)
      (by unfold b7000 T7065; omega) (by unfold b7000 p7000; omega)
      hLp hD1 hnd0 hG5 (P := scaleCap5 df (box5 3 3)) (chamber5_scale (chamber5_box5 le_rfl) df)
      (by simp [scaleCap5, box5]; omega) (by simp [scaleCap5, box5]; omega) (by simp [scaleCap5, box5]; omega)
      hH_ne hH_in (by simpa [scaleCap5, box5, mul_comm] using hH_cap) hE_sub (staticJetPoint5 M F) (fun _ _ _ _ _ => rfl) hon_laid
    have hscale : curveDeg5 (laid5 R) (scaleCap5 df (box5 3 3), 0) ≤ 3 * (df : ℚ) * MvPolynomial.affineDegree R := by
      have heq : (scaleCap5 df (box5 3 3), 0) = scaleClass5 df (box5 3 3, 0) := by simp [scaleClass5]
      rw [heq, curveDeg5_scale hD1 (chamber5_box5 le_rfl)]
      calc (df : ℚ) * curveDeg5 (laid5 R) (box5 3 3, 0) ≤ (df : ℚ) * (3 * MvPolynomial.affineDegree R) :=
            mul_le_mul_of_nonneg_left hdeg_le (Nat.cast_nonneg _)
        _ = 3 * (df : ℚ) * MvPolynomial.affineDegree R := by ring
    calc (E.card : ℚ) ≤ (4 * ((b7000 + M.overhead.toNat : ℕ) : ℚ) + 2) * curveDeg5 (laid5 R) (scaleCap5 df (box5 3 3), 0) := hstat
      _ ≤ (4 * ((b7000 + M.overhead.toNat : ℕ) : ℚ) + 2) * (3 * (df : ℚ) * MvPolynomial.affineDegree R) :=
          mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = 3 * (4 * ((b7000 + M.overhead.toNat : ℕ) : ℚ) + 2) * (df : ℚ) * MvPolynomial.affineDegree R := by ring

/-- Helper: any `d6 P ≥ 1` prime `P ≤ mark6 M F γ` avoids at least one coordinate `X_i - pt_i` or `v - z_γ^p`. -/
lemma exists_coord_not_mem_of_dim_pos {h_fam A_fam : ℕ} {u del} (M : P1.ModelAt h_fam u del) {Γ : Finset K}
    (F : P1.FamilyAt A_fam M Γ) (γ : K) {P : Ideal Poly6} (_hP : P.IsPrime) (hdim : 1 ≤ d6 P)
    (hle : P ≤ mark6 M F γ) :
    (∃ i : Fin 5, Polynomial.C (MvPolynomial.X i - MvPolynomial.C (jetPoint5 M F γ i)) ∉ P) ∨
    (Polynomial.X - Polynomial.C (MvPolynomial.C (jetPoint5 M F γ 4 ^ p7000)) ∉ P) := by
  by_contra hnot; push Not at hnot
  obtain ⟨h5, hv⟩ := hnot
  have hleM : mark6 M F γ ≤ P := by
    intro f hf; rw [mark6_eq_locus6, mem_locus6_parameter5] at hf
    have hsub : ∀ p : Poly5s, p - MvPolynomial.C (MvPolynomial.eval (jetPoint5 M F γ) p) ∈ P.comap Polynomial.C := fun p => by
      induction p using MvPolynomial.induction_on with
      | C c => simp
      | add a b ha hb =>
        rw [map_add, map_add, show a + b - (MvPolynomial.C (MvPolynomial.eval (jetPoint5 M F γ) a) +
          MvPolynomial.C (MvPolynomial.eval (jetPoint5 M F γ) b)) =
          (a - MvPolynomial.C (MvPolynomial.eval (jetPoint5 M F γ) a)) +
          (b - MvPolynomial.C (MvPolynomial.eval (jetPoint5 M F γ) b)) by ring]
        exact Ideal.add_mem _ ha hb
      | mul_X a j ha =>
        rw [map_mul, MvPolynomial.eval_X, map_mul]
        have heq : a * MvPolynomial.X j - MvPolynomial.C (MvPolynomial.eval (jetPoint5 M F γ) a) * MvPolynomial.C (jetPoint5 M F γ j) =
            (a - MvPolynomial.C (MvPolynomial.eval (jetPoint5 M F γ) a)) * MvPolynomial.X j +
            MvPolynomial.C (MvPolynomial.eval (jetPoint5 M F γ) a) * (MvPolynomial.X j - MvPolynomial.C (jetPoint5 M F γ j)) := by ring
        rw [heq]; exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_left _ _ (h5 j))
    have hsf : Polynomial.C (specFrob6 f) ∈ P := by
      have h0 : MvPolynomial.eval (jetPoint5 M F γ) (specFrob6 f) = 0 := RingHom.mem_ker.mp hf
      have h1 := hsub (specFrob6 f); rw [h0, map_zero, sub_zero, Ideal.mem_comap] at h1; exact h1
    have hgP : graph6 parameter5 ∈ P := by
      have hpow : (Polynomial.C (MvPolynomial.X (4 : Fin 5) - MvPolynomial.C (jetPoint5 M F γ 4)) : Poly6) ^ p7000 =
          Polynomial.C (parameter5 - MvPolynomial.C (jetPoint5 M F γ 4 ^ p7000)) := by
        rw [← map_pow, sub_pow_char_of_commute (p := p7000) (Commute.all _ _), map_pow]; rfl
      have hdiff : graph6 parameter5 = (Polynomial.X - Polynomial.C (MvPolynomial.C (jetPoint5 M F γ 4 ^ p7000))) -
          (Polynomial.C (MvPolynomial.X (4 : Fin 5) - MvPolynomial.C (jetPoint5 M F γ 4))) ^ p7000 := by
        rw [hpow, graph6, map_sub]; ring
      rw [hdiff]; exact P.sub_mem hv (P.pow_mem_of_mem (h5 4) p7000 Bezoutian3Cap7000.prime_p7000.pos)
    have hrem : f - Polynomial.C (specFrob6 f) ∈ Ideal.span {graph6 parameter5} := by
      rw [specFrob6_eq_eval]; exact Ideal.mem_span_singleton.mpr (Polynomial.X_sub_C_dvd_sub_C_eval (p := f) (a := parameter5))
    exact (P.sub_mem_iff_left hsf).mp ((Ideal.span_singleton_le_iff_mem _).mpr hgP hrem)
  have heq := le_antisymm hle hleM
  have := dim6_mark6 M F γ; rw [← heq] at this; omega

/-- Unit lower bound `1 ≤ mass6 D C {5}` for `d6 C = 1`, `C ≤ mark6 M F γ`, when slot 5 contains `UNIT`. -/
lemma coord_mass6_ge_one_dim1 {h_fam A_fam : ℕ} {u del} (M : P1.ModelAt h_fam u del) {Γ : Finset K}
    (F : P1.FamilyAt A_fam M Γ) (γ : K) {C : Ideal Poly6} {D : Bounds6}
    (hC : C.IsPrime) (hdim : d6 C = 1) (hB : Bound6 C 1) (hle : C ≤ mark6 M F γ)
    (hD5 : leClass5 (box5 3 3, 1) (D.c 5) ∧ 1 ≤ D.b 5) :
    (1 : ℚ) ≤ mass6 D C {5} := by
  have hex : ∃ g : Poly6, Size6 g (D.c 5) (D.b 5) ∧ g ∉ C ∧ g ∈ mark6 M F γ := by
    rcases exists_coord_not_mem_of_dim_pos M F γ hC (by omega) hle with ⟨i, hi⟩ | hv
    · refine ⟨Polynomial.C (MvPolynomial.X i - MvPolynomial.C (jetPoint5 M F γ i)),
        size6_mono hD5.1 (Nat.zero_le _) (size6_C_X_sub_C i _ ⟨fun hi4 => by fin_cases i <;> simp [box5] at hi4 ⊢, fun _ => le_rfl⟩),
        hi, by rw [mark6_eq_locus6, mem_locus6_parameter5, specFrob6_C, pointKer5, RingHom.mem_ker]; simp⟩
    · refine ⟨Polynomial.X - Polynomial.C (MvPolynomial.C (jetPoint5 M F γ 4 ^ p7000)),
        size6_mono (leClass5_trans ⟨⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩, Nat.zero_le _⟩ hD5.1) hD5.2 (size6_X_sub_C_const _),
        hv, by rw [mark6_eq_locus6, mem_locus6_parameter5, map_sub, specFrob6_X, specFrob6_C, pointKer5, RingHom.mem_ker]; simp⟩
  obtain ⟨g, hgsz, hgnot, hgM⟩ := hex
  have hmin : (cut C g).IsMinimalPrime (mark6 M F γ) := by
    refine ⟨⟨mark6_isPrime M F γ, cut_le.mpr ⟨hle, hgM⟩⟩, fun Q hQ hQM => ?_⟩
    by_contra hne; have hlt := strict_dim6 hQ.1 (mark6_isPrime M F γ) (lt_of_le_not_ge hQM hne)
    rw [dim6_mark6] at hlt
    have := hQ.1; obtain ⟨Q0, hQ0, hQ0Q⟩ := Ideal.exists_minimalPrimes_le hQ.2
    have := next_dim6 hC hgnot hQ0
    have : d6 Q ≤ d6 Q0 := hQ0Q.eq_or_lt.elim (fun h => by rw [h]) (fun h => (strict_dim6 hQ0.isPrime hQ.1 h).le)
    omega
  have hdiv := divisor_poly6 D C ∅ 5 hC (by decide) (by rw [Finset.card_empty]; exact hB) g hgsz hgnot
    {mark6 M F γ} id (cycleWeight (cut C g)) (Set.injOn_id _)
    (fun Q hQ => by rw [Finset.mem_singleton.mp hQ]; exact ⟨hmin, (cycles6 hmin).le⟩)
  rw [Finset.sum_singleton, id_eq, mass6_mark6, mul_one, show insert (5 : Fin 6) ∅ = ({5} : Finset (Fin 6)) from rfl] at hdiv
  exact (by exact_mod_cast cycle6_ge_one hmin : (1 : ℚ) ≤ _).trans hdiv

/-- Unit lower bound `1 ≤ mass6 D S {4, 5}` for `d6 S = 2`, `S ≤ mark6 M F γ`, when slots 4, 5 contain `UNIT`. -/
lemma coord_mass6_ge_one_dim2 {h_fam A_fam : ℕ} {u del} (M : P1.ModelAt h_fam u del) {Γ : Finset K}
    (F : P1.FamilyAt A_fam M Γ) (γ : K) {S : Ideal Poly6} {D : Bounds6}
    (hS : S.IsPrime) (hdim : d6 S = 2) (hB : Bound6 S 2) (hle : S ≤ mark6 M F γ)
    (hD4 : leClass5 (box5 3 3, 1) (D.c 4) ∧ 1 ≤ D.b 4)
    (hD5 : leClass5 (box5 3 3, 1) (D.c 5) ∧ 1 ≤ D.b 5) :
    (1 : ℚ) ≤ mass6 D S {4, 5} := by
  have hex : ∃ g : Poly6, Size6 g (D.c 4) (D.b 4) ∧ g ∉ S ∧ g ∈ mark6 M F γ := by
    rcases exists_coord_not_mem_of_dim_pos M F γ hS (by omega) hle with ⟨i, hi⟩ | hv
    · refine ⟨Polynomial.C (MvPolynomial.X i - MvPolynomial.C (jetPoint5 M F γ i)),
        size6_mono hD4.1 (Nat.zero_le _) (size6_C_X_sub_C i _ ⟨fun hi4 => by fin_cases i <;> simp [box5] at hi4 ⊢, fun _ => le_rfl⟩),
        hi, by rw [mark6_eq_locus6, mem_locus6_parameter5, specFrob6_C, pointKer5, RingHom.mem_ker]; simp⟩
    · refine ⟨Polynomial.X - Polynomial.C (MvPolynomial.C (jetPoint5 M F γ 4 ^ p7000)),
        size6_mono (leClass5_trans ⟨⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩, Nat.zero_le _⟩ hD4.1) hD4.2 (size6_X_sub_C_const _),
        hv, by rw [mark6_eq_locus6, mem_locus6_parameter5, map_sub, specFrob6_X, specFrob6_C, pointKer5, RingHom.mem_ker]; simp⟩
  obtain ⟨g, hgsz, hgnot, hgM⟩ := hex
  have := mark6_isPrime M F γ
  obtain ⟨C, hCmin, hCM⟩ := Ideal.exists_minimalPrimes_le (cut_le.mpr ⟨hle, hgM⟩)
  have hCdim : d6 C = 1 := by have := next_dim6 hS hgnot hCmin; omega
  have hBC : Bound6 C 1 := after_prime6 hS hB hgnot hCmin.le
  have h1 := coord_mass6_ge_one_dim1 M F γ hCmin.isPrime hCdim hBC hCM hD5
  have hdiv := divisor_poly6 D S {5} 4 hS (by decide) (by rw [Finset.card_singleton]; exact hB) g hgsz hgnot
    {C} id (cycleWeight (cut S g)) (Set.injOn_id _)
    (fun Q hQ => by rw [Finset.mem_singleton.mp hQ]; exact ⟨hCmin, (cycles6 hCmin).le⟩)
  rw [Finset.sum_singleton, id_eq, show insert (4 : Fin 6) ({5} : Finset (Fin 6)) = {4, 5} by decide] at hdiv
  calc (1 : ℚ) = 1 * 1 := (mul_one 1).symm
    _ ≤ (cycleWeight (cut S g) C : ℚ) * mass6 D C {5} := mul_le_mul (by exact_mod_cast cycle6_ge_one hCmin) h1 (by positivity) (Nat.cast_nonneg _)
    _ ≤ mass6 D S {4, 5} := hdiv

/-- Power lower bound `(r : ℚ) ≤ mass6 D L {4}` for `d6 L = 1`, `graph6 parameter5 ∈ L`, `L ≤ mark6 M F γ`,
when slot 4 contains `(box5 (3*r) (3*r), r)`. Used for `|E_L| = 1` Sheet components! -/
lemma coord_pow_mass6_ge {h_fam A_fam : ℕ} {u del} (M : P1.ModelAt h_fam u del) {Γ : Finset K}
    (F : P1.FamilyAt A_fam M Γ) (γ : K) {L : Ideal Poly6} {D : Bounds6} {r : ℕ}
    (hr : 1 ≤ r) (hL : L.IsPrime) (hdim : d6 L = 1) (hB : Bound6 L 1)
    (hg : graph6 parameter5 ∈ L) (hle : L ≤ mark6 M F γ)
    (hD4 : leClass5 (box5 (3 * r) (3 * r), r) (D.c 4)) :
    (r : ℚ) ≤ mass6 D L {4} := by
  have hex : ∃ i : Fin 5, Polynomial.C (MvPolynomial.X i - MvPolynomial.C (jetPoint5 M F γ i)) ∉ L := by
    rcases exists_coord_not_mem_of_dim_pos M F γ hL (by omega) hle with ⟨i, hi⟩ | hv
    · exact ⟨i, hi⟩
    · refine ⟨4, fun h4 => hv ?_⟩
      have hpow : (Polynomial.C (MvPolynomial.X (4 : Fin 5) - MvPolynomial.C (jetPoint5 M F γ 4)) : Poly6) ^ p7000 =
          Polynomial.C (parameter5 - MvPolynomial.C (jetPoint5 M F γ 4 ^ p7000)) := by
        rw [← map_pow, sub_pow_char_of_commute (p := p7000) (Commute.all _ _), map_pow]; rfl
      have heq : Polynomial.X - Polynomial.C (MvPolynomial.C (jetPoint5 M F γ 4 ^ p7000)) =
          graph6 parameter5 + (Polynomial.C (MvPolynomial.X (4 : Fin 5) - MvPolynomial.C (jetPoint5 M F γ 4))) ^ p7000 := by
        rw [hpow, graph6, map_sub]; ring
      rw [heq]; exact L.add_mem hg (L.pow_mem_of_mem h4 p7000 Bezoutian3Cap7000.prime_p7000.pos)
  obtain ⟨i, hi⟩ := hex
  let g : Poly6 := Polynomial.C (MvPolynomial.X i - MvPolynomial.C (jetPoint5 M F γ i))
  have hgsz1 : Size6 g (box5 3 3, 1) 0 :=
    size6_C_X_sub_C i _ ⟨fun hi4 => by fin_cases i <;> simp [box5] at hi4 ⊢, fun _ => le_rfl⟩
  have hgr_sz : Size6 (g ^ r) (D.c 4) (D.b 4) := by
    have hpow := size6_pow (C := box5 3 3) (A0 := 1) (A1 := 0) hgsz1 r
    refine size6_mono (leClass5_trans ?_ hD4) (Nat.zero_le _) hpow
    simp only [scaleCap5, box5, leClass5, leCap5, mul_one]; refine ⟨⟨by omega, by omega, by omega, by omega⟩, le_rfl⟩
  have hgM : g ∈ mark6 M F γ := by
    rw [mark6_eq_locus6, mem_locus6_parameter5, specFrob6_C, pointKer5, RingHom.mem_ker]; simp
  have hmin : (cut L g).IsMinimalPrime (mark6 M F γ) := by
    refine ⟨⟨mark6_isPrime M F γ, cut_le.mpr ⟨hle, hgM⟩⟩, fun Q hQ hQM => ?_⟩
    by_contra hne; have hlt := strict_dim6 hQ.1 (mark6_isPrime M F γ) (lt_of_le_not_ge hQM hne)
    rw [dim6_mark6] at hlt
    have := hQ.1; obtain ⟨Q0, hQ0, hQ0Q⟩ := Ideal.exists_minimalPrimes_le hQ.2
    have := next_dim6 hL hi hQ0
    have : d6 Q ≤ d6 Q0 := hQ0Q.eq_or_lt.elim (fun h => by rw [h]) (fun h => (strict_dim6 hQ0.isPrime hQ.1 h).le)
    omega
  obtain ⟨hmin_pow, hcw_pow⟩ := cycleWeight_cut_pow6 hL hi (p := r) (by omega) hmin
  have hgr_not : g ^ r ∉ L := fun h => hi (hL.mem_of_pow_mem r h)
  have hdiv := divisor_poly6 D L ∅ 4 hL (by decide) (by rw [Finset.card_empty]; exact hB) (g ^ r) hgr_sz hgr_not
    {mark6 M F γ} id (cycleWeight (cut L (g ^ r))) (Set.injOn_id _)
    (fun Q hQ => by rw [Finset.mem_singleton.mp hQ]; exact ⟨hmin_pow, (cycles6 hmin_pow).le⟩)
  rw [Finset.sum_singleton, id_eq, mass6_mark6, mul_one, show insert (4 : Fin 6) ∅ = ({4} : Finset (Fin 6)) from rfl] at hdiv
  refine le_trans ?_ hdiv
  rw [hcw_pow, Nat.cast_mul]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast cycle6_ge_one hmin)

/-! ##### 2-Branch Power-Ray `Deep6Q` Fee Helpers (`ray_part6`, `fee*_ray6`) -/

private lemma ray_part6 {W : Ideal Jets6} {I : Layer6 W} {l0 l1 p0 p1 : ℕ} {a b : Poly6} (c : BaseField)
    (ha : pack6 BaseField a ∈ I.part l0) (hb : pack6 BaseField b ∈ I.part l1) :
    pack6 BaseField (ray (a ^ p0) (b ^ p1) c) ∈ I.part (min (p0 * l0) (p1 * l1)) := by
  have ha' : (pack6 BaseField a) ^ p0 ∈ I.part (min (p0 * l0) (p1 * l1)) :=
    I.down (min_le_left _ _) (part_pow6 ha p0)
  have hb' : (pack6 BaseField b) ^ p1 ∈ I.part (min (p0 * l0) (p1 * l1)) :=
    I.down (min_le_right _ _) (part_pow6 hb p1)
  have hpk : pack6 BaseField (ray (a ^ p0) (b ^ p1) c) =
      (pack6 BaseField a) ^ p0 + MvPolynomial.C c * (pack6 BaseField b) ^ p1 := by
    simp only [ray, map_add, map_smul, map_pow, MvPolynomial.smul_eq_C_mul]
  rw [hpk]
  exact (I.part _).add_mem ha' ((I.part _).mul_mem_left _ hb')

private lemma ray_part6_lin {W : Ideal Jets6} {I : Layer6 W} {l0 l1 : ℕ} {a b : Poly6} (c : BaseField)
    (ha : pack6 BaseField a ∈ I.part l0) (hb : pack6 BaseField b ∈ I.part l1) :
    pack6 BaseField (ray a b c) ∈ I.part (min l0 l1) := by
  simpa [ray] using ray_part6 (p0 := 1) (p1 := 1) c ha hb

lemma fee4_axes_ray6 {R₀ R₁ : Ramp6} {e q0 m0 m1 n0 n1 k0 k1 k2 k3 p0 p1 w : ℕ} {W : Ideal Poly6}
    {x y : Jets6} {f0 f1 f2 f3_0 f3_1 : Poly6} (c : BaseField)
    (hp : W.IsPrime) (he : 0 < e) (hq0 : 0 < q0) (hp0 : 0 < p0) (hp1 : 0 < p1)
    (hxy : Axes6 (liftIdeal6 W) x y) (hd : d6 W ≤ 2)
    (hh0 : Deep6Q R₀ e q0 m0) (hs0 : Strong6Q R₀ e m0) (hn0 : n0 ≤ m0) (hb0 : baseOf6 (R₀.floor n0 : Set Poly6) W)
    (hh1 : Deep6Q R₁ e q0 m1) (hs1 : Strong6Q R₁ e m1) (hn1 : n1 ≤ m1) (hb1 : baseOf6 (R₁.floor n1 : Set Poly6) W)
    (hf0 : f0 ∈ R₀.floor k0) (hf1 : f1 ∈ R₀.floor k1) (hf2 : f2 ∈ R₀.floor k2)
    (hf30 : f3_0 ∈ R₀.floor k3) (hf31 : f3_1 ∈ R₁.floor 0)
    (hk0 : k0 ≤ n0) (hk1 : k1 ≤ n0) (hk2 : k2 ≤ n0) (hk3 : k3 ≤ n0)
    (l3 : ℕ) (hl3 : l3 = min (p0 * (n0 + 1 - k3)) (p1 * (n1 + 1)))
    (hsum : l3 + (n0 + 1 - k2) + (n0 + 1 - k1) + (n0 + 1 - k0) ≤ 425000)
    (hw : 1001 * (q0 ^ 2 * e ^ 2) * w ≤ 1000 * ((n0 + 1 - k0) * (n0 + 1 - k1) * (n0 + 1 - k2) * l3)) :
    (w : ℕ∞) ≤ localLength (Ideal.ofList [f0, f1, f2, ray (f3_0 ^ p0) (f3_1 ^ p1) c]) W hp := by
  obtain ⟨t1, D2, hD2, hpaid⟩ := climb6Q_axes_dim2 hxy hd he hq0
  have ha0 : At6 _ R₀ n0 := At6.push (At6.push (hh0.at_axes hq0 hxy.prime hn0 hb0) hs0 hn0 (Or.inr ⟨t1, rfl⟩)) hs0 hn0 hD2
  have ha1 : At6 _ R₁ n1 := At6.push (At6.push (hh1.at_axes hq0 hxy.prime hn1 hb1) hs1 hn1 (Or.inr ⟨t1, rfl⟩)) hs1 hn1 hD2
  have hr : pack6 BaseField (ray (f3_0 ^ p0) (f3_1 ^ p1) c) ∈ _ :=
    hl3 ▸ ray_part6 c (ha0 hf30 (by omega)) (ha1 hf31 (by omega))
  have hl3_pos : 0 < l3 := by rw [hl3]; exact lt_min (Nat.mul_pos hp0 (by omega)) (Nat.mul_pos hp1 (by omega))
  rw [pack6_length _ W hp, liftIdeal6_ofList_eq]
  exact Paid6.fee4_1001 hpaid (by positivity) (ha0 hf0 (by omega)) (by omega) (ha0 hf1 (by omega)) (by omega)
    (ha0 hf2 (by omega)) (by omega) hr hl3_pos hsum hw

lemma fee4_awake_ray6 {R₀ R₁ : Ramp6} {e q0 m0 m1 n0 n1 k0 k1 k2 k3 p0 p1 w : ℕ} {W : Ideal Poly6}
    {f0 f1 f2 f3_0 f3_1 : Poly6} (c : BaseField)
    (hp : W.IsPrime) (he : 0 < e) (hq0 : 0 < q0) (hp0 : 0 < p0) (hp1 : 0 < p1)
    (haw : awake6 (liftIdeal6 W)) (hd : d6 W ≤ 2)
    (hh0 : Deep6Q R₀ e q0 m0) (hs0 : Strong6Q R₀ e m0) (hn0 : n0 ≤ m0) (hb0 : baseOf6 (R₀.floor n0 : Set Poly6) W)
    (hh1 : Deep6Q R₁ e q0 m1) (hs1 : Strong6Q R₁ e m1) (hn1 : n1 ≤ m1) (hb1 : baseOf6 (R₁.floor n1 : Set Poly6) W)
    (hf0 : f0 ∈ R₀.floor k0) (hf1 : f1 ∈ R₀.floor k1) (hf2 : f2 ∈ R₀.floor k2)
    (hf30 : f3_0 ∈ R₀.floor k3) (hf31 : f3_1 ∈ R₁.floor 0)
    (hk0 : k0 ≤ n0) (hk1 : k1 ≤ n0) (hk2 : k2 ≤ n0) (hk3 : k3 ≤ n0)
    (l3 : ℕ) (hl3 : l3 = min (p0 * (n0 + 1 - k3)) (p1 * (n1 + 1)))
    (hsum : l3 + (n0 + 1 - k2) + (n0 + 1 - k1) + (n0 + 1 - k0) ≤ 425000)
    (hw : 1001 * (q0 * e ^ 3) * w ≤ 1000 * ((n0 + 1 - k0) * (n0 + 1 - k1) * (n0 + 1 - k2) * l3)) :
    (w : ℕ∞) ≤ localLength (Ideal.ofList [f0, f1, f2, ray (f3_0 ^ p0) (f3_1 ^ p1) c]) W hp := by
  have hpL := liftIdeal6_isPrime hp
  have hl3_pos : 0 < l3 := by rw [hl3]; exact lt_min (Nat.mul_pos hp0 (by omega)) (Nat.mul_pos hp1 (by omega))
  have hgo : ∀ t0 : Fin 6, t0 = 4 ∨ t0 = 5 → movingAt6 (liftIdeal6 W) t0 →
      (w : ℕ∞) ≤ localLength (Ideal.ofList [f0, f1, f2, ray (f3_0 ^ p0) (f3_1 ^ p1) c]) W hp := fun t0 ht0 hm => by
    obtain ⟨t1, t2, D3, hD3, hpaid⟩ := climb6Q_awake_dim2 hpL hm hd he hq0
    have ha0 : At6 _ R₀ n0 := At6.push (At6.push (At6.push (hh0.at_seed ht0 hpL hn0 hb0) hs0 hn0 (Or.inr ⟨t1, rfl⟩)) hs0 hn0 (Or.inr ⟨t2, rfl⟩)) hs0 hn0 hD3
    have ha1 : At6 _ R₁ n1 := At6.push (At6.push (At6.push (hh1.at_seed ht0 hpL hn1 hb1) hs1 hn1 (Or.inr ⟨t1, rfl⟩)) hs1 hn1 (Or.inr ⟨t2, rfl⟩)) hs1 hn1 hD3
    have hr : pack6 BaseField (ray (f3_0 ^ p0) (f3_1 ^ p1) c) ∈ _ :=
      hl3 ▸ ray_part6 c (ha0 hf30 (by omega)) (ha1 hf31 (by omega))
    rw [pack6_length _ W hp, liftIdeal6_ofList_eq]
    exact Paid6.fee4_1001 hpaid (by positivity) (ha0 hf0 (by omega)) (by omega) (ha0 hf1 (by omega)) (by omega)
      (ha0 hf2 (by omega)) (by omega) hr hl3_pos hsum hw
  exact haw.elim (hgo 4 (Or.inl rfl)) (hgo 5 (Or.inr rfl))

lemma fee4_plain_ray6 {R₀ R₁ : Ramp6} {e q0 m0 m1 n0 n1 k0 k1 k2 k3 p0 p1 w : ℕ} {W : Ideal Poly6}
    {f0 f1 f2 f3_0 f3_1 : Poly6} (c : BaseField)
    (hp : W.IsPrime) (he : 0 < e) (hp0 : 0 < p0) (hp1 : 0 < p1) (hd : d6 W ≤ 2)
    (hh0 : Deep6Q R₀ e q0 m0) (hs0 : Strong6Q R₀ e m0) (hn0 : n0 ≤ m0) (hb0 : baseOf6 (R₀.floor n0 : Set Poly6) W)
    (hh1 : Deep6Q R₁ e q0 m1) (hs1 : Strong6Q R₁ e m1) (hn1 : n1 ≤ m1) (hb1 : baseOf6 (R₁.floor n1 : Set Poly6) W)
    (hf0 : f0 ∈ R₀.floor k0) (hf1 : f1 ∈ R₀.floor k1) (hf2 : f2 ∈ R₀.floor k2)
    (hf30 : f3_0 ∈ R₀.floor k3) (hf31 : f3_1 ∈ R₁.floor 0)
    (hk0 : k0 ≤ n0) (hk1 : k1 ≤ n0) (hk2 : k2 ≤ n0) (hk3 : k3 ≤ n0)
    (l3 : ℕ) (hl3 : l3 = min (p0 * (n0 + 1 - k3)) (p1 * (n1 + 1)))
    (hsum : l3 + (n0 + 1 - k2) + (n0 + 1 - k1) + (n0 + 1 - k0) ≤ 425000)
    (hw : 1001 * (e ^ 4) * w ≤ 1000 * ((n0 + 1 - k0) * (n0 + 1 - k1) * (n0 + 1 - k2) * l3)) :
    (w : ℕ∞) ≤ localLength (Ideal.ofList [f0, f1, f2, ray (f3_0 ^ p0) (f3_1 ^ p1) c]) W hp := by
  have hpL := liftIdeal6_isPrime hp
  have hdL : dim6 (liftIdeal6 W) ≤ 2 := hd
  have hl3_pos : 0 < l3 := by rw [hl3]; exact lt_min (Nat.mul_pos hp0 (by omega)) (Nat.mul_pos hp1 (by omega))
  have hcard2 (a b : Fin 6) : ({a, b} : Finset (Fin 6)).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  have hcard3 (a b c' : Fin 6) : ({a, b, c'} : Finset (Fin 6)).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hcard2 b c') 1)
  obtain ⟨t0, _, q0', hq0W, _, hq0live⟩ := climb_basic6 hpL (∅ : Finset (Fin 6)) (by simp; omega)
  have h0 := (ready6 hpL).lift he (unlimited6 hpL hq0W) hq0live
  obtain ⟨t1, _, q1, hq1W, hq1S, hq1live⟩ := climb_basic6 hpL ({t0} : Finset (Fin 6)) (by simp; omega)
  have h1 := h0.lift he (preserve6 (unlimited6 hpL hq1W) (hq1S t0 (by simp)) e) hq1live
  obtain ⟨t2, _, q2, hq2W, hq2S, hq2live⟩ := climb_basic6 hpL ({t0, t1} : Finset (Fin 6)) (by have := hcard2 t0 t1; omega)
  have h2 := h1.lift he (preserve6 (preserve6 (unlimited6 hpL hq2W) (hq2S t0 (by simp)) e) (hq2S t1 (by simp)) e) hq2live
  obtain ⟨D3, hD3, q3, hq3W, hq3S, hq3live⟩ := climb_final6 hpL ({t0, t1, t2} : Finset (Fin 6)) (by have := hcard3 t0 t1 t2; omega)
  have h3 := h2.lift he (preserve6 (preserve6 (preserve6 (unlimited6 hpL hq3W) (hq3S t0 (by simp)) e) (hq3S t1 (by simp)) e) (hq3S t2 (by simp)) e) hq3live
  rw [show (3 + 1) * e * ((2 + 1) * e * ((1 + 1) * e * ((0 + 1) * e * 1))) = 24 * e ^ 4 by ring] at h3
  have ha0 : At6 _ R₀ n0 := At6.push (At6.push (At6.push (At6.push (hh0.at_start hpL hn0 hb0) hs0 hn0 (Or.inr ⟨t0, rfl⟩)) hs0 hn0 (Or.inr ⟨t1, rfl⟩)) hs0 hn0 (Or.inr ⟨t2, rfl⟩)) hs0 hn0 hD3
  have ha1 : At6 _ R₁ n1 := At6.push (At6.push (At6.push (At6.push (hh1.at_start hpL hn1 hb1) hs1 hn1 (Or.inr ⟨t0, rfl⟩)) hs1 hn1 (Or.inr ⟨t1, rfl⟩)) hs1 hn1 (Or.inr ⟨t2, rfl⟩)) hs1 hn1 hD3
  have hr : pack6 BaseField (ray (f3_0 ^ p0) (f3_1 ^ p1) c) ∈ _ :=
    hl3 ▸ ray_part6 c (ha0 hf30 (by omega)) (ha1 hf31 (by omega))
  rw [pack6_length _ W hp, liftIdeal6_ofList_eq]
  exact Paid6.fee4_1001 h3 (by positivity) (ha0 hf0 (by omega)) (by omega) (ha0 hf1 (by omega)) (by omega)
    (ha0 hf2 (by omega)) (by omega) hr hl3_pos hsum hw

lemma fee5_axes_ray6 {R₀ R₁ : Ramp6} {e q0 m0 m1 n0 n1 k0 k1 k2 k3 k4 k4_1 p0 p1 w : ℕ} {W : Ideal Poly6}
    {x y : Jets6} {f0 f1 f2 f3_0 f3_1 f4_0 f4_1 : Poly6} (c d : BaseField)
    (hp : W.IsPrime) (he : 0 < e) (hq0 : 0 < q0) (hp0 : 0 < p0) (hp1 : 0 < p1)
    (hxy : Axes6 (liftIdeal6 W) x y) (hd : d6 W ≤ 1)
    (hh0 : Deep6Q R₀ e q0 m0) (hs0 : Strong6Q R₀ e m0) (hn0 : n0 ≤ m0) (hb0 : baseOf6 (R₀.floor n0 : Set Poly6) W)
    (hh1 : Deep6Q R₁ e q0 m1) (hs1 : Strong6Q R₁ e m1) (hn1 : n1 ≤ m1) (hb1 : baseOf6 (R₁.floor n1 : Set Poly6) W)
    (hf0 : f0 ∈ R₀.floor k0) (hf1 : f1 ∈ R₀.floor k1) (hf2 : f2 ∈ R₀.floor k2)
    (hf30 : f3_0 ∈ R₀.floor k3) (hf31 : f3_1 ∈ R₁.floor 0)
    (hf40 : f4_0 ∈ R₀.floor k4) (hf41 : f4_1 ∈ R₁.floor k4_1)
    (hk0 : k0 ≤ n0) (hk1 : k1 ≤ n0) (hk2 : k2 ≤ n0) (hk3 : k3 ≤ n0) (hk4 : k4 ≤ n0) (hk41 : k4_1 ≤ n1)
    (l3 l4 : ℕ) (hl3 : l3 = min (p0 * (n0 + 1 - k3)) (p1 * (n1 + 1)))
    (hl4 : l4 = min (n0 + 1 - k4) (n1 + 1 - k4_1))
    (hsum : l4 + l3 + (n0 + 1 - k2) + (n0 + 1 - k1) + (n0 + 1 - k0) ≤ 425000)
    (hw : 1001 * (q0 ^ 2 * e ^ 3) * w ≤ 1000 * ((n0 + 1 - k0) * (n0 + 1 - k1) * (n0 + 1 - k2) * l3 * l4)) :
    (w : ℕ∞) ≤ localLength (Ideal.ofList [f0, f1, f2, ray (f3_0 ^ p0) (f3_1 ^ p1) c, ray f4_0 f4_1 d]) W hp := by
  obtain ⟨t1, t2, D3, hD3, hpaid⟩ := climb6Q_axes_dim1 hxy hd he hq0
  have ha0 : At6 _ R₀ n0 := At6.push (At6.push (At6.push (hh0.at_axes hq0 hxy.prime hn0 hb0) hs0 hn0 (Or.inr ⟨t1, rfl⟩)) hs0 hn0 (Or.inr ⟨t2, rfl⟩)) hs0 hn0 hD3
  have ha1 : At6 _ R₁ n1 := At6.push (At6.push (At6.push (hh1.at_axes hq0 hxy.prime hn1 hb1) hs1 hn1 (Or.inr ⟨t1, rfl⟩)) hs1 hn1 (Or.inr ⟨t2, rfl⟩)) hs1 hn1 hD3
  have hr3 : pack6 BaseField (ray (f3_0 ^ p0) (f3_1 ^ p1) c) ∈ _ :=
    hl3 ▸ ray_part6 c (ha0 hf30 (by omega)) (ha1 hf31 (by omega))
  have hr4 : pack6 BaseField (ray f4_0 f4_1 d) ∈ _ :=
    hl4 ▸ ray_part6_lin d (ha0 hf40 (by omega)) (ha1 hf41 (by omega))
  have hl3_pos : 0 < l3 := by rw [hl3]; exact lt_min (Nat.mul_pos hp0 (by omega)) (Nat.mul_pos hp1 (by omega))
  have hl4_pos : 0 < l4 := by rw [hl4]; exact lt_min (by omega) (by omega)
  rw [pack6_length _ W hp, liftIdeal6_ofList_eq]
  exact Paid6.fee5_1001 hpaid (by positivity) (ha0 hf0 (by omega)) (by omega) (ha0 hf1 (by omega)) (by omega)
    (ha0 hf2 (by omega)) (by omega) hr3 hl3_pos hr4 hl4_pos hsum hw

lemma fee5_plain_ray6 {R₀ R₁ : Ramp6} {e q0 m0 m1 n0 n1 k0 k1 k2 k3 k4 k4_1 p0 p1 w : ℕ} {W : Ideal Poly6}
    {f0 f1 f2 f3_0 f3_1 f4_0 f4_1 : Poly6} (c d : BaseField)
    (hp : W.IsPrime) (he : 0 < e) (hp0 : 0 < p0) (hp1 : 0 < p1) (hd : d6 W ≤ 1)
    (hh0 : Deep6Q R₀ e q0 m0) (hs0 : Strong6Q R₀ e m0) (hn0 : n0 ≤ m0) (hb0 : baseOf6 (R₀.floor n0 : Set Poly6) W)
    (hh1 : Deep6Q R₁ e q0 m1) (hs1 : Strong6Q R₁ e m1) (hn1 : n1 ≤ m1) (hb1 : baseOf6 (R₁.floor n1 : Set Poly6) W)
    (hf0 : f0 ∈ R₀.floor k0) (hf1 : f1 ∈ R₀.floor k1) (hf2 : f2 ∈ R₀.floor k2)
    (hf30 : f3_0 ∈ R₀.floor k3) (hf31 : f3_1 ∈ R₁.floor 0)
    (hf40 : f4_0 ∈ R₀.floor k4) (hf41 : f4_1 ∈ R₁.floor k4_1)
    (hk0 : k0 ≤ n0) (hk1 : k1 ≤ n0) (hk2 : k2 ≤ n0) (hk3 : k3 ≤ n0) (hk4 : k4 ≤ n0) (hk41 : k4_1 ≤ n1)
    (l3 l4 : ℕ) (hl3 : l3 = min (p0 * (n0 + 1 - k3)) (p1 * (n1 + 1)))
    (hl4 : l4 = min (n0 + 1 - k4) (n1 + 1 - k4_1))
    (hsum : l4 + l3 + (n0 + 1 - k2) + (n0 + 1 - k1) + (n0 + 1 - k0) ≤ 425000)
    (hw : 1001 * (e ^ 5) * w ≤ 1000 * ((n0 + 1 - k0) * (n0 + 1 - k1) * (n0 + 1 - k2) * l3 * l4)) :
    (w : ℕ∞) ≤ localLength (Ideal.ofList [f0, f1, f2, ray (f3_0 ^ p0) (f3_1 ^ p1) c, ray f4_0 f4_1 d]) W hp := by
  have hpL := liftIdeal6_isPrime hp
  obtain ⟨t0, t1, t2, t3, D4, hD4, hpaid⟩ := climb6Q_start_dim1 hpL hd he
  have ha0 : At6 _ R₀ n0 := At6.push (At6.push (At6.push (At6.push (At6.push (hh0.at_start hpL hn0 hb0) hs0 hn0 (Or.inr ⟨t0, rfl⟩)) hs0 hn0 (Or.inr ⟨t1, rfl⟩)) hs0 hn0 (Or.inr ⟨t2, rfl⟩)) hs0 hn0 (Or.inr ⟨t3, rfl⟩)) hs0 hn0 hD4
  have ha1 : At6 _ R₁ n1 := At6.push (At6.push (At6.push (At6.push (At6.push (hh1.at_start hpL hn1 hb1) hs1 hn1 (Or.inr ⟨t0, rfl⟩)) hs1 hn1 (Or.inr ⟨t1, rfl⟩)) hs1 hn1 (Or.inr ⟨t2, rfl⟩)) hs1 hn1 (Or.inr ⟨t3, rfl⟩)) hs1 hn1 hD4
  have hr3 : pack6 BaseField (ray (f3_0 ^ p0) (f3_1 ^ p1) c) ∈ _ :=
    hl3 ▸ ray_part6 c (ha0 hf30 (by omega)) (ha1 hf31 (by omega))
  have hr4 : pack6 BaseField (ray f4_0 f4_1 d) ∈ _ :=
    hl4 ▸ ray_part6_lin d (ha0 hf40 (by omega)) (ha1 hf41 (by omega))
  have hl3_pos : 0 < l3 := by rw [hl3]; exact lt_min (Nat.mul_pos hp0 (by omega)) (Nat.mul_pos hp1 (by omega))
  have hl4_pos : 0 < l4 := by rw [hl4]; exact lt_min (by omega) (by omega)
  rw [pack6_length _ W hp, liftIdeal6_ofList_eq]
  exact Paid6.fee5_1001 hpaid (by positivity) (ha0 hf0 (by omega)) (by omega) (ha0 hf1 (by omega)) (by omega)
    (ha0 hf2 (by omega)) (by omega) hr3 hl3_pos hr4 hl4_pos hsum hw

lemma fee6_mark_ray6 {h_fam A_fam : ℕ} {u del} (M : P1.ModelAt h_fam u del) {Γ : Finset K}
    (F : P1.FamilyAt A_fam M Γ) (γ : K)
    {R₀ R₁ : Ramp6} {e q0 m0 m1 k0 k1 k2 k3 k4 k4_1 k5 k5_1 p0 p1 w : ℕ}
    {f0 f1 f2 f3_0 f3_1 f4_0 f4_1 f5_0 f5_1 : Poly6} (c d u0 : BaseField)
    (he : 0 < e) (hq0 : 0 < q0) (hp0 : 0 < p0) (hp1 : 0 < p1)
    (hh0 : Deep6Q R₀ e q0 m0) (hs0 : Strong6Q R₀ e m0) (hb0 : baseOf6 (R₀.floor m0 : Set Poly6) (mark6 M F γ))
    (hh1 : Deep6Q R₁ e q0 m1) (hs1 : Strong6Q R₁ e m1) (hb1 : baseOf6 (R₁.floor m1 : Set Poly6) (mark6 M F γ))
    (hf0 : f0 ∈ R₀.floor k0) (hf1 : f1 ∈ R₀.floor k1) (hf2 : f2 ∈ R₀.floor k2)
    (hf30 : f3_0 ∈ R₀.floor k3) (hf31 : f3_1 ∈ R₁.floor 0)
    (hf40 : f4_0 ∈ R₀.floor k4) (hf41 : f4_1 ∈ R₁.floor k4_1)
    (hf50 : f5_0 ∈ R₀.floor k5) (hf51 : f5_1 ∈ R₁.floor k5_1)
    (hk0 : k0 ≤ m0) (hk1 : k1 ≤ m0) (hk2 : k2 ≤ m0) (hk3 : k3 ≤ m0) (hk4 : k4 ≤ m0) (hk41 : k4_1 ≤ m1)
    (hk5 : k5 ≤ m0) (hk51 : k5_1 ≤ m1)
    (l3 l4 l5 : ℕ) (hl3 : l3 = min (p0 * (m0 + 1 - k3)) (p1 * (m1 + 1)))
    (hl4 : l4 = min (m0 + 1 - k4) (m1 + 1 - k4_1)) (hl5 : l5 = min (m0 + 1 - k5) (m1 + 1 - k5_1))
    (hsum : l5 + l4 + l3 + (m0 + 1 - k2) + (m0 + 1 - k1) + (m0 + 1 - k0) ≤ 350000)
    (hw : 1001 * (q0 ^ 2 * e ^ 4) * w ≤ 1000 * ((m0 + 1 - k0) * (m0 + 1 - k1) * (m0 + 1 - k2) * l3 * l4 * l5)) :
    (w : ℕ∞) ≤ localLength (Ideal.ofList [f0, f1, f2, ray (f3_0 ^ p0) (f3_1 ^ p1) c, ray f4_0 f4_1 d, ray f5_0 f5_1 u0])
      (mark6 M F γ) (mark6_isPrime M F γ) := by
  have hp := mark6_isPrime M F γ; have hpL := liftIdeal6_isPrime hp
  have hpaid := point_rank6Q M F γ hpL he hq0
  have ha0 : At6 _ R₀ m0 := At6.push (At6.push (At6.push (At6.push (hh0.at_seeds hq0 hpL le_rfl hb0) hs0 le_rfl (Or.inr ⟨3, rfl⟩)) hs0 le_rfl (Or.inr ⟨2, rfl⟩)) hs0 le_rfl (Or.inr ⟨1, rfl⟩)) hs0 le_rfl (Or.inr ⟨0, rfl⟩)
  have ha1 : At6 _ R₁ m1 := At6.push (At6.push (At6.push (At6.push (hh1.at_seeds hq0 hpL le_rfl hb1) hs1 le_rfl (Or.inr ⟨3, rfl⟩)) hs1 le_rfl (Or.inr ⟨2, rfl⟩)) hs1 le_rfl (Or.inr ⟨1, rfl⟩)) hs1 le_rfl (Or.inr ⟨0, rfl⟩)
  have hr3 : pack6 BaseField (ray (f3_0 ^ p0) (f3_1 ^ p1) c) ∈ _ :=
    hl3 ▸ ray_part6 c (ha0 hf30 (by omega)) (ha1 hf31 (by omega))
  have hr4 : pack6 BaseField (ray f4_0 f4_1 d) ∈ _ :=
    hl4 ▸ ray_part6_lin d (ha0 hf40 (by omega)) (ha1 hf41 (by omega))
  have hr5 : pack6 BaseField (ray f5_0 f5_1 u0) ∈ _ :=
    hl5 ▸ ray_part6_lin u0 (ha0 hf50 (by omega)) (ha1 hf51 (by omega))
  have hl3_pos : 0 < l3 := by rw [hl3]; exact lt_min (Nat.mul_pos hp0 (by omega)) (Nat.mul_pos hp1 (by omega))
  have hl4_pos : 0 < l4 := by rw [hl4]; exact lt_min (by omega) (by omega)
  have hl5_pos : 0 < l5 := by rw [hl5]; exact lt_min (by omega) (by omega)
  rw [pack6_length _ (mark6 M F γ) hp, liftIdeal6_ofList_eq]
  exact Paid6.fee6_1001 hpaid (by positivity) (ha0 hf0 (by omega)) (by omega) (ha0 hf1 (by omega)) (by omega)
    (ha0 hf2 (by omega)) (by omega) hr3 hl3_pos hr4 hl4_pos hr5 hl5_pos hsum hw

end PowerRayAndGeo6Sec

/-! #### 3E. General-`q0` `Suite6Cfg`, `Sound6`, and Master 2-Branch Tower Theorem `SuiteTower6.count` -/

section Suite6CountSec
set_option synthInstance.maxHeartbeats 120000

def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

lemma le_mul_ceilDiv {a b : ℕ} (hb : 0 < b) : a ≤ ceilDiv a b * b := by
  have h1 := Nat.div_add_mod (a + b - 1) b
  have h2 := Nat.mod_lt (a + b - 1) hb
  unfold ceilDiv; rw [mul_comm] at h1; omega

lemma div_le_ceilDiv_cast {a b : ℕ} (hb : 0 < b) : (a : ℚ) / (b : ℚ) ≤ (ceilDiv a b : ℚ) := by
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast le_mul_ceilDiv hb

lemma i6ZTuple_nonneg (s : Fin 6 → Slab6)
    (hc : ∀ v : Fin 6, ∃ i, Finsupp.single v 1 ∈ layers6 (fun k => (s k).cls) (fun k => (s k).b) i) :
    0 ≤ i6ZTuple s := by
  have hnn : (0 : ℚ) ≤ area6 (frame6 s hc) := by
    rw [← mass6_bot]; exact mass6_nonneg _ ⊥ Finset.univ ambient6
  rw [area6_frame6] at hnn
  have hq : (0 : ℚ) ≤ (i6ZTuple s : ℚ) := by linarith
  exact_mod_cast hq

lemma cast_toNat_i6ZTuple (s : Fin 6 → Slab6)
    (hc : ∀ v : Fin 6, ∃ i, Finsupp.single v 1 ∈ layers6 (fun k => (s k).cls) (fun k => (s k).b) i) :
    ((i6ZTuple s).toNat : ℚ) = (i6ZTuple s : ℚ) := by
  have hnn := i6ZTuple_nonneg s hc
  exact_mod_cast Int.toNat_of_nonneg hnn

lemma one_le_frac_of_ray {W p0 p1 v0 v1 : ℕ} (hp0 : 0 < p0) (_hp1 : 0 < p1)
    (hw0 : 0 < W / p0) (hw1 : 0 < W / p1) (h : W ≤ p0 * v0 + p1 * v1) :
    (1 : ℚ) ≤ (v0 : ℚ) / ((W / p0 : ℕ) : ℚ) + (v1 : ℚ) / ((W / p1 : ℕ) : ℚ) := by
  have hWpos : (0 : ℚ) < (W : ℚ) := by
    have : 0 < W := by have := Nat.div_mul_le_self W p0; nlinarith
    exact_mod_cast this
  have hm0 : ((W / p0 : ℕ) : ℚ) * (p0 : ℚ) ≤ (W : ℚ) := by exact_mod_cast Nat.div_mul_le_self W p0
  have hm1 : ((W / p1 : ℕ) : ℚ) * (p1 : ℚ) ≤ (W : ℚ) := by exact_mod_cast Nat.div_mul_le_self W p1
  have h1 : (p0 : ℚ) * (v0 : ℚ) / (W : ℚ) ≤ (v0 : ℚ) / ((W / p0 : ℕ) : ℚ) := by
    rw [div_le_div_iff₀ hWpos (by positivity)]
    calc (p0 : ℚ) * (v0 : ℚ) * ((W / p0 : ℕ) : ℚ) = (v0 : ℚ) * (((W / p0 : ℕ) : ℚ) * (p0 : ℚ)) := by ring
      _ ≤ (v0 : ℚ) * (W : ℚ) := mul_le_mul_of_nonneg_left hm0 (Nat.cast_nonneg _)
  have h2 : (p1 : ℚ) * (v1 : ℚ) / (W : ℚ) ≤ (v1 : ℚ) / ((W / p1 : ℕ) : ℚ) := by
    rw [div_le_div_iff₀ hWpos (by positivity)]
    calc (p1 : ℚ) * (v1 : ℚ) * ((W / p1 : ℕ) : ℚ) = (v1 : ℚ) * (((W / p1 : ℕ) : ℚ) * (p1 : ℚ)) := by ring
      _ ≤ (v1 : ℚ) * (W : ℚ) := mul_le_mul_of_nonneg_left hm1 (Nat.cast_nonneg _)
  have hsum : (1 : ℚ) ≤ ((p0 : ℚ) * (v0 : ℚ) + (p1 : ℚ) * (v1 : ℚ)) / (W : ℚ) := by
    rw [le_div_iff₀ hWpos, one_mul]; exact_mod_cast h
  rw [add_div] at hsum; exact hsum.trans (add_le_add h1 h2)

lemma frac_bound_single {v0 v1 w0 w1 u0 u1 B0 B1 M : ℚ} (hw0 : 0 < w0) (hw1 : 0 < w1)
    (hv0 : 0 ≤ v0) (hv1 : 0 ≤ v1) (hM : 0 ≤ M) (h1 : 1 ≤ v0 / w0 + v1 / w1)
    (hM0 : M ≤ u0) (hM1 : M ≤ u1) (hB0 : v0 * u0 ≤ B0) (hB1 : v1 * u1 ≤ B1) :
    M ≤ B0 / w0 + B1 / w1 := by
  calc M = 1 * M := (one_mul M).symm
    _ ≤ (v0 / w0 + v1 / w1) * M := mul_le_mul_of_nonneg_right h1 hM
    _ = v0 * M / w0 + v1 * M / w1 := by ring
    _ ≤ v0 * u0 / w0 + v1 * u1 / w1 := add_le_add
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM0 hv0) hw0.le)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM1 hv1) hw1.le)
    _ ≤ B0 / w0 + B1 / w1 := add_le_add
        (div_le_div_of_nonneg_right hB0 hw0.le) (div_le_div_of_nonneg_right hB1 hw1.le)

lemma size6_X_v1 : Size6 (Polynomial.X : Poly6) slabV1.cls slabV1.b := by
  refine ⟨by simp [slabV1], fun k m hm => ?_⟩
  have hk1 : k = 1 := by
    by_contra hne; rw [Polynomial.coeff_X, ite_eq_right (Ne.symm hne)] at hm; simp at hm
  subst hk1
  rw [Polynomial.coeff_X_one, MvPolynomial.support_one, Finset.mem_singleton] at hm
  subst hm; simp [slabV1, Slab6.cls, box5, Support5Cap]

lemma size6_graph6_param5 : Size6 (graph6 parameter5) slabGRAPH.cls slabGRAPH.b := by
  refine ⟨?_, fun k m hm => ?_⟩
  · unfold graph6
    exact (Polynomial.natDegree_sub_le _ _).trans (by simp [slabGRAPH])
  · unfold graph6 at hm
    rw [Polynomial.coeff_sub] at hm
    by_cases hk0 : k = 0
    · subst hk0
      rw [Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub, MvPolynomial.support_neg] at hm
      have hpar : parameter5 = MvPolynomial.monomial (Finsupp.single (4 : Fin 5) p7000) (1 : BaseField) := by
        simp [parameter5, MvPolynomial.X_pow_eq_monomial]
      rw [hpar, MvPolynomial.support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton] at hm
      subst hm; simp [slabGRAPH, Slab6.cls, box5, Support5Cap]
    · rw [Polynomial.coeff_C, ite_eq_right hk0, sub_zero] at hm
      have hk1 : k = 1 := by
        by_contra hne; rw [Polynomial.coeff_X, ite_eq_right (Ne.symm hne)] at hm; simp at hm
      subst hk1
      rw [Polynomial.coeff_X_one, MvPolynomial.support_one, Finset.mem_singleton] at hm
      subst hm; simp [slabGRAPH, Slab6.cls, box5, Support5Cap]

lemma X_not_mem_map_C {C : Ideal Poly5s} (hC : C.IsPrime) :
    (Polynomial.X : Poly6) ∉ C.map Polynomial.C := by
  have hcoeff : ∀ p ∈ C.map Polynomial.C, ∀ k : ℕ, p.coeff k ∈ C := fun p hp => by
    refine Submodule.span_induction ?_ (fun _ => by simp)
      (fun x y _ _ hx hy k => by rw [Polynomial.coeff_add]; exact C.add_mem (hx k) (hy k))
      (fun a x _ hx k => by
        rw [smul_eq_mul, Polynomial.coeff_mul]
        exact C.sum_mem fun uv _ => C.mul_mem_left _ (hx uv.2)) hp
    rintro _ ⟨a, ha, rfl⟩ k
    rw [Polynomial.coeff_C]; split_ifs <;> [exact ha; exact C.zero_mem]
  intro hX
  have h1 : (1 : Poly5s) ∈ C := by simpa using hcoeff Polynomial.X hX 1
  exact hC.ne_top (Ideal.eq_top_of_isUnit_mem C h1 isUnit_one)

lemma cut_map_C_X_eq_locus6_zero (C : Ideal Poly5s) :
    cut (C.map Polynomial.C) Polynomial.X = locus6 0 C := by
  rw [locus6_eq, graph6, map_zero, sub_zero]

lemma movingAt6_of_graph6_mem {S : Ideal Poly6} (hS : S.IsPrime) (hg : graph6 parameter5 ∈ S) :
    movingAt6 (liftIdeal6 S) 5 := by
  refine ⟨pack6 BaseField (graph6 parameter5), mem_pack6.mpr hg, ?_⟩
  have hpd : MvPolynomial.pderiv (5 : Fin 6) (pack6 BaseField (graph6 parameter5)) = 1 := by
    rw [graph6, map_sub, pack6_X, map_sub, MvPolynomial.pderiv_X_self, pderiv_v_pack6_C, sub_zero]
  rw [hpd]; exact (liftIdeal6_isPrime hS).one_notMem

lemma not_mem_z_sub_of_two {h_fam A_fam : ℕ} {u del} (M : P1.ModelAt h_fam u del) {Γ : Finset K}
    (F : P1.FamilyAt A_fam M Γ) {W : Ideal Poly6} {E : Finset K}
    (hcard : 2 ≤ E.card) (hinc : ∀ γ ∈ E, W ≤ mark6 M F γ) {γ : K} (_hγ : γ ∈ E) :
    Polynomial.C (MvPolynomial.X (4 : Fin 5) - MvPolynomial.C (jetPoint5 M F γ 4)) ∉ W := by
  obtain ⟨γ1, h1, γ2, h2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < E.card)
  have hother : ∃ γ' ∈ E, γ' ≠ γ := by
    by_cases h : γ1 = γ
    · exact ⟨γ2, h2, h ▸ hne.symm⟩
    · exact ⟨γ1, h1, h⟩
  obtain ⟨γ', hγ', hne'⟩ := hother
  intro hmem
  have hm := hinc γ' hγ' hmem
  rw [mark6_eq_locus6, mem_locus6_parameter5, specFrob6_C, pointKer5, RingHom.mem_ker] at hm
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at hm
  change algebraMap (Polynomial L) BaseField (Polynomial.C (algebraMap K L (M.label γ'))) =
    algebraMap (Polynomial L) BaseField (Polynomial.C (algebraMap K L (M.label γ))) at hm
  have h1 := (algebraMap K L).injective (Polynomial.C_injective (IsFractionRing.injective (Polynomial L) BaseField hm))
  change γ' - M.shift = γ - M.shift at h1
  exact hne' (sub_left_inj.mp h1)

lemma mark6_injective {h_fam A_fam : ℕ} {u del} (M : P1.ModelAt h_fam u del) {Γ : Finset K}
    (F : P1.FamilyAt A_fam M Γ) : Function.Injective (mark6 M F) := fun γ1 γ2 heq => by
  by_contra hne
  have hdz : Polynomial.C (MvPolynomial.X (4 : Fin 5) - MvPolynomial.C (jetPoint5 M F γ1 4)) ∈ mark6 M F γ2 := by
    rw [← heq, mark6_eq_locus6, mem_locus6_parameter5, specFrob6_C, pointKer5, RingHom.mem_ker]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  rw [mark6_eq_locus6, mem_locus6_parameter5, specFrob6_C, pointKer5, RingHom.mem_ker] at hdz
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at hdz
  change algebraMap (Polynomial L) BaseField (Polynomial.C (algebraMap K L (M.label γ2))) =
    algebraMap (Polynomial L) BaseField (Polynomial.C (algebraMap K L (M.label γ1))) at hdz
  have h1 := (algebraMap K L).injective (Polynomial.C_injective (IsFractionRing.injective (Polynomial L) BaseField hdz))
  change γ2 - M.shift = γ1 - M.shift at h1
  exact hne (sub_left_inj.mp h1).symm

lemma mem_aeval_zero_of_le_mark6 {h_fam A_fam : ℕ} {u del} (M : P1.ModelAt h_fam u del) {Γ : Finset K}
    (F : P1.FamilyAt A_fam M Γ) {Q : Ideal Poly6} {γ : K} (hle : Q ≤ mark6 M F γ)
    {p : Poly5s} (hp : p ∈ Q.comap Polynomial.C) :
    MvPolynomial.aeval (jetPoint5 M F γ) p = 0 := by
  have hm := hle (Ideal.mem_comap.mp hp)
  rw [mark6_eq_locus6, mem_locus6_parameter5, specFrob6_C, pointKer5, RingHom.mem_ker] at hm
  exact hm

/-- Configuration for a general 2-branch power-ray `Suite_3 + SubT` cutting tower
(supports arbitrary `q0 ≥ 1` and arbitrary secondary ramp `(D2, w2, A2, B2, m2)`). -/
structure Suite6Cfg where
  d3 : ℕ
  w3 : ℕ
  a3 : ℕ
  b3 : ℕ
  m3 : ℕ
  i1 : ℕ
  i2 : ℕ
  k3 : ℕ
  j_cl : ℕ
  n3 : ℕ
  n4 : ℕ
  j1 : ℕ
  n1 : ℕ
  n1_C : ℕ
  p3_cl_0 : ℕ
  p3_cl_1 : ℕ
  p3_S_0 : ℕ
  p3_S_1 : ℕ
  p3_C_0 : ℕ
  p3_C_1 : ℕ
  p3_M_0 : ℕ
  p3_M_1 : ℕ
  marks0 : ℕ
  marks1 : ℕ
  s0 : ℕ
  s1 : ℕ
  D_hs : ℕ
  w_hs : ℕ
  m_hs : ℕ
  eta5_0 : ℕ
  eta5_1 : ℕ
  bd0 : ℕ
  bw0 : ℕ
  bd1 : ℕ
  bw1 : ℕ
  df : ℕ
  df_th : ℕ
  iso_s : Iso6
  iso_p : Iso6
deriving DecidableEq

namespace Suite6Cfg

def R0 (c : Suite6Cfg) : Slab6 := mkSlab c.d3 c.w3 c.a3 c.b3
def M4 (c : Suite6Cfg) (D2 w2 A2 B2 : ℕ) : Slab6 :=
  mkSlab (max c.d3 D2) (max c.w3 w2) (max c.a3 A2) (max c.b3 B2)

def l3_cl (c : Suite6Cfg) : ℕ := min (c.p3_cl_0 * (c.j_cl + 1 - c.k3)) (c.p3_cl_1 * (c.j1 + 1))
def l3_S (c : Suite6Cfg) : ℕ := min (c.p3_S_0 * (c.n3 + 1 - c.k3)) (c.p3_S_1 * (c.n1 + 1))
def l3_C (c : Suite6Cfg) : ℕ := min (c.p3_C_0 * (c.n4 + 1 - c.k3)) (c.p3_C_1 * (c.n1_C + 1))
def l4_C (c : Suite6Cfg) : ℕ := min (c.n4 + 1 - c.n3) (c.n1_C + 1 - c.n1)
def l3_M (c : Suite6Cfg) (m2 : ℕ) : ℕ := min (c.p3_M_0 * (c.m3 + 1 - c.k3)) (c.p3_M_1 * (m2 + 1))
def l4_M (c : Suite6Cfg) (m2 : ℕ) : ℕ := min (c.m3 + 1 - c.n3) (m2 + 1 - c.n1)
def l5_M (c : Suite6Cfg) (m2 : ℕ) : ℕ := min (c.m3 + 1 - c.n4) (m2 + 1 - c.n1_C)

def sum4_cl (c : Suite6Cfg) : ℕ := (c.j_cl + 1) + (c.j_cl + 1 - c.i1) + (c.j_cl + 1 - c.i2) + c.l3_cl
def sum4_S (c : Suite6Cfg) : ℕ := (c.n3 + 1) + (c.n3 + 1 - c.i1) + (c.n3 + 1 - c.i2) + c.l3_S
def sum5_C (c : Suite6Cfg) : ℕ := (c.n4 + 1) + (c.n4 + 1 - c.i1) + (c.n4 + 1 - c.i2) + c.l3_C + c.l4_C
def sum6_M (c : Suite6Cfg) (m2 : ℕ) : ℕ :=
  (c.m3 + 1) + (c.m3 + 1 - c.i1) + (c.m3 + 1 - c.i2) + c.l3_M m2 + c.l4_M m2 + c.l5_M m2

def vol4_cl (c : Suite6Cfg) : ℕ := (c.j_cl + 1) * (c.j_cl + 1 - c.i1) * (c.j_cl + 1 - c.i2) * c.l3_cl
def vol4_S (c : Suite6Cfg) : ℕ := (c.n3 + 1) * (c.n3 + 1 - c.i1) * (c.n3 + 1 - c.i2) * c.l3_S
def vol5_C (c : Suite6Cfg) : ℕ := (c.n4 + 1) * (c.n4 + 1 - c.i1) * (c.n4 + 1 - c.i2) * c.l3_C * c.l4_C
def vol6_M (c : Suite6Cfg) (m2 : ℕ) : ℕ :=
  (c.m3 + 1) * (c.m3 + 1 - c.i1) * (c.m3 + 1 - c.i2) * c.l3_M m2 * c.l4_M m2 * c.l5_M m2

def W4_claw (c : Suite6Cfg) (e q0 : ℕ) : ℕ := (1000 * c.vol4_cl) / (1001 * (q0 * e ^ 3))
def W4_ax (c : Suite6Cfg) (e q0 : ℕ) : ℕ := (1000 * c.vol4_S) / (1001 * (q0 ^ 2 * e ^ 2))
def W4_aw (c : Suite6Cfg) (e q0 : ℕ) : ℕ := (1000 * c.vol4_S) / (1001 * (q0 * e ^ 3))
def W4_pl (c : Suite6Cfg) (e : ℕ) : ℕ := (1000 * c.vol4_S) / (1001 * e ^ 4)
def W5_ax (c : Suite6Cfg) (e q0 : ℕ) : ℕ := (1000 * c.vol5_C) / (1001 * (q0 ^ 2 * e ^ 3))
def W5_pl (c : Suite6Cfg) (e : ℕ) : ℕ := (1000 * c.vol5_C) / (1001 * e ^ 5)
def W6_mk (c : Suite6Cfg) (e q0 m2 : ℕ) : ℕ := (1000 * c.vol6_M m2) / (1001 * (q0 ^ 2 * e ^ 4))

def w4_claw_0 (c : Suite6Cfg) (e q0 : ℕ) : ℕ := c.W4_claw e q0 / c.p3_cl_0
def w4_claw_1 (c : Suite6Cfg) (e q0 : ℕ) : ℕ := c.W4_claw e q0 / c.p3_cl_1
def w4_ax_0 (c : Suite6Cfg) (e q0 : ℕ) : ℕ := c.W4_ax e q0 / c.p3_S_0
def w4_ax_1 (c : Suite6Cfg) (e q0 : ℕ) : ℕ := c.W4_ax e q0 / c.p3_S_1
def w4_aw_0 (c : Suite6Cfg) (e q0 : ℕ) : ℕ := c.W4_aw e q0 / c.p3_S_0
def w4_aw_1 (c : Suite6Cfg) (e q0 : ℕ) : ℕ := c.W4_aw e q0 / c.p3_S_1
def w4_pl_0 (c : Suite6Cfg) (e : ℕ) : ℕ := c.W4_pl e / c.p3_S_0
def w4_pl_1 (c : Suite6Cfg) (e : ℕ) : ℕ := c.W4_pl e / c.p3_S_1
def w5_ax_0 (c : Suite6Cfg) (e q0 : ℕ) : ℕ := c.W5_ax e q0 / c.p3_C_0
def w5_ax_1 (c : Suite6Cfg) (e q0 : ℕ) : ℕ := c.W5_ax e q0 / c.p3_C_1
def w5_pl_0 (c : Suite6Cfg) (e : ℕ) : ℕ := c.W5_pl e / c.p3_C_0
def w5_pl_1 (c : Suite6Cfg) (e : ℕ) : ℕ := c.W5_pl e / c.p3_C_1
def w6_mk_0 (c : Suite6Cfg) (e q0 m2 : ℕ) : ℕ := c.W6_mk e q0 m2 / c.p3_M_0
def w6_mk_1 (c : Suite6Cfg) (e q0 m2 : ℕ) : ℕ := c.W6_mk e q0 m2 / c.p3_M_1

def sPair (c : Suite6Cfg) (s3 s4 s5 : Slab6) : Fin 6 → Slab6 :=
  ![c.R0, c.R0, c.R0, s3, s4, s5]

def sSky4_0 (c : Suite6Cfg) : Fin 6 → Slab6 := c.sPair c.R0 slabRAY4 slabV1
def sSky4_1 (c : Suite6Cfg) (D2 w2 A2 B2 : ℕ) : Fin 6 → Slab6 := c.sPair (mkSlab D2 w2 A2 B2) slabRAY4 slabV1
def sSky5_0 (c : Suite6Cfg) (D2 w2 A2 B2 : ℕ) : Fin 6 → Slab6 := c.sPair c.R0 (c.M4 D2 w2 A2 B2) slabV1
def sSky5_1 (c : Suite6Cfg) (D2 w2 A2 B2 : ℕ) : Fin 6 → Slab6 := c.sPair (mkSlab D2 w2 A2 B2) (c.M4 D2 w2 A2 B2) slabV1
def sSp_0 (c : Suite6Cfg) : Fin 6 → Slab6 := c.sPair c.R0 slabRAY4 slabRAY4
def sSp_1 (c : Suite6Cfg) (D2 w2 A2 B2 : ℕ) : Fin 6 → Slab6 := c.sPair (mkSlab D2 w2 A2 B2) slabRAY4 slabRAY4
def sFl_0 (c : Suite6Cfg) : Fin 6 → Slab6 := c.sPair c.R0 slabRAY4 slabZ1
def sFl_1 (c : Suite6Cfg) (D2 w2 A2 B2 : ℕ) : Fin 6 → Slab6 := c.sPair (mkSlab D2 w2 A2 B2) slabRAY4 slabZ1
def sUG_0 (c : Suite6Cfg) : Fin 6 → Slab6 := c.sPair c.R0 slabZ1 slabGRAPH
def sUG_1 (c : Suite6Cfg) (D2 w2 A2 B2 : ℕ) : Fin 6 → Slab6 := c.sPair (mkSlab D2 w2 A2 B2) slabZ1 slabGRAPH
def sUV_0 (c : Suite6Cfg) : Fin 6 → Slab6 := c.sPair c.R0 slabZ1 slabV1
def sUV_1 (c : Suite6Cfg) (D2 w2 A2 B2 : ℕ) : Fin 6 → Slab6 := c.sPair (mkSlab D2 w2 A2 B2) slabZ1 slabV1
def sSh_0 (c : Suite6Cfg) (_D2 _w2 A2 B2 : ℕ) : Fin 6 → Slab6 :=
  c.sPair c.R0 (mkSlab c.bd0 c.bw0 (max c.a3 A2) (max c.b3 B2)) slabGRAPH
def sSh_1 (c : Suite6Cfg) (D2 w2 A2 B2 : ℕ) : Fin 6 → Slab6 :=
  c.sPair (mkSlab D2 w2 A2 B2) (mkSlab c.bd1 c.bw1 (max c.a3 A2) (max c.b3 B2)) slabGRAPH
def sCl_0 (c : Suite6Cfg) : Fin 6 → Slab6 := c.sPair c.R0 (mkSlab c.iso_p.D c.iso_p.W 1 0) slabV1
def sCl_1 (c : Suite6Cfg) (D2 w2 A2 B2 : ℕ) : Fin 6 → Slab6 :=
  c.sPair (mkSlab D2 w2 A2 B2) (mkSlab c.iso_p.D c.iso_p.W 1 0) slabV1
def sOne_0 (c : Suite6Cfg) : Fin 6 → Slab6 := c.sPair c.R0 slabUNIT slabUNIT
def sOne_1 (c : Suite6Cfg) (D2 w2 A2 B2 : ℕ) : Fin 6 → Slab6 := c.sPair (mkSlab D2 w2 A2 B2) slabUNIT slabUNIT
def sTh_0 (c : Suite6Cfg) (D2 w2 A2 B2 : ℕ) : Fin 6 → Slab6 := c.sPair c.R0 (c.M4 D2 w2 A2 B2) slabUNIT
def sTh_1 (c : Suite6Cfg) (D2 w2 A2 B2 : ℕ) : Fin 6 → Slab6 := c.sPair (mkSlab D2 w2 A2 B2) (c.M4 D2 w2 A2 B2) slabUNIT
def sMk_0 (c : Suite6Cfg) (D2 w2 A2 B2 : ℕ) : Fin 6 → Slab6 := c.sPair c.R0 (c.M4 D2 w2 A2 B2) (c.M4 D2 w2 A2 B2)
def sMk_1 (c : Suite6Cfg) (D2 w2 A2 B2 : ℕ) : Fin 6 → Slab6 := c.sPair (mkSlab D2 w2 A2 B2) (c.M4 D2 w2 A2 B2) (c.M4 D2 w2 A2 B2)

/-- Pure `ℕ` upper bound on the 12-term 2-branch `Suite_3 + SubT` tariff (`ceilDiv`-rounded). -/
def totalNat (c : Suite6Cfg) (D2 w2 A2 B2 e q0 m2 hi : ℕ) : ℕ :=
  let kp := c.iso_p.K hi
  let flC := 3 * (4 * (b7065 + hi) + 2) * c.df
  ceilDiv (i6ZTuple (c.sSh_0 D2 w2 A2 B2)).toNat (36 * c.eta5_0) +
  ceilDiv (i6ZTuple (c.sSh_1 D2 w2 A2 B2)).toNat (36 * c.eta5_1) +
  ceilDiv (kp * (i6ZTuple c.sCl_0).toNat) (36 * 10000 * c.w4_aw_0 e q0) +
  ceilDiv (kp * (i6ZTuple (c.sCl_1 D2 w2 A2 B2)).toNat) (36 * 10000 * c.w4_aw_1 e q0) +
  ceilDiv (flC * (i6ZTuple c.sFl_0).toNat) (36 * c.w4_aw_0 e q0) +
  ceilDiv (flC * (i6ZTuple (c.sFl_1 D2 w2 A2 B2)).toNat) (36 * c.w4_aw_1 e q0) +
  ceilDiv (i6ZTuple c.sOne_0).toNat (36 * c.w4_pl_0 e) +
  ceilDiv (i6ZTuple (c.sOne_1 D2 w2 A2 B2)).toNat (36 * c.w4_pl_1 e) +
  ceilDiv (i6ZTuple (c.sTh_0 D2 w2 A2 B2)).toNat (36 * c.w5_pl_0 e) +
  ceilDiv (i6ZTuple (c.sTh_1 D2 w2 A2 B2)).toNat (36 * c.w5_pl_1 e) +
  ceilDiv (i6ZTuple (c.sMk_0 D2 w2 A2 B2)).toNat (36 * c.w6_mk_0 e q0 m2) +
  ceilDiv (i6ZTuple (c.sMk_1 D2 w2 A2 B2)).toNat (36 * c.w6_mk_1 e q0 m2)

end Suite6Cfg

/-- Decidable soundness certificate for a general `(D2, w2, A2, B2, e, q0, m2, lo, hi, c)`
2-branch power-ray `Suite_3 + SubT` cutting tower (`q0 ≥ 1`). -/
def Sound6 (D2 w2 A2 B2 e q0 m2 lo hi : ℕ) (c : Suite6Cfg) : Prop :=
  (201 ≤ lo ∧ lo ≤ hi ∧ hi ≤ 3849 ∧ 0 < e ∧ 0 < q0 ∧ q0 ≤ e) ∧
  (3 ≤ c.d3 ∧ 3 ≤ c.w3 ∧ c.w3 ≤ c.d3 ∧ 1 ≤ c.a3 ∧ 1 ≤ c.b3 ∧ c.a3 < p7000) ∧
  (3 ≤ D2 ∧ 3 ≤ w2 ∧ w2 ≤ D2 ∧ 1 ≤ A2 ∧ 1 ≤ B2 ∧ A2 < p7000) ∧
  (c.i1 ≤ c.i2 ∧ c.i2 ≤ c.k3 ∧ c.k3 ≤ c.j_cl ∧ c.j_cl ≤ c.n3 ∧ c.n3 < c.n4 ∧ c.n4 < c.m3 ∧
   c.j1 ≤ c.n1 ∧ c.n1 < c.n1_C ∧ c.n1_C < m2) ∧
  (0 < c.p3_cl_0 ∧ 0 < c.p3_cl_1 ∧ 0 < c.p3_S_0 ∧ 0 < c.p3_S_1 ∧
   0 < c.p3_C_0 ∧ 0 < c.p3_C_1 ∧ 0 < c.p3_M_0 ∧ 0 < c.p3_M_1 ∧
   c.sum4_cl ≤ 425000 ∧ c.sum4_S ≤ 425000 ∧ c.sum5_C ≤ 425000 ∧ c.sum6_M m2 ≤ 350000) ∧
  (0 < c.w4_claw_0 e q0 ∧ 0 < c.w4_claw_1 e q0 ∧ 0 < c.w4_ax_0 e q0 ∧ 0 < c.w4_ax_1 e q0 ∧
   0 < c.w4_aw_0 e q0 ∧ 0 < c.w4_aw_1 e q0 ∧ 0 < c.w4_pl_0 e ∧ 0 < c.w4_pl_1 e ∧
   0 < c.w5_ax_0 e q0 ∧ 0 < c.w5_ax_1 e q0 ∧ 0 < c.w5_pl_0 e ∧ 0 < c.w5_pl_1 e ∧
   0 < c.w6_mk_0 e q0 m2 ∧ 0 < c.w6_mk_1 e q0 m2) ∧
  (i6ZTuple c.sSky4_0 * c.w4_claw_1 e q0 + i6ZTuple (c.sSky4_1 D2 w2 A2 B2) * c.w4_claw_0 e q0 <
     36 * c.w4_claw_0 e q0 * c.w4_claw_1 e q0 * p7000 ∧
   i6ZTuple (c.sSky5_0 D2 w2 A2 B2) * c.w5_ax_1 e q0 + i6ZTuple (c.sSky5_1 D2 w2 A2 B2) * c.w5_ax_0 e q0 <
     36 * c.w5_ax_0 e q0 * c.w5_ax_1 e q0 * p7000 ∧
   i6ZTuple c.sSp_0 * c.w4_aw_1 e q0 + i6ZTuple (c.sSp_1 D2 w2 A2 B2) * c.w4_aw_0 e q0 <
     36 * c.w4_aw_0 e q0 * c.w4_aw_1 e q0 * p7000 ∧
   i6ZTuple c.sSp_0 * c.w4_pl_1 e + i6ZTuple (c.sSp_1 D2 w2 A2 B2) * c.w4_pl_0 e <
     36 * c.w4_pl_0 e * c.w4_pl_1 e * p7000 * p7000 ∧
   i6ZTuple c.sFl_0 * c.w4_pl_1 e + i6ZTuple (c.sFl_1 D2 w2 A2 B2) * c.w4_pl_0 e <
     36 * c.w4_pl_0 e * c.w4_pl_1 e * p7000 ∧
   i6ZTuple c.sSky4_0 * c.w4_pl_1 e + i6ZTuple (c.sSky4_1 D2 w2 A2 B2) * c.w4_pl_0 e <
     36 * c.w4_pl_0 e * c.w4_pl_1 e * p7000) ∧
  (c.j_cl + e * c.marks0 ≤ c.n3 ∧ c.marks0 < p7000 ∧ 0 < c.s0 ∧
   c.j1 + e * c.marks1 ≤ c.n1 ∧ c.marks1 < p7000 ∧ 0 < c.s1 ∧
   c.s0 * c.d3 ≤ c.D_hs ∧ c.s0 * c.w3 ≤ c.w_hs ∧ c.s1 * D2 ≤ c.D_hs ∧ c.s1 * w2 ≤ c.w_hs ∧
   c.m_hs + 1 ≤ c.s0 * (c.marks0 + 1) ∧ c.m_hs + 1 ≤ c.s1 * (c.marks1 + 1) ∧
   Iso6OK c.D_hs c.w_hs c.m_hs hi c.iso_s ∧ Iso6OK c.D_hs c.w_hs c.m_hs hi c.iso_p ∧
   i6ZTuple c.sUG_0 * c.w4_ax_1 e q0 + i6ZTuple (c.sUG_1 D2 w2 A2 B2) * c.w4_ax_0 e q0 ≤
     36 * c.w4_ax_0 e q0 * c.w4_ax_1 e q0 * c.iso_s.n ∧
   i6ZTuple c.sUV_0 * c.w4_aw_1 e q0 + i6ZTuple (c.sUV_1 D2 w2 A2 B2) * c.w4_aw_0 e q0 ≤
     36 * c.w4_aw_0 e q0 * c.w4_aw_1 e q0 * c.iso_p.n) ∧
  (0 < c.eta5_0 ∧ c.eta5_0 ≤ c.w5_ax_0 e q0 ∧ 0 < c.eta5_1 ∧ c.eta5_1 ≤ c.w5_ax_1 e q0 ∧
   max c.d3 D2 ≤ c.bd0 ∧ max c.w3 w2 ≤ c.bw0 ∧ c.bw0 ≤ c.bd0 ∧
   max c.d3 D2 ≤ c.bd1 ∧ max c.w3 w2 ≤ c.bw1 ∧ c.bw1 ≤ c.bd1 ∧
   leCap5 (scaleCap5 (c.iso_s.K hi * c.eta5_0) c.iso_s.cap) (scaleCap5 (10000 * c.w4_ax_0 e q0) (box5 c.bd0 c.bw0)) ∧
   leCap5 (scaleCap5 (c.iso_s.K hi * c.eta5_1) c.iso_s.cap) (scaleCap5 (10000 * c.w4_ax_1 e q0) (box5 c.bd1 c.bw1)) ∧
   3 * ceilDiv c.eta5_0 (c.w4_ax_0 e q0) ≤ c.bw0 ∧ ceilDiv c.eta5_0 (c.w4_ax_0 e q0) ≤ max c.a3 A2 ∧
   3 * ceilDiv c.eta5_1 (c.w4_ax_1 e q0) ≤ c.bw1 ∧ ceilDiv c.eta5_1 (c.w4_ax_1 e q0) ≤ max c.a3 A2) ∧
  (1 ≤ c.df ∧ 3 * c.df < p7000 ∧
   (24 : ℤ) * (3 * c.df + 1) * (i6ZTuple c.sFl_0 * c.w4_aw_1 e q0 + i6ZTuple (c.sFl_1 D2 w2 A2 B2) * c.w4_aw_0 e q0) <
     ((c.df + 1) * (c.df + 2) * (c.df + 3) * (c.df + 4) : ℕ) * (36 * c.w4_aw_0 e q0 * c.w4_aw_1 e q0) ∧
   1 ≤ c.df_th ∧ 3 * c.df_th < p7000 ∧ 3 * (4 * (b7065 + hi) + 2) * c.df_th ≤ p7000 ∧
   (24 : ℤ) * (3 * c.df_th + 1) * (i6ZTuple (c.sTh_0 D2 w2 A2 B2) * c.w5_pl_1 e + i6ZTuple (c.sTh_1 D2 w2 A2 B2) * c.w5_pl_0 e) <
     ((c.df_th + 1) * (c.df_th + 2) * (c.df_th + 3) * (c.df_th + 4) : ℕ) * (36 * c.w5_pl_0 e * c.w5_pl_1 e * p7000))

instance (D2 w2 A2 B2 e q0 m2 lo hi : ℕ) (c : Suite6Cfg) :
    Decidable (Sound6 D2 w2 A2 B2 e q0 m2 lo hi c) := by
  unfold Sound6; infer_instance

lemma z_lt_div_sum {a c : ℤ} {b d N : ℕ} (hb : 0 < b) (hd : 0 < d)
    (h : a * (d : ℤ) + c * (b : ℤ) < 36 * (b : ℤ) * (d : ℤ) * (N : ℤ)) :
    (a : ℚ) / 36 / (b : ℚ) + (c : ℚ) / 36 / (d : ℚ) < (N : ℚ) := by
  have hb' : (0 : ℚ) < (b : ℚ) := by positivity
  have hd' : (0 : ℚ) < (d : ℚ) := by positivity
  have hq : (a : ℚ) * (d : ℚ) + (c : ℚ) * (b : ℚ) < 36 * (b : ℚ) * (d : ℚ) * (N : ℚ) := by exact_mod_cast h
  rw [div_div, div_div, div_add_div _ _ (by positivity) (by positivity), div_lt_iff₀ (by positivity)]
  nlinarith

lemma z_le_div_sum {a c : ℤ} {b d N : ℕ} (hb : 0 < b) (hd : 0 < d)
    (h : a * (d : ℤ) + c * (b : ℤ) ≤ 36 * (b : ℤ) * (d : ℤ) * (N : ℤ)) :
    (a : ℚ) / 36 / (b : ℚ) + (c : ℚ) / 36 / (d : ℚ) ≤ (N : ℚ) := by
  have hb' : (0 : ℚ) < (b : ℚ) := by positivity
  have hd' : (0 : ℚ) < (d : ℚ) := by positivity
  have hq : (a : ℚ) * (d : ℚ) + (c : ℚ) * (b : ℚ) ≤ 36 * (b : ℚ) * (d : ℚ) * (N : ℚ) := by exact_mod_cast h
  rw [div_div, div_div, div_add_div _ _ (by positivity) (by positivity), div_le_iff₀ (by positivity)]
  nlinarith

lemma joint_fiber_charge2 {α β : Type*} (Δ2 Δ1 : Finset K)
    (H2 : α → Prop) (inc2 : α → K → Prop) (H1 : β → Prop) (inc1 : β → K → Prop)
    (v0 v1 m0 m1 : α → ℚ) (u0 u1 n0 n1 : β → ℚ) (w4_0 w4_1 eta0 eta1 B0 B1 : ℚ)
    (hw0 : 0 < w4_0) (hw1 : 0 < w4_1) (he0 : 0 < eta0) (he1 : 0 < eta1)
    (hcov2 : ∀ γ ∈ Δ2, ∃ S, H2 S ∧ inc2 S γ)
    (hcov1 : ∀ γ ∈ Δ1, ∃ C, H1 C ∧ inc1 C γ)
    (hwt2 : ∀ S, H2 S → 1 ≤ v0 S / w4_0 + v1 S / w4_1)
    (hwt1 : ∀ C, H1 C → 1 ≤ u0 C / eta0 + u1 C / eta1)
    (hpt2 : ∀ S, H2 S → ∀ E : Finset K, E ⊆ Δ2 → (∀ γ ∈ E, inc2 S γ) →
      (E.card : ℚ) ≤ (w4_0 / eta0) * m0 S ∧ (E.card : ℚ) ≤ (w4_1 / eta1) * m1 S)
    (hpt1 : ∀ C, H1 C → ∀ E : Finset K, E ⊆ Δ1 → (∀ γ ∈ E, inc1 C γ) →
      (E.card : ℚ) ≤ n0 C ∧ (E.card : ℚ) ≤ n1 C)
    (hnn2 : ∀ S, H2 S → 0 ≤ v0 S ∧ 0 ≤ v1 S)
    (hnn1 : ∀ C, H1 C → 0 ≤ u0 C ∧ 0 ≤ u1 C)
    (hB0 : ∀ (T2 : Finset α) (T1 : Finset β), (∀ S ∈ T2, H2 S) → (∀ C ∈ T1, H1 C) →
      (∑ S ∈ T2, v0 S * m0 S) + (∑ C ∈ T1, u0 C * n0 C) ≤ B0)
    (hB1 : ∀ (T2 : Finset α) (T1 : Finset β), (∀ S ∈ T2, H2 S) → (∀ C ∈ T1, H1 C) →
      (∑ S ∈ T2, v1 S * m1 S) + (∑ C ∈ T1, u1 C * n1 C) ≤ B1) :
    (Δ2.card : ℚ) + (Δ1.card : ℚ) ≤ B0 / eta0 + B1 / eta1 := by
  choose Sof hSof using fun γ (hγ : γ ∈ Δ2) => hcov2 γ hγ
  choose Cof hCof using fun γ (hγ : γ ∈ Δ1) => hcov1 γ hγ
  let T2 : Finset α := Δ2.attach.image fun γ => Sof γ.1 γ.2
  let T1 : Finset β := Δ1.attach.image fun γ => Cof γ.1 γ.2
  have hHT2 : ∀ S ∈ T2, H2 S := fun S hS => by obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hS; exact (hSof γ.1 γ.2).1
  have hHT1 : ∀ C ∈ T1, H1 C := fun C hC => by obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hC; exact (hCof γ.1 γ.2).1
  have hc2 : (Δ2.card : ℚ) ≤ ∑ S ∈ T2, ((Δ2.filter fun γ => inc2 S γ).card : ℚ) := by
    have hsub : Δ2 ⊆ T2.biUnion fun S => Δ2.filter fun γ => inc2 S γ := fun γ hγ =>
      Finset.mem_biUnion.mpr ⟨Sof γ hγ, Finset.mem_image.mpr ⟨⟨γ, hγ⟩, Finset.mem_attach _ _, rfl⟩,
        Finset.mem_filter.mpr ⟨hγ, (hSof γ hγ).2⟩⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (by exact_mod_cast Finset.card_biUnion_le)
  have hc1 : (Δ1.card : ℚ) ≤ ∑ C ∈ T1, ((Δ1.filter fun γ => inc1 C γ).card : ℚ) := by
    have hsub : Δ1 ⊆ T1.biUnion fun C => Δ1.filter fun γ => inc1 C γ := fun γ hγ =>
      Finset.mem_biUnion.mpr ⟨Cof γ hγ, Finset.mem_image.mpr ⟨⟨γ, hγ⟩, Finset.mem_attach _ _, rfl⟩,
        Finset.mem_filter.mpr ⟨hγ, (hCof γ hγ).2⟩⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (by exact_mod_cast Finset.card_biUnion_le)
  have hs2 : ∑ S ∈ T2, ((Δ2.filter fun γ => inc2 S γ).card : ℚ) ≤
      (∑ S ∈ T2, v0 S * m0 S) / eta0 + (∑ S ∈ T2, v1 S * m1 S) / eta1 := by
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun S hS => ?_
    obtain ⟨hE0, hE1⟩ := hpt2 S (hHT2 S hS) _ (Finset.filter_subset _ _) (fun γ hγ => (Finset.mem_filter.mp hγ).2)
    have h1 := le_mul_of_one_le_left (Nat.cast_nonneg ((Δ2.filter fun γ => inc2 S γ).card)) (hwt2 S (hHT2 S hS))
    rw [add_mul] at h1
    refine h1.trans (add_le_add ?_ ?_)
    · have hmul := mul_le_mul_of_nonneg_left hE0 (div_nonneg (hnn2 S (hHT2 S hS)).1 hw0.le)
      refine hmul.trans_eq ?_; field_simp [hw0.ne', he0.ne']
    · have hmul := mul_le_mul_of_nonneg_left hE1 (div_nonneg (hnn2 S (hHT2 S hS)).2 hw1.le)
      refine hmul.trans_eq ?_; field_simp [hw1.ne', he1.ne']
  have hs1 : ∑ C ∈ T1, ((Δ1.filter fun γ => inc1 C γ).card : ℚ) ≤
      (∑ C ∈ T1, u0 C * n0 C) / eta0 + (∑ C ∈ T1, u1 C * n1 C) / eta1 := by
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun C hC => ?_
    obtain ⟨hE0, hE1⟩ := hpt1 C (hHT1 C hC) _ (Finset.filter_subset _ _) (fun γ hγ => (Finset.mem_filter.mp hγ).2)
    have h1 := le_mul_of_one_le_left (Nat.cast_nonneg ((Δ1.filter fun γ => inc1 C γ).card)) (hwt1 C (hHT1 C hC))
    rw [add_mul] at h1
    refine h1.trans (add_le_add ?_ ?_)
    · rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE0 (hnn1 C (hHT1 C hC)).1) he0.le
    · rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE1 (hnn1 C (hHT1 C hC)).2) he1.le
  calc (Δ2.card : ℚ) + (Δ1.card : ℚ)
      ≤ ((∑ S ∈ T2, v0 S * m0 S) / eta0 + (∑ S ∈ T2, v1 S * m1 S) / eta1) +
        ((∑ C ∈ T1, u0 C * n0 C) / eta0 + (∑ C ∈ T1, u1 C * n1 C) / eta1) := add_le_add (hc2.trans hs2) (hc1.trans hs1)
    _ = ((∑ S ∈ T2, v0 S * m0 S) + (∑ C ∈ T1, u0 C * n0 C)) / eta0 +
        ((∑ S ∈ T2, v1 S * m1 S) + (∑ C ∈ T1, u1 C * n1 C)) / eta1 := by ring
    _ ≤ B0 / eta0 + B1 / eta1 := add_le_add (div_le_div_of_nonneg_right (hB0 T2 T1 hHT2 hHT1) he0.le)
        (div_le_div_of_nonneg_right (hB1 T2 T1 hHT2 hHT1) he1.le)


end Suite6CountSec

end SuiteTower6

end
end Koala7065.QuadRouteSuite

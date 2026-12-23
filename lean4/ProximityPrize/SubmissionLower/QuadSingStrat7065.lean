import ProximityPrize.SubmissionLower.QuadStage1Elim7065
import ProximityPrize.SubmissionLower.QuadPoolTower7065
import ProximityPrize.SubmissionLower.GraphSurface2InA4_7065

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 24000
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false

/-!
# Order-3 `Sing_m(V(R))` & Multi-Factor `mu(gamma)` Stratification (`QuadSingStrat7065.lean`)

Zero-`modR-along3` static-factor stratification engine connecting `QuadStage1Elim7065`,
`QuadPoolTower7065`, and `GraphSurface2InA4_7065`:

1. **Section 1 (Bridge & Rational `(e, q0)` Low-Multiplicity Leibniz Elimination):**
   - Exact equivalence `noStaticFactor6_iff_stage1` between `QuadPoolField.NoStaticFactor6`
     (in `Poly5s`) and `QuadStage1Elim.NoStaticFactor6` (in `Poly4_0`).
   - Rational `(e, q0)` dense submodule `dense6QSubmodule` and `leibniz_elim_low_mult_Q`
     eliminating every static irreducible factor `R ∣ Q₀` of multiplicity `≤ a_cut` with
     one-time `a_cut * e` loss and zero new static factors.
2. **Section 2 (Rational `(e, q0)` `r_cut` Stripping & Additive Multi-Factor `mu(gamma)` Stratification):**
   - `window6Q_strip_static_rcut`: lifts `QuadPoolTower7065.window6_strip_static_rcut` to
     arbitrary rational weights `0 < q0 ≤ e`.
   - `spatialVanish5`: spatial Taylor vanishing order `level5 (pointKer5 (staticJetPoint5 M F γ)) R r`.
   - `spatialVanish5_mul_add`, `spatialVanish5_pow_mul`, `spatialVanish5_prod_sum`: additive
     `lexCode6` Leibniz lower bound (zero directional vector `D_v` needed!).
   - `stratify_mu_window6Q`: partitions `Γ = Γ_sing ∪ Γ_mov` so `Q_mov` keeps full `Window6`
     in `dense6Q` at order `m - (M_cut * ∑ a_j) * e`, while every `γ ∈ Γ_sing` lies in
     `Sing_{M_cut + 1}(V(R_j))` for some irreducible static factor `R_j ∣ S_Q`.
3. **Section 3 (Split Multiplicity-Weighted `Sing_{M+1}(V(R))` Bound):**
   - `affineDegree_le_mixedDeg5_unit`: bounds `MvPolynomial.affineDegree A ≤ mixedDeg5 cs_u A {2, 3}`
     for every `dim = 2` prime `A : Ideal Poly5s` with `G5 ∈ A`.
   - `card_sing_level_le`: for any irreducible `R` with `1 ≤ R.degreeOf 3`, splits minimal primes
     of `staticCI5 R (pderiv 3 R)` into `Hi` (`level5 A R (M + 1)`, bounded via
     `lengthAt5_ge_mul_of_level` and `graph_surface2_in_A4_split_weighted` with zero
     `MV4 P Q unitCap5 unitCap5` inflation) and `Lo` (`¬ level5 A R (M + 1)`, cut by the missing
     order-`≤ M` derivative via `static_curve_count_A4`), proving
     `(Γ_sing.card : ℚ) ≤ total5Bad P Q k + (4 * k + 2) * MV4 P Q P P + total5GoodWeighted P Q k / ((M + 1) * M)`.
   - `card_sing2_degW_zero_le`: companion bound for `R.degreeOf 3 = 0` (`Sing_2(V(R))` has
     dimension `≤ 1` in `A^3(Y, Z, E)` -> `(4 * k + 2) * MV4 P P unitCap5 unitCap5`, `< 1 T`).
-/

namespace Koala7065.QuadSingStrat

noncomputable section

open Polynomial MvPolynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open Koala7000.IsolatedJet22J (p7000 BaseField)
open Koala7000.StaticDiff (n7000 b7000 natCast_ne_zero_baseField factorial_ne_zero_baseField)
open Koala7000.StaticSurface (affineDegree_le_linear_cut_of_nzd exists_t2_nzd_Lt)
open Koala7065.QuadJetBase (Poly4_0 Poly5s Poly6 Jets6 Cap5 Class5 Support5Cap Support5BJ
  Support5Cap_subset_BJ HasCap5 HasCap5BJ hasCap5_mono hasCap5_pderiv Chamber5 chamber5_add
  chamber5_unit chamber5_scale unitCap5 unitClass5 UClass5 zeroCap5 addCap5 scaleCap5 scaleClass5
  leCap5 rawCap5 emb45 polyJetPoint5 staticJetPoint5 pack6 pack6_C pack6_X
  isZFree5_of_hasCap5 IsZFree5 isZFree5_mul isZFree5_C poly5EquivPolyZ)
open Koala7065.Bezout5Cap (Size6 DimLE5 dimLE5_iff_hilbert_le dimLE5_after_section
  dimLE5_of_le CoversCoords5 mixedDeg5 mixedDeg5_nonneg mixedDeg5_empty_eq_finrank
  mixedDeg5_curve_eq_curveDeg5_at mixedDeg5_scale_slot curveDeg5 pointKer5
  LengthAt5 weight5 weight5_eq one_le_lengthAt5 properCut5_poly5_BJ divisorBound5_poly5_BJ
  cycleComparison5_poly5 MV4 MV4_nonneg I5)
open Koala7065.QuadColumns (Window6 dense6 mark6 mark6_isPrime liftIdeal6
  mem_pack6 mix6 dmix6 stepWt6 wordWt6 iterateD6 iterateD6_append head4)
open Koala7065.QuadPoolField (NoStaticFactor6 size6_mono liftIdeal6_isPrime subCap5 subCap5_le
  exists_static_moving_factor6 static_moving_factor6_subCap5 mix6_size6 mix6_mul_C_static
  pderiv_z_pack6_C_static pderiv_v_pack6_C mem_mark6_C_static_iff isUnit_poly5s_iff)
open Koala7065.QuadPoolTower (stepWt6Q wordWt6Q wordWt6Q_append dense6Q dense6Q_zero dense6Q_add
  dense6Q_smul dense6Q_mono_m dense6Q_mono_cap deriv6 deriv6_zero deriv6_zero_poly deriv6_add_poly
  deriv6_smul_poly pderiv_deriv6 iterateD6_eq_deriv6 exists_word_of_exp6 subBox6 mem_subBox6
  deriv6_mul wordExp6 expWt6 expWt6_zero expWt6_add expWt6_single lexCode6 lexCode6_tail_lt
  lexCode6_add_lt_of_lt lexCode6_inj)
open Koala7065.QuadStage1Elim (embStatic6 embStatic6_apply embStatic6_injective embStatic6_dvd_of_dvd
  mulZ6 windowSubmodule6 pderivSpatial6 pack6_pderivSpatial6 pack6_pderivSpatial6_iter
  size6_pderivSpatial6_iter not_dvd_pderivSpatial6_iter_of_pow static_escape_of_z_closed
  zvCoeff6 zvCoeff6_zero zvCoeff6_ext embStatic6_dvd_iff totalDegree_mul_poly4_0
  totalDegree_pos_of_irreducible_poly4_0 poly5EquivPolyZ_symm_C poly5EquivPolyZ_symm_X)
open Koala7065.GraphSurface2InA4 (G5 staticCI5 staticCI5_dim_and_mixedDeg static_curve_count_A4
  one_le_B_and_three_le_J_of_degW_pos TrueWeightLT5 embedL5 level5 lengthAt5_ge_mul_of_level
  total5Bad total5GoodWeighted graph_surface2_in_A4_split_weighted Box5 box5_of_hasCap5BJ
  exists_emb45_of_isZFree5 natDegree_cut_le_pred_of_not_mem_minimalPrimes5
  IsFree5 isFree5_X_of_ne isFree5_C)
open scoped Polynomial BigOperators Classical

noncomputable local instance : Field BaseField := inferInstance
noncomputable local instance : CommRing Poly5s := inferInstance

/-! ### Section 1: Static-Factor Equivalence & Rational `(e, q0)` Low-Multiplicity Leibniz Elimination -/

section BridgeAndLeibnizQ

lemma isZFree5_emb45 (R : Poly4_0) : IsZFree5 (emb45 R) := by
  intro m hm
  unfold emb45 at hm
  rw [MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 4), Finset.mem_image] at hm
  obtain ⟨u, _, rfl⟩ := hm
  change Finsupp.mapDomain Fin.castSucc u (Fin.last 4) = 0
  rw [Finsupp.mapDomain_of_notMem_range]
  rintro ⟨j, hj⟩; exact Fin.castSucc_ne_last j hj

lemma isUnit_emb45_iff {R : Poly4_0} : IsUnit (emb45 R) ↔ IsUnit R := by
  constructor
  · intro hu
    have h1 := isUnit_poly5s_iff.mp hu
    have hR0 : R ≠ 0 := fun h0 => h1.1 (by rw [h0, map_zero])
    have hdeg0 : R.totalDegree = 0 := by
      have hren : (emb45 R).totalDegree = R.totalDegree := by
        unfold emb45 MvPolynomial.totalDegree
        rw [MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 4), Finset.sup_image]
        refine Finset.sup_congr rfl fun m _ => ?_
        change (Finsupp.mapDomain Fin.castSucc m).sum (fun _ e => e) = m.sum (fun _ e => e)
        exact Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)
      omega
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
    have hc0 : R.coeff 0 ≠ 0 := fun h => hR0 (hC.trans (by rw [h, map_zero]))
    rw [hC]; exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C
  · exact fun hu => hu.map emb45

/-- Exact equivalence between `QuadPoolField.NoStaticFactor6` (over `Poly5s`) and
`QuadStage1Elim.NoStaticFactor6` (over `Poly4_0`). -/
theorem noStaticFactor6_iff_stage1 (Q : Poly6) :
    NoStaticFactor6 Q ↔ QuadStage1Elim.NoStaticFactor6 Q := by
  constructor
  · intro h R hR hdvd
    have hu : IsUnit (emb45 R) := h (emb45 R) (isZFree5_emb45 R) (by simpa [embStatic6_apply] using hdvd)
    exact hR.not_isUnit (isUnit_emb45_iff.mp hu)
  · intro h R hRz hdvd
    obtain ⟨R4, rfl⟩ := exists_emb45_of_isZFree5 hRz
    by_contra hnu
    have hR4_nu : ¬ IsUnit R4 := mt isUnit_emb45_iff.mpr hnu
    have hR4_ne : R4 ≠ 0 := by
      intro h0; subst h0
      rw [map_zero, map_zero, zero_dvd_iff] at hdvd
      have hX_irr : Irreducible (MvPolynomial.X (0 : Fin 4) : Poly4_0) :=
        MvPolynomial.prime_X.irreducible
      exact h _ hX_irr (by rw [hdvd]; exact dvd_zero _)
    obtain ⟨P, hPirr, hPdvd⟩ := WfDvdMonoid.exists_irreducible_factor hR4_nu hR4_ne
    exact h P hPirr ((embStatic6_dvd_of_dvd hPdvd).trans (by simpa [embStatic6_apply] using hdvd))

/-- `BaseField`-submodule view of `dense6Q M F A C b e q0 m`. -/
def dense6QSubmodule {h A_fam : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A_fam M Γ) (A : Finset K) (C : Class5) (b e q0 m : ℕ) :
    Submodule BaseField Poly6 where
  carrier := dense6Q M F A C b e q0 m
  zero_mem' := dense6Q_zero M F A C b e q0 m
  add_mem' := fun ha hb => dense6Q_add ha hb
  smul_mem' := fun c P ha => by
    have hsm : c • P = Polynomial.C (MvPolynomial.C c) * P := by
      ext j; rw [Polynomial.coeff_smul, Polynomial.coeff_C_mul, MvPolynomial.smul_eq_C_mul]
    rw [hsm]; exact dense6Q_smul c ha

lemma mulZ6_mem_dense6Q {h A_fam : ℕ} {u del} {M : P1.ModelAt h u del} {Γ : Finset K}
    {F : P1.FamilyAt A_fam M Γ} {A : Finset K} {cap : Cap5} {A₀ b e q0 m : ℕ} {Q : Poly6}
    (hQ : Q ∈ dense6Q M F A (cap, A₀) b e q0 m) :
    mulZ6 Q ∈ dense6Q M F A (cap, A₀ + 1) b e q0 m := by
  have hsz : Size6 (mulZ6 Q) (cap, A₀ + 1) b := by
    refine ⟨?_, fun j m hm => ?_⟩
    · have : (mulZ6 Q).natDegree ≤ Q.natDegree := by
        unfold mulZ6
        exact (Polynomial.natDegree_C_mul_le _ _).trans le_rfl
      exact this.trans hQ.1.1
    · unfold mulZ6 at hm
      rw [Polynomial.coeff_C_mul] at hm
      have hm' : m ∈ (MvPolynomial.monomial (Finsupp.single (4 : Fin 5) 1) (1 : BaseField) * Q.coeff j).support := by
        simpa [MvPolynomial.X] using hm
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm')
      have hu_eq : u = Finsupp.single (4 : Fin 5) 1 := by
        have := MvPolynomial.support_monomial_subset hu
        exact Finset.mem_singleton.mp this
      subst hu_eq
      have hv5 := hQ.1.2 j v hv
      simp only [Support5Cap, Set.mem_ofPred_eq, Finsupp.add_apply, Finsupp.single_apply,
        Fin.reduceEq, ite_false, ite_true] at hv5 ⊢
      exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  refine ⟨hsz, fun γ hγ w hw => ?_⟩
  have hpack : pack6 BaseField (mulZ6 Q) = MvPolynomial.X (4 : Fin 6) * pack6 BaseField Q := by
    unfold mulZ6; rw [map_mul, pack6_C, MvPolynomial.rename_X]; rfl
  rw [hpack]
  have hmul : ∀ (v : List (Fin 6)) (f g : Jets6),
      (∀ u : List (Fin 6), wordWt6Q e q0 u ≤ wordWt6Q e q0 v → iterateD6 u g ∈ liftIdeal6 (mark6 M F γ)) →
      iterateD6 v (f * g) ∈ liftIdeal6 (mark6 M F γ) := by
    intro v
    induction v using List.reverseRecOn with
    | nil =>
      intro f g hg; simp only [iterateD6]
      exact Ideal.mul_mem_left _ f (hg [] (by simp [wordWt6Q]))
    | append_singleton v t ih =>
      intro f g hg
      rw [iterateD6_append, iterateD6, iterateD6, MvPolynomial.pderiv_mul, QuadStage1Elim.iterateD6_add]
      refine Ideal.add_mem _ ?_ ?_
      · exact ih (MvPolynomial.pderiv t f) g fun u hu =>
          hg u (hu.trans (by rw [wordWt6Q_append]; omega))
      · exact ih f (MvPolynomial.pderiv t g) fun u hu => by
          have hmem := hg (u ++ [t]) (by rw [wordWt6Q_append, wordWt6Q_append]; omega)
          rwa [iterateD6_append, iterateD6, iterateD6] at hmem
  exact hmul w (MvPolynomial.X 4) (pack6 BaseField Q) fun u hu => hQ.2 γ hγ u (hu.trans hw)

lemma mulZ6_mem_windowSubmodule6Q {h A_fam : ℕ} {u del} {M : P1.ModelAt h u del} {Γ : Finset K}
    {F : P1.FamilyAt A_fam M Γ} {A : Finset K} {cap : Cap5} {A₀ b e q0 m g₀ g₁ : ℕ} {Q : Poly6}
    (hQ : Q ∈ windowSubmodule6 (dense6QSubmodule M F A (cap, A₀) b e q0 m) g₀ g₁) :
    mulZ6 Q ∈ windowSubmodule6 (dense6QSubmodule M F A (cap, A₀ + 1) b e q0 m) g₀ g₁ := by
  intro i hi j hj
  obtain ⟨r₁, hr₁, hreq₁⟩ := hQ i hi j hj
  by_cases hi0 : i = 0
  · subst hi0
    refine ⟨mulZ6 r₁, mulZ6_mem_dense6Q hr₁, ?_⟩
    have hpack : pack6 BaseField (mulZ6 Q) = MvPolynomial.X (4 : Fin 6) * pack6 BaseField Q := by
      unfold mulZ6; rw [map_mul, pack6_C, MvPolynomial.rename_X]; rfl
    have hpackr : pack6 BaseField (mulZ6 r₁) = MvPolynomial.X (4 : Fin 6) * pack6 BaseField r₁ := by
      unfold mulZ6; rw [map_mul, pack6_C, MvPolynomial.rename_X]; rfl
    rw [hpackr, hpack, hreq₁, QuadStage1Elim.mix6_mul_X4]; simp
  · have hi1 : i - 1 ≤ g₀ := by omega
    obtain ⟨r₂, hr₂, hreq₂⟩ := hQ (i - 1) hi1 j hj
    refine ⟨mulZ6 r₁ + (i : BaseField) • r₂,
      (dense6QSubmodule M F A (cap, A₀ + 1) b e q0 m).add_mem (mulZ6_mem_dense6Q hr₁)
        ((dense6QSubmodule M F A (cap, A₀ + 1) b e q0 m).smul_mem (i : BaseField)
          (dense6Q_mono_cap (C1 := (cap, A₀)) (C2 := (cap, A₀ + 1))
            ⟨⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, Nat.le_succ A₀⟩ le_rfl hr₂)), ?_⟩
    have hpack : pack6 BaseField (mulZ6 Q) = MvPolynomial.X (4 : Fin 6) * pack6 BaseField Q := by
      unfold mulZ6; rw [map_mul, pack6_C, MvPolynomial.rename_X]; rfl
    have hpackr : pack6 BaseField (mulZ6 r₁) = MvPolynomial.X (4 : Fin 6) * pack6 BaseField r₁ := by
      unfold mulZ6; rw [map_mul, pack6_C, MvPolynomial.rename_X]; rfl
    rw [map_add, map_smul, hpackr, hpack, hreq₁, hreq₂, QuadStage1Elim.mix6_mul_X4,
      ite_eq_right hi0]

lemma dense6Q_pderivSpatial6_iter {h A_fam : ℕ} {u del} {M : P1.ModelAt h u del} {Γ : Finset K}
    {F : P1.FamilyAt A_fam M Γ} {A : Finset K} {C : Class5} {b e q0 m : ℕ} {Q : Poly6}
    (t : Fin 4) (a : ℕ) (hae : a * e ≤ m) (hQ : Q ∈ dense6Q M F A C b e q0 m) :
    (pderivSpatial6 t)^[a] Q ∈ dense6Q M F A C b e q0 (m - a * e) := by
  refine ⟨size6_pderivSpatial6_iter a hQ.1, fun γ hγ w hw => ?_⟩
  rw [pack6_pderivSpatial6_iter, ← iterateD6_append]
  have hrep : wordWt6Q e q0 (List.replicate a (head4 t)) = a * e := by
    unfold wordWt6Q
    rw [List.map_replicate, List.sum_replicate, smul_eq_mul]
    have hlt : (head4 t).val < 4 := t.2
    simp [stepWt6Q, hlt]
  exact hQ.2 γ hγ (w ++ List.replicate a (head4 t)) (by rw [wordWt6Q_append, hrep]; omega)

lemma windowSubmodule6_pderivSpatial6_iter_Q {h A_fam : ℕ} {u del} {M : P1.ModelAt h u del}
    {Γ : Finset K} {F : P1.FamilyAt A_fam M Γ} {A : Finset K} {C : Class5} {b e q0 m g₀ g₁ : ℕ}
    {Q : Poly6} (t : Fin 4) (a : ℕ) (hae : a * e ≤ m)
    (hQ : Q ∈ windowSubmodule6 (dense6QSubmodule M F A C b e q0 m) g₀ g₁) :
    (pderivSpatial6 t)^[a] Q ∈
      windowSubmodule6 (dense6QSubmodule M F A C b e q0 (m - a * e)) g₀ g₁ := by
  intro i hi j hj
  obtain ⟨r, hr, hreq⟩ := hQ i hi j hj
  refine ⟨(pderivSpatial6 t)^[a] r, dense6Q_pderivSpatial6_iter t a hae hr, ?_⟩
  have hcomm : ∀ k (f : Jets6),
      iterateD6 (List.replicate k (head4 t)) (mix6 i j f) =
        mix6 i j (iterateD6 (List.replicate k (head4 t)) f) := by
    intro k; induction k with
    | zero => intro f; rfl
    | succ k ih =>
      intro f; rw [List.replicate_succ, iterateD6, iterateD6, ih, dmix6]
  rw [pack6_pderivSpatial6_iter, pack6_pderivSpatial6_iter, hreq, hcomm]

/-- **Rational `(e, q0)` Zero-Cumulative-Loss Low-Multiplicity Static Elimination (`leibniz_elim_low_mult_Q`):**
Eliminates EVERY irreducible static factor `R ∣ Q₀` of multiplicity `≤ a_cut` inside
`windowSubmodule6 (dense6QSubmodule M F A (cap, A₀ + 1) b e q0 (m - a_cut * e)) g₀ g₁`
losing `a_cut * e` only ONCE and introducing ZERO new static factors! -/
theorem leibniz_elim_low_mult_Q {h A_fam : ℕ} {u del} {M : P1.ModelAt h u del} {Γ : Finset K}
    {F : P1.FamilyAt A_fam M Γ} {A : Finset K} {cap : Cap5} {A₀ b e q0 m g₀ g₁ a_cut : ℕ}
    {Q₀ : Poly6} (hQ₀ne : Q₀ ≠ 0)
    (hQ₀ : Q₀ ∈ windowSubmodule6 (dense6QSubmodule M F A (cap, A₀) b e q0 m) g₀ g₁)
    (hB_lt : cap.1 < p7000) (ha_lt : a_cut < p7000) (hm : a_cut * e ≤ m) :
    ∃ Q' ∈ windowSubmodule6 (dense6QSubmodule M F A (cap, A₀ + 1) b e q0 (m - a_cut * e)) g₀ g₁,
      ∃ G : Poly4_0, ∃ M_mov : Poly6,
        Q' ≠ 0 ∧ G ≠ 0 ∧ NoStaticFactor6 M_mov ∧ Q' = embStatic6 G * M_mov ∧
        (∀ R : Poly4_0, Irreducible R → R ∣ G → embStatic6 R ^ (a_cut + 1) ∣ Q₀) := by
  let U_lo := windowSubmodule6 (dense6QSubmodule M F A (cap, A₀) b e q0 (m - a_cut * e)) g₀ g₁
  let U_hi := windowSubmodule6 (dense6QSubmodule M F A (cap, A₀ + 1) b e q0 (m - a_cut * e)) g₀ g₁
  have hlift : ∀ P ∈ U_lo, P ∈ U_hi := fun P hP i hi j hj => by
    obtain ⟨r, hr, hreq⟩ := hP i hi j hj
    exact ⟨r, dense6Q_mono_cap (C1 := (cap, A₀)) (C2 := (cap, A₀ + 1))
      ⟨⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, Nat.le_succ A₀⟩ le_rfl hr, hreq⟩
  have hQ₀_lo : Q₀ ∈ U_lo := fun i hi j hj => by
    obtain ⟨r, hr, hreq⟩ := hQ₀ i hi j hj
    exact ⟨r, dense6Q_mono_m (Nat.sub_le m _) hr, hreq⟩
  have hQ₀_size : Size6 Q₀ (cap, A₀) b := by
    obtain ⟨r, hr, hreq⟩ := hQ₀ 0 (Nat.zero_le _) 0 (Nat.zero_le _)
    have : r = Q₀ := (pack6 BaseField).injective (by simpa [mix6] using hreq)
    exact this ▸ hr.1
  let Esc : Poly4_0 → Prop := fun R => ¬ (embStatic6 R ^ (a_cut + 1) ∣ Q₀)
  have hstep : ∀ R : Poly4_0, Irreducible R → Esc R → embStatic6 R ∣ Q₀ →
      ∃ Q_esc ∈ U_hi, mulZ6 Q_esc ∈ U_hi ∧ ¬ (embStatic6 R ∣ Q_esc) := by
    intro R hR hEsc hRdvd
    have hmult : ∃ a ≤ a_cut, ∃ H : Poly6, Q₀ = embStatic6 R ^ a * H ∧ ¬ (embStatic6 R ∣ H) := by
      have hex : ∃ k ≤ a_cut, ¬ (embStatic6 R ^ (k + 1) ∣ Q₀) := ⟨a_cut, le_rfl, hEsc⟩
      let k := Nat.find hex
      have hk_spec : k ≤ a_cut ∧ ¬ (embStatic6 R ^ (k + 1) ∣ Q₀) := Nat.find_spec hex
      have hk_dvd : embStatic6 R ^ k ∣ Q₀ := by
        cases hkeq : k with
        | zero => simp
        | succ k' =>
          by_contra hnot
          exact (Nat.find_min hex (by omega)) ⟨by omega, hnot⟩
      obtain ⟨H, hH⟩ := hk_dvd
      refine ⟨k, hk_spec.1, H, hH, fun ⟨H', hH'⟩ => hk_spec.2 ⟨H', ?_⟩⟩
      rw [hH, hH', pow_succ]; ring
    obtain ⟨a, ha_le, H, hH_eq, hRH⟩ := hmult
    have hRpos := totalDegree_pos_of_irreducible_poly4_0 hR
    have ht_ex : ∃ t : Fin 4, 1 ≤ R.degreeOf t := by
      by_contra h0; push Not at h0
      have hdeg0 : R.totalDegree = 0 := by
        change R.support.sup (fun u : Fin 4 →₀ ℕ => u.sum fun _ e => e) = 0
        apply Nat.eq_zero_of_le_zero
        refine Finset.sup_le fun u hu => ?_
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four]
        have hu_le (j : Fin 4) : u j = 0 := by
          have hj := h0 j
          have hle : u j ≤ R.degreeOf j := by
            rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun v : Fin 4 →₀ ℕ => v j) hu
          omega
        simp [hu_le]
      omega
    obtain ⟨t, ht1⟩ := ht_ex
    have ht2 : R.degreeOf t < p7000 := by
      have hR_le_cap : R.totalDegree ≤ cap.1 := by
        obtain ⟨Q1, hQ1eq⟩ := hRdvd
        have hQ1ne : Q1 ≠ 0 := fun h0 => hQ₀ne (by rw [hQ1eq, h0, mul_zero])
        have hszS := (static_moving_factor6_subCap5 hQ₀ne hQ₀_size (isZFree5_emb45 R)
          (fun h0 => hR.ne_zero (MvPolynomial.rename_injective _ (Fin.castSucc_injective 4) (h0.trans (map_zero emb45).symm)))
          (by simpa [embStatic6_apply] using hQ1eq)).2.2.2
        have htd : R.totalDegree ≤ (rawCap5 (emb45 R)).1 := by
          change R.support.sup (fun u : Fin 4 →₀ ℕ => u.sum fun _ e => e) ≤ (rawCap5 (emb45 R)).1
          refine Finset.sup_le fun u hu => ?_
          have hmem : Finsupp.mapDomain Fin.castSucc u ∈ (emb45 R).support := by
            unfold emb45
            rw [MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 4)]
            exact Finset.mem_image_of_mem _ hu
          have hle := Finset.le_sup (f := fun m : Fin 5 →₀ ℕ => m 0 + m 1 + m 2 + m 3) hmem
          have hvals : ∀ i : Fin 4, Finsupp.mapDomain Fin.castSucc u i.castSucc = u i := fun i =>
            Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 4) u i
          have h0 : Finsupp.mapDomain Fin.castSucc u (0 : Fin 5) = u 0 := hvals 0
          have h1 : Finsupp.mapDomain Fin.castSucc u (1 : Fin 5) = u 1 := hvals 1
          have h2 : Finsupp.mapDomain Fin.castSucc u (2 : Fin 5) = u 2 := hvals 2
          have h3 : Finsupp.mapDomain Fin.castSucc u (3 : Fin 5) = u 3 := hvals 3
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four]
          change u 0 + u 1 + u 2 + u 3 ≤ (rawCap5 (emb45 R)).1
          exact (by change _ ≤ _ at hle; rw [h0, h1, h2, h3] at hle; exact hle)
        exact htd.trans hszS.1
      have hdeg_le : R.degreeOf t ≤ R.totalDegree := by
        rw [MvPolynomial.degreeOf_eq_sup]
        refine Finset.sup_le fun d hd => ?_
        have h1 : d t ≤ d.sum (fun _ e => e) := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
          exact Finset.single_le_sum (f := fun j : Fin 4 => d j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
        exact h1.trans (Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u.sum fun _ e => e) hd)
      omega
    have hQesc_lo : (pderivSpatial6 t)^[a] Q₀ ∈ U_lo := by
      have hae : a * e ≤ m := (Nat.mul_le_mul_right e ha_le).trans hm
      have hmem := windowSubmodule6_pderivSpatial6_iter_Q t a hae hQ₀
      intro i hi j hj
      obtain ⟨r, hr, hreq⟩ := hmem i hi j hj
      exact ⟨r, dense6Q_mono_m (Nat.sub_le_sub_left (Nat.mul_le_mul_right e ha_le) m) hr, hreq⟩
    exact ⟨(pderivSpatial6 t)^[a] Q₀, hlift _ hQesc_lo, mulZ6_mem_windowSubmodule6Q hQesc_lo,
      not_dvd_pderivSpatial6_iter_of_pow hR ht1 ht2 (by omega) hH_eq hRH⟩
  obtain ⟨Q', hQ'U, G, M_mov, hQ'ne, hGne, hMns, hQ'eq, _, hNoEsc⟩ :=
    static_escape_of_z_closed (Esc := Esc) (hlift _ hQ₀_lo) hQ₀ne hstep
  refine ⟨Q', hQ'U, G, M_mov, hQ'ne, hGne, (noStaticFactor6_iff_stage1 M_mov).mpr hMns, hQ'eq,
    fun R hR hRG => ?_⟩
  by_contra hnot
  exact hNoEsc R hR hnot (by rw [hQ'eq]; exact dvd_mul_of_dvd_left (embStatic6_dvd_of_dvd hRG) _)

end BridgeAndLeibnizQ

/-! ### Section 2: Rational `(e, q0)` `r_cut` Static Stripping & Multi-Factor `mu(gamma)` Stratification -/

section StratifyMu

lemma expWt6_wordExp6Q (e q0 : ℕ) (w : List (Fin 6)) :
    expWt6 e q0 (wordExp6 w) = wordWt6Q e q0 w := by
  induction w with
  | nil => simp [wordExp6, wordWt6Q, expWt6]
  | cons t w ih =>
    simp only [wordExp6, expWt6_add, expWt6_single, ih, wordWt6Q, List.map_cons, List.sum_cons, stepWt6Q]

private lemma deriv6_static_eq_zero' {S_Q : Poly5s} (hSz : IsZFree5 S_Q) {α : Fin 6 →₀ ℕ}
    (h45 : α 4 ≠ 0 ∨ α 5 ≠ 0) :
    deriv6 α (pack6 BaseField (Polynomial.C S_Q)) = 0 := by
  have hcomm6 : ∀ (i j : Fin 6), Function.Commute (MvPolynomial.pderiv (R := BaseField) i)
      (MvPolynomial.pderiv j) := fun i j p => by
    apply MvPolynomial.ext; intro m
    rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv,
      MvPolynomial.coeff_pderiv]
    by_cases hij : i = j
    · subst hij; rfl
    · have hadd : m + Finsupp.single i 1 + Finsupp.single j 1 =
          m + Finsupp.single j 1 + Finsupp.single i 1 := by abel
      rw [hadd]; simp [hij, Ne.symm hij]; ring
  have hkill : ∀ (t : Fin 6), MvPolynomial.pderiv t (pack6 BaseField (Polynomial.C S_Q)) = 0 →
      α t ≠ 0 → deriv6 α (pack6 BaseField (Polynomial.C S_Q)) = 0 := fun t ht hne => by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
    have hα : α = Finsupp.single t 1 + (α - Finsupp.single t 1) := by
      ext i; by_cases hi : i = t
      · subst hi; simp [hk]
      · simp [Ne.symm hi]
    rw [hα, ← pderiv_deriv6]
    have hcomm : MvPolynomial.pderiv t (deriv6 (α - Finsupp.single t 1) (pack6 BaseField (Polynomial.C S_Q))) =
        deriv6 (α - Finsupp.single t 1) (MvPolynomial.pderiv t (pack6 BaseField (Polynomial.C S_Q))) := by
      unfold deriv6
      rw [(hcomm6 t 5).iterate_right, (hcomm6 t 4).iterate_right, (hcomm6 t 3).iterate_right,
        (hcomm6 t 2).iterate_right, (hcomm6 t 1).iterate_right, (hcomm6 t 0).iterate_right]
    rw [hcomm, ht, deriv6_zero_poly]
  exact h45.elim (hkill 4 (pderiv_z_pack6_C_static hSz)) (hkill 5 (pderiv_v_pack6_C S_Q))

private lemma choose_ne_zero_baseField' {n k : ℕ} (hkn : k ≤ n) (hn : n < p7000) :
    ((n.choose k : ℕ) : BaseField) ≠ 0 := by
  have hp : Nat.Prime p7000 := Bezoutian3Cap7000.prime_p7000
  have hdvd : ¬ p7000 ∣ n.choose k := by
    intro h
    have hmul : n.choose k * k.factorial * (n - k).factorial = n.factorial :=
      Nat.choose_mul_factorial_mul_factorial hkn
    have hfac : p7000 ∣ n.factorial := hmul ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
    exact (hp.dvd_factorial.mp hfac).not_gt hn
  intro hz
  have h0 : ((n.choose k : ℕ) : L) = 0 := by
    have hC : algebraMap (Polynomial L) BaseField (Polynomial.C ((n.choose k : ℕ) : L)) =
        algebraMap (Polynomial L) BaseField (Polynomial.C 0) := by
      simpa using hz
    exact Polynomial.C_injective (IsFractionRing.injective (Polynomial L) BaseField hC)
  have hchar : CharP L p7000 := by
    have : CharP K p7000 := by unfold p7000; infer_instance
    exact charP_of_injective_algebraMap (algebraMap K L).injective p7000
  exact hdvd ((CharP.cast_eq_zero_iff L p7000 _).mp h0)

/-- Explicit-factorization core of `window6Q_strip_static_rcut`: given an explicit decomposition
`Q = C S_Q * Q_mov`, strips `S_Q` up to spatial order `< r_cut` in rational `(e, q0)` weights. -/
theorem window6Q_strip_static_rcut_of_eq {h A_fam : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A_fam M Γ) {C : Cap5} {A0 A1 e q0 m g0 g1 r_cut : ℕ}
    (he : 0 < e) (hq0 : 0 < q0) (hrc : 1 ≤ r_cut) (hrc_le : (r_cut - 1) * e ≤ m) (hm : m < p7000)
    {Q : Poly6} (hQ0 : Q ≠ 0) (hQd : Q ∈ dense6Q M F Γ (C, A0) A1 e q0 m)
    (hQwin : ∀ i ≤ g0, ∀ j ≤ g1,
      ∃ r ∈ dense6Q M F Γ (C, A0) A1 e q0 m, pack6 BaseField r = mix6 i j (pack6 BaseField Q))
    {S_Q : Poly5s} {Q_mov : Poly6} (hSz : IsZFree5 S_Q) (hS0 : S_Q ≠ 0)
    (hQeq : Q = Polynomial.C S_Q * Q_mov) :
    HasCap5 S_Q (rawCap5 S_Q, 0) ∧ leCap5 (rawCap5 S_Q) C ∧
    let Γ_hi := Γ.filter fun γ =>
      ∀ w : List (Fin 6), (∀ t ∈ w, t.val < 4) → w.length < r_cut →
        iterateD6 w (pack6 BaseField (Polynomial.C S_Q)) ∈ liftIdeal6 (mark6 M F γ)
    let Γ_mov := Γ.filter fun γ =>
      ∃ w : List (Fin 6), (∀ t ∈ w, t.val < 4) ∧ w.length < r_cut ∧
        iterateD6 w (pack6 BaseField (Polynomial.C S_Q)) ∉ liftIdeal6 (mark6 M F γ)
    Γ_hi ∪ Γ_mov = Γ ∧ Disjoint Γ_hi Γ_mov ∧
    Q_mov ∈ dense6Q M F Γ_mov (subCap5 C (rawCap5 S_Q), A0) A1 e q0 (m - (r_cut - 1) * e) ∧
    (∀ i ≤ g0, ∀ j ≤ g1,
      ∃ r ∈ dense6Q M F Γ_mov (subCap5 C (rawCap5 S_Q), A0) A1 e q0 (m - (r_cut - 1) * e),
        pack6 BaseField r = mix6 i j (pack6 BaseField Q_mov)) := by
  obtain ⟨hsz_sub, _, hScap, hSle⟩ := static_moving_factor6_subCap5 hQ0 hQd.1 hSz hS0 hQeq
  let Γ_hi := Γ.filter fun γ =>
    ∀ w : List (Fin 6), (∀ t ∈ w, t.val < 4) → w.length < r_cut →
      iterateD6 w (pack6 BaseField (Polynomial.C S_Q)) ∈ liftIdeal6 (mark6 M F γ)
  let Γ_mov := Γ.filter fun γ =>
    ∃ w : List (Fin 6), (∀ t ∈ w, t.val < 4) ∧ w.length < r_cut ∧
      iterateD6 w (pack6 BaseField (Polynomial.C S_Q)) ∉ liftIdeal6 (mark6 M F γ)
  have hpart : Γ_hi ∪ Γ_mov = Γ ∧ Disjoint Γ_hi Γ_mov := by
    refine ⟨?_, ?_⟩
    · ext γ; simp only [Γ_hi, Γ_mov, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hγ; by_cases h1 : ∀ w : List (Fin 6), (∀ t ∈ w, t.val < 4) → w.length < r_cut →
            iterateD6 w (pack6 BaseField (Polynomial.C S_Q)) ∈ liftIdeal6 (mark6 M F γ)
        · exact Or.inl ⟨hγ, h1⟩
        · push Not at h1; exact Or.inr ⟨hγ, h1⟩
    · rw [Finset.disjoint_left]
      intro γ h1 h2
      obtain ⟨_, ha⟩ := Finset.mem_filter.mp h1
      obtain ⟨_, w, hw4, hwlen, hwnot⟩ := Finset.mem_filter.mp h2
      exact hwnot (ha w hw4 hwlen)
  have hmem_ij : ∀ i ≤ g0, ∀ j ≤ g1,
      (pack6 BaseField).symm (mix6 i j (pack6 BaseField Q_mov)) ∈
        dense6Q M F Γ_mov (subCap5 C (rawCap5 S_Q), A0) A1 e q0 (m - (r_cut - 1) * e) := by
    intro i hi j hj
    obtain ⟨r, hrd, hr_eq⟩ := hQwin i hi j hj
    have hprod : pack6 BaseField r =
        pack6 BaseField (Polynomial.C S_Q) * mix6 i j (pack6 BaseField Q_mov) := by
      rw [hr_eq, hQeq, map_mul, mix6_mul_C_static hSz i j]
    have hsz_ij : Size6 ((pack6 BaseField).symm (mix6 i j (pack6 BaseField Q_mov)))
        (subCap5 C (rawCap5 S_Q), A0) A1 :=
      size6_mono (c1 := (subCap5 C (rawCap5 S_Q), A0 - i)) (c2 := (subCap5 C (rawCap5 S_Q), A0))
        ⟨⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, Nat.sub_le _ _⟩ (Nat.sub_le _ _) (mix6_size6 hsz_sub i j)
    refine ⟨hsz_ij, fun γ hγ w hw => ?_⟩
    rw [AlgEquiv.apply_symm_apply]
    obtain ⟨hγΓ, w0, hw0_4, hw0_len, hw0_not⟩ := Finset.mem_filter.mp hγ
    let P := liftIdeal6 (mark6 M F γ)
    have hP : P.IsPrime := liftIdeal6_isPrime (mark6_isPrime M F γ)
    let A := pack6 BaseField (Polynomial.C S_Q)
    let B := mix6 i j (pack6 BaseField Q_mov)
    have hAB : ∀ α : Fin 6 →₀ ℕ, expWt6 e q0 α ≤ m → deriv6 α (A * B) ∈ P := by
      intro α hα
      obtain ⟨u, hu_exp, _, _⟩ := exists_word_of_exp6 α
      have hwu : wordWt6Q e q0 u ≤ m := by rw [← expWt6_wordExp6Q, hu_exp]; exact hα
      have hu_mem := hrd.2 γ hγΓ u hwu
      rw [hprod, iterateD6_eq_deriv6, hu_exp] at hu_mem
      exact hu_mem
    let M0 := r_cut + m + 2
    let boxTop : Fin 6 →₀ ℕ :=
      Finsupp.single 0 r_cut + Finsupp.single 1 r_cut + Finsupp.single 2 r_cut + Finsupp.single 3 r_cut
    have hbox_at : ∀ t : Fin 6, boxTop t = if t.val < 4 then r_cut else 0 := fun t => by
      fin_cases t <;> simp [boxTop]
    let candSet : Finset (Fin 6 →₀ ℕ) :=
      (subBox6 boxTop).filter fun α => (∑ t : Fin 6, α t) < r_cut ∧ deriv6 α A ∉ P
    have hne : candSet.Nonempty := by
      refine ⟨wordExp6 w0, Finset.mem_filter.mpr ⟨mem_subBox6.mpr fun t => ?_, ?_, ?_⟩⟩
      · have hle_len : ∀ (u : List (Fin 6)) (t : Fin 6), wordExp6 u t ≤ u.length := by
          intro u t; induction u with
          | nil => simp [wordExp6]
          | cons a u ih =>
            simp only [wordExp6, Finsupp.add_apply, Finsupp.single_apply, List.length_cons]
            split_ifs <;> omega
        have h45 : ∀ (u : List (Fin 6)), (∀ s ∈ u, s.val < 4) → wordExp6 u 4 = 0 ∧ wordExp6 u 5 = 0 := by
          intro u hu; induction u with
          | nil => simp [wordExp6]
          | cons a u ih =>
            have ha := hu a (List.mem_cons_self ..)
            have hiu := ih fun s hs => hu s (List.mem_cons_of_mem a hs)
            simp only [wordExp6, Finsupp.add_apply, Finsupp.single_apply]
            have ha4 : a ≠ 4 := fun h => by rw [h] at ha; omega
            have ha5 : a ≠ 5 := fun h => by rw [h] at ha; omega
            simp [ha4, ha5, hiu.1, hiu.2]
        have hlen := hle_len w0 t
        have h45' := h45 w0 hw0_4
        rw [hbox_at t]
        by_cases ht : t.val < 4
        · rw [ite_eq_left ht]; omega
        · rw [ite_eq_right ht]
          have : t = 4 ∨ t = 5 := by omega
          rcases this with rfl | rfl <;> [exact h45'.1.le; exact h45'.2.le]
      · have hsum_w : ∀ u : List (Fin 6), ∑ t : Fin 6, wordExp6 u t = u.length := by
          intro u; induction u with
          | nil => simp [wordExp6]
          | cons a u ih =>
            simp only [wordExp6, Finsupp.add_apply, Finset.sum_add_distrib, List.length_cons, ih,
              Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
            omega
        rw [hsum_w]; exact hw0_len
      · rwa [← iterateD6_eq_deriv6]
    obtain ⟨α₀, hα₀_mem, hα₀_min⟩ := candSet.exists_min_image (lexCode6 M0) hne
    have hα₀_box := mem_subBox6.mp (Finset.mem_filter.mp hα₀_mem).1
    have hα₀_sum : ∑ t : Fin 6, α₀ t < r_cut := (Finset.mem_filter.mp hα₀_mem).2.1
    have hα₀_not : deriv6 α₀ A ∉ P := (Finset.mem_filter.mp hα₀_mem).2.2
    have hα₀_4 : α₀ 4 = 0 := Nat.eq_zero_of_le_zero (by have := hα₀_box 4; rw [hbox_at] at this; simpa using this)
    have hα₀_5 : α₀ 5 = 0 := Nat.eq_zero_of_le_zero (by have := hα₀_box 5; rw [hbox_at] at this; simpa using this)
    have hα₀_wt : expWt6 e q0 α₀ = e * ∑ t : Fin 6, α₀ t := by
      simp only [expWt6, Fin.sum_univ_six, hα₀_4, hα₀_5]
      change e * α₀ 0 + e * α₀ 1 + e * α₀ 2 + e * α₀ 3 + q0 * 0 + q0 * 0 =
        e * (α₀ 0 + α₀ 1 + α₀ 2 + α₀ 3 + 0 + 0)
      ring
    have hα₀_wt_le : expWt6 e q0 α₀ ≤ (r_cut - 1) * e := by
      rw [hα₀_wt, mul_comm]; exact Nat.mul_le_mul_right e (by omega)
    have hmain : ∀ K : ℕ, ∀ β : Fin 6 →₀ ℕ, lexCode6 M0 β = K →
        expWt6 e q0 β ≤ m - (r_cut - 1) * e → deriv6 β B ∈ P := by
      intro K
      induction K using Nat.strong_induction_on with
      | ind K ih =>
        intro β hK hβ_wt
        have htot_wt : expWt6 e q0 (α₀ + β) ≤ m := by rw [expWt6_add]; omega
        have hprod_mem : deriv6 (α₀ + β) (A * B) ∈ P := hAB (α₀ + β) htot_wt
        rw [deriv6_mul] at hprod_mem
        have hα₀_in : α₀ ∈ subBox6 (α₀ + β) := mem_subBox6.mpr fun t => by simp
        have hrest : ∑ β₁ ∈ (subBox6 (α₀ + β)).erase α₀,
            (∏ t : Fin 6, (((α₀ + β) t).choose (β₁ t) : BaseField)) •
              (deriv6 β₁ A * deriv6 (α₀ + β - β₁) B) ∈ P := by
          refine Ideal.sum_mem P fun β₁ hβ₁ => ?_
          obtain ⟨hβ₁_ne, hβ₁_sub⟩ := Finset.mem_erase.mp hβ₁
          have hβ₁_le := mem_subBox6.mp hβ₁_sub
          rw [Algebra.smul_def]
          refine Ideal.mul_mem_left P _ ?_
          by_cases h45 : β₁ 4 ≠ 0 ∨ β₁ 5 ≠ 0
          · rw [deriv6_static_eq_zero' hSz h45, zero_mul]; exact P.zero_mem
          · push Not at h45
            have hM_bound : ∀ t : Fin 6, α₀ t + β t < M0 := fun t => by
              have h1 : α₀ t ≤ r_cut := by
                have := Finset.single_le_sum (f := fun j : Fin 6 => α₀ j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
                omega
              have h2 : β t ≤ expWt6 e q0 β := by
                have hst := Finset.single_le_sum (f := fun j : Fin 6 => (if j.val < 4 then e else q0) * β j)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
                have hpos : 1 ≤ (if t.val < 4 then e else q0) := by split_ifs <;> omega
                exact (Nat.le_mul_of_pos_left (β t) hpos).trans hst
              change α₀ t + β t < r_cut + m + 2; omega
            have hβ₁_ltM : ∀ t, β₁ t < M0 := fun t => lt_of_le_of_lt (hβ₁_le t) (hM_bound t)
            have hα₀_ltM : ∀ t, α₀ t < M0 := fun t => lt_of_le_of_lt (Nat.le_add_right _ _) (hM_bound t)
            have hlex_ne : lexCode6 M0 β₁ ≠ lexCode6 M0 α₀ :=
              fun heq => hβ₁_ne (lexCode6_inj hβ₁_ltM hα₀_ltM heq)
            rcases lt_or_gt_of_ne hlex_ne with hlt | hgt
            · have hβ₁_sum : ∑ t : Fin 6, β₁ t ≤ ∑ t : Fin 6, α₀ t := by
                by_contra hbig; push Not at hbig
                have htail_lt := lexCode6_tail_lt hα₀_ltM
                have hmul : ((∑ t : Fin 6, α₀ t) + 1) * M0 ^ 6 ≤ (∑ t : Fin 6, β₁ t) * M0 ^ 6 :=
                  Nat.mul_le_mul_right _ hbig
                rw [add_mul, one_mul] at hmul
                unfold lexCode6 at hlt; omega
              have hA_in : deriv6 β₁ A ∈ P := by
                by_contra hnot
                have hmem_c : β₁ ∈ candSet := by
                  refine Finset.mem_filter.mpr ⟨mem_subBox6.mpr fun t => ?_, by omega, hnot⟩
                  have hle_s := Finset.single_le_sum (f := fun j : Fin 6 => β₁ j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
                  rw [hbox_at t]
                  by_cases ht : t.val < 4
                  · rw [ite_eq_left ht]; omega
                  · rw [ite_eq_right ht]
                    have : t = 4 ∨ t = 5 := by omega
                    rcases this with rfl | rfl <;> [exact h45.1.le; exact h45.2.le]
                exact hlt.not_ge (hα₀_min β₁ hmem_c)
              exact P.mul_mem_right _ hA_in
            · have hlt_K : lexCode6 M0 (α₀ + β - β₁) < K :=
                hK ▸ lexCode6_add_lt_of_lt hβ₁_le hM_bound hgt
              have hβ₁_sum_ge : ∑ t : Fin 6, α₀ t ≤ ∑ t : Fin 6, β₁ t := by
                by_contra hsm; push Not at hsm
                have htail_lt := lexCode6_tail_lt hβ₁_ltM
                have hmul : ((∑ t : Fin 6, β₁ t) + 1) * M0 ^ 6 ≤ (∑ t : Fin 6, α₀ t) * M0 ^ 6 :=
                  Nat.mul_le_mul_right _ hsm
                rw [add_mul, one_mul] at hmul
                unfold lexCode6 at hgt; omega
              have hβ₁_wt : expWt6 e q0 β₁ = e * ∑ t : Fin 6, β₁ t := by
                simp only [expWt6, Fin.sum_univ_six, h45.1, h45.2]
                change e * β₁ 0 + e * β₁ 1 + e * β₁ 2 + e * β₁ 3 + q0 * 0 + q0 * 0 =
                  e * (β₁ 0 + β₁ 1 + β₁ 2 + β₁ 3 + 0 + 0)
                ring
              have hwt_add : expWt6 e q0 (α₀ + β - β₁) + expWt6 e q0 β₁ = expWt6 e q0 α₀ + expWt6 e q0 β := by
                rw [← expWt6_add, ← expWt6_add]
                congr 1; ext t; have := hβ₁_le t; simp only [Finsupp.add_apply, Finsupp.tsub_apply] at this ⊢; omega
              have hβ₂_wt : expWt6 e q0 (α₀ + β - β₁) ≤ expWt6 e q0 β := by
                have hge : expWt6 e q0 α₀ ≤ expWt6 e q0 β₁ := by
                  rw [hα₀_wt, hβ₁_wt]; exact Nat.mul_le_mul_left e hβ₁_sum_ge
                omega
              exact P.mul_mem_left _ (ih _ hlt_K (α₀ + β - β₁) rfl (hβ₂_wt.trans hβ_wt))
        rw [← Finset.add_sum_erase _ _ hα₀_in] at hprod_mem
        have hlead := (P.add_mem_iff_left hrest).mp hprod_mem
        rw [add_tsub_cancel_left, Algebra.smul_def] at hlead
        have hcoeff_ne : (∏ t : Fin 6, (((α₀ + β) t).choose (α₀ t) : BaseField)) ≠ 0 := by
          rw [Finset.prod_ne_zero_iff]
          intro t _
          by_cases ht : t.val < 4
          · have hst := Finset.single_le_sum (f := fun j : Fin 6 => (if j.val < 4 then e else q0) * (α₀ + β) j)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
            have hle_m : (α₀ + β) t ≤ m := by
              have h1 : (α₀ + β) t ≤ e * (α₀ + β) t := Nat.le_mul_of_pos_left _ he
              have h2 : e * (α₀ + β) t ≤ expWt6 e q0 (α₀ + β) := by simpa [expWt6, ht] using hst
              omega
            exact choose_ne_zero_baseField' (by simp) (hle_m.trans_lt hm)
          · have hαt : α₀ t = 0 := by
              have : t = 4 ∨ t = 5 := by omega
              rcases this with rfl | rfl <;> assumption
            simp [hαt]
        have hu : IsUnit (algebraMap BaseField Jets6 (∏ t : Fin 6, (((α₀ + β) t).choose (α₀ t) : BaseField))) :=
          (isUnit_iff_ne_zero.mpr hcoeff_ne).map _
        have hAB_mem : deriv6 α₀ A * deriv6 β B ∈ P :=
          (hP.mem_or_mem hlead).resolve_left fun h => hP.ne_top (Ideal.eq_top_of_isUnit_mem P h hu)
        exact (hP.mem_or_mem hAB_mem).resolve_left hα₀_not
    rw [iterateD6_eq_deriv6]
    exact hmain (lexCode6 M0 (wordExp6 w)) (wordExp6 w) rfl (by rw [expWt6_wordExp6Q]; exact hw)
  refine ⟨hScap, hSle, hpart.1, hpart.2, ?_, ?_⟩
  · have h0 := hmem_ij 0 (Nat.zero_le _) 0 (Nat.zero_le _)
    rw [mix6, Function.iterate_zero_apply, Function.iterate_zero_apply, AlgEquiv.symm_apply_apply] at h0
    exact h0
  · intro i hi j hj
    exact ⟨(pack6 BaseField).symm (mix6 i j (pack6 BaseField Q_mov)), hmem_ij i hi j hj,
      AlgEquiv.apply_symm_apply _ _⟩

/-- **Rational `(e, q0)` Spatial-Order `r_cut` Static Stripping (`window6Q_strip_static_rcut`):**
Generalizes `QuadPoolTower7065.window6_strip_static_rcut` from `q0 = 1` to arbitrary `0 < q0`, `0 < e`
(`m < p7000`, `1 ≤ r_cut`, `(r_cut - 1) * e ≤ m`). -/
theorem window6Q_strip_static_rcut {h A_fam : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A_fam M Γ) {C : Cap5} {A0 A1 e q0 m g0 g1 r_cut : ℕ}
    (he : 0 < e) (hq0 : 0 < q0) (hrc : 1 ≤ r_cut) (hrc_le : (r_cut - 1) * e ≤ m) (hm : m < p7000)
    (hwin : Window6 (dense6Q M F Γ (C, A0) A1 e q0 m) g0 g1) :
    ∃ (S_Q : Poly5s) (Q_mov : Poly6),
      IsZFree5 S_Q ∧ S_Q ≠ 0 ∧ HasCap5 S_Q (rawCap5 S_Q, 0) ∧ leCap5 (rawCap5 S_Q) C ∧
      NoStaticFactor6 Q_mov ∧ Q_mov ≠ 0 ∧
      let Γ_hi := Γ.filter fun γ =>
        ∀ w : List (Fin 6), (∀ t ∈ w, t.val < 4) → w.length < r_cut →
          iterateD6 w (pack6 BaseField (Polynomial.C S_Q)) ∈ liftIdeal6 (mark6 M F γ)
      let Γ_mov := Γ.filter fun γ =>
        ∃ w : List (Fin 6), (∀ t ∈ w, t.val < 4) ∧ w.length < r_cut ∧
          iterateD6 w (pack6 BaseField (Polynomial.C S_Q)) ∉ liftIdeal6 (mark6 M F γ)
      Γ_hi ∪ Γ_mov = Γ ∧ Disjoint Γ_hi Γ_mov ∧
      Q_mov ∈ dense6Q M F Γ_mov (subCap5 C (rawCap5 S_Q), A0) A1 e q0 (m - (r_cut - 1) * e) ∧
      (∀ i ≤ g0, ∀ j ≤ g1,
        ∃ r ∈ dense6Q M F Γ_mov (subCap5 C (rawCap5 S_Q), A0) A1 e q0 (m - (r_cut - 1) * e),
          pack6 BaseField r = mix6 i j (pack6 BaseField Q_mov)) := by
  obtain ⟨Q, hQ0, hQd, hQwin⟩ := hwin
  obtain ⟨S_Q, Q_mov, hSz, hS0, hmov_nsf, hmov0, hQeq⟩ := exists_static_moving_factor6 Q hQ0
  obtain ⟨hScap, hSle, hpart1, hpart2, hmov_d, hmov_win⟩ :=
    window6Q_strip_static_rcut_of_eq M F he hq0 hrc hrc_le hm hQ0 hQd hQwin hSz hS0 hQeq
  exact ⟨S_Q, Q_mov, hSz, hS0, hScap, hSle, hmov_nsf, hmov0, hpart1, hpart2, hmov_d, hmov_win⟩

/-- Spatial Taylor vanishing order `≥ r` of a static `R : Poly5s` at `staticJetPoint5 M F γ`
(literally `level5 (pointKer5 (staticJetPoint5 M F γ)) R r`). -/
def spatialVanish5 {h A_fam : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A_fam M Γ) (γ : K) (R : Poly5s) (r : ℕ) : Prop :=
  level5 (pointKer5 (staticJetPoint5 M F γ)) R r

private lemma isZFree5_pderiv_spatial {R : Poly5s} (hR : IsZFree5 R) (i : Fin 4) :
    IsZFree5 (MvPolynomial.pderiv i.castSucc R) := fun m hm => by
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  have hmem : m + Finsupp.single i.castSucc 1 ∈ R.support :=
    MvPolynomial.mem_support_iff.mpr fun h0 => hm (by simp [h0])
  have h4 := hR _ hmem
  have hne : (4 : Fin 5) ≠ i.castSucc := fun h => by
    have := congrArg Fin.val h; simp at this; omega
  simp [hne] at h4
  exact h4

private lemma foldl_pderiv_isZFree5 {R : Poly5s} (hR : IsZFree5 R) (w : List (Fin 4)) :
    IsZFree5 (w.foldl (fun p i => MvPolynomial.pderiv i.castSucc p) R) := by
  induction w generalizing R with
  | nil => exact hR
  | cons i w ih => exact ih (isZFree5_pderiv_spatial hR i)

private lemma pack6_C_pderiv_spatial (i : Fin 4) (R : Poly5s) :
    pack6 BaseField (Polynomial.C (MvPolynomial.pderiv i.castSucc R)) =
      MvPolynomial.pderiv (head4 i) (pack6 BaseField (Polynomial.C R)) := by
  rw [pack6_C, pack6_C]
  have hhead : head4 i = Fin.castSucc i.castSucc := rfl
  rw [hhead, MvPolynomial.pderiv_rename (Fin.castSucc_injective 5)]

private lemma pack6_C_foldl_pderiv (w : List (Fin 4)) (R : Poly5s) :
    pack6 BaseField (Polynomial.C (w.foldl (fun p i => MvPolynomial.pderiv i.castSucc p) R)) =
      iterateD6 (w.reverse.map head4) (pack6 BaseField (Polynomial.C R)) := by
  induction w generalizing R with
  | nil => simp [iterateD6]
  | cons i w ih =>
    simp only [List.foldl_cons, List.reverse_cons, List.map_append, List.map_singleton]
    rw [ih, iterateD6_append, iterateD6, iterateD6, pack6_C_pderiv_spatial]

/-- Exact equivalence between `spatialVanish5 M F γ R r` and `iterateD6` vanishing in `mark6 M F γ`. -/
theorem spatialVanish5_iff_iterateD6 {h A_fam : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A_fam M Γ) (γ : K) {R : Poly5s} (hRz : IsZFree5 R) (r : ℕ) :
    spatialVanish5 M F γ R r ↔
      ∀ w : List (Fin 6), (∀ t ∈ w, t.val < 4) → w.length < r →
        iterateD6 w (pack6 BaseField (Polynomial.C R)) ∈ liftIdeal6 (mark6 M F γ) := by
  constructor
  · intro hv w hw4 hwlen
    let w4 : List (Fin 4) := w.pmap (fun t (ht : t.val < 4) => ⟨t.val, ht⟩) hw4
    have hmap : w4.map head4 = w := by
      clear hv hwlen
      induction w with
      | nil => rfl
      | cons t w ih =>
        have ht : t.val < 4 := hw4 t (List.mem_cons_self ..)
        have htw : head4 ⟨t.val, ht⟩ = t := Fin.ext rfl
        simp only [w4, List.pmap, List.map_cons, htw]
        congr 1; exact ih (fun s hs => hw4 s (List.mem_cons_of_mem t hs))
    have hlen : w4.reverse.length < r := by
      have : w4.length = w.length := List.length_pmap
      rw [List.length_reverse, this]; exact hwlen
    have hmem := hv w4.reverse hlen
    have heq : pack6 BaseField (Polynomial.C (w4.reverse.foldl (fun p i => MvPolynomial.pderiv i.castSucc p) R)) =
        iterateD6 w (pack6 BaseField (Polynomial.C R)) := by
      rw [pack6_C_foldl_pderiv, List.reverse_reverse, hmap]
    rw [← heq, mem_pack6, mem_mark6_C_static_iff M F γ (foldl_pderiv_isZFree5 hRz _)]
    exact RingHom.mem_ker.mp hmem
  · intro hall w hwlen
    have hmem := hall (w.reverse.map head4) (fun t ht => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht; exact i.2) (by simp [hwlen])
    rw [← pack6_C_foldl_pderiv, mem_pack6, mem_mark6_C_static_iff M F γ (foldl_pderiv_isZFree5 hRz _)] at hmem
    exact RingHom.mem_ker.mpr hmem

/-- **Additive `lexCode6` Multiplicity Product Lemma (`spatialVanish5_mul_add`):**
If `R₁` does not vanish to order `r₁ + 1` at `γ` and `R₂` does not vanish to order `r₂ + 1` at `γ`,
with `r₁ + r₂ < p7000`, then `R₁ * R₂` does not vanish to order `r₁ + r₂ + 1` at `γ`! -/
theorem spatialVanish5_mul_add {h A_fam : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A_fam M Γ) (γ : K) {R₁ R₂ : Poly5s} (h1z : IsZFree5 R₁) (h2z : IsZFree5 R₂)
    {r₁ r₂ : ℕ} (hsum : r₁ + r₂ < p7000)
    (h1 : ¬ spatialVanish5 M F γ R₁ (r₁ + 1)) (h2 : ¬ spatialVanish5 M F γ R₂ (r₂ + 1)) :
    ¬ spatialVanish5 M F γ (R₁ * R₂) (r₁ + r₂ + 1) := by
  let P := liftIdeal6 (mark6 M F γ)
  have hP : P.IsPrime := liftIdeal6_isPrime (mark6_isPrime M F γ)
  let A₁ := pack6 BaseField (Polynomial.C R₁)
  let A₂ := pack6 BaseField (Polynomial.C R₂)
  rw [spatialVanish5_iff_iterateD6 M F γ h1z] at h1
  rw [spatialVanish5_iff_iterateD6 M F γ h2z] at h2
  rw [spatialVanish5_iff_iterateD6 M F γ (isZFree5_mul h1z h2z)]
  push Not at h1 h2 ⊢
  obtain ⟨w1, hw1_4, hw1_len, hw1_not⟩ := h1
  obtain ⟨w2, hw2_4, hw2_len, hw2_not⟩ := h2
  let M0 := r₁ + r₂ + 3
  have hex_min : ∀ (A : Jets6) (r : ℕ) (hrM : r < M0) (w0 : List (Fin 6)),
      (∀ t ∈ w0, t.val < 4) → w0.length < r + 1 → iterateD6 w0 A ∉ P →
      ∃ α : Fin 6 →₀ ℕ, α 4 = 0 ∧ α 5 = 0 ∧ (∑ t : Fin 6, α t) ≤ r ∧ deriv6 α A ∉ P ∧
        ∀ β : Fin 6 →₀ ℕ, β 4 = 0 → β 5 = 0 → lexCode6 M0 β < lexCode6 M0 α →
          (∀ t, β t < M0) → deriv6 β A ∈ P := by
    intro A r hrM w0 hw0_4 hw0_len hw0_not
    let boxTop : Fin 6 →₀ ℕ :=
      Finsupp.single 0 r + Finsupp.single 1 r + Finsupp.single 2 r + Finsupp.single 3 r
    have hbox_at : ∀ t : Fin 6, boxTop t = if t.val < 4 then r else 0 := fun t => by
      fin_cases t <;> simp [boxTop]
    let candSet : Finset (Fin 6 →₀ ℕ) :=
      (subBox6 boxTop).filter fun α => (∑ t : Fin 6, α t) ≤ r ∧ deriv6 α A ∉ P
    have hne : candSet.Nonempty := by
      refine ⟨wordExp6 w0, Finset.mem_filter.mpr ⟨mem_subBox6.mpr fun t => ?_, ?_, ?_⟩⟩
      · have hle_len : ∀ (u : List (Fin 6)) (t : Fin 6), wordExp6 u t ≤ u.length := by
          intro u t; induction u with
          | nil => simp [wordExp6]
          | cons a u ih =>
            simp only [wordExp6, Finsupp.add_apply, Finsupp.single_apply, List.length_cons]
            split_ifs <;> omega
        have h45 : ∀ (u : List (Fin 6)), (∀ s ∈ u, s.val < 4) → wordExp6 u 4 = 0 ∧ wordExp6 u 5 = 0 := by
          intro u hu; induction u with
          | nil => simp [wordExp6]
          | cons a u ih =>
            have ha := hu a (List.mem_cons_self ..)
            have hiu := ih fun s hs => hu s (List.mem_cons_of_mem a hs)
            simp only [wordExp6, Finsupp.add_apply, Finsupp.single_apply]
            have ha4 : a ≠ 4 := fun h => by rw [h] at ha; omega
            have ha5 : a ≠ 5 := fun h => by rw [h] at ha; omega
            simp [ha4, ha5, hiu.1, hiu.2]
        have hlen := hle_len w0 t
        have h45' := h45 w0 hw0_4
        rw [hbox_at t]
        by_cases ht : t.val < 4
        · rw [ite_eq_left ht]; omega
        · rw [ite_eq_right ht]
          have : t = 4 ∨ t = 5 := by omega
          rcases this with rfl | rfl <;> [exact h45'.1.le; exact h45'.2.le]
      · have hsum_w : ∀ u : List (Fin 6), ∑ t : Fin 6, wordExp6 u t = u.length := by
          intro u; induction u with
          | nil => simp [wordExp6]
          | cons a u ih =>
            simp only [wordExp6, Finsupp.add_apply, Finset.sum_add_distrib, List.length_cons, ih,
              Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
            omega
        rw [hsum_w]; omega
      · rwa [← iterateD6_eq_deriv6]
    obtain ⟨α, hα_mem, hα_min⟩ := candSet.exists_min_image (lexCode6 M0) hne
    have hα_box := mem_subBox6.mp (Finset.mem_filter.mp hα_mem).1
    have hα_sum : ∑ t : Fin 6, α t ≤ r := (Finset.mem_filter.mp hα_mem).2.1
    have hα_not : deriv6 α A ∉ P := (Finset.mem_filter.mp hα_mem).2.2
    have hα_4 : α 4 = 0 := Nat.eq_zero_of_le_zero (by have := hα_box 4; rw [hbox_at] at this; simpa using this)
    have hα_5 : α 5 = 0 := Nat.eq_zero_of_le_zero (by have := hα_box 5; rw [hbox_at] at this; simpa using this)
    refine ⟨α, hα_4, hα_5, hα_sum, hα_not, fun β hβ4 hβ5 hlt hβM => ?_⟩
    by_contra hnot
    have hαM : ∀ t, α t < M0 := fun t => by
      have h1 := Finset.single_le_sum (f := fun j : Fin 6 => α j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
      have h2 := hα_box t; rw [hbox_at] at h2; split_ifs at h2 <;> omega
    have hβ_sum : ∑ t : Fin 6, β t ≤ ∑ t : Fin 6, α t := by
      by_contra hbig; push Not at hbig
      have htail := lexCode6_tail_lt hαM
      have hmul : ((∑ t : Fin 6, α t) + 1) * M0 ^ 6 ≤ (∑ t : Fin 6, β t) * M0 ^ 6 :=
        Nat.mul_le_mul_right _ hbig
      rw [add_mul, one_mul] at hmul; unfold lexCode6 at hlt; omega
    have hβ_in : β ∈ candSet := by
      refine Finset.mem_filter.mpr ⟨mem_subBox6.mpr fun t => ?_, by omega, hnot⟩
      have hle := Finset.single_le_sum (f := fun j : Fin 6 => β j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
      rw [hbox_at t]
      by_cases ht : t.val < 4
      · rw [ite_eq_left ht]; omega
      · rw [ite_eq_right ht]
        have : t = 4 ∨ t = 5 := by omega
        rcases this with rfl | rfl <;> [exact hβ4.le; exact hβ5.le]
    exact hlt.not_ge (hα_min β hβ_in)
  obtain ⟨α₁, h1_4, h1_5, h1_sum, h1_not, h1_min⟩ := hex_min A₁ r₁ (by dsimp only [M0]; omega) w1 hw1_4 hw1_len hw1_not
  obtain ⟨α₂, h2_4, h2_5, h2_sum, h2_not, h2_min⟩ := hex_min A₂ r₂ (by dsimp only [M0]; omega) w2 hw2_4 hw2_len hw2_not
  obtain ⟨w, hw_exp, hw_len, hw_4⟩ := exists_word_of_exp6 (α₁ + α₂)
  have hsum_add : ∑ t : Fin 6, (α₁ + α₂) t ≤ r₁ + r₂ := by
    simp only [Finsupp.add_apply, Finset.sum_add_distrib]; omega
  refine ⟨w, hw_4 (by simp [h1_4, h2_4]) (by simp [h1_5, h2_5]), by omega, ?_⟩
  intro hmem
  rw [map_mul, map_mul, iterateD6_eq_deriv6, hw_exp, deriv6_mul] at hmem
  have hα₁_in : α₁ ∈ subBox6 (α₁ + α₂) := mem_subBox6.mpr fun t => by simp
  have hM_bound : ∀ t : Fin 6, α₁ t + α₂ t < M0 := fun t => by
    have hle := Finset.single_le_sum (f := fun j : Fin 6 => (α₁ + α₂) j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
    have hle2 : (α₁ + α₂) t ≤ r₁ + r₂ := hle.trans hsum_add
    simp only [Finsupp.add_apply] at hle2; dsimp only [M0]; omega
  have hrest : ∑ β₁ ∈ (subBox6 (α₁ + α₂)).erase α₁,
      (∏ t : Fin 6, (((α₁ + α₂) t).choose (β₁ t) : BaseField)) •
        (deriv6 β₁ A₁ * deriv6 (α₁ + α₂ - β₁) A₂) ∈ P := by
    refine Ideal.sum_mem P fun β₁ hβ₁ => ?_
    obtain ⟨hβ₁_ne, hβ₁_sub⟩ := Finset.mem_erase.mp hβ₁
    have hβ₁_le := mem_subBox6.mp hβ₁_sub
    rw [Algebra.smul_def]; refine Ideal.mul_mem_left P _ ?_
    by_cases h45 : β₁ 4 ≠ 0 ∨ β₁ 5 ≠ 0
    · rw [deriv6_static_eq_zero' h1z h45, zero_mul]; exact P.zero_mem
    · push Not at h45
      have hβ₁_ltM : ∀ t, β₁ t < M0 := fun t => lt_of_le_of_lt (hβ₁_le t) (hM_bound t)
      have hα₁_ltM : ∀ t, α₁ t < M0 := fun t => lt_of_le_of_lt (Nat.le_add_right _ _) (hM_bound t)
      have hlex_ne : lexCode6 M0 β₁ ≠ lexCode6 M0 α₁ :=
        fun heq => hβ₁_ne (lexCode6_inj hβ₁_ltM hα₁_ltM heq)
      rcases lt_or_gt_of_ne hlex_ne with hlt | hgt
      · exact P.mul_mem_right _ (h1_min β₁ h45.1 h45.2 hlt hβ₁_ltM)
      · have h2_lt := lexCode6_add_lt_of_lt hβ₁_le hM_bound hgt
        have h2_ltM : ∀ t, (α₁ + α₂ - β₁) t < M0 := fun t => by
          have := hM_bound t; simp only [Finsupp.tsub_apply, Finsupp.add_apply]; omega
        have h2_4' : (α₁ + α₂ - β₁) 4 = 0 := by simp [h1_4, h2_4]
        have h2_5' : (α₁ + α₂ - β₁) 5 = 0 := by simp [h1_5, h2_5]
        exact P.mul_mem_left _ (h2_min (α₁ + α₂ - β₁) h2_4' h2_5' h2_lt h2_ltM)
  rw [← Finset.add_sum_erase _ _ hα₁_in] at hmem
  have hlead := (P.add_mem_iff_left hrest).mp hmem
  rw [add_tsub_cancel_left, Algebra.smul_def] at hlead
  have hcoeff_ne : (∏ t : Fin 6, (((α₁ + α₂) t).choose (α₁ t) : BaseField)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro t _
    have hle := Finset.single_le_sum (f := fun j : Fin 6 => (α₁ + α₂) j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
    exact choose_ne_zero_baseField' (by simp) (by omega)
  have hu : IsUnit (algebraMap BaseField Jets6 (∏ t : Fin 6, (((α₁ + α₂) t).choose (α₁ t) : BaseField))) :=
    (isUnit_iff_ne_zero.mpr hcoeff_ne).map _
  have hmul_in : deriv6 α₁ A₁ * deriv6 α₂ A₂ ∈ P :=
    (hP.mem_or_mem hlead).resolve_left fun h => hP.ne_top (Ideal.eq_top_of_isUnit_mem P h hu)
  exact (hP.mem_or_mem hmul_in).elim h1_not h2_not

lemma spatialVanish5_pow_mul {h A_fam : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A_fam M Γ) (γ : K) {R : Poly5s} (hRz : IsZFree5 R)
    {a r : ℕ} (har : a * r < p7000) (hR : ¬ spatialVanish5 M F γ R (r + 1)) :
    ¬ spatialVanish5 M F γ (R ^ a) (a * r + 1) := by
  induction a with
  | zero =>
    rw [pow_zero, zero_mul]
    intro h1
    have h0 := h1 [] (by simp)
    simp only [List.foldl_nil] at h0
    have h10 : (1 : BaseField) = 0 := by simpa [pointKer5] using RingHom.mem_ker.mp h0
    exact one_ne_zero h10
  | succ a ih =>
    rw [pow_succ, Nat.succ_mul]
    have hpow_z : IsZFree5 (R ^ a) := by
      clear ih har
      induction a with
      | zero => simpa using isZFree5_C 1
      | succ k ihk => rw [pow_succ]; exact isZFree5_mul ihk hRz
    exact spatialVanish5_mul_add M F γ hpow_z hRz (by simpa [Nat.succ_mul] using har) (ih (by nlinarith)) hR

lemma spatialVanish5_list_prod_sum {h A_fam : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A_fam M Γ) (γ : K) (Lfac : List Poly5s)
    (hLz : ∀ R ∈ Lfac, IsZFree5 R) (M_cut : ℕ)
    (hbound : Lfac.length * M_cut < p7000)
    (hnone : ∀ R ∈ Lfac, ¬ spatialVanish5 M F γ R (M_cut + 1)) :
    ¬ spatialVanish5 M F γ Lfac.prod (Lfac.length * M_cut + 1) := by
  induction Lfac with
  | nil =>
    simp only [List.prod_nil, List.length_nil, zero_mul]
    intro h1
    have h0 := h1 [] (by simp)
    simp only [List.foldl_nil] at h0
    have h10 : (1 : BaseField) = 0 := by simpa [pointKer5] using RingHom.mem_ker.mp h0
    exact one_ne_zero h10
  | cons R0 tl ih =>
    simp only [List.prod_cons, List.length_cons, Nat.succ_mul] at hbound ⊢
    have hRz : IsZFree5 R0 := hLz R0 (List.mem_cons_self ..)
    have htlz : IsZFree5 tl.prod := by
      have hLz_tl : ∀ x ∈ tl, IsZFree5 x := fun x hx => hLz x (List.mem_cons_of_mem R0 hx)
      clear ih hbound hnone hLz
      induction tl with
      | nil => simpa using isZFree5_C 1
      | cons a s ihs =>
        rw [List.prod_cons]
        exact isZFree5_mul (hLz_tl a (List.mem_cons_self ..))
          (ihs fun x hx => hLz_tl x (List.mem_cons_of_mem a hx))
    have htl_not := ih (fun x hx => hLz x (List.mem_cons_of_mem R0 hx)) (by omega)
      (fun x hx => hnone x (List.mem_cons_of_mem R0 hx))
    have hR_not := hnone R0 (List.mem_cons_self ..)
    have hmul := spatialVanish5_mul_add M F γ hRz htlz (by omega) hR_not htl_not
    rwa [add_comm M_cut] at hmul

private lemma exists_irred_factor_list_poly5s {S_Q : Poly5s} (hSz : IsZFree5 S_Q) (hS0 : S_Q ≠ 0) :
    ∃ (c : BaseField) (Lfac : List Poly5s),
      c ≠ 0 ∧ S_Q = MvPolynomial.C c * Lfac.prod ∧
      ∀ R ∈ Lfac, Irreducible R ∧ IsZFree5 R := by
  induction S_Q using WellFounded.induction (measure MvPolynomial.totalDegree).wf with
  | h S ih =>
    by_cases hu : IsUnit S
    · obtain ⟨_, hdeg0⟩ := isUnit_poly5s_iff.mp hu
      have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
      have hc0 : S.coeff 0 ≠ 0 := fun h => hS0 (hC.trans (by rw [h, map_zero]))
      exact ⟨S.coeff 0, [], hc0, by rw [List.prod_nil, mul_one]; exact hC, fun _ h => (List.not_mem_nil h).elim⟩
    · obtain ⟨R, hRirr, S1, hSeq⟩ := WfDvdMonoid.exists_irreducible_factor hu hS0
      have hR0 : R ≠ 0 := hRirr.ne_zero
      have hS10 : S1 ≠ 0 := fun h0 => hS0 (by rw [hSeq, h0, mul_zero])
      have hRz : IsZFree5 R := fun m hm => by
        have hdeg4 : (R * S1).degreeOf 4 = 0 := by
          rw [← hSeq, MvPolynomial.degreeOf_eq_sup]
          exact Nat.eq_zero_of_le_zero (Finset.sup_le fun u hu => (hSz u hu).le)
        rw [MvPolynomial.degreeOf_mul_eq hR0 hS10] at hdeg4
        have hle : m 4 ≤ R.degreeOf 4 := by
          rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 4) hm
        omega
      have hS1z : IsZFree5 S1 := fun m hm => by
        have hdeg4 : (R * S1).degreeOf 4 = 0 := by
          rw [← hSeq, MvPolynomial.degreeOf_eq_sup]
          exact Nat.eq_zero_of_le_zero (Finset.sup_le fun u hu => (hSz u hu).le)
        rw [MvPolynomial.degreeOf_mul_eq hR0 hS10] at hdeg4
        have hle : m 4 ≤ S1.degreeOf 4 := by
          rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 4) hm
        omega
      have hRdeg : 0 < R.totalDegree := by
        by_contra h0
        exact hRirr.not_isUnit (isUnit_poly5s_iff.mpr ⟨hR0, by omega⟩)
      have hlt : S1.totalDegree < S.totalDegree := by
        rw [hSeq, MvPolynomial.totalDegree_mul_of_isDomain hR0 hS10]; omega
      obtain ⟨c, Lfac, hc0, hS1eq, hL⟩ := ih S1 hlt hS1z hS10
      refine ⟨c, R :: Lfac, hc0, ?_, fun x hx => ?_⟩
      · rw [hSeq, hS1eq, List.prod_cons]; ring
      · rcases List.mem_cons.mp hx with rfl | hmem
        · exact ⟨hRirr, hRz⟩
        · exact hL x hmem

private lemma spatialVanish5_C_mul_iff {h A_fam : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A_fam M Γ) (γ : K) {c : BaseField} (hc : c ≠ 0) (f : Poly5s) (r : ℕ) :
    spatialVanish5 M F γ (MvPolynomial.C c * f) r ↔ spatialVanish5 M F γ f r := by
  have hfold : ∀ (w : List (Fin 4)) (g : Poly5s),
      w.foldl (fun p i => MvPolynomial.pderiv i.castSucc p) (MvPolynomial.C c * g) =
        MvPolynomial.C c * w.foldl (fun p i => MvPolynomial.pderiv i.castSucc p) g := by
    intro w; induction w with
    | nil => intro g; rfl
    | cons i w ih =>
      intro g
      simp only [List.foldl_cons, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add]
      exact ih _
  constructor
  · intro h w hw
    have hm := h w hw
    rw [hfold] at hm
    have hprime : (pointKer5 (staticJetPoint5 M F γ)).IsPrime := RingHom.ker_isPrime _
    rcases hprime.mem_or_mem hm with hC | hf
    · exfalso
      exact hprime.ne_top (Ideal.eq_top_of_isUnit_mem _ hC ((isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C))
    · exact hf
  · intro h w hw
    rw [hfold]
    exact Ideal.mul_mem_left _ _ (h w hw)

/-- **Master Multi-Factor `mu(gamma)` Stratification Theorem (`stratify_mu_window6Q`):**
Given any `Window6` donor `Q` in `dense6Q M F Γ (C, A0) A1 e q0 m`, extracts its static factor
`S_Q = C c * Lfac.prod` into irreducible static factors `R ∈ Lfac`, and for any `M_cut` with
`Lfac.length * M_cut * e ≤ m < p7000`, partitions `Γ = Γ_sing ∪ Γ_mov` such that:
1. `Q_mov` (`NoStaticFactor6 Q_mov`) retains full `Window6` in
   `dense6Q M F Γ_mov (subCap5 C (rawCap5 S_Q), A0) A1 e q0 (m - (Lfac.length * M_cut) * e)`, AND
2. Every `γ ∈ Γ_sing` belongs to `Sing_{M_cut + 1}(V(R))` (`spatialVanish5 M F γ R (M_cut + 1)`)
   for SOME irreducible static factor `R ∈ Lfac`! -/
theorem stratify_mu_window6Q {h A_fam : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A_fam M Γ) {C : Cap5} {A0 A1 e q0 m g0 g1 M_cut : ℕ}
    (he : 0 < e) (hq0 : 0 < q0) (hm : m < p7000)
    (hwin : Window6 (dense6Q M F Γ (C, A0) A1 e q0 m) g0 g1) :
    ∃ (S_Q : Poly5s) (Lfac : List Poly5s) (Q_mov : Poly6),
      IsZFree5 S_Q ∧ S_Q ≠ 0 ∧ HasCap5 S_Q (rawCap5 S_Q, 0) ∧ leCap5 (rawCap5 S_Q) C ∧
      (∀ R ∈ Lfac, Irreducible R ∧ IsZFree5 R ∧ R ∣ S_Q) ∧
      NoStaticFactor6 Q_mov ∧ Q_mov ≠ 0 ∧
      ((Lfac.length * M_cut) * e ≤ m →
        ∃ (Γ_sing Γ_mov : Finset K),
          Γ_sing ∪ Γ_mov = Γ ∧ Disjoint Γ_sing Γ_mov ∧
          (∀ γ ∈ Γ_sing, ∃ R ∈ Lfac, spatialVanish5 M F γ R (M_cut + 1)) ∧
          Window6 (dense6Q M F Γ_mov (subCap5 C (rawCap5 S_Q), A0) A1 e q0
            (m - (Lfac.length * M_cut) * e)) g0 g1) := by
  obtain ⟨Q, hQ0, hQd, hQwin⟩ := hwin
  obtain ⟨S_Q, Q_mov, hSz, hS0, hmov_nsf, hmov0, hQeq⟩ := exists_static_moving_factor6 Q hQ0
  obtain ⟨_, _, hScap, hSle⟩ := static_moving_factor6_subCap5 hQ0 hQd.1 hSz hS0 hQeq
  obtain ⟨c, Lfac, hc0, hS_prod, hLfac⟩ := exists_irred_factor_list_poly5s hSz hS0
  refine ⟨S_Q, Lfac, Q_mov, hSz, hS0, hScap, hSle, fun R hR => ?_, hmov_nsf, hmov0, ?_⟩
  · exact ⟨(hLfac R hR).1, (hLfac R hR).2, by
      rw [hS_prod]; exact dvd_mul_of_dvd_right (List.dvd_prod hR) _⟩
  · intro hL_le
    let L_cut := Lfac.length * M_cut
    have hrc_le : ((L_cut + 1) - 1) * e ≤ m := by simpa [L_cut] using hL_le
    obtain ⟨_, _, hpart1, hpart2, hmov_d, hmov_win⟩ :=
      window6Q_strip_static_rcut_of_eq M F he hq0 (Nat.succ_pos L_cut) hrc_le hm hQ0 hQd hQwin hSz hS0 hQeq
    let Γ_sing := Γ.filter fun γ =>
      ∀ w : List (Fin 6), (∀ t ∈ w, t.val < 4) → w.length < L_cut + 1 →
        iterateD6 w (pack6 BaseField (Polynomial.C S_Q)) ∈ liftIdeal6 (mark6 M F γ)
    let Γ_mov := Γ.filter fun γ =>
      ∃ w : List (Fin 6), (∀ t ∈ w, t.val < 4) ∧ w.length < L_cut + 1 ∧
        iterateD6 w (pack6 BaseField (Polynomial.C S_Q)) ∉ liftIdeal6 (mark6 M F γ)
    have hsub_eq : (L_cut + 1 - 1) * e = Lfac.length * M_cut * e := by
      dsimp only [L_cut]; rw [Nat.add_sub_cancel]
    rw [hsub_eq] at hmov_d hmov_win
    refine ⟨Γ_sing, Γ_mov, hpart1, hpart2, fun γ hγ => ?_,
      ⟨Q_mov, hmov0, hmov_d, hmov_win⟩⟩
    have hSv : spatialVanish5 M F γ S_Q (L_cut + 1) :=
      (spatialVanish5_iff_iterateD6 M F γ hSz (L_cut + 1)).mpr (Finset.mem_filter.mp hγ).2
    rw [hS_prod, spatialVanish5_C_mul_iff M F γ hc0] at hSv
    have hLlt : Lfac.length * M_cut < p7000 :=
      lt_of_le_of_lt ((Nat.le_mul_of_pos_right _ he).trans hL_le) hm
    by_contra hnone
    push Not at hnone
    exact spatialVanish5_list_prod_sum M F γ Lfac (fun R hR => (hLfac R hR).2) M_cut hLlt hnone hSv

end StratifyMu

/-! ### Section 3: Split Multiplicity-Weighted `Sing_{M+1}(V(R))` Bound & `deg_W = 0` Companion -/

section SingLevelBound

private lemma lengthAt5_ne_top_of_minimalPrime {J A : Ideal Poly5s}
    (hAmin : J.IsMinimalPrime A) : LengthAt5 J A hAmin.isPrime ≠ ⊤ := by
  haveI : A.IsPrime := hAmin.isPrime
  let R_A := Localization.AtPrime A
  let JA : Ideal R_A := J.map (algebraMap Poly5s R_A)
  have hrad : JA.radical = IsLocalRing.maximalIdeal R_A := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal (I := A)]
    apply le_antisymm
    · rw [Localization.AtPrime.map_eq_maximalIdeal (I := A)]
      exact (IsLocalRing.maximalIdeal.isMaximal R_A).isPrime.radical_le_iff.mpr (by
        rw [← Localization.AtPrime.map_eq_maximalIdeal (I := A)]; exact Ideal.map_mono hAmin.1.2)
    · rw [Ideal.radical_eq_sInf]; refine le_sInf fun Q hQ => ?_
      have : Q.IsPrime := hQ.2
      have hQ_comap : (Q.comap (algebraMap Poly5s R_A)).IsPrime := hQ.2.comap _
      have hQ_le_A : Q.comap (algebraMap Poly5s R_A) ≤ A := fun x hx => by
        by_contra hxA
        have hu : IsUnit (algebraMap Poly5s R_A x) :=
          IsLocalization.map_units R_A (⟨x, hxA⟩ : A.primeCompl)
        exact hQ.2.ne_top (Ideal.eq_top_of_isUnit_mem Q hx hu)
      have hJ_le_Q : J ≤ Q.comap (algebraMap Poly5s R_A) := fun x hx =>
        hQ.1 (Ideal.mem_map_of_mem _ hx)
      exact Ideal.map_le_iff_le_comap.mpr (hAmin.2 ⟨hQ_comap, hJ_le_Q⟩ hQ_le_A)
  have hkrull : Ring.KrullDimLE 0 (R_A ⧸ JA) := Ring.krullDimLE_zero_iff.mpr fun p hp => by
    have hp_comap : (p.comap (Ideal.Quotient.mk JA)).IsPrime := hp.comap _
    have hJA_le : JA ≤ p.comap (Ideal.Quotient.mk JA) := fun x hx => by
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact p.zero_mem
    have hm_le : IsLocalRing.maximalIdeal R_A ≤ p.comap (Ideal.Quotient.mk JA) :=
      hrad ▸ hp_comap.radical_le_iff.mpr hJA_le
    have hmax : (p.comap (Ideal.Quotient.mk JA)).IsMaximal :=
      ((IsLocalRing.maximalIdeal.isMaximal R_A).eq_of_le hp_comap.ne_top hm_le) ▸
        IsLocalRing.maximalIdeal.isMaximal R_A
    refine ⟨⟨hp.ne_top, fun q hlt => ?_⟩⟩
    have hlt_c : p.comap (Ideal.Quotient.mk JA) < q.comap (Ideal.Quotient.mk JA) :=
      lt_of_le_of_ne (Ideal.comap_mono hlt.le) fun hEq => hlt.ne (by
        ext y; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact SetLike.ext_iff.mp hEq r)
    have h1 : (1 : R_A) ∈ q.comap (Ideal.Quotient.mk JA) := by
      rw [hmax.out.2 _ hlt_c]; trivial
    exact Ideal.eq_top_of_isUnit_mem q (by simpa using h1) isUnit_one
  have hart : IsArtinianRing (R_A ⧸ JA) :=
    (isArtinianRing_iff_krullDimLE_zero (R := R_A ⧸ JA)).mpr hkrull
  have hartM : IsArtinian R_A (R_A ⧸ JA) :=
    isArtinian_of_surjective_algebraMap (S := R_A) (R := R_A ⧸ JA) (M := R_A ⧸ JA)
      Ideal.Quotient.mk_surjective
  have hnoethM : IsNoetherian R_A (R_A ⧸ JA) :=
    isNoetherian_of_surjective (Ideal.Quotient.mkₐ R_A JA).toLinearMap
      (LinearMap.range_eq_top.mpr Ideal.Quotient.mk_surjective)
  exact Module.length_ne_top

private lemma exists_scalar_avoiding_primes_sing (Ps : Finset (Ideal Poly5s))
    (hPs : ∀ P ∈ Ps, P.IsPrime) (L_poly : Poly5s) :
    ∃ a : BaseField, ∀ P ∈ Ps, L_poly - MvPolynomial.C a ∉ P := by
  classical
  have huniq : ∀ P ∈ Ps, ∀ a1 a2 : BaseField,
      L_poly - MvPolynomial.C a1 ∈ P → L_poly - MvPolynomial.C a2 ∈ P → a1 = a2 := fun P hP a1 a2 h1 h2 => by
    have hdiff : MvPolynomial.C (a2 - a1) ∈ P := by
      have : MvPolynomial.C (a2 - a1) = (L_poly - MvPolynomial.C a1) - (L_poly - MvPolynomial.C a2) := by
        rw [map_sub]; ring
      rw [this]; exact Ideal.sub_mem P h1 h2
    by_contra hne
    exact (hPs P hP).ne_top (Ideal.eq_top_of_isUnit_mem P hdiff
      ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hne))).map MvPolynomial.C))
  let pick (P : Ideal Poly5s) : Finset BaseField :=
    if h : ∃ a : BaseField, L_poly - MvPolynomial.C a ∈ P then {Classical.choose h} else ∅
  let bad : Finset BaseField := Ps.biUnion pick
  have hInf : Infinite BaseField :=
    Infinite.of_injective (algebraMap L BaseField)
      ((IsFractionRing.injective (Polynomial L) BaseField).comp Polynomial.C_injective)
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset bad
  refine ⟨a, fun P hP hmem => ha (Finset.mem_biUnion.mpr ⟨P, hP, ?_⟩)⟩
  have hex : ∃ b : BaseField, L_poly - MvPolynomial.C b ∈ P := ⟨a, hmem⟩
  dsimp only [pick]; rw [dite_eq_left hex, Finset.mem_singleton]
  exact huniq P hP a (Classical.choose hex) hmem (Classical.choose_spec hex)

private lemma hasCap5BJ_lin_sub_G5 (t a : BaseField) :
    HasCap5BJ
      ((∑ j : Fin 5, MvPolynomial.C (t ^ (j : ℕ)) * MvPolynomial.X j) -
        MvPolynomial.C (t ^ 4) * G5 - MvPolynomial.C a)
      unitCap5.1 unitCap5.2.1 0 := by
  have heq : (∑ j : Fin 5, MvPolynomial.C (t ^ (j : ℕ)) * MvPolynomial.X j) -
      MvPolynomial.C (t ^ 4) * G5 - MvPolynomial.C a =
      (MvPolynomial.C (t ^ 0) * MvPolynomial.X 0 + MvPolynomial.C (t ^ 1) * MvPolynomial.X 1 +
        MvPolynomial.C (t ^ 2) * MvPolynomial.X 2 + MvPolynomial.C (t ^ 3) * MvPolynomial.X 3) -
        MvPolynomial.C a := by
    rw [Fin.sum_univ_five, G5]; simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 5).val = 3 by decide, show (4 : Fin 5).val = 4 by decide]
    ring
  rw [heq]
  have hC : ∀ c : BaseField, Box5 (MvPolynomial.C c) 3 3 0 := fun c m hm => by
    have := Finset.mem_singleton.mp (MvPolynomial.support_C_subset hm); subst this; simp
  have hCX : ∀ (c : BaseField) (i : Fin 4), Box5 (MvPolynomial.C c * MvPolynomial.X i.castSucc) 3 3 0 := by
    intro c i m hm
    have hm' : m ∈ (MvPolynomial.monomial (Finsupp.single i.castSucc 1) c).support := by
      simpa [MvPolynomial.X, MvPolynomial.C_mul_monomial] using hm
    have hmeq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm')
    subst hmeq
    fin_cases i <;> simp
  have hbox : Box5 ((MvPolynomial.C (t ^ 0) * MvPolynomial.X 0 + MvPolynomial.C (t ^ 1) * MvPolynomial.X 1 +
      MvPolynomial.C (t ^ 2) * MvPolynomial.X 2 + MvPolynomial.C (t ^ 3) * MvPolynomial.X 3) -
      MvPolynomial.C a) 3 3 0 :=
    ((((hCX _ 0).add (hCX _ 1)).add (hCX _ 2)).add (hCX _ 3)).sub (hC a)
  simpa [unitCap5] using hbox.toHasCap5BJ

private lemma isHomogeneous_Lt5 (t : BaseField) :
    (∑ j : Fin 5, MvPolynomial.C (t ^ (j : ℕ)) * MvPolynomial.X j : Poly5s).IsHomogeneous 1 := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
  exact MvPolynomial.IsHomogeneous.C_mul (MvPolynomial.isHomogeneous_X BaseField j) (t ^ (j : ℕ))

/-- **Affine Degree vs `unitCap5` Mixed Degree (`affineDegree_le_mixedDeg5_unit`):**
For ANY `dim = 2` prime ideal `A : Ideal Poly5s` containing `G5 = X 4`,
`MvPolynomial.affineDegree A ≤ mixedDeg5 cs A {2, 3}` whenever `cs 2 = cs 3 = (unitCap5, 0)`. -/
theorem affineDegree_le_mixedDeg5_unit {cs : Fin 5 → Class5}
    (hcov : CoversCoords5 cs) (hcs2 : cs 2 = (unitCap5, 0)) (hcs3 : cs 3 = (unitCap5, 0))
    {A : Ideal Poly5s} (hAp : A.IsPrime) (hG : G5 ∈ A)
    (hdim : (MvPolynomial.affineHilbertPolynomial A).natDegree = 2) :
    MvPolynomial.affineDegree A ≤ mixedDeg5 cs A {2, 3} := by
  classical
  haveI : A.IsPrime := hAp
  have hAdimLE : DimLE5 A 2 := (dimLE5_iff_hilbert_le hAp.ne_top 2).mpr (le_of_eq hdim)
  -- Cut 1: generic `t₁` non-zerodivisor on `initIdeal A`, and `a₁` avoiding `A`.
  obtain ⟨t₁, D₁, hnzd₁⟩ := exists_t2_nzd_Lt 4 A
  let L₁ : Poly5s := ∑ j : Fin 5, MvPolynomial.C (t₁ ^ (j : ℕ)) * MvPolynomial.X j
  obtain ⟨a₁, ha₁⟩ := exists_scalar_avoiding_primes_sing {A} (by simpa using hAp) L₁
  have hL1a_not : L₁ - MvPolynomial.C a₁ ∉ A := ha₁ A (Finset.mem_singleton_self A)
  let H₁ : Poly5s := L₁ - MvPolynomial.C (t₁ ^ 4) * G5 - MvPolynomial.C a₁
  have hH1_diff : H₁ - (L₁ - MvPolynomial.C a₁) = -(MvPolynomial.C (t₁ ^ 4) * G5) := by
    dsimp only [H₁]; ring
  have hH1_eq_sup : A ⊔ Ideal.span {L₁ - MvPolynomial.C a₁} = A ⊔ Ideal.span {H₁} := by
    apply le_antisymm
    · refine sup_le le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
      have h1 : L₁ - MvPolynomial.C a₁ = H₁ + MvPolynomial.C (t₁ ^ 4) * G5 := by dsimp only [H₁]; ring
      rw [h1]; exact Ideal.add_mem _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self H₁))
        (Ideal.mem_sup_left (Ideal.mul_mem_left A _ hG))
    · refine sup_le le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
      have h1 : H₁ = (L₁ - MvPolynomial.C a₁) - MvPolynomial.C (t₁ ^ 4) * G5 := by dsimp only [H₁]; ring
      rw [h1]; exact Ideal.sub_mem _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
        (Ideal.mem_sup_left (Ideal.mul_mem_left A _ hG))
  have hH1_not : H₁ ∉ A := fun hmem => hL1a_not (by
    have h1 : L₁ - MvPolynomial.C a₁ = H₁ + MvPolynomial.C (t₁ ^ 4) * G5 := by dsimp only [H₁]; ring
    rw [h1]; exact A.add_mem hmem (A.mul_mem_left _ hG))
  have hH1_reg : IsLeftRegular (Ideal.Quotient.mk A H₁) :=
    IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hH1_not)
  let A₁ : Ideal Poly5s := A ⊔ Ideal.span {L₁ - MvPolynomial.C a₁}
  have hA1_min : ∀ P ∈ A.minimalPrimes, L₁ - MvPolynomial.C a₁ ∉ P := fun P hP => by
    have hPA : P = A := le_antisymm (hP.2 ⟨hAp, le_rfl⟩ hP.1.2) hP.1.2
    rwa [hPA]
  have hA1_drop : (MvPolynomial.affineHilbertPolynomial A₁).natDegree ≤ 2 - 1 :=
    natDegree_cut_le_pred_of_not_mem_minimalPrimes5 (by decide) (le_of_eq hdim) hA1_min
  obtain ⟨hA1_dim, hdeg_le1⟩ := affineDegree_le_linear_cut_of_nzd hAp.ne_top (isHomogeneous_Lt5 t₁)
    a₁ (by rw [hdim]; exact hA1_drop) hnzd₁ (by rw [hdim]; decide)
  rw [hdim] at hA1_dim
  have hA1_dim' : (MvPolynomial.affineHilbertPolynomial A₁).natDegree = 1 := hA1_dim
  have hA1_ne_top : A₁ ≠ ⊤ := fun htop => by
    rw [htop, MvPolynomial.affineHilbertPolynomial_top, Polynomial.natDegree_zero] at hA1_dim'
    omega
  have hA1_dimLE : DimLE5 A₁ 1 := by
    rw [show A₁ = A ⊔ Ideal.span {H₁} from hH1_eq_sup]
    exact dimLE5_after_section hH1_reg hAdimLE
  have hcut1 : mixedDeg5 cs A₁ {2} ≤ mixedDeg5 cs A {2, 3} := by
    rw [show A₁ = A ⊔ Ideal.span {H₁} from hH1_eq_sup]
    have h := properCut5_poly5_BJ cs A {2} 3 (by decide) (by simpa using hAdimLE) H₁
      (by rw [hcs3]; exact hasCap5BJ_lin_sub_G5 t₁ a₁) hH1_reg
    simpa only [show insert (3 : Fin 5) ({2} : Finset (Fin 5)) = {2, 3} by decide] using h
  -- Cut 2: generic `t₂` non-zerodivisor on `initIdeal A₁`, and `a₂` avoiding `Ass(Poly5s / A₁) ∪ Min(A₁)`.
  obtain ⟨t₂, D₂, hnzd₂⟩ := exists_t2_nzd_Lt 4 A₁
  let L₂ : Poly5s := ∑ j : Fin 5, MvPolynomial.C (t₂ ^ (j : ℕ)) * MvPolynomial.X j
  have hAss_fin : (associatedPrimes Poly5s (Poly5s ⧸ A₁)).Finite :=
    associatedPrimes.finite Poly5s (Poly5s ⧸ A₁)
  let Ps : Finset (Ideal Poly5s) := hAss_fin.toFinset ∪ A₁.minimalPrimesFinset
  have hPs_prime : ∀ Q ∈ Ps, Q.IsPrime := fun Q hQ => by
    rcases Finset.mem_union.mp hQ with h1 | h2
    · exact (hAss_fin.mem_toFinset.mp h1).1
    · exact (Ideal.mem_minimalPrimesFinset.mp h2).isPrime
  have hPs_ge_A1 : ∀ Q ∈ Ps, A₁ ≤ Q := fun Q hQ => by
    rcases Finset.mem_union.mp hQ with h1 | h2
    · obtain ⟨_, x, hx⟩ := hAss_fin.mem_toFinset.mp h1
      intro r hr
      rw [hx]
      refine Ideal.le_radical ?_
      rw [Submodule.mem_colon_singleton]
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk A₁ (r * q) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (A₁.mul_mem_right q hr)
    · exact (Ideal.mem_minimalPrimesFinset.mp h2).1.2
  obtain ⟨a₂, ha₂⟩ := exists_scalar_avoiding_primes_sing Ps hPs_prime L₂
  let H₂ : Poly5s := L₂ - MvPolynomial.C (t₂ ^ 4) * G5 - MvPolynomial.C a₂
  have hG_A1 : G5 ∈ A₁ := Ideal.mem_sup_left hG
  have hH2_eq_sup : A₁ ⊔ Ideal.span {L₂ - MvPolynomial.C a₂} = A₁ ⊔ Ideal.span {H₂} := by
    apply le_antisymm
    · refine sup_le le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
      have h1 : L₂ - MvPolynomial.C a₂ = H₂ + MvPolynomial.C (t₂ ^ 4) * G5 := by dsimp only [H₂]; ring
      rw [h1]; exact Ideal.add_mem _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self H₂))
        (Ideal.mem_sup_left (Ideal.mul_mem_left A₁ _ hG_A1))
    · refine sup_le le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
      have h1 : H₂ = (L₂ - MvPolynomial.C a₂) - MvPolynomial.C (t₂ ^ 4) * G5 := by dsimp only [H₂]; ring
      rw [h1]; exact Ideal.sub_mem _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
        (Ideal.mem_sup_left (Ideal.mul_mem_left A₁ _ hG_A1))
  have hH2_not_Ps : ∀ Q ∈ Ps, H₂ ∉ Q := fun Q hQ hmem =>
    ha₂ Q hQ (by
      have h1 : L₂ - MvPolynomial.C a₂ = H₂ + MvPolynomial.C (t₂ ^ 4) * G5 := by dsimp only [H₂]; ring
      rw [h1]; exact Q.add_mem hmem (Q.mul_mem_left _ (hPs_ge_A1 Q hQ hG_A1)))
  have hH2_reg : IsLeftRegular (Ideal.Quotient.mk A₁ H₂) := fun u v huv => by
    dsimp only at huv
    have hsub0 : Ideal.Quotient.mk A₁ H₂ * (u - v) = 0 := by rw [mul_sub, huv, sub_self]
    by_contra hne
    have hzd : H₂ ∈ ⋃ Q ∈ associatedPrimes Poly5s (Poly5s ⧸ A₁), (Q : Set Poly5s) := by
      rw [biUnion_associatedPrimes_eq_zero_divisors]; exact ⟨u - v, sub_ne_zero.mpr hne, hsub0⟩
    obtain ⟨Q, hQ, hmem⟩ := Set.mem_iUnion₂.mp hzd
    exact hH2_not_Ps Q (Finset.mem_union_left _ (hAss_fin.mem_toFinset.mpr hQ)) hmem
  let A₂ : Ideal Poly5s := A₁ ⊔ Ideal.span {L₂ - MvPolynomial.C a₂}
  have hA2_drop : (MvPolynomial.affineHilbertPolynomial A₂).natDegree ≤ 1 - 1 :=
    natDegree_cut_le_pred_of_not_mem_minimalPrimes5 (by decide) (le_of_eq hA1_dim')
      (fun Q hQ => ha₂ Q (Finset.mem_union_right _ (Ideal.mem_minimalPrimesFinset.mpr hQ)))
  obtain ⟨hA2_dim0, hdeg_le2⟩ := affineDegree_le_linear_cut_of_nzd hA1_ne_top (isHomogeneous_Lt5 t₂)
    a₂ (by rw [hA1_dim']; exact hA2_drop) hnzd₂ (by rw [hA1_dim'])
  rw [hA1_dim'] at hA2_dim0
  have hA2_dimLE : DimLE5 A₂ 0 := by
    rw [show A₂ = A₁ ⊔ Ideal.span {H₂} from hH2_eq_sup]
    exact dimLE5_after_section hH2_reg hA1_dimLE
  have : Module.Finite BaseField (Poly5s ⧸ A₂) :=
    MvPolynomial.moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hA2_dim0
  have hcut2 : mixedDeg5 cs A₂ ∅ ≤ mixedDeg5 cs A₁ {2} := by
    rw [show A₂ = A₁ ⊔ Ideal.span {H₂} from hH2_eq_sup]
    have h := properCut5_poly5_BJ cs A₁ ∅ 2 (by simp) (by simpa using hA1_dimLE) H₂
      (by rw [hcs2]; exact hasCap5BJ_lin_sub_G5 t₂ a₂) hH2_reg
    simpa using h
  calc MvPolynomial.affineDegree A
      ≤ MvPolynomial.affineDegree A₁ := hdeg_le1
    _ ≤ MvPolynomial.affineDegree A₂ := hdeg_le2
    _ = (Module.finrank BaseField (Poly5s ⧸ A₂) : ℚ) := MvPolynomial.affineDegree_eq_finrank A₂
    _ = mixedDeg5 cs A₂ ∅ := (mixedDeg5_empty_eq_finrank hcov hA2_dimLE).symm
    _ ≤ mixedDeg5 cs A₁ {2} := hcut2
    _ ≤ mixedDeg5 cs A {2, 3} := hcut1

lemma level5_pderiv_of_level5 {A : Ideal Poly5s} {f : Poly5s} {M : ℕ}
    (hf : level5 A f (M + 1)) (i : Fin 4) :
    level5 A (MvPolynomial.pderiv i.castSucc f) M := fun l hl => by
  have h := hf (i :: l) (by simp; omega)
  simpa only [List.foldl_cons] using h

lemma trueWeightLT5_pderiv {R : Poly5s} {k M : ℕ} (hwt : TrueWeightLT5 R k M) (i : Fin 4) :
    TrueWeightLT5 (MvPolynomial.pderiv i.castSucc R) k M := by
  obtain ⟨R0, c, hc0, hReq, hsupp⟩ := hwt
  have hpderiv_emb : ∀ q : MvPolynomial (Fin 5) L,
      MvPolynomial.pderiv i.castSucc (embedL5 q) = embedL5 (MvPolynomial.pderiv i.castSucc q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a =>
      rw [embedL5, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, MvPolynomial.pderiv_C,
        MvPolynomial.pderiv_C, map_zero]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p j hp =>
      rw [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hp]
      congr 1
      fin_cases j <;> fin_cases i <;>
        simp [embedL5, MvPolynomial.pderiv_X, MvPolynomial.pderiv_C]
  refine ⟨MvPolynomial.pderiv i.castSucc R0, c, hc0, ?_, fun m hm => ?_⟩
  · rw [hReq, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add, hpderiv_emb]
  · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
    have hmem : m + Finsupp.single i.castSucc 1 ∈ R0.support :=
      MvPolynomial.mem_support_iff.mpr fun h0 => hm (by simp [h0])
    have hlt := hsupp _ hmem
    have hle : ∀ j : Fin 5, m j ≤ ((m + Finsupp.single i.castSucc 1 : Fin 5 →₀ ℕ) j) := fun j => by
      simp only [Finsupp.add_apply]; omega
    have h0 := Nat.mul_le_mul_left k (hle 0)
    have h1 := Nat.mul_le_mul_left (k - 1) (hle 1)
    have h2 := Nat.mul_le_mul_left (k - 2) (hle 2)
    have h3 := Nat.mul_le_mul_left (k - 3) (hle 3)
    have h4 := hle 4
    omega

lemma not_dvd_pderiv_of_deg_pos {R : Poly5s} {t : Fin 4}
    (h1 : 1 ≤ R.degreeOf t.castSucc) (hlt : R.degreeOf t.castSucc < p7000) :
    ¬ R ∣ MvPolynomial.pderiv t.castSucc R := by
  set d := R.degreeOf t.castSucc
  have hR0 : R ≠ 0 := fun h0 => by simp [d, h0] at h1
  have hpd_ne : MvPolynomial.pderiv t.castSucc R ≠ 0 := by
    have hmem_deg : ∃ m ∈ R.support, m t.castSucc = d := by
      have hne : R.support.Nonempty := MvPolynomial.support_nonempty.mpr hR0
      obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image R.support (fun u : Fin 5 →₀ ℕ => u t.castSucc) hne
      refine ⟨m, hm, le_antisymm ?_ ?_⟩
      · rw [show d = R.degreeOf t.castSucc from rfl, MvPolynomial.degreeOf_eq_sup]
        exact Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u t.castSucc) hm
      · rw [show d = R.degreeOf t.castSucc from rfl, MvPolynomial.degreeOf_eq_sup]
        exact Finset.sup_le hmax
    obtain ⟨m, hm, hmd⟩ := hmem_deg
    let m' := m - Finsupp.single t.castSucc 1
    have hm_eq : m' + Finsupp.single t.castSucc 1 = m := by
      ext j; by_cases hj : j = t.castSucc
      · subst hj; simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      · simp [m', hj]
    intro h0
    have hc := congrArg (fun p => p.coeff m') h0
    rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero, hm_eq] at hc
    have hm'd : m' t.castSucc + 1 = d := by
      have := congrArg (fun u : Fin 5 →₀ ℕ => u t.castSucc) hm_eq
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this; omega
    have hcast : ((m' t.castSucc : BaseField) + 1) = ((d : ℕ) : BaseField) := by
      rw [← hm'd]; push_cast; rfl
    rw [hcast] at hc
    have hcoeff_ne : R.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    have hd_ne : ((d : ℕ) : BaseField) ≠ 0 := natCast_ne_zero_baseField (by omega) hlt
    exact mul_ne_zero hcoeff_ne hd_ne hc
  have hdeg_lt : (MvPolynomial.pderiv t.castSucc R).degreeOf t.castSucc < d := by
    rw [MvPolynomial.degreeOf_eq_sup]
    rw [Finset.sup_lt_iff (by omega : 0 < d)]
    intro (m : Fin 5 →₀ ℕ) hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
    have hmem : m + Finsupp.single t.castSucc 1 ∈ R.support :=
      MvPolynomial.mem_support_iff.mpr fun h0 => hm (by simp [h0])
    have hle : ((m + Finsupp.single t.castSucc 1 : Fin 5 →₀ ℕ) t.castSucc) ≤ d := by
      rw [show d = R.degreeOf t.castSucc from rfl, MvPolynomial.degreeOf_eq_sup]
      exact Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u t.castSucc) hmem
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
  rintro ⟨Q, hQ⟩
  have hQ0 : Q ≠ 0 := fun h0 => hpd_ne (by rw [hQ, h0, mul_zero])
  rw [hQ, MvPolynomial.degreeOf_mul_eq hR0 hQ0] at hdeg_lt
  omega

/-- **Split Multiplicity-Weighted `Sing_{M+1}(V(R))` Bound (`card_sing_level_le`):**
For ANY irreducible static `R` (`1 ≤ R.degreeOf 3`) with chamber cap `P`, derivative cap `Q`
for `R_W = pderiv 3 R`, and `1 ≤ M` (`2 * M + 1 < p7000`):
`(|Γ ∩ Sing_{M+1}(V(R))| : ℚ) ≤ total5Bad P Q k + (4 * k + 2) * MV4 P Q P P + total5GoodWeighted P Q k / ((M + 1) * M)`.
Eliminates the `9x` `MV4 P Q unitCap5 unitCap5` inflation of `total5Weighted` and closes
`Lo` (`¬ level5 A R (M + 1)`) components via their missing order-`≤ M` spatial derivative! -/
theorem card_sing_level_le {h_cap T : ℕ} {u del} (M_mod : P1.ModelAt h_cap u del)
    {Γ : Finset K} (F : P1.FamilyAt T M_mod Γ)
    (hT_lt : n7000 + 2 * (b7000 + M_mod.overhead.toNat) < 3 * T)
    (hkT : b7000 + M_mod.overhead.toNat < T)
    (h2Tk : 2 * (T - (b7000 + M_mod.overhead.toNat)) ≤ b7000 + M_mod.overhead.toNat)
    (hkp : b7000 + M_mod.overhead.toNat < p7000)
    {P Q : Cap5} (hChP : Chamber5 P) (hChQ : Chamber5 Q)
    (hBp : P.1 < p7000) (hL_bound : MV4 P Q unitCap5 unitCap5 < (p7000 : ℚ))
    {R : Poly5s} (hRirr : Irreducible R) (hRcap : HasCap5 R (P, 0))
    (hRW : 1 ≤ R.degreeOf 3)
    (hQcap : HasCap5 (MvPolynomial.pderiv 3 R) (Q, 0))
    (hwtR : TrueWeightLT5 R (b7000 + M_mod.overhead.toNat) p7000)
    {M : ℕ} (hM1 : 1 ≤ M) (hMp : 2 * M + 1 < p7000) :
    ((Γ.filter fun γ => spatialVanish5 M_mod F γ R (M + 1)).card : ℚ) ≤
      total5Bad P Q (b7000 + M_mod.overhead.toNat) +
        (4 * ((b7000 + M_mod.overhead.toNat : ℕ) : ℚ) + 2) * MV4 P Q P P +
        total5GoodWeighted P Q (b7000 + M_mod.overhead.toNat) / (((M + 1) * M : ℕ) : ℚ) := by
  classical
  set k := b7000 + M_mod.overhead.toNat
  let R_W : Poly5s := MvPolynomial.pderiv 3 R
  let Γ_sing : Finset K := Γ.filter fun γ => spatialVanish5 M_mod F γ R (M + 1)
  have hRZ : IsZFree5 R := isZFree5_of_hasCap5 hRcap
  have hRWZ : IsZFree5 R_W := isZFree5_of_hasCap5 hQcap
  have hRdeg3_lt : R.degreeOf 3 < p7000 := by
    have hle : R.degreeOf 3 ≤ P.1 := by
      rw [MvPolynomial.degreeOf_eq_sup]
      refine Finset.sup_le fun m hm => ?_
      have h5 := hRcap m hm; simp only [Support5Cap, Set.mem_ofPred_eq] at h5; omega
    omega
  have hndvd : ¬ R ∣ R_W := not_dvd_pderiv_of_deg_pos (t := 3) hRW hRdeg3_lt
  have hwtRW : TrueWeightLT5 R_W k p7000 := trueWeightLT5_pderiv hwtR 3
  have honR : ∀ γ ∈ Γ_sing, MvPolynomial.eval (staticJetPoint5 M_mod F γ) R = 0 := fun γ hγ => by
    have h0 := (Finset.mem_filter.mp hγ).2 [] (by simp)
    exact RingHom.mem_ker.mp h0
  have honRW : ∀ γ ∈ Γ_sing, MvPolynomial.eval (staticJetPoint5 M_mod F γ) R_W = 0 := fun γ hγ => by
    have h1 := (Finset.mem_filter.mp hγ).2 [3] (by simp; omega)
    exact RingHom.mem_ker.mp h1
  have hRBJ : HasCap5BJ R P.1 P.2.1 0 := fun m hm => Support5Cap_subset_BJ _ _ _ _ _ (hRcap m hm)
  have hQBJ : HasCap5BJ R_W Q.1 Q.2.1 0 := fun m hm => Support5Cap_subset_BJ _ _ _ _ _ (hQcap m hm)
  obtain ⟨hb1, hj3⟩ := one_le_B_and_three_le_J_of_degW_pos hRBJ hRW
  -- Degenerate case `P.1 = 1`: `R_W = pderiv 3 R` is a nonzero constant, so `Γ_sing = ∅`!
  by_cases hP1_le1 : P.1 ≤ 1
  · have hemp : Γ_sing = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro γ hγ
      have hRW_ne : R_W ≠ 0 := fun h0 => hndvd (h0 ▸ dvd_zero R)
      have htd0 : R_W.totalDegree = 0 := by
        change R_W.support.sup (fun m : Fin 5 →₀ ℕ => m.sum fun _ e => e) = 0
        apply Nat.eq_zero_of_le_zero
        refine Finset.sup_le fun m hm => ?_
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
        have hmem : m + Finsupp.single 3 1 ∈ R.support :=
          MvPolynomial.mem_support_iff.mpr fun h0 => hm (by simp [h0])
        have h5 := hRcap _ hmem
        simp only [Support5Cap, Set.mem_ofPred_eq, Finsupp.add_apply, Finsupp.single_apply,
          Fin.reduceEq, ite_false, ite_true] at h5
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_five]
        change m 0 + m 1 + m 2 + m 3 + m 4 ≤ 0; omega
      have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd0
      have hc0 : R_W.coeff 0 ≠ 0 := fun h => hRW_ne (hC.trans (by rw [h, map_zero]))
      have hev := honRW γ hγ
      rw [hC, MvPolynomial.eval_C] at hev
      exact hc0 hev
    change (Γ_sing.card : ℚ) ≤ _
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    have hnn1 : 0 ≤ MV4 P Q P P := MV4_nonneg hChP hChQ hChP hChP
    have hnn2 : 0 ≤ MV4 P Q (addCap5 P Q) P := MV4_nonneg hChP hChQ (chamber5_add hChP hChQ) hChP
    have hnn3 : 0 ≤ MV4 P Q GraphSurface2InA4.ray5 P :=
      MV4_nonneg hChP hChQ GraphSurface2InA4.chamber5_ray5 hChP
    have hbad_nn : 0 ≤ total5Bad P Q k := by unfold total5Bad; positivity
    have hgood_nn : 0 ≤ total5GoodWeighted P Q k := by
      unfold total5GoodWeighted GraphSurface2InA4.mix5; positivity
    positivity
  have hP1_ge2 : 2 ≤ P.1 := by omega
  obtain ⟨Γ_bad, Γ_good, hsplit, hbad_le, hgood_wt⟩ :=
    graph_surface2_in_A4_split_weighted M_mod F hT_lt hkT h2Tk hkp hChP hChQ hBp hL_bound
      hRirr hndvd hRcap hQcap hRW hwtR hwtRW (Finset.filter_subset _ _) honR honRW
  change Γ_sing = Γ_bad ∪ Γ_good at hsplit
  have hgood_sub : Γ_good ⊆ Γ_sing := by rw [hsplit]; exact Finset.subset_union_right
  obtain ⟨hdimCI, _, hCI_dim2, hCI_deg, _⟩ := staticCI5_dim_and_mixedDeg hRirr hRZ hRWZ hndvd
  let As := (staticCI5 R R_W).minimalPrimesFinset
  let As_hi := As.filter fun A => level5 A R (M + 1)
  let As_lo := As.filter fun A => ¬ level5 A R (M + 1)
  let cs_P : Fin 5 → Class5 := ![(P, 0), (Q, 0), (P, 0), (P, 0), UClass5]
  let cs_u : Fin 5 → Class5 := ![(P, 0), (Q, 0), (unitCap5, 0), (unitCap5, 0), UClass5]
  have hChU : Chamber5 UClass5.1 := by simp [Chamber5, UClass5, zeroCap5]
  have hcsP_ch : ∀ i, Chamber5 (cs_P i).1 := fun i => by
    fin_cases i <;> [exact hChP; exact hChQ; exact hChP; exact hChP; exact hChU]
  have hcsu_ch : ∀ i, Chamber5 (cs_u i).1 := fun i => by
    fin_cases i <;> [exact hChP; exact hChQ; exact chamber5_unit; exact chamber5_unit; exact hChU]
  have hcsP_cov : CoversCoords5 cs_P :=
    ⟨⟨0, by simpa [cs_P] using hb1⟩, ⟨0, by simpa [cs_P] using hb1, by simp [cs_P]; omega⟩,
      ⟨0, by simpa [cs_P] using hb1, by simp [cs_P]; omega⟩,
      ⟨0, by simpa [cs_P] using hb1, by simpa [cs_P] using hj3⟩, ⟨4, by simp [cs_P, UClass5]⟩⟩
  have hcsu_cov : CoversCoords5 cs_u :=
    ⟨⟨2, by simp [cs_u, unitCap5]⟩, ⟨2, by simp [cs_u, unitCap5], by simp [cs_u, unitCap5]⟩,
      ⟨2, by simp [cs_u, unitCap5], by simp [cs_u, unitCap5]⟩,
      ⟨2, by simp [cs_u, unitCap5], by simp [cs_u, unitCap5]⟩, ⟨4, by simp [cs_u, UClass5]⟩⟩
  have hG5_U : HasCap5BJ G5 UClass5.1.1 UClass5.1.2.1 UClass5.2 := fun m hm => by
    rw [G5, MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm
    simp [Support5BJ, UClass5, zeroCap5]
  have hCI_P : mixedDeg5 cs_P (staticCI5 R R_W) {2, 3} ≤ MV4 P Q P P := by
    have h1 := hCI_deg cs_P hcsP_ch hRBJ hQBJ hG5_U
    have hI5 : I5 (P, 0) (Q, 0) (P, 0) (P, 0) UClass5 = MV4 P Q P P := by simp [I5, UClass5, zeroCap5]
    simpa [cs_P, hI5] using h1
  have hCI_u : mixedDeg5 cs_u (staticCI5 R R_W) {2, 3} ≤ MV4 P Q unitCap5 unitCap5 := by
    have h1 := hCI_deg cs_u hcsu_ch hRBJ hQBJ hG5_U
    have hI5 : I5 (P, 0) (Q, 0) (unitCap5, 0) (unitCap5, 0) UClass5 = MV4 P Q unitCap5 unitCap5 := by
      simp [I5, UClass5, zeroCap5]
    simpa [cs_u, hI5] using h1
  have hsum_P : ∑ A ∈ As, mixedDeg5 cs_P A {2, 3} ≤ MV4 P Q P P := by
    have hcyc := cycleComparison5_poly5 cs_P hcsP_cov (staticCI5 R R_W) {2, 3} (by simpa using hdimCI)
      As id (fun _ => 1) (Set.injOn_id _) (fun A hA =>
        ⟨Ideal.mem_minimalPrimesFinset.mp hA,
          one_le_lengthAt5 (Ideal.mem_minimalPrimesFinset.mp hA).isPrime
            (Ideal.mem_minimalPrimesFinset.mp hA).1.2⟩)
    simp only [id_eq, Nat.cast_one, one_mul] at hcyc
    exact hcyc.trans hCI_P
  have hsum_u : ∑ A ∈ As, mixedDeg5 cs_u A {2, 3} ≤ MV4 P Q unitCap5 unitCap5 := by
    have hcyc := cycleComparison5_poly5 cs_u hcsu_cov (staticCI5 R R_W) {2, 3} (by simpa using hdimCI)
      As id (fun _ => 1) (Set.injOn_id _) (fun A hA =>
        ⟨Ideal.mem_minimalPrimesFinset.mp hA,
          one_le_lengthAt5 (Ideal.mem_minimalPrimesFinset.mp hA).isPrime
            (Ideal.mem_minimalPrimesFinset.mp hA).1.2⟩)
    simp only [id_eq, Nat.cast_one, one_mul] at hcyc
    exact hcyc.trans hCI_u
  have hcov_good : Γ_good ⊆ As.biUnion fun A =>
      Γ_good.filter fun γ => A ≤ pointKer5 (staticJetPoint5 M_mod F γ) := fun γ hγ => by
    have hCI_le : staticCI5 R R_W ≤ pointKer5 (staticJetPoint5 M_mod F γ) := by
      rw [staticCI5, Ideal.span_le]
      rintro f (rfl | rfl | rfl)
      · exact RingHom.mem_ker.mpr (honR γ (hgood_sub hγ))
      · exact RingHom.mem_ker.mpr (honRW γ (hgood_sub hγ))
      · exact RingHom.mem_ker.mpr (by simp [G5, staticJetPoint5, polyJetPoint5])
    haveI : (pointKer5 (staticJetPoint5 M_mod F γ)).IsPrime := RingHom.ker_isPrime _
    obtain ⟨A, hAmin, hApt⟩ := Ideal.exists_minimalPrimes_le hCI_le
    exact Finset.mem_biUnion.mpr ⟨A, Ideal.mem_minimalPrimesFinset.mpr hAmin,
      Finset.mem_filter.mpr ⟨hγ, hApt⟩⟩
  have hgood_split : (Γ_good.card : ℚ) ≤
      (∑ A ∈ As_lo, ((Γ_good.filter fun γ => A ≤ pointKer5 (staticJetPoint5 M_mod F γ)).card : ℚ)) +
      (∑ A ∈ As_hi, ((Γ_good.filter fun γ => A ≤ pointKer5 (staticJetPoint5 M_mod F γ)).card : ℚ)) := by
    have h1 : (Γ_good.card : ℚ) ≤
        ∑ A ∈ As, ((Γ_good.filter fun γ => A ≤ pointKer5 (staticJetPoint5 M_mod F γ)).card : ℚ) := by
      exact_mod_cast (Finset.card_le_card hcov_good).trans Finset.card_biUnion_le
    have h2 := (Finset.sum_filter_add_sum_filter_not As (fun A => level5 A R (M + 1))
      (fun A => ((Γ_good.filter fun γ => A ≤ pointKer5 (staticJetPoint5 M_mod F γ)).card : ℚ))).symm
    dsimp only [As_hi, As_lo]; linarith
  -- Bound `As_lo`: cut each `A ∈ As_lo` by its missing order-`≤ M` spatial derivative `D_A ∉ A`.
  have hlo_bound : ∑ A ∈ As_lo,
      ((Γ_good.filter fun γ => A ≤ pointKer5 (staticJetPoint5 M_mod F γ)).card : ℚ) ≤
      (4 * (k : ℚ) + 2) * MV4 P Q P P := by
    have hterm : ∀ A ∈ As_lo,
        ((Γ_good.filter fun γ => A ≤ pointKer5 (staticJetPoint5 M_mod F γ)).card : ℚ) ≤
          (4 * (k : ℚ) + 2) * mixedDeg5 cs_P A {2, 3} := by
      intro A hAlo
      have hA : A ∈ As := (Finset.mem_filter.mp hAlo).1
      have hnot_lvl : ¬ level5 A R (M + 1) := (Finset.mem_filter.mp hAlo).2
      unfold level5 at hnot_lvl; push Not at hnot_lvl
      obtain ⟨l, hllen, hD_not⟩ := hnot_lvl
      let D := l.foldl (fun p i => MvPolynomial.pderiv i.castSucc p) R
      have hD_cap : HasCap5BJ D P.1 P.2.1 0 := by
        have hcap_fold : ∀ (w : List (Fin 4)) (f : Poly5s),
            HasCap5 f (P, 0) → HasCap5 (w.foldl (fun p i => MvPolynomial.pderiv i.castSucc p) f) (P, 0) := by
          intro w; induction w with
          | nil => intro f hf; exact hf
          | cons i w ih => intro f hf; exact ih _ (hasCap5_pderiv hf i.castSucc)
        exact fun m hm => Support5Cap_subset_BJ _ _ _ _ _ (hcap_fold l R hRcap m hm)
      have hAmin := Ideal.mem_minimalPrimesFinset.mp hA
      haveI : A.IsPrime := hAmin.isPrime
      have hAdim := hCI_dim2 A hAmin
      have hAdimLE : DimLE5 A 2 := (dimLE5_iff_hilbert_le hAmin.isPrime.ne_top 2).mpr (le_of_eq hAdim)
      have hGA : G5 ∈ A := hAmin.1.2 (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
      have hRA : R ∈ A := hAmin.1.2 (Ideal.subset_span (Set.mem_insert _ _))
      let ΓA := Γ_good.filter fun γ => A ≤ pointKer5 (staticJetPoint5 M_mod F γ)
      let J := A ⊔ Ideal.span {D}
      let Ts := J.minimalPrimesFinset
      have hcovA : ΓA ⊆ Ts.biUnion fun C => ΓA.filter fun γ => C ≤ pointKer5 (staticJetPoint5 M_mod F γ) := fun γ hγ => by
        have hγg := (Finset.mem_filter.mp hγ).1
        have hγA := (Finset.mem_filter.mp hγ).2
        have hγD : D ∈ pointKer5 (staticJetPoint5 M_mod F γ) :=
          (Finset.mem_filter.mp (hgood_sub hγg)).2 l hllen
        have hJle : J ≤ pointKer5 (staticJetPoint5 M_mod F γ) :=
          sup_le hγA ((Ideal.span_singleton_le_iff_mem _).mpr hγD)
        haveI : (pointKer5 (staticJetPoint5 M_mod F γ)).IsPrime := RingHom.ker_isPrime _
        obtain ⟨C, hCm, hCpt⟩ := Ideal.exists_minimalPrimes_le hJle
        exact Finset.mem_biUnion.mpr ⟨C, Ideal.mem_minimalPrimesFinset.mpr hCm, Finset.mem_filter.mpr ⟨hγ, hCpt⟩⟩
      have hcardA : (ΓA.card : ℚ) ≤
          ∑ C ∈ Ts, ((ΓA.filter fun γ => C ≤ pointKer5 (staticJetPoint5 M_mod F γ)).card : ℚ) := by
        exact_mod_cast (Finset.card_le_card hcovA).trans Finset.card_biUnion_le
      have hdiv := divisorBound5_poly5_BJ cs_P hcsP_cov A {3} 2 hAmin.isPrime (by decide)
        (by simpa using hAdimLE) D (by simpa [cs_P] using hD_cap) hD_not Ts id (fun _ => 1)
        (Set.injOn_id _) (fun C hC =>
          ⟨Ideal.mem_minimalPrimesFinset.mp hC,
            one_le_lengthAt5 (Ideal.mem_minimalPrimesFinset.mp hC).isPrime
              (Ideal.mem_minimalPrimesFinset.mp hC).1.2⟩)
      simp only [id_eq, Nat.cast_one, one_mul] at hdiv
      refine hcardA.trans ?_
      calc ∑ C ∈ Ts, ((ΓA.filter fun γ => C ≤ pointKer5 (staticJetPoint5 M_mod F γ)).card : ℚ)
          ≤ ∑ C ∈ Ts, (4 * (k : ℚ) + 2) * curveDeg5 C (P, 0) := by
            refine Finset.sum_le_sum fun C hC => ?_
            have hCm := Ideal.mem_minimalPrimesFinset.mp hC
            have hCdim : (MvPolynomial.affineHilbertPolynomial C).natDegree = 1 := by
              have := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hD_not hCm; omega
            have hCdimLE : DimLE5 C 1 := (dimLE5_iff_hilbert_le hCm.isPrime.ne_top 1).mpr (le_of_eq hCdim)
            have hCnd0 : ¬ DimLE5 C 0 := fun h0 => by
              have := (dimLE5_iff_hilbert_le hCm.isPrime.ne_top 0).mp h0; omega
            exact static_curve_count_A4 M_mod F hT_lt hkT hkp hCm.isPrime hCdimLE hCnd0
              (hCm.1.2 (Ideal.mem_sup_left hGA)) hChP hb1 hj3 hBp hRirr.ne_zero
              (hCm.1.2 (Ideal.mem_sup_left hRA)) hRBJ
              ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans (hgood_sub.trans (Finset.filter_subset _ _))))
              (staticJetPoint5 M_mod F) (fun _ _ _ _ _ => rfl)
              (fun γ hγ => (Finset.mem_filter.mp hγ).2)
        _ = (4 * (k : ℚ) + 2) * ∑ C ∈ Ts, curveDeg5 C (P, 0) := (Finset.mul_sum _ _ _).symm
        _ = (4 * (k : ℚ) + 2) * ∑ C ∈ Ts, mixedDeg5 cs_P C {3} := by
            congr 1; refine Finset.sum_congr rfl fun C hC => ?_
            have hCm := Ideal.mem_minimalPrimesFinset.mp hC
            have hCdim : (MvPolynomial.affineHilbertPolynomial C).natDegree = 1 := by
              have := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hD_not hCm; omega
            have hCdimLE : DimLE5 C 1 := (dimLE5_iff_hilbert_le hCm.isPrime.ne_top 1).mpr (le_of_eq hCdim)
            symm
            rw [mixedDeg5_curve_eq_curveDeg5_at hCdimLE hcsP_ch (i := 3)
              (by
                have h0 : (0 : Fin 5) ∈ Finset.univ.erase (3 : Fin 5) := by decide
                have h2 : (2 : Fin 5) ∈ Finset.univ.erase (3 : Fin 5) := by decide
                have hsub : ({0, 2} : Finset (Fin 5)) ⊆ Finset.univ.erase (3 : Fin 5) := by
                  intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx2
                  · exact h0
                  · rw [Finset.mem_singleton.mp hx2]; exact h2
                have hsum := Finset.sum_le_sum_of_subset (f := fun j => (cs_P j).1.1) hsub
                rw [Finset.sum_pair (by decide : (0 : Fin 5) ≠ 2)] at hsum
                change P.1 + P.1 ≤ _ at hsum; omega)
              (by
                have h0 : (0 : Fin 5) ∈ Finset.univ.erase (3 : Fin 5) := by decide
                have hle := Finset.single_le_sum (f := fun j => (cs_P j).1.2.1) (fun _ _ => Nat.zero_le _) h0
                simpa [cs_P] using hj3.trans hle)
              (by
                have h4 : (4 : Fin 5) ∈ Finset.univ.erase (3 : Fin 5) := by decide
                have hle := Finset.single_le_sum (f := fun j => (cs_P j).2) (fun _ _ => Nat.zero_le _) h4
                simpa [cs_P, UClass5] using hle)]
            rfl
        _ ≤ (4 * (k : ℚ) + 2) * mixedDeg5 cs_P A {2, 3} := by
            exact mul_le_mul_of_nonneg_left (by simpa [show insert (2 : Fin 5) ({3} : Finset (Fin 5)) = {2, 3} by decide] using hdiv) (by positivity)
    have hP_sub : ∑ A ∈ As_lo, mixedDeg5 cs_P A {2, 3} ≤ ∑ A ∈ As, mixedDeg5 cs_P A {2, 3} :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun A hA _ =>
        mixedDeg5_nonneg cs_P A {2, 3}
          ((dimLE5_iff_hilbert_le (Ideal.mem_minimalPrimesFinset.mp hA).isPrime.ne_top 2).mpr
            (le_of_eq (hCI_dim2 A (Ideal.mem_minimalPrimesFinset.mp hA))))
    calc ∑ A ∈ As_lo, ((Γ_good.filter fun γ => A ≤ pointKer5 (staticJetPoint5 M_mod F γ)).card : ℚ)
        ≤ ∑ A ∈ As_lo, (4 * (k : ℚ) + 2) * mixedDeg5 cs_P A {2, 3} := Finset.sum_le_sum hterm
      _ = (4 * (k : ℚ) + 2) * ∑ A ∈ As_lo, mixedDeg5 cs_P A {2, 3} := (Finset.mul_sum _ _ _).symm
      _ ≤ (4 * (k : ℚ) + 2) * MV4 P Q P P :=
          mul_le_mul_of_nonneg_left (hP_sub.trans hsum_P) (by positivity)
  -- Bound `As_hi`: every `A ∈ As_hi` has `weight5 ≥ (M + 1) * M` via `lengthAt5_ge_mul_of_level`!
  have hhi_bound : ∑ A ∈ As_hi,
      ((Γ_good.filter fun γ => A ≤ pointKer5 (staticJetPoint5 M_mod F γ)).card : ℚ) ≤
      total5GoodWeighted P Q k / (((M + 1) * M : ℕ) : ℚ) := by
    have hMpos : (0 : ℚ) < (((M + 1) * M : ℕ) : ℚ) := by positivity
    rw [le_div_iff₀' hMpos, Finset.mul_sum]
    have hterm : ∀ A ∈ As_hi,
        (((M + 1) * M : ℕ) : ℚ) *
          ((Γ_good.filter fun γ => A ≤ pointKer5 (staticJetPoint5 M_mod F γ)).card : ℚ) ≤
          (weight5 (staticCI5 R R_W) A : ℚ) *
            ((Γ_good.filter fun γ => A ≤ pointKer5 (staticJetPoint5 M_mod F γ)).card : ℚ) := by
      intro A hAhi
      have hA : A ∈ As := (Finset.mem_filter.mp hAhi).1
      have hlvlR : level5 A R (M + 1) := (Finset.mem_filter.mp hAhi).2
      have hAmin := Ideal.mem_minimalPrimesFinset.mp hA
      have hAdim := hCI_dim2 A hAmin
      have hGA : G5 ∈ A := hAmin.1.2 (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
      have hAdeg_le : MvPolynomial.affineDegree A ≤ MV4 P Q unitCap5 unitCap5 := by
        have h1 := affineDegree_le_mixedDeg5_unit hcsu_cov rfl rfl hAmin.isPrime hGA hAdim
        have hnn : ∀ B ∈ As, 0 ≤ mixedDeg5 cs_u B {2, 3} := fun B hB =>
          mixedDeg5_nonneg cs_u B {2, 3}
            ((dimLE5_iff_hilbert_le (Ideal.mem_minimalPrimesFinset.mp hB).isPrime.ne_top 2).mpr
              (le_of_eq (hCI_dim2 B (Ideal.mem_minimalPrimesFinset.mp hB))))
        exact h1.trans ((Finset.single_le_sum hnn hA).trans hsum_u)
      have hlen_ge : (((M + 1) * M : ℕ) : ℕ∞) ≤ LengthAt5 (staticCI5 R R_W) A hAmin.isPrime :=
        lengthAt5_ge_mul_of_level hAmin.isPrime hGA hAdim (hAdeg_le.trans_lt hL_bound)
          hlvlR (level5_pderiv_of_level5 hlvlR 3) (by omega)
      have hfin := lengthAt5_ne_top_of_minimalPrime hAmin
      have hwt_ge : (M + 1) * M ≤ weight5 (staticCI5 R R_W) A := by
        rw [weight5_eq hAmin.isPrime]
        cases e : LengthAt5 (staticCI5 R R_W) A hAmin.isPrime with
        | top => exact (hfin e).elim
        | coe n =>
          rw [e] at hlen_ge
          exact_mod_cast hlen_ge
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hwt_ge) (Nat.cast_nonneg _)
    have hsub_sum : ∑ A ∈ As_hi,
        (weight5 (staticCI5 R R_W) A : ℚ) *
          ((Γ_good.filter fun γ => A ≤ pointKer5 (staticJetPoint5 M_mod F γ)).card : ℚ) ≤
        ∑ A ∈ As,
          (weight5 (staticCI5 R R_W) A : ℚ) *
            ((Γ_good.filter fun γ => A ≤ pointKer5 (staticJetPoint5 M_mod F γ)).card : ℚ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
    exact (Finset.sum_le_sum hterm).trans (hsub_sum.trans hgood_wt)
  have hcard_union : (Γ_sing.card : ℚ) ≤ (Γ_bad.card : ℚ) + (Γ_good.card : ℚ) := by
    rw [hsplit]; exact_mod_cast Finset.card_union_le Γ_bad Γ_good
  linarith

/-- Same-cap specialization of `card_sing_level_le` (`Q := P`). -/
theorem card_sing_level_le_sameCap {h_cap T : ℕ} {u del} (M_mod : P1.ModelAt h_cap u del)
    {Γ : Finset K} (F : P1.FamilyAt T M_mod Γ)
    (hT_lt : n7000 + 2 * (b7000 + M_mod.overhead.toNat) < 3 * T)
    (hkT : b7000 + M_mod.overhead.toNat < T)
    (h2Tk : 2 * (T - (b7000 + M_mod.overhead.toNat)) ≤ b7000 + M_mod.overhead.toNat)
    (hkp : b7000 + M_mod.overhead.toNat < p7000)
    {P : Cap5} (hChP : Chamber5 P)
    (hBp : P.1 < p7000) (hL_bound : MV4 P P unitCap5 unitCap5 < (p7000 : ℚ))
    {R : Poly5s} (hRirr : Irreducible R) (hRcap : HasCap5 R (P, 0))
    (hRW : 1 ≤ R.degreeOf 3)
    (hwtR : TrueWeightLT5 R (b7000 + M_mod.overhead.toNat) p7000)
    {M : ℕ} (hM1 : 1 ≤ M) (hMp : 2 * M + 1 < p7000) :
    ((Γ.filter fun γ => spatialVanish5 M_mod F γ R (M + 1)).card : ℚ) ≤
      total5Bad P P (b7000 + M_mod.overhead.toNat) +
        (4 * ((b7000 + M_mod.overhead.toNat : ℕ) : ℚ) + 2) * MV4 P P P P +
        total5GoodWeighted P P (b7000 + M_mod.overhead.toNat) / (((M + 1) * M : ℕ) : ℚ) :=
  card_sing_level_le M_mod F hT_lt hkT h2Tk hkp hChP hChP hBp hL_bound hRirr hRcap hRW
    (hasCap5_pderiv hRcap 3) hwtR hM1 hMp

private lemma isLeftRegular_X3_mod_staticCI5 {R S' : Poly5s}
    (hR3 : IsFree5 3 R) (hS3 : IsFree5 3 S') :
    IsLeftRegular (Ideal.Quotient.mk (staticCI5 R S') (MvPolynomial.X (3 : Fin 5))) := by
  let σ : Equiv.Perm (Fin 5) := Equiv.swap (0 : Fin 5) (3 : Fin 5)
  let φ : Poly5s ≃ₐ[BaseField] Polynomial (MvPolynomial (Fin 4) BaseField) :=
    (MvPolynomial.renameEquiv BaseField σ).trans (MvPolynomial.finSuccEquiv BaseField 4)
  have hφX3 : φ (MvPolynomial.X 3) = Polynomial.X := by
    dsimp only [φ]
    rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
    have hσ3 : σ 3 = 0 := Equiv.swap_apply_right 0 3
    rw [hσ3, MvPolynomial.finSuccEquiv_X_zero]
  have hφ_const : ∀ g : Poly5s, IsFree5 3 g → φ g = Polynomial.C ((φ g).coeff 0) := by
    intro g hg
    have hmono : ∀ (m : Fin 5 →₀ ℕ) (c : BaseField), m 3 = 0 →
        ∃ q : MvPolynomial (Fin 4) BaseField, φ (MvPolynomial.monomial m c) = Polynomial.C q := by
      intro m c hm3
      rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
        Fin.prod_univ_five, hm3, pow_zero, mul_one]
      have hC : φ (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
        dsimp only [φ]; rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C]
        exact (MvPolynomial.finSuccEquiv BaseField 4).commutes c
      have hXi : ∀ i : Fin 5, i ≠ 3 → ∃ j : Fin 4, φ (MvPolynomial.X i) = Polynomial.C (MvPolynomial.X j) := by
        intro i hi
        have hσne : σ i ≠ 0 := fun h0 => hi (σ.injective (h0.trans (Equiv.swap_apply_right 0 3).symm))
        obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hσne
        refine ⟨j, ?_⟩
        dsimp only [φ]; rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
          ← hj, MvPolynomial.finSuccEquiv_X_succ]
      obtain ⟨j0, hj0⟩ := hXi 0 (by decide)
      obtain ⟨j1, hj1⟩ := hXi 1 (by decide)
      obtain ⟨j2, hj2⟩ := hXi 2 (by decide)
      obtain ⟨j4, hj4⟩ := hXi 4 (by decide)
      refine ⟨MvPolynomial.C c * (MvPolynomial.X j0 ^ m 0 * MvPolynomial.X j1 ^ m 1 *
        MvPolynomial.X j2 ^ m 2 * MvPolynomial.X j4 ^ m 4), ?_⟩
      simp only [map_mul, map_pow, hC, hj0, hj1, hj2, hj4]
    have htot : ∃ q : MvPolynomial (Fin 4) BaseField, φ g = Polynomial.C q := by
      have hg_sum : φ g = ∑ m ∈ g.support, φ (MvPolynomial.monomial m (g.coeff m)) := by
        conv_lhs => rw [MvPolynomial.as_sum g]
        rw [map_sum]
      have hall : ∀ m ∈ g.support, ∃ q, φ (MvPolynomial.monomial m (g.coeff m)) = Polynomial.C q :=
        fun m hm => hmono m (g.coeff m) (hg m hm)
      choose! q hq using hall
      refine ⟨∑ m ∈ g.support, q m, ?_⟩
      rw [hg_sum, map_sum]; exact Finset.sum_congr rfl hq
    obtain ⟨q, hq⟩ := htot
    rw [hq, Polynomial.coeff_C_zero]
  have hG3 : IsFree5 3 G5 := isFree5_X_of_ne (by decide)
  have hφR := hφ_const R hR3
  have hφS := hφ_const S' hS3
  have hφG := hφ_const G5 hG3
  let shiftX : Polynomial (MvPolynomial (Fin 4) BaseField) → Polynomial (MvPolynomial (Fin 4) BaseField) :=
    fun p => ∑ i ∈ Finset.range p.natDegree, Polynomial.monomial i (p.coeff (i + 1))
  have hshift_coeff : ∀ p n, (shiftX p).coeff n = p.coeff (n + 1) := by
    intro p n
    dsimp only [shiftX]
    rw [Polynomial.finsetSum_coeff]
    by_cases hn : n < p.natDegree
    · rw [Finset.sum_eq_single n]
      · simp
      · intro i _ hin; simp [Polynomial.coeff_monomial, hin]
      · intro hni; exact (hni (Finset.mem_range.mpr hn)).elim
    · rw [Finset.sum_eq_zero]
      · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
      · intro i hi; have := Finset.mem_range.mp hi; simp [Polynomial.coeff_monomial, show i ≠ n by omega]
  intro x y hxy
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
  dsimp only at hxy
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq] at hxy
  have hmem : MvPolynomial.X 3 * (p - q) ∈ staticCI5 R S' := by simpa [mul_sub] using hxy
  rw [staticCI5, Ideal.mem_span_insert] at hmem
  obtain ⟨a, u, hu, h1⟩ := hmem
  rw [Ideal.mem_span_insert] at hu
  obtain ⟨b, v, hv, h2⟩ := hu
  rw [Ideal.mem_span_singleton] at hv
  obtain ⟨c, rfl⟩ := hv
  have hcomb : MvPolynomial.X 3 * (p - q) = a * R + b * S' + c * G5 := by
    rw [h1, h2]; ring
  let a' := φ.symm (shiftX (φ a))
  let b' := φ.symm (shiftX (φ b))
  let c' := φ.symm (shiftX (φ c))
  have heq : p - q = a' * R + b' * S' + c' * G5 := by
    apply φ.injective
    apply Polynomial.ext; intro n
    have hcoeff := congrArg (fun r => r.coeff (n + 1)) (congrArg φ hcomb)
    simp only [map_mul, map_add, hφX3, Polynomial.coeff_X_mul, Polynomial.coeff_add] at hcoeff
    rw [hφR, hφS, hφG] at hcoeff
    simp only [Polynomial.coeff_mul_C] at hcoeff
    simp only [map_add, map_mul, a', b', c', AlgEquiv.apply_symm_apply, Polynomial.coeff_add]
    rw [hφR, hφS, hφG]
    simp only [Polynomial.coeff_mul_C, hshift_coeff]
    exact hcoeff
  rw [Ideal.Quotient.eq, heq]
  exact Ideal.add_mem _ (Ideal.add_mem _
    (Ideal.mul_mem_left _ a' (Ideal.subset_span (Set.mem_insert _ _)))
    (Ideal.mul_mem_left _ b' (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))
    (Ideal.mul_mem_left _ c' (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))))

/-- **`deg_W(R) = 0` Companion Singular-Locus Bound (`card_sing2_degW_zero_le`):**
For ANY irreducible static `R` with `R.degreeOf 3 = 0` (independent of `W`), its singular locus
`Sing_2(V(R))` projects to a `1`-dimensional curve in `A^3(Y, Z, E)` cut by `⟨R, ∂_t R, W, G5⟩`,
giving `(|Γ ∩ Sing_2(V(R))| : ℚ) ≤ (4 * k + 2) * MV4 P P unitCap5 P` (`< 0.1 T` even at `rb = 299`)! -/
theorem card_sing2_degW_zero_le {h_cap T : ℕ} {u del} (M_mod : P1.ModelAt h_cap u del)
    {Γ : Finset K} (F : P1.FamilyAt T M_mod Γ)
    (hT_lt : n7000 + 2 * (b7000 + M_mod.overhead.toNat) < 3 * T)
    (hkT : b7000 + M_mod.overhead.toNat < T)
    (hkp : b7000 + M_mod.overhead.toNat < p7000)
    {P : Cap5} (hChP : Chamber5 P) (hb1 : 1 ≤ P.1) (hj3 : 3 ≤ P.2.1) (hBp : P.1 < p7000)
    {R : Poly5s} (hRirr : Irreducible R) (hRcap : HasCap5 R (P, 0))
    (hRW0 : R.degreeOf 3 = 0) :
    ((Γ.filter fun γ => spatialVanish5 M_mod F γ R 2).card : ℚ) ≤
      (4 * ((b7000 + M_mod.overhead.toNat : ℕ) : ℚ) + 2) * MV4 P P unitCap5 P := by
  classical
  set k := b7000 + M_mod.overhead.toNat
  have hRZ : IsZFree5 R := isZFree5_of_hasCap5 hRcap
  have hR3 : IsFree5 3 R := fun m hm => by
    have hle : m 3 ≤ R.degreeOf 3 := by
      rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 3) hm
    omega
  have hRdeg_pos : 0 < R.totalDegree := by
    by_contra h0
    exact hRirr.not_isUnit (isUnit_poly5s_iff.mpr ⟨hRirr.ne_zero, by omega⟩)
  obtain ⟨t, ht1⟩ : ∃ t : Fin 4, 1 ≤ R.degreeOf t.castSucc := by
    by_contra hnone; push Not at hnone
    have htd0 : R.totalDegree = 0 := by
      change R.support.sup (fun m : Fin 5 →₀ ℕ => m.sum fun _ e => e) = 0
      apply Nat.eq_zero_of_le_zero
      refine Finset.sup_le fun m hm => ?_
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_five]
      have hm4 : m 4 = 0 := hRZ m hm
      have hmi : ∀ i : Fin 4, m i.castSucc = 0 := fun i => by
        have hle : m i.castSucc ≤ R.degreeOf i.castSucc := by
          rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u i.castSucc) hm
        have := hnone i; omega
      have h0 : m 0 = 0 := hmi 0
      have h1 : m 1 = 0 := hmi 1
      have h2 : m 2 = 0 := hmi 2
      have h3 : m 3 = 0 := hmi 3
      change m 0 + m 1 + m 2 + m 3 + m 4 ≤ 0; omega
    omega
  have ht_lt : R.degreeOf t.castSucc < p7000 := by
    have hle : R.degreeOf t.castSucc ≤ P.1 := by
      rw [MvPolynomial.degreeOf_eq_sup]
      refine Finset.sup_le fun m hm => ?_
      have h5 := hRcap m hm; simp only [Support5Cap, Set.mem_ofPred_eq] at h5
      have ht_le : m t.castSucc ≤ ∑ j : Fin 4, m j.castSucc :=
        Finset.single_le_sum (f := fun j : Fin 4 => m j.castSucc) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
      rw [Fin.sum_univ_four] at ht_le
      change m t.castSucc ≤ m 0 + m 1 + m 2 + m 3 at ht_le
      omega
    omega
  let R_t : Poly5s := MvPolynomial.pderiv t.castSucc R
  have hRt_cap : HasCap5 R_t (P, 0) := hasCap5_pderiv hRcap t.castSucc
  have hRtZ : IsZFree5 R_t := isZFree5_of_hasCap5 hRt_cap
  have hRt3 : IsFree5 3 R_t := fun m hm => by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
    have hmem : m + Finsupp.single t.castSucc 1 ∈ R.support :=
      MvPolynomial.mem_support_iff.mpr fun h0 => hm (by simp [h0])
    have h3 := hR3 _ hmem
    simp only [Finsupp.add_apply] at h3; omega
  have hndvd : ¬ R ∣ R_t := not_dvd_pderiv_of_deg_pos ht1 ht_lt
  obtain ⟨hdimCI, _, hCI_dim2, hCI_deg, _⟩ := staticCI5_dim_and_mixedDeg hRirr hRZ hRtZ hndvd
  have hX3_reg : IsLeftRegular (Ideal.Quotient.mk (staticCI5 R R_t) (MvPolynomial.X 3)) :=
    isLeftRegular_X3_mod_staticCI5 hR3 hRt3
  let J_W : Ideal Poly5s := staticCI5 R R_t ⊔ Ideal.span {MvPolynomial.X 3}
  have hdimJW : DimLE5 J_W 1 := dimLE5_after_section hX3_reg hdimCI
  let cs : Fin 5 → Class5 := ![(P, 0), (P, 0), (unitCap5, 0), (P, 0), UClass5]
  have hChU : Chamber5 UClass5.1 := by simp [Chamber5, UClass5, zeroCap5]
  have hcs_ch : ∀ i, Chamber5 (cs i).1 := fun i => by
    fin_cases i <;> [exact hChP; exact hChP; exact chamber5_unit; exact hChP; exact hChU]
  have hcs_cov : CoversCoords5 cs :=
    ⟨⟨2, by simp [cs, unitCap5]⟩, ⟨2, by simp [cs, unitCap5], by simp [cs, unitCap5]⟩,
      ⟨2, by simp [cs, unitCap5], by simp [cs, unitCap5]⟩,
      ⟨2, by simp [cs, unitCap5], by simp [cs, unitCap5]⟩, ⟨4, by simp [cs, UClass5]⟩⟩
  have hRBJ : HasCap5BJ R P.1 P.2.1 0 := fun m hm => Support5Cap_subset_BJ _ _ _ _ _ (hRcap m hm)
  have hRtBJ : HasCap5BJ R_t P.1 P.2.1 0 := fun m hm => Support5Cap_subset_BJ _ _ _ _ _ (hRt_cap m hm)
  have hG5_U : HasCap5BJ G5 UClass5.1.1 UClass5.1.2.1 UClass5.2 := fun m hm => by
    rw [G5, MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm
    simp [Support5BJ, UClass5, zeroCap5]
  have hX3_u : HasCap5BJ (MvPolynomial.X (3 : Fin 5)) unitCap5.1 unitCap5.2.1 0 := fun m hm => by
    rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm
    simp [Support5BJ, unitCap5]
  have hJW_deg : mixedDeg5 cs J_W {3} ≤ MV4 P P unitCap5 P := by
    have hcut := properCut5_poly5_BJ cs (staticCI5 R R_t) {3} 2 (by decide) (by simpa using hdimCI)
      (MvPolynomial.X 3) (by simpa [cs] using hX3_u) hX3_reg
    have hCI := hCI_deg cs hcs_ch hRBJ hRtBJ hG5_U
    have hI5 : I5 (P, 0) (P, 0) (unitCap5, 0) (P, 0) UClass5 = MV4 P P unitCap5 P := by
      simp [I5, UClass5, zeroCap5]
    rw [show insert (2 : Fin 5) ({3} : Finset (Fin 5)) = {2, 3} by decide] at hcut
    exact hcut.trans (by simpa [cs, hI5] using hCI)
  let Ts := J_W.minimalPrimesFinset
  have hsum_Ts : ∑ C ∈ Ts, mixedDeg5 cs C {3} ≤ MV4 P P unitCap5 P := by
    have hcyc := cycleComparison5_poly5 cs hcs_cov J_W {3} (by simpa using hdimJW)
      Ts id (fun _ => 1) (Set.injOn_id _) (fun C hC =>
        ⟨Ideal.mem_minimalPrimesFinset.mp hC,
          one_le_lengthAt5 (Ideal.mem_minimalPrimesFinset.mp hC).isPrime
            (Ideal.mem_minimalPrimesFinset.mp hC).1.2⟩)
    simp only [id_eq, Nat.cast_one, one_mul] at hcyc
    exact hcyc.trans hJW_deg
  let Γ_sing2 := Γ.filter fun γ => spatialVanish5 M_mod F γ R 2
  let ptW : K → Fin 5 → BaseField := fun γ i => if i = 3 then 0 else staticJetPoint5 M_mod F γ i
  have hptW_agree : ∀ γ ∈ Γ_sing2, ∀ f : Poly5s, IsFree5 4 f → (IsFree5 3 R → IsFree5 3 f) →
      MvPolynomial.eval (ptW γ) f = MvPolynomial.eval (staticJetPoint5 M_mod F γ) f := by
    intro γ _ f _ hf3
    have hf3' := hf3 hR3
    rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun m hm => ?_
    congr 1; refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i = 3
    · subst hi; simp [hf3' m hm]
    · simp [ptW, hi]
  have hcov : Γ_sing2 ⊆ Ts.biUnion fun C => Γ_sing2.filter fun γ => C ≤ pointKer5 (ptW γ) := fun γ hγ => by
    have hJW_le : J_W ≤ pointKer5 (ptW γ) := by
      refine sup_le ?_ ((Ideal.span_singleton_le_iff_mem _).mpr (by simp [pointKer5, ptW]))
      rw [staticCI5, Ideal.span_le]
      rintro f (hf | hf | hf)
      · rw [hf]
        change MvPolynomial.eval (ptW γ) R = 0
        rw [hptW_agree γ hγ R (isZFree5_of_hasCap5 hRcap) (fun _ => hR3)]
        exact RingHom.mem_ker.mp ((Finset.mem_filter.mp hγ).2 [] (by decide))
      · rw [hf]
        change MvPolynomial.eval (ptW γ) R_t = 0
        rw [hptW_agree γ hγ R_t hRtZ (fun _ => hRt3)]
        exact RingHom.mem_ker.mp ((Finset.mem_filter.mp hγ).2 [t] (by simp))
      · rw [hf]
        simp [pointKer5, G5, ptW, staticJetPoint5, polyJetPoint5]
    haveI : (pointKer5 (ptW γ)).IsPrime := RingHom.ker_isPrime _
    obtain ⟨C, hCm, hCpt⟩ := Ideal.exists_minimalPrimes_le hJW_le
    exact Finset.mem_biUnion.mpr ⟨C, Ideal.mem_minimalPrimesFinset.mpr hCm, Finset.mem_filter.mpr ⟨hγ, hCpt⟩⟩
  have hcard : (Γ_sing2.card : ℚ) ≤
      ∑ C ∈ Ts, ((Γ_sing2.filter fun γ => C ≤ pointKer5 (ptW γ)).card : ℚ) := by
    exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have hC_dim1 : ∀ C ∈ Ts, (MvPolynomial.affineHilbertPolynomial C).natDegree = 1 := fun C hC => by
    have hCm := Ideal.mem_minimalPrimesFinset.mp hC
    haveI : C.IsPrime := hCm.isPrime
    obtain ⟨A, hAmin, hAC⟩ := Ideal.exists_minimalPrimes_le (le_sup_left.trans hCm.1.2 : staticCI5 R R_t ≤ C)
    haveI : A.IsPrime := hAmin.isPrime
    have hAdim := hCI_dim2 A hAmin
    have hX3_notA : MvPolynomial.X (3 : Fin 5) ∉ A := fun hmem => by
      have hJWA : J_W ≤ A := sup_le hAmin.1.2 ((Ideal.span_singleton_le_iff_mem _).mpr hmem)
      have hle1 := (dimLE5_iff_hilbert_le hAmin.isPrime.ne_top 1).mp (dimLE5_of_le hJWA hdimJW)
      omega
    have hCmin_A : (A ⊔ Ideal.span {MvPolynomial.X (3 : Fin 5)}).IsMinimalPrime C := by
      refine ⟨⟨hCm.isPrime, sup_le hAC (le_sup_right.trans hCm.1.2)⟩, fun Q hQ hQC => ?_⟩
      exact hCm.2 ⟨hQ.1, sup_le (hAmin.1.2.trans (le_sup_left.trans hQ.2)) (le_sup_right.trans hQ.2)⟩ hQC
    have h1 := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hX3_notA hCmin_A
    omega
  refine hcard.trans ?_
  calc ∑ C ∈ Ts, ((Γ_sing2.filter fun γ => C ≤ pointKer5 (ptW γ)).card : ℚ)
      ≤ ∑ C ∈ Ts, (4 * (k : ℚ) + 2) * curveDeg5 C (P, 0) := by
        refine Finset.sum_le_sum fun C hC => ?_
        have hCm := Ideal.mem_minimalPrimesFinset.mp hC
        have hCd := hC_dim1 C hC
        have hCdimLE : DimLE5 C 1 := (dimLE5_iff_hilbert_le hCm.isPrime.ne_top 1).mpr (le_of_eq hCd)
        have hCnd0 : ¬ DimLE5 C 0 := fun h0 => by
          have := (dimLE5_iff_hilbert_le hCm.isPrime.ne_top 0).mp h0; omega
        have hGA : G5 ∈ C := hCm.1.2 (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))))
        have hRA : R ∈ C := hCm.1.2 (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert _ _)))
        exact static_curve_count_A4 M_mod F hT_lt hkT hkp hCm.isPrime hCdimLE hCnd0 hGA
          hChP hb1 hj3 hBp hRirr.ne_zero hRA hRBJ
          ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
          ptW (fun γ hγ => hptW_agree γ (Finset.mem_filter.mp hγ).1)
          (fun γ hγ => (Finset.mem_filter.mp hγ).2)
    _ = (4 * (k : ℚ) + 2) * ∑ C ∈ Ts, curveDeg5 C (P, 0) := (Finset.mul_sum _ _ _).symm
    _ = (4 * (k : ℚ) + 2) * ∑ C ∈ Ts, mixedDeg5 cs C {3} := by
        congr 1; refine Finset.sum_congr rfl fun C hC => ?_
        have hCm := Ideal.mem_minimalPrimesFinset.mp hC
        have hCd := hC_dim1 C hC
        have hCdimLE : DimLE5 C 1 := (dimLE5_iff_hilbert_le hCm.isPrime.ne_top 1).mpr (le_of_eq hCd)
        symm
        rw [mixedDeg5_curve_eq_curveDeg5_at hCdimLE hcs_ch (i := 3)
          (by
            have h2 : (2 : Fin 5) ∈ Finset.univ.erase (3 : Fin 5) := by decide
            have hle := Finset.single_le_sum (f := fun j => (cs j).1.1) (fun _ _ => Nat.zero_le _) h2
            simpa [cs, unitCap5] using hle)
          (by
            have h2 : (2 : Fin 5) ∈ Finset.univ.erase (3 : Fin 5) := by decide
            have hle := Finset.single_le_sum (f := fun j => (cs j).1.2.1) (fun _ _ => Nat.zero_le _) h2
            simpa [cs, unitCap5] using hle)
          (by
            have h4 : (4 : Fin 5) ∈ Finset.univ.erase (3 : Fin 5) := by decide
            have hle := Finset.single_le_sum (f := fun j => (cs j).2) (fun _ _ => Nat.zero_le _) h4
            simpa [cs, UClass5] using hle)]
        rfl
    _ ≤ (4 * (k : ℚ) + 2) * MV4 P P unitCap5 P :=
        mul_le_mul_of_nonneg_left hsum_Ts (by positivity)

end SingLevelBound

end
end Koala7065.QuadSingStrat

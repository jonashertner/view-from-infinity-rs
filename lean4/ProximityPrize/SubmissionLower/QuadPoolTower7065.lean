import ProximityPrize.SubmissionLower.QuadPoolHasse7065
import ProximityPrize.SubmissionLower.QuadSlim7065
import ProximityPrize.SubmissionLower.QuadBookSpring7065
import ProximityPrize.SubmissionLower.QuadSubT7065
import ProximityPrize.SubmissionLower.GraphSurface2InA4_7065

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

/-!
# Order-3 `Poly6` Cutting Tower, `(e, q0)` Filtration Engine, and 4D `BookSpring` Bridge (`QuadPoolTower7065.lean`)

Provides the complete 6-variable Order-3 cutting-tower engine on `Poly6` / `Jets6`:
1. Section 1: Reusable building blocks for `QuadStaticCut7065` and `Suite_3 + SubT`:
   - Power-lift lemmas `dense6_mul`, `dense6_pow`, `dense6Q_pow`, `part_pow6`, `bookspring_hs_pow`.
   - Spatial-cutoff static-factor stripping `window6_strip_static_rcut` (generalizing
     `window6_strip_static_sharp` to any spatial-order threshold `r_cut >= 1`).
   - General rational derivative weights `(e, q0)` (`stepWt6Q`, `wordWt6Q`, `dense6Q`,
     `axesLayer6Q`, `seedLayer6Q`, `seedsLayer6Q`, `point_rank6Q`, `climb6Q_*`),
     the 15-line `static_mem_part_e6` lemma, and `1000/1001` fee bounds up to `sum <= 425,000`.
2. Section 2: 6D cutting-tree engine (`System6`, `seq6`, `March6.{regular, equal_length, powers, pay}`,
   `Pass6`, `Chain6.total`, `fourFunds6`, `fiveFunds6`, `sixFunds6`, `Ramp6`, `OpenAt6`, `Deep6Q`,
   `Strong6Q`, `weightedRamp6Q`, `At6`, `pack6_length`, `Warrants6`, `Pilot6`, `Climb6`).
3. Section 3: Order-3 `Tower6` multiplicity pricing, 4D `BookSpring` bridge (`rank_at5`,
   `Deep6Q.jetpow5`, `bookspring_from_clearOn6`), `Port6` / `Quay6` / `Wall6`, and unified
   `Pool6` / `Covering6.count` (handling both `Suite_3` and `SubT` escapes at `d6 = 3`).
-/

namespace Koala7065.QuadPoolTower

noncomputable section

open Finset MvPolynomial Polynomial
open K1 (K)
open K1_14 (L)
open K1_13_6 (GeoField)
open Koala7000.IsolatedJet22J (BaseField RatZ p7000)
open Koala7000.StaticDiff (dX dX_C dX_zero)
open Koala7044.Seed (localLength)
open Koala7054.Rect (length_mono length_vertex length_cyclic length_compare
  triangle triangle_small triangle_bound mapped_sat ofList_map fold_pairs transfer)
open Koala6978.Jet4.AlgGeo (cycleLength cycleWeight)
open Koala6979.Solve15 (branches branch_mem cut cut_le here wt_eq local_upper)
open Koala7000.FloorBeforeFrob (exists_not_mem_finset_proper_subspace)
open K1_13_7_2_5_4 (saturate le_saturate regular_saturate)
open Koala7065.QuadJetBase (T7065 H7065 b7065 n7065 Poly5s Poly6 Jets6 Cap5 Class5 Chamber5
  addCap5 scaleCap5 leCap5 zeroCap5 unitCap5 unitClass5 UClass5 chamber5_unit chamber5_U
  Support5Cap HasCap5 Support5BJ4 hasCap5_X_4 IsZFree5 rawCap5 pack6 pack6_C pack6_X
  specFrob6 specFrob6_C jetPoint5 staticJetPoint5)
open Koala7065.Bezout5Cap
open Koala7065.IsolatedJet33J (Poly4Z toPoly4Z toPoly4Z_aeval_X4 toPoly4Z_injective
  room4BJ room4BJ_iff product_room4BJ lamMode1_5 Kcost1_5)
open Koala7065.QuadColumns (stepWt6 wordWt6 wordWt6_append iterateD6 iterateD6_append
  commute6 mix6 z_mix6 v_mix6 dmix6 liftIdeal6 mem_pack6 mark6 mark6_isPrime dense6 Window6)
open Koala7065.QuadSlim (box5 chamber5_box5 grad4 reduce6 reduce6_pack6 red6_D pass_in_power4)
open Koala7065.QuadBookSpring (isPrime_map_toPoly4Z_of_dom_z mem_map_toPoly4Z_iff_of_dom_z
  bookspring_price_7065)
open Koala7065.QuadSubT (embPoly56 embJets56 pack6_embPoly56 pderiv_W_embJets56 iterateD6_zero FreeYZV6
  subT_escape6 subT_escape6_range2_7065)
open Koala7065.QuadPoolField
open Koala7065.QuadPoolHasse
open scoped Classical BigOperators Pointwise ENat

local instance : CommRing Poly5s := inferInstance
local instance : CommRing Poly6 := inferInstance
local instance : CommRing Poly4Z := inferInstance
local instance : Field BaseField := inferInstance
local instance : Field RatZ := inferInstance
local instance : Infinite BaseField :=
  Infinite.of_injective _ (IsFractionRing.injective (Polynomial L) BaseField)

/-! ### Section 1: Power-Lift Lemmas, `window6_strip_static_rcut`, General `(e, q0)`, and `static_mem_part_e6` -/

section ReusableBuildingBlocks

/-! #### 1.1 `Size6` / `dense6` / `part_pow6` / `bookspring_hs_pow` Power Lifts -/

lemma hasCap5_mul {f g : Poly5s} {C1 C2 : Cap5} {A1 A2 : ℕ} (hf : HasCap5 f (C1, A1)) (hg : HasCap5 g (C2, A2)) :
    HasCap5 (f * g) (addCap5 C1 C2, A1 + A2) := fun m hm => by
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul f g hm)
  have h1 := hf a ha; have h2 := hg b hb
  simp only [Support5Cap, Set.mem_ofPred_eq, Finsupp.add_apply, addCap5] at h1 h2 ⊢
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

lemma hasCap5_zero_cap (C : Class5) : HasCap5 (0 : Poly5s) C := fun _ hm => by simp at hm

lemma hasCap5_add {f g : Poly5s} {C : Class5} (hf : HasCap5 f C) (hg : HasCap5 g C) : HasCap5 (f + g) C :=
  fun m hm => (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim (hf m) (hg m)

lemma hasCap5_sum {ι : Type*} (s : Finset ι) (f : ι → Poly5s) (C : Class5)
    (h : ∀ i ∈ s, HasCap5 (f i) C) : HasCap5 (∑ i ∈ s, f i) C := by
  induction s using Finset.induction_on with
  | empty => simp [hasCap5_zero_cap]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hasCap5_add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma size6_mul {f g : Poly6} {C1 C2 : Cap5} {A01 A02 A11 A12 : ℕ}
    (hf : Size6 f (C1, A01) A11) (hg : Size6 g (C2, A02) A12) :
    Size6 (f * g) (addCap5 C1 C2, A01 + A02) (A11 + A12) :=
  ⟨(Polynomial.natDegree_mul_le).trans (Nat.add_le_add hf.1 hg.1), fun k => by
    rw [Polynomial.coeff_mul]; exact hasCap5_sum _ _ _ fun ij _ => hasCap5_mul (hf.2 ij.1) (hg.2 ij.2)⟩

lemma size6_one : Size6 (1 : Poly6) (zeroCap5, 0) 0 := ⟨by simp, fun k m hm => by
  rcases k with _ | k
  · simp only [Polynomial.coeff_one, ite_true] at hm
    have hm0 : m = 0 := Finset.mem_singleton.mp (MvPolynomial.support_C_subset hm)
    subst hm0; simp [Support5Cap, zeroCap5]
  · simp [Polynomial.coeff_one] at hm⟩

lemma size6_pow {f : Poly6} {C : Cap5} {A0 A1 : ℕ} (hf : Size6 f (C, A0) A1) (s : ℕ) :
    Size6 (f ^ s) (scaleCap5 s C, s * A0) (s * A1) := by
  induction s with
  | zero => simpa [scaleCap5, zeroCap5] using size6_one
  | succ s ih =>
    rw [pow_succ]; have hmul := size6_mul ih hf
    have hcap : addCap5 (scaleCap5 s C) C = scaleCap5 (s + 1) C := by
      rcases C with ⟨B, J, C0, D⟩; simp only [addCap5, scaleCap5]
      exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
    rwa [hcap, show s * A0 + A0 = (s + 1) * A0 by ring, show s * A1 + A1 = (s + 1) * A1 by ring] at hmul

/-- General rational coordinate step weight: spatial coords `0..3` have weight `e`, coords `4, 5` have weight `q0`. -/
def stepWt6Q (e q0 : ℕ) (t : Fin 6) : ℕ := if t.val < 4 then e else q0
def wordWt6Q (e q0 : ℕ) (w : List (Fin 6)) : ℕ := (w.map (stepWt6Q e q0)).sum
lemma stepWt6Q_one (e : ℕ) : stepWt6Q e 1 = stepWt6 e := rfl
lemma wordWt6Q_one (e : ℕ) : wordWt6Q e 1 = wordWt6 e := rfl
lemma stepWt6Q_pos {e q0 : ℕ} (he : 0 < e) (hq : 0 < q0) (t : Fin 6) : 0 < stepWt6Q e q0 t := by unfold stepWt6Q; split_ifs <;> assumption
lemma stepWt6Q_le {e q0 : ℕ} (hqe : q0 ≤ e) (t : Fin 6) : stepWt6Q e q0 t ≤ e := by unfold stepWt6Q; split_ifs <;> omega
lemma wordWt6Q_append (e q0 : ℕ) (w w' : List (Fin 6)) : wordWt6Q e q0 (w ++ w') = wordWt6Q e q0 w + wordWt6Q e q0 w' := by simp [wordWt6Q, List.map_append, List.sum_append]
lemma wordWt6Q_copies (e q0 : ℕ) (t : Fin 6) (n : ℕ) : wordWt6Q e q0 (List.replicate n t) = n * stepWt6Q e q0 t := by simp [wordWt6Q]
def high6Q (J : Ideal Jets6) (e q0 m : ℕ) (p : Jets6) : Prop := ∀ w : List (Fin 6), wordWt6Q e q0 w < m → iterateD6 w p ∈ J
lemma high6Q_step {J : Ideal Jets6} {e q0 m : ℕ} {x : Jets6} (h : high6Q J e q0 m x) (i : Fin 6) :
    high6Q J e q0 (m - stepWt6Q e q0 i) (MvPolynomial.pderiv i x) := fun w hw => by
  have hc := h (w ++ [i]) (by rw [wordWt6Q_append]; simp [wordWt6Q] at hw ⊢; omega)
  rwa [iterateD6_append, iterateD6, iterateD6] at hc

lemma high6Q_addOrder {J : Ideal Jets6} {e q0 m n : ℕ} {x y : Jets6}
    (hx : high6Q J e q0 m x) (hy : high6Q J e q0 n y) : high6Q J e q0 (m + n) (x * y) := by
  intro w
  induction w using List.reverseRecOn generalizing m n x y with
  | nil =>
    intro h; change 0 < m + n at h
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact J.mul_mem_left _ (hy [] (by simpa [wordWt6Q] using h))
    · exact J.mul_mem_right _ (hx [] (by simpa [wordWt6Q] using hm))
  | append_singleton w i ih =>
    intro hw
    rw [wordWt6Q_append] at hw; simp only [wordWt6Q, List.map_singleton, List.sum_singleton] at hw
    rw [iterateD6_append, iterateD6, iterateD6, MvPolynomial.pderiv_mul, iterateD6_add]
    exact J.add_mem (ih (high6Q_step hx i) hy (by unfold wordWt6Q; omega))
      (ih hx (high6Q_step hy i) (by unfold wordWt6Q; omega))

lemma high6_addOrder {J : Ideal Jets6} {e m n : ℕ} {x y : Jets6}
    (hx : high6 J e m x) (hy : high6 J e n y) : high6 J e (m + n) (x * y) :=
  high6Q_addOrder hx hy

/-- General `(e, q0)` Order-3 dense system `dense6Q M F A C b e q0 m`. -/
def dense6Q {h A_fam : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A_fam M Γ) (A : Finset K) (C : Class5) (b e q0 m : ℕ) : Set Poly6 :=
  {f | Size6 f C b ∧
    ∀ γ ∈ A, ∀ w : List (Fin 6), wordWt6Q e q0 w ≤ m →
      iterateD6 w (pack6 BaseField f) ∈ liftIdeal6 (mark6 M F γ)}

lemma dense6Q_one {h A_fam : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A_fam M Γ) (A : Finset K) (C : Class5) (b e m : ℕ) :
    dense6Q M F A C b e 1 m = dense6 M F A C b e m := rfl

lemma dense6Q_mono_m {h A_fam : ℕ} {u del} {M : P1.ModelAt h u del} {Γ : Finset K}
    {F : P1.FamilyAt A_fam M Γ} {A : Finset K} {C : Class5} {b e q0 m n : ℕ} (hmn : n ≤ m) :
    dense6Q M F A C b e q0 m ⊆ dense6Q M F A C b e q0 n :=
  fun _ hf => ⟨hf.1, fun γ hγ w hw => hf.2 γ hγ w (hw.trans hmn)⟩

lemma dense6Q_mono_cap {h A_fam : ℕ} {u del} {M : P1.ModelAt h u del} {Γ : Finset K}
    {F : P1.FamilyAt A_fam M Γ} {A : Finset K} {C1 C2 : Class5} {b1 b2 e q0 m : ℕ}
    (hC : Koala7065.QuadJetBase.leClass5 C1 C2) (hb : b1 ≤ b2) :
    dense6Q M F A C1 b1 e q0 m ⊆ dense6Q M F A C2 b2 e q0 m :=
  fun _ hf => ⟨size6_mono hC hb hf.1, hf.2⟩

lemma dense6Q_zero {h A_fam : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A_fam M Γ) (A : Finset K) (C : Class5) (b e q0 m : ℕ) :
    (0 : Poly6) ∈ dense6Q M F A C b e q0 m :=
  ⟨size6_zero C b, fun _ _ w _ => by rw [map_zero, iterateD6_zero]; exact Ideal.zero_mem _⟩

lemma dense6Q_add {h A_fam : ℕ} {u del} {M : P1.ModelAt h u del} {Γ : Finset K}
    {F : P1.FamilyAt A_fam M Γ} {A : Finset K} {C : Class5} {b e q0 m : ℕ} {f g : Poly6}
    (hf : f ∈ dense6Q M F A C b e q0 m) (hg : g ∈ dense6Q M F A C b e q0 m) :
    f + g ∈ dense6Q M F A C b e q0 m :=
  ⟨size6_add hf.1 hg.1, fun γ hγ w hw => by rw [map_add, iterateD6_add]; exact Ideal.add_mem _ (hf.2 γ hγ w hw) (hg.2 γ hγ w hw)⟩

lemma dense6Q_smul {h A_fam : ℕ} {u del} {M : P1.ModelAt h u del} {Γ : Finset K}
    {F : P1.FamilyAt A_fam M Γ} {A : Finset K} {C : Class5} {b e q0 m : ℕ}
    (a : BaseField) {f : Poly6} (hf : f ∈ dense6Q M F A C b e q0 m) :
    Polynomial.C (MvPolynomial.C a) * f ∈ dense6Q M F A C b e q0 m :=
  ⟨size6_smul a hf.1, fun γ hγ w hw => by rw [map_mul, pack6_C, MvPolynomial.rename_C, iterateD6_smul]; exact Ideal.mul_mem_left _ _ (hf.2 γ hγ w hw)⟩

lemma dense6Q_pderiv {h A_fam : ℕ} {u del} {M : P1.ModelAt h u del} {Γ : Finset K}
    {F : P1.FamilyAt A_fam M Γ} {A : Finset K} {C : Cap5} {A0 A1 e q0 m n : ℕ} {f : Poly6}
    (hf : f ∈ dense6Q M F A (C, A0) A1 e q0 m) (t : Fin 6) (hle : n + stepWt6Q e q0 t ≤ m) :
    (pack6 BaseField).symm (MvPolynomial.pderiv t (pack6 BaseField f)) ∈ dense6Q M F A (C, A0) A1 e q0 n := by
  refine ⟨pderiv_size6 hf.1 t, fun γ hγ w hw => ?_⟩
  rw [AlgEquiv.apply_symm_apply]
  have h1 : wordWt6Q e q0 [t] = stepWt6Q e q0 t := by simp [wordWt6Q]
  have h := hf.2 γ hγ (w ++ [t]) (by rw [wordWt6Q_append]; omega)
  rwa [iterateD6_append, iterateD6, iterateD6] at h

lemma dense6Q_mul {h A_fam : ℕ} {u del} {M : P1.ModelAt h u del} {Γ : Finset K}
    {F : P1.FamilyAt A_fam M Γ} {A : Finset K} {C1 C2 : Cap5} {A01 A02 A11 A12 e q0 m1 m2 : ℕ} {f g : Poly6}
    (hf : f ∈ dense6Q M F A (C1, A01) A11 e q0 m1) (hg : g ∈ dense6Q M F A (C2, A02) A12 e q0 m2) :
    f * g ∈ dense6Q M F A (addCap5 C1 C2, A01 + A02) (A11 + A12) e q0 (m1 + m2 + 1) := by
  refine ⟨size6_mul hf.1 hg.1, fun γ hγ w hw => ?_⟩
  rw [map_mul]
  exact high6Q_addOrder (fun u hu => hf.2 γ hγ u (Nat.le_of_lt_succ hu))
    (fun u hu => hg.2 γ hγ u (Nat.le_of_lt_succ hu)) w (by omega)

lemma dense6Q_pow_sharp {h A_fam : ℕ} {u del} {M : P1.ModelAt h u del} {Γ : Finset K}
    {F : P1.FamilyAt A_fam M Γ} {A : Finset K} {C : Cap5} {A0 A1 e q0 m s : ℕ} {Q : Poly6} (hs : 0 < s)
    (hQ : Q ∈ dense6Q M F A (C, A0) A1 e q0 m) :
    Q ^ s ∈ dense6Q M F A (scaleCap5 s C, s * A0) (s * A1) e q0 (s * (m + 1) - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'; clear hs
  induction k with
  | zero => have hcap : scaleCap5 1 C = C := by rcases C with ⟨B, J, C0, D⟩; simp [scaleCap5]
            simpa [hcap] using hQ
  | succ k ih =>
    rw [pow_succ]; have hmul := dense6Q_mul ih hQ
    have hcap : addCap5 (scaleCap5 (k + 1) C) C = scaleCap5 (k + 2) C := by
      rcases C with ⟨B, J, C0, D⟩; simp only [addCap5, scaleCap5]
      exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
    have hm_eq : (k + 1) * (m + 1) - 1 + m + 1 = (k + 2) * (m + 1) - 1 := by
      have h1 : 1 ≤ (k + 1) * (m + 1) := Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos m)
      have h2 : (k + 2) * (m + 1) = (k + 1) * (m + 1) + (m + 1) := by ring
      rw [h2]; omega
    rwa [hcap, show (k + 1) * A0 + A0 = (k + 2) * A0 by ring,
      show (k + 1) * A1 + A1 = (k + 2) * A1 by ring, hm_eq] at hmul

theorem dense6Q_pow {h A_fam : ℕ} {u del} {M : P1.ModelAt h u del} {Γ : Finset K}
    {F : P1.FamilyAt A_fam M Γ} {A : Finset K} {C : Cap5} {A0 A1 e q0 m s : ℕ} {Q : Poly6} (hs : 0 < s)
    (hQ : Q ∈ dense6Q M F A (C, A0) A1 e q0 m) :
    Q ^ s ∈ dense6Q M F A (scaleCap5 s C, s * A0) (s * A1) e q0 (s * m) :=
  dense6Q_mono_m (by have : s * (m + 1) = s * m + s := by ring
                     omega) (dense6Q_pow_sharp hs hQ)

lemma dense6_mul {h A_fam : ℕ} {u del} {M : P1.ModelAt h u del} {Γ : Finset K}
    {F : P1.FamilyAt A_fam M Γ} {A : Finset K} {C1 C2 : Cap5} {A01 A02 A11 A12 e m1 m2 : ℕ} {f g : Poly6}
    (hf : f ∈ dense6 M F A (C1, A01) A11 e m1) (hg : g ∈ dense6 M F A (C2, A02) A12 e m2) :
    f * g ∈ dense6 M F A (addCap5 C1 C2, A01 + A02) (A11 + A12) e (m1 + m2 + 1) := dense6Q_mul hf hg

/-- **Power-lift on `dense6` (`dense6_pow`):**
For `0 < s`, `Q ∈ dense6 ... (C, A₀) A₁ e m` implies `Q^s ∈ dense6 ... (scaleCap5 s C, s*A₀) (s*A₁) e (s*m)`. -/
theorem dense6_pow {h A_fam : ℕ} {u del} {M : P1.ModelAt h u del} {Γ : Finset K}
    {F : P1.FamilyAt A_fam M Γ} {A : Finset K} {C : Cap5} {A0 A1 e m s : ℕ} {Q : Poly6} (hs : 0 < s)
    (hQ : Q ∈ dense6 M F A (C, A0) A1 e m) :
    Q ^ s ∈ dense6 M F A (scaleCap5 s C, s * A0) (s * A1) e (s * m) := dense6Q_pow hs hQ

/-- **Power-lift on `Layer6.part` (`part_pow6`):**
`f ∈ I.part l → f ^ s ∈ I.part (s * l)` for every `s : ℕ`. -/
theorem part_pow6 {W : Ideal Jets6} {I : Layer6 W} {l : ℕ} {f : Jets6}
    (hf : f ∈ I.part l) (s : ℕ) : f ^ s ∈ I.part (s * l) := by
  induction s with
  | zero => simp [I.zero]
  | succ s ih =>
    rw [pow_succ, Nat.succ_mul]
    exact I.mul ih hf

lemma room4BJ_mul {B1 J1 B2 J2 : ℕ} {f g : Poly4Z}
    (hf : f ∈ room4BJ B1 J1) (hg : g ∈ room4BJ B2 J2) :
    f * g ∈ room4BJ (B1 + B2) (J1 + J2) := by
  rw [room4BJ_iff] at hf hg ⊢
  intro m hm
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul f g hm)
  have h1 := hf a ha; have h2 := hg b hb
  simp only [Support5BJ4, Set.mem_ofPred_eq, Finsupp.add_apply] at h1 h2 ⊢
  exact ⟨by omega, by omega⟩

/-- **Power-lift on `BookSpring` curve witness (`bookspring_hs_pow`):**
Lifts `q₀ ∉ I ∧ q₀ ∈ P ^ m ∧ q₀ ∈ room4BJ B J` to `q₀ ^ s ∉ I ∧ q₀ ^ s ∈ P ^ (s * m) ∧ q₀ ^ s ∈ room4BJ (s * B) (s * J)`. -/
theorem bookspring_hs_pow {P I : Ideal Poly4Z} {q₀ : Poly4Z} {m B J : ℕ}
    (hI : I.IsPrime) (hnot : q₀ ∉ I) (hpow : q₀ ∈ P ^ m) (hroom : q₀ ∈ room4BJ B J) (s : ℕ) :
    q₀ ^ s ∉ I ∧ q₀ ^ s ∈ P ^ (s * m) ∧ q₀ ^ s ∈ room4BJ (s * B) (s * J) := by
  refine ⟨fun h => hnot (hI.mem_of_pow_mem s h), ?_, ?_⟩
  · rw [mul_comm, pow_mul]; exact Ideal.pow_mem_pow hpow s
  · induction s with
    | zero =>
      rw [pow_zero, zero_mul, zero_mul, room4BJ_iff]
      intro a ha
      have ha0 : a = 0 := Finset.mem_singleton.mp (MvPolynomial.support_C_subset ha)
      subst ha0; simp [Support5BJ4]
    | succ s ih =>
      rw [pow_succ, Nat.succ_mul, Nat.succ_mul]
      exact room4BJ_mul ih hroom

/-! #### 1.2 Commuting Exponent Derivatives & `window6_strip_static_rcut` -/

/-- Partial derivative along an exponent multi-index `α : Fin 6 →₀ ℕ`. -/
def deriv6 (α : Fin 6 →₀ ℕ) (f : Jets6) : Jets6 :=
  (MvPolynomial.pderiv (5 : Fin 6))^[α 5]
    ((MvPolynomial.pderiv (4 : Fin 6))^[α 4]
      ((MvPolynomial.pderiv (3 : Fin 6))^[α 3]
        ((MvPolynomial.pderiv (2 : Fin 6))^[α 2]
          ((MvPolynomial.pderiv (1 : Fin 6))^[α 1]
            ((MvPolynomial.pderiv (0 : Fin 6))^[α 0] f)))))

def wordExp6 : List (Fin 6) → (Fin 6 →₀ ℕ)
  | [] => 0
  | t :: w => Finsupp.single t 1 + wordExp6 w

def expWt6 (e q0 : ℕ) (α : Fin 6 →₀ ℕ) : ℕ :=
  ∑ i : Fin 6, (if i.val < 4 then e else q0) * α i

lemma expWt6_zero (e q0 : ℕ) : expWt6 e q0 0 = 0 := by simp [expWt6]

lemma expWt6_add (e q0 : ℕ) (α β : Fin 6 →₀ ℕ) :
    expWt6 e q0 (α + β) = expWt6 e q0 α + expWt6 e q0 β := by
  simp only [expWt6, Finsupp.add_apply, mul_add, Finset.sum_add_distrib]

lemma expWt6_single (e q0 : ℕ) (t : Fin 6) :
    expWt6 e q0 (Finsupp.single t 1) = if t.val < 4 then e else q0 := by
  simp only [expWt6, Finsupp.single_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]; simp

lemma expWt6_wordExp6 (e : ℕ) (w : List (Fin 6)) :
    expWt6 e 1 (wordExp6 w) = wordWt6 e w := by
  induction w with
  | nil => simp [wordExp6, wordWt6, expWt6]
  | cons t w ih =>
    simp only [wordExp6, expWt6_add, expWt6_single, ih, wordWt6, List.map_cons, List.sum_cons, stepWt6]

lemma deriv6_zero (f : Jets6) : deriv6 0 f = f := by simp [deriv6]

lemma deriv6_zero_poly (α : Fin 6 →₀ ℕ) : deriv6 α 0 = 0 := by
  unfold deriv6
  iterate 6 rw [Function.iterate_fixed (map_zero _)]

lemma deriv6_add_poly (α : Fin 6 →₀ ℕ) (f g : Jets6) :
    deriv6 α (f + g) = deriv6 α f + deriv6 α g := by
  have h1 : ∀ (i : Fin 6) (n : ℕ) (u v : Jets6),
      (MvPolynomial.pderiv i)^[n] (u + v) = (MvPolynomial.pderiv i)^[n] u + (MvPolynomial.pderiv i)^[n] v := by
    intro i n; induction n with
    | zero => intro _ _; rfl
    | succ n ih => intro u v; rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, map_add]
  unfold deriv6; simp_rw [h1]

private lemma pderiv_smul6 (i : Fin 6) (c : BaseField) (u : Jets6) :
    MvPolynomial.pderiv i (c • u) = c • MvPolynomial.pderiv i u :=
  (MvPolynomial.pderiv i).toLinearMap.map_smul c u

lemma deriv6_smul_poly (α : Fin 6 →₀ ℕ) (c : BaseField) (f : Jets6) :
    deriv6 α (c • f) = c • deriv6 α f := by
  have h1 : ∀ (i : Fin 6) (n : ℕ) (u : Jets6),
      (MvPolynomial.pderiv i)^[n] (c • u) = c • (MvPolynomial.pderiv i)^[n] u := by
    intro i n; induction n with
    | zero => intro _; rfl
    | succ n ih => intro u; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, pderiv_smul6]
  unfold deriv6; simp_rw [h1]

lemma pderiv_deriv6 (t : Fin 6) (α : Fin 6 →₀ ℕ) (f : Jets6) :
    MvPolynomial.pderiv t (deriv6 α f) = deriv6 (Finsupp.single t 1 + α) f := by
  fin_cases t
  · change MvPolynomial.pderiv (0 : Fin 6) (deriv6 α f) = deriv6 (Finsupp.single (0 : Fin 6) 1 + α) f
    unfold deriv6; simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ite_false, ite_true, zero_add]
    rw [(commute6 0 5).iterate_right, (commute6 0 4).iterate_right, (commute6 0 3).iterate_right,
      (commute6 0 2).iterate_right, (commute6 0 1).iterate_right, ← Function.iterate_succ_apply' (MvPolynomial.pderiv (0 : Fin 6)), Nat.add_comm 1]
  · change MvPolynomial.pderiv (1 : Fin 6) (deriv6 α f) = deriv6 (Finsupp.single (1 : Fin 6) 1 + α) f
    unfold deriv6; simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ite_false, ite_true, zero_add]
    rw [(commute6 1 5).iterate_right, (commute6 1 4).iterate_right, (commute6 1 3).iterate_right,
      (commute6 1 2).iterate_right, ← Function.iterate_succ_apply' (MvPolynomial.pderiv (1 : Fin 6)), Nat.add_comm 1]
  · change MvPolynomial.pderiv (2 : Fin 6) (deriv6 α f) = deriv6 (Finsupp.single (2 : Fin 6) 1 + α) f
    unfold deriv6; simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ite_false, ite_true, zero_add]
    rw [(commute6 2 5).iterate_right, (commute6 2 4).iterate_right, (commute6 2 3).iterate_right,
      ← Function.iterate_succ_apply' (MvPolynomial.pderiv (2 : Fin 6)), Nat.add_comm 1]
  · change MvPolynomial.pderiv (3 : Fin 6) (deriv6 α f) = deriv6 (Finsupp.single (3 : Fin 6) 1 + α) f
    unfold deriv6; simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ite_false, ite_true, zero_add]
    rw [(commute6 3 5).iterate_right, (commute6 3 4).iterate_right, ← Function.iterate_succ_apply' (MvPolynomial.pderiv (3 : Fin 6)), Nat.add_comm 1]
  · change MvPolynomial.pderiv (4 : Fin 6) (deriv6 α f) = deriv6 (Finsupp.single (4 : Fin 6) 1 + α) f
    unfold deriv6; simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ite_false, ite_true, zero_add]
    rw [(commute6 4 5).iterate_right, ← Function.iterate_succ_apply' (MvPolynomial.pderiv (4 : Fin 6)), Nat.add_comm 1]
  · change MvPolynomial.pderiv (5 : Fin 6) (deriv6 α f) = deriv6 (Finsupp.single (5 : Fin 6) 1 + α) f
    unfold deriv6; simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ite_false, ite_true, zero_add]
    rw [← Function.iterate_succ_apply' (MvPolynomial.pderiv (5 : Fin 6)), Nat.add_comm 1]

lemma iterateD6_eq_deriv6 (w : List (Fin 6)) (f : Jets6) :
    iterateD6 w f = deriv6 (wordExp6 w) f := by
  induction w with
  | nil => simp [iterateD6, wordExp6, deriv6]
  | cons t w ih => rw [iterateD6, ih, pderiv_deriv6, wordExp6]

lemma exists_word_of_exp6 (α : Fin 6 →₀ ℕ) :
    ∃ w : List (Fin 6), wordExp6 w = α ∧ w.length = ∑ i : Fin 6, α i ∧
      (α 4 = 0 → α 5 = 0 → ∀ t ∈ w, t.val < 4) := by
  let w : List (Fin 6) := List.replicate (α 0) (0 : Fin 6) ++ List.replicate (α 1) 1 ++
    List.replicate (α 2) 2 ++ List.replicate (α 3) 3 ++ List.replicate (α 4) 4 ++ List.replicate (α 5) 5
  have hrep : ∀ (t : Fin 6) (n : ℕ), wordExp6 (List.replicate n t) = Finsupp.single t n := by
    intro t n; induction n with
    | zero => simp [wordExp6]
    | succ n ih => rw [List.replicate_succ, wordExp6, ih, ← Finsupp.single_add, Nat.add_comm 1 n]
  have happ : ∀ u v : List (Fin 6), wordExp6 (u ++ v) = wordExp6 u + wordExp6 v := by
    intro u v; induction u with
    | nil => simp [wordExp6]
    | cons a u ih => simp [wordExp6, ih, add_assoc]
  refine ⟨w, ?_, ?_, ?_⟩
  · ext i
    simp only [w, happ, hrep, Finsupp.add_apply, Finsupp.single_apply]
    fin_cases i <;> simp
  · simp [w, Fin.sum_univ_six]; omega
  · intro h4 h5 t ht
    simp only [w, h4, h5, List.replicate_zero, List.append_nil, List.mem_append,
      List.mem_replicate] at ht
    rcases ht with (((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;> decide

private lemma pderiv_iter_mul (t : Fin 6) : ∀ (n : ℕ) (f g : Jets6),
    (MvPolynomial.pderiv t)^[n] (f * g) =
      ∑ k ∈ Finset.range (n + 1), ((n.choose k : BaseField)) • ((MvPolynomial.pderiv t)^[k] f * (MvPolynomial.pderiv t)^[n - k] g)
  | 0, f, g => by simp
  | n + 1, f, g => by
    rw [Function.iterate_succ_apply', pderiv_iter_mul t n f g, map_sum]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        MvPolynomial.pderiv t (((n.choose k : BaseField)) • ((MvPolynomial.pderiv t)^[k] f * (MvPolynomial.pderiv t)^[n - k] g)) =
        ((n.choose k : BaseField)) • ((MvPolynomial.pderiv t)^[k + 1] f * (MvPolynomial.pderiv t)^[n - k] g) +
        ((n.choose k : BaseField)) • ((MvPolynomial.pderiv t)^[k] f * (MvPolynomial.pderiv t)^[n - k + 1] g) := fun k _ => by
      rw [pderiv_smul6, MvPolynomial.pderiv_mul, smul_add, ← Function.iterate_succ_apply' (MvPolynomial.pderiv t) k f,
        ← Function.iterate_succ_apply' (MvPolynomial.pderiv t) (n - k) g]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hS1 : ∑ k ∈ Finset.range (n + 1), ((n.choose k : BaseField)) • ((MvPolynomial.pderiv t)^[k + 1] f * (MvPolynomial.pderiv t)^[n - k] g) =
        ∑ j ∈ Finset.range (n + 2), if j = 0 then (0 : Jets6) else ((n.choose (j - 1) : BaseField)) • ((MvPolynomial.pderiv t)^[j] f * (MvPolynomial.pderiv t)^[n + 1 - j] g) := by
      conv_rhs => rw [Finset.sum_range_succ', ite_eq_left rfl, add_zero]
      exact Finset.sum_congr rfl fun k _ => by simp
    have hS2 : ∑ k ∈ Finset.range (n + 1), ((n.choose k : BaseField)) • ((MvPolynomial.pderiv t)^[k] f * (MvPolynomial.pderiv t)^[n - k + 1] g) =
        ∑ j ∈ Finset.range (n + 2), if j = n + 1 then (0 : Jets6) else ((n.choose j : BaseField)) • ((MvPolynomial.pderiv t)^[j] f * (MvPolynomial.pderiv t)^[n + 1 - j] g) := by
      conv_rhs => rw [Finset.sum_range_succ, ite_eq_left rfl, add_zero]
      exact Finset.sum_congr rfl fun k hk => by have := Finset.mem_range.mp hk; rw [ite_eq_right (by omega), show n - k + 1 = n + 1 - k by omega]
    rw [hS1, hS2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : j ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    cases j with
    | zero => simp
    | succ j =>
      by_cases hjn : j = n
      · subst hjn; simp
      · rw [ite_eq_right (Nat.succ_ne_zero j), ite_eq_right (by omega), Nat.succ_sub_one, Nat.choose_succ_succ, Nat.cast_add, add_smul]

/-- Box of all exponent vectors `β ≤ α` in `Fin 6 →₀ ℕ`. -/
def subBox6 (α : Fin 6 →₀ ℕ) : Finset (Fin 6 →₀ ℕ) :=
  ((((((Finset.range (α 0 + 1)) ×ˢ Finset.range (α 1 + 1)) ×ˢ Finset.range (α 2 + 1)) ×ˢ
    Finset.range (α 3 + 1)) ×ˢ Finset.range (α 4 + 1)) ×ˢ Finset.range (α 5 + 1)).image
    fun x =>
      Finsupp.single 0 x.1.1.1.1.1 + Finsupp.single 1 x.1.1.1.1.2 + Finsupp.single 2 x.1.1.1.2 +
        Finsupp.single 3 x.1.1.2 + Finsupp.single 4 x.1.2 + Finsupp.single 5 x.2

lemma mem_subBox6 {α β : Fin 6 →₀ ℕ} : β ∈ subBox6 α ↔ ∀ i : Fin 6, β i ≤ α i := by
  constructor
  · intro h i
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
    simp only [Finset.mem_product, Finset.mem_range] at hx
    fin_cases i <;> simp <;> omega
  · intro h
    refine Finset.mem_image.mpr ⟨(((((β 0, β 1), β 2), β 3), β 4), β 5), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨⟨⟨⟨⟨Nat.lt_succ_of_le (h 0), Nat.lt_succ_of_le (h 1)⟩, Nat.lt_succ_of_le (h 2)⟩,
        Nat.lt_succ_of_le (h 3)⟩, Nat.lt_succ_of_le (h 4)⟩, Nat.lt_succ_of_le (h 5)⟩
    · ext i; fin_cases i <;> simp

lemma deriv6_mul (α : Fin 6 →₀ ℕ) (f g : Jets6) :
    deriv6 α (f * g) = ∑ β ∈ subBox6 α,
      (∏ i : Fin 6, ((α i).choose (β i) : BaseField)) • (deriv6 β f * deriv6 (α - β) g) := by
  have hiter_add : ∀ (t : Fin 6) (n : ℕ) (u v : Jets6),
      (MvPolynomial.pderiv t)^[n] (u + v) = (MvPolynomial.pderiv t)^[n] u + (MvPolynomial.pderiv t)^[n] v := fun t n => by
    induction n with | zero => intro _ _; rfl | succ n ihn => intro u v; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', ihn, map_add]
  have hiter_sum : ∀ (t : Fin 6) (n : ℕ) (s : Finset ℕ) (F : ℕ → Jets6),
      (MvPolynomial.pderiv t)^[n] (∑ x ∈ s, F x) = ∑ x ∈ s, (MvPolynomial.pderiv t)^[n] (F x) := fun t n s F => by
    induction s using Finset.induction_on with | empty => simp [Function.iterate_fixed (map_zero _)] | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hiter_add, ih]
  have hiter_smul : ∀ (t : Fin 6) (n : ℕ) (c : BaseField) (u : Jets6),
      (MvPolynomial.pderiv t)^[n] (c • u) = c • (MvPolynomial.pderiv t)^[n] u := fun t n c => by
    induction n with | zero => intro _; rfl | succ n ih => intro u; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, pderiv_smul6]
  unfold deriv6
  rw [pderiv_iter_mul 0]
  simp_rw [hiter_sum 1, hiter_smul 1, pderiv_iter_mul 1, Finset.smul_sum,
    hiter_sum 2, hiter_smul 2, pderiv_iter_mul 2, Finset.smul_sum,
    hiter_sum 3, hiter_smul 3, pderiv_iter_mul 3, Finset.smul_sum,
    hiter_sum 4, hiter_smul 4, pderiv_iter_mul 4, Finset.smul_sum,
    hiter_sum 5, hiter_smul 5, pderiv_iter_mul 5, Finset.smul_sum]
  symm
  let prod6 := (((((Finset.range (α 0 + 1)) ×ˢ Finset.range (α 1 + 1)) ×ˢ Finset.range (α 2 + 1)) ×ˢ
    Finset.range (α 3 + 1)) ×ˢ Finset.range (α 4 + 1)) ×ˢ Finset.range (α 5 + 1)
  let mkExp : (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) → (Fin 6 →₀ ℕ) := fun x =>
    Finsupp.single 0 x.1.1.1.1.1 + Finsupp.single 1 x.1.1.1.1.2 + Finsupp.single 2 x.1.1.1.2 +
      Finsupp.single 3 x.1.1.2 + Finsupp.single 4 x.1.2 + Finsupp.single 5 x.2
  have hinj : Set.InjOn mkExp prod6 := fun x _ y _ hxy =>
    Prod.ext (Prod.ext (Prod.ext (Prod.ext (Prod.ext
      (by simpa [mkExp] using DFunLike.congr_fun hxy 0) (by simpa [mkExp] using DFunLike.congr_fun hxy 1))
      (by simpa [mkExp] using DFunLike.congr_fun hxy 2)) (by simpa [mkExp] using DFunLike.congr_fun hxy 3))
      (by simpa [mkExp] using DFunLike.congr_fun hxy 4)) (by simpa [mkExp] using DFunLike.congr_fun hxy 5)
  change ∑ β ∈ prod6.image mkExp, _ = _
  rw [Finset.sum_image hinj]; simp only [prod6, Finset.sum_product]
  refine Finset.sum_congr rfl fun k0 _ => Finset.sum_congr rfl fun k1 _ =>
    Finset.sum_congr rfl fun k2 _ => Finset.sum_congr rfl fun k3 _ =>
      Finset.sum_congr rfl fun k4 _ => Finset.sum_congr rfl fun k5 _ => ?_
  have hc0 : mkExp (((((k0, k1), k2), k3), k4), k5) 0 = k0 := by simp [mkExp]
  have hc1 : mkExp (((((k0, k1), k2), k3), k4), k5) 1 = k1 := by simp [mkExp]
  have hc2 : mkExp (((((k0, k1), k2), k3), k4), k5) 2 = k2 := by simp [mkExp]
  have hc3 : mkExp (((((k0, k1), k2), k3), k4), k5) 3 = k3 := by simp [mkExp]
  have hc4 : mkExp (((((k0, k1), k2), k3), k4), k5) 4 = k4 := by simp [mkExp]
  have hc5 : mkExp (((((k0, k1), k2), k3), k4), k5) 5 = k5 := by simp [mkExp]
  simp only [Fin.prod_univ_six, Finsupp.tsub_apply, hc0, hc1, hc2, hc3, hc4, hc5, smul_smul]; congr 1; ring

/-- Single-`Nat` lexicographic key `(∑ β i, lex(β))` for strong induction on `Fin 6 →₀ ℕ`. -/
def lexCode6 (M : ℕ) (β : Fin 6 →₀ ℕ) : ℕ :=
  (∑ i : Fin 6, β i) * M ^ 6 +
    (β 0 * M ^ 5 + β 1 * M ^ 4 + β 2 * M ^ 3 + β 3 * M ^ 2 + β 4 * M + β 5)

private lemma base_step_lt {a r M B : ℕ} (ha : a < M) (hr : r < B) : a * B + r < M * B := by
  have h1 : a + 1 ≤ M := ha
  calc a * B + r < a * B + B := Nat.add_lt_add_left hr _
    _ = (a + 1) * B := by ring
    _ ≤ M * B := Nat.mul_le_mul_right B h1

lemma lexCode6_tail_lt {M : ℕ} {u : Fin 6 →₀ ℕ} (hu : ∀ i, u i < M) :
    u 0 * M ^ 5 + u 1 * M ^ 4 + u 2 * M ^ 3 + u 3 * M ^ 2 + u 4 * M + u 5 < M ^ 6 := by
  have p1 : u 4 * M + u 5 < M ^ 2 := by rw [pow_two]; exact base_step_lt (hu 4) (hu 5)
  have p2 : u 3 * M ^ 2 + (u 4 * M + u 5) < M ^ 3 := by rw [show M ^ 3 = M * M ^ 2 by ring]; exact base_step_lt (hu 3) p1
  have p3 : u 2 * M ^ 3 + (u 3 * M ^ 2 + (u 4 * M + u 5)) < M ^ 4 := by rw [show M ^ 4 = M * M ^ 3 by ring]; exact base_step_lt (hu 2) p2
  have p4 : u 1 * M ^ 4 + (u 2 * M ^ 3 + (u 3 * M ^ 2 + (u 4 * M + u 5))) < M ^ 5 := by rw [show M ^ 5 = M * M ^ 4 by ring]; exact base_step_lt (hu 1) p3
  have p5 : u 0 * M ^ 5 + (u 1 * M ^ 4 + (u 2 * M ^ 3 + (u 3 * M ^ 2 + (u 4 * M + u 5)))) < M ^ 6 := by
    rw [show M ^ 6 = M * M ^ 5 by ring]; exact base_step_lt (hu 0) p4
  omega

lemma lexCode6_add_lt_of_lt {M : ℕ} {α₀ β β₁ : Fin 6 →₀ ℕ}
    (hβ₁_le : ∀ i, β₁ i ≤ α₀ i + β i)
    (_hM : ∀ i, α₀ i + β i < M)
    (hgt : lexCode6 M α₀ < lexCode6 M β₁) :
    lexCode6 M (α₀ + β - β₁) < lexCode6 M β := by
  have h1 : ∀ i, (α₀ + β - β₁) i + β₁ i = α₀ i + β i := fun i => by
    simp only [Finsupp.tsub_apply, Finsupp.add_apply]; have := hβ₁_le i; omega
  have hsum : (∑ i : Fin 6, (α₀ + β - β₁) i) + ∑ i : Fin 6, β₁ i =
      (∑ i : Fin 6, α₀ i) + ∑ i : Fin 6, β i := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => h1 i
  have htail : ((α₀ + β - β₁) 0 * M ^ 5 + (α₀ + β - β₁) 1 * M ^ 4 + (α₀ + β - β₁) 2 * M ^ 3 +
      (α₀ + β - β₁) 3 * M ^ 2 + (α₀ + β - β₁) 4 * M + (α₀ + β - β₁) 5) +
      (β₁ 0 * M ^ 5 + β₁ 1 * M ^ 4 + β₁ 2 * M ^ 3 + β₁ 3 * M ^ 2 + β₁ 4 * M + β₁ 5) =
      (α₀ 0 * M ^ 5 + α₀ 1 * M ^ 4 + α₀ 2 * M ^ 3 + α₀ 3 * M ^ 2 + α₀ 4 * M + α₀ 5) +
      (β 0 * M ^ 5 + β 1 * M ^ 4 + β 2 * M ^ 3 + β 3 * M ^ 2 + β 4 * M + β 5) := by
    have e0 := h1 0; have e1 := h1 1; have e2 := h1 2; have e3 := h1 3; have e4 := h1 4; have e5 := h1 5
    have hadd : ∀ x y z w k : ℕ, x + y = z + w → x * k + y * k = z * k + w * k := fun _ _ _ _ _ h => by
      rw [← add_mul, ← add_mul, h]
    have c0 := hadd _ _ _ _ (M ^ 5) e0; have c1 := hadd _ _ _ _ (M ^ 4) e1
    have c2 := hadd _ _ _ _ (M ^ 3) e2; have c3 := hadd _ _ _ _ (M ^ 2) e3
    have c4 := hadd _ _ _ _ M e4
    omega
  have hsumM : (∑ i : Fin 6, (α₀ + β - β₁) i) * M ^ 6 + (∑ i : Fin 6, β₁ i) * M ^ 6 =
      (∑ i : Fin 6, α₀ i) * M ^ 6 + (∑ i : Fin 6, β i) * M ^ 6 := by
    rw [← add_mul, ← add_mul, hsum]
  unfold lexCode6 at hgt ⊢
  omega

lemma lexCode6_inj {M : ℕ} {α β : Fin 6 →₀ ℕ} (hα : ∀ i, α i < M) (hβ : ∀ i, β i < M)
    (heq : lexCode6 M α = lexCode6 M β) : α = β := by
  have hd : ∀ {a b r s B : ℕ}, r < B → s < B → a * B + r = b * B + s → a = b ∧ r = s := by
    intro a b r s B hr hs h
    have hab : a = b := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h1
      · have hle : (a + 1) * B ≤ b * B := Nat.mul_le_mul_right B h1
        have : a * B + r < (a + 1) * B := by rw [add_mul, one_mul]; omega
        omega
      · have hle : (b + 1) * B ≤ a * B := Nat.mul_le_mul_right B h1
        have : b * B + s < (b + 1) * B := by rw [add_mul, one_mul]; omega
        omega
    exact ⟨hab, by subst hab; omega⟩
  have ht6 := (hd (lexCode6_tail_lt hα) (lexCode6_tail_lt hβ) heq).2
  have b1 : ∀ u : Fin 6 →₀ ℕ, (∀ i, u i < M) → u 4 * M + u 5 < M ^ 2 := fun u hu => by
    rw [pow_two]; exact base_step_lt (hu 4) (hu 5)
  have b2 : ∀ u : Fin 6 →₀ ℕ, (∀ i, u i < M) → u 3 * M ^ 2 + (u 4 * M + u 5) < M ^ 3 := fun u hu => by
    rw [show M ^ 3 = M * M ^ 2 by ring]; exact base_step_lt (hu 3) (b1 u hu)
  have b3 : ∀ u : Fin 6 →₀ ℕ, (∀ i, u i < M) → u 2 * M ^ 3 + (u 3 * M ^ 2 + (u 4 * M + u 5)) < M ^ 4 := fun u hu => by
    rw [show M ^ 4 = M * M ^ 3 by ring]; exact base_step_lt (hu 2) (b2 u hu)
  have b4 : ∀ u : Fin 6 →₀ ℕ, (∀ i, u i < M) → u 1 * M ^ 4 + (u 2 * M ^ 3 + (u 3 * M ^ 2 + (u 4 * M + u 5))) < M ^ 5 := fun u hu => by
    rw [show M ^ 5 = M * M ^ 4 by ring]; exact base_step_lt (hu 1) (b3 u hu)
  have ⟨e0, r4⟩ := hd (a := α 0) (b := β 0) (b4 α hα) (b4 β hβ) (by omega)
  have ⟨e1, r3⟩ := hd (a := α 1) (b := β 1) (b3 α hα) (b3 β hβ) r4
  have ⟨e2, r2⟩ := hd (a := α 2) (b := β 2) (b2 α hα) (b2 β hβ) r3
  have ⟨e3, r1⟩ := hd (a := α 3) (b := β 3) (b1 α hα) (b1 β hβ) r2
  have ⟨e4, e5⟩ := hd (a := α 4) (b := β 4) (hα 5) (hβ 5) r1
  ext i; fin_cases i <;> assumption

private lemma deriv6_static_eq_zero {S_Q : Poly5s} (hSz : IsZFree5 S_Q) {α : Fin 6 →₀ ℕ}
    (h45 : α 4 ≠ 0 ∨ α 5 ≠ 0) :
    deriv6 α (pack6 BaseField (Polynomial.C S_Q)) = 0 := by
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
      rw [(commute6 t 5).iterate_right, (commute6 t 4).iterate_right, (commute6 t 3).iterate_right,
        (commute6 t 2).iterate_right, (commute6 t 1).iterate_right, (commute6 t 0).iterate_right]
    rw [hcomm, ht, deriv6_zero_poly]
  exact h45.elim (hkill 4 (pderiv_z_pack6_C_static hSz)) (hkill 5 (pderiv_v_pack6_C S_Q))

private lemma choose_ne_zero_baseField {n k : ℕ} (hkn : k ≤ n) (hn : n < p7000) :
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

/-- **Spatial-order `r_cut` static-factor stripping on `Window6` donors (`window6_strip_static_rcut`):**
Generalizes `window6_strip_static_sharp` to any spatial-order cutoff `r_cut >= 1` (`m < p7000`).
Splits `Q = C S_Q * Q_mov` (`IsZFree5 S_Q`, `NoStaticFactor6 Q_mov`) and partitions `Γ` into:
- `Γ_hi`: marks where ALL spatial derivatives of `C S_Q` of length `< r_cut` vanish,
- `Γ_mov`: marks where SOME spatial derivative of `C S_Q` of length `< r_cut` is nonzero,
proving `Q_mov` retains full `Window6` order `m - (r_cut - 1) * e` on `Γ_mov`! -/
theorem window6_strip_static_rcut {h A_fam : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A_fam M Γ) {C : Cap5} {A0 A1 e m g0 g1 r_cut : ℕ}
    (he : 0 < e) (hrc : 1 ≤ r_cut) (hrc_le : (r_cut - 1) * e ≤ m) (hm : m < p7000)
    (hwin : Window6 (dense6 M F Γ (C, A0) A1 e m) g0 g1) :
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
      Q_mov ∈ dense6 M F Γ_mov (subCap5 C (rawCap5 S_Q), A0) A1 e (m - (r_cut - 1) * e) ∧
      (∀ i ≤ g0, ∀ j ≤ g1,
        ∃ r ∈ dense6 M F Γ_mov (subCap5 C (rawCap5 S_Q), A0) A1 e (m - (r_cut - 1) * e),
          pack6 BaseField r = mix6 i j (pack6 BaseField Q_mov)) := by
  obtain ⟨Q, hQ0, hQd, hQwin⟩ := hwin
  obtain ⟨S_Q, Q_mov, hSz, hS0, hmov_nsf, hmov0, hQeq⟩ := exists_static_moving_factor6 Q hQ0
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
        dense6 M F Γ_mov (subCap5 C (rawCap5 S_Q), A0) A1 e (m - (r_cut - 1) * e) := by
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
    have hAB : ∀ α : Fin 6 →₀ ℕ, expWt6 e 1 α ≤ m → deriv6 α (A * B) ∈ P := by
      intro α hα
      obtain ⟨u, hu_exp, _, _⟩ := exists_word_of_exp6 α
      have hwu : wordWt6 e u ≤ m := by rw [← expWt6_wordExp6, hu_exp]; exact hα
      have hu_mem := hrd.2 γ hγΓ u hwu
      rw [hprod, iterateD6_eq_deriv6, hu_exp] at hu_mem
      exact hu_mem
    let M0 := r_cut + m + 2
    -- Collect all spatial exponent vectors of total sum < r_cut where deriv6 α A ∉ P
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
    have hα₀_wt : expWt6 e 1 α₀ = e * ∑ t : Fin 6, α₀ t := by
      simp only [expWt6, Fin.sum_univ_six, hα₀_4, hα₀_5]
      change e * α₀ 0 + e * α₀ 1 + e * α₀ 2 + e * α₀ 3 + 1 * 0 + 1 * 0 =
        e * (α₀ 0 + α₀ 1 + α₀ 2 + α₀ 3 + 0 + 0)
      ring
    have hα₀_wt_le : expWt6 e 1 α₀ ≤ (r_cut - 1) * e := by
      rw [hα₀_wt, mul_comm]; exact Nat.mul_le_mul_right e (by omega)
    -- Strong induction on `lexCode6 M0 β` for `expWt6 e 1 β ≤ m - (r_cut - 1) * e`
    have hmain : ∀ K : ℕ, ∀ β : Fin 6 →₀ ℕ, lexCode6 M0 β = K →
        expWt6 e 1 β ≤ m - (r_cut - 1) * e → deriv6 β B ∈ P := by
      intro K
      induction K using Nat.strong_induction_on with
      | ind K ih =>
        intro β hK hβ_wt
        have htot_wt : expWt6 e 1 (α₀ + β) ≤ m := by rw [expWt6_add]; omega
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
          · rw [deriv6_static_eq_zero hSz h45, zero_mul]; exact P.zero_mem
          · push Not at h45
            have hM_bound : ∀ t : Fin 6, α₀ t + β t < M0 := fun t => by
              have h1 : α₀ t ≤ r_cut := by have := Finset.single_le_sum (f := fun j : Fin 6 => α₀ j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t); omega
              have h2 : β t ≤ expWt6 e 1 β := by
                have hst := Finset.single_le_sum (f := fun j : Fin 6 => (if j.val < 4 then e else 1) * β j)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
                have hpos : 1 ≤ (if t.val < 4 then e else 1) := by split_ifs <;> omega
                exact (Nat.le_mul_of_pos_left (β t) hpos).trans hst
              change α₀ t + β t < r_cut + m + 2; omega
            have hβ₁_ltM : ∀ t, β₁ t < M0 := fun t => lt_of_le_of_lt (hβ₁_le t) (hM_bound t)
            have hα₀_ltM : ∀ t, α₀ t < M0 := fun t => lt_of_le_of_lt (Nat.le_add_right _ _) (hM_bound t)
            have hlex_ne : lexCode6 M0 β₁ ≠ lexCode6 M0 α₀ :=
              fun heq => hβ₁_ne (lexCode6_inj hβ₁_ltM hα₀_ltM heq)
            rcases lt_or_gt_of_ne hlex_ne with hlt | hgt
            · -- β₁ < α₀ in lexCode6 => ∑ β₁ ≤ ∑ α₀ < r_cut, so β₁ would be in candSet if deriv6 β₁ A ∉ P
              have hβ₁_sum : ∑ t : Fin 6, β₁ t ≤ ∑ t : Fin 6, α₀ t := by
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
            · -- α₀ < β₁ in lexCode6 => β₂ = α₀ + β - β₁ has smaller lexCode6 and smaller-or-equal weight
              have hlt_K : lexCode6 M0 (α₀ + β - β₁) < K :=
                hK ▸ lexCode6_add_lt_of_lt hβ₁_le hM_bound hgt
              have hβ₁_sum_ge : ∑ t : Fin 6, α₀ t ≤ ∑ t : Fin 6, β₁ t := by
                by_contra hsm; push Not at hsm
                have htail_lt := lexCode6_tail_lt hβ₁_ltM
                have hmul : ((∑ t : Fin 6, β₁ t) + 1) * M0 ^ 6 ≤ (∑ t : Fin 6, α₀ t) * M0 ^ 6 :=
                  Nat.mul_le_mul_right _ hsm
                rw [add_mul, one_mul] at hmul
                unfold lexCode6 at hgt; omega
              have hβ₁_wt : expWt6 e 1 β₁ = e * ∑ t : Fin 6, β₁ t := by
                simp only [expWt6, Fin.sum_univ_six, h45.1, h45.2]
                change e * β₁ 0 + e * β₁ 1 + e * β₁ 2 + e * β₁ 3 + 1 * 0 + 1 * 0 =
                  e * (β₁ 0 + β₁ 1 + β₁ 2 + β₁ 3 + 0 + 0)
                ring
              have hwt_add : expWt6 e 1 (α₀ + β - β₁) + expWt6 e 1 β₁ = expWt6 e 1 α₀ + expWt6 e 1 β := by
                rw [← expWt6_add, ← expWt6_add]
                congr 1; ext t; have := hβ₁_le t; simp only [Finsupp.add_apply, Finsupp.tsub_apply] at this ⊢; omega
              have hβ₂_wt : expWt6 e 1 (α₀ + β - β₁) ≤ expWt6 e 1 β := by
                have hge : expWt6 e 1 α₀ ≤ expWt6 e 1 β₁ := by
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
          · have hst := Finset.single_le_sum (f := fun j : Fin 6 => (if j.val < 4 then e else 1) * (α₀ + β) j)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
            have hle_m : (α₀ + β) t ≤ m := by
              have h1 : (α₀ + β) t ≤ e * (α₀ + β) t := Nat.le_mul_of_pos_left _ he
              have h2 : e * (α₀ + β) t ≤ expWt6 e 1 (α₀ + β) := by simpa [expWt6, ht] using hst
              omega
            exact choose_ne_zero_baseField (by simp) (hle_m.trans_lt hm)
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
    exact hmain (lexCode6 M0 (wordExp6 w)) (wordExp6 w) rfl (by rw [expWt6_wordExp6]; exact hw)
  refine ⟨S_Q, Q_mov, hSz, hS0, hScap, hSle, hmov_nsf, hmov0, hpart.1, hpart.2, ?_, ?_⟩
  · have h0 := hmem_ij 0 (Nat.zero_le _) 0 (Nat.zero_le _)
    rw [mix6, Function.iterate_zero_apply, Function.iterate_zero_apply, AlgEquiv.symm_apply_apply] at h0
    exact h0
  · intro i hi j hj
    exact ⟨(pack6 BaseField).symm (mix6 i j (pack6 BaseField Q_mov)), hmem_ij i hi j hj,
      AlgEquiv.apply_symm_apply _ _⟩

/-! #### 1.3 General Rational Weights `(e, q0)`, `static_mem_part_e6`, and `1000/1001` Fees -/

lemma dense6Q_flow {h A_fam : ℕ} {u del} {M : P1.ModelAt h u del} {Γ : Finset K}
    {F : P1.FamilyAt A_fam M Γ} {A : Finset K}
    {C : Cap5} {A0 A1 e q0 m n : ℕ} {D : Op6} {f : Poly6}
    (hD : allowed6 D) (hqe : q0 ≤ e) (hf : f ∈ dense6Q M F A (C, A0) A1 e q0 m)
    (hle : n + e ≤ m) : act6 D f ∈ dense6Q M F A (C, A0) A1 e q0 n := by
  refine ⟨act6_size6 hf.1 hD, fun γ hγ w hw => ?_⟩
  rw [packed_act6, word6_commutes hD]
  exact mark6_move hD (hf.2 γ hγ w (by omega)) fun i => by
    have h := hf.2 γ hγ (i :: w) (by
      simp only [wordWt6Q, List.map_cons, List.sum_cons]
      have := stepWt6Q_le hqe i
      change stepWt6Q e q0 i + wordWt6Q e q0 w ≤ m; omega)
    rwa [iterateD6] at h

/-- Weighted `(q0, q0)` triangle for `axesLayer6Q`. -/
def tri6Q (q0 n : ℕ) : Finset (ℕ × ℕ) := if n = 0 then ∅ else triangle q0 q0 n

lemma mem_tri6Q {q0 n : ℕ} (hq : 0 < q0) {u : ℕ × ℕ} :
    u ∈ tri6Q q0 n ↔ q0 * u.1 + q0 * u.2 < n := by
  unfold tri6Q
  split_ifs with hn
  · subst hn; simp
  · exact triangle_small hq hq (Nat.pos_of_ne_zero hn)

lemma tri6Q_bound {q0 : ℕ} (hq : 0 < q0) (n : ℕ) :
    n ^ 2 ≤ (2 * q0 * q0) * (tri6Q q0 n).card := by
  unfold tri6Q
  split_ifs with hn
  · subst hn; simp
  · exact triangle_bound hq hq n

lemma mem_filtered6_tri6Q_iff {W : Ideal Jets6} {q0 n : ℕ} (hq : 0 < q0) {f : Jets6} :
    f ∈ filtered6 W (tri6Q q0 n) ↔ ∀ i j, q0 * i + q0 * j < n → mix6 i j f ∈ W := by
  constructor
  · intro hf i j hij
    simpa only [one_mul] using hf (i, j) ((mem_tri6Q hq).mpr hij) 1
  · intro hf u hu s
    have hlt := (mem_tri6Q hq).mp hu
    exact leibniz_mix6 fun k l t s' hk hl =>
      Or.inr (hf t s' (by nlinarith))

def axesLayer6Q {W : Ideal Jets6} (hp : W.IsPrime) {q0 : ℕ} (hq : 0 < q0) : Layer6 W where
  part n := filtered6 W (tri6Q q0 n)
  zero := top_unique fun _ _ => (mem_filtered6_tri6Q_iff hq).mpr fun _ _ h => (Nat.not_lt_zero _ h).elim
  down := fun h _ hf => (mem_filtered6_tri6Q_iff hq).mpr fun i j hij =>
    (mem_filtered6_tri6Q_iff hq).mp hf i j (hij.trans_le h)
  mul := fun {n m f g} hf hg => (mem_filtered6_tri6Q_iff hq).mpr fun i j hij =>
    leibniz_mix6 fun k l t s hk hl => by
      by_cases h1 : q0 * k + q0 * l < n
      · exact Or.inl ((mem_filtered6_tri6Q_iff hq).mp hf k l h1)
      · exact Or.inr ((mem_filtered6_tri6Q_iff hq).mp hg t s (by nlinarith))
  sat := fun {n f g} hfg hg => (mem_filtered6_tri6Q_iff hq).mpr fun i j hij => by
    suffices h : ∀ d : ℕ, ∀ i j : ℕ, i + j = d → q0 * i + q0 * j < n → mix6 i j f ∈ W from
      h (i + j) i j rfl hij
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i j heq hd
      have hlead := mix6_mul_leading (W := W) (i := i) (j := j) (f := f) (g := g)
        fun k l hk hl hlt => ih (k + l) (by omega) k l rfl (by nlinarith)
      have hprod : mix6 i j (f * g) ∈ W := (mem_filtered6_tri6Q_iff hq).mp hfg i j hd
      exact (hp.mem_or_mem ((W.sub_mem_iff_right hprod).mp hlead)).resolve_right hg

lemma Paid6_axesLayer6Q {W : Ideal Jets6} {x y : Jets6} (h : Axes6 W x y) {q0 : ℕ} (hq : 0 < q0) :
    Paid6 h.prime (axesLayer6Q h.prime hq) 2 (2 * q0 * q0) := fun n _ hle => by
  have h1 : ((n ^ 2 : ℕ) : ℕ∞) ≤ (((2 * q0 * q0) * (tri6Q q0 n).card : ℕ) : ℕ∞) := Nat.cast_le.mpr (tri6Q_bound hq n)
  rw [Nat.cast_mul] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (axes6_lower_bound h (tri6Q q0 n) fun u hu => by
    have hlt := (mem_tri6Q hq).mp hu; have := Nat.le_mul_of_pos_left u.1 hq; have := Nat.le_mul_of_pos_left u.2 hq; omega) zero_le)

lemma axesLayer6Q_mem_of_killed {W : Ideal Jets6} (hp : W.IsPrime) {q0 : ℕ} (hq0 : 0 < q0) {q : Jets6}
    (hq : q ∈ W) (hz : MvPolynomial.pderiv (4 : Fin 6) q = 0) (hv : MvPolynomial.pderiv (5 : Fin 6) q = 0) (k : ℕ) :
    q ∈ (axesLayer6Q hp hq0).part k := (mem_filtered6_tri6Q_iff hq0).mpr fun i j _ => by
  have h1 := mix6_mul_fixed hz hv i j 1; rw [one_mul] at h1; rw [h1]; exact W.mul_mem_left _ hq

def seedLayer6Q {W : Ideal Jets6} (hp : W.IsPrime) (t : Fin 6) (q0 : ℕ) : Layer6 W := push6 (start6 hp) (basic6 t) q0
def seedsLayer6Q {W : Ideal Jets6} (hp : W.IsPrime) (q0 : ℕ) : Layer6 W := push6 (push6 (start6 hp) (basic6 5) q0) (basic6 4) q0

lemma Paid6_seedLayer6Q {W : Ideal Jets6} (hp : W.IsPrime) {t : Fin 6} {q0 : ℕ} (hq0 : 0 < q0) (hm : movingAt6 W t) :
    Paid6 hp (seedLayer6Q hp t q0) 1 q0 := by
  obtain ⟨q, hq, hDq⟩ := hm; unfold seedLayer6Q
  simpa using (ready6 hp).lift hq0 (unlimited6 hp hq) (show basic6 t q ∉ W from hDq)

lemma push6_mem_part_self {W : Ideal Jets6} {I : Layer6 W} {D : Op6} {c : ℕ} {q : Jets6} (hq : q ∈ I.part c) :
    q ∈ (push6 I D c).part c := push6_iff.mpr fun i => by
  cases i with
  | zero => simpa using hq
  | succ i => rw [Nat.sub_eq_zero_of_le (Nat.le_mul_of_pos_right c (Nat.succ_pos i)), I.zero]; exact Submodule.mem_top

/-- **Static `R` carries weight `e` in ANY `Tower6` filtration (`static_mem_part_e6_foldl`).** -/
theorem static_mem_part_e6_foldl {W : Ideal Jets6} {I0 : Layer6 W} {e : ℕ} {q : Jets6}
    (h0 : ∀ k, q ∈ I0.part k) (Ds : List Op6) : q ∈ (Ds.foldl (fun I D => push6 I D e) I0).part e := by
  have hgen : ∀ (L : List Op6) (I : Layer6 W), q ∈ I.part e → q ∈ (L.foldl (fun J D => push6 J D e) I).part e := fun L => by
    induction L with | nil => exact fun _ hI => hI | cons D L ih => exact fun I hI => ih (push6 I D e) (push6_mem_part_self hI)
  exact hgen Ds I0 (h0 e)

/-- **Static `R` membership in `(start6 / seed / seeds / axes)` + arbitrary spatial pushes (`static_mem_part_e6`).** -/
theorem static_mem_part_e6 {W : Ideal Jets6} (hp : W.IsPrime) {q : Jets6} (hqW : q ∈ W)
    (hz : MvPolynomial.pderiv (4 : Fin 6) q = 0) (hv : MvPolynomial.pderiv (5 : Fin 6) q = 0)
    {q0 : ℕ} (hq0 : 0 < q0) (e : ℕ) (Ds : List Op6) :
    q ∈ (Ds.foldl (fun I D => push6 I D e) (start6 hp)).part e ∧
    q ∈ (Ds.foldl (fun I D => push6 I D e) (seedLayer6Q hp 4 q0)).part e ∧
    q ∈ (Ds.foldl (fun I D => push6 I D e) (seedLayer6Q hp 5 q0)).part e ∧
    q ∈ (Ds.foldl (fun I D => push6 I D e) (seedsLayer6Q hp q0)).part e ∧
    q ∈ (Ds.foldl (fun I D => push6 I D e) (axesLayer6Q hp hq0)).part e :=
  ⟨static_mem_part_e6_foldl (unlimited6 hp hqW) Ds,
   static_mem_part_e6_foldl (preserve6 (unlimited6 hp hqW) hz q0) Ds,
   static_mem_part_e6_foldl (preserve6 (unlimited6 hp hqW) hv q0) Ds,
   static_mem_part_e6_foldl (preserve6 (preserve6 (unlimited6 hp hqW) hv q0) hz q0) Ds,
   static_mem_part_e6_foldl (axesLayer6Q_mem_of_killed hp hq0 hqW hz hv) Ds⟩

lemma point_rank6Q {h A_fam : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A_fam M Γ) (γ : K) (hp : (liftIdeal6 (mark6 M F γ)).IsPrime) {e q0 : ℕ} (he : 0 < e) (hq0 : 0 < q0) :
    Paid6 hp (push6 (push6 (push6 (push6 (seedsLayer6Q hp q0) (basic6 3) e) (basic6 2) e) (basic6 1) e) (basic6 0) e)
      6 (720 * (q0 ^ 2 * e ^ 4)) := by
  have hl (i) : basic6 i (pin6 M F γ i) ∉ liftIdeal6 (mark6 M F γ) := by rw [pin6_move, ite_eq_left rfl]; exact Ideal.IsPrime.one_notMem hp
  have hn (i j : Fin 6) (hne : i ≠ j) : basic6 j (pin6 M F γ i) = 0 := by rw [pin6_move, ite_eq_right hne.symm]
  have hz (i) := unlimited6 hp (pin6_mem M F γ i)
  have h1 := (ready6 hp).lift hq0 (hz 5) (hl 5)
  have h2 := h1.lift hq0 (preserve6 (hz 4) (hn 4 5 (by decide)) q0) (hl 4)
  have h3 := h2.lift he (preserve6 (preserve6 (hz 3) (hn 3 5 (by decide)) q0) (hn 3 4 (by decide)) q0) (hl 3)
  have h4 := h3.lift he (preserve6 (preserve6 (preserve6 (hz 2) (hn 2 5 (by decide)) q0) (hn 2 4 (by decide)) q0) (hn 2 3 (by decide)) e) (hl 2)
  have h5 := h4.lift he (preserve6 (preserve6 (preserve6 (preserve6 (hz 1) (hn 1 5 (by decide)) q0) (hn 1 4 (by decide)) q0) (hn 1 3 (by decide)) e) (hn 1 2 (by decide)) e) (hl 1)
  have h6 := h5.lift he (preserve6 (preserve6 (preserve6 (preserve6 (preserve6 (hz 0) (hn 0 5 (by decide)) q0) (hn 0 4 (by decide)) q0) (hn 0 3 (by decide)) e) (hn 0 2 (by decide)) e) (hn 0 1 (by decide)) e) (hl 0)
  rwa [show (5 + 1) * e * ((4 + 1) * e * ((3 + 1) * e * ((2 + 1) * e * ((1 + 1) * q0 * ((0 + 1) * q0 * 1))))) = 720 * (q0 ^ 2 * e ^ 4) by ring] at h6

private lemma fee_compare_1001 {c0 A w S P d : ℕ} (hc0 : 0 < c0) (hA : 0 < A) (hw0 : 0 < w)
    (hpow : (p7000 + S) ^ d * 1000 ≤ p7000 ^ d * 1001)
    (hw : 1001 * A * w ≤ 1000 * P) :
    c0 * A * (p7000 + S) ^ d * (w - 1) < p7000 ^ d * (c0 * P) := by
  apply Nat.lt_of_mul_lt_mul_right (a := 1000)
  calc c0 * A * (p7000 + S) ^ d * (w - 1) * 1000
      = c0 * ((p7000 + S) ^ d * 1000) * (A * (w - 1)) := by ring
    _ ≤ c0 * (p7000 ^ d * 1001) * (A * (w - 1)) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)
    _ = c0 * p7000 ^ d * (1001 * A * (w - 1)) := by ring
    _ < c0 * p7000 ^ d * (1001 * A * w) :=
        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left (by omega) (by positivity))
          (Nat.mul_pos hc0 (pow_pos (by decide) d))
    _ ≤ c0 * p7000 ^ d * (1000 * P) := Nat.mul_le_mul_left _ hw
    _ = p7000 ^ d * (c0 * P) * 1000 := by ring

/-- `1000 / 1001` correction `fee4` valid for `v + d + m + l <= 425000` (for `QuadStaticCut7065` & `Suite_3`). -/
lemma Paid6.fee4_1001 {W : Ideal Jets6} {I : Layer6 W} {hp : W.IsPrime} {A w : ℕ}
    (h : Paid6 hp I 4 (24 * A)) (hA : 0 < A) {f q r g : Jets6} {l m d v : ℕ}
    (hf : f ∈ I.part l) (hl : 0 < l) (hq : q ∈ I.part m) (hm : 0 < m)
    (hr : r ∈ I.part d) (hd : 0 < d) (hg : g ∈ I.part v) (hv : 0 < v)
    (hn : v + d + m + l ≤ 425000) (hw : 1001 * A * w ≤ 1000 * (l * m * d * v)) :
    (w : ℕ∞) ≤ localLength (Ideal.ofList [f, q, r, g]) W hp := by
  by_cases hw0 : 0 < w; swap; · simp [Nat.eq_zero_of_not_pos hw0]
  have hu := four_upper6 hp ⊥ hf hl hq hm hr hd hg hv p7000
  have heq : (⊥ : Ideal Jets6) ⊔ Ideal.span {f} ⊔ Ideal.span {q} ⊔ Ideal.span {r} ⊔ Ideal.span {g} =
      Ideal.ofList [f, q, r, g] := by simp only [bot_sup_eq, Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq]; ac_rfl
  rw [measure6, sup_bot_eq, heq] at hu
  refine length_compare (h p7000 (by decide) le_rfl) hu ?_
  have hpow : (p7000 + (v + d + m + l)) ^ 4 * 1000 ≤ p7000 ^ 4 * 1001 :=
    (Nat.mul_le_mul_right 1000 (Nat.pow_le_pow_left (by omega : p7000 + (v + d + m + l) ≤ p7000 + 425000) 4)).trans (by decide +kernel)
  simpa only [Nat.add_assoc, mul_assoc] using fee_compare_1001 (by decide) hA hw0 hpow hw

/-- `1000 / 1001` correction `fee5` valid for `u + v + d + m + l <= 425000`. -/
lemma Paid6.fee5_1001 {W : Ideal Jets6} {I : Layer6 W} {hp : W.IsPrime} {A w : ℕ}
    (h : Paid6 hp I 5 (120 * A)) (hA : 0 < A) {f q r g s : Jets6} {l m d v u : ℕ}
    (hf : f ∈ I.part l) (hl : 0 < l) (hq : q ∈ I.part m) (hm : 0 < m)
    (hr : r ∈ I.part d) (hd : 0 < d) (hg : g ∈ I.part v) (hv : 0 < v)
    (hs : s ∈ I.part u) (hu_pos : 0 < u) (hn : u + v + d + m + l ≤ 425000)
    (hw : 1001 * A * w ≤ 1000 * (l * m * d * v * u)) :
    (w : ℕ∞) ≤ localLength (Ideal.ofList [f, q, r, g, s]) W hp := by
  by_cases hw0 : 0 < w; swap; · simp [Nat.eq_zero_of_not_pos hw0]
  have hu := five_upper6 hp ⊥ hf hl hq hm hr hd hg hv hs hu_pos p7000
  have heq : (⊥ : Ideal Jets6) ⊔ Ideal.span {f} ⊔ Ideal.span {q} ⊔ Ideal.span {r} ⊔
      Ideal.span {g} ⊔ Ideal.span {s} = Ideal.ofList [f, q, r, g, s] := by
    simp only [bot_sup_eq, Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq]; ac_rfl
  rw [measure6, sup_bot_eq, heq] at hu
  refine length_compare (h p7000 (by decide) le_rfl) hu ?_
  have hpow : (p7000 + (u + v + d + m + l)) ^ 5 * 1000 ≤ p7000 ^ 5 * 1001 :=
    (Nat.mul_le_mul_right 1000 (Nat.pow_le_pow_left (by omega : p7000 + (u + v + d + m + l) ≤ p7000 + 425000) 5)).trans (by decide +kernel)
  simpa only [Nat.add_assoc, mul_assoc] using fee_compare_1001 (by decide) hA hw0 hpow hw

/-- `1000 / 1001` correction `fee6` valid for `k + u + v + d + m + l <= 350000`. -/
lemma Paid6.fee6_1001 {W : Ideal Jets6} {I : Layer6 W} {hp : W.IsPrime} {A w : ℕ}
    (h : Paid6 hp I 6 (720 * A)) (hA : 0 < A) {f q r g s t : Jets6} {l m d v u k : ℕ}
    (hf : f ∈ I.part l) (hl : 0 < l) (hq : q ∈ I.part m) (hm : 0 < m)
    (hr : r ∈ I.part d) (hd : 0 < d) (hg : g ∈ I.part v) (hv : 0 < v)
    (hs : s ∈ I.part u) (hu_pos : 0 < u) (ht : t ∈ I.part k) (hk : 0 < k)
    (hn : k + u + v + d + m + l ≤ 350000) (hw : 1001 * A * w ≤ 1000 * (l * m * d * v * u * k)) :
    (w : ℕ∞) ≤ localLength (Ideal.ofList [f, q, r, g, s, t]) W hp := by
  by_cases hw0 : 0 < w; swap; · simp [Nat.eq_zero_of_not_pos hw0]
  have hu := six_upper6 hp hf hl hq hm hr hd hg hv hs hu_pos ht hk p7000
  refine length_compare (h p7000 (by decide) le_rfl) hu ?_
  have hpow : (p7000 + (k + u + v + d + m + l)) ^ 6 * 1000 ≤ p7000 ^ 6 * 1001 :=
    (Nat.mul_le_mul_right 1000 (Nat.pow_le_pow_left (by omega : p7000 + (k + u + v + d + m + l) ≤ p7000 + 350000) 6)).trans (by decide +kernel)
  simpa only [Nat.add_assoc, mul_assoc] using fee_compare_1001 (by decide) hA hw0 hpow hw

private lemma card_le_two6 (a b : Fin 6) : ({a, b} : Finset (Fin 6)).card ≤ 2 :=
  (Finset.card_insert_le _ _).trans (by simp)

private lemma card_le_three6 (a b c : Fin 6) : ({a, b, c} : Finset (Fin 6)).card ≤ 3 :=
  (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (card_le_two6 b c) 1)

private lemma card_le_four6 (a b c d : Fin 6) : ({a, b, c, d} : Finset (Fin 6)).card ≤ 4 :=
  (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (card_le_three6 b c d) 1)

/-- General `(e, q0)` rank climbing: `dim 2` prime with `Axes6` -> `Paid6 ... 4 (24 * q0^2 * e^2)`. -/
theorem climb6Q_axes_dim2 {W : Ideal Jets6} {x y : Jets6} (hxy : Axes6 W x y)
    (hd : dim6 W ≤ 2) {e q0 : ℕ} (he : 0 < e) (hq0 : 0 < q0) :
    ∃ (t1 : Fin 6) (D2 : Op6), allowed6 D2 ∧
      Paid6 hxy.prime (push6 (push6 (axesLayer6Q hxy.prime hq0) (basic6 t1) e) D2 e)
        4 (24 * (q0 ^ 2 * e ^ 2)) := by
  have hp := hxy.prime
  obtain ⟨t1, _, q1, hq1W, hq1S, hq1live⟩ := climb_basic6 hp ({4, 5} : Finset (Fin 6))
    (by have := card_le_two6 4 5; omega)
  have h1 := (Paid6_axesLayer6Q hxy hq0).lift he
    (axesLayer6Q_mem_of_killed hp hq0 hq1W (hq1S 4 (by simp)) (hq1S 5 (by simp))) hq1live
  obtain ⟨D2, hD2, q2, hq2W, hq2S, hq2live⟩ := climb_final6 hp ({4, 5, t1} : Finset (Fin 6))
    (by have := card_le_three6 4 5 t1; omega)
  have h2 := h1.lift he (preserve6 (axesLayer6Q_mem_of_killed hp hq0 hq2W
    (hq2S 4 (by simp)) (hq2S 5 (by simp))) (hq2S t1 (by simp)) e) hq2live
  refine ⟨t1, D2, hD2, ?_⟩
  rwa [show (3 + 1) * e * (3 * e * (2 * q0 * q0)) = 24 * (q0 ^ 2 * e ^ 2) by ring] at h2

/-- General `(e, q0)` rank climbing: `dim 2` prime with `movingAt6 W t0` -> `Paid6 ... 4 (24 * q0 * e^3)`. -/
theorem climb6Q_awake_dim2 {W : Ideal Jets6} (hp : W.IsPrime) {t0 : Fin 6} (hm : movingAt6 W t0)
    (hd : dim6 W ≤ 2) {e q0 : ℕ} (he : 0 < e) (hq0 : 0 < q0) :
    ∃ (t1 t2 : Fin 6) (D3 : Op6), allowed6 D3 ∧
      Paid6 hp (push6 (push6 (push6 (seedLayer6Q hp t0 q0) (basic6 t1) e) (basic6 t2) e) D3 e) 4 (24 * (q0 * e ^ 3)) := by
  have h0 := Paid6_seedLayer6Q hp hq0 hm
  obtain ⟨t1, _, q1, hq1W, hq1S, hq1live⟩ := climb_basic6 hp ({t0} : Finset (Fin 6)) (by simp; omega)
  have h1 := h0.lift he (preserve6 (unlimited6 hp hq1W) (hq1S t0 (by simp)) q0) hq1live
  obtain ⟨t2, _, q2, hq2W, hq2S, hq2live⟩ := climb_basic6 hp ({t0, t1} : Finset (Fin 6)) (by have := card_le_two6 t0 t1; omega)
  have h2 := h1.lift he (preserve6 (preserve6 (unlimited6 hp hq2W) (hq2S t0 (by simp)) q0) (hq2S t1 (by simp)) e) hq2live
  obtain ⟨D3, hD3, q3, hq3W, hq3S, hq3live⟩ := climb_final6 hp ({t0, t1, t2} : Finset (Fin 6)) (by have := card_le_three6 t0 t1 t2; omega)
  have h3 := h2.lift he (preserve6 (preserve6 (preserve6 (unlimited6 hp hq3W) (hq3S t0 (by simp)) q0) (hq3S t1 (by simp)) e) (hq3S t2 (by simp)) e) hq3live
  exact ⟨t1, t2, D3, hD3, by rwa [show (3 + 1) * e * ((2 + 1) * e * ((1 + 1) * e * q0)) = 24 * (q0 * e ^ 3) by ring] at h3⟩

/-- General `(e, q0)` rank climbing: `dim 1` prime with `Axes6` -> `Paid6 ... 5 (120 * q0^2 * e^3)`. -/
theorem climb6Q_axes_dim1 {W : Ideal Jets6} {x y : Jets6} (hxy : Axes6 W x y) (hd : dim6 W ≤ 1)
    {e q0 : ℕ} (he : 0 < e) (hq0 : 0 < q0) :
    ∃ (t1 t2 : Fin 6) (D3 : Op6), allowed6 D3 ∧
      Paid6 hxy.prime (push6 (push6 (push6 (axesLayer6Q hxy.prime hq0) (basic6 t1) e) (basic6 t2) e) D3 e) 5 (120 * (q0 ^ 2 * e ^ 3)) := by
  have hp := hxy.prime
  obtain ⟨t1, _, q1, hq1W, hq1S, hq1live⟩ := climb_basic6 hp ({4, 5} : Finset (Fin 6)) (by have := card_le_two6 4 5; omega)
  have h1 := (Paid6_axesLayer6Q hxy hq0).lift he (axesLayer6Q_mem_of_killed hp hq0 hq1W (hq1S 4 (by simp)) (hq1S 5 (by simp))) hq1live
  obtain ⟨t2, _, q2, hq2W, hq2S, hq2live⟩ := climb_basic6 hp ({4, 5, t1} : Finset (Fin 6)) (by have := card_le_three6 4 5 t1; omega)
  have h2 := h1.lift he (preserve6 (axesLayer6Q_mem_of_killed hp hq0 hq2W (hq2S 4 (by simp)) (hq2S 5 (by simp))) (hq2S t1 (by simp)) e) hq2live
  obtain ⟨D3, hD3, q3, hq3W, hq3S, hq3live⟩ := climb_final6 hp ({4, 5, t1, t2} : Finset (Fin 6)) (by have := card_le_four6 4 5 t1 t2; omega)
  have h3 := h2.lift he (preserve6 (preserve6 (axesLayer6Q_mem_of_killed hp hq0 hq3W (hq3S 4 (by simp)) (hq3S 5 (by simp))) (hq3S t1 (by simp)) e) (hq3S t2 (by simp)) e) hq3live
  exact ⟨t1, t2, D3, hD3, by rwa [show (4 + 1) * e * ((3 + 1) * e * ((2 + 1) * e * (2 * q0 * q0))) = 120 * (q0 ^ 2 * e ^ 3) by ring] at h3⟩

/-- General `(e, q0)` rank climbing: `dim 1` prime with `movingAt6 W t0` -> `Paid6 ... 5 (120 * q0 * e^4)`. -/
theorem climb6Q_awake_dim1 {W : Ideal Jets6} (hp : W.IsPrime) {t0 : Fin 6} (hm : movingAt6 W t0)
    (hd : dim6 W ≤ 1) {e q0 : ℕ} (he : 0 < e) (hq0 : 0 < q0) :
    ∃ (t1 t2 t3 : Fin 6) (D4 : Op6), allowed6 D4 ∧
      Paid6 hp (push6 (push6 (push6 (push6 (seedLayer6Q hp t0 q0) (basic6 t1) e) (basic6 t2) e) (basic6 t3) e) D4 e) 5 (120 * (q0 * e ^ 4)) := by
  have h0 := Paid6_seedLayer6Q hp hq0 hm
  obtain ⟨t1, _, q1, hq1W, hq1S, hq1live⟩ := climb_basic6 hp ({t0} : Finset (Fin 6)) (by simp; omega)
  have h1 := h0.lift he (preserve6 (unlimited6 hp hq1W) (hq1S t0 (by simp)) q0) hq1live
  obtain ⟨t2, _, q2, hq2W, hq2S, hq2live⟩ := climb_basic6 hp ({t0, t1} : Finset (Fin 6)) (by have := card_le_two6 t0 t1; omega)
  have h2 := h1.lift he (preserve6 (preserve6 (unlimited6 hp hq2W) (hq2S t0 (by simp)) q0) (hq2S t1 (by simp)) e) hq2live
  obtain ⟨t3, _, q3, hq3W, hq3S, hq3live⟩ := climb_basic6 hp ({t0, t1, t2} : Finset (Fin 6)) (by have := card_le_three6 t0 t1 t2; omega)
  have h3 := h2.lift he (preserve6 (preserve6 (preserve6 (unlimited6 hp hq3W) (hq3S t0 (by simp)) q0) (hq3S t1 (by simp)) e) (hq3S t2 (by simp)) e) hq3live
  obtain ⟨D4, hD4, q4, hq4W, hq4S, hq4live⟩ := climb_final6 hp ({t0, t1, t2, t3} : Finset (Fin 6)) (by have := card_le_four6 t0 t1 t2 t3; omega)
  have h4 := h3.lift he (preserve6 (preserve6 (preserve6 (preserve6 (unlimited6 hp hq4W) (hq4S t0 (by simp)) q0) (hq4S t1 (by simp)) e) (hq4S t2 (by simp)) e) (hq4S t3 (by simp)) e) hq4live
  exact ⟨t1, t2, t3, D4, hD4, by rwa [show (4 + 1) * e * ((3 + 1) * e * ((2 + 1) * e * ((1 + 1) * e * q0))) = 120 * (q0 * e ^ 4) by ring] at h4⟩

/-- General rank climbing: ANY `dim 1` prime -> `Paid6 ... 5 (120 * e^5)`. -/
theorem climb6Q_start_dim1 {W : Ideal Jets6} (hp : W.IsPrime) (hd : dim6 W ≤ 1) {e : ℕ} (he : 0 < e) :
    ∃ (t0 t1 t2 t3 : Fin 6) (D4 : Op6), allowed6 D4 ∧
      Paid6 hp (push6 (push6 (push6 (push6 (push6 (start6 hp) (basic6 t0) e) (basic6 t1) e) (basic6 t2) e) (basic6 t3) e) D4 e) 5 (120 * e ^ 5) := by
  obtain ⟨t0, _, q0, hq0W, _, hq0live⟩ := climb_basic6 hp (∅ : Finset (Fin 6)) (by simp; omega)
  have h0 := (ready6 hp).lift he (unlimited6 hp hq0W) hq0live
  obtain ⟨t1, _, q1, hq1W, hq1S, hq1live⟩ := climb_basic6 hp ({t0} : Finset (Fin 6)) (by simp; omega)
  have h1 := h0.lift he (preserve6 (unlimited6 hp hq1W) (hq1S t0 (by simp)) e) hq1live
  obtain ⟨t2, _, q2, hq2W, hq2S, hq2live⟩ := climb_basic6 hp ({t0, t1} : Finset (Fin 6)) (by have := card_le_two6 t0 t1; omega)
  have h2 := h1.lift he (preserve6 (preserve6 (unlimited6 hp hq2W) (hq2S t0 (by simp)) e) (hq2S t1 (by simp)) e) hq2live
  obtain ⟨t3, _, q3, hq3W, hq3S, hq3live⟩ := climb_basic6 hp ({t0, t1, t2} : Finset (Fin 6)) (by have := card_le_three6 t0 t1 t2; omega)
  have h3 := h2.lift he (preserve6 (preserve6 (preserve6 (unlimited6 hp hq3W) (hq3S t0 (by simp)) e) (hq3S t1 (by simp)) e) (hq3S t2 (by simp)) e) hq3live
  obtain ⟨D4, hD4, q4, hq4W, hq4S, hq4live⟩ := climb_final6 hp ({t0, t1, t2, t3} : Finset (Fin 6)) (by have := card_le_four6 t0 t1 t2 t3; omega)
  have h4 := h3.lift he (preserve6 (preserve6 (preserve6 (preserve6 (unlimited6 hp hq4W) (hq4S t0 (by simp)) e) (hq4S t1 (by simp)) e) (hq4S t2 (by simp)) e) (hq4S t3 (by simp)) e) hq4live
  exact ⟨t0, t1, t2, t3, D4, hD4, by rwa [show (4 + 1) * e * ((3 + 1) * e * ((2 + 1) * e * ((1 + 1) * e * ((0 + 1) * e * 1)))) = 120 * e ^ 5 by ring] at h4⟩

end ReusableBuildingBlocks

/-! ### Section 2: 6D Cutting-Tree Engine (`System6`, `March6`, `Pass6`, `Chain6`, `Ramp6`, `Pilot6`) -/

section CuttingTree6

abbrev System6 := Submodule BaseField Poly6

def systemIdeal6 (U : System6) : Ideal Poly6 := Ideal.span (U : Set Poly6)

lemma systemIdeal6_le {U : System6} {P : Ideal Poly6} :
    systemIdeal6 U ≤ P ↔ baseOf6 (U : Set Poly6) P := by
  rw [systemIdeal6, Ideal.span_le]; exact Iff.rfl

lemma choose_at6 (U : System6) (T : Finset (Ideal Poly6)) :
    ∃ a ∈ U, ∀ V ∈ T, a ∈ V → baseOf6 (U : Set Poly6) V := by
  let W : Ideal Poly6 → Submodule BaseField U := fun V => (V.restrictScalars BaseField).comap U.subtype
  let T' := T.filter fun V => ¬ baseOf6 (U : Set Poly6) V
  have hn : ∀ V ∈ T', W V ≠ ⊤ := fun V hV he =>
    (Finset.mem_filter.mp hV).2 fun b hb => by
      change (⟨b, hb⟩ : U) ∈ W V; rw [he]; exact Submodule.mem_top
  obtain ⟨a, ha⟩ := exists_not_mem_finset_proper_subspace T' W hn
  refine ⟨a, a.property, fun V hv he => ?_⟩
  by_contra h
  exact ha V (Finset.mem_filter.mpr ⟨hv, h⟩) he

def avoids6 (U : System6) (I : Ideal Poly6) (a : Poly6) : Prop :=
  ∀ V, I.IsMinimalPrime V → a ∈ V → baseOf6 (U : Set Poly6) V

theorem choose_after6 (U : System6) (I : Ideal Poly6) : ∃ a ∈ U, avoids6 U I a := by
  obtain ⟨a, ha, he⟩ := choose_at6 U I.minimalPrimesFinset
  exact ⟨a, ha, fun _ h => he _ (Ideal.mem_minimalPrimesFinset.mpr h)⟩

def dropBound6 (U : System6) (I : Ideal Poly6) (n : ℕ) : Prop :=
  ∀ V : Ideal Poly6, V.IsPrime → I ≤ V → ¬ baseOf6 (U : Set Poly6) V → d6 V ≤ n

lemma drop_step6 {U : System6} {I : Ideal Poly6} {a : Poly6} {n : ℕ}
    (h : dropBound6 U I (n + 1)) (ha : avoids6 U I a) :
    dropBound6 U (I ⊔ Ideal.span {a}) n := fun V hv hle hb => by
  have := hv
  obtain ⟨J, hj, hjv⟩ := Ideal.exists_minimalPrimes_le (le_sup_left.trans hle)
  have hh : ¬ baseOf6 (U : Set Poly6) J := fun h' => hb (baseOf6_up hjv h')
  have hd := h J hj.isPrime hj.le hh
  have hne : a ∉ J := fun hm => hh (ha _ hj hm)
  have ht := strict_dim6 hj.isPrime hv (lt_of_le_not_ge hjv fun h' =>
    hne (h' (hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self a)))))
  omega

def seq6 (l : List Poly6) : Ideal Poly6 := l.foldl strict6 (⊥ : Ideal Poly6)

lemma seq6_after {R : Type*} [CommRing R] (e : Poly6 →+* R) (l : List Poly6)
    (h : RingTheory.Sequence.IsWeaklyRegular R (l.map e)) :
    (seq6 l).map e = Ideal.ofList (l.map e) := by
  induction l using List.reverseRecOn with
  | nil => simp [seq6, Ideal.ofList]
  | append_singleton l x ih =>
    rw [List.map_append, List.map_singleton] at h ⊢
    obtain ⟨h1, h2⟩ := (RingTheory.Sequence.isWeaklyRegular_append_iff R (l.map e) [e x]).mp h
    have hc := (RingTheory.Sequence.isWeaklyRegular_singleton_iff _ _).mp h2
    rw [Ideal.smul_eq_mul, Ideal.mul_top, ← ih h1] at hc
    rw [show seq6 (l ++ [x]) = strict6 (seq6 l) x by simp [seq6], strict6,
      Ideal.map_sup, mapped_sat e _ _ hc, ih h1, Ideal.map_span, Set.image_singleton,
      Ideal.ofList_append, Ideal.ofList_singleton]

lemma seq6_le {l : List Poly6} : Ideal.ofList l ≤ seq6 l := by
  induction l using List.reverseRecOn with
  | nil => simp [seq6, Ideal.ofList]
  | append_singleton l d ih =>
    rw [show seq6 (l ++ [d]) = strict6 (seq6 l) d by simp [seq6], strict6,
      Ideal.ofList_append, Ideal.ofList_singleton]
    exact sup_le_sup_right (ih.trans (le_saturate _ _)) _

private lemma variables_weaklyRegular_gen {F : Type} [Field F] (d : ℕ) :
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin d) F)
      (List.ofFn (MvPolynomial.X : Fin d → MvPolynomial (Fin d) F)) := by
  refine ⟨fun n hn => ?_⟩
  have hn' : n < d := by simpa only [List.length_ofFn] using hn
  have htake : Ideal.ofList ((List.ofFn (MvPolynomial.X : Fin d → MvPolynomial (Fin d) F)).take n) =
      Ideal.span ((MvPolynomial.X : Fin d → MvPolynomial (Fin d) F) '' {j : Fin d | j.val < n}) := by
    rw [← Fin.ofFn_take_eq_take_ofFn hn'.le]
    apply congrArg (Ideal.span : Set (MvPolynomial (Fin d) F) → Ideal (MvPolynomial (Fin d) F))
    ext p
    change p ∈ List.ofFn (Fin.take n hn'.le (MvPolynomial.X : Fin d → MvPolynomial (Fin d) F)) ↔ _
    rw [List.mem_ofFn]
    exact ⟨fun ⟨j, hj⟩ => ⟨Fin.castLE hn'.le j, j.isLt, hj⟩, fun ⟨j, hj, hp⟩ => ⟨⟨j.val, hj⟩, hp⟩⟩
  rw [Ideal.smul_eq_mul, Ideal.mul_top, htake, List.getElem_ofFn]
  let s : Set (Fin d) := {j | j.val < n}
  refine (isSMulRegular_quotient_iff_mem_of_smul_mem
    (Ideal.span ((MvPolynomial.X : Fin d → MvPolynomial (Fin d) F) '' s))
    (MvPolynomial.X ⟨n, hn'⟩)).mpr fun p hp => ?_
  rw [MvPolynomial.mem_ideal_span_X_image] at hp ⊢
  intro m hm
  have hmem : Finsupp.single (⟨n, hn'⟩ : Fin d) 1 + m ∈ (MvPolynomial.X (⟨n, hn'⟩ : Fin d) * p).support :=
    MvPolynomial.mem_support_iff.mpr ((MvPolynomial.coeff_X_mul m (⟨n, hn'⟩ : Fin d) p).trans_ne
      (MvPolynomial.mem_support_iff.mp hm))
  obtain ⟨j, hj, hne⟩ := hp _ hmem
  have hij : (⟨n, hn'⟩ : Fin d) ≠ j := fun e => by
    have hval : n = j.val := congrArg Fin.val e
    have hlt : j.val < n := hj
    omega
  exact ⟨j, hj, by simpa [Finsupp.add_apply, Finsupp.single_apply, hij] using hne⟩

private lemma reg_transfer6 {F R : Type} [Field F] [CommRing R] (e : MvPolynomial (Fin 6) F ≃+* R) :
    RingTheory.Sequence.IsWeaklyRegular R
      ((List.ofFn (MvPolynomial.X : Fin 6 → MvPolynomial (Fin 6) F)).map e) := by
  let rs := List.ofFn (MvPolynomial.X : Fin 6 → MvPolynomial (Fin 6) F)
  have hc : List.Forall₂ (fun (r : MvPolynomial (Fin 6) F) (s : R) =>
      ∀ t : MvPolynomial (Fin 6) F, e (r • t) = s • e t) rs (rs.map e) :=
    List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun r _ t => e.map_mul r t)
  exact (e.toAddEquiv.isWeaklyRegular_congr hc).mp (variables_weaklyRegular_gen 6)

private lemma reference6 {z : Poly5s} {x : Fin 5 → BaseField} [h : (locus6 z (pointKer5 x)).IsPrime] :
    ∃ rs : List (Localization.AtPrime (locus6 z (pointKer5 x))), rs.length = 6 ∧
      (∀ a ∈ rs, a ∈ IsLocalRing.maximalIdeal _) ∧
      RingTheory.Sequence.IsRegular (Localization.AtPrime (locus6 z (pointKer5 x))) rs := by
  let P := locus6 z (pointKer5 x)
  let R := Localization.AtPrime P
  let trans : Jets6 ≃ₐ[BaseField] Jets6 :=
    AlgEquiv.ofAlgHom
      (MvPolynomial.aeval fun i => MvPolynomial.X i - MvPolynomial.C (lifted6 z x i))
      (MvPolynomial.aeval fun i => MvPolynomial.X i + MvPolynomial.C (lifted6 z x i))
      (MvPolynomial.algHom_ext fun i => by simp)
      (MvPolynomial.algHom_ext fun i => by simp)
  let e : Jets6 ≃+* Poly6 := (trans.trans (pack6 BaseField).symm).toRingEquiv
  let rs := List.ofFn (MvPolynomial.X : Fin 6 → Jets6)
  have hwr : RingTheory.Sequence.IsWeaklyRegular Poly6 (rs.map e) := reg_transfer6 e
  have hm (p : Poly6) (hp : p ∈ rs.map e) : p ∈ P := by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    rw [← mem_pack6]
    change pack6 BaseField ((pack6 BaseField).symm (trans (MvPolynomial.X i))) ∈ liftIdeal6 P
    rw [AlgEquiv.apply_symm_apply, in_locus6_pointKer5]; simp [trans]
  refine ⟨(rs.map e).map (algebraMap Poly6 R), by simp [rs], fun t ht => ?_,
    hwr.isRegular_of_isLocalization_of_mem R P hm⟩
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff R P w).mpr (hm w hw)

def complete6 (P : Ideal Poly6) (l : List Poly6) : Prop :=
  ∃ t : List Poly6, (l ++ t).length = 6 ∧ (Ideal.ofList (l ++ t)).IsMinimalPrime P

lemma seq6_regular {z : Poly5s} {x : Fin 5 → BaseField} {l : List Poly6}
    (hc : complete6 (locus6 z (pointKer5 x)) l) :
    letI := locus6_prime (pointKer5_isMaximal x).isPrime z
    RingTheory.Sequence.IsWeaklyRegular (Localization.AtPrime (locus6 z (pointKer5 x)))
      (l.map (algebraMap Poly6 (Localization.AtPrime (locus6 z (pointKer5 x))))) := by
  let P := locus6 z (pointKer5 x)
  have hP : P.IsPrime := locus6_prime (pointKer5_isMaximal x).isPrime z
  obtain ⟨t, hlen, ht⟩ := hc
  let R := Localization.AtPrime P
  let e := algebraMap Poly6 R
  let _ : Algebra BaseField R := (e.comp (algebraMap BaseField Poly6)).toAlgebra
  have hRad : (Ideal.ofList ((l ++ t).map e)).radical = IsLocalRing.maximalIdeal R := by
    rw [ofList_map]
    exact (IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes R P _ ht).trans
      (IsLocalization.AtPrime.map_eq_maximalIdeal _ _)
  obtain ⟨u, hu, hmem, hreg⟩ := reference6 (z := z) (x := x)
  have hp := K1_13_7_5_3_3_1.weaklyRegular_of_parameters (k := BaseField) u ((l ++ t).map e)
    (by rw [hu, List.length_map, hlen]) hmem hreg hRad
  rw [List.map_append] at hp
  exact ((RingTheory.Sequence.isWeaklyRegular_append_iff R _ _).mp hp).1

def localBound6 (I P : Ideal Poly6) (n : ℕ) : Prop :=
  ∀ V : Ideal Poly6, V.IsPrime → I ≤ V → V < P → d6 V ≤ n

lemma localBound6_close {I P : Ideal Poly6} (h : localBound6 I P 0) (hp : P.IsPrime) (hle : I ≤ P) :
    I.IsMinimalPrime P := by
  refine ⟨⟨hp, hle⟩, fun Q hQ hQP => ?_⟩
  by_contra hne
  have h1 := strict_dim6 hQ.1 hp (lt_of_le_not_ge hQP hne)
  have h2 := h Q hQ.1 hQ.2 (lt_of_le_not_ge hQP hne)
  omega

lemma localBound6_step {I P : Ideal Poly6} {n : ℕ} (h : localBound6 I P (n + 1)) :
    ∃ f ∈ P, localBound6 (cut I f) P n := by
  obtain ⟨f, hf, ha⟩ := choose_after6 (P.restrictScalars BaseField) I
  refine ⟨f, hf, fun V hv hle hlt => ?_⟩
  have := hv
  obtain ⟨J, hj, hjv⟩ := Ideal.exists_minimalPrimes_le (le_sup_left.trans hle)
  have hne : f ∉ J := fun hm =>
    (lt_of_le_of_lt hjv hlt).not_ge fun p hp => ha J hj hm p hp
  have hd := h J hj.isPrime hj.le (lt_of_le_of_lt hjv hlt)
  have hs := strict_dim6 hj.isPrime hv (lt_of_le_not_ge hjv fun h' =>
    hne (h' (hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self f)))))
  omega

private lemma extend_at6 {I P : Ideal Poly6} {n : ℕ} (h : localBound6 I P n)
    (hp : P.IsPrime) (hl : I ≤ P) :
    ∃ t : List Poly6, t.length = n ∧ (I ⊔ Ideal.ofList t).IsMinimalPrime P := by
  induction n generalizing I with
  | zero => exact ⟨[], rfl, by simpa [Ideal.ofList] using localBound6_close h hp hl⟩
  | succ n ih =>
    obtain ⟨f, hf, hm⟩ := localBound6_step h
    obtain ⟨t, ht, ht'⟩ := ih hm (cut_le.mpr ⟨hl, hf⟩)
    exact ⟨f :: t, by rw [List.length_cons, ht], by rw [Ideal.ofList_cons, ← sup_assoc]; exact ht'⟩

private lemma free_parameters6 (U : System6) {m n : ℕ} (hn : m + n = 6) :
    ∃ t : List Poly6, t.length = m ∧ (∀ x ∈ t, x ∈ U) ∧ dropBound6 U (Ideal.ofList t) n := by
  induction m generalizing n with
  | zero => exact ⟨[], rfl, by simp, fun V _ _ _ => by rw [show n = 6 by omega]; exact d6_le_six V⟩
  | succ m ih =>
    obtain ⟨t, ht, hm, he⟩ := ih (n := n + 1) (by omega)
    obtain ⟨f, hf, ho⟩ := choose_after6 U (Ideal.ofList t)
    refine ⟨t ++ [f], by simp [ht], fun x hx => ?_, ?_⟩
    · rcases List.mem_append.mp hx with h | h
      · exact hm x h
      · simpa [List.mem_singleton.mp h] using hf
    · rw [Ideal.ofList_append, Ideal.ofList_singleton]; exact drop_step6 he ho

private lemma local_reference6 {V P : Ideal Poly6} {n : ℕ} (hv : V.IsPrime) (hl : V ≤ P)
    (hp : P.IsPrime) (hn : n + d6 V = 6) :
    ∃ t : List Poly6, t.length = n ∧ (∀ x ∈ t, x ∈ V) ∧ complete6 P t := by
  obtain ⟨t, ht, hh, h⟩ := free_parameters6 (V.restrictScalars BaseField) hn
  have hit : localBound6 (Ideal.ofList t) P (d6 V) := fun J hj he _ => by
    by_cases hb : V ≤ J
    · rcases hb.eq_or_lt with rfl | hy
      · exact le_rfl
      · exact (strict_dim6 hv hj hy).le
    · exact h J hj he hb
  have hi : Ideal.ofList t ≤ V := Ideal.span_le.mpr fun x hx => hh x hx
  obtain ⟨s, hs, hs'⟩ := extend_at6 hit hp (hi.trans hl)
  exact ⟨t, ht, hh, s, by rw [List.length_append, ht, hs, hn], by rw [Ideal.ofList_append]; exact hs'⟩

def zeroSpace6 : Koala6979.Part23.Slices BaseField Poly6 where
  space _ := ⊥
  finite _ := inferInstance
  mono := monotone_const
  shift _ := ⟨0, fun _ _ hx => by simp_all⟩

lemma cycles6 {I P : Ideal Poly6} (hp : I.IsMinimalPrime P) :
    (cycleWeight I P : ℕ∞) = localLength I P hp.isPrime := by
  have := hp.isPrime; exact wt_eq zeroSpace6 hp

lemma cycle6_ge_one {I P : Ideal Poly6} (h : I.IsMinimalPrime P) : 1 ≤ cycleWeight I P := by
  apply ENat.natCast_le_natCast.mp
  rw [Nat.cast_one, cycles6 h]; exact one_le_localLength6 h

def CapAt6 (I P : Ideal Poly6) (n : ℕ) : Prop :=
  ∀ V, V.IsPrime → I ≤ V → V ≤ P → d6 V ≤ n

lemma CapAt6.pure {I P : Ideal Poly6} {n : ℕ} (h : CapAt6 I P (n + 1)) (hp : P.IsPrime) (hd : d6 P = n)
    (V : Ideal Poly6) (hv : V.IsPrime) (hi : I ≤ V) (hlt : V < P) : I.IsMinimalPrime V := by
  refine ⟨⟨hv, hi⟩, fun U hu hu' => ?_⟩
  by_contra he
  have hu1 := strict_dim6 hu.1 hv (lt_of_le_not_ge hu' he)
  have hv1 := strict_dim6 hv hp hlt
  have := h U hu.1 hu.2 (hu'.trans hlt.le)
  omega

lemma CapAt6.cut {I P : Ideal Poly6} {y : Poly6} {n : ℕ} (h : CapAt6 (cut I y) P n)
    (hp : P.IsPrime) (hd : d6 P = n) (hi : I ≤ P) (hy : y ∈ P) : (cut I y).IsMinimalPrime P := by
  refine ⟨⟨hp, cut_le.mpr ⟨hi, hy⟩⟩, fun U hu hle => ?_⟩
  by_contra he
  have ht := strict_dim6 hu.1 hp (lt_of_le_not_ge hle he)
  have := h U hu.1 hu.2 hle
  omega

lemma cap_prior6 {I P : Ideal Poly6} {a : Poly6} {n : ℕ} (h : CapAt6 (cut I a) P n)
    (hp : P.IsPrime) (ha : a ∈ P) : CapAt6 I P (n + 1) := by
  have := hp
  intro V hv hi hl
  by_cases he : a ∈ V
  · exact Nat.le_succ_of_le (h _ hv (cut_le.mpr ⟨hi, he⟩) hl)
  obtain ⟨W, hw, hw'⟩ := Ideal.exists_minimalPrimes_le (cut_le.mpr ⟨hl, ha⟩ : cut V a ≤ P)
  have hh := next_dim6 hv he hw
  rw [← hh]
  exact Nat.succ_le_succ (h _ hw.isPrime ((sup_le_sup_right hi _).trans hw.le) hw')

lemma cap_unwind6 {I P : Ideal Poly6} {l : List Poly6} {n : ℕ}
    (h : CapAt6 (I ⊔ Ideal.ofList l) P n) (hp : P.IsPrime) (hl : Ideal.ofList l ≤ P) :
    CapAt6 I P (n + l.length) := by
  induction l generalizing I with
  | nil => simpa [Ideal.ofList] using h
  | cons a t ih =>
    rw [Ideal.ofList_cons] at hl h; rw [← sup_assoc] at h
    exact cap_prior6 (ih (I := cut I a) h (le_sup_right.trans hl)) hp
      ((Ideal.span_singleton_le_iff_mem _).mp (le_sup_left.trans hl))

lemma cap_dim6 {I P W : Ideal Poly6} {n : ℕ} (h : CapAt6 I P n)
    (hl : ∀ Q, I.IsMinimalPrime Q → n ≤ d6 Q) (hw : I.IsMinimalPrime W) (hwp : W ≤ P) :
    d6 W = n :=
  le_antisymm (h W hw.isPrime hw.le hwp) (hl W hw)

lemma under_branch6 {V W : Ideal Poly6} {l : List Poly6} {n : ℕ}
    (hv : V.IsPrime) (hd : d6 V = n + l.length) (hw : (V ⊔ Ideal.ofList l).IsMinimalPrime W) :
    n ≤ d6 W := by
  induction l generalizing V W n with
  | nil =>
    rw [Ideal.ofList_nil, sup_bot_eq] at hw
    have heq : V = W := le_antisymm hw.le (hw.2 ⟨hv, le_rfl⟩ hw.le)
    rw [← heq, hd]; simp
  | cons a t ih =>
    have := hw.isPrime
    rw [Ideal.ofList_cons, ← sup_assoc] at hw
    obtain ⟨U, hu, huw⟩ := Ideal.exists_minimalPrimes_le (le_sup_left.trans hw.le)
    have hU : d6 V ≤ d6 U + 1 := by
      by_cases ha : a ∈ V
      · have heq : V ⊔ Ideal.span {a} = V := sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem _).mpr ha)
        rw [heq] at hu
        have heq' : V = U := le_antisymm hu.le (hu.2 ⟨hv, le_rfl⟩ hu.le)
        rw [heq']; omega
      · rw [next_dim6 hv ha hu]
    have hWmin : (U ⊔ Ideal.ofList t).IsMinimalPrime W :=
      ⟨⟨hw.isPrime, sup_le huw (le_sup_right.trans hw.le)⟩, fun Q hQ hQW =>
        hw.2 ⟨hQ.1, sup_le (hu.le.trans (le_sup_left.trans hQ.2)) (le_sup_right.trans hQ.2)⟩ hQW⟩
    rw [List.length_cons] at hd
    have hU_ge : n + t.length ≤ d6 U := by omega
    have h1 := ih hu.isPrime (by omega : d6 U = (d6 U - t.length) + t.length) hWmin
    omega

structure March6 (V P : Ideal Poly6) (l : List Poly6) : Prop where
  start : V.IsPrime
  stop : P.IsPrime
  low : V ≤ P
  through : Ideal.ofList l ≤ P
  rank : d6 V = d6 P + l.length
  final : CapAt6 (V ⊔ Ideal.ofList l) P (d6 P)

lemma March6.reduce {V P : Ideal Poly6} {f : Poly6} {l : List Poly6} (h : March6 V P (f :: l)) :
    CapAt6 (cut V f) P (d6 P + l.length) := by
  have hh := h.final; have he := h.through
  rw [Ideal.ofList_cons] at hh he; rw [← sup_assoc] at hh
  exact cap_unwind6 hh h.stop (le_sup_right.trans he)

lemma March6.mem {V P : Ideal Poly6} {f : Poly6} {l : List Poly6} (h : March6 V P (f :: l)) : f ∈ P := by
  have hh := h.through; rw [Ideal.ofList_cons] at hh
  exact (Ideal.span_singleton_le_iff_mem _).mp (le_sup_left.trans hh)

lemma March6.off {V P : Ideal Poly6} {f : Poly6} {l : List Poly6} (h : March6 V P (f :: l)) : f ∉ V := by
  intro hf
  have hh := h.reduce V h.start (cut_le.mpr ⟨le_rfl, hf⟩) h.low
  rw [h.rank, List.length_cons] at hh; omega

lemma March6.down {V P W : Ideal Poly6} {f : Poly6} {l : List Poly6}
    (h : March6 V P (f :: l)) (hw : W ∈ branches (cut V f) P) : March6 W P l := by
  have := h.stop; obtain ⟨hw, hl⟩ := branch_mem.mp hw
  have hh := h.through; rw [Ideal.ofList_cons] at hh
  refine ⟨hw.isPrime, h.stop, hl, le_sup_right.trans hh, ?_, fun J hj he => ?_⟩
  · have he := h.rank; rw [List.length_cons] at he
    have := next_dim6 h.start h.off hw; omega
  · apply h.final J hj; rw [Ideal.ofList_cons, ← sup_assoc]
    exact (sup_le_sup_right hw.le _).trans he

lemma March6.same {V P : Ideal Poly6} (h : March6 V P []) : V = P :=
  h.low.eq_or_lt.resolve_right fun hh => by
    have ht := strict_dim6 h.start h.stop hh; rw [h.rank] at ht; simp at ht

lemma March6.primary {P : Ideal Poly6} {l : List Poly6} (h : March6 ⊥ P l) :
    (Ideal.ofList l).IsMinimalPrime P := by
  refine ⟨⟨h.stop, h.through⟩, fun W hw he => ?_⟩
  by_contra ht
  exact (strict_dim6 hw.1 h.stop (lt_of_le_not_ge he ht)).not_ge (h.final W hw.1 (sup_le bot_le hw.2) he)

lemma March6.single {V P : Ideal Poly6} {f : Poly6} (h : March6 V P [f]) : (cut V f).IsMinimalPrime P := by
  have hf := h.final; simp only [Ideal.ofList_singleton] at hf
  exact hf.cut h.stop rfl h.low h.mem

lemma March6.ceiling {V P : Ideal Poly6} {l : List Poly6} {f : Poly6} (h : March6 V P (l ++ [f])) :
    CapAt6 (V ⊔ Ideal.ofList l) P (d6 P + 1) := by
  have hf := h.final; rw [Ideal.ofList_append, Ideal.ofList_singleton, ← sup_assoc] at hf
  have hm : f ∈ P := by
    have := h.through; rw [Ideal.ofList_append, Ideal.ofList_singleton] at this
    exact (Ideal.span_singleton_le_iff_mem _).mp (le_sup_right.trans this)
  exact cap_prior6 hf h.stop hm

lemma March6.split {V P W : Ideal Poly6} {l : List Poly6} {f : Poly6}
    (h : March6 V P (l ++ [f])) (hw : W ∈ branches (V ⊔ Ideal.ofList l) P) :
    March6 V W l ∧ March6 W P [f] := by
  have := h.stop; obtain ⟨hw, hl⟩ := branch_mem.mp hw
  have hlen : d6 V = d6 P + 1 + l.length := by rw [h.rank, List.length_append, List.length_singleton]; omega
  have he := cap_dim6 h.ceiling (fun Q hQ => under_branch6 h.start hlen hQ) hw hl
  have hm : f ∈ P := by
    have := h.through; rw [Ideal.ofList_append, Ideal.ofList_singleton] at this
    exact (Ideal.span_singleton_le_iff_mem _).mp (le_sup_right.trans this)
  refine ⟨⟨h.start, hw.isPrime, le_sup_left.trans hw.le, le_sup_right.trans hw.le, by rw [hlen, he],
      fun J hj hi hle => by rw [le_antisymm hle (hw.2 ⟨hj, hi⟩ hle)]⟩,
    ⟨hw.isPrime, h.stop, hl, by rw [Ideal.ofList_singleton]; exact (Ideal.span_singleton_le_iff_mem _).mpr hm,
      he, fun J hj hi => h.final J hj (by rw [Ideal.ofList_append, ← sup_assoc]; exact (sup_le_sup_right hw.le _).trans hi)⟩⟩

def BelowPoint6 (P : Ideal Poly6) : Prop := ∃ z x, P ≤ locus6 z (pointKer5 x)

private lemma regular_restrict6 {P Q : Ideal Poly6} [P.IsPrime] [Q.IsPrime] {l : List Poly6}
    (hPQ : P ≤ Q) (hreg : RingTheory.Sequence.IsWeaklyRegular (Localization.AtPrime Q)
      (l.map (algebraMap Poly6 (Localization.AtPrime Q)))) :
    RingTheory.Sequence.IsWeaklyRegular (Localization.AtPrime P)
      (l.map (algebraMap Poly6 (Localization.AtPrime P))) := by
  let A := Localization.AtPrime Q
  let B := Localization.AtPrime P
  have hle : Q.primeCompl ≤ P.primeCompl.comap (RingHom.id Poly6).toMonoidHom := fun x hx hP => hx (hPQ hP)
  let φ : A →+* B := IsLocalization.map B (RingHom.id Poly6) (M := Q.primeCompl) (T := P.primeCompl) hle
  let _ : Algebra A B := φ.toAlgebra
  have hS : IsLocalization (Submonoid.map (algebraMap Poly6 A) P.primeCompl) B := by
    have hmap_u : ∀ y : Submonoid.map (algebraMap Poly6 A) P.primeCompl, IsUnit (algebraMap A B y) := by
      rintro ⟨_, ⟨s, hs, rfl⟩⟩
      change IsUnit (φ (algebraMap Poly6 A s))
      rw [show φ (algebraMap Poly6 A s) = algebraMap Poly6 B s from IsLocalization.map_eq hle s]
      exact IsLocalization.map_units B ⟨s, hs⟩
    refine ⟨hmap_u, ?_, ?_⟩
    · intro z
      obtain ⟨⟨a, s⟩, hz⟩ := IsLocalization.surj P.primeCompl z
      refine ⟨⟨algebraMap Poly6 A a, ⟨algebraMap Poly6 A s, s, s.2, rfl⟩⟩, ?_⟩
      change z * φ (algebraMap Poly6 A s) = φ (algebraMap Poly6 A a)
      rw [IsLocalization.map_eq hle, IsLocalization.map_eq hle]; exact hz
    · intro x y hxy
      change φ x = φ y at hxy
      obtain ⟨⟨a1, s1⟩, h1⟩ := IsLocalization.surj Q.primeCompl x
      obtain ⟨⟨a2, s2⟩, h2⟩ := IsLocalization.surj Q.primeCompl y
      have hφ_eq : ∀ r : Poly6, φ (algebraMap Poly6 A r) = algebraMap Poly6 B r := fun r =>
        IsLocalization.map_eq hle r
      have heqB : algebraMap Poly6 B (a1 * s2.1) = algebraMap Poly6 B (a2 * s1.1) := by
        have h1' : φ x * algebraMap Poly6 B s1.1 = algebraMap Poly6 B a1 := by
          simpa only [map_mul, hφ_eq] using congrArg φ h1
        have h2' : φ y * algebraMap Poly6 B s2.1 = algebraMap Poly6 B a2 := by
          simpa only [map_mul, hφ_eq] using congrArg φ h2
        have hmul : φ x * algebraMap Poly6 B s1.1 * algebraMap Poly6 B s2.1 =
            φ y * algebraMap Poly6 B s2.1 * algebraMap Poly6 B s1.1 := by rw [hxy]; ring
        rw [h1', h2'] at hmul; simpa [map_mul] using hmul
      obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists P.primeCompl B).mp heqB
      refine ⟨⟨algebraMap Poly6 A c.1, c.1, c.2, rfl⟩, ?_⟩
      have hmulA : algebraMap Poly6 A c.1 * (x * algebraMap Poly6 A s1.1 * algebraMap Poly6 A s2.1) =
          algebraMap Poly6 A c.1 * (y * algebraMap Poly6 A s2.1 * algebraMap Poly6 A s1.1) := by
        rw [h1, h2, ← map_mul, ← map_mul, ← map_mul, ← map_mul, hc]
      have hu1 := IsLocalization.map_units A s1
      have hu2 := IsLocalization.map_units A s2
      have hmulA' : algebraMap Poly6 A c.1 * x * (algebraMap Poly6 A s1.1 * algebraMap Poly6 A s2.1) =
          algebraMap Poly6 A c.1 * y * (algebraMap Poly6 A s1.1 * algebraMap Poly6 A s2.1) := by
        calc _ = algebraMap Poly6 A c.1 * (x * algebraMap Poly6 A s1.1 * algebraMap Poly6 A s2.1) := by ring
          _ = algebraMap Poly6 A c.1 * (y * algebraMap Poly6 A s2.1 * algebraMap Poly6 A s1.1) := hmulA
          _ = _ := by ring
      exact (hu1.mul hu2).mul_right_cancel hmulA'
  have hmap_eq : l.map (algebraMap Poly6 B) = (l.map (algebraMap Poly6 A)).map (algebraMap A B) := by
    rw [List.map_map]; congr 1; funext x; exact (IsLocalization.map_eq hle x).symm
  rw [hmap_eq]
  exact hreg.of_isLocalization B (Submonoid.map (algebraMap Poly6 A) P.primeCompl)

lemma March6.regular {P : Ideal Poly6} {l : List Poly6} [P.IsPrime]
    (h : March6 ⊥ P l) (he : BelowPoint6 P) :
    RingTheory.Sequence.IsWeaklyRegular (Localization.AtPrime P)
      (l.map (algebraMap Poly6 (Localization.AtPrime P))) := by
  obtain ⟨z, x, hl⟩ := he
  let Q := locus6 z (pointKer5 x)
  have hQ : Q.IsPrime := locus6_prime (pointKer5_isMaximal x).isPrime z
  let R := Localization.AtPrime P
  let e := algebraMap Poly6 R
  let _ : Algebra BaseField R := (e.comp (algebraMap BaseField Poly6)).toAlgebra
  have hRad : (Ideal.ofList (l.map e)).radical = IsLocalRing.maximalIdeal R := by
    rw [ofList_map]
    exact (IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes R P _ h.primary).trans
      (IsLocalization.AtPrime.map_eq_maximalIdeal _ _)
  have hen : l.length + d6 P = 6 := by rw [add_comm, ← h.rank, ambient_dim6]
  obtain ⟨t, ht, hm, hc⟩ := local_reference6 h.stop hl hQ hen
  have hw := regular_restrict6 hl (seq6_regular hc)
  have hmem (b) (hb : b ∈ t.map e) : b ∈ IsLocalRing.maximalIdeal R := by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hb
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff R P u).mpr (hm u hu)
  exact K1_13_7_5_3_3_1.weaklyRegular_of_parameters (k := BaseField) (t.map e) (l.map e)
    (by rw [List.length_map, List.length_map, ht]) hmem
    ((IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal hmem).mpr hw) hRad

lemma March6.equal_length {P : Ideal Poly6} {l : List Poly6} (h : March6 ⊥ P l) (he : BelowPoint6 P) :
    localLength (seq6 l) P h.stop = localLength (Ideal.ofList l) P h.stop := by
  have := h.stop
  let R := Localization.AtPrime P
  let e := algebraMap Poly6 R
  have hh := seq6_after e _ (h.regular he)
  rw [ofList_map] at hh
  change Module.length R (R ⧸ (seq6 l).map e) = Module.length R (R ⧸ (Ideal.ofList l).map e)
  rw [hh]

private lemma reg_sat6 (I : Ideal Poly6) (a : Poly6) : Koala6979.Part24.Regular (saturate I a) a := by
  intro x
  constructor
  · intro hx
    rw [mul_comm] at hx
    have hq : Ideal.Quotient.mk (saturate I a) (a * x) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
    have hq' : a • Ideal.Quotient.mk (saturate I a) x = 0 := by
      simpa [Algebra.smul_def] using hq
    exact Ideal.Quotient.eq_zero_iff_mem.mp (regular_saturate I a (hq'.trans (smul_zero a).symm))
  · exact fun hx => (saturate I a).mul_mem_right a hx

lemma March6.powers {P : Ideal Poly6} {l : List Poly6} {a : Poly6}
    (h : March6 ⊥ P (l ++ [a])) (he : BelowPoint6 P) (n : ℕ) :
    (n : ℕ∞) * localLength (cut (Ideal.ofList l) a) P h.stop ≤
      localLength (cut (Ideal.ofList l) (a ^ n)) P h.stop := by
  have := h.stop
  have h0 := h.equal_length he
  rw [Ideal.ofList_append, Ideal.ofList_singleton,
      show seq6 (l ++ [a]) = strict6 (seq6 l) a by simp [seq6], strict6] at h0
  let J := saturate (seq6 l) a
  have h1 : localLength (J ⊔ Ideal.span {a ^ n}) P h.stop =
      (n : ℕ∞) * localLength (J ⊔ Ideal.span {a}) P h.stop :=
    Koala6979.Part24.length_cut_pow (reg_sat6 (seq6 l) a) n ⟨P, h.stop⟩
  unfold cut
  rw [← h0, ← h1]
  exact length_mono h.stop (sup_le_sup_right (seq6_le.trans (le_saturate _ _)) _)

def cost6 (V P : Ideal Poly6) : List Poly6 → ℕ
  | [] => if V = P then 1 else 0
  | f :: l => ∑ W ∈ branches (cut V f) P, cycleWeight (cut V f) W * cost6 W P l

lemma March6.compute {V P : Ideal Poly6} {l : List Poly6} {a : Poly6}
    (h : March6 V P (l ++ [a])) :
    cost6 V P (l ++ [a]) = ∑ W ∈ branches (V ⊔ Ideal.ofList l) P,
      cost6 V W l * cycleWeight (cut W a) P := by
  induction l generalizing V with
  | nil =>
    have := h.stop
    simp only [List.nil_append, cost6, Ideal.ofList_nil, sup_bot_eq]
    have hmin := h.single
    have hbr : branches (cut V a) P = {P} := by
      ext W; rw [branch_mem, Finset.mem_singleton]
      exact ⟨fun ⟨hW, hWP⟩ => le_antisymm hWP (hmin.2 ⟨hW.isPrime, hW.le⟩ hWP), fun hW => by subst hW; exact ⟨hmin, le_rfl⟩⟩
    have hbrV : branches V P = {V} := by
      ext W; rw [branch_mem, Finset.mem_singleton]
      exact ⟨fun ⟨hW, _⟩ => le_antisymm (hW.2 ⟨h.start, le_rfl⟩ hW.le) hW.le,
        fun hW => by subst hW; exact ⟨⟨⟨h.start, le_rfl⟩, fun _ hQ _ => hQ.2⟩, h.low⟩⟩
    rw [hbr, hbrV, Finset.sum_singleton, Finset.sum_singleton]; simp
  | cons f t ih =>
    have := h.stop
    rw [List.cons_append, cost6]
    have heq : ∑ W ∈ branches (cut V f) P, cycleWeight (cut V f) W * cost6 W P (t ++ [a]) =
        ∑ W ∈ branches (cut V f) P, cycleWeight (cut V f) W *
          ∑ U ∈ branches (W ⊔ Ideal.ofList t) P, cost6 W U t * cycleWeight (cut U a) P :=
      Finset.sum_congr rfl fun W hW => by rw [ih (h.down hW)]
    rw [heq]
    let S_U := branches (V ⊔ Ideal.ofList (f :: t)) P
    have hsub : ∀ W ∈ branches (cut V f) P, branches (W ⊔ Ideal.ofList t) P ⊆ S_U := fun W hW U hU => by
      obtain ⟨hWmin, _⟩ := branch_mem.mp hW
      obtain ⟨hUmin, hUP⟩ := branch_mem.mp hU
      have hU_dim : d6 U = d6 P + 1 := ((h.down hW).split hU).2.rank
      rw [branch_mem]
      refine ⟨⟨⟨hUmin.isPrime, ?_⟩, fun Q hQ hQU => ?_⟩, hUP⟩
      · rw [Ideal.ofList_cons, ← sup_assoc]; exact (sup_le_sup_right hWmin.le _).trans hUmin.le
      · have hQ_le := h.ceiling Q hQ.1 hQ.2 (hQU.trans hUP)
        by_contra hnot
        have := strict_dim6 hQ.1 hUmin.isPrime (lt_of_le_not_ge hQU hnot)
        omega
    have hswap : ∑ W ∈ branches (cut V f) P, cycleWeight (cut V f) W *
          ∑ U ∈ branches (W ⊔ Ideal.ofList t) P, cost6 W U t * cycleWeight (cut U a) P =
        ∑ U ∈ S_U, (∑ W ∈ (branches (cut V f) P).filter (fun W => U ∈ branches (W ⊔ Ideal.ofList t) P),
          cycleWeight (cut V f) W * cost6 W U t) * cycleWeight (cut U a) P := by
      have h1 : ∀ W ∈ branches (cut V f) P,
          cycleWeight (cut V f) W * ∑ U ∈ branches (W ⊔ Ideal.ofList t) P, cost6 W U t * cycleWeight (cut U a) P =
          ∑ U ∈ S_U, if U ∈ branches (W ⊔ Ideal.ofList t) P then
            cycleWeight (cut V f) W * cost6 W U t * cycleWeight (cut U a) P else 0 := fun W hW => by
        rw [Finset.mul_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hsub W hW)]
        exact Finset.sum_congr rfl fun U _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun U _ => by rw [Finset.sum_mul, Finset.sum_filter]
    rw [hswap]
    refine Finset.sum_congr rfl fun U hU => ?_
    congr 1; rw [cost6]
    have hfil : (branches (cut V f) P).filter (fun W => U ∈ branches (W ⊔ Ideal.ofList t) P) =
        branches (cut V f) U := by
      obtain ⟨hUmin, hUP⟩ := branch_mem.mp hU; have := hUmin.isPrime
      ext W; rw [Finset.mem_filter, branch_mem, branch_mem, branch_mem]
      constructor
      · rintro ⟨⟨hWmin, _⟩, hUminW, _⟩; exact ⟨hWmin, le_sup_left.trans hUminW.le⟩
      · rintro ⟨hWmin, hWU⟩
        refine ⟨⟨hWmin, hWU.trans hUP⟩, ⟨⟨hUmin.isPrime, sup_le hWU ?_⟩, fun Q hQ hQU => ?_⟩, hUP⟩
        · have := hUmin.le; rw [Ideal.ofList_cons, ← sup_assoc] at this; exact le_sup_right.trans this
        · apply hUmin.2 ⟨hQ.1, ?_⟩ hQU
          rw [Ideal.ofList_cons, ← sup_assoc]
          exact sup_le (hWmin.le.trans (le_sup_left.trans hQ.2)) (le_sup_right.trans hQ.2)
    rw [hfil]

lemma March6.bill {P : Ideal Poly6} {l : List Poly6} {a : Poly6}
    (h : March6 ⊥ P (l ++ [a])) (he : BelowPoint6 P) :
    cycleWeight (Ideal.ofList (l ++ [a])) P ≤
      ∑ W ∈ branches (Ideal.ofList l) P, cycleWeight (Ideal.ofList l) W * cycleWeight (cut W a) P := by
  have := h.stop
  have hh := h.ceiling; rw [bot_sup_eq] at hh
  have hs (W) (hw : W ∈ branches (Ideal.ofList l) P) : (cut W a).IsMinimalPrime P :=
    (h.split (W := W) (by rwa [bot_sup_eq])).2.single
  obtain ⟨c, hc⟩ := local_upper zeroSpace6 P (Ideal.ofList l) a (hh.pure h.stop rfl) hs
  have hl : (c + 1) * cycleWeight (Ideal.ofList (l ++ [a])) P ≤
      c + (c + 1) * ∑ W ∈ branches (Ideal.ofList l) P, cycleWeight (Ideal.ofList l) W * cycleWeight (cut W a) P := by
    apply ENat.natCast_le_natCast.mp
    rw [Nat.cast_mul, cycles6 h.primary]
    change _ * localLength (Ideal.ofList (l ++ [a])) P h.stop ≤ _
    rw [Ideal.ofList_append, Ideal.ofList_singleton]
    exact (h.powers he (c + 1)).trans (hc (c + 1))
  by_contra! hn
  have h' := (Nat.mul_le_mul_left (c + 1) (Nat.succ_le_of_lt hn)).trans hl
  rw [Nat.mul_succ] at h'; omega

theorem March6.pay {P : Ideal Poly6} {l : List Poly6} (h : March6 ⊥ P l) (he : BelowPoint6 P) :
    cycleWeight (Ideal.ofList l) P ≤ cost6 ⊥ P l := by
  induction l using List.reverseRecOn generalizing P with
  | nil =>
    have := h.stop; have hj := h.same
    have hu : Ideal.ofList ([] : List Poly6) = P := by rw [← hj]; simp [Ideal.ofList]
    apply ENat.natCast_le_natCast.mp
    rw [cycles6 h.primary]
    change localLength (Ideal.ofList ([] : List Poly6)) P h.stop ≤ ((cost6 ⊥ P [] : ℕ) : ℕ∞)
    rw [hu, length_vertex]; simp [cost6, hj]
  | append_singleton l a ih =>
    refine (h.bill he).trans ?_
    rw [h.compute, bot_sup_eq]
    refine Finset.sum_le_sum fun W hw => Nat.mul_le_mul_right _ ?_
    have hs := h.split (W := W) (by rwa [bot_sup_eq])
    obtain ⟨z, x', hh⟩ := he
    exact ih hs.1 ⟨z, x', hs.2.low.trans hh⟩

/-! #### `Move6`, `Pass6`, `visit6`, `Chain6`, `Offer6`, `Ramp6`, `Deep6Q`, `Strong6Q`, `At6`, `pack6_length` -/

abbrev Move6 := Ideal Poly6 → Poly6

def Pass6 (P : Ideal Poly6) : List Move6 → Ideal Poly6 → Prop
  | [], V => V = P
  | g :: t, V =>
      V.IsPrime ∧ P.IsPrime ∧ V ≤ P ∧ g V ∉ V ∧ g V ∈ P ∧
        ∀ W ∈ branches (cut V (g V)) P, Pass6 P t W

def visit6 (P : Ideal Poly6) : List Move6 → Ideal Poly6 → ℕ
  | [], V => if V = P then 1 else 0
  | g :: t, V => ∑ W ∈ branches (cut V (g V)) P, cycleWeight (cut V (g V)) W * visit6 P t W

lemma Pass6.info {P V : Ideal Poly6} {s : List Move6} {n : ℕ}
    (h : Pass6 P s V) (hp : P.IsPrime) (hd : d6 V = n + s.length) (hb : Bound6 V (n + s.length)) :
    d6 P = n ∧ Bound6 P n ∧ 1 ≤ visit6 P s V := by
  have := hp
  induction s generalizing V with
  | nil => rw [Pass6] at h; subst V; exact ⟨hd, hb, by simp [visit6]⟩
  | cons g t ih =>
    rw [Pass6] at h; obtain ⟨hv, _, hl, ho, he, hh⟩ := h
    obtain ⟨W, hw, hW⟩ := Ideal.exists_minimalPrimes_le (cut_le.mpr ⟨hl, he⟩)
    have hm : W ∈ branches (cut V (g V)) P := branch_mem.mpr ⟨hw, hW⟩
    rw [List.length_cons, ← Nat.add_assoc] at hd hb
    have hd' := next_dim6 hv ho hw
    obtain ⟨hdp, hbp, ht⟩ := ih (hh _ hm) (by omega) (after_prime6 hv hb ho hw.le)
    refine ⟨hdp, hbp, ?_⟩
    rw [visit6]
    exact ((cycle6_ge_one hw).trans (Nat.le_mul_of_pos_right _ ht)).trans
      (Finset.single_le_sum (f := fun W => cycleWeight (cut V (g V)) W * visit6 P t W)
        (fun _ _ => Nat.zero_le _) hm)

lemma Pass6.from_bot {P : Ideal Poly6} {s : List Move6} {n : ℕ}
    (h : Pass6 P s ⊥) (hp : P.IsPrime) (hd : n + s.length = 6) :
    d6 P = n ∧ Bound6 P n ∧ 1 ≤ visit6 P s ⊥ :=
  h.info hp (hd ▸ ambient_dim6) (by rw [hd]; exact ambient6)

lemma Pass6.to_march {P V : Ideal Poly6} {l : List Poly6}
    (h : Pass6 P (l.map fun f _ => f) V) (hp : P.IsPrime) (hV : V.IsPrime) :
    March6 V P l ∧ visit6 P (l.map fun f _ => f) V = cost6 V P l := by
  induction l generalizing V with
  | nil =>
    rw [List.map_nil, Pass6] at h; subst V
    exact ⟨⟨hp, hp, le_rfl, by simp [Ideal.ofList], by simp, fun J hj hJ hJP => by
      rw [Ideal.ofList_nil, sup_bot_eq] at hJ; rw [le_antisymm hJP hJ]⟩, rfl⟩
  | cons f t ih =>
    rw [List.map_cons, Pass6] at h
    obtain ⟨hv, _, hl, ho, hfP, hbr⟩ := h
    have hsub : ∀ W ∈ branches (cut V f) P, March6 W P t ∧ visit6 P (t.map fun g _ => g) W = cost6 W P t :=
      fun W hW => ih (hbr W hW) (branch_mem.mp hW).1.isPrime
    obtain ⟨W0, hW0min, hW0P⟩ := Ideal.exists_minimalPrimes_le (cut_le.mpr ⟨hl, hfP⟩)
    have hW0 : W0 ∈ branches (cut V f) P := branch_mem.mpr ⟨hW0min, hW0P⟩
    have hM0 := (hsub W0 hW0).1
    refine ⟨⟨hv, hp, hl, ?_, ?_, ?_⟩, ?_⟩
    · rw [Ideal.ofList_cons]; exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hfP) hM0.through
    · have := next_dim6 hv ho hW0min; have := hM0.rank; rw [List.length_cons]; omega
    · intro J hJ hle hJP
      obtain ⟨W, hWmin, hWJ⟩ := Ideal.exists_minimalPrimes_le
        (show cut V f ≤ J from by rw [Ideal.ofList_cons, ← sup_assoc] at hle; exact le_sup_left.trans hle)
      have hW : W ∈ branches (cut V f) P := branch_mem.mpr ⟨hWmin, hWJ.trans hJP⟩
      refine (hsub W hW).1.final J hJ (sup_le hWJ ?_) hJP
      rw [Ideal.ofList_cons, ← sup_assoc] at hle; exact le_sup_right.trans hle
    · rw [List.map_cons, visit6, cost6]
      exact Finset.sum_congr rfl fun W hW => by rw [(hsub W hW).2]

inductive Chain6 (D : Bounds6) : List Move6 → Finset (Fin 6) → Finset (Fin 6) → Prop
  | nil (S : Finset (Fin 6)) : Chain6 D [] S S
  | cons {g : Move6} {t : List Move6} {S S' : Finset (Fin 6)} {i : Fin 6}
      (hi : i ∉ S') (hfit : ∀ V, Size6 (g V) (D.c i) (D.b i))
      (hrest : Chain6 D t S S') : Chain6 D (g :: t) S (insert i S')

theorem Chain6.total {D : Bounds6} {s : List Move6} {S S' : Finset (Fin 6)}
    (hc : Chain6 D s S S') {V : Ideal Poly6} (hV : Bound6 V S'.card)
    (T : Finset (Ideal Poly6)) (ht : ∀ P ∈ T, Pass6 P s V) :
    (∑ P ∈ T, (visit6 P s V : ℚ) * mass6 D P S) ≤ mass6 D V S' := by
  induction hc generalizing V T with
  | nil S =>
    by_cases hVmem : V ∈ T
    · have hTsub : ∀ P ∈ T, P = V := fun P hP => (ht P hP).symm
      rw [Finset.sum_eq_single_of_mem V hVmem (fun P hP hPV => absurd (hTsub P hP) hPV)]; simp [visit6]
    · rw [Finset.sum_eq_zero fun P hP => absurd ((ht P hP) ▸ hP) hVmem]; exact mass6_nonneg D V S hV
  | @cons g t S S' i hi hfit hrest ih =>
    by_cases hTe : T = ∅
    · subst hTe; simp [mass6_nonneg D V _ hV]
    obtain ⟨P0, hP0⟩ := Finset.nonempty_iff_ne_empty.mpr hTe
    obtain ⟨hVp, _, _, hgo, _, _⟩ := ht P0 hP0
    have hcard : (insert i S').card = S'.card + 1 := Finset.card_insert_of_notMem hi
    rw [hcard] at hV
    have hexp : ∑ P ∈ T, (visit6 P (g :: t) V : ℚ) * mass6 D P S =
        ∑ W ∈ T.biUnion (branches (cut V (g V))), (cycleWeight (cut V (g V)) W : ℚ) *
          ∑ P ∈ T.filter (fun P => W ∈ branches (cut V (g V)) P), (visit6 P t W : ℚ) * mass6 D P S := by
      simp only [visit6, Nat.cast_sum, Nat.cast_mul]
      exact fold_pairs T (branches (cut V (g V))) (fun W => (cycleWeight (cut V (g V)) W : ℚ))
        (fun W P => (visit6 P t W : ℚ)) (fun P => mass6 D P S)
    rw [hexp]
    refine le_trans ?_ (divisor_poly6 D V S' i hVp hi hV (g V) (hfit V) hgo
      (T.biUnion (branches (cut V (g V)))) id (cycleWeight (cut V (g V))) (Set.injOn_id _) ?_)
    · refine Finset.sum_le_sum fun W hW => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      obtain ⟨P, hPT, hWP⟩ := Finset.mem_biUnion.mp hW
      have := (ht P hPT).2.1
      obtain ⟨hWmin, _⟩ := branch_mem.mp hWP
      exact ih (after_prime6 hVp hV hgo hWmin.le) _ fun Q hQ =>
        (ht Q (Finset.mem_filter.mp hQ).1).2.2.2.2.2 W (Finset.mem_filter.mp hQ).2
    · intro W hW
      obtain ⟨P, hPT, hWP⟩ := Finset.mem_biUnion.mp hW
      have := (ht P hPT).2.1
      obtain ⟨hWmin, _⟩ := branch_mem.mp hWP
      exact ⟨hWmin, (cycles6 hWmin).le⟩

lemma Chain6.from_bot {D : Bounds6} {s : List Move6} {S : Finset (Fin 6)}
    (hc : Chain6 D s S Finset.univ) (T : Finset (Ideal Poly6)) (ht : ∀ P ∈ T, Pass6 P s ⊥) :
    (∑ P ∈ T, (visit6 P s ⊥ : ℚ) * mass6 D P S) ≤ area6 D := by
  rw [← mass6_bot D]
  exact hc.total (by rw [Finset.card_univ, Fintype.card_fin]; exact ambient6) T ht

lemma fourFunds6 (D : Bounds6) {g0 g1 g2 g3 : Move6}
    (h0 : ∀ V, Size6 (g0 V) (D.c 0) (D.b 0)) (h1 : ∀ V, Size6 (g1 V) (D.c 1) (D.b 1))
    (h2 : ∀ V, Size6 (g2 V) (D.c 2) (D.b 2)) (h3 : ∀ V, Size6 (g3 V) (D.c 3) (D.b 3)) :
    Chain6 D [g0, g1, g2, g3] {4, 5} Finset.univ := by
  have hU : insert (0 : Fin 6) (insert 1 (insert 2 (insert 3 ({4, 5} : Finset (Fin 6))))) = Finset.univ := by decide
  rw [← hU]
  exact Chain6.cons (by decide) h0 (Chain6.cons (by decide) h1
    (Chain6.cons (by decide) h2 (Chain6.cons (by decide) h3 (Chain6.nil {4, 5}))))

lemma fiveFunds6 (D : Bounds6) {g0 g1 g2 g3 g4 : Move6}
    (h0 : ∀ V, Size6 (g0 V) (D.c 0) (D.b 0)) (h1 : ∀ V, Size6 (g1 V) (D.c 1) (D.b 1))
    (h2 : ∀ V, Size6 (g2 V) (D.c 2) (D.b 2)) (h3 : ∀ V, Size6 (g3 V) (D.c 3) (D.b 3))
    (h4 : ∀ V, Size6 (g4 V) (D.c 4) (D.b 4)) :
    Chain6 D [g0, g1, g2, g3, g4] {5} Finset.univ := by
  have hU : insert (0 : Fin 6) (insert 1 (insert 2 (insert 3 (insert 4 ({5} : Finset (Fin 6)))))) = Finset.univ := by decide
  rw [← hU]
  exact Chain6.cons (by decide) h0 (Chain6.cons (by decide) h1
    (Chain6.cons (by decide) h2 (Chain6.cons (by decide) h3 (Chain6.cons (by decide) h4 (Chain6.nil {5})))))

lemma sixFunds6 (D : Bounds6) {g0 g1 g2 g3 g4 g5 : Move6}
    (h0 : ∀ V, Size6 (g0 V) (D.c 0) (D.b 0)) (h1 : ∀ V, Size6 (g1 V) (D.c 1) (D.b 1))
    (h2 : ∀ V, Size6 (g2 V) (D.c 2) (D.b 2)) (h3 : ∀ V, Size6 (g3 V) (D.c 3) (D.b 3))
    (h4 : ∀ V, Size6 (g4 V) (D.c 4) (D.b 4)) (h5 : ∀ V, Size6 (g5 V) (D.c 5) (D.b 5)) :
    Chain6 D [g0, g1, g2, g3, g4, g5] ∅ Finset.univ := by
  have hU : insert (0 : Fin 6) (insert 1 (insert 2 (insert 3 (insert 4 (insert 5 (∅ : Finset (Fin 6))))))) = Finset.univ := by decide
  rw [← hU]
  exact Chain6.cons (by decide) h0 (Chain6.cons (by decide) h1
    (Chain6.cons (by decide) h2 (Chain6.cons (by decide) h3
      (Chain6.cons (by decide) h4 (Chain6.cons (by decide) h5 (Chain6.nil ∅))))))

structure Ramp6 where
  floor : ℕ → System6
  rises : ∀ {i j}, i ≤ j → floor i ≤ floor j
  nonempty : ¬ baseOf6 (floor 0 : Set Poly6) ⊥

def OpenAt6 (R₀ : Ramp6) (d i : ℕ) (P : Ideal Poly6) : Prop :=
  ∀ V : Ideal Poly6, V.IsPrime → V ≤ P → baseOf6 (R₀.floor i : Set Poly6) V → d6 V < d

lemma OpenAt6.along {R₀ : Ramp6} {d i : ℕ} {P Q : Ideal Poly6}
    (h : OpenAt6 R₀ d i P) (hl : Q ≤ P) : OpenAt6 R₀ d i Q :=
  fun V hv hVQ hb => h V hv (hVQ.trans hl) hb

lemma OpenAt6.raise {R₀ : Ramp6} {d i j : ℕ} {P : Ideal Poly6}
    (h : OpenAt6 R₀ d i P) (hij : i ≤ j) : OpenAt6 R₀ d j P :=
  fun V hv hVP hb => h V hv hVP (baseOf6_mono (R₀.rises hij) hb)

/-- General `(e, q0)` depth property for `Ramp6`. -/
def Deep6Q (R₀ : Ramp6) (e q0 m : ℕ) : Prop :=
  ∀ {k i : ℕ} {P : Ideal Poly6} {f : Poly6},
    i ≤ m → baseOf6 (R₀.floor i : Set Poly6) P → f ∈ R₀.floor k →
      ∀ w : List (Fin 6), k + wordWt6Q e q0 w ≤ i → iterateD6 w (pack6 BaseField f) ∈ liftIdeal6 P

/-- General `(e, q0)` differential closure property for `Ramp6`. -/
def Strong6Q (R₀ : Ramp6) (e m : ℕ) : Prop :=
  ∀ D : Op6, allowed6 D → ∀ i, i + e ≤ m → ∀ f ∈ R₀.floor i, act6 D f ∈ R₀.floor (i + e)

lemma Strong6Q.repeated {R₀ : Ramp6} {e m k l : ℕ} {f : Poly6} {D : Op6}
    (h : Strong6Q R₀ e m) (hd : allowed6 D) (hf : f ∈ R₀.floor k) (hl : k + e * l ≤ m) :
    (act6 D)^[l] f ∈ R₀.floor (k + e * l) := by
  induction l with
  | zero => simpa
  | succ l ih =>
    rw [Function.iterate_succ_apply', Nat.mul_succ, ← add_assoc]
    rw [Nat.mul_succ] at hl
    exact h _ hd _ (by omega) _ (ih (by omega))

def denseSub6Q {h A_fam : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A_fam M Γ) (A : Finset K) (C : Class5) (b e q0 m : ℕ) : System6 where
  carrier := dense6Q M F A C b e q0 m
  zero_mem' := dense6Q_zero M F A C b e q0 m
  add_mem' := fun hf hg => dense6Q_add hf hg
  smul_mem' := fun c f hf => by
    have hsm : c • f = Polynomial.C (MvPolynomial.C c) * f := by
      ext n; simp [Polynomial.coeff_C_mul, MvPolynomial.smul_eq_C_mul]
    rw [hsm]; exact dense6Q_smul c hf

def weightedRamp6Q {h A_fam : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A_fam M Γ) (A : Finset K) (C : Class5) (b e q0 m : ℕ)
    (hx : ¬ baseOf6 (dense6Q M F A C b e q0 m) ⊥) : Ramp6 where
  floor i := denseSub6Q M F A C b e q0 (m - i)
  rises := fun hij _ hf => dense6Q_mono_m (Nat.sub_le_sub_left hij m) hf
  nonempty := by simpa [denseSub6Q] using hx

lemma weightedRamp6Q_deep {h A_fam : ℕ} {u del} {M : P1.ModelAt h u del} {Γ : Finset K}
    {F : P1.FamilyAt A_fam M Γ} {A : Finset K} {C : Cap5} {A0 b e q0 m : ℕ}
    (hx : ¬ baseOf6 (dense6Q M F A (C, A0) b e q0 m) ⊥) :
    Deep6Q (weightedRamp6Q M F A (C, A0) b e q0 m hx) e q0 m := by
  intro k i P f hi hb hf w hw
  have hiter : ∀ (u : List (Fin 6)) (g : Poly6) (r : ℕ),
      g ∈ dense6Q M F A (C, A0) b e q0 r → wordWt6Q e q0 u ≤ r →
      (pack6 BaseField).symm (iterateD6 u (pack6 BaseField g)) ∈
        dense6Q M F A (C, A0) b e q0 (r - wordWt6Q e q0 u) := by
    intro u; induction u with
    | nil => intro g r hg _; simpa [iterateD6, wordWt6Q] using hg
    | cons t u ih =>
      intro g r hg hwu
      have hcons : wordWt6Q e q0 (t :: u) = stepWt6Q e q0 t + wordWt6Q e q0 u := rfl
      have ht : wordWt6Q e q0 u ≤ r := by omega
      have h1 := ih g r hg ht
      have h2 := dense6Q_pderiv h1 t (n := r - wordWt6Q e q0 (t :: u)) (by omega)
      simpa [iterateD6] using h2
  have hmem := hiter w f (m - k) hf (by omega)
  have hfloor : (pack6 BaseField).symm (iterateD6 w (pack6 BaseField f)) ∈
      (weightedRamp6Q M F A (C, A0) b e q0 m hx).floor i :=
    dense6Q_mono_m (by omega) hmem
  exact mem_pack6_symm.mp (hb _ hfloor)

lemma weightedRamp6Q_strong {h A_fam : ℕ} {u del} {M : P1.ModelAt h u del} {Γ : Finset K}
    {F : P1.FamilyAt A_fam M Γ} {A : Finset K} {C : Cap5} {A0 b e q0 m : ℕ}
    (hqe : q0 ≤ e) (hx : ¬ baseOf6 (dense6Q M F A (C, A0) b e q0 m) ⊥) :
    Strong6Q (weightedRamp6Q M F A (C, A0) b e q0 m hx) e m := fun D hd i hi f hf =>
  dense6Q_flow hd hqe hf (n := m - (i + e)) (by omega)

def At6 {W : Ideal Poly6} (I : Layer6 (liftIdeal6 W)) (R₀ : Ramp6) (n : ℕ) : Prop :=
  ∀ {l k : ℕ} {f : Poly6}, f ∈ R₀.floor k → k + l ≤ n + 1 → pack6 BaseField f ∈ I.part l

lemma At6.push {W : Ideal Poly6} {I : Layer6 (liftIdeal6 W)} {R₀ : Ramp6} {n e m : ℕ} {D : Op6}
    (ha : At6 I R₀ n) (hs : Strong6Q R₀ e m) (hn : n ≤ m) (hd : allowed6 D) :
    At6 (push6 I D e) R₀ n := fun {l k f} hf hl => push6_iff.mpr fun j => by
  by_cases he : k + e * j ≤ n
  · rw [← act6_repeat]
    exact ha (hs.repeated hd hf (he.trans hn)) (by omega)
  · rw [show l - e * j = 0 by omega, I.zero]; exact Submodule.mem_top

lemma Deep6Q.at_start {R₀ : Ramp6} {e q0 m n : ℕ} {W : Ideal Poly6}
    (hh : Deep6Q R₀ e q0 m) (hp : (liftIdeal6 W).IsPrime) (hn : n ≤ m)
    (hw : baseOf6 (R₀.floor n : Set Poly6) W) : At6 (start6 hp) R₀ n := fun {l k f} hf hl => by
  by_cases hl0 : l = 0
  · subst hl0; rw [(start6 hp).zero]; exact Submodule.mem_top
  · simp only [start6, ite_eq_right hl0]
    exact hh hn hw hf [] (by simp [wordWt6Q]; omega)

lemma Deep6Q.at_seed {R₀ : Ramp6} {e q0 m n : ℕ} {W : Ideal Poly6} {t : Fin 6}
    (ht : t = 4 ∨ t = 5) (hh : Deep6Q R₀ e q0 m) (hp : (liftIdeal6 W).IsPrime) (hn : n ≤ m)
    (hw : baseOf6 (R₀.floor n : Set Poly6) W) : At6 (seedLayer6Q hp t q0) R₀ n := fun {l k f} hf hl =>
  push6_iff.mpr fun j => by
    have hiter : ∀ r : ℕ, (basic6 t)^[r] (pack6 BaseField f) = iterateD6 (List.replicate r t) (pack6 BaseField f) := fun r => by
      induction r with | zero => rfl | succ r ih => rw [Function.iterate_succ_apply', ih, List.replicate_succ, iterateD6]; rfl
    by_cases h0 : l - q0 * j = 0
    · rw [h0, (start6 hp).zero]; exact Submodule.mem_top
    · simp only [start6, ite_eq_right h0]
      have hwt : wordWt6Q e q0 (List.replicate j t) = q0 * j := by
        rw [wordWt6Q_copies, mul_comm]; rcases ht with rfl | rfl <;> simp [stepWt6Q]
      rw [hiter j]
      exact hh hn hw hf (List.replicate j t) (by rw [hwt]; omega)

lemma Deep6Q.at_axes {R₀ : Ramp6} {e q0 m n : ℕ} {W : Ideal Poly6} (hq0 : 0 < q0)
    (hh : Deep6Q R₀ e q0 m) (hp : (liftIdeal6 W).IsPrime) (hn : n ≤ m)
    (hw : baseOf6 (R₀.floor n : Set Poly6) W) : At6 (axesLayer6Q hp hq0) R₀ n := fun {l k f} hf hl =>
  (mem_filtered6_tri6Q_iff hq0).mpr fun i j hij => by
    have happ : ∀ (w1 w2 : List (Fin 6)) (q : Jets6), iterateD6 (w1 ++ w2) q = iterateD6 w1 (iterateD6 w2 q) :=
      fun w1 w2 q => by induction w1 with | nil => rfl | cons a w1 ih => simp [iterateD6, ih]
    have hrep : ∀ (t : Fin 6) (r : ℕ) (q : Jets6),
        iterateD6 (List.replicate r t) q = (MvPolynomial.pderiv t : Jets6 → Jets6)^[r] q :=
      fun t r q => by induction r with | zero => rfl | succ r ih => rw [List.replicate_succ, iterateD6, ih, Function.iterate_succ_apply']
    have hmix_eq : mix6 i j (pack6 BaseField f) =
        iterateD6 (List.replicate j 5 ++ List.replicate i 4) (pack6 BaseField f) := by
      rw [happ, hrep 5 j, hrep 4 i, mix6]
    have hwt : wordWt6Q e q0 (List.replicate j 5 ++ List.replicate i 4) = q0 * i + q0 * j := by
      rw [wordWt6Q_append, wordWt6Q_copies, wordWt6Q_copies]
      simp [stepWt6Q]; ring
    rw [hmix_eq]
    exact hh hn hw hf (List.replicate j 5 ++ List.replicate i 4) (by rw [hwt]; omega)

lemma Deep6Q.at_seeds {R₀ : Ramp6} {e q0 m n : ℕ} {W : Ideal Poly6} (hq0 : 0 < q0)
    (hh : Deep6Q R₀ e q0 m) (hp : (liftIdeal6 W).IsPrime) (hn : n ≤ m)
    (hw : baseOf6 (R₀.floor n : Set Poly6) W) : At6 (seedsLayer6Q hp q0) R₀ n := fun {l k f} hf hl =>
  push6_iff.mpr fun i => push6_iff.mpr fun j => by
    by_cases h0 : l - q0 * i - q0 * j = 0
    · rw [h0, (start6 hp).zero]; exact Submodule.mem_top
    · simp only [start6, ite_eq_right h0]
      have hmix_eq : (basic6 5)^[j] ((basic6 4)^[i] (pack6 BaseField f)) = mix6 i j (pack6 BaseField f) := rfl
      rw [hmix_eq]
      exact (mem_filtered6_tri6Q_iff hq0).mp (hh.at_axes hq0 hp hn hw hf hl) i j (by omega)

lemma pack6_length (I P : Ideal Poly6) (hp : P.IsPrime) :
    localLength I P hp = localLength (liftIdeal6 I) (liftIdeal6 P) (liftIdeal6_isPrime hp) :=
  transfer (pack6 BaseField).toRingEquiv I P (liftIdeal6 P) hp (liftIdeal6_isPrime hp)
    fun _ => mem_pack6

lemma March6.pay_of_length {P : Ideal Poly6} {l : List Poly6} {w : ℕ}
    (h : March6 ⊥ P l) (he : BelowPoint6 P)
    (hw : (w : ℕ∞) ≤ localLength (Ideal.ofList l) P h.stop) : w ≤ cost6 ⊥ P l :=
  (ENat.natCast_le_natCast.mp (hw.trans (cycles6 h.primary).symm.le)).trans (h.pay he)

end CuttingTree6

/-! ### Section 3: Order-3 `Deep6Q` Multiplicity Fees (Same-Ramp `Suite_3` & Mixed-Ramp `SubT`) -/

section Tower6Fees

lemma liftIdeal6_ofList_eq (l : List Poly6) :
    liftIdeal6 (Ideal.ofList l) = Ideal.ofList (l.map (pack6 BaseField)) :=
  (ofList_map (pack6 BaseField).toRingHom l).symm

/-- `dim 2` prime `W` with `Axes6`: 4-cut multiplicity fee (same or mixed 4th-cut ramp `R₁`). -/
theorem Deep6Q.fee4_axes {R₀ R₁ : Ramp6} {e q0 m m1 n n1 k0 k1 k2 k3 w : ℕ} {W : Ideal Poly6}
    {x y : Jets6} {f0 f1 f2 f3 : Poly6} (hp : W.IsPrime) (he : 0 < e) (hq0 : 0 < q0)
    (hxy : Axes6 (liftIdeal6 W) x y) (hd : d6 W ≤ 2)
    (hh0 : Deep6Q R₀ e q0 m) (hs0 : Strong6Q R₀ e m) (hn0 : n ≤ m) (hb0 : baseOf6 (R₀.floor n : Set Poly6) W)
    (hh1 : Deep6Q R₁ e q0 m1) (hs1 : Strong6Q R₁ e m1) (hn1 : n1 ≤ m1) (hb1 : baseOf6 (R₁.floor n1 : Set Poly6) W)
    (hf0 : f0 ∈ R₀.floor k0) (hf1 : f1 ∈ R₀.floor k1) (hf2 : f2 ∈ R₀.floor k2) (hf3 : f3 ∈ R₁.floor k3)
    (hk0 : k0 ≤ n) (hk1 : k1 ≤ n) (hk2 : k2 ≤ n) (hk3 : k3 ≤ n1)
    (hsum : (n1 + 1 - k3) + (n + 1 - k2) + (n + 1 - k1) + (n + 1 - k0) ≤ 425000)
    (hw : 1001 * (q0 ^ 2 * e ^ 2) * w ≤ 1000 * ((n + 1 - k0) * (n + 1 - k1) * (n + 1 - k2) * (n1 + 1 - k3))) :
    (w : ℕ∞) ≤ localLength (Ideal.ofList [f0, f1, f2, f3]) W hp := by
  obtain ⟨t1, D2, hD2, hpaid⟩ := climb6Q_axes_dim2 hxy hd he hq0
  have ha0 : At6 _ R₀ n := At6.push (At6.push (hh0.at_axes hq0 hxy.prime hn0 hb0) hs0 hn0 (Or.inr ⟨t1, rfl⟩)) hs0 hn0 hD2
  have ha1 : At6 _ R₁ n1 := At6.push (At6.push (hh1.at_axes hq0 hxy.prime hn1 hb1) hs1 hn1 (Or.inr ⟨t1, rfl⟩)) hs1 hn1 hD2
  rw [pack6_length _ W hp, liftIdeal6_ofList_eq]
  exact Paid6.fee4_1001 hpaid (by positivity) (ha0 hf0 (by omega)) (by omega) (ha0 hf1 (by omega)) (by omega)
    (ha0 hf2 (by omega)) (by omega) (ha1 hf3 (by omega)) (by omega) hsum hw

/-- `dim 2` prime `W` with `awake6`: 4-cut multiplicity fee (`q0 * e^3`). -/
theorem Deep6Q.fee4_awake {R₀ R₁ : Ramp6} {e q0 m m1 n n1 k0 k1 k2 k3 w : ℕ} {W : Ideal Poly6}
    {f0 f1 f2 f3 : Poly6} (hp : W.IsPrime) (he : 0 < e) (hq0 : 0 < q0)
    (haw : awake6 (liftIdeal6 W)) (hd : d6 W ≤ 2)
    (hh0 : Deep6Q R₀ e q0 m) (hs0 : Strong6Q R₀ e m) (hn0 : n ≤ m) (hb0 : baseOf6 (R₀.floor n : Set Poly6) W)
    (hh1 : Deep6Q R₁ e q0 m1) (hs1 : Strong6Q R₁ e m1) (hn1 : n1 ≤ m1) (hb1 : baseOf6 (R₁.floor n1 : Set Poly6) W)
    (hf0 : f0 ∈ R₀.floor k0) (hf1 : f1 ∈ R₀.floor k1) (hf2 : f2 ∈ R₀.floor k2) (hf3 : f3 ∈ R₁.floor k3)
    (hk0 : k0 ≤ n) (hk1 : k1 ≤ n) (hk2 : k2 ≤ n) (hk3 : k3 ≤ n1)
    (hsum : (n1 + 1 - k3) + (n + 1 - k2) + (n + 1 - k1) + (n + 1 - k0) ≤ 425000)
    (hw : 1001 * (q0 * e ^ 3) * w ≤ 1000 * ((n + 1 - k0) * (n + 1 - k1) * (n + 1 - k2) * (n1 + 1 - k3))) :
    (w : ℕ∞) ≤ localLength (Ideal.ofList [f0, f1, f2, f3]) W hp := by
  have hpL := liftIdeal6_isPrime hp
  have hgo : ∀ t0 : Fin 6, t0 = 4 ∨ t0 = 5 → movingAt6 (liftIdeal6 W) t0 →
      (w : ℕ∞) ≤ localLength (Ideal.ofList [f0, f1, f2, f3]) W hp := fun t0 ht0 hm => by
    obtain ⟨t1, t2, D3, hD3, hpaid⟩ := climb6Q_awake_dim2 hpL hm hd he hq0
    have ha0 : At6 _ R₀ n := At6.push (At6.push (At6.push (hh0.at_seed ht0 hpL hn0 hb0) hs0 hn0 (Or.inr ⟨t1, rfl⟩)) hs0 hn0 (Or.inr ⟨t2, rfl⟩)) hs0 hn0 hD3
    have ha1 : At6 _ R₁ n1 := At6.push (At6.push (At6.push (hh1.at_seed ht0 hpL hn1 hb1) hs1 hn1 (Or.inr ⟨t1, rfl⟩)) hs1 hn1 (Or.inr ⟨t2, rfl⟩)) hs1 hn1 hD3
    rw [pack6_length _ W hp, liftIdeal6_ofList_eq]
    exact Paid6.fee4_1001 hpaid (by positivity) (ha0 hf0 (by omega)) (by omega) (ha0 hf1 (by omega)) (by omega)
      (ha0 hf2 (by omega)) (by omega) (ha1 hf3 (by omega)) (by omega) hsum hw
  exact haw.elim (hgo 4 (Or.inl rfl)) (hgo 5 (Or.inr rfl))

/-- `dim 1` prime `W` with `Axes6`: 5-cut multiplicity fee (`q0^2 * e^3`). -/
theorem Deep6Q.fee5_axes {R₀ R₁ : Ramp6} {e q0 m m1 n n1 k0 k1 k2 k3 k4 w : ℕ} {W : Ideal Poly6}
    {x y : Jets6} {f0 f1 f2 f3 f4 : Poly6} (hp : W.IsPrime) (he : 0 < e) (hq0 : 0 < q0)
    (hxy : Axes6 (liftIdeal6 W) x y) (hd : d6 W ≤ 1)
    (hh0 : Deep6Q R₀ e q0 m) (hs0 : Strong6Q R₀ e m) (hn0 : n ≤ m) (hb0 : baseOf6 (R₀.floor n : Set Poly6) W)
    (hh1 : Deep6Q R₁ e q0 m1) (hs1 : Strong6Q R₁ e m1) (hn1 : n1 ≤ m1) (hb1 : baseOf6 (R₁.floor n1 : Set Poly6) W)
    (hf0 : f0 ∈ R₀.floor k0) (hf1 : f1 ∈ R₀.floor k1) (hf2 : f2 ∈ R₀.floor k2)
    (hf3 : f3 ∈ R₁.floor k3) (hf4 : f4 ∈ R₀.floor k4)
    (hk0 : k0 ≤ n) (hk1 : k1 ≤ n) (hk2 : k2 ≤ n) (hk3 : k3 ≤ n1) (hk4 : k4 ≤ n)
    (hsum : (n + 1 - k4) + (n1 + 1 - k3) + (n + 1 - k2) + (n + 1 - k1) + (n + 1 - k0) ≤ 425000)
    (hw : 1001 * (q0 ^ 2 * e ^ 3) * w ≤ 1000 * ((n + 1 - k0) * (n + 1 - k1) * (n + 1 - k2) * (n1 + 1 - k3) * (n + 1 - k4))) :
    (w : ℕ∞) ≤ localLength (Ideal.ofList [f0, f1, f2, f3, f4]) W hp := by
  obtain ⟨t1, t2, D3, hD3, hpaid⟩ := climb6Q_axes_dim1 hxy hd he hq0
  have ha0 : At6 _ R₀ n := At6.push (At6.push (At6.push (hh0.at_axes hq0 hxy.prime hn0 hb0) hs0 hn0 (Or.inr ⟨t1, rfl⟩)) hs0 hn0 (Or.inr ⟨t2, rfl⟩)) hs0 hn0 hD3
  have ha1 : At6 _ R₁ n1 := At6.push (At6.push (At6.push (hh1.at_axes hq0 hxy.prime hn1 hb1) hs1 hn1 (Or.inr ⟨t1, rfl⟩)) hs1 hn1 (Or.inr ⟨t2, rfl⟩)) hs1 hn1 hD3
  rw [pack6_length _ W hp, liftIdeal6_ofList_eq]
  exact Paid6.fee5_1001 hpaid (by positivity) (ha0 hf0 (by omega)) (by omega) (ha0 hf1 (by omega)) (by omega)
    (ha0 hf2 (by omega)) (by omega) (ha1 hf3 (by omega)) (by omega) (ha0 hf4 (by omega)) (by omega) hsum hw

/-- `dim 1` prime `W` with `awake6`: 5-cut multiplicity fee (`q0 * e^4`). -/
theorem Deep6Q.fee5_awake {R₀ R₁ : Ramp6} {e q0 m m1 n n1 k0 k1 k2 k3 k4 w : ℕ} {W : Ideal Poly6}
    {f0 f1 f2 f3 f4 : Poly6} (hp : W.IsPrime) (he : 0 < e) (hq0 : 0 < q0)
    (haw : awake6 (liftIdeal6 W)) (hd : d6 W ≤ 1)
    (hh0 : Deep6Q R₀ e q0 m) (hs0 : Strong6Q R₀ e m) (hn0 : n ≤ m) (hb0 : baseOf6 (R₀.floor n : Set Poly6) W)
    (hh1 : Deep6Q R₁ e q0 m1) (hs1 : Strong6Q R₁ e m1) (hn1 : n1 ≤ m1) (hb1 : baseOf6 (R₁.floor n1 : Set Poly6) W)
    (hf0 : f0 ∈ R₀.floor k0) (hf1 : f1 ∈ R₀.floor k1) (hf2 : f2 ∈ R₀.floor k2)
    (hf3 : f3 ∈ R₁.floor k3) (hf4 : f4 ∈ R₀.floor k4)
    (hk0 : k0 ≤ n) (hk1 : k1 ≤ n) (hk2 : k2 ≤ n) (hk3 : k3 ≤ n1) (hk4 : k4 ≤ n)
    (hsum : (n + 1 - k4) + (n1 + 1 - k3) + (n + 1 - k2) + (n + 1 - k1) + (n + 1 - k0) ≤ 425000)
    (hw : 1001 * (q0 * e ^ 4) * w ≤ 1000 * ((n + 1 - k0) * (n + 1 - k1) * (n + 1 - k2) * (n1 + 1 - k3) * (n + 1 - k4))) :
    (w : ℕ∞) ≤ localLength (Ideal.ofList [f0, f1, f2, f3, f4]) W hp := by
  have hpL := liftIdeal6_isPrime hp
  have hgo : ∀ t0 : Fin 6, t0 = 4 ∨ t0 = 5 → movingAt6 (liftIdeal6 W) t0 →
      (w : ℕ∞) ≤ localLength (Ideal.ofList [f0, f1, f2, f3, f4]) W hp := fun t0 ht0 hm => by
    obtain ⟨t1, t2, t3, D4, hD4, hpaid⟩ := climb6Q_awake_dim1 hpL hm hd he hq0
    have ha0 : At6 _ R₀ n := At6.push (At6.push (At6.push (At6.push (hh0.at_seed ht0 hpL hn0 hb0) hs0 hn0 (Or.inr ⟨t1, rfl⟩)) hs0 hn0 (Or.inr ⟨t2, rfl⟩)) hs0 hn0 (Or.inr ⟨t3, rfl⟩)) hs0 hn0 hD4
    have ha1 : At6 _ R₁ n1 := At6.push (At6.push (At6.push (At6.push (hh1.at_seed ht0 hpL hn1 hb1) hs1 hn1 (Or.inr ⟨t1, rfl⟩)) hs1 hn1 (Or.inr ⟨t2, rfl⟩)) hs1 hn1 (Or.inr ⟨t3, rfl⟩)) hs1 hn1 hD4
    rw [pack6_length _ W hp, liftIdeal6_ofList_eq]
    exact Paid6.fee5_1001 hpaid (by positivity) (ha0 hf0 (by omega)) (by omega) (ha0 hf1 (by omega)) (by omega)
      (ha0 hf2 (by omega)) (by omega) (ha1 hf3 (by omega)) (by omega) (ha0 hf4 (by omega)) (by omega) hsum hw
  exact haw.elim (hgo 4 (Or.inl rfl)) (hgo 5 (Or.inr rfl))

/-- Any `dim 1` prime `W` (no `awake6` needed): 5-cut multiplicity fee (`e^5`). -/
theorem Deep6Q.fee5_plain {R₀ R₁ : Ramp6} {e q0 m m1 n n1 k0 k1 k2 k3 k4 w : ℕ} {W : Ideal Poly6}
    {f0 f1 f2 f3 f4 : Poly6} (hp : W.IsPrime) (he : 0 < e) (hd : d6 W ≤ 1)
    (hh0 : Deep6Q R₀ e q0 m) (hs0 : Strong6Q R₀ e m) (hn0 : n ≤ m) (hb0 : baseOf6 (R₀.floor n : Set Poly6) W)
    (hh1 : Deep6Q R₁ e q0 m1) (hs1 : Strong6Q R₁ e m1) (hn1 : n1 ≤ m1) (hb1 : baseOf6 (R₁.floor n1 : Set Poly6) W)
    (hf0 : f0 ∈ R₀.floor k0) (hf1 : f1 ∈ R₀.floor k1) (hf2 : f2 ∈ R₀.floor k2)
    (hf3 : f3 ∈ R₁.floor k3) (hf4 : f4 ∈ R₀.floor k4)
    (hk0 : k0 ≤ n) (hk1 : k1 ≤ n) (hk2 : k2 ≤ n) (hk3 : k3 ≤ n1) (hk4 : k4 ≤ n)
    (hsum : (n + 1 - k4) + (n1 + 1 - k3) + (n + 1 - k2) + (n + 1 - k1) + (n + 1 - k0) ≤ 425000)
    (hw : 1001 * (e ^ 5) * w ≤ 1000 * ((n + 1 - k0) * (n + 1 - k1) * (n + 1 - k2) * (n1 + 1 - k3) * (n + 1 - k4))) :
    (w : ℕ∞) ≤ localLength (Ideal.ofList [f0, f1, f2, f3, f4]) W hp := by
  have hpL := liftIdeal6_isPrime hp
  obtain ⟨t0, t1, t2, t3, D4, hD4, hpaid⟩ := climb6Q_start_dim1 hpL hd he
  have ha0 : At6 _ R₀ n := At6.push (At6.push (At6.push (At6.push (At6.push (hh0.at_start hpL hn0 hb0) hs0 hn0 (Or.inr ⟨t0, rfl⟩)) hs0 hn0 (Or.inr ⟨t1, rfl⟩)) hs0 hn0 (Or.inr ⟨t2, rfl⟩)) hs0 hn0 (Or.inr ⟨t3, rfl⟩)) hs0 hn0 hD4
  have ha1 : At6 _ R₁ n1 := At6.push (At6.push (At6.push (At6.push (At6.push (hh1.at_start hpL hn1 hb1) hs1 hn1 (Or.inr ⟨t0, rfl⟩)) hs1 hn1 (Or.inr ⟨t1, rfl⟩)) hs1 hn1 (Or.inr ⟨t2, rfl⟩)) hs1 hn1 (Or.inr ⟨t3, rfl⟩)) hs1 hn1 hD4
  rw [pack6_length _ W hp, liftIdeal6_ofList_eq]
  exact Paid6.fee5_1001 hpaid (by positivity) (ha0 hf0 (by omega)) (by omega) (ha0 hf1 (by omega)) (by omega)
    (ha0 hf2 (by omega)) (by omega) (ha1 hf3 (by omega)) (by omega) (ha0 hf4 (by omega)) (by omega) hsum hw

/-- `mark6 M F γ` (`dim 0`): 6-cut multiplicity fee (`q0^2 * e^4`). -/
theorem Deep6Q.fee6_mark {h A_fam : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A_fam M Γ) (γ : K)
    {R₀ R₁ : Ramp6} {e q0 m m1 n n1 k0 k1 k2 k3 k4 k5 w : ℕ} {f0 f1 f2 f3 f4 f5 : Poly6}
    (he : 0 < e) (hq0 : 0 < q0)
    (hh0 : Deep6Q R₀ e q0 m) (hs0 : Strong6Q R₀ e m) (hn0 : n ≤ m)
    (hb0 : baseOf6 (R₀.floor n : Set Poly6) (mark6 M F γ))
    (hh1 : Deep6Q R₁ e q0 m1) (hs1 : Strong6Q R₁ e m1) (hn1 : n1 ≤ m1)
    (hb1 : baseOf6 (R₁.floor n1 : Set Poly6) (mark6 M F γ))
    (hf0 : f0 ∈ R₀.floor k0) (hf1 : f1 ∈ R₀.floor k1) (hf2 : f2 ∈ R₀.floor k2)
    (hf3 : f3 ∈ R₁.floor k3) (hf4 : f4 ∈ R₀.floor k4) (hf5 : f5 ∈ R₀.floor k5)
    (hk0 : k0 ≤ n) (hk1 : k1 ≤ n) (hk2 : k2 ≤ n) (hk3 : k3 ≤ n1) (hk4 : k4 ≤ n) (hk5 : k5 ≤ n)
    (hsum : (n + 1 - k5) + (n + 1 - k4) + (n1 + 1 - k3) + (n + 1 - k2) + (n + 1 - k1) + (n + 1 - k0) ≤ 350000)
    (hw : 1001 * (q0 ^ 2 * e ^ 4) * w ≤ 1000 * ((n + 1 - k0) * (n + 1 - k1) * (n + 1 - k2) * (n1 + 1 - k3) * (n + 1 - k4) * (n + 1 - k5))) :
    (w : ℕ∞) ≤ localLength (Ideal.ofList [f0, f1, f2, f3, f4, f5]) (mark6 M F γ) (mark6_isPrime M F γ) := by
  have hp := mark6_isPrime M F γ
  have hpL := liftIdeal6_isPrime hp
  have hpaid := point_rank6Q M F γ hpL he hq0
  have ha0 : At6 _ R₀ n := At6.push (At6.push (At6.push (At6.push (hh0.at_seeds hq0 hpL hn0 hb0) hs0 hn0 (Or.inr ⟨3, rfl⟩)) hs0 hn0 (Or.inr ⟨2, rfl⟩)) hs0 hn0 (Or.inr ⟨1, rfl⟩)) hs0 hn0 (Or.inr ⟨0, rfl⟩)
  have ha1 : At6 _ R₁ n1 := At6.push (At6.push (At6.push (At6.push (hh1.at_seeds hq0 hpL hn1 hb1) hs1 hn1 (Or.inr ⟨3, rfl⟩)) hs1 hn1 (Or.inr ⟨2, rfl⟩)) hs1 hn1 (Or.inr ⟨1, rfl⟩)) hs1 hn1 (Or.inr ⟨0, rfl⟩)
  rw [pack6_length _ (mark6 M F γ) hp, liftIdeal6_ofList_eq]
  exact Paid6.fee6_1001 hpaid (by positivity) (ha0 hf0 (by omega)) (by omega) (ha0 hf1 (by omega)) (by omega)
    (ha0 hf2 (by omega)) (by omega) (ha1 hf3 (by omega)) (by omega) (ha0 hf4 (by omega)) (by omega)
    (ha0 hf5 (by omega)) (by omega) hsum hw

end Tower6Fees

end
end Koala7065.QuadPoolTower

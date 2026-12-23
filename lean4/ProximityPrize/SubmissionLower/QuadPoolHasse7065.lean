import ProximityPrize.SubmissionLower.QuadPoolField7065
import ProximityPrize.SubmissionLower.ProofRectSection7054
import ProximityPrize.SubmissionLower.ProofRectSelection7054
import ProximityPrize.SubmissionLower.ProofRectEarlier7054
import ProximityPrize.SubmissionLower.ProofRectTriangle7054
import ProximityPrize.SubmissionLower.ProofRectRay7054
import ProximityPrize.SubmissionLower.ProofRectBright7054
import ProximityPrize.SubmissionLower.Solve15Order
import ProximityPrize.SubmissionLower.Port79_24

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

/-!
# Order-3 `Poly6` / `Jets6` Hasse-Rank Tower & `geo6` Cycle Engine (`QuadPoolHasse7065.lean`)

Provides the core Order-3 6-variable multiplicity and intersection machinery:
1. `Jets6` derivations (`pderivX6`, `Op6`, `changeX6`, `basic6`, `allowed6`, `act6`, `dense6_flow`)
   and the unified `Tower6` local-length rank-climbing engine (`axesLayer6`, `seedLayer6`,
   `start6`, `push6`, `Paid6`, `free6`, `climb_basic6`, `climb_final6`, `Paid6.fee4`, `Paid6.fee5`,
   `Paid6.fee6`).
2. `Poly6` geometric cycle engine (`geo6`, `Bound6`, `Bounds6`, `mass6`, `cycleComparison_poly6`,
   `divisor_poly6`, `mass6_bot`, `mass6_point6`, `mass6_locus6_curve`).
-/

namespace Koala7065.QuadPoolHasse

noncomputable section

attribute [local instance] MvPolynomial.weightedGradedAlgebra

open Polynomial MvPolynomial Finset
open K1 (K)
open K1_14 (L)
open K1_13_6 (GeoField)
open K1_13_6_2_4 (sectionIdeal)
open K1_13_7_2_5_4 (saturate le_saturate regular_saturate)
open Koala7000.IsolatedJet22J (BaseField p7000)
open Koala7000.StaticDiff (dX dX_add dX_algebraMap dX_zero dX_mul dX_one dX_sub dX_neg dX_C)
open Koala7000.FloorBeforeFrob (exists_not_mem_finset_proper_subspace)
open Koala7044.Seed (localLength)
open Koala7054.Rect (length_cyclic length_mono length_vertex length_clear integrate
  leap₁ leap₂ leap₃ length_compare triangle triangle_small triangle_bound
  in_saturation mapped_sat ofList_map TestSite off_support fold_pairs fiber_charge)
open Koala6978.Jet4.AlgGeo (cycleLength cycleWeight)
open Koala6979.Solve15 (branches branch_mem wt_eq local_upper cut cut_le here)
open Koala7065.QuadJetBase (Poly5s Poly6 Jets6 pack6 pack6_C pack6_X
  Cap5 Class5 Chamber5 addCap5 addClass5 scaleCap5 scaleClass5 leCap5 leClass5
  zeroClass5 unitClass5 chamber5_unit chamber5_add chamber5_scale
  Support5Cap HasCap5 jetPoint5 specFrob6)
open Koala7065.Bezout5Cap
open Koala7065.QuadColumns (stepWt6 wordWt6 iterateD6 commute6 liftIdeal6 mem_pack6
  mark6 dense6 mix6 z_mix6 v_mix6 dmix6)
open Koala7065.QuadPoolField
open scoped Classical BigOperators Pointwise ENat

abbrev Geo5 := MvPolynomial (Fin 5) GeoField
lemma mix6_add (i j : ℕ) (u v : Jets6) : mix6 i j (u + v) = mix6 i j u + mix6 i j v := by
  induction i with
  | zero =>
    induction j with
    | zero => rfl
    | succ j ih => rw [← v_mix6, ih, map_add, v_mix6, v_mix6]
  | succ i ih => rw [← z_mix6, ih, map_add, z_mix6, z_mix6]

local instance : Field BaseField := inferInstance
local instance : CommRing Poly5s := inferInstance
local instance : CommRing Poly6 := inferInstance
local instance : CommRing Jets6 := inferInstance
local instance : Infinite BaseField :=
  Infinite.of_injective _ (IsFractionRing.injective (Polynomial L) BaseField)

/-! ### Section 1: `Jets6` Derivations & `Tower6` Local-Length Engine -/

abbrev lifted6 (z : Poly5s) (x : Fin 5 → BaseField) : Fin 6 → BaseField :=
  Fin.lastCases (MvPolynomial.eval x z) (fun i => x i)

theorem packed_evaluation6 (z : Poly5s) (x : Fin 5 → BaseField) (p : Poly6) :
    MvPolynomial.eval (lifted6 z x) (pack6 BaseField p) =
      MvPolynomial.eval x (Polynomial.eval z p) := by
  have hc (g : Poly5s) :
      MvPolynomial.eval (lifted6 z x) (pack6 BaseField (Polynomial.C g)) = MvPolynomial.eval x g := by
    rw [pack6_C, MvPolynomial.eval_rename]
    have h : lifted6 z x ∘ Fin.castSucc = x := by ext i; simp [lifted6]
    rw [h]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.eval_add, map_add]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, hc, pack6_X,
      MvPolynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, map_mul, map_pow]
    have h5 : lifted6 z x (5 : Fin 6) = MvPolynomial.eval x z := by
      change lifted6 z x (Fin.last 5) = _
      rw [lifted6, Fin.lastCases_last]
    rw [h5]
lemma in_locus6_pointKer5 (q : Jets6) (z : Poly5s) (x : Fin 5 → BaseField) :
    q ∈ liftIdeal6 (locus6 z (pointKer5 x)) ↔ MvPolynomial.eval (lifted6 z x) q = 0 := by
  obtain ⟨f, rfl⟩ := (pack6 BaseField).surjective q
  rw [mem_pack6, mem_locus6, pointKer5, RingHom.mem_ker, packed_evaluation6]
  rfl
lemma in_mark6 {h A_fam : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A_fam M Γ) (γ : K) (q : Jets6) :
    q ∈ liftIdeal6 (mark6 M F γ) ↔ MvPolynomial.eval (lifted6 parameter5 (jetPoint5 M F γ)) q = 0 := by
  rw [mark6_eq_locus6, in_locus6_pointKer5]
def pderivX6 (f : Jets6) : Jets6 :=
  ∑ m ∈ f.support, MvPolynomial.monomial m (dX (f.coeff m))
lemma coeff_pderivX6 (f : Jets6) (m : Exponent6) :
    (pderivX6 f).coeff m = dX (f.coeff m) := by
  unfold pderivX6
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases hm : m ∈ f.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hbm; simp [hbm]
    · intro h; exact (h hm).elim
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.mp hm, dX_zero]
    · intro b hb; simp [show b ≠ m from fun h => hm (h ▸ hb)]
lemma support_pderivX6_subset (f : Jets6) : (pderivX6 f).support ⊆ f.support := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, coeff_pderivX6] at hm
  rw [MvPolynomial.mem_support_iff]
  intro h0; exact hm (by rw [h0, dX_zero])
lemma pderivX6_zero : pderivX6 0 = 0 := by ext m; simp [coeff_pderivX6, dX_zero]
lemma pderivX6_C (c : BaseField) : pderivX6 (MvPolynomial.C c) = MvPolynomial.C (dX c) := by
  ext m; rw [coeff_pderivX6, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
  split_ifs <;> simp [dX_zero]
lemma pderivX6_X (i : Fin 6) : pderivX6 (MvPolynomial.X i) = 0 := by
  ext m; rw [coeff_pderivX6, MvPolynomial.coeff_X, AddMonoidAlgebra.coeff_zero]
  split_ifs <;> simp [dX_one, dX_zero]
lemma pderivX6_add (f g : Jets6) : pderivX6 (f + g) = pderivX6 f + pderivX6 g := by
  ext m; simp [coeff_pderivX6, dX_add]
lemma pderivX6_mul (f g : Jets6) : pderivX6 (f * g) = pderivX6 f * g + f * pderivX6 g := by
  ext m
  rw [coeff_pderivX6]
  change dX ((f * g).coeff m) = (pderivX6 f * g).coeff m + (f * pderivX6 g).coeff m
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  have hdSum : ∀ (s : Finset (Exponent6 × Exponent6)) (h : Exponent6 × Exponent6 → BaseField),
      dX (∑ x ∈ s, h x) = ∑ x ∈ s, dX (h x) := by
    intro s h
    induction s using Finset.induction_on with
    | empty => simp [dX_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, dX_add, ih, Finset.sum_insert ha]
  rw [hdSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [dX_mul, coeff_pderivX6, coeff_pderivX6]
lemma dX_eval6 (x : Fin 6 → BaseField) (f : Jets6) :
    dX (MvPolynomial.eval x f) =
      MvPolynomial.eval x (pderivX6 f) +
        ∑ i : Fin 6, MvPolynomial.eval x (MvPolynomial.pderiv i f) * dX (x i) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [pderivX6_C]
  | add p q hp hq =>
    rw [map_add, dX_add, hp, hq, pderivX6_add, map_add]
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    ring
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.eval_X, dX_mul, hp, pderivX6_mul, pderivX6_X, mul_zero, add_zero,
      map_mul, MvPolynomial.eval_X]
    have hpi : ∑ j : Fin 6, MvPolynomial.eval x (MvPolynomial.pderiv j (p * MvPolynomial.X i)) * dX (x j) =
        MvPolynomial.eval x p * dX (x i) +
        (∑ j : Fin 6, MvPolynomial.eval x (MvPolynomial.pderiv j p) * dX (x j)) * x i := by
      rw [Finset.sum_mul]
      have hsplit : ∀ j : Fin 6,
          MvPolynomial.eval x (MvPolynomial.pderiv j (p * MvPolynomial.X i)) * dX (x j) =
          MvPolynomial.eval x p * MvPolynomial.eval x (MvPolynomial.pderiv j (MvPolynomial.X i)) * dX (x j) +
            MvPolynomial.eval x (MvPolynomial.pderiv j p) * dX (x j) * x i := fun j => by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, MvPolynomial.eval_X]; ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp [MvPolynomial.pderiv_X]
      · intro j _ hji
        rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hji), map_zero, mul_zero, zero_mul]
      · simp
    rw [hpi]; ring

abbrev Op6 := Derivation ℤ Jets6 Jets6
def derive6 (D : Jets6 →+ Jets6) (hd : ∀ f g, D (f * g) = f * D g + g * D f) : Op6 where
  toFun := D
  map_add' := D.map_add
  map_smul' := by
    intro r f
    simpa only [RingHom.id_apply, Algebra.smul_def, eq_intCast (algebraMap ℤ Jets6), zsmul_eq_mul] using
      D.map_zsmul r f
  leibniz' := hd
  map_one_eq_zero' := by simpa using (hd 1 1).symm
def changeX6 : Op6 :=
  derive6 ⟨⟨pderivX6, pderivX6_zero⟩, pderivX6_add⟩ fun f g => by
    change pderivX6 (f * g) = f * pderivX6 g + g * pderivX6 f
    rw [pderivX6_mul, add_comm, mul_comm g]
lemma changeX6_apply (f : Jets6) : changeX6 f = pderivX6 f := rfl
lemma commuteX6 (t : Fin 6) : Function.Commute (MvPolynomial.pderiv t : Jets6 → Jets6) (changeX6 : Jets6 → Jets6) := by
  intro f
  induction f using MvPolynomial.induction_on with
  | C c => simp only [changeX6_apply, pderivX6_C, MvPolynomial.pderiv_C, pderivX6_zero]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | mul_X f i hf =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add]
    rw [hf, changeX6_apply (MvPolynomial.X i), pderivX6_X, MvPolynomial.pderiv_X]
    by_cases h : i = t <;> simp [h]
    exact add_comm _ _
def good6 (D : Op6) : Prop := ∀ t : Fin 6, Function.Commute (MvPolynomial.pderiv t : Jets6 → Jets6) (D : Jets6 → Jets6)
def basic6 (t : Fin 6) : Op6 :=
  derive6 (MvPolynomial.pderiv t : Derivation BaseField Jets6 Jets6).toLinearMap.toAddMonoidHom
    fun f g => (MvPolynomial.pderiv t).leibniz f g
lemma basic6_apply (t : Fin 6) (f : Jets6) : basic6 t f = MvPolynomial.pderiv t f := rfl
lemma basic6_good6 (t : Fin 6) : good6 (basic6 t) := fun i => commute6 i t
def allowed6 (D : Op6) : Prop := D = changeX6 ∨ ∃ i : Fin 6, D = basic6 i
lemma allowed6_good6 {D : Op6} (ha : allowed6 D) : good6 D := by
  rcases ha with rfl | ⟨i, rfl⟩
  · exact commuteX6
  · exact basic6_good6 i
def time6 : Jets6 := MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X)
lemma basic6_X (i j : Fin 6) : basic6 i (MvPolynomial.X j) = if i = j then 1 else 0 := by
  by_cases h : i = j <;> simp [basic6_apply, MvPolynomial.pderiv_X, h, Ne.symm]
lemma basic6_time6 (i : Fin 6) : basic6 i time6 = 0 := by simp [time6, basic6_apply]
lemma changeX6_time6 : changeX6 time6 = 1 := by
  rw [time6, changeX6_apply, pderivX6_C, dX_algebraMap, Polynomial.derivative_X, map_one, map_one]
lemma kills6 (D : Op6) (hd : allowed6 D) (v : L) : D (algebraMap L Jets6 v) = 0 := by
  have hv : algebraMap L Jets6 v = MvPolynomial.C (algebraMap (Polynomial L) BaseField (Polynomial.C v)) := by
    rw [IsScalarTower.algebraMap_apply L BaseField, IsScalarTower.algebraMap_apply L (Polynomial L) BaseField]
    rfl
  rw [hv]
  rcases hd with rfl | ⟨i, rfl⟩
  · rw [changeX6_apply, pderivX6_C, dX_C, map_zero]
  · rw [basic6_apply, MvPolynomial.pderiv_C]
def act6 (D : Op6) (f : Poly6) : Poly6 := (pack6 BaseField).symm (D (pack6 BaseField f))
lemma packed_act6 (D : Op6) (f : Poly6) : pack6 BaseField (act6 D f) = D (pack6 BaseField f) :=
  (pack6 BaseField).apply_symm_apply _
lemma act6_repeat (D : Op6) (l : ℕ) (f : Poly6) :
    pack6 BaseField ((act6 D)^[l] f) = D^[l] (pack6 BaseField f) := by
  induction l with
  | zero => rfl
  | succ l ih => rw [Function.iterate_succ_apply', packed_act6, ih, Function.iterate_succ_apply']
lemma act6_size6 {f : Poly6} {C : Cap5} {A₀ A₁ : ℕ} (hf : Size6 f (C, A₀) A₁)
    {D : Op6} (hd : allowed6 D) : Size6 (act6 D f) (C, A₀) A₁ := by
  rcases hd with rfl | ⟨i, rfl⟩
  · refine size6_of_pack6_bounds fun m hm => ?_
    rw [packed_act6, changeX6_apply] at hm
    exact pack6_support_bounds hf (support_pderivX6_subset _ hm)
  · exact pderiv_size6 hf i
lemma mark6_move {h A_fam : ℕ} {u del} {M : P1.ModelAt h u del} {Γ : Finset K}
    {F : P1.FamilyAt A_fam M Γ} {D : Op6} (hd : allowed6 D) {γ : K} {q : Jets6}
    (h₀ : q ∈ liftIdeal6 (mark6 M F γ))
    (hp : ∀ i : Fin 6, MvPolynomial.pderiv i q ∈ liftIdeal6 (mark6 M F γ)) :
    D q ∈ liftIdeal6 (mark6 M F γ) := by
  rcases hd with rfl | ⟨i, rfl⟩
  · rw [in_mark6] at h₀ ⊢
    simp only [in_mark6] at hp
    have ht := dX_eval6 (lifted6 parameter5 (jetPoint5 M F γ)) q
    simp only [h₀, dX_zero, hp, zero_mul, Finset.sum_const_zero, add_zero] at ht
    exact ht.symm
  · exact hp i
lemma word6_commutes {D : Op6} (hd : allowed6 D) (w : List (Fin 6)) (f : Jets6) :
    iterateD6 w (D f) = D (iterateD6 w f) := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [iterateD6, iterateD6, ih]; exact allowed6_good6 hd i _
lemma stepWt6_le {e : ℕ} (he : 0 < e) (t : Fin 6) : stepWt6 e t ≤ e := by
  fin_cases t <;> simp [stepWt6] <;> omega
lemma dense6_flow {h A_fam : ℕ} {u del} {M : P1.ModelAt h u del} {Γ : Finset K}
    {F : P1.FamilyAt A_fam M Γ} {A : Finset K} {C : Cap5} {A₀ A₁ e m n : ℕ}
    {f : Poly6} {D : Op6} (hd : allowed6 D) (he : 0 < e)
    (hf : f ∈ dense6 M F A (C, A₀) A₁ e m) (hn : n + e ≤ m) :
    act6 D f ∈ dense6 M F A (C, A₀) A₁ e n := by
  refine ⟨act6_size6 hf.1 hd, fun γ hγ w hw => ?_⟩
  rw [packed_act6, word6_commutes hd]
  refine mark6_move hd (hf.2 γ hγ w (by omega)) fun t => ?_
  have hs := stepWt6_le he t
  exact hf.2 γ hγ (t :: w) (by simp only [wordWt6, List.map_cons, List.sum_cons]; unfold wordWt6 at hw; omega)

section DerivationIter6

variable (D : Op6) {P : Ideal Jets6}
lemma absIterAdd6 (n : ℕ) (u v : Jets6) : (D^[n]) (u + v) = (D^[n]) u + (D^[n]) v := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_add, Function.iterate_succ_apply', Function.iterate_succ_apply']
lemma absFirst6 (n : ℕ) {u : Jets6} (hu : ∀ k < n, (D^[k]) u ∈ P) (v : Jets6) :
    (D^[n]) (u * v) - (D^[n]) u * v ∈ P := by
  induction n generalizing u v with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, D.leibniz,
      smul_eq_mul, smul_eq_mul, mul_comm v, absIterAdd6, add_sub_assoc]
    have h1 := ih (fun k hk => hu k (by omega)) (D v)
    have h2 := ih (u := D u) (fun k hk => by rw [← Function.iterate_succ_apply]; exact hu _ (by omega)) v
    exact P.add_mem ((P.sub_mem_iff_left (P.mul_mem_right _ (hu _ (by omega)))).mp h1) h2
lemma absTerm6 (n : ℕ) {u v : Jets6} (hu : ∀ k < n, (D^[k]) u ∈ P) (hv : v ∈ P) :
    (D^[n + 1]) (u * v) - ((n : Jets6) + 1) * (D^[n]) u * D v ∈ P := by
  induction n generalizing u with
  | zero =>
    simp only [Function.iterate_one, Function.iterate_zero_apply, D.leibniz, smul_eq_mul,
      Nat.cast_zero, zero_add, one_mul, add_sub_cancel_left]
    exact P.mul_mem_right _ hv
  | succ n ih =>
    rw [Function.iterate_succ_apply _ (n + 1), D.leibniz, smul_eq_mul, smul_eq_mul, mul_comm v,
      absIterAdd6, Nat.cast_succ]
    have h1 := absFirst6 D (n + 1) hu (D v)
    have h2 := ih (u := D u) (fun k hk => by rw [← Function.iterate_succ_apply]; exact hu _ (by omega))
    rw [← Function.iterate_succ_apply] at h2
    convert P.add_mem h1 h2 using 1
    ring

end DerivationIter6

/-! #### `Axes6` Staircase Lower Bound & `axesLayer6` -/
lemma fixed_factor6 {t : Fin 6} {q : Jets6} (h : MvPolynomial.pderiv t q = 0) (k : ℕ) (f : Jets6) :
    (MvPolynomial.pderiv t : Jets6 → Jets6)^[k] (f * q) =
      ((MvPolynomial.pderiv t : Jets6 → Jets6)^[k] f) * q := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, MvPolynomial.pderiv_mul, h,
      mul_zero, add_zero, ih]
lemma mix6_mul_fixed {q : Jets6} (hz : MvPolynomial.pderiv (4 : Fin 6) q = 0)
    (hv : MvPolynomial.pderiv (5 : Fin 6) q = 0) (i j : ℕ) (f : Jets6) :
    mix6 i j (f * q) = mix6 i j f * q := by
  rw [mix6, fixed_factor6 hz, fixed_factor6 hv, mix6]
lemma leibniz_mix6 {W : Ideal Jets6} {i j : ℕ} {f a : Jets6}
    (h : ∀ k l t s : ℕ, k + t = i → l + s = j → mix6 k l f ∈ W ∨ mix6 t s a ∈ W) :
    mix6 i j (f * a) ∈ W := by
  induction i generalizing f a with
  | zero =>
    induction j generalizing f a with
    | zero =>
      rcases h 0 0 0 0 rfl rfl with hf | ha
      · exact W.mul_mem_right _ hf
      · exact W.mul_mem_left _ ha
    | succ j ih =>
      rw [← v_mix6, dmix6, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        mul_comm a (MvPolynomial.pderiv 5 f), mix6_add]
      refine W.add_mem (ih ?_) (ih ?_)
      · intro k l t s e1 e2; rw [← dmix6, v_mix6]; exact h k l t (s + 1) e1 (by omega)
      · intro k l t s e1 e2; rw [← dmix6, v_mix6]; exact h k (l + 1) t s e1 (by omega)
  | succ i ih =>
    rw [← z_mix6, dmix6, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      mul_comm a (MvPolynomial.pderiv 4 f), mix6_add]
    refine W.add_mem (ih ?_) (ih ?_)
    · intro k l t s e1 e2; rw [← dmix6, z_mix6]; exact h k l (t + 1) s (by omega) e2
    · intro k l t s e1 e2; rw [← dmix6, z_mix6]; exact h (k + 1) l t s (by omega) e2
lemma mix6_mul_leading {W : Ideal Jets6} {i j : ℕ} {f g : Jets6}
    (hf : ∀ k l : ℕ, k ≤ i → l ≤ j → k + l < i + j → mix6 k l f ∈ W) :
    mix6 i j (f * g) - mix6 i j f * g ∈ W := by
  induction i generalizing f g with
  | zero =>
    induction j generalizing f g with
    | zero => simp [mix6]
    | succ j ih =>
      rw [← v_mix6, dmix6, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        mul_comm g (MvPolynomial.pderiv 5 f), mix6_add]
      have h1 : mix6 0 j (f * MvPolynomial.pderiv 5 g) ∈ W :=
        leibniz_mix6 fun k l t s e1 e2 => Or.inl (hf k l (by omega) (by omega) (by omega))
      have h2 := ih (f := MvPolynomial.pderiv 5 f) (g := g) fun k l hk hl hlt => by
        have hk0 : k = 0 := by omega
        subst hk0; rw [← dmix6, v_mix6]; exact hf 0 (l + 1) le_rfl (by omega) (by omega)
      rw [← dmix6, v_mix6] at h2
      have heq : mix6 0 j (f * MvPolynomial.pderiv 5 g) + mix6 0 j (MvPolynomial.pderiv 5 f * g) -
          mix6 0 (j + 1) f * g =
          mix6 0 j (f * MvPolynomial.pderiv 5 g) + (mix6 0 j (MvPolynomial.pderiv 5 f * g) -
          mix6 0 (j + 1) f * g) := by ring
      rw [heq]; exact W.add_mem h1 h2
  | succ i ih =>
    rw [← z_mix6, dmix6, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      mul_comm g (MvPolynomial.pderiv 4 f), mix6_add]
    have h1 : mix6 i j (f * MvPolynomial.pderiv 4 g) ∈ W :=
      leibniz_mix6 fun k l t s e1 e2 => Or.inl (hf k l (by omega) (by omega) (by omega))
    have h2 := ih (f := MvPolynomial.pderiv 4 f) (g := g) fun k l hk hl hlt => by
      rw [← dmix6, z_mix6]; exact hf (k + 1) l (by omega) hl (by omega)
    rw [← dmix6, z_mix6] at h2
    have heq : mix6 i j (f * MvPolynomial.pderiv 4 g) + mix6 i j (MvPolynomial.pderiv 4 f * g) -
        mix6 (i + 1) j f * g =
        mix6 i j (f * MvPolynomial.pderiv 4 g) + (mix6 i j (MvPolynomial.pderiv 4 f * g) -
        mix6 (i + 1) j f * g) := by ring
    rw [heq]; exact W.add_mem h1 h2
private def Test6 (W : Ideal Jets6) (x y : Jets6) (i j : ℕ) (E : Jets6 → Jets6) : Prop :=
  ∀ (s : Jets6) (a b : ℕ), i + j ≤ a + b →
    (E (s * x ^ a * y ^ b) ∈ W ↔ i ≠ a ∨ j ≠ b ∨ s ∈ W)
private lemma Test6.flip {W : Ideal Jets6} {x y : Jets6} {i j : ℕ} {E : Jets6 → Jets6}
    (h : Test6 W x y i j E) : Test6 W y x j i E := by
  intro s a b hab
  rw [mul_right_comm s, h s b a (by omega)]
  tauto
private lemma Test6.step {W : Ideal Jets6} {x y : Jets6} {i j : ℕ} {E : Jets6 → Jets6}
    (h : Test6 W x y i j E) (hw : W.IsPrime)
    (ha : ∀ u v, E (u + v) = E u + E v) (D : Derivation BaseField Jets6 Jets6)
    (hx : x ∈ W) (dx : D x ∉ W) (dy : D y ∈ W) (hi : i + 1 < p7000) :
    Test6 W x y (i + 1) j (fun f => E (D f)) := by
  have := hw
  intro s a b hab
  change E (D _) ∈ W ↔ _
  have hm : E ((s * x ^ a) * D (y ^ b)) ∈ W := by
    cases b with
    | zero =>
      have hz : D (y ^ 0) = 0 := by rw [pow_zero, D.map_one_eq_zero]
      rw [hz, mul_zero]
      simpa only [zero_mul] using (h 0 a 0 (by omega)).mpr (Or.inr (Or.inr W.zero_mem))
    | succ b =>
      have he : s * x ^ a * D (y ^ (b + 1)) = (s * ((b + 1 : ℕ) : Jets6) * D y) * x ^ a * y ^ b := by
        rw [D.leibniz_pow]; simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]; ring
      rw [he, h _ _ _ (by omega)]
      exact Or.inr (Or.inr (W.mul_mem_left _ dy))
  rw [D.leibniz, smul_eq_mul, smul_eq_mul, ha, W.add_mem_iff_right hm, mul_comm (y ^ b)]
  cases a with
  | zero =>
    have hn : j ≠ b := by omega
    rw [pow_zero, mul_one]
    have h0 := h (D s) 0 b (by omega)
    rw [pow_zero, mul_one] at h0
    rw [h0]
    simp [hn]
  | succ a =>
    let u := s * ((a + 1 : ℕ) : Jets6) * D x + x * D s
    have eq : D (s * x ^ (a + 1)) = u * x ^ a := by
      rw [D.leibniz, D.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, pow_succ x a, u]; ring
    rw [eq, h _ _ _ (by omega)]
    by_cases he : i = a
    · subst a
      have hu : u ∈ W ↔ s ∈ W := by
        dsimp only [u]
        rw [W.add_mem_iff_left (W.mul_mem_right _ hx)]
        constructor
        · intro hmem
          exact (hw.mem_or_mem ((hw.mem_or_mem hmem).resolve_right dx)).resolve_right
            (small_cast6 W (Nat.succ_pos i) hi)
        · exact fun hmem => W.mul_mem_right _ (W.mul_mem_right _ hmem)
      rw [hu]; simp
    · simp [he]

private theorem axes6_test {W : Ideal Jets6} {x y : Jets6} (h : Axes6 W x y)
    {i j : ℕ} (hi : i < p7000) (hj : j < p7000) : Test6 W x y i j (mix6 i j) := by
  induction i with
  | zero =>
    induction j with
    | zero =>
      intro s a b _
      change s * x ^ a * y ^ b ∈ W ↔ _
      cases a with
      | succ a =>
        exact iff_of_true (W.mul_mem_right _ (W.mul_mem_left _ (W.pow_mem_of_mem h.xmem _ (Nat.succ_pos a))))
          (Or.inl (by omega))
      | zero =>
        cases b with
        | succ b =>
          exact iff_of_true (W.mul_mem_left _ (W.pow_mem_of_mem h.ymem _ (Nat.succ_pos b)))
            (Or.inr (Or.inl (by omega)))
        | zero => simp
    | succ j ih =>
      have he := ((ih (by omega)).flip.step h.prime (mix6_add _ _) (MvPolynomial.pderiv 5)
        h.ymem h.vy h.vx hj).flip
      have eq : mix6 0 (j + 1) = fun f => mix6 0 j (MvPolynomial.pderiv 5 f) := by
        funext f; rw [← v_mix6, dmix6]
      rw [eq]; exact he
  | succ i ih =>
    have eq : mix6 (i + 1) j = fun f => mix6 i j (MvPolynomial.pderiv 4 f) := by
      funext f; rw [← z_mix6, dmix6]
    rw [eq]
    exact (ih (by omega)).step h.prime (mix6_add _ _) (MvPolynomial.pderiv 4) h.xmem h.zx h.zy hi
def filtered6 (W : Ideal Jets6) (S : Finset (ℕ × ℕ)) : Ideal Jets6 where
  carrier := {f | ∀ u ∈ S, ∀ s, mix6 u.1 u.2 (s * f) ∈ W}
  add_mem' := fun hf hg u hu s => by rw [mul_add, mix6_add]; exact W.add_mem (hf u hu s) (hg u hu s)
  zero_mem' := fun u _ s => by
    rw [mul_zero, mix6, Function.iterate_fixed (map_zero (MvPolynomial.pderiv (4 : Fin 6) : Derivation BaseField Jets6 Jets6)),
      Function.iterate_fixed (map_zero (MvPolynomial.pderiv (5 : Fin 6) : Derivation BaseField Jets6 Jets6))]
    exact W.zero_mem
  smul_mem' := fun c f hf u hu s => by rw [smul_eq_mul, ← mul_assoc]; exact hf u hu _
lemma axes6_lower_bound {W : Ideal Jets6} {x y : Jets6} (h : Axes6 W x y) (S : Finset (ℕ × ℕ))
    (hs : ∀ u ∈ S, u.1 < p7000 ∧ u.2 < p7000) :
    (S.card : ℕ∞) ≤ localLength (filtered6 W S) W h.prime := by
  have := h.prime
  let R := Localization.AtPrime W
  let ι := algebraMap Jets6 R
  unfold localLength
  rw [Module.length_quotient]
  change (S.card : ℕ∞) ≤ Order.coheight ((filtered6 W S).map ι)
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he | hne
    · simp [he]
    obtain ⟨u, hu, hmax⟩ := S.exists_max_image (fun u => u.1 + u.2) hne
    have hlt : (filtered6 W S).map ι < (filtered6 W (S.erase u)).map ι := by
      refine lt_iff_le_not_ge.mpr ⟨Ideal.map_mono fun f hf v hv => hf v (mem_of_mem_erase hv), ?_⟩
      intro hle
      let q := x ^ u.1 * y ^ u.2
      have hq : q ∈ filtered6 W (S.erase u) := by
        intro v hv s
        obtain ⟨hvu, hvs⟩ := mem_erase.mp hv
        rw [show q = x ^ u.1 * y ^ u.2 from rfl, ← mul_assoc,
          axes6_test h (hs v hvs).1 (hs v hvs).2 _ _ _ (hmax v hvs)]
        exact or_iff_not_imp_left.mpr fun e => Or.inl fun e' => hvu (Prod.ext (not_not.mp e) e')
      obtain ⟨s, hsw, hprod⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
        W.primeCompl R (filtered6 W S) q).mp (hle (Ideal.mem_map_of_mem ι hq))
      have hm := hprod u hu 1
      rw [one_mul, show q = x ^ u.1 * y ^ u.2 from rfl, ← mul_assoc,
        axes6_test h (hs u hu).1 (hs u hu).2 s u.1 u.2 le_rfl] at hm
      simp only [ne_eq, not_true_eq_false, false_or] at hm
      exact hsw hm
    have hsub := ih (S.erase u) (erase_ssubset hu) fun v hv => hs v (mem_of_mem_erase hv)
    have hcard : S.card = (S.erase u).card + 1 := by
      rw [card_erase_of_mem hu]; have := card_pos.mpr hne; omega
    rw [hcard, Nat.cast_add, Nat.cast_one]
    exact (add_le_add_left hsub 1).trans (Order.coheight_add_one_le hlt)

/-! #### `Layer6` and `Paid6` -/

structure Layer6 (W : Ideal Jets6) where
  part : ℕ → Ideal Jets6
  zero : part 0 = ⊤
  down : ∀ {n m}, m ≤ n → part n ≤ part m
  mul : ∀ {n m f g}, f ∈ part n → g ∈ part m → f * g ∈ part (n + m)
  sat : ∀ {n f g}, f * g ∈ part n → g ∉ W → f ∈ part n
def start6 {W : Ideal Jets6} (hp : W.IsPrime) : Layer6 W where
  part n := if n = 0 then ⊤ else W
  zero := by simp
  down := fun {_ _} h => by split_ifs <;> first | exact le_rfl | exact le_top | omega
  mul := fun {n m f g} hf hg => by
    by_cases h : n = 0
    · subst n; rw [zero_add]; exact Ideal.mul_mem_left _ _ hg
    · rw [ite_eq_right h] at hf
      rw [ite_eq_right (show n + m ≠ 0 by omega)]
      exact W.mul_mem_right _ hf
  sat := fun {n f g} hfg hg => by
    split_ifs at hfg ⊢
    · exact Submodule.mem_top
    · exact (hp.mem_or_mem hfg).resolve_right hg
def tri6 (n : ℕ) : Finset (ℕ × ℕ) := if n = 0 then ∅ else triangle 1 1 n
lemma mem_tri6 {n : ℕ} {u : ℕ × ℕ} : u ∈ tri6 n ↔ u.1 + u.2 < n := by
  unfold tri6
  split_ifs with hn
  · subst hn; simp
  · rw [triangle_small (by decide) (by decide) (Nat.pos_of_ne_zero hn)]; simp
lemma tri6_bound (n : ℕ) : n ^ 2 ≤ 2 * (tri6 n).card := by
  unfold tri6
  split_ifs with hn
  · subst hn; simp
  · simpa using triangle_bound (a := 1) (b := 1) (by decide) (by decide) n
lemma mem_filtered6_tri6_iff {W : Ideal Jets6} {n : ℕ} {f : Jets6} :
    f ∈ filtered6 W (tri6 n) ↔ ∀ i j, i + j < n → mix6 i j f ∈ W := by
  constructor
  · intro hf i j hij
    simpa only [one_mul] using hf (i, j) (mem_tri6.mpr hij) 1
  · intro hf u hu s
    have hlt := mem_tri6.mp hu
    exact leibniz_mix6 fun k l t s' hk hl => Or.inr (hf t s' (by omega))
def axesLayer6 {W : Ideal Jets6} (hp : W.IsPrime) : Layer6 W where
  part n := filtered6 W (tri6 n)
  zero := top_unique fun _ _ => mem_filtered6_tri6_iff.mpr fun _ _ h => (Nat.not_lt_zero _ h).elim
  down := fun h _ hf => mem_filtered6_tri6_iff.mpr fun i j hij =>
    mem_filtered6_tri6_iff.mp hf i j (hij.trans_le h)
  mul := fun {n m f g} hf hg => mem_filtered6_tri6_iff.mpr fun i j hij =>
    leibniz_mix6 fun k l t s hk hl => by
      by_cases h1 : k + l < n
      · exact Or.inl (mem_filtered6_tri6_iff.mp hf k l h1)
      · exact Or.inr (mem_filtered6_tri6_iff.mp hg t s (by omega))
  sat := fun {n f g} hfg hg => mem_filtered6_tri6_iff.mpr fun i j hij => by
    suffices h : ∀ d : ℕ, ∀ i j : ℕ, i + j = d → d < n → mix6 i j f ∈ W from h (i + j) i j rfl hij
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i j heq hd
      have hlead := mix6_mul_leading (W := W) (i := i) (j := j) (f := f) (g := g)
        fun k l _ _ hlt => ih (k + l) (by omega) k l rfl (by omega)
      have hprod : mix6 i j (f * g) ∈ W := mem_filtered6_tri6_iff.mp hfg i j (by omega)
      exact (hp.mem_or_mem ((W.sub_mem_iff_right hprod).mp hlead)).resolve_right hg
def stage6 {W : Ideal Jets6} (I : Layer6 W) (D : Op6) (c n : ℕ) (f : Jets6) : Prop :=
  ∀ i : ℕ, D^[i] f ∈ I.part (n - c * i)
lemma stage6_mono {W : Ideal Jets6} {I : Layer6 W} {D : Op6} {c n m : ℕ} {f : Jets6}
    (hf : stage6 I D c n f) (hm : m ≤ n) : stage6 I D c m f :=
  fun i => I.down (Nat.sub_le_sub_right hm _) (hf i)
lemma stage6_basic {W : Ideal Jets6} (I : Layer6 W) (D : Op6) (c : ℕ) (f : Jets6) :
    stage6 I D c 0 f := fun i => by rw [Nat.zero_sub, I.zero]; exact Submodule.mem_top
lemma stage6_down {W : Ideal Jets6} {I : Layer6 W} {D : Op6} {c n : ℕ} {f : Jets6}
    (h : stage6 I D c n f) : stage6 I D c (n - c) (D f) := fun u => by
  have h' := h (u + 1)
  rw [Function.iterate_succ_apply, Nat.mul_succ, add_comm (c * u), ← Nat.sub_sub] at h'
  exact h'
lemma stage6_mul {W : Ideal Jets6} {I : Layer6 W} {D : Op6} {c n m : ℕ} {f q : Jets6}
    (hf : stage6 I D c n f) (hq : stage6 I D c m q) : stage6 I D c (n + m) (f * q) := by
  intro i
  induction i generalizing n m f q with
  | zero => simpa only [Function.iterate_zero_apply, mul_zero, Nat.sub_zero] using I.mul (hf 0) (hq 0)
  | succ i ih =>
    rw [Function.iterate_succ_apply, Derivation.leibniz, smul_eq_mul, smul_eq_mul, absIterAdd6 D, Nat.mul_succ]
    exact Ideal.add_mem _ (I.down (by omega) (ih hf (stage6_down hq)))
      (I.down (by omega) (ih hq (stage6_down hf)))
def push6 {W : Ideal Jets6} (I : Layer6 W) (D : Op6) (c : ℕ) : Layer6 W where
  part n :=
    { carrier := {f | stage6 I D c n f}
      zero_mem' := fun i => by rw [Function.iterate_fixed (map_zero D)]; exact Ideal.zero_mem _
      add_mem' := fun hf hg i => by rw [absIterAdd6 D]; exact Ideal.add_mem _ (hf i) (hg i)
      smul_mem' := fun q f hf => by
        rw [smul_eq_mul]
        exact stage6_mono (stage6_mul (stage6_basic I D c q) (show stage6 I D c n f from hf)) (by omega) }
  zero := top_unique fun f _ => stage6_basic I D c f
  down := fun h _ hf => stage6_mono hf h
  mul := fun hf hg => stage6_mul hf hg
  sat := fun {n f g} hfg hg i => by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      have he : ∀ j < i, D^[j] f ∈ I.part (n - c * i) :=
        fun j hj => I.down (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hj.le) n) (ih j hj)
      have h1 := absFirst6 D i he g
      exact I.sat (((I.part (n - c * i)).sub_mem_iff_right (hfg i)).mp h1) hg
lemma push6_iff {W : Ideal Jets6} {I : Layer6 W} {D : Op6} {c n : ℕ} {f : Jets6} :
    f ∈ (push6 I D c).part n ↔ stage6 I D c n f := Iff.rfl
lemma cancel6 {W : Ideal Jets6} {I : Layer6 W} {D : Op6} {c n : ℕ} {f q : Jets6}
    (hp : W.IsPrime) (hc : 0 < c) (hn : n ≤ p7000)
    (hq : ∀ k, q ∈ I.part k) (hd : D q ∉ W)
    (hf : f * q ∈ (push6 I D c).part n) : f ∈ (push6 I D c).part (n - c) := by
  have := hp
  apply push6_iff.mpr
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases he : n - c - c * i = 0
    · rw [he, I.zero]; exact Submodule.mem_top
    have hl : ∀ j < i, D^[j] f ∈ I.part (n - c - c * i) :=
      fun j hj => I.down (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hj.le) (n - c)) (ih j hj)
    have hm := absTerm6 D i hl (hq _)
    have h := push6_iff.mp hf (i + 1)
    rw [Nat.mul_succ, add_comm (c * i), ← Nat.sub_sub] at h
    have hv := I.sat (((I.part (n - c - c * i)).sub_mem_iff_right h).mp hm) hd
    rw [mul_comm ((i : Jets6) + 1)] at hv
    have hi : i + 1 < p7000 := by
      have : i + 1 ≤ c * (i + 1) := Nat.le_mul_of_pos_left _ hc
      rw [Nat.mul_succ] at this; omega
    rw [← Nat.cast_succ] at hv
    exact I.sat hv (small_cast6 W (Nat.succ_pos i) hi)
lemma step6 {W : Ideal Jets6} {I : Layer6 W} {D : Op6} {c n : ℕ} {q : Jets6}
    (hp : W.IsPrime) (hc : 0 < c) (hn : n ≤ p7000)
    (hq : ∀ k, q ∈ I.part k) (hd : D q ∉ W) :
    localLength ((push6 I D c).part (n - c)) W hp + localLength (I.part n) W hp ≤
      localLength ((push6 I D c).part n) W hp := by
  rw [length_cyclic ((push6 I D c).part n) _ hp q]
  apply add_le_add (length_mono hp fun f hf => cancel6 hp hc hn hq hd (Submodule.mem_colon_singleton.mp hf))
  refine length_mono hp (sup_le ?_ ((Ideal.span_singleton_le_iff_mem _).mpr (hq n)))
  intro f hf
  simpa only [mul_zero, Nat.sub_zero, Function.iterate_zero_apply] using (push6_iff.mp hf) 0
def Paid6 {W : Ideal Jets6} (hp : W.IsPrime) (I : Layer6 W) (d a : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ p7000 → ((n ^ d : ℕ) : ℕ∞) ≤ (a : ℕ∞) * localLength (I.part n) W hp
lemma ready6 {W : Ideal Jets6} (hp : W.IsPrime) : Paid6 hp (start6 hp) 0 1 := fun n hn _ => by
  have h : (start6 hp).part n = W := by simp [start6, hn.ne']
  simp [h, length_vertex]
lemma Paid6_axesLayer6 {W : Ideal Jets6} {x y : Jets6} (h : Axes6 W x y) :
    Paid6 h.prime (axesLayer6 h.prime) 2 2 := fun n _ hle => by
  have h1 : ((n ^ 2 : ℕ) : ℕ∞) ≤ ((2 * (tri6 n).card : ℕ) : ℕ∞) := Nat.cast_le.mpr (tri6_bound n)
  rw [Nat.cast_mul] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ zero_le)
  exact axes6_lower_bound h (tri6 n) fun u hu => by have := mem_tri6.mp hu; omega
lemma difference_nat (n c d : ℕ) : n ^ (d + 1) ≤ (n - c) ^ (d + 1) + (d + 1) * c * n ^ d := by
  induction d with
  | zero => simpa using (show n ≤ n - c + c by omega)
  | succ d ih =>
    have h : (n - c) ^ (d + 1) * n ≤ (n - c) ^ (d + 1) * ((n - c) + c) :=
      Nat.mul_le_mul_left _ (by omega)
    have ht : (n - c) ^ (d + 1) * c ≤ n ^ (d + 1) * c :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sub_le n c) _)
    rw [pow_succ n (d + 1)]
    refine (Nat.mul_le_mul_right n ih).trans ?_
    rw [add_mul]
    refine (Nat.add_le_add_right h _).trans ?_
    rw [mul_add]
    refine (Nat.add_le_add_right (Nat.add_le_add_left ht _) _).trans (le_of_eq (by ring))
lemma Paid6.lift {W : Ideal Jets6} {I : Layer6 W} {D : Op6} {d a c : ℕ} {q : Jets6}
    {hp : W.IsPrime} (h : Paid6 hp I d a) (hc : 0 < c)
    (hq : ∀ k, q ∈ I.part k) (hd : D q ∉ W) :
    Paid6 hp (push6 I D c) (d + 1) ((d + 1) * c * a) := by
  intro n hn hle
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have h1 := step6 hp hc hle hq hd
    apply le_trans _ (mul_le_mul_of_nonneg_left h1 zero_le)
    rw [mul_add]
    have hv : ((n ^ (d + 1) : ℕ) : ℕ∞) ≤ (((n - c) ^ (d + 1) : ℕ) : ℕ∞) + (((d + 1) * c * n ^ d : ℕ) : ℕ∞) := by
      rw [← Nat.cast_add]; exact Nat.cast_le.mpr (difference_nat n c d)
    apply hv.trans
    refine add_le_add ?_ ?_
    · by_cases hz : n - c = 0
      · simp [hz]
      · exact ih _ (by omega) (by omega) (by omega)
    · rw [Nat.cast_mul, Nat.cast_mul ((d + 1) * c) a, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h _ hn hle) zero_le
lemma unlimited6 {W : Ideal Jets6} (hp : W.IsPrime) {q : Jets6} (hq : q ∈ W) (k : ℕ) :
    q ∈ (start6 hp).part k := by
  simp only [start6]; split_ifs
  · exact Submodule.mem_top
  · exact hq
lemma preserve6 {W : Ideal Jets6} {I : Layer6 W} {D : Op6} {q : Jets6}
    (hq : ∀ k, q ∈ I.part k) (hd : D q = 0) (c k : ℕ) :
    q ∈ (push6 I D c).part k := by
  apply push6_iff.mpr
  intro i
  cases i with
  | zero => exact hq _
  | succ i =>
    rw [Function.iterate_succ_apply, hd, Function.iterate_fixed (map_zero D)]
    exact Ideal.zero_mem _
lemma axesLayer6_mem_of_killed {W : Ideal Jets6} (hp : W.IsPrime) {q : Jets6}
    (hq : q ∈ W) (hz : MvPolynomial.pderiv (4 : Fin 6) q = 0)
    (hv : MvPolynomial.pderiv (5 : Fin 6) q = 0) (k : ℕ) :
    q ∈ (axesLayer6 hp).part k :=
  mem_filtered6_tri6_iff.mpr fun i j _ => by
    have h1 := mix6_mul_fixed hz hv i j 1
    rw [one_mul] at h1
    rw [h1]
    exact W.mul_mem_left _ hq

def seedLayer6 {W : Ideal Jets6} (hp : W.IsPrime) (t : Fin 6) : Layer6 W :=
  push6 (start6 hp) (basic6 t) 1

def seedsLayer6 {W : Ideal Jets6} (hp : W.IsPrime) : Layer6 W :=
  push6 (push6 (start6 hp) (basic6 5) 1) (basic6 4) 1

lemma Paid6_seedLayer6 {W : Ideal Jets6} (hp : W.IsPrime) {t : Fin 6}
    (hm : movingAt6 W t) : Paid6 hp (seedLayer6 hp t) 1 1 := by
  obtain ⟨q, hq, hDq⟩ := hm
  unfold seedLayer6
  simpa using (ready6 hp).lift (by decide : 0 < 1) (unlimited6 hp hq) (show basic6 t q ∉ W from hDq)

/-! #### General `k`-Variable `L`-Relation & Rank-Climbing (`free6`, `climb_basic6`, `climb_final6`) -/

private lemma charL6 : CharP L p7000 := by
  have : CharP K p7000 := by unfold p7000; infer_instance
  exact charP_of_injective_algebraMap (algebraMap K L).injective p7000

private lemma trdegL6 : Algebra.trdeg L BaseField = 1 := by
  have ha : Algebra.IsAlgebraic (Polynomial L) BaseField :=
    ⟨fun z => (IsFractionRing.isAlgebraic_iff _ BaseField _).mpr (Algebra.IsAlgebraic.isAlgebraic z)⟩
  have : FaithfulSMul (Polynomial L) BaseField :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (IsFractionRing.injective _ _)
  rw [← trdeg_add_eq L (Polynomial L) (A := BaseField), trdeg_eq_zero (R := Polynomial L),
    add_zero, Polynomial.trdeg_of_isDomain]

private lemma not_algIndep_of_trdeg_lt {k_base k_mid T : Type} [Field k_base] [Field k_mid]
    [CommRing T] [IsDomain T] [Algebra k_base k_mid] [Algebra k_mid T] [Algebra k_base T]
    [IsScalarTower k_base k_mid T] {m d : ℕ}
    (hmid : Algebra.trdeg k_base k_mid = 1)
    (ht : Algebra.trdeg k_mid T = (d : Cardinal))
    (hlt : d + 1 < m) (z : Fin m → T) : ¬ AlgebraicIndependent k_base z := by
  intro hi
  have h := hi.cardinalMk_le_trdeg
  rw [← trdeg_add_eq k_base k_mid (A := T), hmid, ht, Cardinal.mk_fin] at h
  have hm : ((m : ℕ) : Cardinal) ≤ ((1 + d : ℕ) : Cardinal) := by simpa [Nat.cast_add] using h
  have hnat : m ≤ 1 + d := Nat.cast_le.mp hm
  omega

private lemma minimal_mvL {k : ℕ} {I : Ideal (MvPolynomial (Fin k) L)} (hp : I.IsPrime)
    {r : MvPolynomial (Fin k) L} (hr : r ≠ 0) (hi : r ∈ I) :
    ∃ z ∈ I, ∃ i : Fin k, MvPolynomial.pderiv i z ∉ I := by
  let _ := charL6
  have hpPrime : Fact p7000.Prime := by unfold p7000; infer_instance
  induction r using WellFounded.induction (_root_.measure (fun u : MvPolynomial (Fin k) L => u.totalDegree)).wf with
  | h r ih =>
    have ht : 0 < r.totalDegree := by
      by_contra! hh
      have hq := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hh)
      have h0 : r.coeff 0 ≠ 0 := fun hz => hr (hq.trans (by rw [hz, map_zero]))
      have he : IsUnit r := hq.symm ▸ ((isUnit_iff_ne_zero.mpr h0).map MvPolynomial.C)
      exact hp.ne_top (Ideal.eq_top_of_isUnit_mem I hi he)
    by_cases hv : ∀ i : Fin k, MvPolynomial.pderiv i r = 0
    · have hexp : ∀ d ∈ r.support, ∃ s : Fin k →₀ ℕ, p7000 • s = d := fun d hd => by
        refine ⟨Finsupp.equivFunOnFinite.symm fun i => d i / p7000, ?_⟩
        ext i
        have hdvd : p7000 ∣ d i := by
          by_cases hdi : d i = 0
          · simp [hdi]
          let u := d - Finsupp.single i 1
          have hu : u + Finsupp.single i 1 = d := by
            ext j; by_cases hji : j = i
            · subst j; simp only [u, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
            · simp [u, Ne.symm hji]
          have hs : u i + 1 = d i := by simp only [u, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
          have hz := MvPolynomial.coeff_pderiv (i := i) r u
          rw [hu, ← Nat.cast_succ, Nat.succ_eq_add_one, hs, hv i, AddMonoidAlgebra.coeff_zero] at hz
          exact (CharP.cast_eq_zero_iff L p7000 (d i)).mp
            ((mul_eq_zero.mp hz.symm).resolve_left (MvPolynomial.mem_support_iff.mp hd))
        rw [Finsupp.smul_apply, smul_eq_mul]
        exact Nat.mul_div_cancel' hdvd
      have hrad : ∃ s : MvPolynomial (Fin k) L, s ^ p7000 = r := by
        have hmon : ∀ d ∈ r.support, ∃ z : MvPolynomial (Fin k) L, z ^ p7000 = MvPolynomial.monomial d (r.coeff d) := by
          intro d hd
          obtain ⟨s, hs⟩ := hexp d hd
          obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (r.coeff d) hpPrime.out.pos
          exact ⟨MvPolynomial.monomial s a, by rw [MvPolynomial.monomial_pow, ha, hs]⟩
        choose! z hz using hmon
        refine ⟨∑ d ∈ r.support, z d, ?_⟩
        rw [sum_pow_char]
        exact (Finset.sum_congr rfl hz).trans (MvPolynomial.as_sum r).symm
      obtain ⟨s, hs⟩ := hrad
      have hne : s ≠ 0 := fun hz => hr (hs.symm.trans (by rw [hz, zero_pow (by decide : p7000 ≠ 0)]))
      have hdeg_pow : ∀ n : ℕ, (s ^ n).totalDegree = n * s.totalDegree := fun n => by
        induction n with
        | zero => simp
        | succ n ihn =>
          rw [pow_succ, MvPolynomial.totalDegree_mul_of_isDomain (pow_ne_zero _ hne) hne, ihn, Nat.succ_mul]
      have hlt : s.totalDegree < r.totalDegree := by
        have hz := hdeg_pow p7000
        rw [hs] at hz
        have hpv : p7000 = 2130706433 := rfl
        rw [hpv] at hz; omega
      exact ih s hlt hne (hp.mem_of_pow_mem p7000 (hs.symm ▸ hi))
    · push Not at hv
      obtain ⟨i, he⟩ := hv
      by_cases hmem : MvPolynomial.pderiv i r ∈ I
      · have hle : (MvPolynomial.pderiv i r).totalDegree ≤ r.totalDegree - 1 := by
          simpa only [MvPolynomial.weightedTotalDegree_one, Pi.one_apply] using
            MvPolynomial.weightedTotalDegree_pderiv_le_sub (1 : Fin k → ℕ) i r
        exact ih _ (hle.trans_lt (Nat.sub_lt ht (by decide))) he hmem
      · exact ⟨r, hi, i, hmem⟩

private lemma constant_mvL {k : ℕ} {D : Op6} (hd : allowed6 D) {z : Fin k → Jets6}
    (hz : ∀ j, D (z j) = 0) (r : MvPolynomial (Fin k) L) :
    D (MvPolynomial.aeval z r) = 0 := by
  induction r using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C, kills6 _ hd]
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | mul_X f i hf => rw [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, hf, hz, smul_zero, smul_zero, add_zero]

private lemma deriv_mvL {k : ℕ} {D : Op6} (hd : allowed6 D) {z : Fin k → Jets6} (i : Fin k)
    (hz : ∀ j, D (z j) = if i = j then 1 else 0) (r : MvPolynomial (Fin k) L) :
    D (MvPolynomial.aeval z r) = MvPolynomial.aeval z (MvPolynomial.pderiv i r) := by
  induction r using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C, kills6 _ hd, MvPolynomial.pderiv_C, map_zero]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | mul_X f j hf =>
    rw [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, hf, hz, Derivation.leibniz]
    simp only [smul_eq_mul, map_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.pderiv_X, Pi.single_apply]
    by_cases h : i = j <;> simp [h, Ne.symm]

lemma free6 {k : ℕ} {W : Ideal Jets6} (hp : W.IsPrime) (hw : dim6 W + 1 < k)
    (z : Fin k → Jets6) :
    ∃ r : MvPolynomial (Fin k) L,
      MvPolynomial.aeval z r ∈ W ∧ ∃ i : Fin k, MvPolynomial.aeval z (MvPolynomial.pderiv i r) ∉ W := by
  have : IsDomain (Jets6 ⧸ W) := Ideal.Quotient.isDomain W
  have hn := not_algIndep_of_trdeg_lt (k_base := L) (k_mid := BaseField) (T := Jets6 ⧸ W)
    trdegL6 (trdeg6 hp) hw (fun i => Ideal.Quotient.mk W (z i))
  let φ := (Ideal.Quotient.mkₐ L W).comp (MvPolynomial.aeval (R := L) z)
  have he : φ = MvPolynomial.aeval (fun i => Ideal.Quotient.mk W (z i)) := by ext i; simp [φ]
  rw [algebraicIndependent_iff, ← he] at hn
  push Not at hn
  obtain ⟨r, hr, hne⟩ := hn
  have ht : MvPolynomial.aeval z r ∈ W := Ideal.Quotient.eq_zero_iff_mem.mp hr
  exact minimal_mvL (Ideal.comap_isPrime (MvPolynomial.aeval (R := L) z).toRingHom W) hne ht

lemma climb_basic6 {W : Ideal Jets6} (hp : W.IsPrime) (S : Finset (Fin 6))
    (hcard : S.card + dim6 W + 1 < 6) :
    ∃ t : Fin 6, t ∉ S ∧ ∃ q ∈ W, (∀ u ∈ S, basic6 u q = 0) ∧ basic6 t q ∉ W := by
  let U : Finset (Fin 6) := Finset.univ \ S
  have hUcard : U.card = 6 - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
  let e : Fin U.card ≃ U := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  let z : Fin U.card → Jets6 := fun j => MvPolynomial.X (e j).1
  obtain ⟨r, hr, i, hi⟩ := free6 hp (by omega : dim6 W + 1 < U.card) z
  let t : Fin 6 := (e i).1
  have htU : t ∈ U := (e i).2
  have htS : t ∉ S := (Finset.mem_sdiff.mp htU).2
  have hkill : ∀ u ∈ S, basic6 u (MvPolynomial.aeval z r) = 0 := fun u hu =>
    constant_mvL (D := basic6 u) (.inr ⟨u, rfl⟩) (fun j => by
      have hne : u ≠ (e j).1 := fun h => (Finset.mem_sdiff.mp (e j).2).2 (h ▸ hu)
      simp [z, basic6_X, hne]) r
  have hlive : basic6 t (MvPolynomial.aeval z r) ∉ W := by
    rw [deriv_mvL (D := basic6 t) (.inr ⟨t, rfl⟩) i (fun j => by
      simp only [z, t, basic6_X]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (e i).1 ≠ (e j).1 := fun h => hij (e.injective (Subtype.ext h))
        simp [hij, hne])]
    exact hi
  exact ⟨t, htS, MvPolynomial.aeval z r, hr, hkill, hlive⟩

lemma climb_final6 {W : Ideal Jets6} (hp : W.IsPrime) (S : Finset (Fin 6))
    (hcard : S.card + dim6 W < 6) :
    ∃ D : Op6, allowed6 D ∧ ∃ q ∈ W, (∀ u ∈ S, basic6 u q = 0) ∧ D q ∉ W := by
  let U : Finset (Fin 6) := Finset.univ \ S
  have hUcard : U.card = 6 - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
  let e : Fin U.card ≃ U := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  let z : Fin (U.card + 1) → Jets6 := Fin.cons time6 fun j => MvPolynomial.X (e j).1
  let D : Fin (U.card + 1) → Op6 := Fin.cons changeX6 fun j => basic6 (e j).1
  obtain ⟨r, hr, i, hi⟩ := free6 hp (by omega : dim6 W + 1 < U.card + 1) z
  have hall : allowed6 (D i) := by
    cases i using Fin.cases with
    | zero => exact .inl rfl
    | succ k => exact .inr ⟨(e k).1, rfl⟩
  have hkill : ∀ u ∈ S, basic6 u (MvPolynomial.aeval z r) = 0 := fun u hu =>
    constant_mvL (D := basic6 u) (.inr ⟨u, rfl⟩) (fun j => by
      cases j using Fin.cases with
      | zero => simp [z, basic6_time6]
      | succ k =>
        have hne : u ≠ (e k).1 := fun h => (Finset.mem_sdiff.mp (e k).2).2 (h ▸ hu)
        simp [z, basic6_X, hne]) r
  have hD : ∀ j, D i (z j) = if i = j then 1 else 0 := fun j => by
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp [D, z, changeX6_time6]
      | succ k => simp [D, z, changeX6_apply, pderivX6_X, (Fin.succ_ne_zero k).symm]
    | succ k1 =>
      cases j using Fin.cases with
      | zero => simp [D, z, basic6_time6]
      | succ k2 =>
        simp only [D, z, Fin.cons_succ, basic6_X, Fin.succ_inj]
        by_cases hk : k1 = k2
        · subst hk; simp
        · have hne : (e k1).1 ≠ (e k2).1 := fun h => hk (e.injective (Subtype.ext h))
          simp [hk, hne]
  refine ⟨D i, hall, MvPolynomial.aeval z r, hr, hkill, ?_⟩
  rw [deriv_mvL hall i hD]
  exact hi

/-! #### Upper Integration & `Paid6.fee4`, `Paid6.fee5`, `Paid6.fee6` -/

lemma part_colon6 {W : Ideal Jets6} {I : Layer6 W} {f : Jets6} {l n : ℕ}
    (hf : f ∈ I.part l) : I.part (n - l) ≤ (I.part n).colon {f} := fun q hq => by
  rw [Submodule.mem_colon_singleton, smul_eq_mul]
  exact I.down (by omega) (I.mul hq hf)

def measure6 {W : Ideal Jets6} (hp : W.IsPrime) (I : Layer6 W) (J : Ideal Jets6) (n : ℕ) : ℕ∞ :=
  localLength ((I.part n) ⊔ J) W hp

lemma measure6_zero {W : Ideal Jets6} (hp : W.IsPrime) (I : Layer6 W) (J : Ideal Jets6) :
    measure6 hp I J 0 = 0 := by
  have := hp
  rw [measure6, I.zero, top_sup_eq]
  unfold localLength
  rw [Module.length_quotient, Ideal.map_top]; simp

lemma measure6_step {W : Ideal Jets6} (hp : W.IsPrime) (I : Layer6 W) {f : Jets6} {l : ℕ}
    (hf : f ∈ I.part l) (J : Ideal Jets6) (n : ℕ) :
    measure6 hp I J n ≤ measure6 hp I J (n - l) + measure6 hp I (J ⊔ Ideal.span {f}) n := by
  unfold measure6
  rw [length_cyclic _ _ hp f, sup_assoc]
  apply add_le_add_left
  apply length_mono
  refine sup_le ?_ (le_sup_right.trans Ideal.le_colon)
  intro q hq
  exact Submodule.mem_colon_singleton.mpr (Ideal.mem_sup_left
    (Submodule.mem_colon_singleton.mp (part_colon6 hf hq)))

lemma leap4 (x y : ℕ) : x ^ (3 + 1) + (3 + 1) * y * x ^ 3 ≤ (x + y) ^ (3 + 1) := by
  rw [show (x + y) ^ (3 + 1) = x ^ (3 + 1) + (3 + 1) * y * x ^ 3 +
    (6 * x ^ 2 * y ^ 2 + 4 * x * y ^ 3 + y ^ 4) by ring]
  exact Nat.le_add_right _ _

lemma leap5 (x y : ℕ) : x ^ (4 + 1) + (4 + 1) * y * x ^ 4 ≤ (x + y) ^ (4 + 1) := by
  rw [show (x + y) ^ (4 + 1) = x ^ (4 + 1) + (4 + 1) * y * x ^ 4 +
    (10 * x ^ 3 * y ^ 2 + 10 * x ^ 2 * y ^ 3 + 5 * x * y ^ 4 + y ^ 5) by ring]
  exact Nat.le_add_right _ _

lemma leap6 (x y : ℕ) : x ^ (5 + 1) + (5 + 1) * y * x ^ 5 ≤ (x + y) ^ (5 + 1) := by
  rw [show (x + y) ^ (5 + 1) = x ^ (5 + 1) + (5 + 1) * y * x ^ 5 +
    (15 * x ^ 4 * y ^ 2 + 20 * x ^ 3 * y ^ 3 + 15 * x ^ 2 * y ^ 4 + 6 * x * y ^ 5 + y ^ 6) by ring]
  exact Nat.le_add_right _ _

lemma one_upper6 {W : Ideal Jets6} {I : Layer6 W} (hp : W.IsPrime) (J : Ideal Jets6)
    {f : Jets6} {l : ℕ} (hf : f ∈ I.part l) (hl : 0 < l) (n : ℕ) :
    (l : ℕ∞) * measure6 hp I J n ≤
      ((n + l : ℕ) : ℕ∞) * localLength (J ⊔ Ideal.span {f}) W hp := by
  have hb (x : ℕ) : 1 * measure6 hp I (J ⊔ Ideal.span {f}) x ≤
      (((x + 0) ^ 0 : ℕ) : ℕ∞) * localLength (J ⊔ Ideal.span {f}) W hp := by
    simp only [pow_zero, Nat.cast_one, one_mul, measure6]
    exact length_mono hp le_sup_right
  simpa using integrate (measure6_zero hp I J) hl (measure6_step hp I hf J) (p := 0) _ _ (fun x => leap₁ x _) hb n

lemma two_upper6 {W : Ideal Jets6} {I : Layer6 W} (hp : W.IsPrime) (J : Ideal Jets6)
    {f q : Jets6} {l m : ℕ} (hf : f ∈ I.part l) (hl : 0 < l)
    (hq : q ∈ I.part m) (hm : 0 < m) (n : ℕ) :
    ((2 * l * m : ℕ) : ℕ∞) * measure6 hp I J n ≤
      (((n + m + l) ^ 2 : ℕ) : ℕ∞) * localLength (J ⊔ Ideal.span {f} ⊔ Ideal.span {q}) W hp := by
  have hb (x : ℕ) : (m : ℕ∞) * measure6 hp I (J ⊔ Ideal.span {f}) x ≤
      (((x + m) ^ 1 : ℕ) : ℕ∞) * localLength (J ⊔ Ideal.span {f} ⊔ Ideal.span {q}) W hp := by
    rw [pow_one]; exact one_upper6 hp _ hq hm x
  simpa only [Nat.cast_mul] using
    integrate (measure6_zero hp I J) hl (measure6_step hp I hf J) (p := 1) _ _ (fun x => leap₂ x _) hb n

lemma three_upper6 {W : Ideal Jets6} {I : Layer6 W} (hp : W.IsPrime) (J : Ideal Jets6)
    {f q r : Jets6} {l m d : ℕ} (hf : f ∈ I.part l) (hl : 0 < l)
    (hq : q ∈ I.part m) (hm : 0 < m) (hr : r ∈ I.part d) (hd : 0 < d) (n : ℕ) :
    ((6 * l * m * d : ℕ) : ℕ∞) * measure6 hp I J n ≤
      (((n + d + m + l) ^ 3 : ℕ) : ℕ∞) *
        localLength (J ⊔ Ideal.span {f} ⊔ Ideal.span {q} ⊔ Ideal.span {r}) W hp := by
  have hb := two_upper6 hp (J ⊔ Ideal.span {f}) hq hm hr hd
  simp_rw [Nat.add_assoc] at hb
  have h := integrate (measure6_zero hp I J) hl (measure6_step hp I hf J) (p := 2) _ _ (fun x => leap₃ x _) hb n
  rw [← Nat.cast_mul, show (2 + 1) * l * (2 * m * d) = 6 * l * m * d by ring, ← Nat.add_assoc n d m] at h
  exact h

lemma four_upper6 {W : Ideal Jets6} {I : Layer6 W} (hp : W.IsPrime) (J : Ideal Jets6)
    {f q r g : Jets6} {l m d e : ℕ} (hf : f ∈ I.part l) (hl : 0 < l)
    (hq : q ∈ I.part m) (hm : 0 < m) (hr : r ∈ I.part d) (hd : 0 < d)
    (hg : g ∈ I.part e) (he : 0 < e) (n : ℕ) :
    ((24 * l * m * d * e : ℕ) : ℕ∞) * measure6 hp I J n ≤
      (((n + e + d + m + l) ^ 4 : ℕ) : ℕ∞) *
        localLength (J ⊔ Ideal.span {f} ⊔ Ideal.span {q} ⊔ Ideal.span {r} ⊔ Ideal.span {g}) W hp := by
  have hb := three_upper6 hp (J ⊔ Ideal.span {f}) hq hm hr hd hg he
  simp_rw [Nat.add_assoc] at hb
  have h := integrate (measure6_zero hp I J) hl (measure6_step hp I hf J) (p := 3) _ _ (fun x => leap4 x _) hb n
  rw [← Nat.cast_mul, show (3 + 1) * l * (6 * m * d * e) = 24 * l * m * d * e by ring] at h
  simpa only [Nat.add_assoc] using h

lemma five_upper6 {W : Ideal Jets6} {I : Layer6 W} (hp : W.IsPrime) (J : Ideal Jets6)
    {f q r g s : Jets6} {l m d e v : ℕ} (hf : f ∈ I.part l) (hl : 0 < l)
    (hq : q ∈ I.part m) (hm : 0 < m) (hr : r ∈ I.part d) (hd : 0 < d)
    (hg : g ∈ I.part e) (he : 0 < e) (hs : s ∈ I.part v) (hv : 0 < v) (n : ℕ) :
    ((120 * l * m * d * e * v : ℕ) : ℕ∞) * measure6 hp I J n ≤
      (((n + v + e + d + m + l) ^ 5 : ℕ) : ℕ∞) *
        localLength (J ⊔ Ideal.span {f} ⊔ Ideal.span {q} ⊔ Ideal.span {r} ⊔ Ideal.span {g} ⊔ Ideal.span {s}) W hp := by
  have hb := four_upper6 hp (J ⊔ Ideal.span {f}) hq hm hr hd hg he hs hv
  simp_rw [Nat.add_assoc] at hb
  have h := integrate (measure6_zero hp I J) hl (measure6_step hp I hf J) (p := 4) _ _ (fun x => leap5 x _) hb n
  rw [← Nat.cast_mul, show (4 + 1) * l * (24 * m * d * e * v) = 120 * l * m * d * e * v by ring] at h
  simpa only [Nat.add_assoc] using h

lemma six_upper6 {W : Ideal Jets6} {I : Layer6 W} (hp : W.IsPrime)
    {f q r g s t : Jets6} {l m d e v u : ℕ} (hf : f ∈ I.part l) (hl : 0 < l)
    (hq : q ∈ I.part m) (hm : 0 < m) (hr : r ∈ I.part d) (hd : 0 < d)
    (hg : g ∈ I.part e) (he : 0 < e) (hs : s ∈ I.part v) (hv : 0 < v)
    (ht : t ∈ I.part u) (hu : 0 < u) (n : ℕ) :
    ((720 * l * m * d * e * v * u : ℕ) : ℕ∞) * localLength (I.part n) W hp ≤
      (((n + u + v + e + d + m + l) ^ 6 : ℕ) : ℕ∞) *
        localLength (Ideal.ofList [f, q, r, g, s, t]) W hp := by
  have hb := five_upper6 hp (⊥ ⊔ Ideal.span {f}) hq hm hr hd hg he hs hv ht hu
  simp_rw [Nat.add_assoc] at hb
  have h := integrate (measure6_zero hp I ⊥) hl (measure6_step hp I hf ⊥) (p := 5) _ _ (fun x => leap6 x _) hb n
  have heq : (⊥ : Ideal Jets6) ⊔ Ideal.span {f} ⊔ Ideal.span {q} ⊔ Ideal.span {r} ⊔
      Ideal.span {g} ⊔ Ideal.span {s} ⊔ Ideal.span {t} = Ideal.ofList [f, q, r, g, s, t] := by
    simp only [bot_sup_eq, Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq]
    ac_rfl
  rw [← Nat.cast_mul, show (5 + 1) * l * (120 * m * d * e * v * u) = 720 * l * m * d * e * v * u by ring,
    measure6, sup_bot_eq, heq] at h
  simpa only [Nat.add_assoc] using h

lemma Paid6.fee4 {W : Ideal Jets6} {I : Layer6 W} {hp : W.IsPrime} {A w : ℕ}
    (h : Paid6 hp I 4 (24 * A)) (hA : 0 < A)
    {f q r g : Jets6} {l m d v : ℕ}
    (hf : f ∈ I.part l) (hl : 0 < l) (hq : q ∈ I.part m) (hm : 0 < m)
    (hr : r ∈ I.part d) (hd : 0 < d) (hg : g ∈ I.part v) (hv : 0 < v)
    (hn : v + d + m + l ≤ 20000)
    (hw : 10001 * A * w ≤ 10000 * (l * m * d * v)) :
    (w : ℕ∞) ≤ localLength (Ideal.ofList [f, q, r, g]) W hp := by
  by_cases hw0 : 0 < w
  swap
  · simp [Nat.eq_zero_of_not_pos hw0]
  have hu := four_upper6 hp ⊥ hf hl hq hm hr hd hg hv p7000
  have heq : (⊥ : Ideal Jets6) ⊔ Ideal.span {f} ⊔ Ideal.span {q} ⊔ Ideal.span {r} ⊔ Ideal.span {g} =
      Ideal.ofList [f, q, r, g] := by
    simp only [bot_sup_eq, Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq]; ac_rfl
  rw [measure6, sup_bot_eq, heq] at hu
  refine length_compare (h p7000 (by decide) le_rfl) hu ?_
  have h1 : p7000 + v + d + m + l ≤ p7000 + 20000 := by omega
  have h2 : (p7000 + v + d + m + l) ^ 4 * 10000 ≤ p7000 ^ 4 * 10001 :=
    (Nat.mul_le_mul_right 10000 (Nat.pow_le_pow_left h1 4)).trans (by decide +kernel)
  apply Nat.lt_of_mul_lt_mul_right (a := 10000)
  calc
    24 * A * (p7000 + v + d + m + l) ^ 4 * (w - 1) * 10000
      = 24 * ((p7000 + v + d + m + l) ^ 4 * 10000) * (A * (w - 1)) := by ring
    _ ≤ 24 * (p7000 ^ 4 * 10001) * (A * (w - 1)) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)
    _ = 24 * p7000 ^ 4 * (10001 * A * (w - 1)) := by ring
    _ < 24 * p7000 ^ 4 * (10001 * A * w) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)) (by decide)
    _ ≤ 24 * p7000 ^ 4 * (10000 * (l * m * d * v)) := Nat.mul_le_mul_left _ hw
    _ = p7000 ^ 4 * (24 * l * m * d * v) * 10000 := by ring

lemma Paid6.fee5 {W : Ideal Jets6} {I : Layer6 W} {hp : W.IsPrime} {A w : ℕ}
    (h : Paid6 hp I 5 (120 * A)) (hA : 0 < A)
    {f q r g s : Jets6} {l m d v u : ℕ}
    (hf : f ∈ I.part l) (hl : 0 < l) (hq : q ∈ I.part m) (hm : 0 < m)
    (hr : r ∈ I.part d) (hd : 0 < d) (hg : g ∈ I.part v) (hv : 0 < v)
    (hs : s ∈ I.part u) (hu_pos : 0 < u)
    (hn : u + v + d + m + l ≤ 20000)
    (hw : 10001 * A * w ≤ 10000 * (l * m * d * v * u)) :
    (w : ℕ∞) ≤ localLength (Ideal.ofList [f, q, r, g, s]) W hp := by
  by_cases hw0 : 0 < w
  swap
  · simp [Nat.eq_zero_of_not_pos hw0]
  have hu := five_upper6 hp ⊥ hf hl hq hm hr hd hg hv hs hu_pos p7000
  have heq : (⊥ : Ideal Jets6) ⊔ Ideal.span {f} ⊔ Ideal.span {q} ⊔ Ideal.span {r} ⊔
      Ideal.span {g} ⊔ Ideal.span {s} = Ideal.ofList [f, q, r, g, s] := by
    simp only [bot_sup_eq, Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq]; ac_rfl
  rw [measure6, sup_bot_eq, heq] at hu
  refine length_compare (h p7000 (by decide) le_rfl) hu ?_
  have h1 : p7000 + u + v + d + m + l ≤ p7000 + 20000 := by omega
  have h2 : (p7000 + u + v + d + m + l) ^ 5 * 10000 ≤ p7000 ^ 5 * 10001 :=
    (Nat.mul_le_mul_right 10000 (Nat.pow_le_pow_left h1 5)).trans (by decide +kernel)
  apply Nat.lt_of_mul_lt_mul_right (a := 10000)
  calc
    120 * A * (p7000 + u + v + d + m + l) ^ 5 * (w - 1) * 10000
      = 120 * ((p7000 + u + v + d + m + l) ^ 5 * 10000) * (A * (w - 1)) := by ring
    _ ≤ 120 * (p7000 ^ 5 * 10001) * (A * (w - 1)) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)
    _ = 120 * p7000 ^ 5 * (10001 * A * (w - 1)) := by ring
    _ < 120 * p7000 ^ 5 * (10001 * A * w) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)) (by decide)
    _ ≤ 120 * p7000 ^ 5 * (10000 * (l * m * d * v * u)) := Nat.mul_le_mul_left _ hw
    _ = p7000 ^ 5 * (120 * l * m * d * v * u) * 10000 := by ring

lemma Paid6.fee6 {W : Ideal Jets6} {I : Layer6 W} {hp : W.IsPrime} {A w : ℕ}
    (h : Paid6 hp I 6 (720 * A)) (hA : 0 < A)
    {f q r g s t : Jets6} {l m d v u k : ℕ}
    (hf : f ∈ I.part l) (hl : 0 < l) (hq : q ∈ I.part m) (hm : 0 < m)
    (hr : r ∈ I.part d) (hd : 0 < d) (hg : g ∈ I.part v) (hv : 0 < v)
    (hs : s ∈ I.part u) (hu_pos : 0 < u) (ht : t ∈ I.part k) (hk : 0 < k)
    (hn : k + u + v + d + m + l ≤ 20000)
    (hw : 10001 * A * w ≤ 10000 * (l * m * d * v * u * k)) :
    (w : ℕ∞) ≤ localLength (Ideal.ofList [f, q, r, g, s, t]) W hp := by
  by_cases hw0 : 0 < w
  swap
  · simp [Nat.eq_zero_of_not_pos hw0]
  have hu := six_upper6 hp hf hl hq hm hr hd hg hv hs hu_pos ht hk p7000
  refine length_compare (h p7000 (by decide) le_rfl) hu ?_
  have h1 : p7000 + k + u + v + d + m + l ≤ p7000 + 20000 := by omega
  have h2 : (p7000 + k + u + v + d + m + l) ^ 6 * 10000 ≤ p7000 ^ 6 * 10001 :=
    (Nat.mul_le_mul_right 10000 (Nat.pow_le_pow_left h1 6)).trans (by decide +kernel)
  apply Nat.lt_of_mul_lt_mul_right (a := 10000)
  calc
    720 * A * (p7000 + k + u + v + d + m + l) ^ 6 * (w - 1) * 10000
      = 720 * ((p7000 + k + u + v + d + m + l) ^ 6 * 10000) * (A * (w - 1)) := by ring
    _ ≤ 720 * (p7000 ^ 6 * 10001) * (A * (w - 1)) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)
    _ = 720 * p7000 ^ 6 * (10001 * A * (w - 1)) := by ring
    _ < 720 * p7000 ^ 6 * (10001 * A * w) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)) (by decide)
    _ ≤ 720 * p7000 ^ 6 * (10000 * (l * m * d * v * u * k)) := Nat.mul_le_mul_left _ hw
    _ = p7000 ^ 6 * (720 * l * m * d * v * u * k) * 10000 := by ring

def pin6 {h A_fam : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A_fam M Γ) (γ : K) (i : Fin 6) : Jets6 :=
  MvPolynomial.X i - MvPolynomial.C (lifted6 parameter5 (jetPoint5 M F γ) i)

lemma pin6_mem {h A_fam : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A_fam M Γ) (γ : K) (i : Fin 6) :
    pin6 M F γ i ∈ liftIdeal6 (mark6 M F γ) := by
  rw [in_mark6, pin6, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_self]

lemma pin6_move {h A_fam : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A_fam M Γ) (γ : K) (i j : Fin 6) :
    basic6 j (pin6 M F γ i) = if j = i then 1 else 0 := by
  rw [pin6, map_sub, basic6_X, basic6_apply, MvPolynomial.pderiv_C, sub_zero]

lemma point_rank6 {h A_fam : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A_fam M Γ) (γ : K) (hp : (liftIdeal6 (mark6 M F γ)).IsPrime)
    {e : ℕ} (he : 0 < e) :
    Paid6 hp (push6 (push6 (push6 (push6 (seedsLayer6 hp) (basic6 3) e) (basic6 2) e) (basic6 1) e) (basic6 0) e)
      6 (720 * (e ^ 4)) := by
  have hl (i) : basic6 i (pin6 M F γ i) ∉ liftIdeal6 (mark6 M F γ) := by
    rw [pin6_move, ite_eq_left rfl]; exact Ideal.IsPrime.one_notMem hp
  have hn (i j : Fin 6) (hne : i ≠ j) : basic6 j (pin6 M F γ i) = 0 := by
    rw [pin6_move, ite_eq_right hne.symm]
  have hz (i) := unlimited6 hp (pin6_mem M F γ i)
  have h1 := (ready6 hp).lift (by decide : 0 < 1) (hz 5) (hl 5)
  have h2 := h1.lift (by decide : 0 < 1) (preserve6 (hz 4) (hn 4 5 (by decide)) 1) (hl 4)
  have h3 := h2.lift he (preserve6 (preserve6 (hz 3) (hn 3 5 (by decide)) 1) (hn 3 4 (by decide)) 1) (hl 3)
  have h4 := h3.lift he (preserve6 (preserve6 (preserve6 (hz 2) (hn 2 5 (by decide)) 1)
    (hn 2 4 (by decide)) 1) (hn 2 3 (by decide)) e) (hl 2)
  have h5 := h4.lift he (preserve6 (preserve6 (preserve6 (preserve6 (hz 1) (hn 1 5 (by decide)) 1)
    (hn 1 4 (by decide)) 1) (hn 1 3 (by decide)) e) (hn 1 2 (by decide)) e) (hl 1)
  have h6 := h5.lift he (preserve6 (preserve6 (preserve6 (preserve6 (preserve6 (hz 0) (hn 0 5 (by decide)) 1)
    (hn 0 4 (by decide)) 1) (hn 0 3 (by decide)) e) (hn 0 2 (by decide)) e) (hn 0 1 (by decide)) e) (hl 0)
  have hcoef : 6 * e * (5 * e * (4 * e * (3 * e * (2 * 1 * (1 * 1 * 1))))) = 720 * (e ^ 4) := by ring
  rw [← hcoef]; exact h6

/-! ### Section 2: `Poly6` Geometric Cycle Engine (`geo6`, `Bound6`, `Bounds6`, `mass6`) -/

def send6 : Jets6 →+* GeoJets6 := MvPolynomial.map (algebraMap BaseField GeoField)

def geo6 (I : Ideal Poly6) : Ideal GeoJets6 := I.map up6

lemma up6_eq_send6_pack6 (f : Poly6) : up6 f = send6 (pack6 BaseField f) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, pack6_C, pack6_X, up6, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C, Polynomial.eval₂_X, send6, MvPolynomial.map_rename, MvPolynomial.map_X]
    rfl

lemma geo6_eq (I : Ideal Poly6) : geo6 I = (liftIdeal6 I).map send6 := by
  unfold geo6 liftIdeal6
  rw [Ideal.map_map]
  congr 1; exact RingHom.ext up6_eq_send6_pack6

private lemma basisCoord6_sum_coeff {ιB : Type*} (b : Module.Basis ιB BaseField GeoField)
    (α : ιB) (r : GeoJets6) (m : Exponent6) :
    (∑ k ∈ r.support, MvPolynomial.monomial k (b.repr (r.coeff k) α)).coeff m = b.repr (r.coeff m) α := by
  rw [MvPolynomial.coeff_sum]; simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp hm, map_zero, Finsupp.zero_apply]

private def basisCoord6 {ιB : Type*} (b : Module.Basis ιB BaseField GeoField)
    (α : ιB) : GeoJets6 →ₗ[BaseField] Jets6 where
  toFun p := ∑ m ∈ p.support, MvPolynomial.monomial m (b.repr (p.coeff m) α)
  map_add' p q := by
    ext m
    rw [basisCoord6_sum_coeff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, basisCoord6_sum_coeff, basisCoord6_sum_coeff,
      map_add, Finsupp.add_apply]
  map_smul' c p := by
    ext m
    rw [basisCoord6_sum_coeff, MvPolynomial.coeff_smul, MvPolynomial.coeff_smul,
      basisCoord6_sum_coeff, map_smul, Finsupp.smul_apply]; rfl

private lemma basisCoord6_coeff {ιB : Type*} (b : Module.Basis ιB BaseField GeoField)
    (α : ιB) (p : GeoJets6) (m : Exponent6) :
    (basisCoord6 b α p).coeff m = b.repr (p.coeff m) α :=
  basisCoord6_sum_coeff b α p m

private lemma basisCoord6_mul_send6 {ιB : Type*} (b : Module.Basis ιB BaseField GeoField)
    (α : ιB) (p : GeoJets6) (a : Jets6) :
    basisCoord6 b α (p * send6 a) = basisCoord6 b α p * a := by
  ext m
  rw [basisCoord6_coeff, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun xy _ => ?_
  rw [send6, MvPolynomial.coeff_map, mul_comm (p.coeff xy.1), ← Algebra.smul_def, map_smul,
    Finsupp.smul_apply, smul_eq_mul, mul_comm, basisCoord6_coeff]

private lemma basisCoord6_reconstruct {ιB : Type*} (b : Module.Basis ιB BaseField GeoField)
    (p : GeoJets6) :
    ∃ S : Finset ιB, p = ∑ α ∈ S, MvPolynomial.C (b α) * send6 (basisCoord6 b α p) := by
  let S : Finset ιB := p.support.biUnion fun m => (b.repr (p.coeff m)).support
  refine ⟨S, ?_⟩
  ext m
  rw [MvPolynomial.coeff_sum]
  have hsum : ∑ α ∈ S, (MvPolynomial.C (b α) * send6 (basisCoord6 b α p)).coeff m =
      ∑ α ∈ S, (b.repr (p.coeff m) α) • b α :=
    Finset.sum_congr rfl fun α _ => by
      rw [MvPolynomial.coeff_C_mul, send6, MvPolynomial.coeff_map, basisCoord6_coeff, Algebra.smul_def, mul_comm]
  rw [hsum]
  by_cases hm : m ∈ p.support
  · have hsub : (b.repr (p.coeff m)).support ⊆ S :=
      Finset.subset_biUnion_of_mem (fun k => (b.repr (p.coeff k)).support) hm
    rw [← Finset.sum_subset hsub fun α _ hα => by rw [Finsupp.notMem_support_iff.mp hα, zero_smul]]
    have hrep := b.linearCombination_repr (p.coeff m)
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hrep
    exact hrep.symm
  · rw [MvPolynomial.notMem_support_iff.mp hm, map_zero]; simp

lemma mem_map6_iff_basisCoord6 {ιB : Type*} (b : Module.Basis ιB BaseField GeoField)
    (I : Ideal Jets6) (p : GeoJets6) :
    p ∈ I.map send6 ↔ ∀ α, basisCoord6 b α p ∈ I := by
  let Jb : Ideal GeoJets6 :=
    { carrier := {q | ∀ α, basisCoord6 b α q ∈ I}
      add_mem' := fun hx hy α => by rw [map_add]; exact I.add_mem (hx α) (hy α)
      zero_mem' := fun α => by simp [map_zero]
      smul_mem' := fun g x hx α => by
        obtain ⟨S, hS⟩ := basisCoord6_reconstruct b x
        have hmul : g * x = ∑ β ∈ S, (g * MvPolynomial.C (b β)) * send6 (basisCoord6 b β x) := by
          conv_lhs => rw [hS]
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ => by ring
        change basisCoord6 b α (g * x) ∈ I
        rw [hmul, map_sum]
        refine I.sum_mem fun β _ => ?_
        rw [basisCoord6_mul_send6]; exact I.mul_mem_left _ (hx β) }
  constructor
  · intro hp
    have hle : I.map send6 ≤ Jb := by
      rw [Ideal.map_le_iff_le_comap]
      intro f hf α
      have h1 := basisCoord6_mul_send6 b α 1 f
      rw [one_mul] at h1
      change basisCoord6 b α (send6 f) ∈ I
      rw [h1]; exact I.mul_mem_left _ hf
    exact hle hp
  · intro hα
    obtain ⟨S, hS⟩ := basisCoord6_reconstruct b p
    rw [hS]
    exact Ideal.sum_mem _ fun α _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hα α))

lemma send6_colon {I J : Ideal Jets6} {a : Jets6} (ha : ∀ x, x * a ∈ I ↔ x ∈ J) :
    ∀ x : GeoJets6, x * send6 a ∈ I.map send6 ↔ x ∈ J.map send6 := by
  let b := Module.Basis.ofVectorSpace BaseField GeoField
  intro x
  rw [mem_map6_iff_basisCoord6 b, mem_map6_iff_basisCoord6 b]
  exact forall_congr' fun α => by rw [basisCoord6_mul_send6, ha]

theorem geo6_colon {J Q : Ideal Poly6} {a : Poly6} (ha : ∀ x : Poly6, x * a ∈ J ↔ x ∈ Q) :
    ∀ x : GeoJets6, x * up6 a ∈ geo6 J ↔ x ∈ geo6 Q := by
  rw [geo6_eq, geo6_eq, up6_eq_send6_pack6]
  refine send6_colon fun x => ?_
  obtain ⟨y, rfl⟩ := (pack6 BaseField).surjective x
  rw [← map_mul, mem_pack6, mem_pack6, ha]

theorem geo6_isLeftRegular {P : Ideal Poly6} {D : Poly6}
    (hreg : IsLeftRegular (Ideal.Quotient.mk P D)) :
    IsLeftRegular (Ideal.Quotient.mk (geo6 P) (up6 D)) := by
  have ha : ∀ x : Poly6, x * D ∈ P ↔ x ∈ P := fun x =>
    ⟨fun h => Ideal.Quotient.eq_zero_iff_mem.mp (hreg (by
      have h0 : Ideal.Quotient.mk P D * Ideal.Quotient.mk P x = 0 := by
        rw [← map_mul, mul_comm, Ideal.Quotient.eq_zero_iff_mem]; exact h
      exact h0.trans (mul_zero _).symm)), fun hx => P.mul_mem_right D hx⟩
  intro y1 y2 hy
  obtain ⟨x1, rfl⟩ := Ideal.Quotient.mk_surjective y1
  obtain ⟨x2, rfl⟩ := Ideal.Quotient.mk_surjective y2
  have hsub : (x1 - x2) * up6 D ∈ geo6 P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_sub, mul_comm]
    change Ideal.Quotient.mk (geo6 P) (up6 D) *
      (Ideal.Quotient.mk (geo6 P) x1 - Ideal.Quotient.mk (geo6 P) x2) = 0
    rw [mul_sub, sub_eq_zero]; exact hy
  exact sub_eq_zero.mp (by rw [← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr ((geo6_colon ha _).mp hsub))

theorem geo6_sup_span (P : Ideal Poly6) (D : Poly6) :
    geo6 (P ⊔ Ideal.span {D}) = sectionIdeal6 (geo6 P) (up6 D) := by
  unfold geo6 sectionIdeal6
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton]

def Bound6 (P : Ideal Poly6) (d : ℕ) : Prop := DimLE6 (geo6 P) d

lemma Bound6.mono {P Q : Ideal Poly6} {d : ℕ} (h : P ≤ Q) (hP : Bound6 P d) : Bound6 Q d :=
  dimLE6_mono (Ideal.map_mono h) hP

lemma ambient6 : Bound6 (⊥ : Ideal Poly6) 6 := by
  unfold Bound6 geo6 DimLE6
  rw [Ideal.map_bot, (RingEquiv.quotientBot GeoJets6).ringKrullDim]
  simp [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite]

lemma after_section6 {P : Ideal Poly6} {D : Poly6} {d : ℕ}
    (hreg : IsLeftRegular (Ideal.Quotient.mk P D)) (hd : Bound6 P (d + 1)) :
    Bound6 (P ⊔ Ideal.span {D}) d := by
  unfold Bound6; rw [geo6_sup_span]; exact dimLE6_after_section (geo6_isLeftRegular hreg) hd

lemma after_prime6 {P Q : Ideal Poly6} {D : Poly6} {d : ℕ}
    (hP : P.IsPrime) (hd : Bound6 P (d + 1)) (hD : D ∉ P) (hQ : P ⊔ Ideal.span {D} ≤ Q) :
    Bound6 Q d := by
  have := hP
  have hreg : IsLeftRegular (Ideal.Quotient.mk P D) :=
    IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hD)
  exact (after_section6 hreg hd).mono hQ

structure Bounds6 where
  c : Fin 6 → Class5
  b : Fin 6 → ℕ
  valid : ∀ i, Chamber5 (c i).1
  coords : ∀ v : Fin 6, ∃ i, Finsupp.single v 1 ∈ layers6 c b i

def area6 (D : Bounds6) : ℚ := I6 D.c D.b

def mass6 (D : Bounds6) (P : Ideal Poly6) (S : Finset (Fin 6)) : ℚ :=
  md6 D.c D.b (geo6 P) S

lemma mass6_nonneg (D : Bounds6) (P : Ideal Poly6) (S : Finset (Fin 6)) (hdim : Bound6 P S.card) :
    0 ≤ mass6 D P S :=
  md6_nonneg D.c D.b (geo6 P) S hdim

lemma cut_mass6 (D : Bounds6) (P : Ideal Poly6) (S : Finset (Fin 6)) (i : Fin 6)
    (hi : i ∉ S) (hdim : Bound6 P (S.card + 1)) (f : Poly6)
    (hf : Size6 f (D.c i) (D.b i)) (hreg : IsLeftRegular (Ideal.Quotient.mk P f)) :
    mass6 D (P ⊔ Ideal.span {f}) S ≤ mass6 D P (insert i S) := by
  unfold mass6
  rw [geo6_sup_span]
  exact md6_properCut_poly6 D.c D.b (geo6 P) S i hi hdim f hf (geo6_isLeftRegular hreg)

private lemma diagonal_degree_le6_pub (B : Family6) [∀ i, Finite (B i)] (P : Ideal GeoJets6)
    (t : Grade6) {d : ℕ} (hd : DimLE6 P d) :
    (MvPolynomial.affineHilbertPolynomial (diagonalIdeal6 B P t)).natDegree ≤ d := by
  let f := MvPolynomial.monomialMap GeoField (diagonalExponents6 B t)
  let φ := Ideal.quotientMapₐ P f le_rfl
  exact (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_injective φ Ideal.quotientMap_injective).trans
    (K1_13_6_2_4_2.hilbert_degree_le hd)

private lemma mass6_step (D : Bounds6) {S : Finset (Fin 6)} {J Q : Ideal Poly6}
    (hJ : Bound6 J S.card) {a : Poly6} (ha : ∀ x : Poly6, x * a ∈ J ↔ x ∈ Q) :
    mass6 D J S = mass6 D (J ⊔ Ideal.span {a}) S + mass6 D Q S := by
  have hcolon := geo6_colon ha
  have hdiag (U : Finset (Fin 6)) :
      let f := MvPolynomial.monomialMap GeoField (diagonalExponents6 (layers6 D.c D.b) (positiveDiagonal6 U))
      (MvPolynomial.affineHilbertPolynomial ((geo6 J).comap f)).coeff S.card =
        (MvPolynomial.affineHilbertPolynomial ((sectionIdeal6 (geo6 J) (up6 a)).comap f)).coeff S.card +
          (MvPolynomial.affineHilbertPolynomial ((geo6 Q).comap f)).coeff S.card := by
    let t := positiveDiagonal6 U
    have ht : ∀ i, 0 < t i := fun i => by
      change 0 < if i ∈ U then 2 else 1; split_ifs <;> decide
    let f := MvPolynomial.monomialMap GeoField (diagonalExponents6 (layers6 D.c D.b) t)
    have hf : Function.Surjective f := diagonal_surjective6 (zero_mem_layers6 D.c D.b) D.coords ht
    obtain ⟨A, hA⟩ := hf (up6 a)
    have hsection : (sectionIdeal6 (geo6 J) (up6 a)).comap f = (geo6 J).comap f ⊔ Ideal.span {A} := by
      have hk : (geo6 J).comap f ⊔ Ideal.span {A} =
          ((geo6 J).comap f ⊔ Ideal.span {A}) ⊔ Ideal.comap f ⊥ :=
        (sup_eq_left.mpr ((Ideal.comap_mono bot_le).trans le_sup_left)).symm
      calc
        (sectionIdeal6 (geo6 J) (up6 a)).comap f =
            (((geo6 J).comap f ⊔ Ideal.span {A}).map f).comap f := by
          rw [Ideal.map_sup, Ideal.map_comap_of_surjective f hf, Ideal.map_span,
            Set.image_singleton, hA, sectionIdeal6]
        _ = (geo6 J).comap f ⊔ Ideal.span {A} :=
          (Ideal.comap_map_of_surjective f hf _).trans hk.symm
    have hAann (x : MvPolynomial (diagonalExponents6 (layers6 D.c D.b) t) GeoField) :
        x * A ∈ (geo6 J).comap f ↔ x ∈ (geo6 Q).comap f := by
      simp only [Ideal.mem_comap, map_mul, hA, hcolon]
    have hd := diagonal_degree_le6_pub (layers6 D.c D.b) (geo6 J) t hJ
    have hlow := K1_13_7_6_1.hilbertCoeff_step
      (J := (geo6 J).comap f) (K := (geo6 J).comap f ⊔ Ideal.span {A})
      le_sup_left (Ideal.mem_sup_right (Ideal.mem_span_singleton_self A)) hAann hd
    change (MvPolynomial.affineHilbertPolynomial ((geo6 J).comap f)).coeff S.card = _
    rw [hsection]
    exact le_antisymm (K1_13_6_2_4_2_1.proof _ _ A hAann _ hd) hlow
  unfold mass6 md6 mixedDegree6
  rw [geo6_sup_span, ← add_div, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun U _ => by rw [hdiag U, mul_add]

theorem mass6_mono (D : Bounds6) {S : Finset (Fin 6)} {I J : Ideal Poly6}
    (h : I ≤ J) (hi : Bound6 I S.card) : mass6 D J S ≤ mass6 D I S := by
  revert h hi
  induction I using WellFounded.induction (wellFounded_gt (α := Ideal Poly6)) with
  | h I ih =>
    intro h hi
    by_cases he : J ≤ I
    · rw [le_antisymm h he]
    obtain ⟨a, hj, hx⟩ := Set.not_subset.mp he
    let K := I ⊔ Ideal.span {a}
    have hk : K ≤ J := sup_le h ((Ideal.span_singleton_le_iff_mem _).mpr hj)
    have hlt : I < K := lt_of_le_not_ge le_sup_left fun hle => hx (hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self a)))
    let J1 : Ideal Poly6 := I.colon {a}
    have hz (x : Poly6) : x * a ∈ I ↔ x ∈ J1 := by
      rw [show J1 = I.colon {a} from rfl, Submodule.mem_colon_singleton, smul_eq_mul]
    have hs : I ≤ J1 := fun x hu => (hz x).mp (I.mul_mem_right _ hu)
    refine (ih K hlt hk (hi.mono hlt.le)).trans ?_
    exact (le_add_of_nonneg_right (mass6_nonneg D J1 S (hi.mono hs))).trans (mass6_step D hi hz).ge

def strict6 (I : Ideal Poly6) (a : Poly6) : Ideal Poly6 := saturate I a ⊔ Ideal.span {a}

theorem strict6_step (D : Bounds6) (I : Ideal Poly6) (S : Finset (Fin 6)) (i : Fin 6)
    (hi : i ∉ S) (hd : Bound6 I (S.card + 1)) (a : Poly6) (ha : Size6 a (D.c i) (D.b i)) :
    Bound6 (strict6 I a) S.card ∧ mass6 D (strict6 I a) S ≤ mass6 D I (insert i S) := by
  have hs := hd.mono (le_saturate I a)
  exact ⟨after_section6 (regular_saturate I a) hs,
    (cut_mass6 D _ _ i hi hs a ha (regular_saturate I a)).trans
      (mass6_mono D (le_saturate I a) (by rwa [Finset.card_insert_of_notMem hi]))⟩

private lemma local_step6_poly {H J Q P : Ideal Poly6} (hHJ : H ≤ J) (hQ : Q.IsPrime)
    {a : Poly6} (ha : ∀ x, x * a ∈ J ↔ x ∈ Q) (hP : H.IsMinimalPrime P) :
    localLength (R := Poly6) J P hP.isPrime =
      (if Q = P then 1 else 0) + localLength (R := Poly6) (J ⊔ Ideal.span {a}) P hP.isPrime := by
  have := hP.isPrime
  let A := Localization.AtPrime P
  let f : Poly6 →+* A := algebraMap Poly6 A
  have hf := K1_13_7_6_1.length_factor (K1_13_7_6_1.factor_localizes (S := A) P.primeCompl ha)
  change Module.length A (A ⧸ J.map f) = _ + Module.length A (A ⧸ (J ⊔ Ideal.span {a}).map f)
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, hf]
  congr 1
  by_cases h : Q = P
  · subst Q
    rw [ite_eq_left rfl, Localization.AtPrime.map_eq_maximalIdeal]
    have : IsSimpleModule A (A ⧸ IsLocalRing.maximalIdeal A) :=
      isSimpleModule_iff_isCoatom.mpr (IsLocalRing.maximalIdeal.isMaximal A).1
    exact Module.length_eq_one A _
  · rw [ite_eq_right h]
    have hHQ : H ≤ Q := fun x hx => (ha x).mp (J.mul_mem_right _ (hHJ hx))
    have hnot : ¬ Q ≤ P := fun hle => h (hle.antisymm (hP.2 ⟨hQ, hHQ⟩ hle))
    obtain ⟨s, hs, hsp⟩ := Set.not_subset.mp hnot
    have he : Q.map f = ⊤ :=
      (Q.map f).eq_top_of_isUnit_mem (Ideal.mem_map_of_mem f hs)
        (IsLocalization.map_units A (⟨s, hsp⟩ : P.primeCompl))
    rw [he]; exact Module.length_eq_zero

private lemma length_top6 (P : Ideal Poly6) (hP : P.IsPrime) : localLength (R := Poly6) ⊤ P hP = 0 := by
  have := hP
  change Module.length _ (_ ⧸ (⊤ : Ideal Poly6).map (algebraMap Poly6 (Localization.AtPrime P))) = 0
  rw [Ideal.map_top]; exact Module.length_eq_zero

private def weight6_poly (J P : Ideal Poly6) : ℕ :=
  if h : P.IsPrime then (localLength (R := Poly6) J P h).toNat else 0

private lemma weight6_poly_eq {J P : Ideal Poly6} (h : P.IsPrime) :
    weight6_poly J P = (localLength (R := Poly6) J P h).toNat :=
  dite_eq_left h

theorem cycleComparison_poly6 (D : Bounds6)
    (J : Ideal Poly6) (S : Finset (Fin 6)) (hJ : Bound6 J S.card)
    {ι : Type*} (T : Finset ι) (C : ι → Ideal Poly6) (w : ι → ℕ)
    (hinj : Set.InjOn C (T : Set ι))
    (h : ∀ a ∈ T, ∃ hm : J.IsMinimalPrime (C a), (w a : ℕ∞) ≤ localLength (R := Poly6) J (C a) hm.isPrime) :
    (∑ a ∈ T, (w a : ℚ) * mass6 D (C a) S) ≤ mass6 D J S := by
  have hp (a : ι) (ha : a ∈ T) : J.IsMinimalPrime (C a) := (h a ha).choose
  have hbudget : ∀ (K : Ideal Poly6), J ≤ K →
      (∀ a (ha : a ∈ T), localLength (R := Poly6) K (C a) (hp a ha).isPrime ≠ ⊤) ∧
      (∑ a ∈ T, (weight6_poly K (C a) : ℚ) * mass6 D (C a) S) ≤ mass6 D K S := by
    intro K hJK
    revert hJK
    induction K using WellFounded.induction (wellFounded_gt (α := Ideal Poly6)) with
    | h K ih =>
      intro hJK
      by_cases hK : K = ⊤
      · subst K
        refine ⟨fun a ha => by rw [length_top6 _ (hp a ha).isPrime]; exact WithTop.zero_ne_top, ?_⟩
        rw [Finset.sum_eq_zero fun a ha => by
          rw [weight6_poly_eq (hp a ha).isPrime, length_top6 _ (hp a ha).isPrime]; simp]
        have htop : geo6 (⊤ : Ideal Poly6) = ⊤ := by unfold geo6; rw [Ideal.map_top]
        simp [mass6, md6, mixedDegree6, htop, MvPolynomial.affineHilbertPolynomial_top]
      obtain ⟨a, Q, haK, hQ, hann⟩ := K1_13_7_6_1.exists_prime_factor hK
      let K' := K ⊔ Ideal.span {a}
      have hlt : K < K' := lt_of_le_not_ge le_sup_left fun hle => haK (hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self a)))
      have hJQ : J ≤ Q := fun x hx => (hann x).mp (K.mul_mem_right _ (hJK hx))
      obtain ⟨hfinK', hbdK'⟩ := ih K' hlt (hJK.trans le_sup_left)
      have hstep (i : ι) (hi : i ∈ T) := local_step6_poly hJK hQ hann (hp i hi)
      have hDQ : 0 ≤ mass6 D Q S := mass6_nonneg D Q S (hJ.mono hJQ)
      have hwt (i : ι) (hi : i ∈ T) :
          (weight6_poly K (C i) : ℚ) = (weight6_poly K' (C i) : ℚ) + (if Q = C i then 1 else 0) := by
        rw [weight6_poly_eq (hp i hi).isPrime, weight6_poly_eq (hp i hi).isPrime, hstep i hi]
        split_ifs with hEq
        · rw [ENat.toNat_add (by simp) (hfinK' i hi), ENat.toNat_one, Nat.cast_add, Nat.cast_one, add_comm]
        · rw [zero_add, add_zero]
      refine ⟨fun i hi => by
        rw [hstep i hi]; split_ifs
        · exact WithTop.add_ne_top.mpr ⟨WithTop.coe_ne_top, hfinK' i hi⟩
        · rw [zero_add]; exact hfinK' i hi, ?_⟩
      have hind : (∑ i ∈ T, if Q = C i then mass6 D Q S else 0) ≤ mass6 D Q S := by
        by_cases hex : ∃ i ∈ T, Q = C i
        · obtain ⟨i, hi, he⟩ := hex
          rw [Finset.sum_eq_single_of_mem i hi, ite_eq_left he]
          intro j hj hji; exact ite_eq_right fun hjQ => hji (hinj hj hi (hjQ.symm.trans he))
        · rw [Finset.sum_eq_zero fun i hi => ite_eq_right fun h => hex ⟨i, hi, h⟩]; exact hDQ
      calc
        _ = (∑ i ∈ T, (weight6_poly K' (C i) : ℚ) * mass6 D (C i) S) +
            (∑ i ∈ T, if Q = C i then mass6 D Q S else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [hwt i hi, add_mul]; split_ifs with he
          · rw [← he, one_mul]
          · rw [zero_mul]
        _ ≤ mass6 D K' S + mass6 D Q S := add_le_add hbdK' hind
        _ = mass6 D K S := (mass6_step D (hJ.mono hJK) hann).symm
  obtain ⟨hfin, hbd⟩ := hbudget J le_rfl
  refine le_trans (Finset.sum_le_sum fun a ha => ?_) hbd
  have hw : w a ≤ weight6_poly J (C a) := by
    rw [weight6_poly_eq (hp a ha).isPrime]
    exact ENat.toNat_le_toNat (h a ha).choose_spec (hfin a ha)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hw) (mass6_nonneg D (C a) S (hJ.mono (hp a ha).le))

theorem divisor_poly6 (D : Bounds6) (P : Ideal Poly6) (S : Finset (Fin 6)) (i : Fin 6)
    (hP : P.IsPrime) (hi : i ∉ S) (hdim : Bound6 P (S.card + 1))
    (f : Poly6) (hf : Size6 f (D.c i) (D.b i)) (hprop : f ∉ P)
    {ι : Type*} (T : Finset ι) (C : ι → Ideal Poly6) (w : ι → ℕ)
    (hinj : Set.InjOn C (T : Set ι))
    (hcomp : ∀ a ∈ T, ∃ hm : (P ⊔ Ideal.span {f}).IsMinimalPrime (C a),
      (w a : ℕ∞) ≤ localLength (R := Poly6) (P ⊔ Ideal.span {f}) (C a) hm.isPrime) :
    (∑ a ∈ T, (w a : ℚ) * mass6 D (C a) S) ≤ mass6 D P (insert i S) := by
  have := hP
  have hr : IsLeftRegular (Ideal.Quotient.mk P f) :=
    IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hprop)
  exact (cycleComparison_poly6 D (P ⊔ Ideal.span {f}) S (after_section6 hr hdim) T C w hinj hcomp).trans
    (cut_mass6 D P S i hi hdim f hf hr)

theorem one_le_localLength6 {J P : Ideal Poly6} (h : J.IsMinimalPrime P) :
    (1 : ℕ∞) ≤ localLength (R := Poly6) J P h.isPrime := by
  have := h.isPrime
  let A := Localization.AtPrime P
  have hne : J.map (algebraMap Poly6 A) ≠ ⊤ := by
    have hle := Ideal.map_mono (f := algebraMap Poly6 A) h.le
    rw [IsLocalization.AtPrime.map_eq_maximalIdeal P A] at hle
    exact ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal A).ne_top hle
  have : Nontrivial (A ⧸ J.map (algebraMap Poly6 A)) := Ideal.Quotient.nontrivial_iff.mpr hne
  exact Order.one_le_iff_ne_zero.mpr Module.length_pos.ne'

theorem mass6_bot (D : Bounds6) : mass6 D (⊥ : Ideal Poly6) Finset.univ = area6 D := by
  unfold mass6 geo6 area6
  rw [Ideal.map_bot]
  exact md6_bot_eq_I6 D.c D.valid D.b

/-! #### Point Mass (`mass6_point6`) and Curve Mass (`mass6_locus6_curve`) -/

private lemma quotient_image_finrank6_pub {F R S : Type*} [Field F] [CommRing R] [CommRing S]
    [Algebra F R] [Algebra F S] (V : Submodule F R) (I : Ideal R) (J : Ideal S)
    (φ : R →ₐ[F] S) (hle : I ≤ J.comap φ) (hmem : ∀ x ∈ V, φ x ∈ J → x ∈ I) :
    Module.finrank F (V.map (Ideal.Quotient.mkₐ F I).toLinearMap) =
    Module.finrank F ((V.map φ.toLinearMap).map (Ideal.Quotient.mkₐ F J).toLinearMap) := by
  let ψ : (R ⧸ I) →ₐ[F] (S ⧸ J) := Ideal.quotientMapₐ J φ hle
  have hmap : (V.map (Ideal.Quotient.mkₐ F I).toLinearMap).map ψ.toLinearMap =
      (V.map φ.toLinearMap).map (Ideal.Quotient.mkₐ F J).toLinearMap := by
    ext y; simp [Submodule.mem_map, ψ]
  rw [← hmap]
  have hinj : Function.Injective (ψ.toLinearMap.domRestrict (V.map (Ideal.Quotient.mkₐ F I).toLinearMap)) := by
    rintro ⟨_, ⟨x1, hx1, rfl⟩⟩ ⟨_, ⟨x2, hx2, rfl⟩⟩ heq
    apply Subtype.ext
    change Ideal.Quotient.mk I x1 = Ideal.Quotient.mk I x2
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    apply hmem (x1 - x2) (V.sub_mem hx1 hx2)
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub, sub_eq_zero]; exact heq
  have heq := (LinearEquiv.ofInjective _ hinj).finrank_eq
  rwa [LinearMap.range_domRestrict] at heq

private lemma affine_image_gen_pub {F σ : Type*} [Field F] (S : Set (σ →₀ ℕ)) (h0 : 0 ∈ S) (n : ℕ) :
    (MvPolynomial.restrictTotalDegree S F n).map (MvPolynomial.monomialMap F S).toLinearMap =
      MvPolynomial.restrictSupport F (n • S) := by
  apply le_antisymm
  · rintro _ ⟨a, ha, rfl⟩
    exact MvPolynomial.monomialMap_mem_restrictSupport_nsmul h0 ((MvPolynomial.mem_restrictTotalDegree S n a).mp ha)
  · rw [MvPolynomial.restrictSupport_eq_span, Submodule.span_le]
    rintro _ ⟨m, hm, rfl⟩
    have hex : ∀ (k : ℕ) {m : σ →₀ ℕ}, m ∈ k • S →
        ∃ a : MvPolynomial S F, a.totalDegree ≤ k ∧
          MvPolynomial.monomialMap F S a = MvPolynomial.monomial m 1 := by
      intro k; induction k with
      | zero => intro m hm; rw [zero_smul, Set.mem_zero] at hm; subst hm; exact ⟨1, by simp, by simp⟩
      | succ k ih =>
        intro m hm; rw [succ_nsmul] at hm; rcases hm with ⟨a, ha, b, hb, rfl⟩
        obtain ⟨p, hp, hpm⟩ := ih ha
        refine ⟨p * MvPolynomial.X ⟨b, hb⟩, (MvPolynomial.totalDegree_mul _ _).trans
          (by simpa using Nat.add_le_add_right hp 1), ?_⟩
        rw [map_mul, hpm, MvPolynomial.monomialMap_X, MvPolynomial.monomial_mul_monomial, one_mul]
    obtain ⟨a, ha, ham⟩ := hex n hm
    exact ⟨a, (MvPolynomial.mem_restrictTotalDegree S n a).mpr ha, ham⟩

theorem mass6_point6 (D : Bounds6) (z : Poly5s) (x : Fin 5 → BaseField) :
    mass6 D (locus6 z (pointKer5 x)) ∅ = 1 := by
  unfold mass6 md6 mixedDegree6
  simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty,
    Nat.sub_self, pow_zero, one_mul, div_one]
  let S := diagonalExponents6 (layers6 D.c D.b) (positiveDiagonal6 ∅)
  let ev6 : GeoJets6 →ₐ[GeoField] GeoField :=
    MvPolynomial.aeval (fun i => algebraMap BaseField GeoField (lifted6 z x i))
  have hker : geo6 (locus6 z (pointKer5 x)) = RingHom.ker ev6.toRingHom := by
    let P := locus6 z (pointKer5 x)
    have hPmax : P.IsMaximal := by
      have he : P = RingHom.ker ((MvPolynomial.eval x).comp (Polynomial.evalRingHom z)) := by
        ext f; rw [mem_locus6, pointKer5, RingHom.mem_ker, RingHom.mem_ker]; rfl
      rw [he]
      have hsurj : Function.Surjective ((MvPolynomial.eval x).comp (Polynomial.evalRingHom z)) := fun c =>
        ⟨Polynomial.C (MvPolynomial.C c), by simp⟩
      exact RingHom.ker_isMaximal_of_surjective _ hsurj
    have hle : geo6 P ≤ RingHom.ker ev6.toRingHom := by
      rw [geo6, Ideal.map_le_iff_le_comap]
      intro f hf
      rw [Ideal.mem_comap, RingHom.mem_ker]
      have hev : ev6 (up6 f) = algebraMap BaseField GeoField (MvPolynomial.eval (lifted6 z x) (pack6 BaseField f)) := by
        rw [up6_eq_send6_pack6, send6]
        change MvPolynomial.eval (fun i => algebraMap BaseField GeoField (lifted6 z x i))
          (MvPolynomial.map (algebraMap BaseField GeoField) (pack6 BaseField f)) = _
        rw [MvPolynomial.eval_map]
        exact (MvPolynomial.hom_eval₂ (pack6 BaseField f) (RingHom.id BaseField)
          (algebraMap BaseField GeoField) (lifted6 z x)).symm
      change ev6 (up6 f) = 0
      rw [hev, packed_evaluation6]
      have hf0 : MvPolynomial.eval x (Polynomial.eval z f) = 0 := by
        simpa [P, mem_locus6, pointKer5, RingHom.mem_ker] using hf
      rw [hf0, map_zero]
    have hge : RingHom.ker ev6.toRingHom ≤ geo6 P := by
      have hgen : ∀ i : Fin 6, MvPolynomial.X i - MvPolynomial.C (algebraMap BaseField GeoField (lifted6 z x i)) ∈ geo6 P := by
        intro i
        let qi : Poly6 := (pack6 BaseField).symm (MvPolynomial.X i - MvPolynomial.C (lifted6 z x i))
        have hqi : qi ∈ P := by
          rw [← mem_pack6, AlgEquiv.apply_symm_apply, in_locus6_pointKer5, map_sub, MvPolynomial.eval_X,
            MvPolynomial.eval_C, sub_self]
        have hup : up6 qi = MvPolynomial.X i - MvPolynomial.C (algebraMap BaseField GeoField (lifted6 z x i)) := by
          rw [up6_eq_send6_pack6, AlgEquiv.apply_symm_apply, send6, map_sub, MvPolynomial.map_X, MvPolynomial.map_C]
        rw [← hup]; exact Ideal.mem_map_of_mem _ hqi
      have hlin : ∀ q : GeoJets6, q - MvPolynomial.C (ev6 q) ∈ geo6 P := fun q => by
        induction q using MvPolynomial.induction_on with
        | C c => simp [ev6]
        | add a b ha hb =>
          rw [map_add, map_add, show a + b - (MvPolynomial.C (ev6 a) + MvPolynomial.C (ev6 b)) =
            (a - MvPolynomial.C (ev6 a)) + (b - MvPolynomial.C (ev6 b)) by ring]
          exact Ideal.add_mem _ ha hb
        | mul_X a i ha =>
          rw [map_mul, MvPolynomial.aeval_X, map_mul,
            show a * MvPolynomial.X i - MvPolynomial.C (ev6 a) * MvPolynomial.C (algebraMap BaseField GeoField (lifted6 z x i)) =
              (a - MvPolynomial.C (ev6 a)) * MvPolynomial.X i +
              MvPolynomial.C (ev6 a) * (MvPolynomial.X i - MvPolynomial.C (algebraMap BaseField GeoField (lifted6 z x i))) by ring]
          exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_left _ _ (hgen i))
      intro p hp
      have hp0 : ev6 p = 0 := hp
      simpa [hp0] using hlin p
    exact le_antisymm hle hge
  have h0S : (0 : Exponent6) ∈ S := ⟨fun _ _ => 0, fun i _ => zero_mem_layers6 D.c D.b i, by simp⟩
  have hfn : ∀ N : ℕ, MvPolynomial.affineHilbertFunction
      ((geo6 (locus6 z (pointKer5 x))).comap (MvPolynomial.monomialMap GeoField S)) N = 1 := fun N => by
    change Module.finrank GeoField ((MvPolynomial.restrictTotalDegree S GeoField N).map
      (Ideal.Quotient.mkₐ GeoField _).toLinearMap) = 1
    rw [quotient_image_finrank6_pub _ _ (geo6 (locus6 z (pointKer5 x))) (MvPolynomial.monomialMap GeoField S)
      le_rfl (fun _ _ h => h), affine_image_gen_pub (F := GeoField) S h0S N, hker]
    have hev_img : (MvPolynomial.restrictSupport GeoField (N • S)).map ev6.toLinearMap = ⊤ := by
      rw [eq_top_iff]; intro c _
      refine ⟨MvPolynomial.C c, ?_, by simp [ev6]⟩
      rw [MvPolynomial.C_eq_smul_one]
      have h0N : (0 : Exponent6) ∈ N • S := by
        induction N with | zero => simp | succ k ih => rw [succ_nsmul]; simpa using Set.add_mem_add ih h0S
      exact Submodule.smul_mem _ c ((MvPolynomial.monomial_mem_restrictSupport GeoField).mpr (Or.inl h0N))
    let ψ : (GeoJets6 ⧸ RingHom.ker ev6.toRingHom) →ₗ[GeoField] GeoField :=
      Submodule.liftQ ((RingHom.ker ev6.toRingHom).restrictScalars GeoField) ev6.toLinearMap (fun _ hx => hx)
    have hψ_inj : Function.Injective ψ := by
      rw [← LinearMap.ker_eq_bot]; apply LinearMap.ker_eq_bot'.mpr
      intro y hy; obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hy
    let W := (MvPolynomial.restrictSupport GeoField (N • S)).map
        (Ideal.Quotient.mkₐ GeoField (RingHom.ker ev6.toRingHom)).toLinearMap
    have hmap : W.map ψ = (MvPolynomial.restrictSupport GeoField (N • S)).map ev6.toLinearMap := by
      rw [← Submodule.map_comp]; rfl
    have hfr := (LinearEquiv.ofInjective (ψ.domRestrict W) (hψ_inj.comp Subtype.val_injective)).finrank_eq
    rw [LinearMap.range_domRestrict, hmap, hev_img, finrank_top, Module.finrank_self] at hfr
    exact hfr
  have hpoly : MvPolynomial.affineHilbertPolynomial
      ((geo6 (locus6 z (pointKer5 x))).comap (MvPolynomial.monomialMap GeoField S)) = 1 :=
    (MvPolynomial.eq_affineHilbertPolynomial_of_eval_eq (N₀ := 0) fun N _ => by simp [hfn N]).symm
  rw [hpoly]; simp

lemma mass6_mark6 {h A_fam : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A_fam M Γ) (D : Bounds6) (γ : K) :
    mass6 D (mark6 M F γ) ∅ = 1 := by
  rw [mark6_eq_locus6]; exact mass6_point6 D parameter5 (jetPoint5 M F γ)

private lemma exists_represents6_pub (B : Family6) [∀ i, Finite (B i)] (P : Ideal GeoJets6) :
    ∃ p : Form6, Represents6 p (fun t => gradedHilbert6 (slot6 B) (gradedIdeal6 B P) t) := by
  let σ := Generator6 B
  let s := slot6 B
  let J := gradedIdeal6 B P
  have hJ : J.IsHomogeneous (piece6 s) := gradedIdeal6_homogeneous B P
  let _ := Fintype.ofFinite σ
  let _ : LinearOrder σ := LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  let m : MonomialOrder σ := MonomialOrder.degLex
  have hrank : ∀ (A : Finset (σ →₀ ℕ)), (∀ a, a ∈ m.standardExponents J ↔ a ∈ K1_13_6_2_3_2.outside A) →
      ∀ t : Grade6, (gradedHilbert6 s J t : ℚ) = K1_13_6_2_3_2.sliceCount s A (fun j => t j) := by
    intro A hIA t
    have hw_eq : ∀ a : σ →₀ ℕ,
        Finsupp.weight (K1_13_6_2_3_2.step ∘ s) a = (fun j => t j) ↔ Finsupp.weight (slotWeight6 s) a = t := by
      intro a; constructor
      · intro h; ext j; have hj := congrFun h j
        simpa [Finsupp.weight_apply, Finsupp.sum, Finsupp.finsetSum_apply, slotWeight6, unitGrade6,
          K1_13_6_2_3_2.step, Pi.single_apply, Finsupp.single_apply, eq_comm] using hj
      · intro h; funext j; have hj := congrArg (fun g : Grade6 => g j) h
        simpa [Finsupp.weight_apply, Finsupp.sum, Finsupp.finsetSum_apply, slotWeight6, unitGrade6,
          K1_13_6_2_3_2.step, Pi.single_apply, Finsupp.single_apply, eq_comm] using hj
    have hset : {a | a ∈ K1_13_6_2_3_2.outside A ∧ Finsupp.weight (K1_13_6_2_3_2.step ∘ s) a = (fun j => t j)} =
        {a ∈ m.standardExponents J | Finsupp.weight (slotWeight6 s) a = t} := by
      ext a; simp only [Set.mem_ofPred_eq, hIA, hw_eq]
    rw [K1_13_6_2_3_2.sliceCount, hset]; congr 1
    let S := MvPolynomial.restrictSupport GeoField {a ∈ m.standardExponents J | Finsupp.weight (slotWeight6 s) a = t}
    let T := (piece6 s t).map (Ideal.Quotient.mkₐ GeoField J).toLinearMap
    let Lf : S →ₗ[GeoField] T :=
      ((Ideal.Quotient.mkₐ GeoField J).toLinearMap.domRestrict S).codRestrict T fun z =>
        ⟨z.val, fun _ he => (z.property (MvPolynomial.mem_support_iff.mpr he)).2, rfl⟩
    have hinj : Function.Injective Lf := fun x y h => Subtype.ext <|
      m.eq_of_mem_standardSpace_of_sub_mem (fun _ ha => (x.property ha).1)
        (fun _ ha => (y.property ha).1) (Ideal.Quotient.eq.mp (congrArg Subtype.val h))
    have hsurj : Function.Surjective Lf := fun y => by
      obtain ⟨b, hb, hby⟩ := y.property
      obtain ⟨q, hq, hbq, _⟩ := m.exists_mem_standardSpace_sub_mem J b
      let r := MvPolynomial.weightedHomogeneousComponent (slotWeight6 s) t q
      have hr : r ∈ S := fun a ha => by
        have hw := MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous (R := GeoField) (w := slotWeight6 s) t q
        refine ⟨hq ?_, hw (MvPolynomial.mem_support_iff.mp ha)⟩
        change a ∈ (MvPolynomial.weightedHomogeneousComponent (slotWeight6 s) t q).support at ha
        rw [MvPolynomial.support_weightedHomogeneousComponent] at ha
        exact (Finset.mem_filter.mp ha).1
      have hbr : b - r ∈ J := by
        have hc := MvPolynomial.weightedHomogeneousComponent_mem_of_mem _ _ hJ hbq t
        rwa [map_sub, MvPolynomial.weightedHomogeneousComponent_eq_self (show b.IsWeightedHomogeneous (slotWeight6 s) t from hb)] at hc
      exact ⟨⟨r, hr⟩, Subtype.ext ((Ideal.Quotient.eq.mpr hbr).symm.trans hby)⟩
    let e := LinearEquiv.ofBijective Lf ⟨hinj, hsurj⟩
    change Module.finrank GeoField T = _
    rw [← e.finrank_eq, Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport GeoField _),
      Nat.card_coe_set_eq]
  obtain ⟨A, hA⟩ := m.exists_finset_standardExponents_iff J
  have h0sub : K1_13_6_2_3_2.outside ({0} : Finset (σ →₀ ℕ)) ⊆ K1_13_6_2_3_2.outside A := fun a ha =>
    (ha 0 (Finset.mem_singleton_self 0) (zero_le (a := a))).elim
  have hz0 : ∀ a, K1_13_6_2_3_2.sliceCount s ({0} : Finset (σ →₀ ℕ)) a = 0 := fun a => by
    have hemp : {e : σ →₀ ℕ | e ∈ K1_13_6_2_3_2.outside ({0} : Finset (σ →₀ ℕ)) ∧
        Finsupp.weight (K1_13_6_2_3_2.step ∘ s) e = a} = ∅ := by
      ext e; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro he; exact (he 0 (Finset.mem_singleton_self 0) (zero_le (a := e))).elim
    rw [K1_13_6_2_3_2.sliceCount, hemp, Set.ncard_empty, Nat.cast_zero]
  obtain ⟨⟨p, hp⟩, _⟩ := K1_13_6_2_3_2_1.proof s A {0} h0sub
  obtain ⟨a0, ha0⟩ := Filter.eventually_atTop.mp (hp.mono fun a ha => by simpa [hz0 a] using ha)
  refine ⟨p, Finset.univ.sup a0, fun t ht => ?_⟩
  dsimp only; rw [hrank A hA t]
  exact ha0 (fun j => t j) fun j => (Finset.le_sup (Finset.mem_univ j)).trans (ht j)

private lemma gradedHilbert6_curve_linear_pub (B : Family6) [∀ i, Finite (B i)] (h0 : ∀ i, 0 ∈ B i)
    (P : Ideal GeoJets6) (hdim : DimLE6 P 1) :
    ∃ (N0 : ℕ) (a : ℚ) (d : Fin 6 → ℚ),
      (∀ i : Fin 6, mixedDegree6 6 B P {i} = d i / 6) ∧
      ∀ t : Grade6, (∀ j, N0 ≤ t j) →
        (Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField (diagonalExponents6 B t)).map
          (Ideal.Quotient.mkₐ GeoField P).toLinearMap) : ℚ) = a + ∑ j : Fin 6, d j * (t j : ℚ) := by
  obtain ⟨p, hp⟩ := exists_represents6_pub B P
  have hline_eval (q : Form6) (t : Grade6) (N : ℕ) :
      (line6 t q).eval (N : ℚ) = MvPolynomial.eval (fun j => ((N • t) j : ℚ)) q := by
    let Lh := (Polynomial.evalRingHom (N : ℚ)).comp (line6 t)
    let Rh := MvPolynomial.eval (fun j => ((N • t) j : ℚ))
    have h : Lh = Rh := by ext j <;> simp [Lh, Rh, line6, Finsupp.smul_apply, Nat.cast_mul, mul_comm]
    exact DFunLike.congr_fun h q
  have hline_coeff (q : Form6) (t : Grade6) (d : ℕ) :
      (line6 t q).coeff d = MvPolynomial.eval (fun j => (t j : ℚ)) (MvPolynomial.homogeneousComponent d q) := by
    induction q using MvPolynomial.induction_on' with
    | monomial a r =>
      have hm : line6 t (MvPolynomial.monomial a r) =
          Polynomial.C (MvPolynomial.eval (fun j => (t j : ℚ)) (MvPolynomial.monomial a r)) *
            Polynomial.X ^ a.degree := by
        simp only [line6, MvPolynomial.eval₂Hom_monomial, MvPolynomial.eval_monomial, Finsupp.prod,
          mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, Finset.prod_pow_eq_pow_sum,
          Finsupp.degree_apply]; rw [← mul_assoc, ← map_mul]
      rw [hm, Polynomial.coeff_C_mul_X_pow]
      by_cases h : a.degree = d
      · subst d; simp [MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_monomial r rfl)]
      · simp [Ne.symm h, MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_monomial r rfl)]
    | add q1 q2 h1 h2 => simp [map_add, h1, h2]
  have hdeg : p.totalDegree ≤ 1 := by
    refine Finset.sup_le fun a ha => ?_
    by_contra! hda
    have hline_deg : ∀ t : Grade6, (∀ j, 0 < t j) → (line6 t p).natDegree ≤ 1 := fun t ht => by
      obtain ⟨N0, hN0⟩ := hp
      have heq : line6 t p = MvPolynomial.affineHilbertPolynomial (diagonalIdeal6 B P t) := by
        refine MvPolynomial.eq_affineHilbertPolynomial_of_eval_eq (N₀ := N0) fun N hN => ?_
        rw [hline_eval, hN0 _ fun j => hN.trans (Nat.le_mul_of_pos_right N (ht j))]
        dsimp only; rw [diagonal_hilbert6 B h0]
      rw [heq]; exact diagonal_degree_le6_pub B P t hdim
    have hh : MvPolynomial.homogeneousComponent a.degree p = 0 := by
      let s : Fin 6 → Set ℚ := fun _ => Set.range fun n : ℕ => ((1 + n : ℕ) : ℚ)
      refine MvPolynomial.funext_set s (fun _ => Set.infinite_range_of_injective fun u v huv =>
        Nat.add_left_cancel (Nat.cast_injective huv)) ?_
      intro x hx
      choose n hn using fun j => hx j (Set.mem_univ j)
      let t : Grade6 := Finsupp.equivFunOnFinite.symm fun j => 1 + n j
      have hx' : (fun j => (t j : ℚ)) = x := funext hn
      rw [← hx', map_zero, ← hline_coeff]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt ((hline_deg t fun j => by change 0 < 1 + n j; omega).trans_lt hda)
    have hcoeff := congrArg (fun q : Form6 => q.coeff a) hh
    simp [MvPolynomial.coeff_homogeneousComponent, Finsupp.degree_apply] at hcoeff
    exact (MvPolynomial.mem_support_iff.mp ha) hcoeff
  obtain ⟨N0, hN0⟩ := hp
  refine ⟨N0, p.coeff 0, fun i => p.coeff (unitGrade6 i), fun i => ?_, fun t ht => ?_⟩
  · rw [mixedDegree6_eq 6 B h0 P {i} ⟨N0, hN0⟩]; simp [squarefree6, unitGrade6]
  · have hev := hN0 t ht
    dsimp only at hev
    have htag : gradedHilbert6 (slot6 B) (gradedIdeal6 B P) t =
        Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField (diagonalExponents6 B t)).map
          (Ideal.Quotient.mkₐ GeoField P).toLinearMap) := by
      have h1 := diagonal_hilbert6 B h0 P t 1
      rw [one_smul] at h1; rw [h1]
      change Module.finrank GeoField ((MvPolynomial.restrictTotalDegree (diagonalExponents6 B t) GeoField 1).map
        (Ideal.Quotient.mkₐ GeoField (P.comap (MvPolynomial.monomialMap GeoField (diagonalExponents6 B t)))).toLinearMap) = _
      rw [quotient_image_finrank6_pub _ _ P (MvPolynomial.monomialMap GeoField _) le_rfl (fun _ _ h => h),
        affine_image_gen_pub (F := GeoField) (diagonalExponents6 B t)
          ⟨fun _ _ => 0, fun i _ => h0 i, by simp⟩ 1, one_nsmul]
    rw [← htag, ← hev]
    have hp_lin : p = MvPolynomial.C (p.coeff 0) + ∑ j : Fin 6, MvPolynomial.C (p.coeff (unitGrade6 j)) * MvPolynomial.X j := by
      ext m
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C, MvPolynomial.coeff_sum]
      by_cases hm0 : m = 0
      · subst hm0; simp [unitGrade6, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      · by_cases hm1 : m.degree = 1
        · obtain ⟨j, rfl⟩ : ∃ j : Fin 6, m = unitGrade6 j := by
            obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hm0
            have hmj : 1 ≤ m j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
            refine ⟨j, ?_⟩
            ext k; by_cases hkj : k = j
            · subst hkj
              have hle : m k ≤ m.degree := by
                rw [Finsupp.degree_eq_sum]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
              simp [unitGrade6]; omega
            · have hsum : m j + m k ≤ m.degree := by
                rw [Finsupp.degree_eq_sum]
                have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x : Fin 6 => m x)
                  (Finset.subset_univ ({j, k} : Finset (Fin 6))) (fun _ _ _ => Nat.zero_le _)
                rw [Finset.sum_pair (Ne.symm hkj)] at hle; exact hle
              simp [unitGrade6, Ne.symm hkj]; omega
          rw [ite_eq_right (Ne.symm hm0), zero_add]
          rw [Finset.sum_eq_single j]
          · simp [unitGrade6, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
          · intro k _ hkj
            rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
              show unitGrade6 j = Finsupp.single j 1 from rfl, ite_eq_right
              (fun h => hkj ((Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)).mp h)), mul_zero]
          · intro h; exact (h (Finset.mem_univ j)).elim
        · have hge2 : 1 < m.degree := by
            have hpos : 0 < m.degree := by
              obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hm0
              have hmj : 0 < m j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
              rw [Finsupp.degree_eq_sum]
              exact hmj.trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
            omega
          have hpm0 : p.coeff m = 0 := MvPolynomial.coeff_eq_zero_of_totalDegree_lt (hdeg.trans_lt hge2)
          rw [hpm0, ite_eq_right (Ne.symm hm0), zero_add, Finset.sum_eq_zero]
          intro j _
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
          have hne : m ≠ unitGrade6 j := fun h => by
            have : m.degree = 1 := by rw [h, unitGrade6, Finsupp.degree_single]
            exact hm1 this
          rw [ite_eq_right (fun h => hne h.symm), mul_zero]
    conv_lhs => rw [hp_lin]
    simp [map_add, map_sum, map_mul]

private lemma proj65_monomial_eq_zero_of_ne_zero {d : Exponent6} (r : GeoField)
    (hd5 : d (5 : Fin 6) ≠ 0) : proj65 (MvPolynomial.monomial d r) = 0 := by
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
  have hprod0 : ∏ x ∈ d.support, proj65 (MvPolynomial.X x ^ d x) = 0 :=
    Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hd5) (by rw [map_pow, proj65_X_last, zero_pow hd5])
  rw [hprod0, mul_zero]

private lemma rankQ6_locus6_eq_ext6 (C : Ideal Poly5s) (z : Poly5s) {A : Set Exponent6}
    (ha : ∀ m ∈ A, m (5 : Fin 6) = 0) :
    Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField A).map
        (Ideal.Quotient.mkₐ GeoField (geo6 (locus6 z C))).toLinearMap) =
    Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField A).map
        (Ideal.Quotient.mkₐ GeoField (ext6 C)).toLinearMap) := by
  let S := MvPolynomial.restrictSupport GeoField A
  let φ := (Ideal.Quotient.mkₐ GeoField (geo6 (locus6 z C))).toLinearMap.comp S.subtype
  let ψ := (Ideal.Quotient.mkₐ GeoField (ext6 C)).toLinearMap.comp S.subtype
  have hground_lift : ∀ u : S, MvPolynomial.rename Fin.castSucc (proj65 (u : GeoJets6)) = (u : GeoJets6) := by
    intro u
    ext m
    by_cases hm5 : m (5 : Fin 6) = 0
    · let m5 : Fin 5 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => m i.castSucc
      have hm_eq : emb56Exp m5 = m := by
        ext i; refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [emb56Exp_apply_last]; exact hm5.symm
        · rw [emb56Exp_apply_castSucc]; simp [m5]
      rw [← hm_eq]
      change (MvPolynomial.rename Fin.castSucc (proj65 (u : GeoJets6))).coeff (Finsupp.mapDomain Fin.castSucc m5) = _
      rw [MvPolynomial.coeff_rename_mapDomain _ (Fin.castSucc_injective 5)]
      have hpr : (proj65 (u : GeoJets6)).coeff m5 = (u : GeoJets6).coeff (emb56Exp m5) := by
        induction (u : GeoJets6) using MvPolynomial.induction_on' with
        | monomial d r =>
          by_cases hd5 : d (5 : Fin 6) = 0
          · let d5 : Fin 5 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => d i.castSucc
            have hd_eq : emb56Exp d5 = d := by
              ext i; refine Fin.lastCases ?_ (fun j => ?_) i
              · rw [emb56Exp_apply_last]; exact hd5.symm
              · rw [emb56Exp_apply_castSucc]; simp [d5]
            rw [← hd_eq]
            have hmon : MvPolynomial.monomial (emb56Exp d5) r =
                MvPolynomial.rename Fin.castSucc (MvPolynomial.monomial d5 r) := by
              rw [MvPolynomial.rename_monomial]; rfl
            rw [hmon, proj65_rename]
            conv_rhs => rw [← hmon]
            rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
            by_cases hdm : d5 = m5
            · rw [hdm]; simp
            · have hne : emb56Exp d5 ≠ emb56Exp m5 := fun h => hdm (by
                ext i; have := congrArg (fun g : Exponent6 => g i.castSucc) h
                simpa [emb56Exp_apply_castSucc] using this)
              simp [hdm, hne]
          · have hpr0 := proj65_monomial_eq_zero_of_ne_zero r hd5
            have hne : d ≠ emb56Exp m5 := fun h => hd5 (by rw [h]; exact emb56Exp_apply_last m5)
            rw [hpr0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_monomial,
              ite_eq_right hne]
        | add a b ha' hb' => simp [map_add, ha', hb']
      exact hpr
    · have hu0 : (u : GeoJets6).coeff m = 0 := by
        by_contra hne
        exact hm5 (ha m (u.property (MvPolynomial.mem_support_iff.mpr hne)))
      rw [hu0]
      change (MvPolynomial.rename Fin.castSucc (proj65 (u : GeoJets6))).coeff m = 0
      rw [MvPolynomial.coeff_rename_eq_zero]
      intro d hd; exfalso; apply hm5
      rw [← hd, Finsupp.mapDomain_of_notMem_range]
      rintro ⟨j, hj⟩; exact Fin.castSucc_ne_last j hj
  have hmem_geo_iff : ∀ g : Geo5, MvPolynomial.rename Fin.castSucc g ∈ geo6 (locus6 z C) ↔
      g ∈ C.map (MvPolynomial.map (algebraMap BaseField GeoField)) := by
    intro g
    let g5s := C.map (MvPolynomial.map (algebraMap BaseField GeoField))
    let zG : Geo5 := MvPolynomial.map (algebraMap BaseField GeoField) z
    let sec : Ideal (Polynomial Geo5) := g5s.map Polynomial.C ⊔ Ideal.span {Polynomial.X - Polynomial.C zG}
    have hgeo_loc : geo6 (locus6 z C) = sec.map (pack6 GeoField).toRingHom := by
      rw [locus6_eq, geo6_sup_span, sectionIdeal6, Ideal.map_sup, Ideal.map_span, Set.image_singleton]
      have hCmap : (C.map Polynomial.C).map up6 = (g5s.map Polynomial.C).map (pack6 GeoField).toRingHom := by
        rw [Ideal.map_map, Ideal.map_map, Ideal.map_map]
        congr 1; apply RingHom.ext; intro f
        change up6 (Polynomial.C f) = pack6 GeoField (Polynomial.C (MvPolynomial.map (algebraMap BaseField GeoField) f))
        rw [up6, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, pack6_C]; rfl
      have hGmap : up6 (graph6 z) = pack6 GeoField (Polynomial.X - Polynomial.C zG) := by
        rw [graph6, map_sub, map_sub, up6, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
          Polynomial.eval₂_C, pack6_X, pack6_C]; rfl
      rw [geo6, hCmap, hGmap]; rfl
    have hsec_C : Polynomial.C g ∈ sec ↔ g ∈ g5s := by
      constructor
      · intro hg
        have hle : sec ≤ g5s.comap (Polynomial.evalRingHom zG) := sup_le
          (Ideal.map_le_iff_le_comap.mpr fun q hq => by simpa [Ideal.mem_comap] using hq)
          (by rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]; simp)
        simpa [Ideal.mem_comap] using hle hg
      · exact fun hg => Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hg)
    rw [← pack6_C (F := GeoField) g, hgeo_loc]
    have hpack_mem : pack6 GeoField (Polynomial.C g) ∈ sec.map (pack6 GeoField).toRingHom ↔ Polynomial.C g ∈ sec := by
      refine ⟨fun h => ?_, fun h => Ideal.mem_map_of_mem _ h⟩
      have h1 := Ideal.mem_map_of_mem (pack6 GeoField).symm.toRingHom h
      rw [Ideal.map_map, show (pack6 GeoField).symm.toRingHom.comp (pack6 GeoField).toRingHom = RingHom.id _ from
        RingHom.ext fun x => (pack6 GeoField).symm_apply_apply x, Ideal.map_id] at h1
      exact (pack6 GeoField).symm_apply_apply (Polynomial.C g) ▸ h1
    exact hpack_mem.trans hsec_C
  have hk : LinearMap.ker φ = LinearMap.ker ψ := by
    ext u
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    change Ideal.Quotient.mk (geo6 (locus6 z C)) (u : GeoJets6) = 0 ↔
      Ideal.Quotient.mk (ext6 C) (u : GeoJets6) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem, mem_ext6_iff,
      ← hground_lift u, hmem_geo_iff, proj65_rename]
  have he := φ.quotKerEquivRange.symm.trans ((Submodule.quotEquivOfEq _ _ hk).trans ψ.quotKerEquivRange)
  have hh := he.finrank_eq
  unfold φ ψ at hh
  rw [LinearMap.range_comp, LinearMap.range_comp, Submodule.range_subtype] at hh
  exact hh

private lemma slope_le_of_ev {x y a b : ℚ} (N : ℕ) (h : ∀ n : ℕ, N ≤ n → a + x * n ≤ b + y * n) :
    x ≤ y := by
  by_contra! hh
  obtain ⟨m, hm⟩ := exists_nat_gt ((b - a) / (x - y))
  have hm' := (div_lt_iff₀ (sub_pos.mpr hh)).mp hm
  have hn := h (max N m) (le_max_left _ _)
  have hp : (m : ℚ) ≤ (max N m : ℕ) := Nat.cast_le.mpr (le_max_right _ _)
  linarith [mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hh.le)]

private lemma sum_nsmul_Support5BJ6 {ι : Type*} (s : Finset ι) (w : ι → ℕ) (cs : ι → Class5)
    (hcs : ∀ i ∈ s, Chamber5 (cs i).1) :
    (∑ i ∈ s, (w i) • Support5BJ6 (scaleClass5 6 (cs i))) =
      Support5BJ6 (scaleClass5 6 ((∑ i ∈ s, w i * (cs i).1.1, ∑ i ∈ s, w i * (cs i).1.2.1,
        ∑ i ∈ s, w i * (cs i).1.2.2.1, ∑ i ∈ s, w i * (cs i).1.2.2.2), ∑ i ∈ s, w i * (cs i).2)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    ext k; simp only [Set.mem_zero, Support5BJ6, scaleClass5, scaleCap5, mul_zero,
      Koala7065.Bezout5Cap.Support5BJ_zero]
    exact ⟨fun h0 => ⟨0, rfl, by rw [h0]; exact map_zero emb56Exp⟩,
      fun ⟨a, ha, h0⟩ => by rw [← h0, ha]; exact map_zero emb56Exp⟩
  | insert i s hi ih =>
    have hi_ch := hcs i (Finset.mem_insert_self i s)
    have hs_ch : ∀ j ∈ s, Chamber5 (cs j).1 := fun j hj => hcs j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, ih hs_ch, Support5BJ6_nsmul_scale6 hi_ch]
    have hcs_sum : Chamber5 (∑ j ∈ s, w j * (cs j).1.1, ∑ j ∈ s, w j * (cs j).1.2.1,
        ∑ j ∈ s, w j * (cs j).1.2.2.1, ∑ j ∈ s, w j * (cs j).1.2.2.2) :=
      Finset.sum_le_sum fun j hj => Nat.mul_le_mul_left _ (hs_ch j hj)
    rw [Support5BJ6_add_scale6 (chamber5_scale hi_ch _) hcs_sum]
    congr 2; simp only [addClass5, addCap5, scaleClass5, scaleCap5, Finset.sum_insert hi]

theorem mass6_locus6_curve (D : Bounds6) {C : Ideal Poly5s} (z : Poly5s)
    (hd : DimLE5 C 1) (hl : Bound6 (locus6 z C) 1)
    (hB : 3 ≤ (D.c 0).1.1 + (D.c 1).1.1 + (D.c 2).1.1 + (D.c 3).1.1)
    (hJ : 3 ≤ (D.c 0).1.2.1 + (D.c 1).1.2.1 + (D.c 2).1.2.1 + (D.c 3).1.2.1)
    (hA : 1 ≤ (D.c 0).2 + (D.c 1).2 + (D.c 2).2 + (D.c 3).2) :
    curveDeg5 C (D.c 4) ≤ mass6 D (locus6 z C) {4} := by
  let cs5 : Fin 5 → Class5 := ![D.c 4, D.c 0, D.c 1, D.c 2, D.c 3]
  have hcs5 : ∀ j : Fin 5, Chamber5 (cs5 j).1 := fun j => by
    fin_cases j <;> [exact D.valid 4; exact D.valid 0; exact D.valid 1; exact D.valid 2; exact D.valid 3]
  have herase (f : Fin 5 → ℕ) : ∑ j ∈ Finset.univ.erase (0 : Fin 5), f j = f 1 + f 2 + f 3 + f 4 := by
    have h := Finset.add_sum_erase Finset.univ f (Finset.mem_univ (0 : Fin 5))
    rw [Fin.sum_univ_five] at h; omega
  have hcovB : 3 ≤ ∑ j ∈ Finset.univ.erase (0 : Fin 5), (cs5 j).1.1 := by rw [herase]; simpa [cs5] using hB
  have hcovJ : 3 ≤ ∑ j ∈ Finset.univ.erase (0 : Fin 5), (cs5 j).1.2.1 := by rw [herase]; simpa [cs5] using hJ
  have hcovA : 1 ≤ ∑ j ∈ Finset.univ.erase (0 : Fin 5), (cs5 j).2 := by rw [herase]; simpa [cs5] using hA
  obtain ⟨N1, a1, x, hx, hlin1⟩ := gradedHilbert6_curve_linear_pub (family5 cs5) (zero_mem_family5 cs5) (ext6 C) hd
  obtain ⟨N2, a2, y, hy, hlin2⟩ := gradedHilbert6_curve_linear_pub (layers6 D.c D.b) (zero_mem_layers6 D.c D.b) (geo6 (locus6 z C)) hl
  have hcurv : curveDeg5 C (D.c 4) = x 0 / 6 := by
    have h1 := mixedDeg5_curve_eq_curveDeg5_at hd hcs5 (i := 0) hcovB hcovJ hcovA
    change curveDeg5 C (cs5 0) = _
    rw [← h1, mixedDeg5, Finset.image_singleton]
    exact hx 0
  have hmass : mass6 D (locus6 z C) {4} = y 4 / 6 := hy 4
  rw [hcurv, hmass]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  let M0 := max N1 N2
  refine slope_le_of_ev (a := x 1 * M0 + x 2 * M0 + x 3 * M0 + x 4 * M0 + x 5 * M0)
    (b := a2 - a1 + y 0 * M0 + y 1 * M0 + y 2 * M0 + y 3 * M0 + y 5 * M0) M0 fun n hn => ?_
  let ts : Grade6 := Finsupp.equivFunOnFinite.symm ![n, M0, M0, M0, M0, M0]
  let tt : Grade6 := Finsupp.equivFunOnFinite.symm ![M0, M0, M0, M0, n, M0]
  have hts : ∀ j, N1 ≤ ts j := fun j => by fin_cases j <;> simp [ts] <;> omega
  have htt : ∀ j, N2 ≤ tt j := fun j => by fin_cases j <;> simp [tt] <;> omega
  have hA_fin : Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField
      (diagonalExponents6 (family5 cs5) ts)).map (Ideal.Quotient.mkₐ GeoField (ext6 C)).toLinearMap) ≤
      Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField
      (diagonalExponents6 (layers6 D.c D.b) tt)).map (Ideal.Quotient.mkₐ GeoField (geo6 (locus6 z C))).toLinearMap) := by
    let S0 : Set Exponent6 := {m ∈ diagonalExponents6 (family5 cs5) ts | m (5 : Fin 6) = 0}
    have hS0_eq : (MvPolynomial.restrictSupport GeoField (diagonalExponents6 (family5 cs5) ts)).map
        (Ideal.Quotient.mkₐ GeoField (ext6 C)).toLinearMap =
        (MvPolynomial.restrictSupport GeoField S0).map (Ideal.Quotient.mkₐ GeoField (ext6 C)).toLinearMap := by
      apply le_antisymm
      · rintro _ ⟨p, hp, rfl⟩
        let p0 : GeoJets6 := ∑ m ∈ p.support.filter (fun m => m (5 : Fin 6) = 0), MvPolynomial.monomial m (p.coeff m)
        refine ⟨p0, ?_, ?_⟩
        · intro m hm
          obtain ⟨k, hk, hmk⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
          have hkm : m = k := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmk)
          subst hkm
          exact ⟨hp (Finset.mem_filter.mp hk).1, (Finset.mem_filter.mp hk).2⟩
        · change Ideal.Quotient.mk (ext6 C) p0 = Ideal.Quotient.mk (ext6 C) p
          rw [eq_comm, Ideal.Quotient.eq]
          have hdiff : p - p0 = ∑ m ∈ p.support.filter (fun m => m (5 : Fin 6) ≠ 0), MvPolynomial.monomial m (p.coeff m) := by
            conv_lhs => rw [p.as_sum]
            rw [sub_eq_iff_eq_add, add_comm, Finset.sum_filter_add_sum_filter_not]
          rw [hdiff]
          refine Ideal.sum_mem _ fun m hm => ?_
          have hm5 : m (5 : Fin 6) ≠ 0 := (Finset.mem_filter.mp hm).2
          rw [mem_ext6_iff, proj65_monomial_eq_zero_of_ne_zero _ hm5]
          exact Ideal.zero_mem _
      · exact Submodule.map_mono (MvPolynomial.restrictSupport_mono _ fun _ hm => hm.1)
    have hS0_sub : S0 ⊆ diagonalExponents6 (layers6 D.c D.b) tt := by
      intro m ⟨hm, hm5⟩
      have hsum_f5 : diagonalExponents6 (family5 cs5) ts =
          Support5BJ6 (scaleClass5 6 (sumClass5 cs5 fun i => ts i.castSucc)) + (ts (Fin.last 5)) • lastSlotSet6 := by
        rw [diagonal_sum6, Fin.sum_univ_castSucc]
        congr 1; simpa [family5, sumClass5] using
          sum_nsmul_Support5BJ6 Finset.univ (fun i : Fin 5 => ts i.castSucc) cs5 (fun i _ => hcs5 i)
      have hsum_l6 : diagonalExponents6 (layers6 D.c D.b) tt =
          Support5BJ6 (scaleClass5 6
            ((∑ i : Fin 6, tt i * (D.c i).1.1, ∑ i : Fin 6, tt i * (D.c i).1.2.1,
              ∑ i : Fin 6, tt i * (D.c i).1.2.2.1, ∑ i : Fin 6, tt i * (D.c i).1.2.2.2),
             ∑ i : Fin 6, tt i * (D.c i).2)) + (6 * ∑ i : Fin 6, tt i * D.b i) • lastSlotSet6 := by
        rw [diagonal_sum6]
        have hsp : (∑ i : Fin 6, (tt i) • layers6 D.c D.b i) =
            (∑ i : Fin 6, (tt i) • Support5BJ6 (scaleClass5 6 (D.c i))) +
            (∑ i : Fin 6, (tt i * (6 * D.b i)) • lastSlotSet6) := by
          have ht1 (i : Fin 6) : (tt i) • layers6 D.c D.b i =
              (tt i) • Support5BJ6 (scaleClass5 6 (D.c i)) + (tt i * (6 * D.b i)) • lastSlotSet6 := by
            simp only [layers6, nsmul_add, ← mul_nsmul]; rw [mul_comm (6 * D.b i)]
          simp_rw [ht1]; clear * -; simp only [Fin.sum_univ_six]; ac_rfl
        rw [hsp]; congr 1
        · exact sum_nsmul_Support5BJ6 Finset.univ (fun i : Fin 6 => tt i) D.c (fun i _ => D.valid i)
        · rw [Finset.mul_sum]
          have hl6 : ∀ s : Finset (Fin 6), (∑ i ∈ s, (tt i * (6 * D.b i)) • lastSlotSet6) =
              (∑ i ∈ s, 6 * (tt i * D.b i)) • lastSlotSet6 := by
            intro s; induction s using Finset.induction_on with
            | empty => simp
            | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ih, ← add_nsmul]; congr 1; ring
          exact hl6 Finset.univ
      rw [hsum_f5] at hm
      obtain ⟨_, ⟨a5, ha5, rfl⟩, b6, hb6, rfl⟩ := hm
      have hb6_0 : b6 = 0 := by
        obtain ⟨j, _, rfl⟩ := (Koala7065.Bezout5Cap.mem_nsmul_lastSlotSet6_iff _ _).mp hb6
        have hj0 : j = 0 := by
          have := hm5
          change emb56Exp a5 (Fin.last 5) + Finsupp.single (Fin.last 5) j (Fin.last 5) = 0 at this
          rw [emb56Exp_apply_last, Finsupp.single_eq_same, zero_add] at this; exact this
        subst hj0; simp
      subst hb6_0; change emb56Exp a5 + 0 ∈ _; rw [hsum_l6]
      refine Set.add_mem_add ?_ (zero_mem_nsmul_lastSlotSet6 _)
      refine Support5BJ6_mono ?_ ⟨a5, ha5, rfl⟩
      have hts0 : ts (Fin.castSucc 0) = n := rfl
      have hts1 : ts (Fin.castSucc 1) = M0 := rfl
      have hts2 : ts (Fin.castSucc 2) = M0 := rfl
      have hts3 : ts (Fin.castSucc 3) = M0 := rfl
      have hts4 : ts (Fin.castSucc 4) = M0 := rfl
      simp only [leClass5, leCap5, scaleClass5, scaleCap5, sumClass5, Fin.sum_univ_five, Fin.sum_univ_six,
        cs5, hts0, hts1, hts2, hts3, hts4, tt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Finsupp.equivFunOnFinite_symm_apply_apply]
      refine ⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩
    have hfin_mono : Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField S0).map
        (Ideal.Quotient.mkₐ GeoField (geo6 (locus6 z C))).toLinearMap) ≤
        Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField (diagonalExponents6 (layers6 D.c D.b) tt)).map
          (Ideal.Quotient.mkₐ GeoField (geo6 (locus6 z C))).toLinearMap) := by
      have : Finite (diagonalExponents6 (layers6 D.c D.b) tt) := by
        let _ := Fintype.ofFinite (Generator6 (layers6 D.c D.b))
        have hfin_l : ∀ i, (layers6 D.c D.b i).Finite := fun i => Set.toFinite _
        have hfin_d : (diagonalExponents6 (layers6 D.c D.b) tt).Finite := by
          rw [diagonal_sum6]
          have : ∀ s : Finset (Fin 6), (∑ i ∈ s, (tt i) • layers6 D.c D.b i).Finite := by
            intro s; induction s using Finset.induction_on with
            | empty => simp
            | insert i s hi ih =>
              rw [Finset.sum_insert hi]
              have hns : ((tt i) • layers6 D.c D.b i).Finite := by
                induction (tt i) with
                | zero => simp
                | succ k ihk => rw [succ_nsmul]; exact ihk.add (hfin_l i)
              exact hns.add ih
          exact this Finset.univ
        exact hfin_d.to_subtype
      let _ := Fintype.ofFinite (diagonalExponents6 (layers6 D.c D.b) tt)
      have hV : Module.Finite GeoField (MvPolynomial.restrictSupport GeoField (diagonalExponents6 (layers6 D.c D.b) tt)) :=
        Module.Finite.of_basis (MvPolynomial.basisRestrictSupport GeoField _)
      exact Submodule.finrank_mono (Submodule.map_mono (MvPolynomial.restrictSupport_mono GeoField hS0_sub))
    rw [hS0_eq, ← rankQ6_locus6_eq_ext6 C z (A := S0) fun _ hm => hm.2]
    exact hfin_mono
  have h1 := hlin1 ts hts
  have h2 := hlin2 tt htt
  have hQ : a1 + ∑ j : Fin 6, x j * (ts j : ℚ) ≤ a2 + ∑ j : Fin 6, y j * (tt j : ℚ) := by
    rw [← h1, ← h2]; exact_mod_cast hA_fin
  simp only [Fin.sum_univ_six, ts, tt, Finsupp.equivFunOnFinite_symm_apply_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hQ
  linarith


end
end Koala7065.QuadPoolHasse

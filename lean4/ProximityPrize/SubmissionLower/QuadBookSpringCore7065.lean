import ProximityPrize.SubmissionLower.Bezoutian3Cap7000
import ProximityPrize.SubmissionLower.QuadSlim7065

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

/-!
# Field-Agnostic and `Wider r`-Agnostic Spring Staircase Core (`QuadBookSpringCore7065.lean`)

Provides the field-agnostic Noether-normalization staircase bound (`Reduces`, `normal`, `Generates`,
`Free`, `Strip`, `small_degree`, `Rise`, `stair`, `wide`, `twice`, `Estimate`, `room_lower`,
`count_bound`) and its `Wider r` quotient bridge (`quotient_powers`, `base`, `base_fg`, `base_size`,
`base_generate`, `base_rise`) for Order-3 `Poly4Z` isolation in `QuadBookSpring7065.lean`.
-/

namespace Koala7065.QuadBookSpring

noncomputable section

open Finset Module
open scoped Pointwise Classical IntermediateField

/-! ### Section 1: Filtration Noether Normalization (`Reduces`, `Binary`, `normal`) -/

section FieldCore

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
variable {V U W : Submodule K E} {x y t : E} {m d n : ℕ}

/-- A step of Noether normalization for the degree filtration. -/
def Reduces (V U : Submodule K E) : Prop :=
  U ≤ V ∧ ∃ d : ℕ, V ^ (d + 1) ≤ U * V ^ d

lemma Reduces.refl (V : Submodule K E) : Reduces V V :=
  ⟨le_rfl, 0, by simp⟩

lemma Reduces.powers (h : Reduces V U) :
    ∃ d : ℕ, ∀ m : ℕ, V ^ (m + d) ≤ U ^ m * V ^ d := by
  obtain ⟨d, hd⟩ := h.2
  refine ⟨d, ?_⟩
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, pow_succ, pow_succ, mul_assoc]
    exact le_trans (mul_le_mul_left ih V) (by
      rw [mul_assoc, ← pow_succ]
      exact mul_le_mul_right hd _)

lemma Reduces.trans (h : Reduces V U) (g : Reduces U W) : Reduces V W := by
  obtain ⟨d, hd⟩ := h.powers
  obtain ⟨b, hb⟩ := g.2
  refine ⟨g.1.trans h.1, b + d, ?_⟩
  rw [show b + d + 1 = b + 1 + d by omega, pow_add _ b d]
  apply (hd _).trans
  calc
    _ ≤ W * U ^ b * V ^ d := mul_le_mul_left hb _
    _ ≤ W * V ^ b * V ^ d := mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' h.1 _) _) _
    _ = _ := mul_assoc ..

lemma Reduces.join (h : Reduces V U) (W : Submodule K E) :
    Reduces (V ⊔ W) (U ⊔ W) := by
  obtain ⟨d, hd⟩ := h.2
  have hh (n : ℕ) : (V ⊔ W) ^ (n + 1) ≤ V ^ (n + 1) ⊔ W * (V ⊔ W) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' _ (n + 1), Submodule.sup_mul, pow_succ' V]
      apply sup_le _ le_sup_right
      refine (mul_le_mul_right ih V).trans ?_
      rw [Submodule.mul_sup]
      apply sup_le le_sup_left
      rw [mul_left_comm]
      apply le_sup_of_le_right
      rw [pow_succ' (V ⊔ W) n]
      exact mul_le_mul_right (mul_le_mul_left (show V ≤ V ⊔ W from le_sup_left) _) _
  refine ⟨sup_le_sup h.1 le_rfl, d, (hh d).trans ?_⟩
  rw [Submodule.sup_mul]
  exact sup_le_sup (hd.trans (mul_le_mul_right (pow_le_pow_left' le_sup_left d) U)) le_rfl

abbrev line (K : Type*) {E : Type*} [Field K] [Field E] [Algebra K E] (x : E) :=
  (1 : Submodule K E) ⊔ K ∙ x

lemma in_line (x : E) : x ∈ line K x :=
  (le_sup_right : K ∙ x ≤ line K x) (Submodule.mem_span_singleton_self _)

lemma line_le : line K x ≤ V ↔ 1 ∈ V ∧ x ∈ V := by
  rw [line, sup_le_iff, Submodule.one_le, Submodule.span_singleton_le_iff_mem]

open MvPolynomial in
def Binary (K : Type*) {E : Type*} [Field K] [Field E] [Algebra K E] (x y : E) :=
  ∃ f : MvPolynomial (Fin 2) K, f ≠ 0 ∧ aeval ![x, y] f = 0

open MvPolynomial in
theorem binary_of_finite (z : E) [FiniteDimensional K⟮z⟯ E] (x y : E) :
    Binary K x y := by
  have : Algebra.IsAlgebraic (Algebra.adjoin K ({z} : Set E)) E :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp (inferInstance : Algebra.IsAlgebraic K⟮z⟯ E)
  have h := Algebra.IsAlgebraic.trdeg_le_cardinalMk K ({z} : Set E)
  rw [Cardinal.mk_singleton] at h
  by_contra hh
  have hi : AlgebraicIndependent K ![x, y] := by
    rw [algebraicIndependent_iff]
    exact fun p hp => by_contra fun hn => hh ⟨p, hn, hp⟩
  have := hi.lift_cardinalMk_le_trdeg.trans (Cardinal.lift_le.mpr h)
  simp at this

abbrev Bexp := Fin 2 →₀ ℕ
def size2 (i : Bexp) := i 0 + i 1

def cone (f : MvPolynomial (Fin 2) K) (d : ℕ) : Polynomial K :=
  ∑ i ∈ f.support, if size2 i = d then Polynomial.C (f.coeff i) * Polynomial.X ^ (i 0) else 0

lemma cone_ne {f : MvPolynomial (Fin 2) K} {i : Bexp} (hi : i ∈ f.support) :
    cone f (size2 i) ≠ 0 := by
  intro hm
  have he := congrArg (fun z => (z : Polynomial K).coeff (i 0)) hm
  rw [cone, Polynomial.finsetSum_coeff, Polynomial.coeff_zero,
    Finset.sum_eq_single_of_mem i hi] at he
  · rw [ite_eq_left rfl, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl] at he
    exact MvPolynomial.mem_support_iff.mp hi he
  · intro j hj hji
    split
    next hs =>
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right]
      intro h
      apply hji
      unfold size2 at hs
      ext t
      fin_cases t
      · exact h.symm
      · change j 1 = i 1
        omega
    exact Polynomial.coeff_zero _

open MvPolynomial in
lemma evaluate {f : MvPolynomial (Fin 2) K} (hf : aeval ![x, y] f = 0) :
    (∑ i ∈ f.support, f.coeff i • (x ^ (i 0) * y ^ (i 1))) = 0 := by
  rw [f.as_sum, map_sum] at hf
  refine (sum_congr rfl (g := fun i => (aeval ![x, y]) (monomial i (f.coeff i))) ?_).trans hf
  intro i _
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp [Algebra.smul_def]

lemma higher (h1 : 1 ∈ V) (hm : m ≤ n) : V ^ m ≤ V ^ n :=
  pow_le_pow_right' (Submodule.one_le.mpr h1) hm

lemma unit_product (h1 : 1 ∈ U) : V ≤ U * V := by
  simpa using mul_le_mul_left (Submodule.one_le.mpr h1) V

lemma term_in (hx : x ∈ V) (hy : y ∈ V) (h : m + n = d) :
    x ^ m * y ^ n ∈ V ^ d := by
  rw [← h, pow_add]
  exact Submodule.mul_mem_mul (V.pow_mem_pow hx _) (V.pow_mem_pow hy _)

lemma head_diff (hx : x ∈ V) (hy : y ∈ V) {c : K} (hu : x - c • y ∈ U)
    (a b : ℕ) :
    x ^ a * y ^ b - c ^ a • y ^ (a + b) ∈ U * V ^ (a + b - 1) := by
  induction a generalizing b with
  | zero => simp
  | succ a ih =>
    have h : (x - c • y) * (x ^ a * y ^ b) ∈ U * V ^ (a + 1 + b - 1) := by
      rw [show a + 1 + b - 1 = a + b by omega]
      exact Submodule.mul_mem_mul hu (term_in hx hy rfl)
    have hw := Submodule.add_mem _ h (Submodule.smul_mem (U * V ^ (a + 1 + b - 1)) c (by
      rw [show a + 1 + b - 1 = a + (b + 1) - 1 by omega]
      exact ih (b + 1)))
    convert hw using 1
    simp only [Algebra.smul_def, map_pow, map_mul, pow_succ, pow_add]
    ring

lemma pure_pow (n : ℕ) (y : E) :
    (K ∙ y) ^ n = K ∙ y ^ n := by rw [Submodule.span_pow, Set.singleton_pow]

lemma join_pow {R S : Submodule K E} (n : ℕ) :
    (R ⊔ S) ^ (n + 1) ≤ R * (R ⊔ S) ^ n ⊔ S ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' _ (n + 1), Submodule.sup_mul, pow_succ' S]
    apply sup_le le_sup_left
    refine (mul_le_mul_right ih S).trans ?_
    rw [Submodule.mul_sup]
    apply sup_le _ le_sup_right
    rw [mul_left_comm]
    apply le_sup_of_le_left
    rw [pow_succ' (R ⊔ S) n]
    exact mul_le_mul_right (mul_le_mul_left (show S ≤ R ⊔ S from le_sup_right) _) _

lemma pair_step (c : K) (d : ℕ) (h : y ^ d ∈ line K (x - c • y) * (line K x ⊔ K ∙ y) ^ (d - 1))
    (hd : 0 < d) : Reduces (line K x ⊔ K ∙ y) (line K (x - c • y)) := by
  have he : line K x ⊔ K ∙ y = line K (x - c • y) ⊔ K ∙ y := by
    have hm (u : E) : y ∈ line K u ⊔ K ∙ y :=
      (le_sup_right : K ∙ y ≤ line K u ⊔ K ∙ y) (Submodule.mem_span_singleton_self _)
    have hu (u : E) : u ∈ line K u ⊔ K ∙ y :=
      (le_sup_left : line K u ≤ line K u ⊔ K ∙ y) (in_line u)
    apply le_antisymm <;> refine sup_le (line_le.mpr
      ⟨Submodule.one_le.mp (le_sup_left.trans le_sup_left), ?_⟩) le_sup_right
    · simpa using Submodule.add_mem _ (hu (x - c • y)) (Submodule.smul_mem _ c (hm _))
    exact Submodule.sub_mem _ (hu x) (Submodule.smul_mem _ c (hm x))
  rw [he] at h ⊢
  refine ⟨le_sup_left, d - 1, (join_pow _).trans (sup_le le_rfl ?_)⟩
  rw [pure_pow, Nat.sub_add_cancel hd, Submodule.span_singleton_le_iff_mem]
  exact h

lemma cost_term {f : MvPolynomial (Fin 2) K} (hx : x ∈ V) (hy : y ∈ V) (hv : 1 ∈ V) (hu : 1 ∈ U)
    {c : K} (ht : x - c • y ∈ U) {i : Bexp} (hs : size2 i ≤ d) :
    f.coeff i • (x ^ (i 0) * y ^ (i 1)) -
      Polynomial.eval c (if size2 i = d then
        Polynomial.C (f.coeff i) * Polynomial.X ^ (i 0) else 0) • y ^ d ∈ U * V ^ (d - 1) := by
  by_cases h : size2 i = d
  · rw [← h, ite_eq_left rfl, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, mul_smul, ← smul_sub]
    exact Submodule.smul_mem _ _ (head_diff hx hy ht _ _)
  rw [ite_eq_right h, Polynomial.eval_zero, zero_smul, sub_zero]
  exact (unit_product hu) ((higher hv (show size2 i ≤ d - 1 by omega))
    (Submodule.smul_mem _ _ (term_in hx hy rfl)))

open MvPolynomial in
lemma cone_power {f : MvPolynomial (Fin 2) K} (hf : aeval ![x, y] f = 0)
    (hd : ∀ i ∈ f.support, size2 i ≤ d)
    {c : K} (hn : (cone f d).eval c ≠ 0) :
    y ^ d ∈ line K (x - c • y) * (line K x ⊔ K ∙ y) ^ (d - 1) := by
  let V := line K x ⊔ K ∙ y
  let U := line K (x - c • y)
  have hx : x ∈ V := (le_sup_left : line K x ≤ V) (in_line x)
  have hy : y ∈ V := (le_sup_right : K ∙ y ≤ V) (Submodule.mem_span_singleton_self _)
  have h1 : 1 ∈ V := Submodule.one_le.mp (le_sup_left.trans le_sup_left)
  have h2 : 1 ∈ U := Submodule.one_le.mp le_sup_left
  apply (Submodule.smul_mem_iff _ hn).mp
  apply (Submodule.neg_mem_iff _).mp
  rw [← zero_sub, ← evaluate hf, cone, Polynomial.eval_finsetSum, Finset.sum_smul, ← sum_sub_distrib]
  exact Submodule.sum_mem _ (fun i hi => cost_term hx hy h1 h2 (in_line _) (hd i hi))

open MvPolynomial Filter in
lemma Binary.reduce (h : Binary K x y) : ∀ᶠ c : K in cofinite,
    Reduces (line K x ⊔ K ∙ y) (line K (x - c • y)) := by
  obtain ⟨f, hf, he⟩ := h
  obtain ⟨i, hi, hs⟩ := exists_max_image f.support size2 (support_nonempty.mpr hf)
  have hd : 0 < size2 i := by
    by_contra! hz
    have ht : f.totalDegree = 0 := by
      refine (totalDegree_eq_zero_iff _ _).mpr ?_
      intro j hj t
      have h1 := (hs j hj).trans hz
      unfold size2 at h1
      fin_cases t
      · change j 0 = 0
        omega
      change j 1 = 0
      omega
    have hc := totalDegree_eq_zero_iff_eq_C.mp ht
    rw [hc, aeval_C, map_eq_zero] at he
    exact hf (by rw [hc, he, map_zero])
  have hr : ∀ᶠ c : K in cofinite, ¬ (cone f (size2 i)).IsRoot c :=
    mem_cofinite.mpr ((Polynomial.finite_setOfPred_isRoot (cone_ne hi)).subset
      (fun _ hn => not_not.mp hn))
  exact hr.mono fun c hc => pair_step c (size2 i) (cone_power he hs hc) hd

open Filter IntermediateField in
lemma same_cut [Infinite K] (F : IntermediateField K E) [Finite (IntermediateField F E)]
    (h : Binary K x y) :
    ∃ c : K, Reduces (line K x ⊔ K ∙ y) (line K (x - c • y)) ∧
      ∀ L : IntermediateField K E, F ≤ L → x - c • y ∈ L → x ∈ L ∧ y ∈ L := by
  let I := fun c : K => IntermediateField.adjoin F ({x - c • y} : Set E)
  let S := {c : K | Reduces (line K x ⊔ K ∙ y) (line K (x - c • y))}
  have hS : S.Infinite := by
    intro hn
    have hco : Sᶜ.Finite := mem_cofinite.mp h.reduce
    exact Set.infinite_univ (by simpa using hn.union hco)
  obtain ⟨c, hc, a, _, hne, hI⟩ := hS.exists_ne_map_eq_of_mapsTo
    (Set.mapsTo_univ I S) Set.finite_univ
  refine ⟨c, hc, ?_⟩
  intro L hL h1
  let J : IntermediateField F E := IntermediateField.extendScalars hL
  have h2 : x - a • y ∈ J := by
    have hl : I c ≤ J := IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr h1)
    rw [hI] at hl
    exact hl (IntermediateField.mem_adjoin_simple_self _ _)
  change x - a • y ∈ L at h2
  have h3 := L.sub_mem h2 h1
  rw [sub_sub_sub_cancel_left, ← sub_smul] at h3
  have hy := L.smul_mem h3 (x := (c - a)⁻¹)
  rw [inv_smul_smul₀ (sub_ne_zero.mpr hne)] at hy
  exact ⟨by simpa using L.add_mem h1 (L.smul_mem hy (x := c)), hy⟩

def Includes (V : Submodule K E) (L : IntermediateField K E) := V ≤ L.toSubalgebra.toSubmodule

lemma inc_one (L : IntermediateField K E) : Includes (1 : Submodule K E) L :=
  Submodule.one_le.mpr L.one_mem

lemma inc_span (L : IntermediateField K E) (hx : x ∈ L) : Includes (K ∙ x) L :=
  (Submodule.span_singleton_le_iff_mem ..).mpr hx

open IntermediateField in
theorem normal [Infinite K] {z : E} [FiniteDimensional K⟮z⟯ E] [Finite (IntermediateField K⟮z⟯ E)]
    (hV : V.FG) :
    ∃ t : E, Reduces (1 ⊔ V) (line K t) ∧
      ∀ L : IntermediateField K E, z ∈ L → t ∈ L → Includes (1 ⊔ V) L := by
  induction V, hV using Submodule.fg_induction with
  | singleton x =>
    exact ⟨x, Reduces.refl _, fun L _ hx => sup_le (inc_one L) (inc_span L hx)⟩
  | sup V U _ _ ih jh =>
    obtain ⟨x, hx, ix⟩ := ih
    obtain ⟨y, hy, iy⟩ := jh
    obtain ⟨c, hr, hi⟩ := same_cut K⟮z⟯ (binary_of_finite (K := K) z x y)
    refine ⟨x - c • y, ?_, fun L hl hu => ?_⟩
    · have h1 := hx.join (1 ⊔ U)
      have h2 := hy.join (line K x)
      rw [sup_comm (1 ⊔ U), sup_comm (line K y)] at h2
      have h3 := h1.trans h2
      rw [show 1 ⊔ V ⊔ (1 ⊔ U) = 1 ⊔ (V ⊔ U) by rw [sup_sup_sup_comm, sup_idem],
        show (line K x ⊔ line K y) = line K x ⊔ K ∙ y by
          unfold line; rw [sup_sup_sup_comm, sup_idem, sup_assoc]] at h3
      exact h3.trans hr
    · obtain ⟨h1, h2⟩ := hi L (IntermediateField.adjoin_le_iff.mpr
        (Set.singleton_subset_iff.mpr hl)) hu
      exact sup_le (inc_one L) (sup_le (le_sup_right.trans (ix L hl h1))
        (le_sup_right.trans (iy L hl h2)))

/-! ### Section 2: Stabilizer, Tiers, Flags, Strips, and Staircase Counting -/

def Generates (V : Submodule K E) : Prop :=
  ∀ L : IntermediateField K E, Includes V L → L = ⊤

def Stable {F : IntermediateField K E} (B : Submodule F E) (x : E) := ∀ u ∈ B, x * u ∈ B

lemma Stable.inv {F : IntermediateField K E} {B : Submodule F E} [FiniteDimensional F B]
    (h : Stable B x) : Stable B x⁻¹ := by
  intro u hu
  by_cases hx : x = 0
  · simp [hx]
  let L : B →ₗ[F] B := (LinearMap.mulLeft F x).restrict (p := B) (q := B) h
  have hL : Function.Injective L := by
    intro a b he
    apply Subtype.ext
    exact mul_left_cancel₀ hx (congrArg Subtype.val he)
  obtain ⟨a, ha⟩ := LinearMap.surjective_of_injective hL ⟨u, hu⟩
  have he : x * a.val = u := congrArg Subtype.val ha
  rw [← he, inv_mul_cancel_left₀ hx]
  exact a.2

def stabilizer {F : IntermediateField K E} (B : Submodule F E) [FiniteDimensional F B] :
    IntermediateField K E where
  carrier := {x | Stable B x}
  zero_mem' := fun u _ => by simp
  one_mem' := fun u hu => by simpa
  add_mem' := by
    intro x y hx hy u hu
    rw [add_mul]; exact B.add_mem (hx u hu) (hy u hu)
  mul_mem' := by
    intro x y hx hy u hu
    rw [mul_assoc]; exact hx _ (hy u hu)
  algebraMap_mem' := by
    intro c u hu
    rw [← Algebra.smul_def]
    exact B.smul_of_tower_mem c hu
  inv_mem' := fun x hx => Stable.inv hx

lemma fixed_base {F : IntermediateField K E} {B : Submodule F E} [FiniteDimensional F B] :
    F ≤ stabilizer B := by
  intro x hx u hu
  exact B.smul_mem (⟨x, hx⟩ : F) hu

lemma stable_of_basis {F : IntermediateField K E} {ι : Type*} {w : ι → E}
    (hx : ∀ i, x * w i ∈ Submodule.span F (Set.range w)) :
    Stable (Submodule.span F (Set.range w)) x := by
  intro u hu
  induction hu using Submodule.span_induction with
  | mem y hy => obtain ⟨i, rfl⟩ := hy; exact hx i
  | zero => simp
  | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
  | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hy

lemma complete_stable {F : IntermediateField K E} (hv : Generates V) {ι : Type*} [Fintype ι]
    {w : ι → E} (h1 : 1 ∈ Submodule.span F (Set.range w))
    (h : ∀ x ∈ V, ∀ i, x * w i ∈ Submodule.span F (Set.range w)) :
    FiniteDimensional F E ∧ finrank F E ≤ Fintype.card ι := by
  let B := Submodule.span F (Set.range w)
  have hf : B.FG := Submodule.fg_span (Set.finite_range w)
  have := Module.Finite.of_fg hf
  have hB : B = ⊤ := by
    have he := hv (stabilizer B) (fun x hx => stable_of_basis (h x hx))
    refine top_unique (fun x _ => ?_)
    have hx : Stable B x := show x ∈ stabilizer B from by rw [he]; exact Set.mem_univ _
    simpa only [mul_one] using hx 1 h1
  have ht : Module.Finite F E := ⟨by rwa [← hB]⟩
  refine ⟨ht, ?_⟩
  have hle : finrank F B ≤ Fintype.card ι := finrank_range_le_card w
  rwa [hB, finrank_top] at hle

lemma tiers {F : IntermediateField K E} {ι : Type*} [Fintype ι] {v : ι → E} {N : ι → ℕ}
    {w : ι → ℕ → F} (hv : LinearIndependent F v)
    (hw : ∀ i, LinearIndependent K (fun j : Fin (N i) => w i j.val)) :
    LinearIndependent K (fun i : Σ l, Fin (N l) => w i.1 i.2.val • v i.1) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fintype.sum_sigma] at hg
  have hh : ∑ i, (∑ j : Fin (N i), g ⟨i, j⟩ • w i j.val) • v i = 0 := by
    simpa only [Finset.sum_smul, smul_assoc] using hg
  have h := Fintype.linearIndependent_iff.mp hv _ hh
  rintro ⟨i, j⟩
  exact Fintype.linearIndependent_iff.mp (hw i) (fun k => g ⟨i, k⟩) (h i) j

lemma tiers_bound {F : IntermediateField K E} {ι : Type*} [Fintype ι] {v : ι → E} {N : ι → ℕ}
    {w : ι → ℕ → F} (hV : V.FG) (hv : LinearIndependent F v)
    (hw : ∀ i, LinearIndependent K (fun j : Fin (N i) => w i j.val))
    (hm : ∀ i j, j < N i → w i j • v i ∈ V) :
    ∑ i, N i ≤ finrank K V := by
  have := Module.Finite.of_fg hV
  let b : (Σ l, Fin (N l)) → V :=
    fun i => ⟨w i.1 i.2.val • v i.1, hm _ _ i.2.isLt⟩
  have h : LinearIndependent K b := LinearIndependent.of_comp V.subtype (tiers hv hw)
  simpa only [Fintype.card_sigma, Fintype.card_fin] using h.fintype_card_le_finrank

def Free (K : Type*) {E : Type*} [Field K] [Field E] [Algebra K E] (x : E) (n : ℕ) :=
  LinearIndependent K (fun i : Fin n => x ^ i.val)

lemma Free.take {a : ℕ} (h : Free K x a) (hn : n ≤ a) : Free K x n :=
  LinearIndependent.comp h (Fin.castLE hn) (Fin.castLE_injective hn)

lemma Free.lift {F : IntermediateField K E} {a : ℕ} (h : Free K x a) (w : F) (he : (w : E) = x)
    (hn : n ≤ a) : Free K w n := by
  have hy := h.take hn
  apply LinearIndependent.of_comp F.toSubalgebra.val.toLinearMap
  simpa only [Free, Function.comp_def, AlgHom.toLinearMap_apply, map_pow,
    show F.toSubalgebra.val w = x from he] using hy

theorem flag {F : IntermediateField K E} (h1 : 1 ∈ V) (hg : Generates V) (hn : n ≤ d + 1)
    (h : ¬ (FiniteDimensional F E ∧ finrank F E ≤ d)) :
    ∃ v : Fin n → E, LinearIndependent F v ∧ ∀ i, v i ∈ V ^ i.val := by
  induction n with
  | zero => exact ⟨fun _ => 0, linearIndependent_empty_type, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨w, hw, hm⟩ := ih (by omega)
    have hex : ∃ x ∈ V ^ n, x ∉ Submodule.span F (Set.range w) := by
      by_contra! hu
      have h0 : 1 ∈ Submodule.span F (Set.range w) := hu 1 (by simpa using V.pow_mem_pow h1 n)
      have hh (x : E) (hx : x ∈ V) (i : Fin n) : x * w i ∈ Submodule.span F (Set.range w) := by
        apply hu
        apply higher h1 (show i.val + 1 ≤ n from i.isLt)
        rw [pow_succ']
        exact Submodule.mul_mem_mul hx (hm i)
      obtain ⟨hf, he⟩ := complete_stable hg h0 hh
      rw [Fintype.card_fin] at he
      exact h ⟨hf, by omega⟩
    obtain ⟨x, hx, hx'⟩ := hex
    refine ⟨Fin.snoc w x, hw.finSnoc hx', ?_⟩
    intro i
    induction i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last, Fin.val_last] using hx
    | cast j => simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using hm j

def Strip (V : Submodule K E) (y : E) (j : ℕ) :=
  ∀ i ≤ j, y ^ i ∈ V

lemma Strip.one {j : ℕ} (h : Strip V y j) : 1 ∈ V := by simpa using h 0 (Nat.zero_le _)

lemma Strip.mem {j i : ℕ} (h : Strip V y j) (hi : i ≤ j * m) : y ^ i ∈ V ^ m := by
  induction m generalizing i with
  | zero =>
    have : i = 0 := by simpa using hi
    subst i
    rw [pow_zero, pow_zero]
    exact Submodule.one_le.mp le_rfl
  | succ m ih =>
    rw [Nat.mul_succ] at hi
    rw [show i = i - j + min i j by omega, pow_add y, pow_succ V]
    exact Submodule.mul_mem_mul (ih (i := i - j) (by omega)) (h _ (min_le_right i j))

lemma tier_sum (d j : ℕ) :
    2 * ∑ i : Fin (d + 1), (j * (d - i.val) + 1) = (d + 1) * (j * d + 2) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
    rw [mul_add, ih]
    ring

open IntermediateField in
theorem small_degree {j : ℕ} (hV : V.FG) (hg : Generates V) (hr : Strip V y j)
    (hf : Free K y (j * d + 1)) (hs : 2 * finrank K ↥(V ^ d : Submodule K E) < (d + 1) * (j * d + 2)) :
    FiniteDimensional K⟮y⟯ E ∧ finrank K⟮y⟯ E ≤ d := by
  by_contra h
  obtain ⟨v, hv, hm⟩ := flag hr.one hg (le_refl (d + 1)) h
  let t : K⟮y⟯ := ⟨y, mem_adjoin_simple_self K y⟩
  have hm' (i : Fin (d + 1)) (k : ℕ) (hk : k < j * (d - i.val) + 1) :
      t ^ k • v i ∈ V ^ d := by
    have hi : i.val ≤ d := by omega
    change ((↑(t ^ k) : E) * v i) ∈ V ^ d
    rw [IntermediateField.coe_pow]
    have he := Submodule.mul_mem_mul (hr.mem (Nat.le_of_lt_succ hk)) (hm i)
    rwa [← pow_add, Nat.sub_add_cancel hi] at he
  have hh := tiers_bound (N := fun i => j * (d - i.val) + 1) (w := fun _ k => t ^ k) (hV.pow _) hv
    (fun i => hf.lift t rfl (Nat.succ_le_succ (Nat.mul_le_mul_left _ (Nat.sub_le ..)))) hm'
  have hu := Nat.mul_le_mul_left 2 hh
  rw [tier_sum] at hu
  exact hs.not_ge hu

abbrev tower (K : Type*) {E : Type*} [Field K] [Field E] [Algebra K E] (x : E) (n : ℕ) :=
  Submodule.span K (Set.range fun i : Fin n => x ^ i.val)

lemma tower_mem (h : m < n) : x ^ m ∈ tower K x n :=
  Submodule.subset_span (Set.mem_range_self (f := fun i : Fin n => x ^ i.val) ⟨m, h⟩)

lemma one_tower (h : 0 < n) : 1 ∈ tower K x n := by
  simpa using tower_mem (K := K) (x := x) h

lemma Free.next {a : ℕ} (h : Free K x a) (hs : x ^ a ∉ tower K x a) : Free K x (a + 1) := by
  have he : Fin.snoc (fun i : Fin a => x ^ i.val) (x ^ a) =
      (fun i : Fin (a + 1) => x ^ i.val) := by
    funext i
    induction i using Fin.lastCases with
    | last => simp
    | cast j => simp
  rw [Free, ← he]
  exact LinearIndependent.finSnoc h hs

lemma first_dep {k : ℕ} (h : ¬ Free K x k) :
    ∃ a < k, 0 < a ∧ Free K x a ∧ x ^ a ∈ tower K x a := by
  have hex : ∃ a, ¬ Free K x a := ⟨k, h⟩
  let n := Nat.find hex
  have hk : n ≤ k := Nat.find_min' hex h
  have hn : ¬ Free K x n := Nat.find_spec hex
  have hn0 : n ≠ 0 := fun he => hn (by rw [he]; exact linearIndependent_empty_type)
  let a := n - 1
  have he : n = a + 1 := by omega
  have ha : Free K x a := not_not.mp (Nat.find_min hex (show a < n by omega))
  rw [he] at hn
  have hm : x ^ a ∈ tower K x a := by by_contra h0; exact hn (ha.next h0)
  refine ⟨a, by omega, ?_, ha, hm⟩
  by_contra! hu
  have hz : a = 0 := by omega
  have he0 : Set.range (fun i : Fin 0 => x ^ i.val) = ∅ := by
    ext z; constructor
    · rintro ⟨i, _⟩; exact Fin.elim0 i
    · simp
  rw [hz, tower, he0, Submodule.span_empty, pow_zero, Submodule.mem_bot] at hm
  exact one_ne_zero hm

lemma fixed_tower {a : ℕ} (hx : x ^ a ∈ tower K x a) (i : Fin a) :
    x * x ^ i.val ∈ tower K x a := by
  rw [← pow_succ']
  by_cases he : i.val + 1 = a
  · rwa [he]
  · exact tower_mem (by omega)

lemma line_mul {a : ℕ} (hx : x ^ a ∈ tower K x a) :
    line K x * tower K x a ≤ tower K x a := by
  rw [line, Submodule.sup_mul, one_mul]
  refine sup_le le_rfl ?_
  rw [tower, Submodule.span_mul_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨u, hu, v, ⟨i, rfl⟩, rfl⟩
  obtain rfl := Set.mem_singleton_iff.mp hu
  exact fixed_tower hx i

lemma line_bound {a : ℕ} (hx : x ^ a ∈ tower K x a) (ha : 0 < a) (n : ℕ) :
    line K x ^ n ≤ tower K x a := by
  induction n with
  | zero => rw [pow_zero]; exact Submodule.one_le.mpr (one_tower ha)
  | succ n ih =>
    rw [pow_succ']
    exact (mul_le_mul_right ih (line K x)).trans (line_mul hx)

lemma line_power (K : Type*) [Field K] [Algebra K E] (x : E) (d : ℕ) :
    line K x ^ d ≤ tower K x (d + 1) := by
  induction d with
  | zero => rw [pow_zero]; exact Submodule.one_le.mpr (one_tower (by omega))
  | succ d ih =>
    rw [pow_succ']
    refine (mul_le_mul_right ih (line K x)).trans ?_
    rw [line, Submodule.sup_mul, one_mul]
    apply sup_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact tower_mem (by omega)
    rw [tower, Submodule.span_mul_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨u, hu, v, ⟨i, rfl⟩, rfl⟩
    obtain rfl := Set.mem_singleton_iff.mp hu
    change u * u ^ i.val ∈ tower K u (d + 1 + 1)
    rw [← pow_succ']
    exact tower_mem (by omega)

lemma line_rank {ι : Type*} [Fintype ι] {w : ι → E}
    (hV : V ≤ line K x ^ d * Submodule.span K (Set.range w)) :
    finrank K V ≤ (d + 1) * Fintype.card ι := by
  let g : Fin (d + 1) × ι → E := fun i => x ^ i.1.val * w i.2
  have hs : V ≤ Submodule.span K (Set.range g) := by
    refine hV.trans ((mul_le_mul_left (line_power K x d) _).trans ?_)
    rw [tower, Submodule.span_mul_span]
    apply Submodule.span_mono
    rintro _ ⟨u, ⟨i, rfl⟩, v, ⟨j, rfl⟩, rfl⟩
    exact ⟨(i, j), rfl⟩
  have := Module.Finite.of_fg (Submodule.fg_span (R := K) (Set.finite_range g))
  exact (Submodule.finrank_mono hs).trans ((finrank_range_le_card g).trans (by simp))

lemma scaled_rank {ι : Type*} [Fintype ι] {w : ι → E} (ht : t ≠ 0)
    (hV : (K ∙ t) * V ≤ line K x ^ d * Submodule.span K (Set.range w)) :
    finrank K V ≤ (d + 1) * Fintype.card ι := by
  have h : (line K x).FG := (show Submodule.FG (1 : Submodule K E) by
      rw [Submodule.one_eq_span]; exact Submodule.fg_span (Set.finite_singleton _)).sup
        (Submodule.fg_span (Set.finite_singleton _))
  have hf := (h.pow d).mul (Submodule.fg_span (R := K) (Set.finite_range w))
  have := Module.Finite.of_fg hf
  have hm : ∀ y ∈ V, LinearMap.mulLeft K t y ∈ line K x ^ d * Submodule.span K (Set.range w) :=
    fun y hy => hV (Submodule.mem_span_singleton_mul.mpr ⟨y, hy, rfl⟩)
  let l := (LinearMap.mulLeft K t).restrict hm
  have hi : Function.Injective l := by
    intro a b he
    exact Subtype.ext (mul_left_cancel₀ ht (congrArg Subtype.val he))
  exact (LinearMap.finrank_le_finrank_of_injective hi).trans (line_rank le_rfl)

lemma line_aeval (x : E) (p : Polynomial K) (hp : p.natDegree ≤ d) :
    Polynomial.aeval x p ∈ line K x ^ d := by
  rw [Polynomial.aeval_eq_sum_range]
  apply Submodule.sum_mem
  intro i hi
  exact Submodule.smul_mem _ _ (higher (Submodule.one_le.mp le_sup_left)
    ((Nat.le_of_lt_succ (mem_range.mp hi)).trans hp) (Submodule.pow_mem_pow _ (in_line x) _))

lemma by_single {x y : E} : (K ∙ x) * (K ∙ y) = K ∙ (x * y) := by
  rw [Submodule.span_mul_span, Set.singleton_mul_singleton]

def Can (x : E) (B V : Submodule K E) : Prop :=
  ∃ (d : ℕ) (t : E), t ≠ 0 ∧ t ∈ line K x ^ d ∧ (K ∙ t) * V ≤ line K x ^ d * B

lemma Can.smaller {B : Submodule K E} (hv : Can x B V) (h : U ≤ V) : Can x B U := by
  obtain ⟨d, t, ht, hm, hv⟩ := hv
  exact ⟨d, t, ht, hm, (mul_le_mul_right h _).trans hv⟩

lemma Can.add {B : Submodule K E} (hv : Can x B V) (hu : Can x B U) : Can x B (V ⊔ U) := by
  obtain ⟨d, t, ht, hm, hv⟩ := hv
  obtain ⟨a, b, hb, hc, hu⟩ := hu
  refine ⟨d + a, t * b, mul_ne_zero ht hb, by rw [pow_add]; exact Submodule.mul_mem_mul hm hc, ?_⟩
  rw [Submodule.mul_sup, ← by_single, pow_add]
  apply sup_le
  · rw [mul_comm (K ∙ t), mul_assoc, mul_comm (line K x ^ d), mul_assoc]
    exact mul_le_mul' ((Submodule.span_singleton_le_iff_mem ..).mpr hc) hv
  · rw [mul_assoc, mul_assoc]
    exact mul_le_mul' ((Submodule.span_singleton_le_iff_mem ..).mpr hm) hu

lemma Can.start {B : Submodule K E} (hy : y ∈ B) : Can x B (K ∙ y) := by
  refine ⟨0, 1, one_ne_zero, ?_, ?_⟩
  · rw [pow_zero]; exact Submodule.one_le.mp le_rfl
  · rw [← Submodule.one_eq_span, pow_zero, one_mul, one_mul]
    exact (Submodule.span_singleton_le_iff_mem ..).mpr hy

open IntermediateField in
lemma Can.mul {B : Submodule K E} (hv : Can x B V) (ht : t ∈ K⟮x⟯) : Can x B ((K ∙ t) * V) := by
  obtain ⟨r, s, he⟩ := (mem_adjoin_simple_iff K t).mp ht
  by_cases h : Polynomial.aeval x s = 0
  · rw [he, h, div_zero, Submodule.span_zero_singleton]
    change Can x B (0 * V)
    rw [zero_mul]
    exact hv.smaller bot_le
  obtain ⟨d, b, hb, hc, hu⟩ := hv
  let a := max r.natDegree s.natDegree
  refine ⟨a + d, Polynomial.aeval x s * b, mul_ne_zero h hb, ?_, ?_⟩
  · rw [pow_add]
    exact Submodule.mul_mem_mul (line_aeval _ _ (le_max_right ..)) hc
  · have he' : Polynomial.aeval x s * t = Polynomial.aeval x r := by
      rw [he, mul_div_cancel₀ _ h]
    rw [← by_single, mul_mul_mul_comm, by_single, he', pow_add, mul_assoc]
    exact mul_le_mul' ((Submodule.span_singleton_le_iff_mem ..).mpr
      (line_aeval _ _ (show r.natDegree ≤ a from le_max_left ..))) hu

lemma Can.elt {B : Submodule K E} (hy : y ∈ Submodule.span K⟮x⟯ (B : Set E)) :
    Can x B (K ∙ y) := by
  induction hy using Submodule.span_induction with
  | mem y hy => exact Can.start hy
  | zero => exact Can.start (B.zero_mem)
  | add u v _ _ hu hv =>
    apply (hu.add hv).smaller
    exact (Submodule.span_singleton_le_iff_mem ..).mpr
      (Submodule.add_mem_sup (Submodule.mem_span_singleton_self _) (Submodule.mem_span_singleton_self _))
  | smul t u _ hu =>
    rw [IntermediateField.smul_def, smul_eq_mul, ← by_single]
    exact hu.mul t.property

lemma Can.all {B : Submodule K E} (h : Submodule.span K⟮x⟯ (B : Set E) = ⊤) (hv : V.FG) :
    Can x B V := by
  induction V, hv using Submodule.fg_induction with
  | singleton y => exact Can.elt (by rw [h]; exact Submodule.mem_top)
  | sup U V _ _ hu hv => exact hu.add hv

def size (V : Submodule K E) (d : ℕ) := finrank K ↥(V ^ d : Submodule K E)

def Rise (V : Submodule K E) (b n : ℕ) :=
  ∃ c : ℕ, ∀ i : ℕ, i * n ≤ size V (i * b + c)

lemma Rise.free {b : ℕ} (h : Rise V b n) (hn : 0 < n) (hf : V.FG) (h1 : 1 ∈ V)
    (hr : Reduces V (line K t)) (k : ℕ) : Free K t k := by
  by_contra hh
  obtain ⟨a, _, ha, _, hx⟩ := first_dep hh
  obtain ⟨c, hc⟩ := h
  obtain ⟨d, hd⟩ := hr.powers
  let W := tower K t a * V ^ d
  have : W.FG := (Submodule.fg_span (Set.finite_range _)).mul (hf.pow d)
  have := Module.Finite.of_fg this
  let i := finrank K W + 1
  have hm : V ^ (i * b + c) ≤ W :=
    (higher h1 (Nat.le_add_right _ d)).trans ((hd _).trans
      (mul_le_mul_left (line_bound hx ha _) _))
  have hle := (Nat.le_mul_of_pos_right i hn).trans ((hc i).trans (Submodule.finrank_mono hm))
  exact Nat.not_succ_le_self _ hle

lemma Rise.deg {b : ℕ} {ι : Type*} [Fintype ι] (h : Rise V b n) (hf : V.FG) (h1 : 1 ∈ V)
    (hr : Reduces V (line K t)) (w : ι → E)
    (hw : Submodule.span K⟮t⟯ (Set.range w) = ⊤) :
    n ≤ b * Fintype.card ι := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨d, hd⟩ := hr.powers
  let B := Submodule.span K (Set.range w)
  have hh : Submodule.span K⟮t⟯ (B : Set E) = ⊤ := by
    unfold B
    rwa [Submodule.span_span_of_tower]
  obtain ⟨a, x, hx, _, hx'⟩ := Can.all hh (hf.pow d)
  let r := Fintype.card ι
  let i := (c + a + 1) * r + 1
  have hm : (K ∙ x) * V ^ (i * b + c) ≤ line K t ^ (i * b + c + a) * B := by
    rw [pow_add (line K t), mul_assoc]
    have hle := (higher h1 (Nat.le_add_right (i * b + c) d)).trans (hd _)
    refine (mul_le_mul_right hle (K ∙ x)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_right hx' _
  have hle := (hc i).trans (scaled_rank (w := w) hx hm)
  by_contra! h0
  have h1' := Nat.mul_le_mul_left i (Nat.succ_le_of_lt h0)
  change i * n ≤ (i * b + c + a + 1) * r at hle
  change i * (b * r + 1) ≤ i * n at h1'
  have h2 : i * (b * r + 1) = (i * b + c + a + 1) * r + 1 := by unfold i; ring
  omega

lemma complete_power {a : ℕ} (hg : Generates V)
    (hi : ∀ L : IntermediateField K E, y ∈ L → t ∈ L → Includes V L)
    (ha : 0 < a) (hy : y ^ a ∈ tower K⟮t⟯ y a) :
    tower K⟮t⟯ y a = ⊤ := by
  let B := tower K⟮t⟯ y a
  have : FiniteDimensional K⟮t⟯ B := Module.Finite.of_fg
    (Submodule.fg_span (Set.finite_range _))
  have hs : y ∈ stabilizer B := stable_of_basis (fixed_tower hy)
  have ht : t ∈ stabilizer B := fixed_base (B := B) (IntermediateField.mem_adjoin_simple_self _ _)
  have he := hg _ (hi _ hs ht)
  refine top_unique (fun x _ => ?_)
  have hx : Stable B x := show x ∈ stabilizer B from by rw [he]; exact Set.mem_univ _
  simpa only [mul_one] using hx 1 (one_tower ha)

def stair (j : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => i / j + 1

def wide (j d a : ℕ) := ∑ i ∈ range a, (d + 1 - stair j i)

lemma stair_bounds {j i : ℕ} (hj : 0 < j) (hi : i ≤ j * d) :
    i ≤ j * stair j i ∧ stair j i ≤ d := by
  cases i with
  | zero => simp [stair]
  | succ i =>
    rw [stair]
    exact ⟨Nat.succ_le_of_lt (by
      rw [Nat.mul_comm, ← Nat.div_lt_iff_lt_mul hj]; omega),
        Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul hj).mpr (by rw [Nat.mul_comm]; exact hi))⟩

lemma stair_mono {j i k : ℕ} (h : i ≤ k) : stair j i ≤ stair j k := by
  cases i with
  | zero => simp [stair]
  | succ i =>
    cases k with
    | zero => omega
    | succ k => exact Nat.succ_le_succ (Nat.div_le_div_right (by omega))

lemma wide_step {j a : ℕ} : wide j d (a + 1) = wide j d a + (d + 1 - stair j a) :=
  Finset.sum_range_succ _ _

lemma wide_avg {j a k : ℕ} (h : a ≤ k) : a * wide j d k ≤ k * wide j d a := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have hl : a * (d + 1 - stair j k) ≤ wide j d a := by
      have he : a * (d + 1 - stair j k) = ∑ _i ∈ range a, (d + 1 - stair j k) := by simp
      rw [he]
      exact Finset.sum_le_sum (fun _ hi => Nat.sub_le_sub_left
        (stair_mono ((mem_range.mp hi).le.trans hk)) _)
    rw [wide_step, mul_add, Nat.succ_mul]
    exact Nat.add_le_add ih hl

lemma div_step {j : ℕ} (hj : 0 < j) (i : ℕ) :
    (i + 1) / j = i / j ∨ ((i + 1) / j = i / j + 1 ∧ i + 1 = j * (i / j + 1)) := by
  have h₁ := Nat.div_le_div_right (show i ≤ i + 1 by omega) (c := j)
  have h₂ := Nat.div_le_div_right (show i + 1 ≤ i + j by omega) (c := j)
  rw [Nat.add_div_right _ hj] at h₂
  rcases eq_or_ne ((i + 1) / j) (i / j) with he | he
  · exact .inl he
  have h : (i + 1) / j = i / j + 1 := by omega
  have hm := Nat.div_mul_le_self (i + 1) j
  rw [h, Nat.mul_comm] at hm
  have hlt : i < j * (i / j + 1) := by
    rw [Nat.mul_comm, ← Nat.div_lt_iff_lt_mul hj]; omega
  exact .inr ⟨h, by omega⟩

lemma wide_closed {j a : ℕ} (hj : 0 < j) (ha : a ≤ j * d) :
    2 * wide j d (a + 1) + 2 * (a / j + 1) * a =
    2 * (a + 1) * (d + 1) + j * (a / j) * (a / j + 1) := by
  induction a with
  | zero => simp [wide, stair]
  | succ a ih =>
    specialize ih (by omega)
    have hs : a / j + 1 ≤ d := (stair_bounds hj ha).2
    rw [wide_step, stair]
    have h := Nat.sub_add_cancel (show a / j + 1 ≤ d + 1 by omega)
    rcases div_step hj a with he | ⟨he, hh⟩
    · rw [he]
      nlinarith only [ih, h]
    · rw [he]
      nlinarith only [ih, h, hh]

/-- Twice the number of independent slots for `a` generators of successive costs. -/
def twice (j d a : ℕ) :=
  let x := a - 1
  let s := x / j
  2 * a * (d + 1) + j * s * (s + 1) - 2 * (s + 1) * x

lemma twice_val {j a : ℕ} (hj : 0 < j) (ha : a ≤ j * d + 1) : twice j d a = 2 * wide j d a := by
  cases a with
  | zero => simp [twice, wide]
  | succ a =>
    unfold twice
    simp only [Nat.succ_sub_one]
    rw [← wide_closed hj (by omega), Nat.add_sub_cancel]

/-- Staircase compression certificate `(j, b, m, n, d, k)`. -/
structure Estimate (j b m n d k : ℕ) : Prop where
  pos : 0 < j
  lo : 0 < k
  long : k ≤ j * d
  space : 2 * n < (d + 1) * (j * d + 2)
  high : 2 * n < twice j d (k + 1)
  low : 2 * b * k < m * twice j d k

lemma Estimate.fence {j b k a : ℕ} (h : Estimate j b m n d k) (ha : 0 < a) (hk : a ≤ k) :
    b * a < m * wide j d a := by
  have hu := h.low
  rw [twice_val h.pos (h.long.trans (Nat.le_succ _))] at hu
  have h₁ := Nat.mul_lt_mul_of_pos_left hu ha
  have h₂ := Nat.mul_le_mul_left (2 * m) (wide_avg (j := j) (d := d) hk)
  apply lt_of_mul_lt_mul_left (a := 2 * k)
  · nlinarith only [h₁, h₂]
  · exact Nat.zero_le _

theorem room_lower {j a : ℕ} (hV : V.FG) (hr : Strip V y j) (hj : 0 < j) (ht : t ∈ V)
    (hn : Free K t (d + 1)) (ha : a ≤ j * d + 1) (hy : Free K⟮t⟯ y a) :
    wide j d a ≤ size V d := by
  let x : K⟮t⟯ := ⟨t, IntermediateField.mem_adjoin_simple_self K t⟩
  have hm (i : Fin a) (l : ℕ) (hl : l < d + 1 - stair j i.val) :
      x ^ l • y ^ i.val ∈ V ^ d := by
    change ((↑(x ^ l) : E) * y ^ i.val) ∈ V ^ d
    rw [IntermediateField.coe_pow]
    have hs := stair_bounds hj (show i.val ≤ j * d by omega)
    apply higher hr.one (show l + stair j i.val ≤ d by omega)
    rw [pow_add]
    exact Submodule.mul_mem_mul (V.pow_mem_pow ht l) (hr.mem hs.1)
  have hh := tiers_bound (N := fun i : Fin a => d + 1 - stair j i.val) (w := fun _ k => x ^ k)
    (hV.pow d) hy (fun _ => hn.lift x rfl (Nat.sub_le ..)) hm
  rwa [Fin.sum_univ_eq_sum_range (fun i => d + 1 - stair j i)] at hh

open IntermediateField in
theorem count_bound {a b j k p : ℕ} [Infinite K] [CharP K p] (hp : Nat.Prime p) (hd : d < p)
    (h : Estimate j b m n d k) (hv : V.FG) (hg : Generates V)
    (hr : Strip V y j) (hf : Free K y (j * d + 1))
    (hm : 0 < m) (ha : 0 < a) (hn : a ≤ n) (hu : Rise V b (m * a)) :
    a < size V d := by
  by_contra! hh
  have hs := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (hh.trans hn)) h.space
  obtain ⟨hfd, hdeg⟩ := small_degree hv hg hr hf hs
  have : CharP K⟮y⟯ p := charP_of_injective_algebraMap (algebraMap K K⟮y⟯).injective p
  have : Algebra.IsSeparable K⟮y⟯ E :=
    Bezoutian3Cap7000.CurveK.isSeparable_of_finrank_lt_char hp (hdeg.trans_lt hd)
  have : Finite (IntermediateField K⟮y⟯ E) :=
    Field.finite_intermediateField_of_exists_primitive_element _ _ (Field.exists_primitive_element _ _)
  obtain ⟨t, ht, hi⟩ := normal (z := y) hv
  rw [sup_eq_right.mpr (Submodule.one_le.mpr hr.one)] at ht hi
  have ht' : t ∈ V := ht.1 (in_line t)
  have ht0 := hu.free (Nat.mul_pos hm ha) hv hr.one ht (d + 1)
  have hno : ¬ Free K⟮t⟯ y (k + 1) := by
    intro he
    have hl := room_lower hv hr h.pos ht' ht0 (Nat.succ_le_succ h.long) he
    have h₀ := h.high
    rw [twice_val h.pos (Nat.succ_le_succ h.long)] at h₀
    omega
  obtain ⟨r, hk, hr', he, hy⟩ := first_dep hno
  have he' := complete_power hg hi hr' hy
  have hle := hu.deg hv hr.one ht (fun i : Fin r => y ^ i.val) he'
  rw [Fintype.card_fin] at hle
  have hh' := room_lower hv hr h.pos ht' ht0 (hk.le.trans (Nat.succ_le_succ h.long)) he
  exact (h.fence hr' (Nat.le_of_lt_succ hk)).not_ge ((Nat.mul_le_mul_left m (hh'.trans hh)).trans hle)

end FieldCore

/-! ### Section 3: Dimension-Agnostic `Wider r` Quotient Bridge -/

section WiderBridge

open Koala7054.Slim (finite_thick thick_mass)
open Koala7054.Slim.Wide (Wider)
open Koala7000.IsolatedJet22J (RatZ)
open MvPolynomial

variable {r b m d : ℕ} {J Q : Ideal (Wider r)}

lemma qterm (J : Ideal (Wider r)) (a : Fin r →₀ ℕ) (k : RatZ) :
    ∀ d, (monomial a k).totalDegree ≤ d →
      Ideal.Quotient.mk J (monomial a k) ∈ quotientDegreeLE J 1 ^ d := by
  have h1 : 1 ∈ quotientDegreeLE J 1 := mem_quotientDegreeLE.mpr ⟨1, by simp, map_one _⟩
  refine MvPolynomial.induction_on_monomial
    (motive := fun p : Wider r => ∀ d, p.totalDegree ≤ d →
      Ideal.Quotient.mk J p ∈ quotientDegreeLE J 1 ^ d) ?_ ?_ a k
  · intro z d _
    have hs : (1 : Submodule RatZ (Wider r ⧸ J)) ≤ quotientDegreeLE J 1 ^ d :=
      one_le_pow₀ (Submodule.one_le.mpr h1)
    exact hs (Submodule.mem_one.mpr ⟨z, rfl⟩)
  · intro p i ih d hd
    by_cases hp : p = 0
    · simp [hp]
    rw [totalDegree_mul_of_isDomain hp (X_ne_zero i), totalDegree_X] at hd
    cases d with
    | zero => omega
    | succ d =>
      rw [map_mul, pow_succ (quotientDegreeLE J 1)]
      exact Submodule.mul_mem_mul (ih d (by omega))
        (mem_quotientDegreeLE.mpr ⟨MvPolynomial.X i, by simp, rfl⟩)

lemma quotient_step (J : Ideal (Wider r)) (n : ℕ) :
    quotientDegreeLE J 1 ^ n ≤ quotientDegreeLE J n := by
  induction n with
  | zero =>
    rw [pow_zero (quotientDegreeLE J 1), Submodule.one_le]
    exact mem_quotientDegreeLE.mpr ⟨1, by simp, map_one _⟩
  | succ n ih =>
    rw [pow_succ (quotientDegreeLE J 1)]
    apply (mul_le_mul_left ih _).trans
    apply Submodule.mul_le.mpr
    intro y hy z hz
    obtain ⟨p, hp, rfl⟩ := mem_quotientDegreeLE.mp hy
    obtain ⟨q, hq, rfl⟩ := mem_quotientDegreeLE.mp hz
    exact mem_quotientDegreeLE.mpr
      ⟨p * q, (totalDegree_mul ..).trans (Nat.add_le_add hp hq), map_mul _ _ _⟩

theorem quotient_powers (J : Ideal (Wider r)) (n : ℕ) :
    quotientDegreeLE J 1 ^ n = quotientDegreeLE J n := by
  refine le_antisymm (quotient_step J n) ?_
  intro y hy
  obtain ⟨p, hp, rfl⟩ := mem_quotientDegreeLE.mp hy
  rw [as_sum p, map_sum]
  exact Submodule.sum_mem _ fun a ha =>
    qterm J a _ n ((totalDegree_monomial_le a _).trans ((le_totalDegree ha).trans hp))

variable {E : Type*} [Field E] [Algebra RatZ E] {e : (Wider r ⧸ J) →ₐ[RatZ] E}

abbrev base (e : (Wider r ⧸ J) →ₐ[RatZ] E) :=
  Submodule.map e.toLinearMap (quotientDegreeLE J 1)

lemma base_fg (e : (Wider r ⧸ J) →ₐ[RatZ] E) : (base e).FG :=
  (Module.Finite.iff_fg.mp inferInstance).map _

lemma base_size (he : Function.Injective e) (d : ℕ) :
    size (base e) d = affineHilbertFunction J d := by
  unfold size base affineHilbertFunction
  rw [← Submodule.map_pow, quotient_powers]
  let u := (e.toLinearMap).domRestrict (quotientDegreeLE J d)
  have hu : Function.Injective u := fun a b h => Subtype.ext (he h)
  rw [← LinearMap.finrank_range_of_inj hu]
  have he' : Submodule.map e.toLinearMap (quotientDegreeLE J d) = u.range := by
    ext z
    exact ⟨fun ⟨x, hx, hy⟩ => ⟨⟨x, hx⟩, hy⟩, fun ⟨x, hx⟩ => ⟨x.val, x.property, hx⟩⟩
  rw [he']

lemma base_generate (he : ∀ z, ∃ x y, e x / e y = z) :
    Generates (base e) := by
  intro L hl
  have he' (x : Wider r ⧸ J) : e x ∈ L := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction p using MvPolynomial.induction_on with
    | C z =>
      change e (algebraMap RatZ (Wider r ⧸ J) z) ∈ L
      rw [e.commutes]; exact L.algebraMap_mem _
    | add a b ha hb =>
      rw [map_add, map_add]
      exact L.add_mem ha hb
    | mul_X a i ha =>
      rw [map_mul, map_mul]
      exact L.mul_mem ha (hl ⟨_, mem_quotientDegreeLE.mpr
        ⟨MvPolynomial.X i, by simp, rfl⟩, rfl⟩)
  apply top_unique
  intro z _
  obtain ⟨x, y, rfl⟩ := he z
  exact L.div_mem (he' x) (he' y)

lemma base_rise [Module.Finite RatZ (Wider r ⧸ Q)] (he : Function.Injective e)
    (hQ : Q.IsMaximal) (hJ : J.IsPrime) (hl : J < Q)
    {q : Wider r} (hq : q ∉ J) (hq' : q ∈ J ⊔ Q ^ m) (hc : q.totalDegree ≤ b) :
    Rise (base e) b (m * finrank RatZ (Wider r ⧸ Q)) := by
  let T := J ⊔ Q ^ m
  have : Module.Finite RatZ (Wider r ⧸ T) := finite_thick (show Q ^ m ≤ T from le_sup_right)
  have h₀ := thick_mass (k := RatZ) hQ hJ hl m
  obtain ⟨a, ha⟩ := exists_affineHilbertFunction_eq_finrank T
  refine ⟨a, fun i => ?_⟩
  rw [base_size he]
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.succ_mul, Nat.succ_mul, show i * b + b + a = i * b + a + b by omega]
    have hh := principalCut_affineHilbertFunction_add_le_of_isPrime hJ hq hc
      (show b ≤ i * b + a + b by omega)
    rw [Nat.add_sub_cancel] at hh
    have ht := affineHilbertFunction_anti
      (sup_le (show J ≤ T from le_sup_left)
        ((Ideal.span_singleton_le_iff_mem _).mpr hq')) (i * b + a + b)
    rw [ha _ (by omega)] at ht
    unfold T at ht
    have hle := h₀.trans ht
    omega

end WiderBridge

end

end Koala7065.QuadBookSpring

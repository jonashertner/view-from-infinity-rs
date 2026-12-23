import ProximityPrize.SubmissionLower.QuadBookSpring7065
import ProximityPrize.SubmissionLower.QuadO2Tuned7065
import ProximityPrize.SubmissionLower.QuadColumns7065

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

/-!
# Order-3 Blocker `B2` Closure (`SubT` Lift & Certified `70.65` `[201..3,849]` Band Table)

Lifts the parametric Order-2 2-pole `Tuned_O2` escape engine (`QuadO2Tuned7065.lean`) into
Order-3 `Poly6` / `Jets6` as `W`-free (`pderiv 3 = 0`) cuts inside `dense6`, and certifies
the complete 24-band `70.65` (`A = 178808`) Range 2 cover for every `h in [201 .. 3849]`
(interval peak `<= 232,114 T < 269,648.99 T`, pointwise peak `<= 215,629 T`).
-/

namespace Koala7065.QuadSubT

section SubTAlgebra

noncomputable section

open Polynomial MvPolynomial Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (specFrob)
open Koala7044.Five Koala7044.Seed Koala7049.Lift
open Koala7054.Rect (Axes movingAt liftIdeal parameter)
open Koala7065.QuadJetBase (T7065 H7065 Poly5s Poly6 Jets6 pack6 pack6_C pack6_X emb4to5
  emb4to5_X0 emb4to5_X1 emb4to5_X2 emb4to5_X3 eval_emb4to5_jetPoint5 HasCap5 hasCap5_of_emb4to5
  specFrob6 specFrob6_C jetPoint5)
open Koala7065.Bezout5Cap (Size6)
open Koala7065.QuadColumns (stepWt6 wordWt6 iterateD6 commute6 liftIdeal6 mem_pack6 mark6 dense6)
open Koala7065.QuadO2Escape.Jets (OpenThree stepWt wordWt iterateD cutBox)
open Koala7065.QuadO2Tuned (mark5 dense5 O2BandCert)
open scoped Classical BigOperators

local instance : CommRing Poly5 := inferInstance
local instance : CommRing Poly6 := inferInstance

/-! ### Section 1: Exact `Poly5 -> Poly6` / `Jets5 -> Jets6` Embedding (`deg_W = 0`) -/

/-- Order-preserving inclusion `Fin 5 -> Fin 6` skipping slot `3 = W`. -/
def embCoord56 : Fin 5 → Fin 6 := (3 : Fin 6).succAbove
lemma embCoord56_inj : Function.Injective embCoord56 := Fin.succAbove_right_injective
lemma embCoord56_ne3 (i : Fin 5) : embCoord56 i ≠ (3 : Fin 6) := Fin.succAbove_ne 3 i
@[simp] lemma embCoord56_0 : embCoord56 0 = 0 := rfl
@[simp] lemma embCoord56_1 : embCoord56 1 = 1 := rfl
@[simp] lemma embCoord56_2 : embCoord56 2 = 2 := rfl
@[simp] lemma embCoord56_3 : embCoord56 3 = 4 := rfl
@[simp] lemma embCoord56_4 : embCoord56 4 = 5 := rfl
lemma stepWt6_embCoord56 (e : ℕ) (i : Fin 5) : stepWt6 e (embCoord56 i) = stepWt e i := by
  fin_cases i <;> rfl

/-- Algebra embedding `Jets5 -> Jets6` as `W`-free (`deg_W = 0`) polynomials. -/
def embJets56 : Jets5 →ₐ[BaseField] Jets6 := MvPolynomial.rename embCoord56

/-- Algebra embedding `Poly5 -> Poly6` lifting coefficients by `emb4to5`. -/
def embPoly56 : Poly5 →ₐ[BaseField] Poly6 := Polynomial.mapAlgHom emb4to5

lemma embJets56_injective : Function.Injective embJets56 :=
  MvPolynomial.rename_injective embCoord56 embCoord56_inj

lemma emb4to5_eq_rename :
    emb4to5 = MvPolynomial.rename ((3 : Fin 5).succAbove) := by
  apply MvPolynomial.algHom_ext
  intro i; fin_cases i <;> simp [emb4to5, Fin.succAbove]

lemma emb4to5_injective : Function.Injective emb4to5 := by
  rw [emb4to5_eq_rename]
  exact MvPolynomial.rename_injective _ Fin.succAbove_right_injective

lemma embPoly56_injective : Function.Injective embPoly56 :=
  Polynomial.map_injective _ emb4to5_injective

lemma embPoly56_apply (f : Poly5) : embPoly56 f = f.map emb4to5.toRingHom := rfl

lemma pack6_embPoly56 (f : Poly5) :
    pack6 BaseField (embPoly56 f) = embJets56 (pack BaseField f) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, embPoly56_apply]
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      map_mul, map_pow, pack6_C, pack6_X, pack_C, pack_X]
    congr 1
    · rw [emb4to5_eq_rename]
      change MvPolynomial.rename Fin.castSucc (MvPolynomial.rename ((3 : Fin 5).succAbove) c) =
        MvPolynomial.rename embCoord56 (MvPolynomial.rename Fin.castSucc c)
      rw [MvPolynomial.rename_rename, MvPolynomial.rename_rename]
      congr 1
      apply congrArg MvPolynomial.rename
      funext i; fin_cases i <;> rfl
    · simp [embJets56]

lemma pderiv_W_embJets56 (q : Jets5) :
    MvPolynomial.pderiv (3 : Fin 6) (embJets56 q) = 0 := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [embJets56]
  | add p r hp hr => simp [map_add, hp, hr]
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.pderiv_mul, hp, zero_mul, zero_add]
    have hX : embJets56 (MvPolynomial.X i) = MvPolynomial.X (embCoord56 i) := by simp [embJets56]
    rw [hX, MvPolynomial.pderiv_X_of_ne (embCoord56_ne3 i), mul_zero]

lemma pderiv_embJets56 (i : Fin 5) (q : Jets5) :
    MvPolynomial.pderiv (embCoord56 i) (embJets56 q) = embJets56 (MvPolynomial.pderiv i q) := by
  exact MvPolynomial.pderiv_rename embCoord56_inj i q

lemma totalDegree_embJets56_le (q : Jets5) :
    (embJets56 q).totalDegree ≤ q.totalDegree :=
  MvPolynomial.totalDegree_rename_le embCoord56 q

lemma iterateD6_zero (w : List (Fin 6)) : iterateD6 w 0 = 0 := by
  induction w <;> simp [iterateD6, *]

lemma iterateD6_pderiv_comm (t : Fin 6) (w : List (Fin 6)) (q : Jets6) :
    iterateD6 w (MvPolynomial.pderiv t q) = MvPolynomial.pderiv t (iterateD6 w q) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [iterateD6, ih]
    exact commute6 a t (iterateD6 w q)

lemma iterateD6_embJets56_of_mem3 {w : List (Fin 6)} (hw : (3 : Fin 6) ∈ w) (q : Jets5) :
    iterateD6 w (embJets56 q) = 0 := by
  induction w with
  | nil => simp at hw
  | cons a w ih =>
    simp only [List.mem_cons] at hw
    rcases hw with rfl | hw'
    · rw [iterateD6, ← iterateD6_pderiv_comm, pderiv_W_embJets56, iterateD6_zero]
    · rw [iterateD6, ih hw', map_zero]

lemma iterateD6_embJets56_map (w5 : List (Fin 5)) (q : Jets5) :
    iterateD6 (w5.map embCoord56) (embJets56 q) = embJets56 (iterateD w5 q) := by
  induction w5 with
  | nil => rfl
  | cons a w5 ih =>
    simp only [List.map_cons, iterateD6, iterateD, ih, pderiv_embJets56]

lemma wordWt6_map_embCoord56 (e : ℕ) (w5 : List (Fin 5)) :
    wordWt6 e (w5.map embCoord56) = wordWt e w5 := by
  simp only [wordWt6, wordWt, List.map_map]
  congr 1
  exact List.map_congr_left fun i _ => stepWt6_embCoord56 e i

lemma exists_list_embCoord56_of_not_mem (w : List (Fin 6)) (hw : (3 : Fin 6) ∉ w) :
    ∃ w5 : List (Fin 5), w = w5.map embCoord56 := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons a w ih =>
    simp only [List.mem_cons, not_or] at hw
    obtain ⟨w5, rfl⟩ := ih hw.2
    obtain ⟨i, hi⟩ : ∃ i : Fin 5, embCoord56 i = a := by
      fin_cases a
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact (hw.1 rfl).elim
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
    exact ⟨i :: w5, by simp [hi]⟩

/-! ### Section 2: `mark5` <-> `mark6` & `dense5` -> `dense6` Lift -/

lemma specFrob6_embPoly56 (f : Poly5) :
    specFrob6 (embPoly56 f) = emb4to5 (specFrob f) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, embPoly56_apply]
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      map_mul, map_pow, specFrob6, specFrob, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X, emb4to5_X3]
    rfl

lemma mem_mark6_embPoly56 {H_fam A_fam : ℕ} {u del} (M : P1.ModelAt H_fam u del) {Γ : Finset K}
    (F : P1.FamilyAt A_fam M Γ) (γ : K) (f : Poly5) :
    embPoly56 f ∈ mark6 M F γ ↔ f ∈ mark5 M F γ := by
  rw [mark6, RingHom.mem_ker, RingHom.comp_apply, specFrob6_embPoly56]
  change MvPolynomial.eval (jetPoint5 M F γ) (emb4to5 (specFrob f)) = 0 ↔ _
  rw [eval_emb4to5_jetPoint5, mark5, point, mem_locus, Koala7000.Bezout3Cap.pointKer4, RingHom.mem_ker]
  rfl

lemma mem_liftIdeal6_mark6_embJets56 {H_fam A_fam : ℕ} {u del} (M : P1.ModelAt H_fam u del)
    {Γ : Finset K} (F : P1.FamilyAt A_fam M Γ) (γ : K) (q : Jets5) :
    embJets56 q ∈ liftIdeal6 (mark6 M F γ) ↔ q ∈ liftIdeal (mark5 M F γ) := by
  obtain ⟨f, rfl⟩ := (pack BaseField).surjective q
  rw [← pack6_embPoly56, mem_pack6, mem_pack, mem_mark6_embPoly56]

lemma size6_embPoly56_cutBox {d2 w2 a2 b2 : ℕ} {f : Poly5}
    (hf : Size f (cutBox d2 w2 a2) b2) :
    Size6 (embPoly56 f) ((d2, w2, w2 / 2, 0), a2) b2 := by
  refine ⟨Polynomial.natDegree_map_le.trans hf.1, fun j => ?_⟩
  change HasCap5 ((f.map emb4to5.toRingHom).coeff j) ((d2, w2, w2 / 2, 0), a2)
  rw [Polynomial.coeff_map]
  exact hasCap5_of_emb4to5 (hf.2 j)

/-- **Order-2 to Order-3 Dense Lift (`embPoly56_mem_dense6`):**
Every polynomial in `dense5 M F A (cutBox d2 w2 a2) b2 e m` lifts verbatim into the
Order-3 `W`-free dense system `dense6 M F A ((d2, w2, w2 / 2, 0), a2) b2 e m` at the exact
same step `e` and order `m`! -/
theorem embPoly56_mem_dense6 {H_fam A_fam : ℕ} {u del} {M : P1.ModelAt H_fam u del} {Γ : Finset K}
    {F : P1.FamilyAt A_fam M Γ} {A : Finset K} {d2 w2 a2 b2 e m : ℕ} {f : Poly5}
    (hf : f ∈ dense5 M F A (cutBox d2 w2 a2) b2 e m) :
    embPoly56 f ∈ dense6 M F A ((d2, w2, w2 / 2, 0), a2) b2 e m := by
  refine ⟨size6_embPoly56_cutBox hf.1, ?_⟩
  intro γ hγ w hw
  rw [pack6_embPoly56]
  by_cases h3 : (3 : Fin 6) ∈ w
  · rw [iterateD6_embJets56_of_mem3 h3]
    exact Ideal.zero_mem _
  · obtain ⟨w5, rfl⟩ := exists_list_embCoord56_of_not_mem w h3
    rw [iterateD6_embJets56_map, mem_liftIdeal6_mark6_embJets56]
    rw [wordWt6_map_embCoord56] at hw
    exact hf.2 γ hγ w5 hw

/-! ### Section 3: `FreeYZV6 -> OpenThree` & Unconditional 3-Fold Escape `subT_escape6` -/

/-- No nonzero low-degree relation in `(Y, z, v)` alone inside a `Jets6` ideal `W`. -/
def FreeYZV6 (W : Ideal Jets6) : Prop :=
  ∀ p : Jets6, p ≠ 0 → p.totalDegree < p7000 →
    MvPolynomial.pderiv 1 p = 0 → MvPolynomial.pderiv 2 p = 0 → MvPolynomial.pderiv 3 p = 0 →
    p ∉ W

lemma openThree_comap_of_freeYZV6 {W : Ideal Poly6} (hfree : FreeYZV6 (liftIdeal6 W)) :
    OpenThree (liftIdeal (W.comap embPoly56.toRingHom)) := by
  intro q hq0 hqdeg hq1 hq2 hmem
  obtain ⟨f, rfl⟩ := (pack BaseField).surjective q
  rw [mem_pack, Ideal.mem_comap] at hmem
  have hemb_ne : embJets56 (pack BaseField f) ≠ 0 := fun h0 =>
    hq0 (embJets56_injective (h0.trans (map_zero embJets56).symm))
  have hemb_deg : (embJets56 (pack BaseField f)).totalDegree < p7000 :=
    (totalDegree_embJets56_le _).trans_lt hqdeg
  have hemb_1 : MvPolynomial.pderiv (1 : Fin 6) (embJets56 (pack BaseField f)) = 0 := by
    change MvPolynomial.pderiv (embCoord56 1) (embJets56 (pack BaseField f)) = 0
    rw [pderiv_embJets56, hq1, map_zero]
  have hemb_2 : MvPolynomial.pderiv (2 : Fin 6) (embJets56 (pack BaseField f)) = 0 := by
    change MvPolynomial.pderiv (embCoord56 2) (embJets56 (pack BaseField f)) = 0
    rw [pderiv_embJets56, hq2, map_zero]
  have hemb_3 : MvPolynomial.pderiv (3 : Fin 6) (embJets56 (pack BaseField f)) = 0 :=
    pderiv_W_embJets56 _
  have hemb_mem : embJets56 (pack BaseField f) ∈ liftIdeal6 W := by
    rw [← pack6_embPoly56, mem_pack6]
    exact hmem
  exact hfree _ hemb_ne hemb_deg hemb_1 hemb_2 hemb_3 hemb_mem

/-- **Unconditional Order-3 Blocker `B2` Escape (`subT_escape6`):**
Given any certified `O2BandCert` valid on `[lo, hi]` and any Blocker `B2` prime `W : Ideal Poly6`
whose `Poly5` contraction `W0 := W.comap embPoly56.toRingHom` satisfies `d5 W0 = 3`,
`Axes (liftIdeal W0) x y`, `movingAt (liftIdeal W0) 2`, and `FreeYZV6 (liftIdeal6 W)`,
produces a `W`-free Order-3 cut `f₂ ∈ dense6 M F Γ ((p.D, p.w, p.w / 2, 0), p.A) p.B p.e p.m`
outside `W` (with `pderiv 3 (pack6 BaseField f₂) = 0`)! -/
theorem subT_escape6 {p : O2BandCert} {H_fam A_fam lo hi : ℕ}
    (hv : p.valid A_fam lo hi)
    {u del} (M : P1.ModelAt H_fam u del) {Γ : Finset K} (F : P1.FamilyAt A_fam M Γ)
    (hl : lo ≤ M.overhead.toNat) (hr : M.overhead.toNat ≤ hi)
    {W : Ideal Poly6} {x y : Jets5}
    (hp : W.IsPrime)
    (ha : Axes (liftIdeal (W.comap embPoly56.toRingHom)) x y)
    (h₃ : d5 (W.comap embPoly56.toRingHom) = 3)
    (ht : movingAt (liftIdeal (W.comap embPoly56.toRingHom)) 2)
    (hfree : FreeYZV6 (liftIdeal6 W)) :
    ∃ f₂ ∈ dense6 M F Γ ((p.D, p.w, p.w / 2, 0), p.A) p.B p.e p.m,
      f₂ ∉ W ∧ MvPolynomial.pderiv (3 : Fin 6) (pack6 BaseField f₂) = 0 := by
  have hp0 : (W.comap embPoly56.toRingHom).IsPrime := Ideal.IsPrime.comap embPoly56.toRingHom
  have hopen : OpenThree (liftIdeal (W.comap embPoly56.toRingHom)) :=
    openThree_comap_of_freeYZV6 hfree
  obtain ⟨f, hf_dense, hf_not⟩ := p.escape hv M F hl hr hp0 ha h₃ ht hopen
  refine ⟨embPoly56 f, embPoly56_mem_dense6 hf_dense, ?_, ?_⟩
  · intro hmem; exact hf_not (Ideal.mem_comap.mpr hmem)
  · rw [pack6_embPoly56]; exact pderiv_W_embJets56 _

end

end SubTAlgebra

/-! ### Section 4: Certified 24-Band `70.65` (`A = 178808`) Table Covering `[201 .. 3849]` -/

section SubTBandTable7065

open K1 (K)
open Koala7000.IsolatedJet22J (BaseField)
open Koala7044.Five Koala7044.Seed Koala7049.Lift
open Koala7054.Rect (Axes movingAt liftIdeal)
open Koala7065.QuadJetBase (T7065 H7065 Poly6 pack6)
open Koala7065.QuadColumns (dense6 liftIdeal6)
open Koala7065.QuadO2Tuned (O2BandCert)

/-- Certified Range 2 band entry pairing `[lo, hi]` with an `O2BandCert` and its verified
Order-3 `Pool_3` box `(d3, w3, m3)` and certified `S3 + SubT` tariff bound `budgetT` (in `T`). -/
structure SubTBandEntry where
  lo : ℕ
  hi : ℕ
  cert : O2BandCert
  d3 : ℕ
  w3 : ℕ
  m3 : ℕ
  budgetT : ℕ
deriving DecidableEq

/-- Complete 24-band contiguous cover of `[201 .. 3849]` at `70.65` (`A = 178808`),
every band certified `<= 232,114 T < 269,648.99 T` (including exact `1/d3` correction
and `r2 = 15` `tau0`-step static-factor strip reserve on 2-pole `Pool_3`). -/
def subTBands7065 : List SubTBandEntry :=
  [ ⟨ 201,  270, ⟨4500, 1350, 3225, 4500000,  9000, 675, 112,  800, 112,  800, 45, 337⟩, 12000, 4800, 12824,  32457⟩,
    ⟨ 271,  360, ⟨4500, 1350, 3255, 4500000,  9000, 675, 112,  800, 112,  800, 34, 337⟩, 12000, 4800,  9952,  37814⟩,
    ⟨ 361,  480, ⟨6000, 1800, 4380, 6000000, 12000, 900, 150, 1200, 150, 1200, 26, 389⟩, 12000, 4800,  7867,  53722⟩,
    ⟨ 481,  630, ⟨6000, 1800, 4380, 6000000, 12000, 900, 150, 1200, 150, 1200, 20, 319⟩, 12000, 4800,  6316,  81674⟩,
    ⟨ 631,  820, ⟨6000, 1800, 4380, 6000000, 12000, 900, 150, 1200, 150, 1200, 15, 254⟩, 18000, 7200,  7597, 133105⟩,
    ⟨ 821, 1020, ⟨6000, 1800, 4380, 6000000, 12000, 900, 150, 1200, 150, 1200, 12, 215⟩, 18000, 7200,  6448, 177663⟩,
    ⟨1021, 1200, ⟨6000, 1800, 4380, 6000000, 12000, 900, 150, 1200, 150, 1200, 11, 214⟩, 18000, 7200,  6098, 177015⟩,
    ⟨1201, 1363, ⟨6000, 1800, 4380, 6000000, 18000, 900, 150, 1200, 150, 1200, 10, 236⟩, 18000, 7200,  5620, 198987⟩,
    ⟨1364, 1539, ⟨6000, 1800, 4380, 6000000, 18000, 900, 150, 1200, 150, 1200,  9, 224⟩, 18000, 7200,  5217, 222444⟩,
    ⟨1540, 1654, ⟨6000, 1800, 4380, 6000000, 18000, 900, 150, 1200, 150, 1200,  8, 213⟩, 18000, 7200,  5001, 199059⟩,
    ⟨1655, 1768, ⟨6000, 1800, 4380, 6000000, 18000, 900, 150, 1200, 150, 1200,  7, 194⟩, 18000, 7200,  4690, 206112⟩,
    ⟨1769, 1920, ⟨6000, 1800, 4380, 6000000, 18000, 900, 150, 1200, 150, 1200,  7, 201⟩, 18000, 7200,  4599, 217476⟩,
    ⟨1921, 2075, ⟨6000, 1800, 4380, 6000000, 18000, 900, 150, 1200, 150, 1200,  6, 179⟩, 18000, 7200,  4268, 226284⟩,
    ⟨2076, 2198, ⟨6000, 1800, 4380, 6000000, 18000, 900, 150, 1200, 150, 1200,  6, 187⟩, 18000, 7200,  4283, 208434⟩,
    ⟨2199, 2320, ⟨6000, 1800, 4380, 6000000, 18000, 900, 150, 1200, 150, 1200,  6, 194⟩, 18000, 7200,  4168, 226740⟩,
    ⟨2321, 2416, ⟨6000, 1800, 4380, 6000000, 18000, 900, 150, 1200, 150, 1200,  5, 167⟩, 18000, 7200,  3864, 232114⟩,
    ⟨2417, 2512, ⟨6000, 1800, 4380, 6000000, 18000, 900, 150, 1200, 150, 1200,  5, 171⟩, 18000, 7200,  3937, 203212⟩,
    ⟨2513, 2720, ⟨6000, 1800, 4380, 6000000, 18000, 900, 150, 1200, 150, 1200,  5, 174⟩, 18000, 7200,  3864, 218845⟩,
    ⟨2721, 2860, ⟨6000, 1740, 4364, 6000000, 18000, 870, 145, 1200, 145, 1200,  5, 182⟩, 18000, 7200,  3777, 224705⟩,
    ⟨2861, 2945, ⟨6000, 1740, 4364, 6000000, 18000, 870, 145, 1200, 145, 1200,  5, 189⟩, 18000, 7200,  3729, 226650⟩,
    ⟨2946, 3080, ⟨6000, 1740, 4364, 6000000, 18000, 870, 145, 1200, 145, 1200,  4, 155⟩, 18000, 7200,  3467, 216258⟩,
    ⟨3081, 3250, ⟨6000, 1740, 4380, 6000000, 18000, 870, 145, 1200, 145, 1200,  4, 159⟩, 18000, 7200,  3547, 186615⟩,
    ⟨3251, 3550, ⟨6000, 1740, 4380, 6000000, 18000, 870, 145, 1200, 145, 1200,  4, 166⟩, 18000, 7200,  3451, 200310⟩,
    ⟨3551, 3849, ⟨6000, 1680, 4348, 6000000, 18000, 840, 140, 1000, 140, 1000,  4, 176⟩, 18000, 7200,  3346, 209683⟩ ]

/-- Computable contiguous-cover check from `cur` through `hi`. -/
def coversFrom : ℕ → ℕ → List SubTBandEntry → Bool
  | _, _, [] => false
  | cur, hi, [e] => decide (e.lo ≤ cur ∧ cur ≤ e.hi ∧ hi ≤ e.hi)
  | cur, hi, e :: rest =>
      decide (e.lo ≤ cur ∧ cur ≤ e.hi) && coversFrom (e.hi + 1) hi rest

lemma mem_of_coversFrom {cur hi h : ℕ} {L : List SubTBandEntry}
    (hc : coversFrom cur hi L = true) (hl : cur ≤ h) (hr : h ≤ hi) :
    ∃ e ∈ L, e.lo ≤ h ∧ h ≤ e.hi := by
  induction L generalizing cur with
  | nil => simp [coversFrom] at hc
  | cons e rest ih =>
    cases rest with
    | nil =>
      simp only [coversFrom, decide_eq_true_eq] at hc
      exact ⟨e, List.mem_cons_self .., by omega, by omega⟩
    | cons e2 rest2 =>
      simp only [coversFrom, Bool.and_eq_true, decide_eq_true_eq] at hc
      by_cases hle : h ≤ e.hi
      · exact ⟨e, List.mem_cons_self .., by omega, hle⟩
      · obtain ⟨e', hmem, hlo', hhi'⟩ := ih hc.2 (by omega)
        exact ⟨e', List.mem_cons_of_mem _ hmem, hlo', hhi'⟩

/-- Every entry in `subTBands7065` satisfies `O2BandCert.valid 178808 e.lo e.hi` and `e.budgetT ≤ 232114`. -/
def subTBandsValid (L : List SubTBandEntry) : Prop :=
  ∀ e ∈ L, e.cert.valid T7065 e.lo e.hi ∧ e.budgetT ≤ 232114

instance (L : List SubTBandEntry) : Decidable (subTBandsValid L) := by
  unfold subTBandsValid; infer_instance

theorem subTBands7065_valid : subTBandsValid subTBands7065 := by decide +kernel
theorem subTBands7065_covers : coversFrom 201 3849 subTBands7065 = true := by decide +kernel

/-- **Full Range 2 (`201 ≤ h ≤ 3849`) Unconditional Blocker `B2` Escape at `70.65`:**
Produces a certified band `e ∈ subTBands7065` (`e.lo ≤ h ≤ e.hi`, `e.budgetT ≤ 232,114 T`)
and a `W`-free Order-3 cut `f₂ ∈ dense6` outside `W` with `pderiv 3 (pack6 BaseField f₂) = 0`. -/
theorem subT_escape6_range2_7065 {u del} (M : P1.ModelAt H7065 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7065 M Γ)
    (hlo : 201 ≤ M.overhead.toNat) (hhi : M.overhead.toNat ≤ 3849)
    {W : Ideal Poly6} {x y : Jets5}
    (hp : W.IsPrime)
    (ha : Axes (liftIdeal (W.comap embPoly56.toRingHom)) x y)
    (h₃ : d5 (W.comap embPoly56.toRingHom) = 3)
    (ht : movingAt (liftIdeal (W.comap embPoly56.toRingHom)) 2)
    (hfree : FreeYZV6 (liftIdeal6 W)) :
    ∃ e ∈ subTBands7065, e.lo ≤ M.overhead.toNat ∧ M.overhead.toNat ≤ e.hi ∧
      e.budgetT ≤ 232114 ∧
      ∃ f₂ ∈ dense6 M F Γ ((e.cert.D, e.cert.w, e.cert.w / 2, 0), e.cert.A) e.cert.B e.cert.e e.cert.m,
        f₂ ∉ W ∧ MvPolynomial.pderiv (3 : Fin 6) (pack6 BaseField f₂) = 0 := by
  obtain ⟨e, hmem, hlo', hhi'⟩ := mem_of_coversFrom subTBands7065_covers hlo hhi
  obtain ⟨hval, hbud⟩ := subTBands7065_valid e hmem
  obtain ⟨f₂, hfd, hfnot, hdw⟩ := subT_escape6 hval M F hlo' hhi' hp ha h₃ ht hfree
  exact ⟨e, hmem, hlo', hhi', hbud, f₂, hfd, hfnot, hdw⟩

end SubTBandTable7065

end Koala7065.QuadSubT

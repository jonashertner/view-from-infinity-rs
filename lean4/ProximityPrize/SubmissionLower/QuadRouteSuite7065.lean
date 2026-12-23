import ProximityPrize.SubmissionLower.QuadRouteSuiteFlat7065

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

/-!
# Order-3 `Suite_3 + SubT` Master Routing Theorem & Certified 36-Band Range-2 `70.65` Closure (`QuadRouteSuite7065.lean`)

1. `SuiteTower6.count`: master general-`(e, q0)` 2-branch power-ray cutting tower (`0 < q0 ≤ e`).
2. Reusable exports for `WindowBound7065`: `openAt6_dim5_of_noPow`, `suite3_subT_count_7065`,
   `suite3_subT_dense6Q_7065`, and `suite3_subT_of_cert_7065` (wires `QuadSubT7065.subT_escape6` + `dense6Q_mono_q0`).
3. Certified 36-band Range-2 (`201 ≤ h ≤ 3849`) closure at `70.65` (`suite6Bands7065`, `suite6Bands7065_valid`,
   `suite6Bands7065_covers`, `suite3_subT_range2_7065`, peak `262,314 T <= 269,648 T`).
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
open Koala7044.Five (d5)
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
open Koala7065.QuadSubT (FreeYZV6 embPoly56 embPoly56_injective embPoly56_mem_dense6 embJets56
  subT_escape6 subTBands7065 subTBands7065_valid subTBands7065_covers subT_escape6_range2_7065)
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

section Suite6CountSec
set_option synthInstance.maxHeartbeats 120000

private lemma flat6_dim_pos_of_card2 {h_fam A_fam : ℕ} {u del} (M : P1.ModelAt h_fam u del)
    {Γ : Finset K} (F : P1.FamilyAt A_fam M Γ) {W : Ideal Poly6} (hW : W.IsPrime)
    {E : Finset K} (h2 : 2 ≤ E.card) (hEΓ : E ⊆ Γ) (hinc : ∀ γ ∈ E, W ≤ mark6 M F γ) :
    1 ≤ (MvPolynomial.affineHilbertPolynomial (flatIdeal6 W)).natDegree := by
  obtain ⟨γ1, h1, γ2, h2', hne⟩ := Finset.one_lt_card.mp (by omega : 1 < E.card)
  exact flat6_dim_pos_of_two M F hW (hEΓ h1) (hEΓ h2') hne (hinc γ1 h1) (hinc γ2 h2')

private lemma variesAt5_of_card2 {h_fam A_fam : ℕ} {u del} (M : P1.ModelAt h_fam u del)
    {Γ : Finset K} (F : P1.FamilyAt A_fam M Γ) {W : Ideal Poly6} (hC : (W.comap Polynomial.C).IsPrime)
    {E : Finset K} (h2 : 2 ≤ E.card) (hEΓ : E ⊆ Γ) (hinc : ∀ γ ∈ E, W ≤ mark6 M F γ) :
    variesAt5 (W.comap Polynomial.C) 4 ∧ variesAt5 (W.comap Polynomial.C) 0 := by
  obtain ⟨γ1, h1, γ2, h2', hne⟩ := Finset.one_lt_card.mp (by omega : 1 < E.card)
  exact variesAt5_of_two M F hC (hEΓ h1) (hEΓ h2') hne
    (fun p hp => RingHom.mem_ker.mpr (mem_aeval_zero_of_le_mark6 M F (hinc γ1 h1) hp))
    (fun p hp => RingHom.mem_ker.mpr (mem_aeval_zero_of_le_mark6 M F (hinc γ2 h2') hp))

private structure Suite6Base {u del} (M : P1.ModelAt H7065 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7065 M Γ) (Δ : Finset K)
    (D2 w2 A2 B2 e q0 m2 lo hi : ℕ) (c : Suite6Cfg) (R₀ R₁ : Ramp6) where
  hΔ : Δ ⊆ Γ
  hoh_lo : lo ≤ M.overhead.toNat
  hoh_hi : M.overhead.toNat ≤ hi
  hs : Sound6 D2 w2 A2 B2 e q0 m2 lo hi c
  hD0 : Deep6Q R₀ e q0 c.m3
  hS0 : Strong6Q R₀ e c.m3
  hsz0 : ∀ f ∈ R₀.floor c.m3, Size6 f (box5 c.d3 c.w3, c.a3) c.b3
  hD1 : Deep6Q R₁ e q0 m2
  hS1 : Strong6Q R₁ e m2
  hsz1 : ∀ f ∈ R₁.floor m2, Size6 f (box5 D2 w2, A2) B2
  hBase0 : ∀ γ ∈ Δ, baseOf6 (R₀.floor c.m3 : Set Poly6) (mark6 M F γ)
  hBase1 : ∀ γ ∈ Δ, baseOf6 (R₁.floor m2 : Set Poly6) (mark6 M F γ)
  f0 : Poly6
  f1 : Poly6
  f2 : Poly6
  f3_0 : Poly6
  f3_1 : Poly6
  f4_0 : Poly6
  f4_1 : Poly6
  f5_0 : Poly6
  f5_1 : Poly6
  hf0_mem : f0 ∈ R₀.floor 0
  hf1_mem : f1 ∈ R₀.floor c.i1
  hf2_mem : f2 ∈ R₀.floor c.i2
  hf30_mem : f3_0 ∈ R₀.floor c.k3
  hf31_mem : f3_1 ∈ R₁.floor 0
  hf40_mem : f4_0 ∈ R₀.floor c.n3
  hf41_mem : f4_1 ∈ R₁.floor c.n1
  hf50_mem : f5_0 ∈ R₀.floor c.n4
  hf51_mem : f5_1 ∈ R₁.floor c.n1_C
  flag3 : Ideal Poly6 → Prop
  flag4 : Ideal Poly6 → Prop
  flag5 : Ideal Poly6 → Prop
  T2 : Finset (Ideal Poly6)
  T1 : Finset (Ideal Poly6)

namespace Suite6Base

variable {u del} {M : P1.ModelAt H7065 u del} {Γ : Finset K}
  {F : P1.FamilyAt T7065 M Γ} {Δ : Finset K}
  {D2 w2 A2 B2 e q0 m2 lo hi : ℕ} {c : Suite6Cfg} {R₀ R₁ : Ramp6}

private def R1 (_W : Suite6Base M F Δ D2 w2 A2 B2 e q0 m2 lo hi c R₀ R₁) : Slab6 :=
  mkSlab D2 w2 A2 B2
private def I3 (W : Suite6Base M F Δ D2 w2 A2 B2 e q0 m2 lo hi c R₀ R₁) : Ideal Poly6 :=
  Ideal.ofList [W.f0, W.f1, W.f2]
private def notFlag3 (W : Suite6Base M F Δ D2 w2 A2 B2 e q0 m2 lo hi c R₀ R₁) (P : Ideal Poly6) : Prop :=
  ¬ W.flag3 P
private def g3 (W : Suite6Base M F Δ D2 w2 A2 B2 e q0 m2 lo hi c R₀ R₁) : Move6 :=
  fun P => if W.flag3 P then W.f3_1 else W.f3_0
private def g4 (W : Suite6Base M F Δ D2 w2 A2 B2 e q0 m2 lo hi c R₀ R₁) : Move6 :=
  fun S => if W.flag4 S then W.f4_1 else W.f4_0
private def g5 (W : Suite6Base M F Δ D2 w2 A2 B2 e q0 m2 lo hi c R₀ R₁) : Move6 :=
  fun C => if W.flag5 C then W.f5_1 else W.f5_0
private def trapped2 (W : Suite6Base M F Δ D2 w2 A2 B2 e q0 m2 lo hi c R₀ R₁) : Ideal Poly6 → Prop :=
  fun S => S ∈ W.T2 ∧ baseOf6 (R₀.floor c.n3 : Set Poly6) S ∧ baseOf6 (R₁.floor c.n1 : Set Poly6) S
private def trapped1 (W : Suite6Base M F Δ D2 w2 A2 B2 e q0 m2 lo hi c R₀ R₁) : Ideal Poly6 → Prop :=
  fun C => C ∈ W.T1 ∧ baseOf6 (R₀.floor c.n4 : Set Poly6) C ∧ baseOf6 (R₁.floor c.n1_C : Set Poly6) C
private def Δ_2 (W : Suite6Base M F Δ D2 w2 A2 B2 e q0 m2 lo hi c R₀ R₁) : Finset K :=
  Δ.filter fun γ => ∃ S, W.trapped2 S ∧ S ≤ mark6 M F γ
private def Δ_deep (W : Suite6Base M F Δ D2 w2 A2 B2 e q0 m2 lo hi c R₀ R₁) : Finset K :=
  Δ.filter fun γ => ¬ ∃ S, W.trapped2 S ∧ S ≤ mark6 M F γ
private def Δ_1 (W : Suite6Base M F Δ D2 w2 A2 B2 e q0 m2 lo hi c R₀ R₁) : Finset K :=
  W.Δ_deep.filter fun γ => ∃ C, W.trapped1 C ∧ C ≤ mark6 M F γ
private def Δ_0 (W : Suite6Base M F Δ D2 w2 A2 B2 e q0 m2 lo hi c R₀ R₁) : Finset K :=
  W.Δ_deep.filter fun γ => ¬ ∃ C, W.trapped1 C ∧ C ≤ mark6 M F γ
private def v2_0 (W : Suite6Base M F Δ D2 w2 A2 B2 e q0 m2 lo hi c R₀ R₁) : Ideal Poly6 → ℕ :=
  fun S => ∑ P ∈ (branches W.I3 S).filter W.notFlag3,
    cost6 ⊥ P [W.f0, W.f1, W.f2] * cycleWeight (cut P W.f3_0) S
private def v2_1 (W : Suite6Base M F Δ D2 w2 A2 B2 e q0 m2 lo hi c R₀ R₁) : Ideal Poly6 → ℕ :=
  fun S => ∑ P ∈ (branches W.I3 S).filter W.flag3,
    cost6 ⊥ P [W.f0, W.f1, W.f2] * cycleWeight (cut P W.f3_1) S
private def v1_0 (W : Suite6Base M F Δ D2 w2 A2 B2 e q0 m2 lo hi c R₀ R₁) : Ideal Poly6 → ℕ :=
  fun C => ∑ P ∈ (branches W.I3 C).filter W.notFlag3,
    cost6 ⊥ P [W.f0, W.f1, W.f2] *
      ∑ S ∈ branches (cut P W.f3_0) C, cycleWeight (cut P W.f3_0) S * cycleWeight (cut S (W.g4 S)) C
private def v1_1 (W : Suite6Base M F Δ D2 w2 A2 B2 e q0 m2 lo hi c R₀ R₁) : Ideal Poly6 → ℕ :=
  fun C => ∑ P ∈ (branches W.I3 C).filter W.flag3,
    cost6 ⊥ P [W.f0, W.f1, W.f2] *
      ∑ S ∈ branches (cut P W.f3_1) C, cycleWeight (cut P W.f3_1) S * cycleWeight (cut S (W.g4 S)) C
private def sheetC (W : Suite6Base M F Δ D2 w2 A2 B2 e q0 m2 lo hi c R₀ R₁) : Ideal Poly6 → Prop :=
  fun C => W.trapped1 C ∧ (2 ≤ (W.Δ_1.filter fun γ => C ≤ mark6 M F γ).card) ∧ (∃ x y, Axes6 (liftIdeal6 C) x y)
private def Δ_1_sh (W : Suite6Base M F Δ D2 w2 A2 B2 e q0 m2 lo hi c R₀ R₁) : Finset K :=
  W.Δ_1.filter fun γ => ∃ C, W.sheetC C ∧ C ≤ mark6 M F γ
private def Δ_1_th (W : Suite6Base M F Δ D2 w2 A2 B2 e q0 m2 lo hi c R₀ R₁) : Finset K :=
  W.Δ_1.filter fun γ => ¬ ∃ C, W.sheetC C ∧ C ≤ mark6 M F γ
private def isOneS (W : Suite6Base M F Δ D2 w2 A2 B2 e q0 m2 lo hi c R₀ R₁) : Ideal Poly6 → Prop :=
  fun S => W.trapped2 S ∧ (W.Δ_2.filter fun γ => S ≤ mark6 M F γ).card ≤ 1
private def isShS (W : Suite6Base M F Δ D2 w2 A2 B2 e q0 m2 lo hi c R₀ R₁) : Ideal Poly6 → Prop :=
  fun S => W.trapped2 S ∧ 2 ≤ (W.Δ_2.filter fun γ => S ≤ mark6 M F γ).card ∧
    (MvPolynomial.affineHilbertPolynomial (flatIdeal6 S)).natDegree = 2 ∧ ∃ x y, Axes6 (liftIdeal6 S) x y
private def isFlS (W : Suite6Base M F Δ D2 w2 A2 B2 e q0 m2 lo hi c R₀ R₁) : Ideal Poly6 → Prop :=
  fun S => W.trapped2 S ∧ 2 ≤ (W.Δ_2.filter fun γ => S ≤ mark6 M F γ).card ∧
    (MvPolynomial.affineHilbertPolynomial (flatIdeal6 S)).natDegree = 1 ∧ S ≠ (S.comap Polynomial.C).map Polynomial.C
private def isClS (W : Suite6Base M F Δ D2 w2 A2 B2 e q0 m2 lo hi c R₀ R₁) : Ideal Poly6 → Prop :=
  fun S => W.trapped2 S ∧ 2 ≤ (W.Δ_2.filter fun γ => S ≤ mark6 M F γ).card ∧
    (MvPolynomial.affineHilbertPolynomial (flatIdeal6 S)).natDegree = 1 ∧ S = (S.comap Polynomial.C).map Polynomial.C
private def Δ_2_one (W : Suite6Base M F Δ D2 w2 A2 B2 e q0 m2 lo hi c R₀ R₁) : Finset K :=
  W.Δ_2.filter fun γ => ∃ S, W.isOneS S ∧ S ≤ mark6 M F γ
private def Δ_2_sh (W : Suite6Base M F Δ D2 w2 A2 B2 e q0 m2 lo hi c R₀ R₁) : Finset K :=
  W.Δ_2.filter fun γ => ∃ S, W.isShS S ∧ S ≤ mark6 M F γ
private def Δ_2_fl (W : Suite6Base M F Δ D2 w2 A2 B2 e q0 m2 lo hi c R₀ R₁) : Finset K :=
  W.Δ_2.filter fun γ => ∃ S, W.isFlS S ∧ S ≤ mark6 M F γ
private def Δ_2_cl (W : Suite6Base M F Δ D2 w2 A2 B2 e q0 m2 lo hi c R₀ R₁) : Finset K :=
  W.Δ_2.filter fun γ => ∃ S, W.isClS S ∧ S ≤ mark6 M F γ
private def H0 (W : Suite6Base M F Δ D2 w2 A2 B2 e q0 m2 lo hi c R₀ R₁) : Ideal Poly6 → Prop :=
  fun M_p => ∃ γ ∈ W.Δ_0, M_p = mark6 M F γ

end Suite6Base

private structure Suite6Core {u del} {M : P1.ModelAt H7065 u del} {Γ : Finset K}
    {F : P1.FamilyAt T7065 M Γ} {Δ : Finset K}
    {D2 w2 A2 B2 e q0 m2 lo hi : ℕ} {c : Suite6Cfg} {R₀ R₁ : Ramp6}
    (W : Suite6Base M F Δ D2 w2 A2 B2 e q0 m2 lo hi c R₀ R₁) : Prop where
  hR0_eq : c.R0.d = c.d3 ∧ c.R0.w = c.w3 ∧ c.R0.a = c.a3 ∧ c.R0.b = c.b3
  hR1_eq : W.R1.d = D2 ∧ W.R1.w = w2 ∧ W.R1.a = A2 ∧ W.R1.b = B2
  hsz0_R0 : ∀ {k} {f : Poly6}, k ≤ c.m3 → f ∈ R₀.floor k → Size6 f c.R0.cls c.R0.b
  hsz1_R1 : ∀ {k} {f : Poly6}, k ≤ m2 → f ∈ R₁.floor k → Size6 f W.R1.cls W.R1.b
  hg4_sz : ∀ S, Size6 (W.g4 S) (c.M4 D2 w2 A2 B2).cls (c.M4 D2 w2 A2 B2).b
  hg5_sz : ∀ C, Size6 (W.g5 C) (c.M4 D2 w2 A2 B2).cls (c.M4 D2 w2 A2 B2).b
  hcoords : ∀ (s3 s4 s5 : Slab6) (v : Fin 6),
    ∃ i, Finsupp.single v 1 ∈ layers6 (fun k => (c.sPair s3 s4 s5 k).cls) (fun k => (c.sPair s3 s4 s5 k).b) i
  hW_dim3 : ∀ {γ : K} (_hγ : γ ∈ Δ) {P : Ideal Poly6}, W.I3.IsMinimalPrime P → P ≤ mark6 M F γ →
      Bound6 P 3 ∧ (W.flag3 P → W.f3_1 ∉ P) ∧ (¬ W.flag3 P → W.f3_0 ∉ P)
  hW_dim2 : ∀ {γ : K} (_hγ : γ ∈ Δ) {S : Ideal Poly6} (_hS : S.IsPrime) (_hdS : d6 S = 2)
      (_hSM : S ≤ mark6 M F γ) (_hI3S : W.I3 ≤ S) (_hf30S : W.f3_0 ∈ S) (_hf31S : W.f3_1 ∈ S),
      ∀ P ∈ branches W.I3 S,
        Pass6 P [fun _ => W.f0, fun _ => W.f1, fun _ => W.f2] ⊥ ∧
        (W.flag3 P → W.f3_0 ∈ P ∧ W.f3_1 ∉ P ∧ (cut P W.f3_1).IsMinimalPrime S) ∧
        (¬ W.flag3 P → W.f3_0 ∉ P ∧ (cut P W.f3_0).IsMinimalPrime S)
  hT2_info : ∀ S ∈ W.T2, ∃ γ ∈ Δ, S.IsPrime ∧ d6 S = 2 ∧ Bound6 S 2 ∧ S ≤ mark6 M F γ ∧ W.I3 ≤ S
  hT1_info : ∀ C ∈ W.T1, ∃ γ ∈ W.Δ_deep, C.IsPrime ∧ d6 C = 1 ∧ Bound6 C 1 ∧ C ≤ mark6 M F γ ∧ W.I3 ≤ C
  hS_dim1 : ∀ {γ : K} (_hγd : γ ∈ W.Δ_deep) {C : Ideal Poly6} (_hC : C.IsPrime) (_hdC : d6 C = 1)
      (_hCM : C ≤ mark6 M F γ) (_hI3C : W.I3 ≤ C) (_hf30C : W.f3_0 ∈ C) (_hf31C : W.f3_1 ∈ C)
      (_hf40C : W.f4_0 ∈ C) (_hf41C : W.f4_1 ∈ C),
      ∀ P ∈ branches W.I3 C,
        Pass6 P [fun _ => W.f0, fun _ => W.f1, fun _ => W.f2] ⊥ ∧
        ((W.flag3 P → W.f3_0 ∈ P ∧ W.f3_1 ∉ P) ∧ (¬ W.flag3 P → W.f3_0 ∉ P)) ∧
        ∀ S ∈ branches (cut P (W.g3 P)) C,
          ¬ W.trapped2 S ∧
          (W.flag4 S → W.f4_0 ∈ S ∧ W.f4_1 ∉ S ∧ (cut S W.f4_1).IsMinimalPrime C) ∧
          (¬ W.flag4 S → W.f4_0 ∉ S ∧ (cut S W.f4_0).IsMinimalPrime C)
  hH0_data : ∀ M_p, W.H0 M_p → M_p.IsPrime ∧
      (∀ P ∈ branches W.I3 M_p, Pass6 P [fun _ => W.f0, fun _ => W.f1, fun _ => W.f2] ⊥ ∧
        ((W.flag3 P → W.f3_0 ∈ P ∧ W.f3_1 ∉ P) ∧ (¬ W.flag3 P → W.f3_0 ∉ P)) ∧
        ∀ S ∈ branches (cut P (W.g3 P)) M_p,
          ((W.flag4 S → W.f4_0 ∈ S ∧ W.f4_1 ∉ S) ∧ (¬ W.flag4 S → W.f4_0 ∉ S)) ∧
          ∀ C ∈ branches (cut S (W.g4 S)) M_p,
            (W.flag5 C → W.f5_0 ∈ C ∧ W.f5_1 ∉ C ∧ (cut C W.f5_1).IsMinimalPrime M_p) ∧
            (¬ W.flag5 C → W.f5_0 ∉ C ∧ (cut C W.f5_0).IsMinimalPrime M_p))

private structure Suite6Weights2 {u del} {M : P1.ModelAt H7065 u del} {Γ : Finset K}
    {F : P1.FamilyAt T7065 M Γ} {Δ : Finset K}
    {D2 w2 A2 B2 e q0 m2 lo hi : ℕ} {c : Suite6Cfg} {R₀ R₁ : Ramp6}
    (W : Suite6Base M F Δ D2 w2 A2 B2 e q0 m2 lo hi c R₀ R₁) (Kc : Suite6Core W) : Prop where
  hsum2_0 : ∀ (D : Bounds6) (T : Finset (Ideal Poly6)),
      D.c 0 = c.R0.cls → D.b 0 = c.R0.b → D.c 1 = c.R0.cls → D.b 1 = c.R0.b →
      D.c 2 = c.R0.cls → D.b 2 = c.R0.b → D.c 3 = c.R0.cls → D.b 3 = c.R0.b →
      (∀ S ∈ T, ∃ γ ∈ Δ, S.IsPrime ∧ d6 S = 2 ∧ S ≤ mark6 M F γ ∧ W.I3 ≤ S ∧ W.f3_0 ∈ S ∧ W.f3_1 ∈ S) →
      (∑ S ∈ T, (W.v2_0 S : ℚ) * mass6 D S {4, 5}) ≤ area6 D
  hsum2_1 : ∀ (D : Bounds6) (T : Finset (Ideal Poly6)),
      D.c 0 = c.R0.cls → D.b 0 = c.R0.b → D.c 1 = c.R0.cls → D.b 1 = c.R0.b →
      D.c 2 = c.R0.cls → D.b 2 = c.R0.b → D.c 3 = W.R1.cls → D.b 3 = W.R1.b →
      (∀ S ∈ T, ∃ γ ∈ Δ, S.IsPrime ∧ d6 S = 2 ∧ S ≤ mark6 M F γ ∧ W.I3 ≤ S ∧ W.f3_0 ∈ S ∧ W.f3_1 ∈ S) →
      (∑ S ∈ T, (W.v2_1 S : ℚ) * mass6 D S {4, 5}) ≤ area6 D
  hwt2_ax : ∀ {γ : K} (_hγ : γ ∈ Δ) {S : Ideal Poly6}, S.IsPrime → d6 S = 2 → S ≤ mark6 M F γ →
      (∃ x y, Axes6 (liftIdeal6 S) x y) → baseOf6 (R₀.floor c.n3 : Set Poly6) S → baseOf6 (R₁.floor c.n1 : Set Poly6) S →
      (1 : ℚ) ≤ (W.v2_0 S : ℚ) / (c.w4_ax_0 e q0 : ℚ) + (W.v2_1 S : ℚ) / (c.w4_ax_1 e q0 : ℚ)
  hwt2_aw : ∀ {γ : K} (_hγ : γ ∈ Δ) {S : Ideal Poly6}, S.IsPrime → d6 S = 2 → S ≤ mark6 M F γ →
      awake6 (liftIdeal6 S) → baseOf6 (R₀.floor c.n3 : Set Poly6) S → baseOf6 (R₁.floor c.n1 : Set Poly6) S →
      (1 : ℚ) ≤ (W.v2_0 S : ℚ) / (c.w4_aw_0 e q0 : ℚ) + (W.v2_1 S : ℚ) / (c.w4_aw_1 e q0 : ℚ)
  hwt2_pl : ∀ {γ : K} (_hγ : γ ∈ Δ) {S : Ideal Poly6}, S.IsPrime → d6 S = 2 → S ≤ mark6 M F γ →
      baseOf6 (R₀.floor c.n3 : Set Poly6) S → baseOf6 (R₁.floor c.n1 : Set Poly6) S →
      (1 : ℚ) ≤ (W.v2_0 S : ℚ) / (c.w4_pl_0 e : ℚ) + (W.v2_1 S : ℚ) / (c.w4_pl_1 e : ℚ)
  hsingle2 : ∀ (s4 s5 : Slab6) {γ : K} (_hγ : γ ∈ Δ) {S : Ideal Poly6},
      S.IsPrime → d6 S = 2 → S ≤ mark6 M F γ → W.I3 ≤ S → W.f3_0 ∈ S → W.f3_1 ∈ S →
      (W.v2_0 S : ℚ) * mass6 (frame6 (c.sPair c.R0 s4 s5) (Kc.hcoords c.R0 s4 s5)) S {4, 5} ≤
        (i6ZTuple (c.sPair c.R0 s4 s5) : ℚ) / 36 ∧
      (W.v2_1 S : ℚ) * mass6 (frame6 (c.sPair W.R1 s4 s5) (Kc.hcoords W.R1 s4 s5)) S {4, 5} ≤
        (i6ZTuple (c.sPair W.R1 s4 s5) : ℚ) / 36
  hno_sky4 : ∀ {γ : K} (_hγ : γ ∈ Δ) {V : Ideal Poly6}, V.IsPrime → d6 V = 2 → Bound6 V 2 →
      V ≤ mark6 M F γ → graph6 parameter5 ∈ V →
      Polynomial.C (MvPolynomial.X (4 : Fin 5) - MvPolynomial.C (jetPoint5 M F γ 4)) ∉ V →
      baseOf6 (R₀.floor c.j_cl : Set Poly6) V → baseOf6 (R₁.floor c.j1 : Set Poly6) V → False
  hclear_curve : ∀ {γ : K} (_hγ : γ ∈ Δ) {C : Ideal Poly5s}, C.IsPrime → d5s C = 1 →
      locus6 parameter5 C ≤ mark6 M F γ → variesAt5 C 4 →
      clearOn6Pair R₀ c.j_cl R₁ c.j1 C

private structure Suite6Weights1 {u del} {M : P1.ModelAt H7065 u del} {Γ : Finset K}
    {F : P1.FamilyAt T7065 M Γ} {Δ : Finset K}
    {D2 w2 A2 B2 e q0 m2 lo hi : ℕ} {c : Suite6Cfg} {R₀ R₁ : Ramp6}
    (W : Suite6Base M F Δ D2 w2 A2 B2 e q0 m2 lo hi c R₀ R₁) (Kc : Suite6Core W) : Prop where
  hwt1_ax : ∀ {γ : K} (_hγd : γ ∈ W.Δ_deep) {C : Ideal Poly6}, C.IsPrime → d6 C = 1 → C ≤ mark6 M F γ →
      (∃ x y, Axes6 (liftIdeal6 C) x y) → baseOf6 (R₀.floor c.n4 : Set Poly6) C → baseOf6 (R₁.floor c.n1_C : Set Poly6) C →
      (1 : ℚ) ≤ (W.v1_0 C : ℚ) / (c.w5_ax_0 e q0 : ℚ) + (W.v1_1 C : ℚ) / (c.w5_ax_1 e q0 : ℚ)
  hwt1_pl : ∀ {γ : K} (_hγd : γ ∈ W.Δ_deep) {C : Ideal Poly6}, C.IsPrime → d6 C = 1 → C ≤ mark6 M F γ →
      baseOf6 (R₀.floor c.n4 : Set Poly6) C → baseOf6 (R₁.floor c.n1_C : Set Poly6) C →
      (1 : ℚ) ≤ (W.v1_0 C : ℚ) / (c.w5_pl_0 e : ℚ) + (W.v1_1 C : ℚ) / (c.w5_pl_1 e : ℚ)
  hsum1_pair : ∀ (s5 : Slab6) (T : Finset (Ideal Poly6)),
      (∀ C ∈ T, ∃ γ ∈ W.Δ_deep, C.IsPrime ∧ d6 C = 1 ∧ C ≤ mark6 M F γ ∧ W.I3 ≤ C ∧
        W.f3_0 ∈ C ∧ W.f3_1 ∈ C ∧ W.f4_0 ∈ C ∧ W.f4_1 ∈ C) →
      (∑ C ∈ T, (W.v1_0 C : ℚ) * mass6 (frame6 (c.sPair c.R0 (c.M4 D2 w2 A2 B2) s5) (Kc.hcoords c.R0 (c.M4 D2 w2 A2 B2) s5)) C {5}) ≤
        (i6ZTuple (c.sPair c.R0 (c.M4 D2 w2 A2 B2) s5) : ℚ) / 36 ∧
      (∑ C ∈ T, (W.v1_1 C : ℚ) * mass6 (frame6 (c.sPair W.R1 (c.M4 D2 w2 A2 B2) s5) (Kc.hcoords W.R1 (c.M4 D2 w2 A2 B2) s5)) C {5}) ≤
        (i6ZTuple (c.sPair W.R1 (c.M4 D2 w2 A2 B2) s5) : ℚ) / 36

private theorem mkSuite6Cuts {u del} (M : P1.ModelAt H7065 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7065 M Γ) {Δ : Finset K} (hΔ : Δ ⊆ Γ)
    {D2 w2 A2 B2 e q0 m2 lo hi : ℕ} {c : Suite6Cfg}
    (hoh_lo : lo ≤ M.overhead.toNat) (hoh_hi : M.overhead.toNat ≤ hi)
    (hs : Sound6 D2 w2 A2 B2 e q0 m2 lo hi c)
    {R₀ R₁ : Ramp6}
    (hD0 : Deep6Q R₀ e q0 c.m3) (hS0 : Strong6Q R₀ e c.m3)
    (hsz0 : ∀ f ∈ R₀.floor c.m3, Size6 f (box5 c.d3 c.w3, c.a3) c.b3)
    (hD1 : Deep6Q R₁ e q0 m2) (hS1 : Strong6Q R₁ e m2)
    (hsz1 : ∀ f ∈ R₁.floor m2, Size6 f (box5 D2 w2, A2) B2)
    (hBase0 : ∀ γ ∈ Δ, baseOf6 (R₀.floor c.m3 : Set Poly6) (mark6 M F γ))
    (hBase1 : ∀ γ ∈ Δ, baseOf6 (R₁.floor m2 : Set Poly6) (mark6 M F γ))
    (hOpen5 : ∀ γ ∈ Δ, OpenAt6 R₀ 5 c.i1 (mark6 M F γ))
    (hOpen4 : ∀ γ ∈ Δ, OpenAt6 R₀ 4 c.i2 (mark6 M F γ))
    (hOpen3 : ∀ γ ∈ Δ, ∀ W : Ideal Poly6, W.IsPrime → W ≤ mark6 M F γ → d6 W = 3 →
      baseOf6 (R₀.floor c.k3 : Set Poly6) W → ¬ baseOf6 (R₁.floor 0 : Set Poly6) W) :
    ∃ W : Suite6Base M F Δ D2 w2 A2 B2 e q0 m2 lo hi c R₀ R₁, Suite6Core W := by
  have hs_orig := hs
  obtain ⟨⟨hlo201, hlohi, hhi3849, he, hq0, hq0e⟩,
    ⟨hd3_3, hw3_3, hw3d3, ha3_1, hb3_1, ha3p⟩,
    ⟨hD2_3, hw2_3, hw2D2, hA2_1, hB2_1, hA2p⟩,
    ⟨hi12, hi2k3, hk3jcl, hjcln3, hn3n4, hn4m3, hj1n1, hn1C, hn1Cm2⟩,
    ⟨hpcl0, hpcl1, hpS0, hpS1, hpC0, hpC1, hpM0, hpM1, hsum_cl, hsum_S, hsum_C, hsum_M⟩,
    ⟨hw4cl0, hw4cl1, hw4ax0, hw4ax1, hw4aw0, hw4aw1, hw4pl0, hw4pl1, hw5ax0, hw5ax1, hw5pl0, hw5pl1, hw6mk0, hw6mk1⟩,
    ⟨hsky4, hsky5, hsp_aw, hsp_pl, hfl_pl, hpil_pl⟩,
    ⟨hmk0_le, hmk0_lt, hs0_pos, hmk1_le, hmk1_lt, hs1_pos, hD0_hs, hw0_hs, hD1_hs, hw1_hs, hm0_hs, hm1_hs, hiso_s, hiso_p, hnsurf, hnpil⟩,
    ⟨heta0_pos, heta0_le, heta1_pos, heta1_le, hbd0_ge, hbw0_ge, hbw0_le, hbd1_ge, hbw1_ge, hbw1_le, hsc0, hsc1, hr0_bw, hr0_a, hr1_bw, hr1_a⟩,
    ⟨hdf_ge, h3df, hfl_bud, hdfth_ge, h3dfth, hth_mul, hth_bud⟩⟩ := hs
  have hoh_hi_3849 : M.overhead.toNat ≤ 3849 := hoh_hi.trans hhi3849
  have (γ : K) : (mark6 M F γ).IsPrime := mark6_isPrime M F γ
  have hR0_eq : c.R0.d = c.d3 ∧ c.R0.w = c.w3 ∧ c.R0.a = c.a3 ∧ c.R0.b = c.b3 :=
    ⟨max_eq_left hw3d3, rfl, rfl, rfl⟩
  let R1 : Slab6 := mkSlab D2 w2 A2 B2
  have hR1_eq : R1.d = D2 ∧ R1.w = w2 ∧ R1.a = A2 ∧ R1.b = B2 := ⟨max_eq_left hw2D2, rfl, rfl, rfl⟩
  have hsz0_R0 : ∀ {k} {f : Poly6}, k ≤ c.m3 → f ∈ R₀.floor k → Size6 f c.R0.cls c.R0.b := fun {_ f} hk hf => by
    have h := hsz0 f (R₀.rises hk hf)
    simpa [Slab6.cls, hR0_eq.1, hR0_eq.2.1, hR0_eq.2.2.1, hR0_eq.2.2.2] using h
  have hsz1_R1 : ∀ {k} {f : Poly6}, k ≤ m2 → f ∈ R₁.floor k → Size6 f R1.cls R1.b := fun {_ f} hk hf => by
    have h := hsz1 f (R₁.rises hk hf)
    simpa [Slab6.cls, hR1_eq.1, hR1_eq.2.1, hR1_eq.2.2.1, hR1_eq.2.2.2] using h
  have hsz0_M4 : ∀ {k} {f : Poly6}, k ≤ c.m3 → f ∈ R₀.floor k → Size6 f (c.M4 D2 w2 A2 B2).cls (c.M4 D2 w2 A2 B2).b := fun {_ f} hk hf => by
    refine size6_mono (c1 := (box5 c.d3 c.w3, c.a3)) (c2 := (c.M4 D2 w2 A2 B2).cls) ?_ (le_max_left c.b3 B2) (hsz0 f (R₀.rises hk hf))
    have hdw : max c.w3 w2 ≤ max c.d3 D2 := max_le_max hw3d3 hw2D2
    refine ⟨⟨?_, le_max_left _ _, Nat.div_le_div_right (le_max_left _ _), Nat.div_le_div_right (le_max_left _ _)⟩, le_max_left _ _⟩
    simp [Suite6Cfg.M4, mkSlab, Slab6.cls, box5, max_eq_left hdw]
  have hsz1_M4 : ∀ {k} {f : Poly6}, k ≤ m2 → f ∈ R₁.floor k → Size6 f (c.M4 D2 w2 A2 B2).cls (c.M4 D2 w2 A2 B2).b := fun {_ f} hk hf => by
    refine size6_mono (c1 := (box5 D2 w2, A2)) (c2 := (c.M4 D2 w2 A2 B2).cls) ?_ (le_max_right c.b3 B2) (hsz1 f (R₁.rises hk hf))
    have hdw : max c.w3 w2 ≤ max c.d3 D2 := max_le_max hw3d3 hw2D2
    refine ⟨⟨?_, le_max_right _ _, Nat.div_le_div_right (le_max_right _ _), Nat.div_le_div_right (le_max_right _ _)⟩, le_max_right _ _⟩
    simp [Suite6Cfg.M4, mkSlab, Slab6.cls, box5, max_eq_left hdw]
  have hcoords : ∀ (s3 s4 s5 : Slab6),
      ∀ v : Fin 6, ∃ i, Finsupp.single v 1 ∈ layers6 (fun k => (c.sPair s3 s4 s5 k).cls) (fun k => (c.sPair s3 s4 s5 k).b) i :=
    fun s3 s4 s5 => coords_of_slot0 (by simpa [Suite6Cfg.sPair, hR0_eq.1] using hd3_3)
      (by simpa [Suite6Cfg.sPair, hR0_eq.2.1] using hw3_3) (by simpa [Suite6Cfg.sPair, hR0_eq.2.2.1] using ha3_1)
      (by simpa [Suite6Cfg.sPair, hR0_eq.2.2.2] using hb3_1)
  -- Step 1-3: Pick global cuts f0, f1, f2 avoiding dim 6, 5, 4 primes below Δ
  have hnon0 : ∃ f0 ∈ R₀.floor 0, f0 ∉ (⊥ : Ideal Poly6) := by
    have h := R₀.nonempty; unfold baseOf6 at h; push Not at h; exact h
  obtain ⟨f0, hf0_mem, hf0_ne⟩ := hnon0
  let T5 : Finset (Ideal Poly6) := Δ.biUnion fun γ => branches (cut ⊥ f0) (mark6 M F γ)
  have hT5 : ∀ H ∈ T5, H.IsPrime ∧ ¬ baseOf6 (R₀.floor c.i1 : Set Poly6) H := fun H hH => by
    obtain ⟨γ, hγ, hHb⟩ := Finset.mem_biUnion.mp hH
    obtain ⟨hHmin, hHM⟩ := branch_mem.mp hHb
    have hdH : d6 H = 5 := by have := next_dim6 Ideal.isPrime_bot hf0_ne hHmin; rw [ambient_dim6] at this; omega
    exact ⟨hHmin.isPrime, fun hb => by have := hOpen5 γ hγ H hHmin.isPrime hHM hb; omega⟩
  obtain ⟨f1, hf1_mem, hf1_av⟩ := choose_at6 (R₀.floor c.i1) T5
  have hf1_not : ∀ H ∈ T5, f1 ∉ H := fun H hH hf1H => (hT5 H hH).2 (hf1_av H hH hf1H)
  let I2 : Ideal Poly6 := Ideal.ofList [f0, f1]
  have hI2_eq : I2 = cut (cut ⊥ f0) f1 := by
    simp only [I2, cut, Ideal.ofList_cons, Ideal.ofList_nil, bot_sup_eq, sup_bot_eq]
  let T4 : Finset (Ideal Poly6) := Δ.biUnion fun γ => branches I2 (mark6 M F γ)
  have hT4_pass : ∀ V ∈ T4, Pass6 V [fun _ => f0, fun _ => f1] ⊥ := fun V hV => by
    obtain ⟨γ, hγ, hVb⟩ := Finset.mem_biUnion.mp hV
    obtain ⟨hVmin, hVM⟩ := branch_mem.mp hVb
    have hVp := hVmin.isPrime
    have hf0V : f0 ∈ V := hVmin.le (by rw [hI2_eq]; exact Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
    refine ⟨Ideal.isPrime_bot, hVp, bot_le, hf0_ne, hf0V, fun H hHb => ?_⟩
    obtain ⟨hHmin, hHV⟩ := branch_mem.mp hHb
    have hHT5 : H ∈ T5 := Finset.mem_biUnion.mpr ⟨γ, hγ, branch_mem.mpr ⟨hHmin, hHV.trans hVM⟩⟩
    have hf1V : f1 ∈ V := hVmin.le (by rw [hI2_eq]; exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    refine ⟨hHmin.isPrime, hVp, hHV, hf1_not H hHT5, hf1V, fun V' hV'b => ?_⟩
    obtain ⟨hV'min, hV'V⟩ := branch_mem.mp hV'b
    have hI2_V' : I2 ≤ V' := by rw [hI2_eq]; exact sup_le (hHmin.le.trans (le_sup_left.trans hV'min.le)) (le_sup_right.trans hV'min.le)
    exact le_antisymm hV'V (hVmin.2 ⟨hV'min.isPrime, hI2_V'⟩ hV'V)
  have hT4 : ∀ V ∈ T4, V.IsPrime ∧ ¬ baseOf6 (R₀.floor c.i2 : Set Poly6) V := fun V hV => by
    obtain ⟨γ, hγ, hVb⟩ := Finset.mem_biUnion.mp hV
    obtain ⟨hVmin, hVM⟩ := branch_mem.mp hVb
    have hdV : d6 V = 4 := ((hT4_pass V hV).from_bot hVmin.isPrime (n := 4) (by simp)).1
    exact ⟨hVmin.isPrime, fun hb => by have := hOpen4 γ hγ V hVmin.isPrime hVM hb; omega⟩
  obtain ⟨f2, hf2_mem, hf2_av⟩ := choose_at6 (R₀.floor c.i2) T4
  have hf2_not : ∀ V ∈ T4, f2 ∉ V := fun V hV hf2V => (hT4 V hV).2 (hf2_av V hV hf2V)
  let I3 : Ideal Poly6 := Ideal.ofList [f0, f1, f2]
  have hI3_eq : I3 = cut I2 f2 := by
    simp only [I3, I2, cut, Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq]
    exact (sup_assoc _ _ _).symm
  let T3 : Finset (Ideal Poly6) := Δ.biUnion fun γ => branches I3 (mark6 M F γ)
  have hT3_pass : ∀ W ∈ T3, Pass6 W [fun _ => f0, fun _ => f1, fun _ => f2] ⊥ := fun W hW => by
    obtain ⟨γ, hγ, hWb⟩ := Finset.mem_biUnion.mp hW
    obtain ⟨hWmin, hWM⟩ := branch_mem.mp hWb
    have hWp := hWmin.isPrime
    have hf0W : f0 ∈ W := hWmin.le (by rw [hI3_eq, hI2_eq]; exact Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))))
    have hf1W : f1 ∈ W := hWmin.le (by rw [hI3_eq, hI2_eq]; exact Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
    have hf2W : f2 ∈ W := hWmin.le (by rw [hI3_eq]; exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    refine ⟨Ideal.isPrime_bot, hWp, bot_le, hf0_ne, hf0W, fun H hHb => ?_⟩
    obtain ⟨hHmin, hHW⟩ := branch_mem.mp hHb
    have hHT5 : H ∈ T5 := Finset.mem_biUnion.mpr ⟨γ, hγ, branch_mem.mpr ⟨hHmin, hHW.trans hWM⟩⟩
    refine ⟨hHmin.isPrime, hWp, hHW, hf1_not H hHT5, hf1W, fun V hVb => ?_⟩
    obtain ⟨hVmin, hVW⟩ := branch_mem.mp hVb
    have hI2_V : I2 ≤ V := by rw [hI2_eq]; exact sup_le (hHmin.le.trans (le_sup_left.trans hVmin.le)) (le_sup_right.trans hVmin.le)
    have hVminI2 : I2.IsMinimalPrime V := by
      refine ⟨⟨hVmin.isPrime, hI2_V⟩, fun Q hQ hQV => ?_⟩
      have := hQ.1
      obtain ⟨H', hH'min, hH'Q⟩ := Ideal.exists_minimalPrimes_le (show cut ⊥ f0 ≤ Q from le_sup_left.trans (hI2_eq ▸ hQ.2))
      have hH'T5 : H' ∈ T5 := Finset.mem_biUnion.mpr ⟨γ, hγ, branch_mem.mpr ⟨hH'min, (hH'Q.trans hQV).trans (hVW.trans hWM)⟩⟩
      have hdQ : d6 Q ≤ 4 := by
        obtain ⟨V0, hV0, hV0Q⟩ := Ideal.exists_minimalPrimes_le (show cut H' f1 ≤ Q from sup_le hH'Q (le_sup_right.trans (hI2_eq ▸ hQ.2)))
        have hdH' : d6 H' = 5 := by have := next_dim6 Ideal.isPrime_bot hf0_ne hH'min; rw [ambient_dim6] at this; omega
        have hdV0 : d6 V0 = 4 := by have := next_dim6 hH'min.isPrime (hf1_not H' hH'T5) hV0; omega
        have := hV0Q.eq_or_lt.elim (fun h => by rw [h]) (fun h => (strict_dim6 hV0.isPrime hQ.1 h).le); omega
      have hdV : d6 V = 4 := by
        have hdH : d6 H = 5 := by have := next_dim6 Ideal.isPrime_bot hf0_ne hHmin; rw [ambient_dim6] at this; omega
        have := next_dim6 hHmin.isPrime (hf1_not H hHT5) hVmin; omega
      by_contra hne; have := strict_dim6 hQ.1 hVmin.isPrime (lt_of_le_not_ge hQV hne); omega
    have hVT4 : V ∈ T4 := Finset.mem_biUnion.mpr ⟨γ, hγ, branch_mem.mpr ⟨hVminI2, hVW.trans hWM⟩⟩
    refine ⟨hVmin.isPrime, hWp, hVW, hf2_not V hVT4, hf2W, fun W' hW'b => ?_⟩
    obtain ⟨hW'min, hW'W⟩ := branch_mem.mp hW'b
    have hI3_W' : I3 ≤ W' := by rw [hI3_eq]; exact sup_le (hI2_V.trans (le_sup_left.trans hW'min.le)) (le_sup_right.trans hW'min.le)
    exact le_antisymm hW'W (hWmin.2 ⟨hW'min.isPrime, hI3_W'⟩ hW'W)
  -- Step 4: Pick 2-branch cuts f3_0 ∈ R₀.floor k3, f3_1 ∈ R₁.floor 0
  let flag3 : Ideal Poly6 → Prop := fun W => baseOf6 (R₀.floor c.k3 : Set Poly6) W
  obtain ⟨f3_0, hf30_mem, hf30_av⟩ := choose_at6 (R₀.floor c.k3) (T3.filter fun W => ¬ flag3 W)
  obtain ⟨f3_1, hf31_mem, hf31_av⟩ := choose_at6 (R₁.floor 0) (T3.filter flag3)
  have hT3_cut : ∀ W ∈ T3, (flag3 W → f3_0 ∈ W ∧ f3_1 ∉ W) ∧ (¬ flag3 W → f3_0 ∉ W) := fun W hW => by
    obtain ⟨γ, hγ, hWb⟩ := Finset.mem_biUnion.mp hW
    obtain ⟨hWmin, hWM⟩ := branch_mem.mp hWb
    have hdW : d6 W = 3 := ((hT3_pass W hW).from_bot hWmin.isPrime (n := 3) (by simp)).1
    exact ⟨fun hfl => ⟨hfl f3_0 hf30_mem, fun hf31W => hOpen3 γ hγ W hWmin.isPrime hWM hdW hfl (hf31_av W (Finset.mem_filter.mpr ⟨hW, hfl⟩) hf31W)⟩,
      fun hnfl hf30W => hnfl (hf30_av W (Finset.mem_filter.mpr ⟨hW, hnfl⟩) hf30W)⟩
  let g3 : Move6 := fun W => if flag3 W then f3_1 else f3_0
  let T2 : Finset (Ideal Poly6) := T3.biUnion fun W => Δ.biUnion fun γ => branches (cut W (g3 W)) (mark6 M F γ)
  -- Helper: any dim 2 prime S ≤ mark6 M F γ with I3 ≤ S, f3_0 ∈ S, f3_1 ∈ S satisfies ray_collapse6_dim2 hypotheses
  have hW_dim2 : ∀ {γ : K} (_hγ : γ ∈ Δ) {S : Ideal Poly6} (_hS : S.IsPrime) (_hdS : d6 S = 2)
      (_hSM : S ≤ mark6 M F γ) (_hI3S : I3 ≤ S) (_hf30S : f3_0 ∈ S) (_hf31S : f3_1 ∈ S),
      ∀ W ∈ branches I3 S,
        Pass6 W [fun _ => f0, fun _ => f1, fun _ => f2] ⊥ ∧
        (flag3 W → f3_0 ∈ W ∧ f3_1 ∉ W ∧ (cut W f3_1).IsMinimalPrime S) ∧
        (¬ flag3 W → f3_0 ∉ W ∧ (cut W f3_0).IsMinimalPrime S) := fun {γ} hγ {S} hS hdS hSM _ hf30S hf31S W hWb => by
    obtain ⟨hWmin, hWS⟩ := branch_mem.mp hWb
    have hWT3 : W ∈ T3 := Finset.mem_biUnion.mpr ⟨γ, hγ, branch_mem.mpr ⟨hWmin, hWS.trans hSM⟩⟩
    have hdW : d6 W = 3 := ((hT3_pass W hWT3).from_bot hWmin.isPrime (n := 3) (by simp)).1
    have hmin_of : ∀ {f : Poly6}, f ∉ W → f ∈ S → (cut W f).IsMinimalPrime S := fun {f} hfn hfS => by
      refine ⟨⟨hS, cut_le.mpr ⟨hWS, hfS⟩⟩, fun Q hQ hQS => ?_⟩
      by_contra hne; have hlt := strict_dim6 hQ.1 hS (lt_of_le_not_ge hQS hne)
      have := hQ.1; obtain ⟨Q0, hQ0, hQ0Q⟩ := Ideal.exists_minimalPrimes_le hQ.2
      have := next_dim6 hWmin.isPrime hfn hQ0
      have := hQ0Q.eq_or_lt.elim (fun h => by rw [h]) (fun h => (strict_dim6 hQ0.isPrime hQ.1 h).le); omega
    exact ⟨hT3_pass W hWT3,
      fun hfl => ⟨(hT3_cut W hWT3).1 hfl |>.1, (hT3_cut W hWT3).1 hfl |>.2, hmin_of ((hT3_cut W hWT3).1 hfl).2 hf31S⟩,
      fun hnfl => ⟨(hT3_cut W hWT3).2 hnfl, hmin_of ((hT3_cut W hWT3).2 hnfl) hf30S⟩⟩
  let trapped2 : Ideal Poly6 → Prop := fun S =>
    S ∈ T2 ∧ baseOf6 (R₀.floor c.n3 : Set Poly6) S ∧ baseOf6 (R₁.floor c.n1 : Set Poly6) S
  have hT2_info : ∀ S ∈ T2, ∃ γ ∈ Δ, S.IsPrime ∧ d6 S = 2 ∧ Bound6 S 2 ∧ S ≤ mark6 M F γ ∧ I3 ≤ S := fun S hS => by
    obtain ⟨W, hWT3, hS1⟩ := Finset.mem_biUnion.mp hS
    obtain ⟨γ, hγ, hSb⟩ := Finset.mem_biUnion.mp hS1
    obtain ⟨hSmin, hSM⟩ := branch_mem.mp hSb
    obtain ⟨γ0, _, hWb⟩ := Finset.mem_biUnion.mp hWT3
    have hWp : W.IsPrime := (branch_mem.mp hWb).1.isPrime
    have hinfo := (hT3_pass W hWT3).from_bot hWp (n := 3) (by simp)
    have hgn : g3 W ∉ W := by dsimp [g3]; split_ifs with hfl; exact ((hT3_cut W hWT3).1 hfl).2; exact (hT3_cut W hWT3).2 hfl
    have hdS : d6 S = 2 := by have := next_dim6 hWp hgn hSmin; omega
    have hBS : Bound6 S 2 := after_prime6 hWp hinfo.2.1 hgn hSmin.le
    exact ⟨γ, hγ, hSmin.isPrime, hdS, hBS, hSM, (branch_mem.mp hWb).1.le.trans (le_sup_left.trans hSmin.le)⟩
  let Δ_2 := Δ.filter fun γ => ∃ S, trapped2 S ∧ S ≤ mark6 M F γ
  let Δ_deep := Δ.filter fun γ => ¬ ∃ S, trapped2 S ∧ S ≤ mark6 M F γ
  -- Step 5: Pick 2-branch cuts f4_0 ∈ R₀.floor n3, f4_1 ∈ R₁.floor n1 on T2_deep
  let T2_deep : Finset (Ideal Poly6) := T3.biUnion fun W => Δ_deep.biUnion fun γ => branches (cut W (g3 W)) (mark6 M F γ)
  let flag4 : Ideal Poly6 → Prop := fun S => baseOf6 (R₀.floor c.n3 : Set Poly6) S
  obtain ⟨f4_0, hf40_mem, hf40_av⟩ := choose_at6 (R₀.floor c.n3) (T2_deep.filter fun S => ¬ flag4 S)
  obtain ⟨f4_1, hf41_mem, hf41_av⟩ := choose_at6 (R₁.floor c.n1) (T2_deep.filter flag4)
  have hT2_deep_cut : ∀ S ∈ T2_deep, ¬ trapped2 S ∧ (flag4 S → f4_0 ∈ S ∧ f4_1 ∉ S) ∧ (¬ flag4 S → f4_0 ∉ S) := fun S hS => by
    obtain ⟨W, hWT3, hS1⟩ := Finset.mem_biUnion.mp hS
    obtain ⟨γ, hγd, hSb⟩ := Finset.mem_biUnion.mp hS1
    obtain ⟨hγΔ, hnot2⟩ := Finset.mem_filter.mp hγd
    have hST2 : S ∈ T2 := Finset.mem_biUnion.mpr ⟨W, hWT3, Finset.mem_biUnion.mpr ⟨γ, hγΔ, hSb⟩⟩
    have hnt : ¬ trapped2 S := fun ht => hnot2 ⟨S, ht, (branch_mem.mp hSb).2⟩
    refine ⟨hnt, fun hfl => ⟨hfl f4_0 hf40_mem, fun hf41S => hnt ⟨hST2, hfl, hf41_av S (Finset.mem_filter.mpr ⟨hS, hfl⟩) hf41S⟩⟩,
      fun hnfl hf40S => hnfl (hf40_av S (Finset.mem_filter.mpr ⟨hS, hnfl⟩) hf40S)⟩
  let g4 : Move6 := fun S => if flag4 S then f4_1 else f4_0
  have hg4_sz : ∀ S, Size6 (g4 S) (c.M4 D2 w2 A2 B2).cls (c.M4 D2 w2 A2 B2).b := fun S => by
    dsimp [g4]; split_ifs; exact hsz1_M4 (by omega) hf41_mem; exact hsz0_M4 (by omega) hf40_mem
  let T1 : Finset (Ideal Poly6) := T2_deep.biUnion fun S => Δ_deep.biUnion fun γ => branches (cut S (g4 S)) (mark6 M F γ)
  let trapped1 : Ideal Poly6 → Prop := fun C =>
    C ∈ T1 ∧ baseOf6 (R₀.floor c.n4 : Set Poly6) C ∧ baseOf6 (R₁.floor c.n1_C : Set Poly6) C
  let Δ_1 := Δ_deep.filter fun γ => ∃ C, trapped1 C ∧ C ≤ mark6 M F γ
  let Δ_0 := Δ_deep.filter fun γ => ¬ ∃ C, trapped1 C ∧ C ≤ mark6 M F γ
  -- Step 6: Pick 2-branch cuts f5_0 ∈ R₀.floor n4, f5_1 ∈ R₁.floor n1_C on T1_deep
  let T1_deep : Finset (Ideal Poly6) := T2_deep.biUnion fun S => Δ_0.biUnion fun γ => branches (cut S (g4 S)) (mark6 M F γ)
  let flag5 : Ideal Poly6 → Prop := fun C => baseOf6 (R₀.floor c.n4 : Set Poly6) C
  obtain ⟨f5_0, hf50_mem, hf50_av⟩ := choose_at6 (R₀.floor c.n4) (T1_deep.filter fun C => ¬ flag5 C)
  obtain ⟨f5_1, hf51_mem, hf51_av⟩ := choose_at6 (R₁.floor c.n1_C) (T1_deep.filter flag5)
  have hT1_deep_cut : ∀ C ∈ T1_deep, (flag5 C → f5_0 ∈ C ∧ f5_1 ∉ C) ∧ (¬ flag5 C → f5_0 ∉ C) := fun C hC => by
    obtain ⟨S, hS2d, hC1⟩ := Finset.mem_biUnion.mp hC
    obtain ⟨γ, hγ0, hCb⟩ := Finset.mem_biUnion.mp hC1
    obtain ⟨hγd, hnot1⟩ := Finset.mem_filter.mp hγ0
    have hCT1 : C ∈ T1 := Finset.mem_biUnion.mpr ⟨S, hS2d, Finset.mem_biUnion.mpr ⟨γ, hγd, hCb⟩⟩
    have hnt : ¬ trapped1 C := fun ht => hnot1 ⟨C, ht, (branch_mem.mp hCb).2⟩
    exact ⟨fun hfl => ⟨hfl f5_0 hf50_mem, fun hf51C => hnt ⟨hCT1, hfl, hf51_av C (Finset.mem_filter.mpr ⟨hC, hfl⟩) hf51C⟩⟩,
      fun hnfl hf50C => hnfl (hf50_av C (Finset.mem_filter.mpr ⟨hC, hnfl⟩) hf50C)⟩
  let g5 : Move6 := fun C => if flag5 C then f5_1 else f5_0
  have hg5_sz : ∀ C, Size6 (g5 C) (c.M4 D2 w2 A2 B2).cls (c.M4 D2 w2 A2 B2).b := fun C => by
    dsimp [g5]; split_ifs; exact hsz1_M4 (by omega) hf51_mem; exact hsz0_M4 (by omega) hf50_mem
  -- Weights & info at d6 = 1
  have hT1_info : ∀ C ∈ T1, ∃ γ ∈ Δ_deep, C.IsPrime ∧ d6 C = 1 ∧ Bound6 C 1 ∧ C ≤ mark6 M F γ ∧ I3 ≤ C := fun C hC => by
    obtain ⟨S, hS2d, hC1⟩ := Finset.mem_biUnion.mp hC
    obtain ⟨γ, hγd, hCb⟩ := Finset.mem_biUnion.mp hC1
    obtain ⟨hCmin, hCM⟩ := branch_mem.mp hCb
    obtain ⟨W, hWT3, hS1⟩ := Finset.mem_biUnion.mp hS2d
    obtain ⟨γ1, hγ1d, hSb⟩ := Finset.mem_biUnion.mp hS1
    have hST2 : S ∈ T2 := Finset.mem_biUnion.mpr ⟨W, hWT3, Finset.mem_biUnion.mpr ⟨γ1, (Finset.mem_filter.mp hγ1d).1, hSb⟩⟩
    obtain ⟨_, _, hSp, hdS, hBS, _, hI3S⟩ := hT2_info S hST2
    have hg4n : g4 S ∉ S := by dsimp [g4]; split_ifs with hfl; exact ((hT2_deep_cut S hS2d).2.1 hfl).2; exact (hT2_deep_cut S hS2d).2.2 hfl
    exact ⟨γ, hγd, hCmin.isPrime, by have := next_dim6 hSp hg4n hCmin; omega,
      after_prime6 hSp hBS hg4n hCmin.le, hCM, hI3S.trans (le_sup_left.trans hCmin.le)⟩
  have hS_dim1 : ∀ {γ : K} (_hγd : γ ∈ Δ_deep) {C : Ideal Poly6} (_hC : C.IsPrime) (_hdC : d6 C = 1)
      (_hCM : C ≤ mark6 M F γ) (_hI3C : I3 ≤ C) (_hf30C : f3_0 ∈ C) (_hf31C : f3_1 ∈ C)
      (_hf40C : f4_0 ∈ C) (_hf41C : f4_1 ∈ C),
      ∀ W ∈ branches I3 C,
        Pass6 W [fun _ => f0, fun _ => f1, fun _ => f2] ⊥ ∧
        ((flag3 W → f3_0 ∈ W ∧ f3_1 ∉ W) ∧ (¬ flag3 W → f3_0 ∉ W)) ∧
        ∀ S ∈ branches (cut W (g3 W)) C,
          ¬ trapped2 S ∧
          (flag4 S → f4_0 ∈ S ∧ f4_1 ∉ S ∧ (cut S f4_1).IsMinimalPrime C) ∧
          (¬ flag4 S → f4_0 ∉ S ∧ (cut S f4_0).IsMinimalPrime C) := fun {γ} hγd {C} hC hdC hCM _ _ _ hf40C hf41C W hWb => by
    obtain ⟨hWmin, hWC⟩ := branch_mem.mp hWb
    have hγΔ : γ ∈ Δ := (Finset.mem_filter.mp hγd).1
    have hWT3 : W ∈ T3 := Finset.mem_biUnion.mpr ⟨γ, hγΔ, branch_mem.mpr ⟨hWmin, hWC.trans hCM⟩⟩
    have hdW : d6 W = 3 := ((hT3_pass W hWT3).from_bot hWmin.isPrime (n := 3) (by simp)).1
    have hg3n : g3 W ∉ W := by dsimp [g3]; split_ifs with hfl; exact ((hT3_cut W hWT3).1 hfl).2; exact (hT3_cut W hWT3).2 hfl
    refine ⟨hT3_pass W hWT3, hT3_cut W hWT3, fun S hSb => ?_⟩
    obtain ⟨hSmin, hSC⟩ := branch_mem.mp hSb
    have hS2d : S ∈ T2_deep := Finset.mem_biUnion.mpr ⟨W, hWT3, Finset.mem_biUnion.mpr ⟨γ, hγd, branch_mem.mpr ⟨hSmin, hSC.trans hCM⟩⟩⟩
    have hdS : d6 S = 2 := by have := next_dim6 hWmin.isPrime hg3n hSmin; omega
    have hmin_of : ∀ {f : Poly6}, f ∉ S → f ∈ C → (cut S f).IsMinimalPrime C := fun {f} hfn hfC => by
      refine ⟨⟨hC, cut_le.mpr ⟨hSC, hfC⟩⟩, fun Q hQ hQC => ?_⟩
      by_contra hne; have hlt := strict_dim6 hQ.1 hC (lt_of_le_not_ge hQC hne)
      have := hQ.1; obtain ⟨Q0, hQ0, hQ0Q⟩ := Ideal.exists_minimalPrimes_le hQ.2
      have := next_dim6 hSmin.isPrime hfn hQ0
      have := hQ0Q.eq_or_lt.elim (fun h => by rw [h]) (fun h => (strict_dim6 hQ0.isPrime hQ.1 h).le); omega
    exact ⟨(hT2_deep_cut S hS2d).1,
      fun hfl => ⟨((hT2_deep_cut S hS2d).2.1 hfl).1, ((hT2_deep_cut S hS2d).2.1 hfl).2, hmin_of ((hT2_deep_cut S hS2d).2.1 hfl).2 hf41C⟩,
      fun hnfl => ⟨(hT2_deep_cut S hS2d).2.2 hnfl, hmin_of ((hT2_deep_cut S hS2d).2.2 hnfl) hf40C⟩⟩
  let H0 : Ideal Poly6 → Prop := fun M_p => ∃ γ ∈ Δ_0, M_p = mark6 M F γ
  have hH0_data : ∀ M_p, H0 M_p → M_p.IsPrime ∧
      (∀ W ∈ branches I3 M_p, Pass6 W [fun _ => f0, fun _ => f1, fun _ => f2] ⊥ ∧
        ((flag3 W → f3_0 ∈ W ∧ f3_1 ∉ W) ∧ (¬ flag3 W → f3_0 ∉ W)) ∧
        ∀ S ∈ branches (cut W (g3 W)) M_p,
          ((flag4 S → f4_0 ∈ S ∧ f4_1 ∉ S) ∧ (¬ flag4 S → f4_0 ∉ S)) ∧
          ∀ C ∈ branches (cut S (g4 S)) M_p,
            (flag5 C → f5_0 ∈ C ∧ f5_1 ∉ C ∧ (cut C f5_1).IsMinimalPrime M_p) ∧
            (¬ flag5 C → f5_0 ∉ C ∧ (cut C f5_0).IsMinimalPrime M_p)) := fun M_p ⟨γ, hγ0, hMeq⟩ => by
    subst hMeq
    have hγd : γ ∈ Δ_deep := (Finset.mem_filter.mp hγ0).1
    have hγΔ : γ ∈ Δ := (Finset.mem_filter.mp hγd).1
    have hMp := mark6_isPrime M F γ
    refine ⟨hMp, fun W hWb => ?_⟩
    obtain ⟨hWmin, hWM⟩ := branch_mem.mp hWb
    have hWT3 : W ∈ T3 := Finset.mem_biUnion.mpr ⟨γ, hγΔ, hWb⟩
    have hdW : d6 W = 3 := ((hT3_pass W hWT3).from_bot hWmin.isPrime (n := 3) (by simp)).1
    have hg3n : g3 W ∉ W := by dsimp [g3]; split_ifs with hfl; exact ((hT3_cut W hWT3).1 hfl).2; exact (hT3_cut W hWT3).2 hfl
    refine ⟨hT3_pass W hWT3, hT3_cut W hWT3, fun S hSb => ?_⟩
    obtain ⟨hSmin, hSM⟩ := branch_mem.mp hSb
    have hS2d : S ∈ T2_deep := Finset.mem_biUnion.mpr ⟨W, hWT3, Finset.mem_biUnion.mpr ⟨γ, hγd, hSb⟩⟩
    have hdS : d6 S = 2 := by have := next_dim6 hWmin.isPrime hg3n hSmin; omega
    have hg4n : g4 S ∉ S := by dsimp [g4]; split_ifs with hfl; exact ((hT2_deep_cut S hS2d).2.1 hfl).2; exact (hT2_deep_cut S hS2d).2.2 hfl
    refine ⟨(hT2_deep_cut S hS2d).2, fun C hCb => ?_⟩
    obtain ⟨hCmin, hCM⟩ := branch_mem.mp hCb
    have hC1d : C ∈ T1_deep := Finset.mem_biUnion.mpr ⟨S, hS2d, Finset.mem_biUnion.mpr ⟨γ, hγ0, hCb⟩⟩
    have hdC : d6 C = 1 := by have := next_dim6 hSmin.isPrime hg4n hCmin; omega
    have hmin_of : ∀ {f : Poly6}, f ∉ C → f ∈ mark6 M F γ → (cut C f).IsMinimalPrime (mark6 M F γ) := fun {f} hfn hfM => by
      refine ⟨⟨hMp, cut_le.mpr ⟨hCM, hfM⟩⟩, fun Q hQ hQM => ?_⟩
      by_contra hne; have hlt := strict_dim6 hQ.1 hMp (lt_of_le_not_ge hQM hne); rw [dim6_mark6] at hlt
      have := hQ.1; obtain ⟨Q0, hQ0, hQ0Q⟩ := Ideal.exists_minimalPrimes_le hQ.2
      have := next_dim6 hCmin.isPrime hfn hQ0
      have := hQ0Q.eq_or_lt.elim (fun h => by rw [h]) (fun h => (strict_dim6 hQ0.isPrime hQ.1 h).le); omega
    exact ⟨fun hfl => ⟨((hT1_deep_cut C hC1d).1 hfl).1, ((hT1_deep_cut C hC1d).1 hfl).2,
        hmin_of ((hT1_deep_cut C hC1d).1 hfl).2 (hBase1 γ hγΔ _ (R₁.rises (by omega) hf51_mem))⟩,
      fun hnfl => ⟨(hT1_deep_cut C hC1d).2 hnfl,
        hmin_of ((hT1_deep_cut C hC1d).2 hnfl) (hBase0 γ hγΔ _ (R₀.rises (by omega) hf50_mem))⟩⟩
  have hW_dim3 : ∀ {γ : K} (_hγ : γ ∈ Δ) {P : Ideal Poly6}, I3.IsMinimalPrime P → P ≤ mark6 M F γ →
      Bound6 P 3 ∧ (flag3 P → f3_1 ∉ P) ∧ (¬ flag3 P → f3_0 ∉ P) := fun {γ} hγ {P} hPmin hPM => by
    have hPT3 : P ∈ T3 := Finset.mem_biUnion.mpr ⟨γ, hγ, branch_mem.mpr ⟨hPmin, hPM⟩⟩
    exact ⟨((hT3_pass P hPT3).from_bot hPmin.isPrime (n := 3) (by simp)).2.1,
      fun hfl => ((hT3_cut P hPT3).1 hfl).2, fun hnfl => (hT3_cut P hPT3).2 hnfl⟩
  exact ⟨⟨hΔ, hoh_lo, hoh_hi, hs_orig, hD0, hS0, hsz0, hD1, hS1, hsz1, hBase0, hBase1,
    f0, f1, f2, f3_0, f3_1, f4_0, f4_1, f5_0, f5_1,
    hf0_mem, hf1_mem, hf2_mem, hf30_mem, hf31_mem, hf40_mem, hf41_mem, hf50_mem, hf51_mem,
    flag3, flag4, flag5, T2, T1⟩,
    ⟨hR0_eq, hR1_eq, hsz0_R0, hsz1_R1, hg4_sz, hg5_sz, hcoords, hW_dim3, hW_dim2,
      hT2_info, hT1_info, hS_dim1, hH0_data⟩⟩

private theorem mkSuite6Weights2 {u del} {M : P1.ModelAt H7065 u del} {Γ : Finset K}
    {F : P1.FamilyAt T7065 M Γ} {Δ : Finset K}
    {D2 w2 A2 B2 e q0 m2 lo hi : ℕ} {c : Suite6Cfg} {R₀ R₁ : Ramp6}
    (W : Suite6Base M F Δ D2 w2 A2 B2 e q0 m2 lo hi c R₀ R₁) (Kc : Suite6Core W)
    (hOpen5 : ∀ γ ∈ Δ, OpenAt6 R₀ 5 c.i1 (mark6 M F γ))
    (hOpen4 : ∀ γ ∈ Δ, OpenAt6 R₀ 4 c.i2 (mark6 M F γ))
    (hOpen3 : ∀ γ ∈ Δ, ∀ P : Ideal Poly6, P.IsPrime → P ≤ mark6 M F γ → d6 P = 3 →
      baseOf6 (R₀.floor c.k3 : Set Poly6) P → ¬ baseOf6 (R₁.floor 0 : Set Poly6) P) :
    Suite6Weights2 W Kc := by
  obtain ⟨⟨_, _, _, he, hq0, _⟩, _, _, ⟨hi12, hi2k3, hk3jcl, hjcln3, hn3n4, hn4m3, hj1n1, hn1C, hn1Cm2⟩,
    ⟨hpcl0, hpcl1, hpS0, hpS1, _, _, _, _, hsum_cl, hsum_S, _, _⟩,
    ⟨hw4cl0, hw4cl1, hw4ax0, hw4ax1, hw4aw0, hw4aw1, hw4pl0, hw4pl1, _, _, _, _, _, _⟩,
    ⟨hsky4, _, _, _, _, _⟩, _, _, _⟩ := W.hs
  have hD0 : Deep6Q R₀ e q0 c.m3 := W.hD0; have hS0 : Strong6Q R₀ e c.m3 := W.hS0
  have hD1 : Deep6Q R₁ e q0 m2 := W.hD1; have hS1 : Strong6Q R₁ e m2 := W.hS1
  let R1 := W.R1; let I3 := W.I3; let f0 := W.f0; let f1 := W.f1; let f2 := W.f2
  let f3_0 := W.f3_0; let f3_1 := W.f3_1
  have hf0_mem := W.hf0_mem; have hf1_mem := W.hf1_mem; have hf2_mem := W.hf2_mem
  have hf30_mem := W.hf30_mem; have hf31_mem := W.hf31_mem
  let flag3 := W.flag3; let v2_0 := W.v2_0; let v2_1 := W.v2_1
  have hsz0_R0 := @Kc.hsz0_R0; have hsz1_R1 := @Kc.hsz1_R1
  have hcoords := Kc.hcoords; have hW_dim2 := @Kc.hW_dim2
  have hv20_eq : ∀ S, v2_0 S = ∑ P ∈ (branches I3 S).filter (fun P => ¬ flag3 P),
      cost6 ⊥ P [f0, f1, f2] * cycleWeight (cut P f3_0) S := fun S => by
    dsimp [v2_0, Suite6Base.v2_0]; exact Finset.sum_congr (by ext P; simp [Suite6Base.notFlag3, flag3, I3]) fun _ _ => rfl
  have hsum2_0 : ∀ (D : Bounds6) (T : Finset (Ideal Poly6)),
      D.c 0 = c.R0.cls → D.b 0 = c.R0.b → D.c 1 = c.R0.cls → D.b 1 = c.R0.b →
      D.c 2 = c.R0.cls → D.b 2 = c.R0.b → D.c 3 = c.R0.cls → D.b 3 = c.R0.b →
      (∀ S ∈ T, ∃ γ ∈ Δ, S.IsPrime ∧ d6 S = 2 ∧ S ≤ mark6 M F γ ∧ I3 ≤ S ∧ f3_0 ∈ S ∧ f3_1 ∈ S) →
      (∑ S ∈ T, (v2_0 S : ℚ) * mass6 D S {4, 5}) ≤ area6 D := fun D T hc0 hb0 hc1 hb1 hc2 hb2 hc3 hb3 hT =>
    sum_branch2_dim2 D W.notFlag3
      (hc0.symm ▸ hb0.symm ▸ hsz0_R0 (Nat.zero_le _) hf0_mem)
      (hc1.symm ▸ hb1.symm ▸ hsz0_R0 (by omega) hf1_mem)
      (hc2.symm ▸ hb2.symm ▸ hsz0_R0 (by omega) hf2_mem)
      (hc3.symm ▸ hb3.symm ▸ hsz0_R0 (by omega) hf30_mem) T fun S hST W hWm => by
        obtain ⟨γ, hγ, hSp, hdS, hSM, hI3S, hf30S, hf31S⟩ := hT S hST
        obtain ⟨hWb, hnfl⟩ := Finset.mem_filter.mp hWm
        have hw := hW_dim2 hγ hSp hdS hSM hI3S hf30S hf31S W hWb
        exact ⟨hw.1, (hw.2.2 hnfl).1, (hw.2.2 hnfl).2⟩
  have hsum2_1 : ∀ (D : Bounds6) (T : Finset (Ideal Poly6)),
      D.c 0 = c.R0.cls → D.b 0 = c.R0.b → D.c 1 = c.R0.cls → D.b 1 = c.R0.b →
      D.c 2 = c.R0.cls → D.b 2 = c.R0.b → D.c 3 = R1.cls → D.b 3 = R1.b →
      (∀ S ∈ T, ∃ γ ∈ Δ, S.IsPrime ∧ d6 S = 2 ∧ S ≤ mark6 M F γ ∧ I3 ≤ S ∧ f3_0 ∈ S ∧ f3_1 ∈ S) →
      (∑ S ∈ T, (v2_1 S : ℚ) * mass6 D S {4, 5}) ≤ area6 D := fun D T hc0 hb0 hc1 hb1 hc2 hb2 hc3 hb3 hT =>
    sum_branch2_dim2 D flag3
      (hc0.symm ▸ hb0.symm ▸ hsz0_R0 (Nat.zero_le _) hf0_mem)
      (hc1.symm ▸ hb1.symm ▸ hsz0_R0 (by omega) hf1_mem)
      (hc2.symm ▸ hb2.symm ▸ hsz0_R0 (by omega) hf2_mem)
      (hc3.symm ▸ hb3.symm ▸ hsz1_R1 (Nat.zero_le _) hf31_mem) T fun S hST W hWm => by
        obtain ⟨γ, hγ, hSp, hdS, hSM, hI3S, hf30S, hf31S⟩ := hT S hST
        obtain ⟨hWb, hfl⟩ := Finset.mem_filter.mp hWm
        have hw := hW_dim2 hγ hSp hdS hSM hI3S hf30S hf31S W hWb
        exact ⟨hw.1, (hw.2.1 hfl).2.1, (hw.2.1 hfl).2.2⟩
  -- Fractional weight lemmas at d6 = 2
  have hwt2_claw : ∀ {γ : K} (_hγ : γ ∈ Δ) {S : Ideal Poly6}, S.IsPrime → d6 S = 2 → S ≤ mark6 M F γ →
      awake6 (liftIdeal6 S) → baseOf6 (R₀.floor c.j_cl : Set Poly6) S → baseOf6 (R₁.floor c.j1 : Set Poly6) S →
      (1 : ℚ) ≤ (v2_0 S : ℚ) / (c.w4_claw_0 e q0 : ℚ) + (v2_1 S : ℚ) / (c.w4_claw_1 e q0 : ℚ) := fun {γ} hγ {S} hS hdS hSM haw hb0 hb1 => by
    have hI3S : I3 ≤ S := by
      simp only [I3, Suite6Base.I3, Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq]
      refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr (hb0 _ (R₀.rises (Nat.zero_le _) hf0_mem)))
        (sup_le ((Ideal.span_singleton_le_iff_mem _).mpr (hb0 _ (R₀.rises (by omega) hf1_mem)))
          ((Ideal.span_singleton_le_iff_mem _).mpr (hb0 _ (R₀.rises (by omega) hf2_mem))))
    have hf30S : f3_0 ∈ S := hb0 _ (R₀.rises hk3jcl hf30_mem)
    have hf31S : f3_1 ∈ S := hb1 _ (R₁.rises (Nat.zero_le _) hf31_mem)
    have hbel : BelowPoint6 S := ⟨parameter5, jetPoint5 M F γ, mark6_eq_locus6 M F γ ▸ hSM⟩
    have hrc := ray_collapse6_dim2 hS hdS hbel hpcl0 hpcl1 flag3 hI3S hf30S hf31S
      (fun W hW => ⟨(hW_dim2 hγ hS hdS hSM hI3S hf30S hf31S W hW).2.1, (hW_dim2 hγ hS hdS hSM hI3S hf30S hf31S W hW).2.2⟩)
      (W4 := c.W4_claw e q0) fun c0 => fee4_awake_ray6 c0 hS he hq0 hpcl0 hpcl1 haw hdS.le
        hD0 hS0 (by omega) hb0 hD1 hS1 (by omega) hb1 hf0_mem hf1_mem hf2_mem hf30_mem hf31_mem
        (Nat.zero_le _) (by omega) (by omega) hk3jcl c.l3_cl rfl
        (by unfold Suite6Cfg.sum4_cl at hsum_cl; omega)
        (by have h := Nat.mul_div_le (1000 * c.vol4_cl) (1001 * (q0 * e ^ 3))
            simpa [Suite6Cfg.W4_claw, Suite6Cfg.vol4_cl] using h)
    rw [hv20_eq]; exact one_le_frac_of_ray hpcl0 hpcl1 hw4cl0 hw4cl1 hrc
  have hwt2_ax : ∀ {γ : K} (_hγ : γ ∈ Δ) {S : Ideal Poly6}, S.IsPrime → d6 S = 2 → S ≤ mark6 M F γ →
      (∃ x y, Axes6 (liftIdeal6 S) x y) → baseOf6 (R₀.floor c.n3 : Set Poly6) S → baseOf6 (R₁.floor c.n1 : Set Poly6) S →
      (1 : ℚ) ≤ (v2_0 S : ℚ) / (c.w4_ax_0 e q0 : ℚ) + (v2_1 S : ℚ) / (c.w4_ax_1 e q0 : ℚ) := fun {γ} hγ {S} hS hdS hSM ⟨x, y, hxy⟩ hb0 hb1 => by
    have hI3S : I3 ≤ S := by
      simp only [I3, Suite6Base.I3, Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq]
      refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr (hb0 _ (R₀.rises (Nat.zero_le _) hf0_mem)))
        (sup_le ((Ideal.span_singleton_le_iff_mem _).mpr (hb0 _ (R₀.rises (by omega) hf1_mem)))
          ((Ideal.span_singleton_le_iff_mem _).mpr (hb0 _ (R₀.rises (by omega) hf2_mem))))
    have hf30S : f3_0 ∈ S := hb0 _ (R₀.rises (by omega) hf30_mem)
    have hf31S : f3_1 ∈ S := hb1 _ (R₁.rises (Nat.zero_le _) hf31_mem)
    have hbel : BelowPoint6 S := ⟨parameter5, jetPoint5 M F γ, mark6_eq_locus6 M F γ ▸ hSM⟩
    have hrc := ray_collapse6_dim2 hS hdS hbel hpS0 hpS1 flag3 hI3S hf30S hf31S
      (fun W hW => ⟨(hW_dim2 hγ hS hdS hSM hI3S hf30S hf31S W hW).2.1, (hW_dim2 hγ hS hdS hSM hI3S hf30S hf31S W hW).2.2⟩)
      (W4 := c.W4_ax e q0) fun c0 => fee4_axes_ray6 c0 hS he hq0 hpS0 hpS1 hxy hdS.le
        hD0 hS0 (by omega) hb0 hD1 hS1 (by omega) hb1 hf0_mem hf1_mem hf2_mem hf30_mem hf31_mem
        (Nat.zero_le _) (by omega) (by omega) (by omega) c.l3_S rfl
        (by unfold Suite6Cfg.sum4_S at hsum_S; omega)
        (by have h := Nat.mul_div_le (1000 * c.vol4_S) (1001 * (q0 ^ 2 * e ^ 2))
            simpa [Suite6Cfg.W4_ax, Suite6Cfg.vol4_S] using h)
    rw [hv20_eq]; exact one_le_frac_of_ray hpS0 hpS1 hw4ax0 hw4ax1 hrc
  have hwt2_aw : ∀ {γ : K} (_hγ : γ ∈ Δ) {S : Ideal Poly6}, S.IsPrime → d6 S = 2 → S ≤ mark6 M F γ →
      awake6 (liftIdeal6 S) → baseOf6 (R₀.floor c.n3 : Set Poly6) S → baseOf6 (R₁.floor c.n1 : Set Poly6) S →
      (1 : ℚ) ≤ (v2_0 S : ℚ) / (c.w4_aw_0 e q0 : ℚ) + (v2_1 S : ℚ) / (c.w4_aw_1 e q0 : ℚ) := fun {γ} hγ {S} hS hdS hSM haw hb0 hb1 => by
    have hI3S : I3 ≤ S := by
      simp only [I3, Suite6Base.I3, Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq]
      refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr (hb0 _ (R₀.rises (Nat.zero_le _) hf0_mem)))
        (sup_le ((Ideal.span_singleton_le_iff_mem _).mpr (hb0 _ (R₀.rises (by omega) hf1_mem)))
          ((Ideal.span_singleton_le_iff_mem _).mpr (hb0 _ (R₀.rises (by omega) hf2_mem))))
    have hf30S : f3_0 ∈ S := hb0 _ (R₀.rises (by omega) hf30_mem)
    have hf31S : f3_1 ∈ S := hb1 _ (R₁.rises (Nat.zero_le _) hf31_mem)
    have hbel : BelowPoint6 S := ⟨parameter5, jetPoint5 M F γ, mark6_eq_locus6 M F γ ▸ hSM⟩
    have hrc := ray_collapse6_dim2 hS hdS hbel hpS0 hpS1 flag3 hI3S hf30S hf31S
      (fun W hW => ⟨(hW_dim2 hγ hS hdS hSM hI3S hf30S hf31S W hW).2.1, (hW_dim2 hγ hS hdS hSM hI3S hf30S hf31S W hW).2.2⟩)
      (W4 := c.W4_aw e q0) fun c0 => fee4_awake_ray6 c0 hS he hq0 hpS0 hpS1 haw hdS.le
        hD0 hS0 (by omega) hb0 hD1 hS1 (by omega) hb1 hf0_mem hf1_mem hf2_mem hf30_mem hf31_mem
        (Nat.zero_le _) (by omega) (by omega) (by omega) c.l3_S rfl
        (by unfold Suite6Cfg.sum4_S at hsum_S; omega)
        (by have h := Nat.mul_div_le (1000 * c.vol4_S) (1001 * (q0 * e ^ 3))
            simpa [Suite6Cfg.W4_aw, Suite6Cfg.vol4_S] using h)
    rw [hv20_eq]; exact one_le_frac_of_ray hpS0 hpS1 hw4aw0 hw4aw1 hrc
  have hwt2_pl : ∀ {γ : K} (_hγ : γ ∈ Δ) {S : Ideal Poly6}, S.IsPrime → d6 S = 2 → S ≤ mark6 M F γ →
      baseOf6 (R₀.floor c.n3 : Set Poly6) S → baseOf6 (R₁.floor c.n1 : Set Poly6) S →
      (1 : ℚ) ≤ (v2_0 S : ℚ) / (c.w4_pl_0 e : ℚ) + (v2_1 S : ℚ) / (c.w4_pl_1 e : ℚ) := fun {γ} hγ {S} hS hdS hSM hb0 hb1 => by
    have hI3S : I3 ≤ S := by
      simp only [I3, Suite6Base.I3, Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq]
      refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr (hb0 _ (R₀.rises (Nat.zero_le _) hf0_mem)))
        (sup_le ((Ideal.span_singleton_le_iff_mem _).mpr (hb0 _ (R₀.rises (by omega) hf1_mem)))
          ((Ideal.span_singleton_le_iff_mem _).mpr (hb0 _ (R₀.rises (by omega) hf2_mem))))
    have hf30S : f3_0 ∈ S := hb0 _ (R₀.rises (by omega) hf30_mem)
    have hf31S : f3_1 ∈ S := hb1 _ (R₁.rises (Nat.zero_le _) hf31_mem)
    have hbel : BelowPoint6 S := ⟨parameter5, jetPoint5 M F γ, mark6_eq_locus6 M F γ ▸ hSM⟩
    have hrc := ray_collapse6_dim2 hS hdS hbel hpS0 hpS1 flag3 hI3S hf30S hf31S
      (fun W hW => ⟨(hW_dim2 hγ hS hdS hSM hI3S hf30S hf31S W hW).2.1, (hW_dim2 hγ hS hdS hSM hI3S hf30S hf31S W hW).2.2⟩)
      (W4 := c.W4_pl e) fun c0 => fee4_plain_ray6 c0 hS he hpS0 hpS1 hdS.le
        hD0 hS0 (by omega) hb0 hD1 hS1 (by omega) hb1 hf0_mem hf1_mem hf2_mem hf30_mem hf31_mem
        (Nat.zero_le _) (by omega) (by omega) (by omega) c.l3_S rfl
        (by unfold Suite6Cfg.sum4_S at hsum_S; omega)
        (by have h := Nat.mul_div_le (1000 * c.vol4_S) (1001 * e ^ 4)
            simpa [Suite6Cfg.W4_pl, Suite6Cfg.vol4_S] using h)
    rw [hv20_eq]; exact one_le_frac_of_ray hpS0 hpS1 hw4pl0 hw4pl1 hrc
  -- Helper: single-prime mass upper bound at d6 = 2
  have hsingle2 : ∀ (s4 s5 : Slab6) {γ : K} (_hγ : γ ∈ Δ) {S : Ideal Poly6},
      S.IsPrime → d6 S = 2 → S ≤ mark6 M F γ → I3 ≤ S → f3_0 ∈ S → f3_1 ∈ S →
      (v2_0 S : ℚ) * mass6 (frame6 (c.sPair c.R0 s4 s5) (hcoords c.R0 s4 s5)) S {4, 5} ≤
        (i6ZTuple (c.sPair c.R0 s4 s5) : ℚ) / 36 ∧
      (v2_1 S : ℚ) * mass6 (frame6 (c.sPair R1 s4 s5) (hcoords R1 s4 s5)) S {4, 5} ≤
        (i6ZTuple (c.sPair R1 s4 s5) : ℚ) / 36 := fun s4 s5 {γ} hγ {S} hS hdS hSM hI3S hf30S hf31S => by
    have h0 := hsum2_0 (frame6 (c.sPair c.R0 s4 s5) (hcoords c.R0 s4 s5)) {S}
      rfl rfl rfl rfl rfl rfl rfl rfl (fun _ h => by rw [Finset.mem_singleton.mp h]; exact ⟨γ, hγ, hS, hdS, hSM, hI3S, hf30S, hf31S⟩)
    have h1 := hsum2_1 (frame6 (c.sPair R1 s4 s5) (hcoords R1 s4 s5)) {S}
      rfl rfl rfl rfl rfl rfl rfl rfl (fun _ h => by rw [Finset.mem_singleton.mp h]; exact ⟨γ, hγ, hS, hdS, hSM, hI3S, hf30S, hf31S⟩)
    rw [Finset.sum_singleton, area6_frame6] at h0 h1; exact ⟨h0, h1⟩
  -- Helper: Guard 1 (Sky4) kills any d6 V = 2 with graph6 parameter5 ∈ V, z - z_γ ∉ V, trapping (j_cl, j1)
  have hno_sky4 : ∀ {γ : K} (_hγ : γ ∈ Δ) {V : Ideal Poly6}, V.IsPrime → d6 V = 2 → Bound6 V 2 →
      V ≤ mark6 M F γ → graph6 parameter5 ∈ V →
      Polynomial.C (MvPolynomial.X (4 : Fin 5) - MvPolynomial.C (jetPoint5 M F γ 4)) ∉ V →
      baseOf6 (R₀.floor c.j_cl : Set Poly6) V → baseOf6 (R₁.floor c.j1 : Set Poly6) V → False := fun {γ} hγ {V} hV hdV hBV hVM hgV hzV hb0 hb1 => by
    have hI3V : I3 ≤ V := by
      simp only [I3, Suite6Base.I3, Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq]
      refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr (hb0 _ (R₀.rises (Nat.zero_le _) hf0_mem)))
        (sup_le ((Ideal.span_singleton_le_iff_mem _).mpr (hb0 _ (R₀.rises (by omega) hf1_mem)))
          ((Ideal.span_singleton_le_iff_mem _).mpr (hb0 _ (R₀.rises (by omega) hf2_mem))))
    have hwt := hwt2_claw hγ hV hdV hVM (Or.inr (movingAt6_of_graph6_mem hV hgV)) hb0 hb1
    have hle0 := graph_line6_dim2 M F γ (D := frame6 c.sSky4_0 (hcoords c.R0 slabRAY4 slabV1)) hV hdV hBV hgV hVM hzV
      ⟨⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, le_rfl⟩ ⟨⟨⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩, Nat.zero_le _⟩, le_rfl⟩
    have hle1 := graph_line6_dim2 M F γ (D := frame6 (c.sSky4_1 D2 w2 A2 B2) (hcoords R1 slabRAY4 slabV1)) hV hdV hBV hgV hVM hzV
      ⟨⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, le_rfl⟩ ⟨⟨⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩, Nat.zero_le _⟩, le_rfl⟩
    obtain ⟨hB0, hB1⟩ := hsingle2 slabRAY4 slabV1 hγ hV hdV hVM hI3V (hb0 _ (R₀.rises hk3jcl hf30_mem)) (hb1 _ (R₁.rises (Nat.zero_le _) hf31_mem))
    have hbd := frac_bound_single (by positivity) (by positivity) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity) hwt hle0 hle1 hB0 hB1
    exact not_lt_of_ge hbd (z_lt_div_sum hw4cl0 hw4cl1 hsky4)
  -- Helper: clearOn6Pair R₀ c.j_cl R₁ c.j1 C for any dim-1 prime C ≤ pointKer5 (jetPoint5 M F γ) with variesAt5 C 4
  have hclear_curve : ∀ {γ : K} (_hγ : γ ∈ Δ) {C : Ideal Poly5s}, C.IsPrime → d5s C = 1 →
      locus6 parameter5 C ≤ mark6 M F γ → variesAt5 C 4 →
      clearOn6Pair R₀ c.j_cl R₁ c.j1 C := fun {γ} hγ {C} hC hdC hCM hdomZ Q hQ hQC hb0 hb1 => by
    by_contra hnot
    have hlt : Q < C := lt_of_le_of_ne hQC fun h => hnot h.ge
    let V := locus6 parameter5 Q
    have hVp : V.IsPrime := locus6_prime hQ parameter5
    have hVlt : V < locus6 parameter5 C := lt_of_le_of_ne (fun f hf => hQC (mem_locus6.mp hf)) fun heq => by
      have : Q = C := by rw [← locus6_comap parameter5 Q, ← locus6_comap parameter5 C]; exact congrArg (Ideal.comap Polynomial.C) heq
      exact hlt.ne this
    have hVM : V ≤ mark6 M F γ := hVlt.le.trans hCM
    have hdV_ge : 2 ≤ d6 V := by
      have := strict_dim6 hVp (locus6_prime hC parameter5) hVlt
      rw [locus6_dim parameter5 C, hdC] at this; omega
    have hdV_lt5 : d6 V < 5 := hOpen5 γ hγ V hVp hVM (baseOf6_mono (R₀.rises (by omega)) hb0)
    have hdV_lt4 : d6 V < 4 := hOpen4 γ hγ V hVp hVM (baseOf6_mono (R₀.rises (by omega)) hb0)
    have hdV_ne3 : d6 V ≠ 3 := fun hd3 =>
      hOpen3 γ hγ V hVp hVM hd3 (baseOf6_mono (R₀.rises hk3jcl) hb0) (baseOf6_mono (R₁.rises (Nat.zero_le _)) hb1)
    have hdV : d6 V = 2 := by omega
    have hBV : Bound6 V 2 := by
      have hI3V : I3 ≤ V := by
        simp only [I3, Suite6Base.I3, Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq]
        refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr (hb0 _ (R₀.rises (Nat.zero_le _) hf0_mem)))
          (sup_le ((Ideal.span_singleton_le_iff_mem _).mpr (hb0 _ (R₀.rises (by omega) hf1_mem)))
            ((Ideal.span_singleton_le_iff_mem _).mpr (hb0 _ (R₀.rises (by omega) hf2_mem))))
      obtain ⟨P, hPmin, hPV⟩ := Ideal.exists_minimalPrimes_le hI3V
      obtain ⟨hBP, hP1, hP0⟩ := Kc.hW_dim3 hγ hPmin (hPV.trans hVM)
      by_cases hfl : flag3 P
      · exact after_prime6 hPmin.isPrime hBP (hP1 hfl) (cut_le.mpr ⟨hPV, hb1 _ (R₁.rises (Nat.zero_le _) hf31_mem)⟩)
      · exact after_prime6 hPmin.isPrime hBP (hP0 hfl) (cut_le.mpr ⟨hPV, hb0 _ (R₀.rises hk3jcl hf30_mem)⟩)
    have hzV : Polynomial.C (MvPolynomial.X (4 : Fin 5) - MvPolynomial.C (jetPoint5 M F γ 4)) ∉ V := fun hmem => by
      have hq : MvPolynomial.X (4 : Fin 5) - MvPolynomial.C (jetPoint5 M F γ 4) ∈ C :=
        hQC (by rwa [mem_locus6, Polynomial.eval_C] at hmem)
      exact hdomZ (Polynomial.X - Polynomial.C (jetPoint5 M F γ 4)) (Polynomial.X_sub_C_ne_zero _) (by
        simpa [Polynomial.aeval_X, Polynomial.aeval_C] using hq)
    exact hno_sky4 hγ hVp hdV hBV hVM (graph6_mem parameter5 Q) hzV hb0 hb1
  exact ⟨hsum2_0, hsum2_1, hwt2_ax, hwt2_aw, hwt2_pl, hsingle2, hno_sky4, hclear_curve⟩

private theorem mkSuite6Weights1 {u del} {M : P1.ModelAt H7065 u del} {Γ : Finset K}
    {F : P1.FamilyAt T7065 M Γ} {Δ : Finset K}
    {D2 w2 A2 B2 e q0 m2 lo hi : ℕ} {c : Suite6Cfg} {R₀ R₁ : Ramp6}
    (W : Suite6Base M F Δ D2 w2 A2 B2 e q0 m2 lo hi c R₀ R₁) (Kc : Suite6Core W) : Suite6Weights1 W Kc := by
  obtain ⟨⟨_, _, _, he, hq0, _⟩, _, _, ⟨hi12, hi2k3, hk3jcl, hjcln3, hn3n4, hn4m3, hj1n1, hn1C, hn1Cm2⟩,
    ⟨_, _, _, _, hpC0, hpC1, _, _, _, _, hsum_C, _⟩,
    ⟨_, _, _, _, _, _, _, _, hw5ax0, hw5ax1, hw5pl0, hw5pl1, _, _⟩, _, _, _, _⟩ := W.hs
  have hD0 : Deep6Q R₀ e q0 c.m3 := W.hD0; have hS0 : Strong6Q R₀ e c.m3 := W.hS0
  have hD1 : Deep6Q R₁ e q0 m2 := W.hD1; have hS1 : Strong6Q R₁ e m2 := W.hS1
  let R1 := W.R1; let I3 := W.I3; let f0 := W.f0; let f1 := W.f1; let f2 := W.f2
  let f3_0 := W.f3_0; let f3_1 := W.f3_1; let f4_0 := W.f4_0; let f4_1 := W.f4_1
  have hf0_mem := W.hf0_mem; have hf1_mem := W.hf1_mem; have hf2_mem := W.hf2_mem
  have hf30_mem := W.hf30_mem; have hf31_mem := W.hf31_mem; have hf40_mem := W.hf40_mem; have hf41_mem := W.hf41_mem
  let flag3 := W.flag3; let flag4 := W.flag4; let g3 := W.g3; let g4 := W.g4
  let Δ_deep := W.Δ_deep; let v1_0 := W.v1_0; let v1_1 := W.v1_1
  have hsz0_R0 := @Kc.hsz0_R0; have hsz1_R1 := @Kc.hsz1_R1; have hg4_sz := Kc.hg4_sz
  have hcoords := Kc.hcoords; have hS_dim1 := @Kc.hS_dim1
  have hv10_eq : ∀ C, v1_0 C = ∑ P ∈ (branches I3 C).filter (fun P => ¬ flag3 P),
      cost6 ⊥ P [f0, f1, f2] * ∑ S ∈ branches (cut P f3_0) C, cycleWeight (cut P f3_0) S * cycleWeight (cut S (g4 S)) C := fun C => by
    dsimp [v1_0, Suite6Base.v1_0]; exact Finset.sum_congr (by ext P; simp [Suite6Base.notFlag3, flag3, I3]) fun _ _ => rfl
  have hwt1_ax : ∀ {γ : K} (_hγd : γ ∈ Δ_deep) {C : Ideal Poly6}, C.IsPrime → d6 C = 1 → C ≤ mark6 M F γ →
      (∃ x y, Axes6 (liftIdeal6 C) x y) → baseOf6 (R₀.floor c.n4 : Set Poly6) C → baseOf6 (R₁.floor c.n1_C : Set Poly6) C →
      (1 : ℚ) ≤ (v1_0 C : ℚ) / (c.w5_ax_0 e q0 : ℚ) + (v1_1 C : ℚ) / (c.w5_ax_1 e q0 : ℚ) := fun {γ} hγd {C} hC hdC hCM ⟨x, y, hxy⟩ hb0 hb1 => by
    have hI3C : I3 ≤ C := by
      simp only [I3, Suite6Base.I3, Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq]
      refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr (hb0 _ (R₀.rises (Nat.zero_le _) hf0_mem)))
        (sup_le ((Ideal.span_singleton_le_iff_mem _).mpr (hb0 _ (R₀.rises (by omega) hf1_mem)))
          ((Ideal.span_singleton_le_iff_mem _).mpr (hb0 _ (R₀.rises (by omega) hf2_mem))))
    have hf30C : f3_0 ∈ C := hb0 _ (R₀.rises (by omega) hf30_mem)
    have hf31C : f3_1 ∈ C := hb1 _ (R₁.rises (Nat.zero_le _) hf31_mem)
    have hf40C : f4_0 ∈ C := hb0 _ (R₀.rises (by omega) hf40_mem)
    have hf41C : f4_1 ∈ C := hb1 _ (R₁.rises (by omega) hf41_mem)
    have hbel : BelowPoint6 C := ⟨parameter5, jetPoint5 M F γ, mark6_eq_locus6 M F γ ▸ hCM⟩
    have hrc := ray_collapse6_dim1 hC hdC hbel hpC0 hpC1 flag3 flag4 hI3C hf30C hf31C hf40C hf41C
      (fun W hW => (hS_dim1 hγd hC hdC hCM hI3C hf30C hf31C hf40C hf41C W hW).2.1)
      (fun W hW S hS => ⟨((hS_dim1 hγd hC hdC hCM hI3C hf30C hf31C hf40C hf41C W hW).2.2 S hS).2.1,
        ((hS_dim1 hγd hC hdC hCM hI3C hf30C hf31C hf40C hf41C W hW).2.2 S hS).2.2⟩)
      (W5 := c.W5_ax e q0) fun c0 d0 => fee5_axes_ray6 c0 d0 hC he hq0 hpC0 hpC1 hxy hdC.le
        hD0 hS0 (by omega) hb0 hD1 hS1 (by omega) hb1 hf0_mem hf1_mem hf2_mem hf30_mem hf31_mem hf40_mem hf41_mem
        (Nat.zero_le _) (by omega) (by omega) (by omega) (by omega) (by omega) c.l3_C c.l4_C rfl rfl
        (by unfold Suite6Cfg.sum5_C at hsum_C; omega)
        (by have h := Nat.mul_div_le (1000 * c.vol5_C) (1001 * (q0 ^ 2 * e ^ 3))
            simpa [Suite6Cfg.W5_ax, Suite6Cfg.vol5_C] using h)
    rw [hv10_eq]; exact one_le_frac_of_ray hpC0 hpC1 hw5ax0 hw5ax1 hrc
  have hwt1_pl : ∀ {γ : K} (_hγd : γ ∈ Δ_deep) {C : Ideal Poly6}, C.IsPrime → d6 C = 1 → C ≤ mark6 M F γ →
      baseOf6 (R₀.floor c.n4 : Set Poly6) C → baseOf6 (R₁.floor c.n1_C : Set Poly6) C →
      (1 : ℚ) ≤ (v1_0 C : ℚ) / (c.w5_pl_0 e : ℚ) + (v1_1 C : ℚ) / (c.w5_pl_1 e : ℚ) := fun {γ} hγd {C} hC hdC hCM hb0 hb1 => by
    have hI3C : I3 ≤ C := by
      simp only [I3, Suite6Base.I3, Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq]
      refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr (hb0 _ (R₀.rises (Nat.zero_le _) hf0_mem)))
        (sup_le ((Ideal.span_singleton_le_iff_mem _).mpr (hb0 _ (R₀.rises (by omega) hf1_mem)))
          ((Ideal.span_singleton_le_iff_mem _).mpr (hb0 _ (R₀.rises (by omega) hf2_mem))))
    have hf30C : f3_0 ∈ C := hb0 _ (R₀.rises (by omega) hf30_mem)
    have hf31C : f3_1 ∈ C := hb1 _ (R₁.rises (Nat.zero_le _) hf31_mem)
    have hf40C : f4_0 ∈ C := hb0 _ (R₀.rises (by omega) hf40_mem)
    have hf41C : f4_1 ∈ C := hb1 _ (R₁.rises (by omega) hf41_mem)
    have hbel : BelowPoint6 C := ⟨parameter5, jetPoint5 M F γ, mark6_eq_locus6 M F γ ▸ hCM⟩
    have hrc := ray_collapse6_dim1 hC hdC hbel hpC0 hpC1 flag3 flag4 hI3C hf30C hf31C hf40C hf41C
      (fun W hW => (hS_dim1 hγd hC hdC hCM hI3C hf30C hf31C hf40C hf41C W hW).2.1)
      (fun W hW S hS => ⟨((hS_dim1 hγd hC hdC hCM hI3C hf30C hf31C hf40C hf41C W hW).2.2 S hS).2.1,
        ((hS_dim1 hγd hC hdC hCM hI3C hf30C hf31C hf40C hf41C W hW).2.2 S hS).2.2⟩)
      (W5 := c.W5_pl e) fun c0 d0 => fee5_plain_ray6 c0 d0 hC he hpC0 hpC1 hdC.le
        hD0 hS0 (by omega) hb0 hD1 hS1 (by omega) hb1 hf0_mem hf1_mem hf2_mem hf30_mem hf31_mem hf40_mem hf41_mem
        (Nat.zero_le _) (by omega) (by omega) (by omega) (by omega) (by omega) c.l3_C c.l4_C rfl rfl
        (by unfold Suite6Cfg.sum5_C at hsum_C; omega)
        (by have h := Nat.mul_div_le (1000 * c.vol5_C) (1001 * e ^ 5)
            simpa [Suite6Cfg.W5_pl, Suite6Cfg.vol5_C] using h)
    rw [hv10_eq]; exact one_le_frac_of_ray hpC0 hpC1 hw5pl0 hw5pl1 hrc
  -- Helper: sum_branch2_dim1 for arbitrary slot 5 with slot 4 = M4
  have hsum1_pair : ∀ (s5 : Slab6) (T : Finset (Ideal Poly6)),
      (∀ C ∈ T, ∃ γ ∈ Δ_deep, C.IsPrime ∧ d6 C = 1 ∧ C ≤ mark6 M F γ ∧ I3 ≤ C ∧
        f3_0 ∈ C ∧ f3_1 ∈ C ∧ f4_0 ∈ C ∧ f4_1 ∈ C) →
      (∑ C ∈ T, (v1_0 C : ℚ) * mass6 (frame6 (c.sPair c.R0 (c.M4 D2 w2 A2 B2) s5) (hcoords c.R0 (c.M4 D2 w2 A2 B2) s5)) C {5}) ≤
        (i6ZTuple (c.sPair c.R0 (c.M4 D2 w2 A2 B2) s5) : ℚ) / 36 ∧
      (∑ C ∈ T, (v1_1 C : ℚ) * mass6 (frame6 (c.sPair R1 (c.M4 D2 w2 A2 B2) s5) (hcoords R1 (c.M4 D2 w2 A2 B2) s5)) C {5}) ≤
        (i6ZTuple (c.sPair R1 (c.M4 D2 w2 A2 B2) s5) : ℚ) / 36 := fun s5 T hT => by
    refine ⟨?_, ?_⟩
    · have h := sum_branch2_dim1 (frame6 (c.sPair c.R0 (c.M4 D2 w2 A2 B2) s5) (hcoords c.R0 (c.M4 D2 w2 A2 B2) s5))
        (g4 := g4) W.notFlag3 (hsz0_R0 (Nat.zero_le _) hf0_mem) (hsz0_R0 (by omega) hf1_mem)
        (hsz0_R0 (by omega) hf2_mem) (hsz0_R0 (by omega) hf30_mem) hg4_sz T fun C hCT W hWm => by
          obtain ⟨γ, hγd, hCp, hdC, hCM, hI3C, hf30C, hf31C, hf40C, hf41C⟩ := hT C hCT
          obtain ⟨hWb, hnfl⟩ := Finset.mem_filter.mp hWm
          have hw := hS_dim1 hγd hCp hdC hCM hI3C hf30C hf31C hf40C hf41C W hWb
          refine ⟨hw.1, hw.2.1.2 hnfl, fun S hSb => ?_⟩
          have hs' := hw.2.2 S (by dsimp [Suite6Base.notFlag3] at hnfl; simpa [g3, Suite6Base.g3, hnfl] using hSb)
          dsimp [g4, Suite6Base.g4]; split_ifs with hfl; exact ⟨(hs'.2.1 hfl).2.1, (hs'.2.1 hfl).2.2⟩; exact hs'.2.2 hfl
      rwa [area6_frame6] at h
    · have h := sum_branch2_dim1 (frame6 (c.sPair R1 (c.M4 D2 w2 A2 B2) s5) (hcoords R1 (c.M4 D2 w2 A2 B2) s5))
        (g4 := g4) flag3 (hsz0_R0 (Nat.zero_le _) hf0_mem) (hsz0_R0 (by omega) hf1_mem)
        (hsz0_R0 (by omega) hf2_mem) (hsz1_R1 (Nat.zero_le _) hf31_mem) hg4_sz T fun C hCT W hWm => by
          obtain ⟨γ, hγd, hCp, hdC, hCM, hI3C, hf30C, hf31C, hf40C, hf41C⟩ := hT C hCT
          obtain ⟨hWb, hfl⟩ := Finset.mem_filter.mp hWm
          have hw := hS_dim1 hγd hCp hdC hCM hI3C hf30C hf31C hf40C hf41C W hWb
          refine ⟨hw.1, (hw.2.1.1 hfl).2, fun S hSb => ?_⟩
          have hs' := hw.2.2 S (by simpa [g3, Suite6Base.g3, flag3, hfl] using hSb)
          dsimp [g4, Suite6Base.g4]; split_ifs with hfl4; exact ⟨(hs'.2.1 hfl4).2.1, (hs'.2.1 hfl4).2.2⟩; exact hs'.2.2 hfl4
      rwa [area6_frame6] at h
  exact ⟨hwt1_ax, hwt1_pl, hsum1_pair⟩

private theorem bound_dim0 {u del} {M : P1.ModelAt H7065 u del} {Γ : Finset K}
    {F : P1.FamilyAt T7065 M Γ} {Δ : Finset K}
    {D2 w2 A2 B2 e q0 m2 lo hi : ℕ} {c : Suite6Cfg} {R₀ R₁ : Ramp6}
    (W : Suite6Base M F Δ D2 w2 A2 B2 e q0 m2 lo hi c R₀ R₁) (Kc : Suite6Core W) :
    (W.Δ_0.card : ℚ) ≤
      ((i6ZTuple (c.sMk_0 D2 w2 A2 B2) : ℚ) / 36) / (c.w6_mk_0 e q0 m2 : ℚ) +
      ((i6ZTuple (c.sMk_1 D2 w2 A2 B2) : ℚ) / 36) / (c.w6_mk_1 e q0 m2 : ℚ) := by
  obtain ⟨⟨_, _, _, he, hq0, _⟩, _, _, ⟨hi12, hi2k3, hk3jcl, hjcln3, hn3n4, hn4m3, hj1n1, hn1C, hn1Cm2⟩,
    ⟨_, _, _, _, _, _, hpM0, hpM1, _, _, _, hsum_M⟩,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, hw6mk0, hw6mk1⟩, _, _, _, _⟩ := W.hs
  have (γ : K) : (mark6 M F γ).IsPrime := mark6_isPrime M F γ
  have hD0 : Deep6Q R₀ e q0 c.m3 := W.hD0; have hS0 : Strong6Q R₀ e c.m3 := W.hS0
  have hD1 : Deep6Q R₁ e q0 m2 := W.hD1; have hS1 : Strong6Q R₁ e m2 := W.hS1
  have hBase0 := W.hBase0; have hBase1 := W.hBase1
  let R1 := W.R1; let I3 := W.I3; let f0 := W.f0; let f1 := W.f1; let f2 := W.f2
  let f3_0 := W.f3_0; let f3_1 := W.f3_1; let f4_0 := W.f4_0; let f4_1 := W.f4_1; let f5_0 := W.f5_0; let f5_1 := W.f5_1
  have hf0_mem := W.hf0_mem; have hf1_mem := W.hf1_mem; have hf2_mem := W.hf2_mem
  have hf30_mem := W.hf30_mem; have hf31_mem := W.hf31_mem; have hf40_mem := W.hf40_mem
  have hf41_mem := W.hf41_mem; have hf50_mem := W.hf50_mem; have hf51_mem := W.hf51_mem
  let flag3 := W.flag3; let flag4 := W.flag4; let flag5 := W.flag5
  let g3 := W.g3; let g4 := W.g4; let g5 := W.g5; let Δ_0 := W.Δ_0; let H0 := W.H0
  have hsz0_R0 := @Kc.hsz0_R0; have hsz1_R1 := @Kc.hsz1_R1
  have hg4_sz := Kc.hg4_sz; have hg5_sz := Kc.hg5_sz; have hcoords := Kc.hcoords; have hH0_data := Kc.hH0_data
  let v0_0 : Ideal Poly6 → ℕ := fun M_p =>
    ∑ W ∈ (branches I3 M_p).filter W.notFlag3,
      cost6 ⊥ W [f0, f1, f2] * ∑ S ∈ branches (cut W f3_0) M_p, cycleWeight (cut W f3_0) S *
        ∑ C ∈ branches (cut S (g4 S)) M_p, cycleWeight (cut S (g4 S)) C * cycleWeight (cut C (g5 C)) M_p
  let v0_1 : Ideal Poly6 → ℕ := fun M_p =>
    ∑ W ∈ (branches I3 M_p).filter flag3,
      cost6 ⊥ W [f0, f1, f2] * ∑ S ∈ branches (cut W f3_1) M_p, cycleWeight (cut W f3_1) S *
        ∑ C ∈ branches (cut S (g4 S)) M_p, cycleWeight (cut S (g4 S)) C * cycleWeight (cut C (g5 C)) M_p
  have hv00_eq : ∀ M_p, v0_0 M_p = ∑ P ∈ (branches I3 M_p).filter (fun P => ¬ flag3 P),
      cost6 ⊥ P [f0, f1, f2] * ∑ S ∈ branches (cut P f3_0) M_p, cycleWeight (cut P f3_0) S *
        ∑ C ∈ branches (cut S (g4 S)) M_p, cycleWeight (cut S (g4 S)) C * cycleWeight (cut C (g5 C)) M_p := fun M_p => by
    dsimp [v0_0]; exact Finset.sum_congr (by ext P; simp [Suite6Base.notFlag3, flag3]) fun _ _ => rfl
  let hDmk0 := frame6 (c.sMk_0 D2 w2 A2 B2) (hcoords c.R0 (c.M4 D2 w2 A2 B2) (c.M4 D2 w2 A2 B2))
  let hDmk1 := frame6 (c.sMk_1 D2 w2 A2 B2) (hcoords R1 (c.M4 D2 w2 A2 B2) (c.M4 D2 w2 A2 B2))
  refine fiber_charge2 Δ_0 H0 (fun M_p γ => M_p = mark6 M F γ)
    (fun M_p => (v0_0 M_p : ℚ)) (fun M_p => (v0_1 M_p : ℚ)) (fun _ => 1) (fun _ => 1)
    (c.w6_mk_0 e q0 m2 : ℚ) (c.w6_mk_1 e q0 m2 : ℚ)
    ((i6ZTuple (c.sMk_0 D2 w2 A2 B2) : ℚ) / 36) ((i6ZTuple (c.sMk_1 D2 w2 A2 B2) : ℚ) / 36)
    (by positivity) (by positivity) (fun γ hγ0 => ⟨mark6 M F γ, ⟨γ, hγ0, rfl⟩, rfl⟩)
    (fun M_p hM => by
      obtain ⟨γ, hγ0, rfl⟩ := hM
      have hγΔ : γ ∈ Δ := (Finset.mem_filter.mp (Finset.mem_filter.mp hγ0).1).1
      have hdat := (hH0_data _ ⟨γ, hγ0, rfl⟩).2
      have hI3M : I3 ≤ mark6 M F γ := by
        simp only [I3, Suite6Base.I3, Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq]
        refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr (hBase0 γ hγΔ _ (R₀.rises (Nat.zero_le _) hf0_mem)))
          (sup_le ((Ideal.span_singleton_le_iff_mem _).mpr (hBase0 γ hγΔ _ (R₀.rises (by omega) hf1_mem)))
            ((Ideal.span_singleton_le_iff_mem _).mpr (hBase0 γ hγΔ _ (R₀.rises (by omega) hf2_mem))))
      have hrc := ray_collapse6_dim0 (mark6_isPrime M F γ) (dim6_mark6 M F γ)
        ⟨parameter5, jetPoint5 M F γ, (mark6_eq_locus6 M F γ).le⟩ hpM0 hpM1 flag3 flag4 flag5 hI3M
        (hBase0 γ hγΔ _ (R₀.rises (by omega) hf30_mem)) (hBase1 γ hγΔ _ (R₁.rises (Nat.zero_le _) hf31_mem))
        (hBase0 γ hγΔ _ (R₀.rises (by omega) hf40_mem)) (hBase1 γ hγΔ _ (R₁.rises (by omega) hf41_mem))
        (hBase0 γ hγΔ _ (R₀.rises (by omega) hf50_mem)) (hBase1 γ hγΔ _ (R₁.rises (by omega) hf51_mem))
        (fun W hW => (hdat W hW).2.1) (fun W hW S hS => ((hdat W hW).2.2 S hS).1)
        (fun W hW S hS C hC => ((hdat W hW).2.2 S hS).2 C hC) (W6 := c.W6_mk e q0 m2) fun c0 d0 u0 =>
        fee6_mark_ray6 M F γ c0 d0 u0 he hq0 hpM0 hpM1 hD0 hS0 (hBase0 γ hγΔ) hD1 hS1 (hBase1 γ hγΔ)
          hf0_mem hf1_mem hf2_mem hf30_mem hf31_mem hf40_mem hf41_mem hf50_mem hf51_mem
          (Nat.zero_le _) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (c.l3_M m2) (c.l4_M m2) (c.l5_M m2) rfl rfl rfl
          (by unfold Suite6Cfg.sum6_M at hsum_M; omega)
          (by have h := Nat.mul_div_le (1000 * c.vol6_M m2) (1001 * (q0 ^ 2 * e ^ 4))
              simpa [Suite6Cfg.W6_mk, Suite6Cfg.vol6_M] using h)
      rw [hv00_eq]; exact one_le_frac_of_ray hpM0 hpM1 hw6mk0 hw6mk1 hrc)
    (fun M_p _ E _ hE => by
      have hle1 : E.card ≤ 1 := Finset.card_le_one.mpr fun γ1 h1 γ2 h2 =>
        mark6_injective M F ((hE γ1 h1).symm.trans (hE γ2 h2))
      exact ⟨by exact_mod_cast hle1, by exact_mod_cast hle1⟩)
    (fun _ _ => ⟨Nat.cast_nonneg _, zero_le_one⟩) (fun _ _ => ⟨Nat.cast_nonneg _, zero_le_one⟩)
    (fun T hHT => by
      have h := sum_branch2_dim0 hDmk0 (g4 := g4) (g5 := g5) W.notFlag3
        (hsz0_R0 (Nat.zero_le _) hf0_mem) (hsz0_R0 (by omega) hf1_mem) (hsz0_R0 (by omega) hf2_mem)
        (hsz0_R0 (by omega) hf30_mem) hg4_sz hg5_sz T (fun M_p hM => (hH0_data M_p (hHT M_p hM)).1)
        fun M_p hM W hWm => by
          obtain ⟨hWb, hnfl⟩ := Finset.mem_filter.mp hWm
          have hw := (hH0_data M_p (hHT M_p hM)).2 W hWb
          refine ⟨hw.1, hw.2.1.2 hnfl, fun S hSb => ?_⟩
          have hs' := hw.2.2 S (by dsimp [Suite6Base.notFlag3] at hnfl; simpa [g3, Suite6Base.g3, hnfl] using hSb)
          refine ⟨by dsimp [g4, Suite6Base.g4]; split_ifs with hfl4; exact (hs'.1.1 hfl4).2; exact hs'.1.2 hfl4, fun C hCb => ?_⟩
          have hc' := hs'.2 C hCb
          dsimp [g5, Suite6Base.g5]; split_ifs with hfl5; exact ⟨(hc'.1 hfl5).2.1, (hc'.1 hfl5).2.2⟩; exact hc'.2 hfl5
      rw [area6_frame6] at h
      refine (Finset.sum_congr rfl fun M_p hM => ?_).le.trans h
      obtain ⟨γ, _, rfl⟩ := hHT M_p hM; rw [mass6_mark6]; rfl)
    (fun T hHT => by
      have h := sum_branch2_dim0 hDmk1 (g4 := g4) (g5 := g5) flag3
        (hsz0_R0 (Nat.zero_le _) hf0_mem) (hsz0_R0 (by omega) hf1_mem) (hsz0_R0 (by omega) hf2_mem)
        (hsz1_R1 (Nat.zero_le _) hf31_mem) hg4_sz hg5_sz T (fun M_p hM => (hH0_data M_p (hHT M_p hM)).1)
        fun M_p hM W hWm => by
          obtain ⟨hWb, hfl⟩ := Finset.mem_filter.mp hWm
          have hw := (hH0_data M_p (hHT M_p hM)).2 W hWb
          refine ⟨hw.1, (hw.2.1.1 hfl).2, fun S hSb => ?_⟩
          have hs' := hw.2.2 S (by simpa [g3, Suite6Base.g3, flag3, hfl] using hSb)
          refine ⟨by dsimp [g4, Suite6Base.g4]; split_ifs with hfl4; exact (hs'.1.1 hfl4).2; exact hs'.1.2 hfl4, fun C hCb => ?_⟩
          have hc' := hs'.2 C hCb
          dsimp [g5, Suite6Base.g5]; split_ifs with hfl5; exact ⟨(hc'.1 hfl5).2.1, (hc'.1 hfl5).2.2⟩; exact hc'.2 hfl5
      rw [area6_frame6] at h
      refine (Finset.sum_congr rfl fun M_p hM => ?_).le.trans h
      obtain ⟨γ, _, rfl⟩ := hHT M_p hM; rw [mass6_mark6]; rfl)

private theorem bound_thin {u del} {M : P1.ModelAt H7065 u del} {Γ : Finset K}
    {F : P1.FamilyAt T7065 M Γ} {Δ : Finset K}
    {D2 w2 A2 B2 e q0 m2 lo hi : ℕ} {c : Suite6Cfg} {R₀ R₁ : Ramp6}
    (W : Suite6Base M F Δ D2 w2 A2 B2 e q0 m2 lo hi c R₀ R₁) (Kc : Suite6Core W) (Kw1 : Suite6Weights1 W Kc) :
    (W.Δ_1_th.card : ℚ) ≤
      ((i6ZTuple (c.sTh_0 D2 w2 A2 B2) : ℚ) / 36) / (c.w5_pl_0 e : ℚ) +
      ((i6ZTuple (c.sTh_1 D2 w2 A2 B2) : ℚ) / 36) / (c.w5_pl_1 e : ℚ) := by
  obtain ⟨⟨_, _, hhi3849, _, _, _⟩, _, _, ⟨_, _, hk3jcl, hjcln3, hn3n4, _, hj1n1, hn1C, _⟩, _,
    ⟨_, _, _, _, _, _, _, _, _, _, hw5pl0, hw5pl1, _, _⟩, _, _, _, ⟨_, _, _, hdfth_ge, h3dfth, hth_mul, hth_bud⟩⟩ := W.hs
  have hoh_hi_3849 : M.overhead.toNat ≤ 3849 := W.hoh_hi.trans hhi3849
  have hoh_hi := W.hoh_hi; have hΔ := W.hΔ
  let R1 := W.R1; let I3 := W.I3; let f3_0 := W.f3_0; let f3_1 := W.f3_1; let f4_0 := W.f4_0; let f4_1 := W.f4_1
  have hf30_mem := W.hf30_mem; have hf31_mem := W.hf31_mem; have hf40_mem := W.hf40_mem; have hf41_mem := W.hf41_mem
  let trapped1 := W.trapped1; let sheetC := W.sheetC; let Δ_deep := W.Δ_deep
  let Δ_1 := W.Δ_1; let Δ_1_th := W.Δ_1_th; let v1_0 := W.v1_0; let v1_1 := W.v1_1
  have hcoords := Kc.hcoords; have hT1_info := Kc.hT1_info
  have hwt1_pl := @Kw1.hwt1_pl; have hsum1_pair := Kw1.hsum1_pair
  let Hth : Ideal Poly6 → Prop := fun C => trapped1 C ∧ ¬ sheetC C ∧ ∃ γ ∈ Δ_1_th, C ≤ mark6 M F γ
  let Dth0 := frame6 (c.sTh_0 D2 w2 A2 B2) (hcoords c.R0 (c.M4 D2 w2 A2 B2) slabUNIT)
  let Dth1 := frame6 (c.sTh_1 D2 w2 A2 B2) (hcoords R1 (c.M4 D2 w2 A2 B2) slabUNIT)
  have hHth_ok : ∀ C, Hth C → ∃ γ ∈ Δ_deep, C.IsPrime ∧ d6 C = 1 ∧ C ≤ mark6 M F γ ∧ I3 ≤ C ∧
      f3_0 ∈ C ∧ f3_1 ∈ C ∧ f4_0 ∈ C ∧ f4_1 ∈ C := fun C ⟨⟨hCT1, hb0, hb1⟩, _, γ, hγth, hCM⟩ => by
    obtain ⟨_, _, hCp, hdC, _, _, hI3C⟩ := hT1_info C hCT1
    exact ⟨γ, (Finset.mem_filter.mp (Finset.mem_filter.mp hγth).1).1, hCp, hdC, hCM, hI3C,
      hb0 _ (R₀.rises (by omega) hf30_mem), hb1 _ (R₁.rises (Nat.zero_le _) hf31_mem),
      hb0 _ (R₀.rises (by omega) hf40_mem), hb1 _ (R₁.rises (by omega) hf41_mem)⟩
  refine fiber_charge2 Δ_1_th Hth (fun C γ => C ≤ mark6 M F γ)
    (fun C => (v1_0 C : ℚ)) (fun C => (v1_1 C : ℚ))
    (fun C => mass6 Dth0 C {5}) (fun C => mass6 Dth1 C {5})
    (c.w5_pl_0 e : ℚ) (c.w5_pl_1 e : ℚ)
    ((i6ZTuple (c.sTh_0 D2 w2 A2 B2) : ℚ) / 36) ((i6ZTuple (c.sTh_1 D2 w2 A2 B2) : ℚ) / 36)
    (by positivity) (by positivity)
    (fun γ hγth => by
      obtain ⟨hγ1, hno_sh⟩ := Finset.mem_filter.mp hγth
      obtain ⟨C, htr, hCM⟩ := (Finset.mem_filter.mp hγ1).2
      exact ⟨C, ⟨htr, fun hsh => hno_sh ⟨C, hsh, hCM⟩, γ, hγth, hCM⟩, hCM⟩)
    (fun C hH => by
      obtain ⟨γ, hγd, hCp, hdC, hCM, _, _, _, _, _⟩ := hHth_ok C hH
      exact hwt1_pl hγd hCp hdC hCM hH.1.2.1 hH.1.2.2)
    (fun C hH E hEsub hEinc => by
      obtain ⟨⟨hCT1, hb0, hb1⟩, hnotsh, γ0, hγ0th, hCM0⟩ := hH
      obtain ⟨_, _, hCp, hdC, hBC, _, hI3C⟩ := hT1_info C hCT1
      by_cases hE1 : E.card ≤ 1
      · rcases Nat.eq_zero_or_pos E.card with h0 | hpos
        · rw [h0, Nat.cast_zero]; exact ⟨mass6_nonneg Dth0 C {5} (by simpa using hBC), mass6_nonneg Dth1 C {5} (by simpa using hBC)⟩
        · obtain ⟨γ, hγE⟩ := Finset.card_pos.mp hpos
          have h1_0 := coord_mass6_ge_one_dim1 M F γ (D := Dth0) hCp hdC hBC (hEinc γ hγE)
            ⟨⟨⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, le_rfl⟩, le_rfl⟩
          have h1_1 := coord_mass6_ge_one_dim1 M F γ (D := Dth1) hCp hdC hBC (hEinc γ hγE)
            ⟨⟨⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, le_rfl⟩, le_rfl⟩
          exact ⟨(by exact_mod_cast hE1 : (E.card : ℚ) ≤ 1).trans h1_0, (by exact_mod_cast hE1 : (E.card : ℚ) ≤ 1).trans h1_1⟩
      · have hE2 : 2 ≤ E.card := by omega
        have hEΔ1 : E ⊆ Δ_1 := hEsub.trans (Finset.filter_subset _ _)
        have hE_fil : 2 ≤ (Δ_1.filter fun γ => C ≤ mark6 M F γ).card :=
          hE2.trans (Finset.card_le_card fun γ hγ => Finset.mem_filter.mpr ⟨hEΔ1 hγ, hEinc γ hγ⟩)
        have hnoAx : ¬ ∃ x y, Axes6 (liftIdeal6 C) x y := fun hax => hnotsh ⟨⟨hCT1, hb0, hb1⟩, hE_fil, hax⟩
        have hEΔ : E ⊆ Γ := hEΔ1.trans ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hΔ))
        have hFpos := flat6_dim_pos_of_card2 M F hCp hE2 hEΔ hEinc
        have hFle := flatIdeal6_dim_le C
        have hFdim : (MvPolynomial.affineHilbertPolynomial (flatIdeal6 C)).natDegree = 1 := by omega
        have hmass_ge : ∀ (D : Bounds6), D.c 5 = (box5 3 3, 1) ∧ D.b 5 = 1 →
            (p7000 : ℚ) * MvPolynomial.affineDegree (flatIdeal6 C) ≤ mass6 D C {5} := fun D hD5 => by
          have hfits : FitsProjection6 D {5} front4 :=
            fitsProjection6_spatial ⟨5, by simp⟩ fun i hi => by rw [Finset.mem_singleton.mp hi]; exact hD5
          rcases absent6 (liftIdeal6_isPrime hCp) hnoAx with hs4 | hs5
          · have hsep := hs4.separate6 (R := flatIdeal6 C) (a₀ := MvPolynomial.rename front4) (r := p7000) (by decide) (free_deriv6 fun i : Fin 4 => by fin_cases i <;> decide)
              (free_deriv6 fun i : Fin 4 => by fin_cases i <;> decide) (fun _ => Iff.rfl) le_rfl
            exact hsep.price hfits (by simpa using hBC) (by simpa using hFdim)
          · have hsep := hs5.separate6 (R := flatIdeal6 C) (a₀ := MvPolynomial.rename front4) (r := p7000) (by decide) (free_deriv6 fun i : Fin 4 => by fin_cases i <;> decide)
              (free_deriv6 fun i : Fin 4 => by fin_cases i <;> decide) (fun _ => Iff.rfl) le_rfl
            exact hsep.price hfits (by simpa using hBC) (by simpa using hFdim)
        have hm0 := hmass_ge Dth0 ⟨rfl, rfl⟩
        have hm1 := hmass_ge Dth1 ⟨rfl, rfl⟩
        have hwt := hwt1_pl (Finset.mem_filter.mp (Finset.mem_filter.mp hγ0th).1).1 hCp hdC hCM0 hb0 hb1
        obtain ⟨hB0, hB1⟩ := hsum1_pair slabUNIT {C} fun _ hm => by
          rw [Finset.mem_singleton.mp hm]; exact hHth_ok C ⟨⟨hCT1, hb0, hb1⟩, hnotsh, γ0, hγ0th, hCM0⟩
        rw [Finset.sum_singleton] at hB0 hB1
        have hdeg_bd := frac_bound_single (by positivity) (by positivity) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (mul_nonneg (by positivity) (by linarith [one_le_affineDegree_le2 (flatIdeal6_isPrime hCp).ne_top (Or.inl hFdim)])) hwt hm0 hm1 hB0 hB1
        have hbud : (24 : ℚ) * (3 * (c.df_th : ℚ) + 1) * MvPolynomial.affineDegree (flatIdeal6 C) <
            ((c.df_th + 1) * (c.df_th + 2) * (c.df_th + 3) * (c.df_th + 4) : ℕ) := by
          have hq : (24 : ℚ) * (3 * (c.df_th : ℚ) + 1) *
              ((i6ZTuple (c.sTh_0 D2 w2 A2 B2) : ℚ) * (c.w5_pl_1 e : ℚ) +
               (i6ZTuple (c.sTh_1 D2 w2 A2 B2) : ℚ) * (c.w5_pl_0 e : ℚ)) <
              ((c.df_th + 1) * (c.df_th + 2) * (c.df_th + 3) * (c.df_th + 4) : ℕ) *
              (36 * (c.w5_pl_0 e : ℚ) * (c.w5_pl_1 e : ℚ) * (p7000 : ℚ)) := by exact_mod_cast hth_bud
          have hp0 : (0 : ℚ) < (p7000 : ℚ) := by decide
          have h1 : (0 : ℚ) < 36 * (c.w5_pl_0 e : ℚ) * (c.w5_pl_1 e : ℚ) * (p7000 : ℚ) := by positivity
          have hdeg' : MvPolynomial.affineDegree (flatIdeal6 C) ≤
              ((i6ZTuple (c.sTh_0 D2 w2 A2 B2) : ℚ) * (c.w5_pl_1 e : ℚ) +
               (i6ZTuple (c.sTh_1 D2 w2 A2 B2) : ℚ) * (c.w5_pl_0 e : ℚ)) /
              (36 * (c.w5_pl_0 e : ℚ) * (c.w5_pl_1 e : ℚ) * (p7000 : ℚ)) := by
            rw [le_div_iff₀ h1]
            have h2 := mul_le_mul_of_nonneg_right hdeg_bd (show (0 : ℚ) ≤ 36 * (c.w5_pl_0 e : ℚ) * (c.w5_pl_1 e : ℚ) by positivity)
            have hrhs : ((i6ZTuple (c.sTh_0 D2 w2 A2 B2) : ℚ) / 36 / (c.w5_pl_0 e : ℚ) +
                (i6ZTuple (c.sTh_1 D2 w2 A2 B2) : ℚ) / 36 / (c.w5_pl_1 e : ℚ)) *
                (36 * (c.w5_pl_0 e : ℚ) * (c.w5_pl_1 e : ℚ)) =
                (i6ZTuple (c.sTh_0 D2 w2 A2 B2) : ℚ) * (c.w5_pl_1 e : ℚ) +
                (i6ZTuple (c.sTh_1 D2 w2 A2 B2) : ℚ) * (c.w5_pl_0 e : ℚ) := by field_simp [hw5pl0.ne', hw5pl1.ne']
            dsimp only [Suite6Cfg.sTh_0, Suite6Cfg.sTh_1, R1, Suite6Base.R1] at h2 hrhs ⊢; rw [hrhs] at h2; linarith
          calc (24 : ℚ) * (3 * (c.df_th : ℚ) + 1) * MvPolynomial.affineDegree (flatIdeal6 C)
              ≤ (24 : ℚ) * (3 * (c.df_th : ℚ) + 1) *
                (((i6ZTuple (c.sTh_0 D2 w2 A2 B2) : ℚ) * (c.w5_pl_1 e : ℚ) +
                  (i6ZTuple (c.sTh_1 D2 w2 A2 B2) : ℚ) * (c.w5_pl_0 e : ℚ)) /
                 (36 * (c.w5_pl_0 e : ℚ) * (c.w5_pl_1 e : ℚ) * (p7000 : ℚ))) :=
                mul_le_mul_of_nonneg_left hdeg' (by positivity)
            _ < _ := by rw [mul_div_assoc', div_lt_iff₀ h1]; exact hq
        have hcnt := flat6_count_A4 M F hoh_hi_3849 (flatIdeal6_isPrime hCp) hFdim hdfth_ge h3dfth hbud hEΔ
          fun γ hγ q hq => Ideal.comap_mono (liftIdeal6_mono (hEinc γ hγ)) hq
        have hmono : 3 * (4 * ((b7000 + M.overhead.toNat : ℕ) : ℚ) + 2) * (c.df_th : ℚ) ≤ (p7000 : ℚ) := by
          have h1 : 3 * (4 * (b7000 + M.overhead.toNat) + 2) * c.df_th ≤ 3 * (4 * (b7065 + hi) + 2) * c.df_th :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by change 4 * (131071 + M.overhead.toNat) + 2 ≤ 4 * (131071 + hi) + 2; omega))
          exact_mod_cast h1.trans hth_mul
        have hE_le : (E.card : ℚ) ≤ (p7000 : ℚ) * MvPolynomial.affineDegree (flatIdeal6 C) :=
          hcnt.trans (mul_le_mul_of_nonneg_right hmono (by linarith [one_le_affineDegree_le2 (flatIdeal6_isPrime hCp).ne_top (Or.inl hFdim)]))
        exact ⟨hE_le.trans hm0, hE_le.trans hm1⟩)
    (fun C hH => ⟨Nat.cast_nonneg _, mass6_nonneg Dth0 C {5} (by simpa using (hT1_info C hH.1.1).choose_spec.2.2.2.1)⟩)
    (fun C hH => ⟨Nat.cast_nonneg _, mass6_nonneg Dth1 C {5} (by simpa using (hT1_info C hH.1.1).choose_spec.2.2.2.1)⟩)
    (fun T hHT => (hsum1_pair slabUNIT T fun C hC => hHth_ok C (hHT C hC)).1)
    (fun T hHT => (hsum1_pair slabUNIT T fun C hC => hHth_ok C (hHT C hC)).2)

private theorem bound_dim2_cov {u del} {M : P1.ModelAt H7065 u del} {Γ : Finset K}
    {F : P1.FamilyAt T7065 M Γ} {Δ : Finset K}
    {D2 w2 A2 B2 e q0 m2 lo hi : ℕ} {c : Suite6Cfg} {R₀ R₁ : Ramp6}
    (W : Suite6Base M F Δ D2 w2 A2 B2 e q0 m2 lo hi c R₀ R₁) (Kc : Suite6Core W) (Kw2 : Suite6Weights2 W Kc) :
    W.Δ_2 ⊆ W.Δ_2_one ∪ W.Δ_2_sh ∪ W.Δ_2_fl ∪ W.Δ_2_cl := by
  intro γ hγ2
  obtain ⟨_, _, _, ⟨_, _, hk3jcl, hjcln3, _, _, _, _, _⟩, _,
    ⟨_, _, _, _, hw4aw0, hw4aw1, hw4pl0, hw4pl1, _, _, _, _, _, _⟩,
    ⟨_, _, hsp_aw, hsp_pl, _, _⟩, _, _, _⟩ := W.hs
  have hΔ := W.hΔ; let R1 := W.R1; have hf30_mem := W.hf30_mem; have hf31_mem := W.hf31_mem
  let Δ_2 := W.Δ_2; let Δ_2_one := W.Δ_2_one; let Δ_2_sh := W.Δ_2_sh; let Δ_2_fl := W.Δ_2_fl; let Δ_2_cl := W.Δ_2_cl
  have hcoords := Kc.hcoords; have hT2_info := Kc.hT2_info
  have hsingle2 := @Kw2.hsingle2; have hwt2_aw := @Kw2.hwt2_aw; have hwt2_pl := @Kw2.hwt2_pl
  obtain ⟨hγΔ, S, htr, hSM⟩ := Finset.mem_filter.mp hγ2
  obtain ⟨_, _, hSp, hdS, hBS, _, hI3S⟩ := hT2_info S htr.1
  by_cases h1 : (Δ_2.filter fun γ' => S ≤ mark6 M F γ').card ≤ 1
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨hγ2, S, ⟨htr, h1⟩, hSM⟩)))
  · have h2 : 2 ≤ (Δ_2.filter fun γ' => S ≤ mark6 M F γ').card := by omega
    have hFpos := flat6_dim_pos_of_card2 M F hSp h2 ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hΔ)) fun γ' hγ' => (Finset.mem_filter.mp hγ').2
    have hFle := flatIdeal6_dim_le S
    have hF12 : (MvPolynomial.affineHilbertPolynomial (flatIdeal6 S)).natDegree = 1 ∨
        (MvPolynomial.affineHilbertPolynomial (flatIdeal6 S)).natDegree = 2 := by omega
    rcases hF12 with hF1 | hF2
    · by_cases heq : S = (S.comap Polynomial.C).map Polynomial.C
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ2, S, ⟨htr, h2, hF1, heq⟩, hSM⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ2, S, ⟨htr, h2, hF1, heq⟩, hSM⟩))
    · by_cases hax : ∃ x y, Axes6 (liftIdeal6 S) x y
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hγ2, S, ⟨htr, h2, hF2, hax⟩, hSM⟩)))
      · exfalso
        have h1deg := one_le_affineDegree_le2 (flatIdeal6_isPrime hSp).ne_top (Or.inr hF2)
        obtain ⟨hB0, hB1⟩ := hsingle2 slabRAY4 slabRAY4 hγΔ hSp hdS hSM hI3S
          (htr.2.1 _ (R₀.rises (by omega) hf30_mem)) (htr.2.2 _ (R₁.rises (Nat.zero_le _) hf31_mem))
        have hfits0 : FitsProjection6 (frame6 c.sSp_0 (hcoords c.R0 slabRAY4 slabRAY4)) {4, 5} front4 :=
          fitsProjection6_spatial ⟨4, by simp⟩ fun i hi => by rcases Finset.mem_insert.mp hi with rfl | h5; exact ⟨rfl, rfl⟩; · rw [Finset.mem_singleton.mp h5]; exact ⟨rfl, rfl⟩
        have hfits1 : FitsProjection6 (frame6 (c.sSp_1 D2 w2 A2 B2) (hcoords R1 slabRAY4 slabRAY4)) {4, 5} front4 :=
          fitsProjection6_spatial ⟨4, by simp⟩ fun i hi => by rcases Finset.mem_insert.mp hi with rfl | h5; exact ⟨rfl, rfl⟩; · rw [Finset.mem_singleton.mp h5]; exact ⟨rfl, rfl⟩
        by_cases haw : awake6 (liftIdeal6 S)
        · have hwt := hwt2_aw hγΔ hSp hdS hSM haw htr.2.1 htr.2.2
          have hm_ge : ∀ (D : Bounds6), FitsProjection6 D {4, 5} front4 → (p7000 : ℚ) ≤ mass6 D S {4, 5} := fun D hfits => by
            have hle : (p7000 : ℚ) ≤ (p7000 : ℚ) * MvPolynomial.affineDegree (flatIdeal6 S) :=
              le_mul_of_one_le_right (by positivity) h1deg
            rcases absent6 (liftIdeal6_isPrime hSp) hax with hs4 | hs5
            · exact hle.trans ((hs4.separate6 (R := flatIdeal6 S) (a₀ := MvPolynomial.rename front4) (r := p7000) (by decide) (free_deriv6 fun i : Fin 4 => by fin_cases i <;> decide)
                (free_deriv6 fun i : Fin 4 => by fin_cases i <;> decide) (fun _ => Iff.rfl) le_rfl).price hfits (by simpa using hBS) (by simpa using hF2))
            · exact hle.trans ((hs5.separate6 (R := flatIdeal6 S) (a₀ := MvPolynomial.rename front4) (r := p7000) (by decide) (free_deriv6 fun i : Fin 4 => by fin_cases i <;> decide)
                (free_deriv6 fun i : Fin 4 => by fin_cases i <;> decide) (fun _ => Iff.rfl) le_rfl).price hfits (by simpa using hBS) (by simpa using hF2))
          have hbd := frac_bound_single (by positivity) (by positivity) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity)
            hwt (hm_ge _ hfits0) (hm_ge _ hfits1) hB0 hB1
          exact not_lt_of_ge hbd (z_lt_div_sum hw4aw0 hw4aw1 hsp_aw)
        · have hwt := hwt2_pl hγΔ hSp hdS hSM htr.2.1 htr.2.2
          have h4 : ¬ movingAt6 (liftIdeal6 S) 4 := fun h => haw (Or.inl h)
          have h5 : ¬ movingAt6 (liftIdeal6 S) 5 := fun h => haw (Or.inr h)
          have hsep := frozen6_both_separate (R := flatIdeal6 S) (a₀ := MvPolynomial.rename front4) h4 h5 (free_deriv6 fun i : Fin 4 => by fin_cases i <;> decide)
            (free_deriv6 fun i : Fin 4 => by fin_cases i <;> decide) (fun _ => Iff.rfl)
          have hm_ge : ∀ (D : Bounds6), FitsProjection6 D {4, 5} front4 → ((p7000 * p7000 : ℕ) : ℚ) ≤ mass6 D S {4, 5} := fun D hfits =>
            (le_mul_of_one_le_right (by positivity) h1deg).trans (hsep.price hfits (by simpa using hBS) (by simpa using hF2))
          have hbd := frac_bound_single (by positivity) (by positivity) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity)
            hwt (hm_ge _ hfits0) (hm_ge _ hfits1) hB0 hB1
          have hlt : (i6ZTuple c.sSp_0 : ℚ) / 36 / (c.w4_pl_0 e : ℚ) +
              (i6ZTuple (c.sSp_1 D2 w2 A2 B2) : ℚ) / 36 / (c.w4_pl_1 e : ℚ) < ((p7000 * p7000 : ℕ) : ℚ) := by
            have h := z_lt_div_sum (a := i6ZTuple c.sSp_0) (c := i6ZTuple (c.sSp_1 D2 w2 A2 B2)) hw4pl0 hw4pl1 (N := p7000 * p7000) (by convert hsp_pl using 1; push_cast; ring)
            exact h
          exact not_lt_of_ge hbd hlt

private theorem bound_dim2_one {u del} {M : P1.ModelAt H7065 u del} {Γ : Finset K}
    {F : P1.FamilyAt T7065 M Γ} {Δ : Finset K}
    {D2 w2 A2 B2 e q0 m2 lo hi : ℕ} {c : Suite6Cfg} {R₀ R₁ : Ramp6}
    (W : Suite6Base M F Δ D2 w2 A2 B2 e q0 m2 lo hi c R₀ R₁) (Kc : Suite6Core W) (Kw2 : Suite6Weights2 W Kc) :
    (W.Δ_2_one.card : ℚ) ≤
      ((i6ZTuple c.sOne_0 : ℚ) / 36) / (c.w4_pl_0 e : ℚ) +
      ((i6ZTuple (c.sOne_1 D2 w2 A2 B2) : ℚ) / 36) / (c.w4_pl_1 e : ℚ) := by
  obtain ⟨_, _, _, ⟨_, _, hk3jcl, hjcln3, _, _, _, _, _⟩, _,
    ⟨_, _, _, _, _, _, hw4pl0, hw4pl1, _, _, _, _, _, _⟩, _, _, _, _⟩ := W.hs
  let R1 := W.R1; have hf30_mem := W.hf30_mem; have hf31_mem := W.hf31_mem
  let isOneS := W.isOneS; let Δ_2 := W.Δ_2; let Δ_2_one := W.Δ_2_one; let v2_0 := W.v2_0; let v2_1 := W.v2_1
  have hcoords := Kc.hcoords; have hT2_info := Kc.hT2_info
  have hwt2_pl := @Kw2.hwt2_pl; have hsum2_0 := Kw2.hsum2_0; have hsum2_1 := Kw2.hsum2_1
  let D1_0 := frame6 c.sOne_0 (hcoords c.R0 slabUNIT slabUNIT)
  let D1_1 := frame6 (c.sOne_1 D2 w2 A2 B2) (hcoords R1 slabUNIT slabUNIT)
  let Hone : Ideal Poly6 → Prop := fun S => isOneS S ∧ ∃ γ ∈ Δ_2_one, S ≤ mark6 M F γ
  refine fiber_charge2 Δ_2_one Hone (fun S γ => S ≤ mark6 M F γ)
    (fun S => (v2_0 S : ℚ)) (fun S => (v2_1 S : ℚ))
    (fun S => mass6 D1_0 S {4, 5}) (fun S => mass6 D1_1 S {4, 5})
    (c.w4_pl_0 e : ℚ) (c.w4_pl_1 e : ℚ)
    ((i6ZTuple c.sOne_0 : ℚ) / 36) ((i6ZTuple (c.sOne_1 D2 w2 A2 B2) : ℚ) / 36)
    (by positivity) (by positivity)
    (fun γ hγ1 => by obtain ⟨S, hS, hSM⟩ := (Finset.mem_filter.mp hγ1).2; exact ⟨S, ⟨hS, γ, hγ1, hSM⟩, hSM⟩)
    (fun S ⟨⟨htr, _⟩, γ, hγ1, hSM⟩ => by
      obtain ⟨_, _, hSp, hdS, _, _, _⟩ := hT2_info S htr.1
      exact hwt2_pl (Finset.mem_filter.mp (Finset.mem_filter.mp hγ1).1).1 hSp hdS hSM htr.2.1 htr.2.2)
    (fun S ⟨⟨htr, hle1⟩, _, _, _⟩ E hEsub hEinc => by
      obtain ⟨_, _, hSp, hdS, hBS, _, _⟩ := hT2_info S htr.1
      have hEc1 : E.card ≤ 1 := (Finset.card_le_card fun γ hγ =>
        Finset.mem_filter.mpr ⟨(Finset.filter_subset _ _) (hEsub hγ), hEinc γ hγ⟩).trans hle1
      rcases Nat.eq_zero_or_pos E.card with h0 | hpos
      · rw [h0, Nat.cast_zero]; exact ⟨mass6_nonneg D1_0 S {4, 5} (by simpa using hBS), mass6_nonneg D1_1 S {4, 5} (by simpa using hBS)⟩
      · obtain ⟨γ, hγE⟩ := Finset.card_pos.mp hpos
        have hm0 := coord_mass6_ge_one_dim2 M F γ (D := D1_0) hSp hdS hBS (hEinc γ hγE)
          ⟨⟨⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, le_rfl⟩, le_rfl⟩ ⟨⟨⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, le_rfl⟩, le_rfl⟩
        have hm1 := coord_mass6_ge_one_dim2 M F γ (D := D1_1) hSp hdS hBS (hEinc γ hγE)
          ⟨⟨⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, le_rfl⟩, le_rfl⟩ ⟨⟨⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, le_rfl⟩, le_rfl⟩
        exact ⟨(by exact_mod_cast hEc1 : (E.card : ℚ) ≤ 1).trans hm0, (by exact_mod_cast hEc1 : (E.card : ℚ) ≤ 1).trans hm1⟩)
    (fun S hH => ⟨Nat.cast_nonneg _, mass6_nonneg D1_0 S {4, 5} (by simpa using (hT2_info S hH.1.1.1).choose_spec.2.2.2.1)⟩)
    (fun S hH => ⟨Nat.cast_nonneg _, mass6_nonneg D1_1 S {4, 5} (by simpa using (hT2_info S hH.1.1.1).choose_spec.2.2.2.1)⟩)
    (fun T hHT => by
      have h := hsum2_0 D1_0 T rfl rfl rfl rfl rfl rfl rfl rfl fun S hST => by
        obtain ⟨⟨htr, _⟩, γ, hγ1, hSM⟩ := hHT S hST; obtain ⟨_, _, hSp, hdS, _, _, hI3S⟩ := hT2_info S htr.1
        exact ⟨γ, (Finset.mem_filter.mp (Finset.mem_filter.mp hγ1).1).1, hSp, hdS, hSM, hI3S,
          htr.2.1 _ (R₀.rises (by omega) hf30_mem), htr.2.2 _ (R₁.rises (Nat.zero_le _) hf31_mem)⟩
      rwa [area6_frame6] at h)
    (fun T hHT => by
      have h := hsum2_1 D1_1 T rfl rfl rfl rfl rfl rfl rfl rfl fun S hST => by
        obtain ⟨⟨htr, _⟩, γ, hγ1, hSM⟩ := hHT S hST; obtain ⟨_, _, hSp, hdS, _, _, hI3S⟩ := hT2_info S htr.1
        exact ⟨γ, (Finset.mem_filter.mp (Finset.mem_filter.mp hγ1).1).1, hSp, hdS, hSM, hI3S,
          htr.2.1 _ (R₀.rises (by omega) hf30_mem), htr.2.2 _ (R₁.rises (Nat.zero_le _) hf31_mem)⟩
      rwa [area6_frame6] at h)

private theorem bound_dim2_fl {u del} {M : P1.ModelAt H7065 u del} {Γ : Finset K}
    {F : P1.FamilyAt T7065 M Γ} {Δ : Finset K}
    {D2 w2 A2 B2 e q0 m2 lo hi : ℕ} {c : Suite6Cfg} {R₀ R₁ : Ramp6}
    (W : Suite6Base M F Δ D2 w2 A2 B2 e q0 m2 lo hi c R₀ R₁) (Kc : Suite6Core W) (Kw2 : Suite6Weights2 W Kc) :
    (W.Δ_2_fl.card : ℚ) ≤
      ((3 * (4 * (b7065 + hi) + 2) * c.df : ℕ) : ℚ) * ((i6ZTuple c.sFl_0 : ℚ) / 36) / (c.w4_aw_0 e q0 : ℚ) +
      ((3 * (4 * (b7065 + hi) + 2) * c.df : ℕ) : ℚ) * ((i6ZTuple (c.sFl_1 D2 w2 A2 B2) : ℚ) / 36) / (c.w4_aw_1 e q0 : ℚ) := by
  obtain ⟨⟨_, _, hhi3849, _, _, _⟩, _, _, ⟨_, _, hk3jcl, hjcln3, _, _, _, _, _⟩, _,
    ⟨_, _, _, _, hw4aw0, hw4aw1, hw4pl0, hw4pl1, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, hfl_pl, _⟩, _, _, ⟨hdf_ge, h3df, hfl_bud, _, _, _, _⟩⟩ := W.hs
  have hoh_hi_3849 : M.overhead.toNat ≤ 3849 := W.hoh_hi.trans hhi3849
  have hoh_hi := W.hoh_hi; have hΔ := W.hΔ
  let R1 := W.R1; have hf30_mem := W.hf30_mem; have hf31_mem := W.hf31_mem
  let isFlS := W.isFlS; let Δ_2_fl := W.Δ_2_fl; let v2_0 := W.v2_0; let v2_1 := W.v2_1
  have hcoords := Kc.hcoords; have hT2_info := Kc.hT2_info
  have hwt2_pl := @Kw2.hwt2_pl; have hwt2_aw := @Kw2.hwt2_aw
  have hsingle2 := @Kw2.hsingle2; have hsum2_0 := Kw2.hsum2_0; have hsum2_1 := Kw2.hsum2_1
  let Dfl0 := frame6 c.sFl_0 (hcoords c.R0 slabRAY4 slabZ1)
  let Dfl1 := frame6 (c.sFl_1 D2 w2 A2 B2) (hcoords R1 slabRAY4 slabZ1)
  let flC : ℚ := ((3 * (4 * (b7065 + hi) + 2) * c.df : ℕ) : ℚ)
  let Hfl : Ideal Poly6 → Prop := fun S => isFlS S ∧ ∃ γ ∈ Δ_2_fl, S ≤ mark6 M F γ
  have hfl_aw : ∀ S, Hfl S → movingAt6 (liftIdeal6 S) 5 := fun S ⟨⟨htr, _, hF1, hne⟩, γ, hγf, hSM⟩ => by
    by_contra hn5
    obtain ⟨_, _, hSp, hdS, hBS, _, hI3S⟩ := hT2_info S htr.1
    have hγΔ := (Finset.mem_filter.mp (Finset.mem_filter.mp hγf).1).1
    have h1deg := one_le_affineDegree_le2 (flatIdeal6_isPrime hSp).ne_top (Or.inl hF1)
    have hm0 := (le_mul_of_one_le_right (by positivity) h1deg).trans
      ((flat6_cut_z (D := Dfl0) hSp hdS hBS hne hF1 ⟨rfl, rfl⟩ ⟨⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩, le_rfl⟩).2 hn5)
    have hm1 := (le_mul_of_one_le_right (by positivity) h1deg).trans
      ((flat6_cut_z (D := Dfl1) hSp hdS hBS hne hF1 ⟨rfl, rfl⟩ ⟨⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩, le_rfl⟩).2 hn5)
    have hwt := hwt2_pl hγΔ hSp hdS hSM htr.2.1 htr.2.2
    obtain ⟨hB0, hB1⟩ := hsingle2 slabRAY4 slabZ1 hγΔ hSp hdS hSM hI3S
      (htr.2.1 _ (R₀.rises (by omega) hf30_mem)) (htr.2.2 _ (R₁.rises (Nat.zero_le _) hf31_mem))
    have hbd := frac_bound_single (by positivity) (by positivity) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity) hwt hm0 hm1 hB0 hB1
    exact not_lt_of_ge hbd (z_lt_div_sum hw4pl0 hw4pl1 hfl_pl)
  refine fiber_charge2 Δ_2_fl Hfl (fun S γ => S ≤ mark6 M F γ)
    (fun S => (v2_0 S : ℚ)) (fun S => (v2_1 S : ℚ))
    (fun S => flC * mass6 Dfl0 S {4, 5}) (fun S => flC * mass6 Dfl1 S {4, 5})
    (c.w4_aw_0 e q0 : ℚ) (c.w4_aw_1 e q0 : ℚ)
    (flC * ((i6ZTuple c.sFl_0 : ℚ) / 36)) (flC * ((i6ZTuple (c.sFl_1 D2 w2 A2 B2) : ℚ) / 36))
    (by positivity) (by positivity)
    (fun γ hγf => by obtain ⟨S, hS, hSM⟩ := (Finset.mem_filter.mp hγf).2; exact ⟨S, ⟨hS, γ, hγf, hSM⟩, hSM⟩)
    (fun S hH => by
      have hfl5 := hfl_aw S hH
      obtain ⟨⟨htr, _, _, _⟩, γ, hγf, hSM⟩ := hH
      obtain ⟨_, _, hSp, hdS, _, _, _⟩ := hT2_info S htr.1
      exact hwt2_aw (Finset.mem_filter.mp (Finset.mem_filter.mp hγf).1).1 hSp hdS hSM (Or.inr hfl5) htr.2.1 htr.2.2)
    (fun S hH E hEsub hEinc => by
      have hfl5 := hfl_aw S hH
      obtain ⟨⟨htr, _, hF1, hne⟩, γ, hγf, hSM⟩ := hH
      obtain ⟨_, _, hSp, hdS, hBS, _, hI3S⟩ := hT2_info S htr.1
      have hγΔ := (Finset.mem_filter.mp (Finset.mem_filter.mp hγf).1).1
      have hm0 := (flat6_cut_z (D := Dfl0) hSp hdS hBS hne hF1 ⟨rfl, rfl⟩ ⟨⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩, le_rfl⟩).1
      have hm1 := (flat6_cut_z (D := Dfl1) hSp hdS hBS hne hF1 ⟨rfl, rfl⟩ ⟨⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩, le_rfl⟩).1
      have hwt := hwt2_aw hγΔ hSp hdS hSM (Or.inr hfl5) htr.2.1 htr.2.2
      obtain ⟨hB0, hB1⟩ := hsingle2 slabRAY4 slabZ1 hγΔ hSp hdS hSM hI3S
        (htr.2.1 _ (R₀.rises (by omega) hf30_mem)) (htr.2.2 _ (R₁.rises (Nat.zero_le _) hf31_mem))
      have hdeg_bd := frac_bound_single (by positivity) (by positivity) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by linarith [one_le_affineDegree_le2 (flatIdeal6_isPrime hSp).ne_top (Or.inl hF1)]) hwt hm0 hm1 hB0 hB1
      have hbud : (24 : ℚ) * (3 * (c.df : ℚ) + 1) * MvPolynomial.affineDegree (flatIdeal6 S) <
          ((c.df + 1) * (c.df + 2) * (c.df + 3) * (c.df + 4) : ℕ) := by
        have hq : (24 : ℚ) * (3 * (c.df : ℚ) + 1) *
            ((i6ZTuple c.sFl_0 : ℚ) * (c.w4_aw_1 e q0 : ℚ) + (i6ZTuple (c.sFl_1 D2 w2 A2 B2) : ℚ) * (c.w4_aw_0 e q0 : ℚ)) <
            ((c.df + 1) * (c.df + 2) * (c.df + 3) * (c.df + 4) : ℕ) * (36 * (c.w4_aw_0 e q0 : ℚ) * (c.w4_aw_1 e q0 : ℚ)) := by
          exact_mod_cast hfl_bud
        have h1 : (0 : ℚ) < 36 * (c.w4_aw_0 e q0 : ℚ) * (c.w4_aw_1 e q0 : ℚ) := by positivity
        have hdeg' : MvPolynomial.affineDegree (flatIdeal6 S) ≤
            ((i6ZTuple c.sFl_0 : ℚ) * (c.w4_aw_1 e q0 : ℚ) + (i6ZTuple (c.sFl_1 D2 w2 A2 B2) : ℚ) * (c.w4_aw_0 e q0 : ℚ)) /
            (36 * (c.w4_aw_0 e q0 : ℚ) * (c.w4_aw_1 e q0 : ℚ)) := by
          rw [le_div_iff₀ h1]
          have h2 := mul_le_mul_of_nonneg_right hdeg_bd h1.le
          have hrhs : ((i6ZTuple c.sFl_0 : ℚ) / 36 / (c.w4_aw_0 e q0 : ℚ) +
              (i6ZTuple (c.sFl_1 D2 w2 A2 B2) : ℚ) / 36 / (c.w4_aw_1 e q0 : ℚ)) *
              (36 * (c.w4_aw_0 e q0 : ℚ) * (c.w4_aw_1 e q0 : ℚ)) =
              (i6ZTuple c.sFl_0 : ℚ) * (c.w4_aw_1 e q0 : ℚ) + (i6ZTuple (c.sFl_1 D2 w2 A2 B2) : ℚ) * (c.w4_aw_0 e q0 : ℚ) := by
            field_simp [hw4aw0.ne', hw4aw1.ne']
          dsimp only [Suite6Cfg.sFl_0, Suite6Cfg.sFl_1, R1, Suite6Base.R1] at h2 hrhs ⊢; rw [hrhs] at h2; exact h2
        calc (24 : ℚ) * (3 * (c.df : ℚ) + 1) * MvPolynomial.affineDegree (flatIdeal6 S)
            ≤ (24 : ℚ) * (3 * (c.df : ℚ) + 1) *
              (((i6ZTuple c.sFl_0 : ℚ) * (c.w4_aw_1 e q0 : ℚ) + (i6ZTuple (c.sFl_1 D2 w2 A2 B2) : ℚ) * (c.w4_aw_0 e q0 : ℚ)) /
               (36 * (c.w4_aw_0 e q0 : ℚ) * (c.w4_aw_1 e q0 : ℚ))) := mul_le_mul_of_nonneg_left hdeg' (by positivity)
          _ < _ := by rw [mul_div_assoc', div_lt_iff₀ h1]; exact hq
      have hEΔ : E ⊆ Γ := hEsub.trans ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hΔ))
      have hcnt := flat6_count_A4 M F hoh_hi_3849 (flatIdeal6_isPrime hSp) hF1 hdf_ge h3df hbud hEΔ
        fun γ' hγ' q hq => Ideal.comap_mono (liftIdeal6_mono (hEinc γ' hγ')) hq
      have hmono : 3 * (4 * ((b7000 + M.overhead.toNat : ℕ) : ℚ) + 2) * (c.df : ℚ) ≤ flC := by
        dsimp [flC]; have h1 : 3 * (4 * (b7000 + M.overhead.toNat) + 2) * c.df ≤ 3 * (4 * (b7065 + hi) + 2) * c.df :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by change 4 * (131071 + M.overhead.toNat) + 2 ≤ 4 * (131071 + hi) + 2; omega))
        exact_mod_cast h1
      have hE_le : (E.card : ℚ) ≤ flC * MvPolynomial.affineDegree (flatIdeal6 S) :=
        hcnt.trans (mul_le_mul_of_nonneg_right hmono (by linarith [one_le_affineDegree_le2 (flatIdeal6_isPrime hSp).ne_top (Or.inl hF1)]))
      exact ⟨hE_le.trans (mul_le_mul_of_nonneg_left hm0 (by positivity)),
        hE_le.trans (mul_le_mul_of_nonneg_left hm1 (by positivity))⟩)
    (fun S hH => ⟨Nat.cast_nonneg _, mul_nonneg (by positivity) (mass6_nonneg Dfl0 S {4, 5} (by simpa using (hT2_info S hH.1.1.1).choose_spec.2.2.2.1))⟩)
    (fun S hH => ⟨Nat.cast_nonneg _, mul_nonneg (by positivity) (mass6_nonneg Dfl1 S {4, 5} (by simpa using (hT2_info S hH.1.1.1).choose_spec.2.2.2.1))⟩)
    (fun T hHT => by
      rw [show (∑ S ∈ T, (v2_0 S : ℚ) * (flC * mass6 Dfl0 S {4, 5})) = flC * ∑ S ∈ T, (v2_0 S : ℚ) * mass6 Dfl0 S {4, 5} by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h := hsum2_0 Dfl0 T rfl rfl rfl rfl rfl rfl rfl rfl fun S hST => by
        obtain ⟨⟨htr, _, _, _⟩, γ, hγf, hSM⟩ := hHT S hST; obtain ⟨_, _, hSp, hdS, _, _, hI3S⟩ := hT2_info S htr.1
        exact ⟨γ, (Finset.mem_filter.mp (Finset.mem_filter.mp hγf).1).1, hSp, hdS, hSM, hI3S,
          htr.2.1 _ (R₀.rises (by omega) hf30_mem), htr.2.2 _ (R₁.rises (Nat.zero_le _) hf31_mem)⟩
      rwa [area6_frame6] at h)
    (fun T hHT => by
      rw [show (∑ S ∈ T, (v2_1 S : ℚ) * (flC * mass6 Dfl1 S {4, 5})) = flC * ∑ S ∈ T, (v2_1 S : ℚ) * mass6 Dfl1 S {4, 5} by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h := hsum2_1 Dfl1 T rfl rfl rfl rfl rfl rfl rfl rfl fun S hST => by
        obtain ⟨⟨htr, _, _, _⟩, γ, hγf, hSM⟩ := hHT S hST; obtain ⟨_, _, hSp, hdS, _, _, hI3S⟩ := hT2_info S htr.1
        exact ⟨γ, (Finset.mem_filter.mp (Finset.mem_filter.mp hγf).1).1, hSp, hdS, hSM, hI3S,
          htr.2.1 _ (R₀.rises (by omega) hf30_mem), htr.2.2 _ (R₁.rises (Nat.zero_le _) hf31_mem)⟩
      rwa [area6_frame6] at h)

private theorem bound_dim2_cl {u del} {M : P1.ModelAt H7065 u del} {Γ : Finset K}
    {F : P1.FamilyAt T7065 M Γ} {Δ : Finset K}
    {D2 w2 A2 B2 e q0 m2 lo hi : ℕ} {c : Suite6Cfg} {R₀ R₁ : Ramp6}
    (W : Suite6Base M F Δ D2 w2 A2 B2 e q0 m2 lo hi c R₀ R₁) (Kc : Suite6Core W) (Kw2 : Suite6Weights2 W Kc) :
    (W.Δ_2_cl.card : ℚ) ≤
      ((c.iso_p.K hi : ℚ) / 10000) * ((i6ZTuple c.sCl_0 : ℚ) / 36) / (c.w4_aw_0 e q0 : ℚ) +
      ((c.iso_p.K hi : ℚ) / 10000) * ((i6ZTuple (c.sCl_1 D2 w2 A2 B2) : ℚ) / 36) / (c.w4_aw_1 e q0 : ℚ) := by
  obtain ⟨⟨hlo201, _, hhi3849, _, _, _⟩, ⟨hd3_3, hw3_3, _, ha3_1, _, _⟩, ⟨hD2_3, hw2_3, _, hA2_1, _, _⟩,
    ⟨_, _, hk3jcl, hjcln3, hn3n4, hn4m3, hj1n1, hn1C, hn1Cm2⟩, _,
    ⟨_, _, _, _, hw4aw0, hw4aw1, hw4pl0, hw4pl1, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, hpil_pl⟩,
    ⟨hmk0_le, hmk0_lt, hs0_pos, hmk1_le, hmk1_lt, hs1_pos, hD0_hs, hw0_hs, hD1_hs, hw1_hs, hm0_hs, hm1_hs, _, hiso_p, _, hnpil⟩,
    _, _⟩ := W.hs
  have hoh_lo := W.hoh_lo; have hoh_hi := W.hoh_hi; have hΔ := W.hΔ
  have hD0 : Deep6Q R₀ e q0 c.m3 := W.hD0; have hsz0 := W.hsz0
  have hD1 : Deep6Q R₁ e q0 m2 := W.hD1; have hsz1 := W.hsz1
  let R1 := W.R1; have hf30_mem := W.hf30_mem; have hf31_mem := W.hf31_mem
  let isClS := W.isClS; let Δ_2_cl := W.Δ_2_cl; let v2_0 := W.v2_0; let v2_1 := W.v2_1
  have hR0_eq := Kc.hR0_eq; have hcoords := Kc.hcoords; have hT2_info := Kc.hT2_info
  have hwt2_pl := @Kw2.hwt2_pl; have hwt2_aw := @Kw2.hwt2_aw; have hsingle2 := @Kw2.hsingle2
  have hclear_curve := @Kw2.hclear_curve; have hsum2_0 := Kw2.hsum2_0; have hsum2_1 := Kw2.hsum2_1
  let Dcl0 := frame6 c.sCl_0 (hcoords c.R0 (mkSlab c.iso_p.D c.iso_p.W 1 0) slabV1)
  let Dcl1 := frame6 (c.sCl_1 D2 w2 A2 B2) (hcoords R1 (mkSlab c.iso_p.D c.iso_p.W 1 0) slabV1)
  let kpC : ℚ := (c.iso_p.K hi : ℚ) / 10000
  let Hcl : Ideal Poly6 → Prop := fun S => isClS S ∧ ∃ γ ∈ Δ_2_cl, S ≤ mark6 M F γ
  have hcl_aw : ∀ S, Hcl S → movingAt6 (liftIdeal6 S) 4 := fun S ⟨⟨htr, _, hF1, heq⟩, γ, hγc, hSM⟩ => by
    by_contra hn4
    obtain ⟨_, _, hSp, hdS, hBS, _, hI3S⟩ := hT2_info S htr.1
    have hγΔ := (Finset.mem_filter.mp (Finset.mem_filter.mp hγc).1).1
    have h1deg := one_le_affineDegree_le2 (flatIdeal6_isPrime hSp).ne_top (Or.inl hF1)
    have hm0 := (le_mul_of_one_le_right (by positivity) h1deg).trans
      (pillar6_insep (D := frame6 c.sSky4_0 (hcoords c.R0 slabRAY4 slabV1)) hSp hdS hBS heq hF1 hn4 ⟨rfl, rfl⟩
        ⟨⟨⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩, Nat.zero_le _⟩, le_rfl⟩)
    have hm1 := (le_mul_of_one_le_right (by positivity) h1deg).trans
      (pillar6_insep (D := frame6 (c.sSky4_1 D2 w2 A2 B2) (hcoords R1 slabRAY4 slabV1)) hSp hdS hBS heq hF1 hn4 ⟨rfl, rfl⟩
        ⟨⟨⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩, Nat.zero_le _⟩, le_rfl⟩)
    have hwt := hwt2_pl hγΔ hSp hdS hSM htr.2.1 htr.2.2
    obtain ⟨hB0, hB1⟩ := hsingle2 slabRAY4 slabV1 hγΔ hSp hdS hSM hI3S
      (htr.2.1 _ (R₀.rises (by omega) hf30_mem)) (htr.2.2 _ (R₁.rises (Nat.zero_le _) hf31_mem))
    have hbd := frac_bound_single (by positivity) (by positivity) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity) hwt hm0 hm1 hB0 hB1
    exact not_lt_of_ge hbd (z_lt_div_sum hw4pl0 hw4pl1 hpil_pl)
  have hpil_mass : ∀ {S : Ideal Poly6} {D : Bounds6}, S.IsPrime → Bound6 S 2 →
      S = (S.comap Polynomial.C).map Polynomial.C →
      DimLE5 (S.comap Polynomial.C) 1 →
      (3 ≤ (D.c 0).1.1 + (D.c 1).1.1 + (D.c 2).1.1 + (D.c 3).1.1) →
      (3 ≤ (D.c 0).1.2.1 + (D.c 1).1.2.1 + (D.c 2).1.2.1 + (D.c 3).1.2.1) →
      (1 ≤ (D.c 0).2 + (D.c 1).2 + (D.c 2).2 + (D.c 3).2) →
      D.c 5 = slabV1.cls ∧ D.b 5 = slabV1.b →
      curveDeg5 (S.comap Polynomial.C) (D.c 4) ≤ mass6 D S {4, 5} := fun {S} {D} hSp hBS heq hD1 hB hJ hA hD5 => by
    let C_S := S.comap Polynomial.C
    have hCp : C_S.IsPrime := Ideal.IsPrime.comap Polynomial.C
    have hX_not : (Polynomial.X : Poly6) ∉ S := by rw [heq]; exact X_not_mem_map_C hCp
    have hcut_eq : cut S Polynomial.X = locus6 0 C_S := by rw [heq]; exact cut_map_C_X_eq_locus6_zero C_S
    have hmin0 : (cut S Polynomial.X).IsMinimalPrime (locus6 0 C_S) := by
      rw [hcut_eq]; exact ⟨⟨locus6_prime hCp 0, le_rfl⟩, fun _ hQ _ => hQ.2⟩
    have hB0 : Bound6 (locus6 0 C_S) 1 := after_prime6 hSp hBS hX_not hmin0.le
    have hdiv := divisor_poly6 D S {4} 5 hSp (by decide) (by rw [Finset.card_singleton]; exact hBS)
      Polynomial.X (hD5.1.symm ▸ hD5.2.symm ▸ size6_X_v1) hX_not {locus6 0 C_S} id (cycleWeight (cut S Polynomial.X))
      (Set.injOn_id _) fun Q hQ => by rw [Finset.mem_singleton.mp hQ]; exact ⟨hmin0, (cycles6 hmin0).le⟩
    rw [Finset.sum_singleton, id_eq, show insert (5 : Fin 6) ({4} : Finset (Fin 6)) = {4, 5} by decide] at hdiv
    refine (mass6_locus6_curve D 0 hD1 hB0 hB hJ hA).trans ?_
    exact (le_mul_of_one_le_left (mass6_nonneg D (locus6 0 C_S) {4} (by simpa using hB0))
      (by exact_mod_cast cycle6_ge_one hmin0)).trans hdiv
  refine fiber_charge2 Δ_2_cl Hcl (fun S γ => S ≤ mark6 M F γ)
    (fun S => (v2_0 S : ℚ)) (fun S => (v2_1 S : ℚ))
    (fun S => kpC * mass6 Dcl0 S {4, 5}) (fun S => kpC * mass6 Dcl1 S {4, 5})
    (c.w4_aw_0 e q0 : ℚ) (c.w4_aw_1 e q0 : ℚ)
    (kpC * ((i6ZTuple c.sCl_0 : ℚ) / 36)) (kpC * ((i6ZTuple (c.sCl_1 D2 w2 A2 B2) : ℚ) / 36))
    (by positivity) (by positivity)
    (fun γ hγc => by obtain ⟨S, hS, hSM⟩ := (Finset.mem_filter.mp hγc).2; exact ⟨S, ⟨hS, γ, hγc, hSM⟩, hSM⟩)
    (fun S hH => by
      have hcl4 := hcl_aw S hH
      obtain ⟨⟨htr, _, _, _⟩, γ, hγc, hSM⟩ := hH
      obtain ⟨_, _, hSp, hdS, _, _, _⟩ := hT2_info S htr.1
      exact hwt2_aw (Finset.mem_filter.mp (Finset.mem_filter.mp hγc).1).1 hSp hdS hSM (Or.inl hcl4) htr.2.1 htr.2.2)
    (fun S hH E hEsub hEinc => by
      have hcl4 := hcl_aw S hH
      obtain ⟨⟨htr, h2, hF1, heq⟩, γ, hγc, hSM⟩ := hH
      obtain ⟨_, _, hSp, hdS, hBS, _, hI3S⟩ := hT2_info S htr.1
      have hγΔ := (Finset.mem_filter.mp (Finset.mem_filter.mp hγc).1).1
      obtain ⟨hCp, hDim1, hSloc, _, _⟩ := pillar6_facts hSp hdS heq
      have hd5C : d5s (S.comap Polynomial.C) = 1 := by have := (dim_map_C6 hCp).2; rw [← heq, hdS] at this; unfold d5s; omega
      obtain ⟨hdomZ, hdomY⟩ := variesAt5_of_card2 M F hCp h2 ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hΔ)) fun γ' hγ' => (Finset.mem_filter.mp hγ').2
      have hlocM : locus6 parameter5 (S.comap Polynomial.C) ≤ mark6 M F γ := by
        rw [locus6_eq]; exact sup_le (Ideal.map_le_iff_le_comap.mpr (Ideal.comap_mono hSM))
          ((Ideal.span_singleton_le_iff_mem _).mpr (mark6_eq_locus6 M F γ ▸ graph6_mem parameter5 _))
      have hclPair := hclear_curve hγΔ hCp hd5C hlocM hdomZ
      have hB0_u : 3 ≤ (c.R0.cls.1.1 + c.R0.cls.1.1 + c.R0.cls.1.1 + c.R0.cls.1.1) := by simp [Slab6.cls, hR0_eq.1, box5]; omega
      have hJ0_u : 3 ≤ (c.R0.cls.1.2.1 + c.R0.cls.1.2.1 + c.R0.cls.1.2.1 + c.R0.cls.1.2.1) := by simp [Slab6.cls, hR0_eq.2.1, box5]; omega
      have hA0_u : 1 ≤ (c.R0.cls.2 + c.R0.cls.2 + c.R0.cls.2 + c.R0.cls.2) := by simp [Slab6.cls, hR0_eq.2.2.1]; omega
      have hB1_u : 3 ≤ (c.R0.cls.1.1 + c.R0.cls.1.1 + c.R0.cls.1.1 + R1.cls.1.1) := by simp [Slab6.cls, hR0_eq.1, box5]; omega
      have hJ1_u : 3 ≤ (c.R0.cls.1.2.1 + c.R0.cls.1.2.1 + c.R0.cls.1.2.1 + R1.cls.1.2.1) := by simp [Slab6.cls, hR0_eq.2.1, box5]; omega
      have hA1_u : 1 ≤ (c.R0.cls.2 + c.R0.cls.2 + c.R0.cls.2 + R1.cls.2) := by simp [Slab6.cls, hR0_eq.2.2.1]; omega
      have hu0 := hpil_mass (D := frame6 c.sUV_0 (hcoords c.R0 slabZ1 slabV1)) hSp hBS heq hDim1 hB0_u hJ0_u hA0_u ⟨rfl, rfl⟩
      have hu1 := hpil_mass (D := frame6 (c.sUV_1 D2 w2 A2 B2) (hcoords R1 slabZ1 slabV1)) hSp hBS heq hDim1 hB1_u hJ1_u hA1_u ⟨rfl, rfl⟩
      have hwt := hwt2_aw hγΔ hSp hdS hSM (Or.inl hcl4) htr.2.1 htr.2.2
      obtain ⟨hB0_uv, hB1_uv⟩ := hsingle2 slabZ1 slabV1 hγΔ hSp hdS hSM hI3S
        (htr.2.1 _ (R₀.rises (by omega) hf30_mem)) (htr.2.2 _ (R₁.rises (Nat.zero_le _) hf31_mem))
      have hdegU : curveDeg5 (S.comap Polynomial.C) UClass5 ≤ (c.iso_p.n : ℚ) :=
        (frac_bound_single (by positivity) (by positivity) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (curveDeg5_nonneg hDim1 _) hwt hu0 hu1 hB0_uv hB1_uv).trans
          (z_le_div_sum hw4aw0 hw4aw1 hnpil)
      have hEΔ : E ⊆ Γ := hEsub.trans ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hΔ))
      have hbs := bookspring_from_clearOn6Pair M F hlo201 hhi3849 hoh_lo hoh_hi
        hD0 (by omega) htr.2.1 hmk0_le hmk0_lt hs0_pos (fun f hf => hsz0 f (R₀.rises (by omega) hf))
        hD1 (by omega) htr.2.2 hmk1_le hmk1_lt hs1_pos (fun f hf => hsz1 f (R₁.rises (by omega) hf))
        hSloc hCp hDim1 hdomZ hdomY hdegU hclPair hD0_hs hw0_hs hD1_hs hw1_hs hm0_hs hm1_hs hiso_p hEΔ
        fun γ' hγ' p hp => mem_aeval_zero_of_le_mark6 M F (hEinc γ' hγ') hp
      have hEc : (E.card : ℚ) ≤ kpC * deg5Cap (S.comap Polynomial.C) c.iso_p.cap := by
        dsimp [kpC]; rw [Nat.cast_mul, Nat.cast_ofNat] at hbs; linarith
      have hcap_le : deg5Cap (S.comap Polynomial.C) c.iso_p.cap ≤
          curveDeg5 (S.comap Polynomial.C) (mkSlab c.iso_p.D c.iso_p.W 1 0).cls := by
        rw [Iso6.cap, deg5Cap_eq_curveDeg5 hDim1 (chamber5_box5 hiso_p.chamber)]
        refine curveDeg5_mono hDim1 (chamber5_box5 hiso_p.chamber) (chamber5_box5 (le_max_right _ _)) ?_
        simp only [mkSlab, Slab6.cls, max_eq_left hiso_p.chamber]
        exact ⟨⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, Nat.zero_le 1⟩
      have hm0 := hcap_le.trans (hpil_mass (D := Dcl0) hSp hBS heq hDim1 hB0_u hJ0_u hA0_u ⟨rfl, rfl⟩)
      have hm1 := hcap_le.trans (hpil_mass (D := Dcl1) hSp hBS heq hDim1 hB1_u hJ1_u hA1_u ⟨rfl, rfl⟩)
      exact ⟨hEc.trans (mul_le_mul_of_nonneg_left hm0 (by positivity)),
        hEc.trans (mul_le_mul_of_nonneg_left hm1 (by positivity))⟩)
    (fun S hH => ⟨Nat.cast_nonneg _, mul_nonneg (by positivity) (mass6_nonneg Dcl0 S {4, 5} (by simpa using (hT2_info S hH.1.1.1).choose_spec.2.2.2.1))⟩)
    (fun S hH => ⟨Nat.cast_nonneg _, mul_nonneg (by positivity) (mass6_nonneg Dcl1 S {4, 5} (by simpa using (hT2_info S hH.1.1.1).choose_spec.2.2.2.1))⟩)
    (fun T hHT => by
      rw [show (∑ S ∈ T, (v2_0 S : ℚ) * (kpC * mass6 Dcl0 S {4, 5})) = kpC * ∑ S ∈ T, (v2_0 S : ℚ) * mass6 Dcl0 S {4, 5} by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h := hsum2_0 Dcl0 T rfl rfl rfl rfl rfl rfl rfl rfl fun S hST => by
        obtain ⟨⟨htr, _, _, _⟩, γ, hγc, hSM⟩ := hHT S hST; obtain ⟨_, _, hSp, hdS, _, _, hI3S⟩ := hT2_info S htr.1
        exact ⟨γ, (Finset.mem_filter.mp (Finset.mem_filter.mp hγc).1).1, hSp, hdS, hSM, hI3S,
          htr.2.1 _ (R₀.rises (by omega) hf30_mem), htr.2.2 _ (R₁.rises (Nat.zero_le _) hf31_mem)⟩
      rwa [area6_frame6] at h)
    (fun T hHT => by
      rw [show (∑ S ∈ T, (v2_1 S : ℚ) * (kpC * mass6 Dcl1 S {4, 5})) = kpC * ∑ S ∈ T, (v2_1 S : ℚ) * mass6 Dcl1 S {4, 5} by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h := hsum2_1 Dcl1 T rfl rfl rfl rfl rfl rfl rfl rfl fun S hST => by
        obtain ⟨⟨htr, _, _, _⟩, γ, hγc, hSM⟩ := hHT S hST; obtain ⟨_, _, hSp, hdS, _, _, hI3S⟩ := hT2_info S htr.1
        exact ⟨γ, (Finset.mem_filter.mp (Finset.mem_filter.mp hγc).1).1, hSp, hdS, hSM, hI3S,
          htr.2.1 _ (R₀.rises (by omega) hf30_mem), htr.2.2 _ (R₁.rises (Nat.zero_le _) hf31_mem)⟩
      rwa [area6_frame6] at h)

private theorem bound_sheet {u del} {M : P1.ModelAt H7065 u del} {Γ : Finset K}
    {F : P1.FamilyAt T7065 M Γ} {Δ : Finset K}
    {D2 w2 A2 B2 e q0 m2 lo hi : ℕ} {c : Suite6Cfg} {R₀ R₁ : Ramp6}
    (W : Suite6Base M F Δ D2 w2 A2 B2 e q0 m2 lo hi c R₀ R₁) (Kc : Suite6Core W) (Kw2 : Suite6Weights2 W Kc) (Kw1 : Suite6Weights1 W Kc) :
    (W.Δ_2_sh.card : ℚ) + (W.Δ_1_sh.card : ℚ) ≤
      ((i6ZTuple (c.sSh_0 D2 w2 A2 B2) : ℚ) / 36) / (c.eta5_0 : ℚ) +
      ((i6ZTuple (c.sSh_1 D2 w2 A2 B2) : ℚ) / 36) / (c.eta5_1 : ℚ) := by
  obtain ⟨⟨hlo201, _, hhi3849, _, _, _⟩, ⟨hd3_3, hw3_3, hw3d3, ha3_1, _, _⟩, ⟨hD2_3, hw2_3, hw2D2, hA2_1, _, _⟩,
    ⟨hi12, hi2k3, hk3jcl, hjcln3, hn3n4, hn4m3, hj1n1, hn1C, hn1Cm2⟩, _,
    ⟨_, _, hw4ax0, hw4ax1, _, _, _, _, hw5ax0, hw5ax1, _, _, _, _⟩,
    ⟨_, hsky5, _, _, _, _⟩,
    ⟨hmk0_le, hmk0_lt, hs0_pos, hmk1_le, hmk1_lt, hs1_pos, hD0_hs, hw0_hs, hD1_hs, hw1_hs, hm0_hs, hm1_hs, hiso_s, _, hnsurf, _⟩,
    ⟨heta0_pos, heta0_le, heta1_pos, heta1_le, hbd0_ge, hbw0_ge, hbw0_le, hbd1_ge, hbw1_ge, hbw1_le, hsc0, hsc1, hr0_bw, hr0_a, hr1_bw, hr1_a⟩,
    _⟩ := W.hs
  have hoh_lo := W.hoh_lo; have hoh_hi := W.hoh_hi; have hΔ := W.hΔ
  have (γ : K) : (mark6 M F γ).IsPrime := mark6_isPrime M F γ
  have hD0 : Deep6Q R₀ e q0 c.m3 := W.hD0; have hsz0 := W.hsz0
  have hD1 : Deep6Q R₁ e q0 m2 := W.hD1; have hsz1 := W.hsz1
  let R1 := W.R1; let flag3 := W.flag3; let flag4 := W.flag4; let g3 := W.g3; let g4 := W.g4
  have hf0_mem := W.hf0_mem; have hf1_mem := W.hf1_mem; have hf2_mem := W.hf2_mem
  have hf30_mem := W.hf30_mem; have hf31_mem := W.hf31_mem; have hf40_mem := W.hf40_mem; have hf41_mem := W.hf41_mem
  let isShS := W.isShS; let sheetC := W.sheetC; let Δ_deep := W.Δ_deep
  let Δ_2_sh := W.Δ_2_sh; let Δ_1_sh := W.Δ_1_sh; let v2_0 := W.v2_0; let v2_1 := W.v2_1; let v1_0 := W.v1_0; let v1_1 := W.v1_1
  have hR0_eq := Kc.hR0_eq; have hsz0_R0 := @Kc.hsz0_R0; have hsz1_R1 := @Kc.hsz1_R1
  have hg4_sz := Kc.hg4_sz; have hcoords := Kc.hcoords; have hW_dim2 := @Kc.hW_dim2; have hS_dim1 := @Kc.hS_dim1
  have hT2_info := Kc.hT2_info; have hT1_info := Kc.hT1_info
  have hwt2_ax := @Kw2.hwt2_ax; have hsingle2 := @Kw2.hsingle2
  have hno_sky4 := @Kw2.hno_sky4; have hclear_curve := @Kw2.hclear_curve
  have hwt1_ax := @Kw1.hwt1_ax; have hsum1_pair := Kw1.hsum1_pair
  let Dsh0 := frame6 (c.sSh_0 D2 w2 A2 B2) (hcoords c.R0 (mkSlab c.bd0 c.bw0 (max c.a3 A2) (max c.b3 B2)) slabGRAPH)
  let Dsh1 := frame6 (c.sSh_1 D2 w2 A2 B2) (hcoords R1 (mkSlab c.bd1 c.bw1 (max c.a3 A2) (max c.b3 B2)) slabGRAPH)
  let Hsh2 : Ideal Poly6 → Prop := fun S => isShS S ∧ ∃ γ ∈ Δ_2_sh, S ≤ mark6 M F γ
  let Hsh1 : Ideal Poly6 → Prop := fun C => sheetC C ∧ ∃ γ ∈ Δ_1_sh, C ≤ mark6 M F γ
  have hDsh_g4 : ∀ (D : Bounds6) (bd bw : ℕ), max c.d3 D2 ≤ bd → max c.w3 w2 ≤ bw → bw ≤ bd →
      D.c 4 = (mkSlab bd bw (max c.a3 A2) (max c.b3 B2)).cls ∧ D.b 4 = max c.b3 B2 →
      ∀ S, Size6 (g4 S) (D.c 4) (D.b 4) := fun D bd bw hbd hbw hle hD4 S => by
    have hsub : leClass5 (c.M4 D2 w2 A2 B2).cls (D.c 4) := by
      rw [hD4.1]; simp only [Suite6Cfg.M4, mkSlab, Slab6.cls, max_eq_left hle, max_eq_left (max_le_max hw3d3 hw2D2)]
      exact ⟨⟨hbd, hbw, Nat.div_le_div_right hbw, Nat.div_le_div_right hbw⟩, le_rfl⟩
    exact size6_mono hsub (by rw [hD4.2]; rfl) (hg4_sz S)
  have hB0_u : 3 ≤ (c.R0.cls.1.1 + c.R0.cls.1.1 + c.R0.cls.1.1 + c.R0.cls.1.1) := by simp [Slab6.cls, hR0_eq.1, box5]; omega
  have hJ0_u : 3 ≤ (c.R0.cls.1.2.1 + c.R0.cls.1.2.1 + c.R0.cls.1.2.1 + c.R0.cls.1.2.1) := by simp [Slab6.cls, hR0_eq.2.1, box5]; omega
  have hA0_u : 1 ≤ (c.R0.cls.2 + c.R0.cls.2 + c.R0.cls.2 + c.R0.cls.2) := by simp [Slab6.cls, hR0_eq.2.2.1]; omega
  have hB1_u : 3 ≤ (c.R0.cls.1.1 + c.R0.cls.1.1 + c.R0.cls.1.1 + R1.cls.1.1) := by simp [Slab6.cls, hR0_eq.1, box5]; omega
  have hJ1_u : 3 ≤ (c.R0.cls.1.2.1 + c.R0.cls.1.2.1 + c.R0.cls.1.2.1 + R1.cls.1.2.1) := by simp [Slab6.cls, hR0_eq.2.1, box5]; omega
  have hA1_u : 1 ≤ (c.R0.cls.2 + c.R0.cls.2 + c.R0.cls.2 + R1.cls.2) := by simp [Slab6.cls, hR0_eq.2.2.1]; omega
  -- Point bound on S ∈ Hsh2 for a given branch k ∈ {0, 1}
  have hsh2_pt : ∀ (D : Bounds6) (bd bw w4k etak : ℕ),
      0 < w4k → 0 < etak → bw ≤ bd →
      D.c 4 = (mkSlab bd bw (max c.a3 A2) (max c.b3 B2)).cls →
      D.c 5 = slabGRAPH.cls ∧ D.b 5 = slabGRAPH.b →
      (3 ≤ (D.c 0).1.1 + (D.c 1).1.1 + (D.c 2).1.1 + (D.c 3).1.1) →
      (3 ≤ (D.c 0).1.2.1 + (D.c 1).1.2.1 + (D.c 2).1.2.1 + (D.c 3).1.2.1) →
      (1 ≤ (D.c 0).2 + (D.c 1).2 + (D.c 2).2 + (D.c 3).2) →
      leCap5 (scaleCap5 (c.iso_s.K hi * etak) c.iso_s.cap) (scaleCap5 (10000 * w4k) (box5 bd bw)) →
      3 * ceilDiv etak w4k ≤ bw → ceilDiv etak w4k ≤ max c.a3 A2 →
      ∀ S, Hsh2 S → ∀ E : Finset K, E ⊆ Δ_2_sh → (∀ γ ∈ E, S ≤ mark6 M F γ) →
      (E.card : ℚ) ≤ ((w4k : ℚ) / (etak : ℚ)) * mass6 D S {4, 5} :=
    fun D bd bw w4k etak hw4k hetak hbwbd hD4 hD5 hBu hJu hAu hsc hr_bw hr_a S ⟨⟨htr, h2, _, hax⟩, γ0, hγ0s, hSM0⟩ E hEsub hEinc => by
      obtain ⟨_, _, hSp, hdS, hBS, _, hI3S⟩ := hT2_info S htr.1
      have hγ0Δ := (Finset.mem_filter.mp (Finset.mem_filter.mp hγ0s).1).1
      have hnotg : graph6 parameter5 ∉ S := fun hgS => by
        have hz0 := not_mem_z_sub_of_two M F h2 (fun γ' hγ' => (Finset.mem_filter.mp hγ').2)
          (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hγ0s).1, hSM0⟩)
        exact hno_sky4 hγ0Δ hSp hdS hBS hSM0 hgS hz0 (baseOf6_mono (R₀.rises hjcln3) htr.2.1) (baseOf6_mono (R₁.rises hj1n1) htr.2.2)
      have hcovQ : ∀ γ ∈ E, ∃ Q, (cut S (graph6 parameter5)).IsMinimalPrime Q ∧ Q ≤ mark6 M F γ := fun γ hγ => by
        have := mark6_isPrime M F γ
        exact Ideal.exists_minimalPrimes_le (cut_le.mpr ⟨hEinc γ hγ, mark6_eq_locus6 M F γ ▸ graph6_mem parameter5 _⟩)
      choose Qof hQof using fun γ (hγ : γ ∈ E) => hcovQ γ hγ
      let TQ : Finset (Ideal Poly6) := E.attach.image fun γ => Qof γ.1 γ.2
      have hE_le : (E.card : ℚ) ≤ ∑ Q ∈ TQ, ((E.filter fun γ => Q ≤ mark6 M F γ).card : ℚ) := by
        have hsub : E ⊆ TQ.biUnion fun Q => E.filter fun γ => Q ≤ mark6 M F γ := fun γ hγ =>
          Finset.mem_biUnion.mpr ⟨Qof γ hγ, Finset.mem_image.mpr ⟨⟨γ, hγ⟩, Finset.mem_attach _ _, rfl⟩,
            Finset.mem_filter.mpr ⟨hγ, (hQof γ hγ).2⟩⟩
        exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (by exact_mod_cast Finset.card_biUnion_le)
      have hQ_pt : ∀ Q ∈ TQ, ((E.filter fun γ => Q ≤ mark6 M F γ).card : ℚ) ≤
          ((w4k : ℚ) / (etak : ℚ)) * ((cycleWeight (cut S (graph6 parameter5)) Q : ℚ) * mass6 D Q {4}) := fun Q hQT => by
        obtain ⟨⟨γ1, hγ1E⟩, _, hQeq_of⟩ := Finset.mem_image.mp hQT
        obtain ⟨hQmin, hQM1⟩ := hQeq_of ▸ hQof γ1 hγ1E
        have hQp : Q.IsPrime := hQmin.isPrime
        have hdQ : d6 Q = 1 := by have := next_dim6 hSp hnotg hQmin; omega
        have hBQ : Bound6 Q 1 := after_prime6 hSp hBS hnotg hQmin.le
        have hcw1 : (1 : ℚ) ≤ (cycleWeight (cut S (graph6 parameter5)) Q : ℚ) := by exact_mod_cast cycle6_ge_one hQmin
        have hgQ : graph6 parameter5 ∈ Q := hQmin.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
        let EQ := E.filter fun γ => Q ≤ mark6 M F γ
        have hQ_base : (EQ.card : ℚ) ≤ ((w4k : ℚ) / (etak : ℚ)) * mass6 D Q {4} := by
          by_cases hEQ1 : EQ.card ≤ 1
          · rcases Nat.eq_zero_or_pos EQ.card with h0 | hpos
            · rw [h0, Nat.cast_zero]; exact mul_nonneg (by positivity) (mass6_nonneg D Q {4} (by simpa using hBQ))
            · obtain ⟨γ2, hγ2⟩ := Finset.card_pos.mp hpos
              let r := ceilDiv etak w4k
              have hr_pos : 1 ≤ r := Nat.div_pos (by omega) hw4k
              have hm_r := coord_pow_mass6_ge M F γ2 (D := D) hr_pos hQp hdQ hBQ hgQ (Finset.mem_filter.mp hγ2).2
                ⟨⟨by rw [hD4]; simp [mkSlab, Slab6.cls, max_eq_left hbwbd, box5]; omega,
                  by rw [hD4]; simp [mkSlab, Slab6.cls, max_eq_left hbwbd, box5]; omega,
                  by rw [hD4]; simp [mkSlab, Slab6.cls, max_eq_left hbwbd, box5]; omega,
                  by rw [hD4]; simp [mkSlab, Slab6.cls, max_eq_left hbwbd, box5]; omega⟩,
                 by rw [hD4]; simpa [mkSlab, Slab6.cls, r] using hr_a⟩
              have h1r : (1 : ℚ) ≤ ((w4k : ℚ) / (etak : ℚ)) * (r : ℚ) := by
                rw [div_mul_eq_mul_div, one_le_div (by positivity)]
                exact_mod_cast (le_mul_ceilDiv hw4k).trans_eq (mul_comm _ _)
              exact (by exact_mod_cast hEQ1 : (EQ.card : ℚ) ≤ 1).trans (h1r.trans (mul_le_mul_of_nonneg_left hm_r (by positivity)))
          · have hEQ2 : 2 ≤ EQ.card := by omega
            have hγ1Δ : γ1 ∈ Δ := (Finset.mem_filter.mp (Finset.mem_filter.mp (hEsub hγ1E)).1).1
            have hQeq : Q = locus6 parameter5 (Q.comap Polynomial.C) := on_graph6 hgQ
            let CQ := Q.comap Polynomial.C
            have hCQp : CQ.IsPrime := Ideal.IsPrime.comap Polynomial.C
            have hdCQ : d5s CQ = 1 := by rw [← locus6_dim parameter5 CQ, ← hQeq]; exact hdQ
            have hD1Q : DimLE5 CQ 1 := (dimLE5_iff_hilbert_le hCQp.ne_top 1).mpr hdCQ.le
            have hEQΔ : EQ ⊆ Γ := (Finset.filter_subset _ _).trans (hEsub.trans ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hΔ)))
            obtain ⟨hdomZ, hdomY⟩ := variesAt5_of_card2 M F hCQp hEQ2 hEQΔ fun γ' hγ' => (Finset.mem_filter.mp hγ').2
            have hclQ := hclear_curve hγ1Δ hCQp hdCQ (hQeq ▸ hQM1) hdomZ
            have hdu : ∀ (D_u : Bounds6), D_u.c 4 = slabZ1.cls → D_u.c 5 = slabGRAPH.cls ∧ D_u.b 5 = slabGRAPH.b →
                (3 ≤ (D_u.c 0).1.1 + (D_u.c 1).1.1 + (D_u.c 2).1.1 + (D_u.c 3).1.1) →
                (3 ≤ (D_u.c 0).1.2.1 + (D_u.c 1).1.2.1 + (D_u.c 2).1.2.1 + (D_u.c 3).1.2.1) →
                (1 ≤ (D_u.c 0).2 + (D_u.c 1).2 + (D_u.c 2).2 + (D_u.c 3).2) →
                curveDeg5 CQ UClass5 ≤ mass6 D_u S {4, 5} := fun D_u hDu4 hDu5 hBu' hJu' hAu' => by
              have hdiv := divisor_poly6 D_u S {4} 5 hSp (by decide) (by rw [Finset.card_singleton]; exact hBS)
                (graph6 parameter5) (hDu5.1.symm ▸ hDu5.2.symm ▸ size6_graph6_param5) hnotg {Q} id
                (cycleWeight (cut S (graph6 parameter5))) (Set.injOn_id _) fun Q' hQ' => by
                  rw [Finset.mem_singleton.mp hQ']; exact ⟨hQmin, (cycles6 hQmin).le⟩
              rw [Finset.sum_singleton, id_eq, show insert (5 : Fin 6) ({4} : Finset (Fin 6)) = {4, 5} by decide] at hdiv
              have hcur := mass6_locus6_curve D_u parameter5 hD1Q (hQeq ▸ hBQ) hBu' hJu' hAu'
              rw [← hQeq, hDu4] at hcur
              exact hcur.trans ((le_mul_of_one_le_left (mass6_nonneg D_u Q {4} (by simpa using hBQ)) hcw1).trans hdiv)
            have hu0 := hdu (frame6 c.sUG_0 (hcoords c.R0 slabZ1 slabGRAPH)) rfl ⟨rfl, rfl⟩ hB0_u hJ0_u hA0_u
            have hu1 := hdu (frame6 (c.sUG_1 D2 w2 A2 B2) (hcoords R1 slabZ1 slabGRAPH)) rfl ⟨rfl, rfl⟩ hB1_u hJ1_u hA1_u
            have hwt := hwt2_ax hγ0Δ hSp hdS hSM0 hax htr.2.1 htr.2.2
            obtain ⟨hB0_ug, hB1_ug⟩ := hsingle2 slabZ1 slabGRAPH hγ0Δ hSp hdS hSM0 hI3S
              (htr.2.1 _ (R₀.rises (by omega) hf30_mem)) (htr.2.2 _ (R₁.rises (Nat.zero_le _) hf31_mem))
            have hdegU : curveDeg5 CQ UClass5 ≤ (c.iso_s.n : ℚ) :=
              (frac_bound_single (by positivity) (by positivity) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (curveDeg5_nonneg hD1Q _) hwt hu0 hu1 hB0_ug hB1_ug).trans
                (z_le_div_sum hw4ax0 hw4ax1 hnsurf)
            have hbs := bookspring_from_clearOn6Pair M F hlo201 hhi3849 hoh_lo hoh_hi
              hD0 (by omega) htr.2.1 hmk0_le hmk0_lt hs0_pos (fun f hf => hsz0 f (R₀.rises (by omega) hf))
              hD1 (by omega) htr.2.2 hmk1_le hmk1_lt hs1_pos (fun f hf => hsz1 f (R₁.rises (by omega) hf))
              (hQeq ▸ le_sup_left.trans hQmin.le) hCQp hD1Q hdomZ hdomY hdegU hclQ hD0_hs hw0_hs hD1_hs hw1_hs hm0_hs hm1_hs hiso_s hEQΔ
              fun γ' hγ' p hp => mem_aeval_zero_of_le_mark6 M F (Finset.mem_filter.mp hγ').2 hp
            have hscale : ((c.iso_s.K hi * etak : ℕ) : ℚ) * deg5Cap CQ c.iso_s.cap ≤
                ((10000 * w4k : ℕ) : ℚ) * curveDeg5 CQ (D.c 4) := by
              rw [Iso6.cap, deg5Cap_eq_curveDeg5 hD1Q (chamber5_box5 hiso_s.chamber),
                ← curveDeg5_scale hD1Q (chamber5_box5 hiso_s.chamber) (c.iso_s.K hi * etak),
                ← curveDeg5_scale hD1Q (D.valid 4) (10000 * w4k)]
              refine curveDeg5_mono hD1Q (chamber5_scale (chamber5_box5 hiso_s.chamber) _) (chamber5_scale (D.valid 4) _) ?_
              rw [hD4]; simp only [scaleClass5, mkSlab, Slab6.cls, max_eq_left hbwbd, mul_zero]
              exact ⟨hsc, Nat.zero_le _⟩
            have hmassQ : curveDeg5 CQ (D.c 4) ≤ mass6 D Q {4} := by
              have := mass6_locus6_curve D parameter5 hD1Q (hQeq ▸ hBQ) hBu hJu hAu; rwa [← hQeq] at this
            have hcomb : ((10000 * etak : ℕ) : ℚ) * (EQ.card : ℚ) ≤ ((10000 * w4k : ℕ) : ℚ) * mass6 D Q {4} := by
              have hbs' : ((10000 * etak : ℕ) : ℚ) * (EQ.card : ℚ) ≤ ((c.iso_s.K hi * etak : ℕ) : ℚ) * deg5Cap CQ c.iso_s.cap := by
                push_cast at hbs ⊢; nlinarith
              exact hbs'.trans (hscale.trans (mul_le_mul_of_nonneg_left hmassQ (by positivity)))
            rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
            push_cast at hcomb; linarith
        exact hQ_base.trans (mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_left (mass6_nonneg D Q {4} (by simpa using hBQ)) hcw1) (by positivity))
      have hdivS := divisor_poly6 D S {4} 5 hSp (by decide) (by rw [Finset.card_singleton]; exact hBS)
        (graph6 parameter5) (hD5.1.symm ▸ hD5.2.symm ▸ size6_graph6_param5) hnotg TQ id
        (cycleWeight (cut S (graph6 parameter5))) (Set.injOn_id _) fun Q hQT => by
          obtain ⟨⟨γ1, hγ1E⟩, _, rfl⟩ := Finset.mem_image.mp hQT
          exact ⟨(hQof γ1 hγ1E).1, (cycles6 (hQof γ1 hγ1E).1).le⟩
      rw [show insert (5 : Fin 6) ({4} : Finset (Fin 6)) = {4, 5} by decide] at hdivS
      calc (E.card : ℚ) ≤ ∑ Q ∈ TQ, ((E.filter fun γ => Q ≤ mark6 M F γ).card : ℚ) := hE_le
        _ ≤ ∑ Q ∈ TQ, ((w4k : ℚ) / (etak : ℚ)) * ((cycleWeight (cut S (graph6 parameter5)) Q : ℚ) * mass6 D Q {4}) :=
            Finset.sum_le_sum hQ_pt
        _ = ((w4k : ℚ) / (etak : ℚ)) * ∑ Q ∈ TQ, (cycleWeight (cut S (graph6 parameter5)) Q : ℚ) * mass6 D Q {4} :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ ((w4k : ℚ) / (etak : ℚ)) * mass6 D S {4, 5} := mul_le_mul_of_nonneg_left (by simpa using hdivS) (by positivity)
  -- Point bound on C ∈ Hsh1 (discharges Guard 2 Sky5!)
  have hsh1_pt : ∀ (D : Bounds6), D.c 5 = slabGRAPH.cls ∧ D.b 5 = slabGRAPH.b →
      ∀ C, Hsh1 C → ∀ E : Finset K, E ⊆ Δ_1_sh → (∀ γ ∈ E, C ≤ mark6 M F γ) →
      (E.card : ℚ) ≤ mass6 D C {5} := fun D hD5 C ⟨⟨htr1, h2, hax⟩, γ0, hγ0s, hCM0⟩ E _ hEinc => by
    obtain ⟨_, _, hCp, hdC, hBC, _, hI3C⟩ := hT1_info C htr1.1
    have hγ0d : γ0 ∈ Δ_deep := (Finset.mem_filter.mp (Finset.mem_filter.mp hγ0s).1).1
    have hnotg : graph6 parameter5 ∉ C := fun hgC => by
      have hz0 := not_mem_z_sub_of_two M F h2 (fun γ' hγ' => (Finset.mem_filter.mp hγ').2)
        (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hγ0s).1, hCM0⟩)
      have hwt := hwt1_ax hγ0d hCp hdC hCM0 hax htr1.2.1 htr1.2.2
      have hm0 := graph_line6_dim1 M F γ0 (D := frame6 (c.sSky5_0 D2 w2 A2 B2) (hcoords c.R0 (c.M4 D2 w2 A2 B2) slabV1))
        hCp hdC hBC hgC hCM0 hz0 ⟨⟨⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩, Nat.zero_le _⟩, le_rfl⟩
      have hm1 := graph_line6_dim1 M F γ0 (D := frame6 (c.sSky5_1 D2 w2 A2 B2) (hcoords R1 (c.M4 D2 w2 A2 B2) slabV1))
        hCp hdC hBC hgC hCM0 hz0 ⟨⟨⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩, Nat.zero_le _⟩, le_rfl⟩
      obtain ⟨hB0, hB1⟩ := hsum1_pair slabV1 {C} fun _ hm => by
        rw [Finset.mem_singleton.mp hm]
        exact ⟨γ0, hγ0d, hCp, hdC, hCM0, hI3C, htr1.2.1 _ (R₀.rises (by omega) hf30_mem),
          htr1.2.2 _ (R₁.rises (Nat.zero_le _) hf31_mem), htr1.2.1 _ (R₀.rises (by omega) hf40_mem),
          htr1.2.2 _ (R₁.rises (by omega) hf41_mem)⟩
      rw [Finset.sum_singleton] at hB0 hB1
      have hbd := frac_bound_single (by positivity) (by positivity) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity) hwt hm0 hm1 hB0 hB1
      exact not_lt_of_ge hbd (z_lt_div_sum hw5ax0 hw5ax1 hsky5)
    have hinj : Set.InjOn (mark6 M F) (E : Set K) := (mark6_injective M F).injOn
    have hdiv := divisor_poly6 D C ∅ 5 hCp (by decide) (by rw [Finset.card_empty]; exact hBC)
      (graph6 parameter5) (hD5.1.symm ▸ hD5.2.symm ▸ size6_graph6_param5) hnotg E (mark6 M F) (fun _ => 1) hinj fun γ hγ => by
        have hmin : (cut C (graph6 parameter5)).IsMinimalPrime (mark6 M F γ) := by
          refine ⟨⟨mark6_isPrime M F γ, cut_le.mpr ⟨hEinc γ hγ, mark6_eq_locus6 M F γ ▸ graph6_mem parameter5 _⟩⟩, fun Q hQ hQM => ?_⟩
          by_contra hne; have hlt := strict_dim6 hQ.1 (mark6_isPrime M F γ) (lt_of_le_not_ge hQM hne); rw [dim6_mark6] at hlt
          have := hQ.1; obtain ⟨Q0, hQ0, hQ0Q⟩ := Ideal.exists_minimalPrimes_le hQ.2
          have := next_dim6 hCp hnotg hQ0
          have := hQ0Q.eq_or_lt.elim (fun h => by rw [h]) (fun h => (strict_dim6 hQ0.isPrime hQ.1 h).le); omega
        exact ⟨hmin, by rw [← cycles6 hmin]; exact_mod_cast cycle6_ge_one hmin⟩
    simpa [mass6_mark6] using hdiv
  refine joint_fiber_charge2 Δ_2_sh Δ_1_sh Hsh2 (fun S γ => S ≤ mark6 M F γ) Hsh1 (fun C γ => C ≤ mark6 M F γ)
    (fun S => (v2_0 S : ℚ)) (fun S => (v2_1 S : ℚ)) (fun S => mass6 Dsh0 S {4, 5}) (fun S => mass6 Dsh1 S {4, 5})
    (fun C => (v1_0 C : ℚ)) (fun C => (v1_1 C : ℚ)) (fun C => mass6 Dsh0 C {5}) (fun C => mass6 Dsh1 C {5})
    (c.w4_ax_0 e q0 : ℚ) (c.w4_ax_1 e q0 : ℚ) (c.eta5_0 : ℚ) (c.eta5_1 : ℚ)
    ((i6ZTuple (c.sSh_0 D2 w2 A2 B2) : ℚ) / 36) ((i6ZTuple (c.sSh_1 D2 w2 A2 B2) : ℚ) / 36)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (fun γ hγs => by obtain ⟨S, hS, hSM⟩ := (Finset.mem_filter.mp hγs).2; exact ⟨S, ⟨hS, γ, hγs, hSM⟩, hSM⟩)
    (fun γ hγs => by obtain ⟨C, hC, hCM⟩ := (Finset.mem_filter.mp hγs).2; exact ⟨C, ⟨hC, γ, hγs, hCM⟩, hCM⟩)
    (fun S ⟨⟨htr, _, _, hax⟩, γ, hγs, hSM⟩ => by
      obtain ⟨_, _, hSp, hdS, _, _, _⟩ := hT2_info S htr.1
      exact hwt2_ax (Finset.mem_filter.mp (Finset.mem_filter.mp hγs).1).1 hSp hdS hSM hax htr.2.1 htr.2.2)
    (fun C ⟨⟨htr1, _, hax⟩, γ, hγs, hCM⟩ => by
      obtain ⟨_, _, hCp, hdC, _, _, _⟩ := hT1_info C htr1.1
      have hwt := hwt1_ax (Finset.mem_filter.mp (Finset.mem_filter.mp hγs).1).1 hCp hdC hCM hax htr1.2.1 htr1.2.2
      exact hwt.trans (add_le_add (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by exact_mod_cast heta0_le))
        (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by exact_mod_cast heta1_le))))
    (fun S hH E hEsub hEinc => ⟨hsh2_pt Dsh0 c.bd0 c.bw0 (c.w4_ax_0 e q0) c.eta5_0 hw4ax0 heta0_pos hbw0_le rfl ⟨rfl, rfl⟩
        hB0_u hJ0_u hA0_u hsc0 hr0_bw hr0_a S hH E hEsub hEinc,
      hsh2_pt Dsh1 c.bd1 c.bw1 (c.w4_ax_1 e q0) c.eta5_1 hw4ax1 heta1_pos hbw1_le rfl ⟨rfl, rfl⟩
        hB1_u hJ1_u hA1_u hsc1 hr1_bw hr1_a S hH E hEsub hEinc⟩)
    (fun C hH E hEsub hEinc => ⟨hsh1_pt Dsh0 ⟨rfl, rfl⟩ C hH E hEsub hEinc, hsh1_pt Dsh1 ⟨rfl, rfl⟩ C hH E hEsub hEinc⟩)
    (fun _ _ => ⟨Nat.cast_nonneg _, Nat.cast_nonneg _⟩) (fun _ _ => ⟨Nat.cast_nonneg _, Nat.cast_nonneg _⟩)
    (fun T2s T1s hHT2 hHT1 => by
      have h := sum_branch2_dim1_joint Dsh0 (g4 := g4) W.notFlag3
        (hsz0_R0 (Nat.zero_le _) hf0_mem) (hsz0_R0 (by omega) hf1_mem) (hsz0_R0 (by omega) hf2_mem)
        (hsz0_R0 (by omega) hf30_mem) (hDsh_g4 Dsh0 c.bd0 c.bw0 hbd0_ge hbw0_ge hbw0_le ⟨rfl, rfl⟩) T2s T1s
        (fun S hST W hWm => by
          obtain ⟨⟨htr, _, _, _⟩, γ, hγs, hSM⟩ := hHT2 S hST; obtain ⟨_, _, hSp, hdS, _, _, hI3S⟩ := hT2_info S htr.1
          obtain ⟨hWb, hnfl⟩ := Finset.mem_filter.mp hWm
          have hw := hW_dim2 (Finset.mem_filter.mp (Finset.mem_filter.mp hγs).1).1 hSp hdS hSM hI3S
            (htr.2.1 _ (R₀.rises (by omega) hf30_mem)) (htr.2.2 _ (R₁.rises (Nat.zero_le _) hf31_mem)) W hWb
          exact ⟨hw.1, (hw.2.2 hnfl).1, (hw.2.2 hnfl).2⟩)
        (fun C hCT W hWm => by
          obtain ⟨⟨htr1, _, _⟩, γ, hγs, hCM⟩ := hHT1 C hCT; obtain ⟨_, _, hCp, hdC, _, _, hI3C⟩ := hT1_info C htr1.1
          obtain ⟨hWb, hnfl⟩ := Finset.mem_filter.mp hWm
          have hw := hS_dim1 (Finset.mem_filter.mp (Finset.mem_filter.mp hγs).1).1 hCp hdC hCM hI3C
            (htr1.2.1 _ (R₀.rises (by omega) hf30_mem)) (htr1.2.2 _ (R₁.rises (Nat.zero_le _) hf31_mem))
            (htr1.2.1 _ (R₀.rises (by omega) hf40_mem)) (htr1.2.2 _ (R₁.rises (by omega) hf41_mem)) W hWb
          refine ⟨hw.1, hw.2.1.2 hnfl, fun S hSb => ?_⟩
          have hs' := hw.2.2 S (by dsimp [Suite6Base.notFlag3] at hnfl; simpa [g3, Suite6Base.g3, hnfl] using hSb)
          refine ⟨fun hST2 => hs'.1 (hHT2 S hST2).1.1, ?_⟩
          dsimp [g4, Suite6Base.g4]; split_ifs with hfl4; exact ⟨(hs'.2.1 hfl4).2.1, (hs'.2.1 hfl4).2.2⟩; exact hs'.2.2 hfl4)
      rwa [area6_frame6] at h)
    (fun T2s T1s hHT2 hHT1 => by
      have h := sum_branch2_dim1_joint Dsh1 (g4 := g4) flag3
        (hsz0_R0 (Nat.zero_le _) hf0_mem) (hsz0_R0 (by omega) hf1_mem) (hsz0_R0 (by omega) hf2_mem)
        (hsz1_R1 (Nat.zero_le _) hf31_mem) (hDsh_g4 Dsh1 c.bd1 c.bw1 hbd1_ge hbw1_ge hbw1_le ⟨rfl, rfl⟩) T2s T1s
        (fun S hST W hWm => by
          obtain ⟨⟨htr, _, _, _⟩, γ, hγs, hSM⟩ := hHT2 S hST; obtain ⟨_, _, hSp, hdS, _, _, hI3S⟩ := hT2_info S htr.1
          obtain ⟨hWb, hfl⟩ := Finset.mem_filter.mp hWm
          have hw := hW_dim2 (Finset.mem_filter.mp (Finset.mem_filter.mp hγs).1).1 hSp hdS hSM hI3S
            (htr.2.1 _ (R₀.rises (by omega) hf30_mem)) (htr.2.2 _ (R₁.rises (Nat.zero_le _) hf31_mem)) W hWb
          exact ⟨hw.1, (hw.2.1 hfl).2.1, (hw.2.1 hfl).2.2⟩)
        (fun C hCT W hWm => by
          obtain ⟨⟨htr1, _, _⟩, γ, hγs, hCM⟩ := hHT1 C hCT; obtain ⟨_, _, hCp, hdC, _, _, hI3C⟩ := hT1_info C htr1.1
          obtain ⟨hWb, hfl⟩ := Finset.mem_filter.mp hWm
          have hw := hS_dim1 (Finset.mem_filter.mp (Finset.mem_filter.mp hγs).1).1 hCp hdC hCM hI3C
            (htr1.2.1 _ (R₀.rises (by omega) hf30_mem)) (htr1.2.2 _ (R₁.rises (Nat.zero_le _) hf31_mem))
            (htr1.2.1 _ (R₀.rises (by omega) hf40_mem)) (htr1.2.2 _ (R₁.rises (by omega) hf41_mem)) W hWb
          refine ⟨hw.1, (hw.2.1.1 hfl).2, fun S hSb => ?_⟩
          have hs' := hw.2.2 S (by simpa [g3, Suite6Base.g3, flag3, hfl] using hSb)
          refine ⟨fun hST2 => hs'.1 (hHT2 S hST2).1.1, ?_⟩
          dsimp [g4, Suite6Base.g4]; split_ifs with hfl4; exact ⟨(hs'.2.1 hfl4).2.1, (hs'.2.1 hfl4).2.2⟩; exact hs'.2.2 hfl4)
      rwa [area6_frame6] at h)

theorem count {u del} (M : P1.ModelAt H7065 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7065 M Γ) {Δ : Finset K} (hΔ : Δ ⊆ Γ)
    {D2 w2 A2 B2 e q0 m2 lo hi : ℕ} {c : Suite6Cfg}
    (hoh_lo : lo ≤ M.overhead.toNat) (hoh_hi : M.overhead.toNat ≤ hi)
    (hs : Sound6 D2 w2 A2 B2 e q0 m2 lo hi c)
    {R₀ R₁ : Ramp6}
    (hD0 : Deep6Q R₀ e q0 c.m3) (hS0 : Strong6Q R₀ e c.m3)
    (hsz0 : ∀ f ∈ R₀.floor c.m3, Size6 f (box5 c.d3 c.w3, c.a3) c.b3)
    (hD1 : Deep6Q R₁ e q0 m2) (hS1 : Strong6Q R₁ e m2)
    (hsz1 : ∀ f ∈ R₁.floor m2, Size6 f (box5 D2 w2, A2) B2)
    (hBase0 : ∀ γ ∈ Δ, baseOf6 (R₀.floor c.m3 : Set Poly6) (mark6 M F γ))
    (hBase1 : ∀ γ ∈ Δ, baseOf6 (R₁.floor m2 : Set Poly6) (mark6 M F γ))
    (hOpen5 : ∀ γ ∈ Δ, OpenAt6 R₀ 5 c.i1 (mark6 M F γ))
    (hOpen4 : ∀ γ ∈ Δ, OpenAt6 R₀ 4 c.i2 (mark6 M F γ))
    (hOpen3 : ∀ γ ∈ Δ, ∀ W : Ideal Poly6, W.IsPrime → W ≤ mark6 M F γ → d6 W = 3 →
      baseOf6 (R₀.floor c.k3 : Set Poly6) W → ¬ baseOf6 (R₁.floor 0 : Set Poly6) W) :
    (Δ.card : ℚ) ≤ (c.totalNat D2 w2 A2 B2 e q0 m2 hi : ℚ) := by
  obtain ⟨W, Kc⟩ := mkSuite6Cuts M F hΔ hoh_lo hoh_hi hs hD0 hS0 hsz0 hD1 hS1 hsz1 hBase0 hBase1 hOpen5 hOpen4 hOpen3
  have Kw2 := mkSuite6Weights2 W Kc hOpen5 hOpen4 hOpen3
  have Kw1 := mkSuite6Weights1 W Kc
  have hbound_0 := bound_dim0 W Kc
  have hbound_th := bound_thin W Kc Kw1
  have hΔ2_cov := bound_dim2_cov W Kc Kw2
  have hbound_one := bound_dim2_one W Kc Kw2
  have hbound_fl := bound_dim2_fl W Kc Kw2
  have hbound_cl := bound_dim2_cl W Kc Kw2
  have hbound_sh := bound_sheet W Kc Kw2 Kw1
  have hcoords := Kc.hcoords
  let Δ_2 := W.Δ_2; let Δ_deep := W.Δ_deep; let Δ_1 := W.Δ_1; let Δ_0 := W.Δ_0
  let Δ_1_sh := W.Δ_1_sh; let Δ_1_th := W.Δ_1_th
  let Δ_2_one := W.Δ_2_one; let Δ_2_sh := W.Δ_2_sh; let Δ_2_fl := W.Δ_2_fl; let Δ_2_cl := W.Δ_2_cl
  obtain ⟨_, _, _, _, _, ⟨_, _, _, _, hw4aw0, hw4aw1, hw4pl0, hw4pl1, _, _, hw5pl0, hw5pl1, hw6mk0, hw6mk1⟩,
    _, _, ⟨heta0_pos, _, heta1_pos, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _⟩ := hs
  have hpart : (Δ.card : ℚ) ≤ ((Δ_2_sh.card : ℚ) + (Δ_1_sh.card : ℚ)) + (Δ_2_cl.card : ℚ) +
      (Δ_2_fl.card : ℚ) + (Δ_2_one.card : ℚ) + (Δ_1_th.card : ℚ) + (Δ_0.card : ℚ) := by
    have h1 : Δ.card = Δ_2.card + Δ_deep.card := (Finset.card_filter_add_card_filter_not _).symm
    have h2 : Δ_deep.card = Δ_1.card + Δ_0.card := (Finset.card_filter_add_card_filter_not _).symm
    have h3 : Δ_1.card = Δ_1_sh.card + Δ_1_th.card := (Finset.card_filter_add_card_filter_not _).symm
    have h4 : Δ_2.card ≤ Δ_2_one.card + Δ_2_sh.card + Δ_2_fl.card + Δ_2_cl.card :=
      (Finset.card_le_card hΔ2_cov).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
    have hnat : Δ.card ≤ (Δ_2_sh.card + Δ_1_sh.card) + Δ_2_cl.card + Δ_2_fl.card + Δ_2_one.card + Δ_1_th.card + Δ_0.card := by omega
    exact_mod_cast hnat
  have hceil1 : ∀ (s : Fin 6 → Slab6) (hc) (w : ℕ), 0 < w →
      ((i6ZTuple s : ℚ) / 36) / (w : ℚ) ≤ (ceilDiv (i6ZTuple s).toNat (36 * w) : ℚ) := fun s hc w hw => by
    rw [div_div, ← cast_toNat_i6ZTuple s hc, ← Nat.cast_ofNat (n := 36), ← Nat.cast_mul]
    exact div_le_ceilDiv_cast (by positivity)
  have hceil_mul : ∀ (s : Fin 6 → Slab6) (hc) (C w : ℕ), 0 < w →
      (C : ℚ) * ((i6ZTuple s : ℚ) / 36) / (w : ℚ) ≤ (ceilDiv (C * (i6ZTuple s).toNat) (36 * w) : ℚ) := fun s hc C w hw => by
    rw [← cast_toNat_i6ZTuple s hc, mul_div_assoc', div_div, ← Nat.cast_mul, ← Nat.cast_ofNat (n := 36), ← Nat.cast_mul]
    exact div_le_ceilDiv_cast (by positivity)
  have hceil_cl : ∀ (s : Fin 6 → Slab6) (hc) (C w : ℕ), 0 < w →
      ((C : ℚ) / 10000) * ((i6ZTuple s : ℚ) / 36) / (w : ℚ) ≤
        (ceilDiv (C * (i6ZTuple s).toNat) (36 * 10000 * w) : ℚ) := fun s hc C w hw => by
    rw [← cast_toNat_i6ZTuple s hc,
      show ((C : ℚ) / 10000) * (((i6ZTuple s).toNat : ℚ) / 36) / (w : ℚ) =
        ((C * (i6ZTuple s).toNat : ℕ) : ℚ) / ((36 * 10000 * w : ℕ) : ℚ) by push_cast; ring]
    exact div_le_ceilDiv_cast (by positivity)
  unfold Suite6Cfg.totalNat
  push_cast
  refine hpart.trans ?_
  have hsh' := hbound_sh.trans (add_le_add (hceil1 _ (hcoords _ _ _) _ heta0_pos) (hceil1 _ (hcoords _ _ _) _ heta1_pos))
  have hcl' := hbound_cl.trans (add_le_add (hceil_cl _ (hcoords _ _ _) _ _ hw4aw0) (hceil_cl _ (hcoords _ _ _) _ _ hw4aw1))
  have hfl' := hbound_fl.trans (add_le_add (hceil_mul _ (hcoords _ _ _) _ _ hw4aw0) (hceil_mul _ (hcoords _ _ _) _ _ hw4aw1))
  have hone' := hbound_one.trans (add_le_add (hceil1 _ (hcoords _ _ _) _ hw4pl0) (hceil1 _ (hcoords _ _ _) _ hw4pl1))
  have hth' := hbound_th.trans (add_le_add (hceil1 _ (hcoords _ _ _) _ hw5pl0) (hceil1 _ (hcoords _ _ _) _ hw5pl1))
  have hmk' := hbound_0.trans (add_le_add (hceil1 _ (hcoords _ _ _) _ hw6mk0) (hceil1 _ (hcoords _ _ _) _ hw6mk1))
  dsimp only [Δ_2_sh, Δ_1_sh, Δ_2_cl, Δ_2_fl, Δ_2_one, Δ_1_th, Δ_0, Suite6Cfg.sSh_0, Suite6Cfg.sSh_1, Suite6Cfg.sCl_0, Suite6Cfg.sCl_1, Suite6Cfg.sFl_0, Suite6Cfg.sFl_1, Suite6Cfg.sOne_0, Suite6Cfg.sOne_1, Suite6Cfg.sTh_0, Suite6Cfg.sTh_1, Suite6Cfg.sMk_0, Suite6Cfg.sMk_1] at hpart hsh' hcl' hfl' hone' hth' hmk' ⊢
  norm_num only at hcl' ⊢
  linarith

end Suite6CountSec

end SuiteTower6

/-! ### Section 4: Reusable `Suite_3 + SubT` Wrappers & Certified 36-Band Range-2 `70.65` Closure -/

section Suite6ExportsSec

/-- **`dim 5` Opening Helper (`openAt6_dim5_of_noPow`):**
For any `Q_mov ∈ R₀.floor 0` (`NoStaticFactor6 Q_mov`, `A0, A1 < p7000`, `0 < q0`, `i1 / q0 + 1 ≤ p7000`),
if no prime generator `q : Jets6` divides `pack6 BaseField Q_mov` to power `i1 / q0 + 1`, then
`OpenAt6 R₀ 5 i1 P` holds for every `P : Ideal Poly6`. -/
theorem openAt6_dim5_of_noPow {R₀ : Ramp6} {e q0 m i1 : ℕ} {C : Cap5} {A0 A1 : ℕ} {Q_mov : Poly6}
    (hQ0 : Q_mov ≠ 0) (hnsf : NoStaticFactor6 Q_mov) (hsz : Size6 Q_mov (C, A0) A1)
    (hA0 : A0 < p7000) (hA1 : A1 < p7000) (hi1_le : i1 ≤ m) (hi1_lt : i1 / q0 + 1 ≤ p7000) (hq0 : 0 < q0)
    (hQ_mem : Q_mov ∈ R₀.floor 0) (hh : Deep6Q R₀ e q0 m)
    (hnoPow : ∀ q : Jets6, (Ideal.span {q}).IsPrime → ¬ q ^ (i1 / q0 + 1) ∣ pack6 BaseField Q_mov)
    (P : Ideal Poly6) : OpenAt6 R₀ 5 i1 P := fun H hH _ hb => by
  by_contra hge
  have hlt6 : d6 H < 6 := by
    have hne : H ≠ ⊥ := fun h0 => R₀.nonempty (h0 ▸ baseOf6_mono (R₀.rises (Nat.zero_le i1)) hb)
    have := strict_dim6 Ideal.isPrime_bot hH (bot_lt_iff_ne_bot.mpr hne)
    rw [ambient_dim6] at this; omega
  have hd5 : d6 H = 5 := by omega
  obtain ⟨_, q, hq, hdvd⟩ := dim5_awake_pow_bound6 hH hd5 hQ0 hnsf hsz hA0 hA1 hi1_le hi1_lt hq0 hQ_mem hh hb
  have hqp : (Ideal.span {q}).IsPrime := by rw [← hq]; exact liftIdeal6_isPrime hH
  exact hnoPow q hqp hdvd

/-- **Reusable General-`(e, q0)` Two-Ramp Counting Theorem (`suite3_subT_count_7065`):**
Direct export of `SuiteTower6.count` for arbitrary `(D2, w2, A2, B2, e, q0, m2, lo, hi, c)` (`0 < q0 ≤ e`). -/
theorem suite3_subT_count_7065 {u del} (M : P1.ModelAt H7065 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7065 M Γ) {Δ : Finset K} (hΔ : Δ ⊆ Γ)
    {D2 w2 A2 B2 e q0 m2 lo hi : ℕ} {c : Suite6Cfg}
    (hoh_lo : lo ≤ M.overhead.toNat) (hoh_hi : M.overhead.toNat ≤ hi)
    (hs : Sound6 D2 w2 A2 B2 e q0 m2 lo hi c)
    {R₀ R₁ : Ramp6}
    (hD0 : Deep6Q R₀ e q0 c.m3) (hS0 : Strong6Q R₀ e c.m3)
    (hsz0 : ∀ f ∈ R₀.floor c.m3, Size6 f (box5 c.d3 c.w3, c.a3) c.b3)
    (hD1 : Deep6Q R₁ e q0 m2) (hS1 : Strong6Q R₁ e m2)
    (hsz1 : ∀ f ∈ R₁.floor m2, Size6 f (box5 D2 w2, A2) B2)
    (hBase0 : ∀ γ ∈ Δ, baseOf6 (R₀.floor c.m3 : Set Poly6) (mark6 M F γ))
    (hBase1 : ∀ γ ∈ Δ, baseOf6 (R₁.floor m2 : Set Poly6) (mark6 M F γ))
    (hOpen5 : ∀ γ ∈ Δ, OpenAt6 R₀ 5 c.i1 (mark6 M F γ))
    (hOpen4 : ∀ γ ∈ Δ, OpenAt6 R₀ 4 c.i2 (mark6 M F γ))
    (hOpen3 : ∀ γ ∈ Δ, ∀ W : Ideal Poly6, W.IsPrime → W ≤ mark6 M F γ → d6 W = 3 →
      baseOf6 (R₀.floor c.k3 : Set Poly6) W → ¬ baseOf6 (R₁.floor 0 : Set Poly6) W) :
    (Δ.card : ℚ) ≤ (c.totalNat D2 w2 A2 B2 e q0 m2 hi : ℚ) :=
  count M F hΔ hoh_lo hoh_hi hs hD0 hS0 hsz0 hD1 hS1 hsz1 hBase0 hBase1 hOpen5 hOpen4 hOpen3

/-- **Reusable `dense6Q` Wrapper (`suite3_subT_dense6Q_7065`):**
Builds both `weightedRamp6Q` ramps directly from nonzero `Q₀ ∈ dense6Q ... c.m3` and
`Q₁ ∈ dense6Q ... m2` at arbitrary `(D2, w2, A2, B2, e, q0, m2, lo, hi, c)` (`0 < q0 ≤ e`). -/
theorem suite3_subT_dense6Q_7065 {u del} (M : P1.ModelAt H7065 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7065 M Γ) {Δ : Finset K} (hΔ : Δ ⊆ Γ)
    {D2 w2 A2 B2 e q0 m2 lo hi : ℕ} {c : Suite6Cfg}
    (hoh_lo : lo ≤ M.overhead.toNat) (hoh_hi : M.overhead.toNat ≤ hi)
    (hs : Sound6 D2 w2 A2 B2 e q0 m2 lo hi c)
    {Q₀ Q₁ : Poly6} (hQ0 : Q₀ ≠ 0) (hQ0d : Q₀ ∈ dense6Q M F Δ (box5 c.d3 c.w3, c.a3) c.b3 e q0 c.m3)
    (hQ1 : Q₁ ≠ 0) (hQ1d : Q₁ ∈ dense6Q M F Δ (box5 D2 w2, A2) B2 e q0 m2)
    (hOpen5 : ∀ γ ∈ Δ, ∀ H : Ideal Poly6, H.IsPrime → H ≤ mark6 M F γ →
      baseOf6 (dense6Q M F Δ (box5 c.d3 c.w3, c.a3) c.b3 e q0 (c.m3 - c.i1)) H → d6 H < 5)
    (hOpen4 : ∀ γ ∈ Δ, ∀ V : Ideal Poly6, V.IsPrime → V ≤ mark6 M F γ →
      baseOf6 (dense6Q M F Δ (box5 c.d3 c.w3, c.a3) c.b3 e q0 (c.m3 - c.i2)) V → d6 V < 4)
    (hOpen3 : ∀ γ ∈ Δ, ∀ W : Ideal Poly6, W.IsPrime → W ≤ mark6 M F γ → d6 W = 3 →
      baseOf6 (dense6Q M F Δ (box5 c.d3 c.w3, c.a3) c.b3 e q0 (c.m3 - c.k3)) W →
      ¬ baseOf6 (dense6Q M F Δ (box5 D2 w2, A2) B2 e q0 m2) W) :
    (Δ.card : ℚ) ≤ (c.totalNat D2 w2 A2 B2 e q0 m2 hi : ℚ) := by
  have hx0 : ¬ baseOf6 (dense6Q M F Δ (box5 c.d3 c.w3, c.a3) c.b3 e q0 c.m3) ⊥ :=
    fun hb => hQ0 (Ideal.mem_bot.mp (hb Q₀ hQ0d))
  have hx1 : ¬ baseOf6 (dense6Q M F Δ (box5 D2 w2, A2) B2 e q0 m2) ⊥ :=
    fun hb => hQ1 (Ideal.mem_bot.mp (hb Q₁ hQ1d))
  let R₀ := weightedRamp6Q M F Δ (box5 c.d3 c.w3, c.a3) c.b3 e q0 c.m3 hx0
  let R₁ := weightedRamp6Q M F Δ (box5 D2 w2, A2) B2 e q0 m2 hx1
  refine suite3_subT_count_7065 M F hΔ hoh_lo hoh_hi hs
    (weightedRamp6Q_deep hx0) (weightedRamp6Q_strong hs.1.2.2.2.2.2 hx0) (fun _ hf => hf.1)
    (weightedRamp6Q_deep hx1) (weightedRamp6Q_strong hs.1.2.2.2.2.2 hx1) (fun _ hf => hf.1)
    (fun γ hγ f hf => mem_pack6.mp (hf.2 γ hγ [] (by simp [wordWt6Q])))
    (fun γ hγ f hf => mem_pack6.mp (hf.2 γ hγ [] (by simp [wordWt6Q])))
    (fun γ hγ H hH hHM hb => hOpen5 γ hγ H hH hHM hb)
    (fun γ hγ V hV hVM hb => hOpen4 γ hγ V hV hVM hb)
    (fun γ hγ W hW hWM hdW hb0 hb1 => hOpen3 γ hγ W hW hWM hdW hb0 (by simpa [R₁, weightedRamp6Q, denseSub6Q] using hb1))

/-- **Reusable `O2BandCert` + `SubT` Wrapper (`suite3_subT_of_cert_7065`):**
Automatically wires `QuadSubT7065.subT_escape6` + `dense6Q_mono_q0` (`1 ≤ q0 ≤ cert.e`) to discharge
Blocker-`B2` `d6 = 3` primes on ANY certified `O2BandCert` and ANY `Sound6` configuration `c`. -/
theorem suite3_subT_of_cert_7065 {u del} (M : P1.ModelAt H7065 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7065 M Γ) {Δ : Finset K} (hΔ : Δ ⊆ Γ)
    {cert : O2BandCert} {q0 lo hi : ℕ} {c : Suite6Cfg}
    (hoh_lo : lo ≤ M.overhead.toNat) (hoh_hi : M.overhead.toNat ≤ hi)
    (hval : cert.valid T7065 lo hi)
    (hs : Sound6 cert.D cert.w cert.A cert.B cert.e q0 cert.m lo hi c)
    {Q₀ : Poly6} (hQ0 : Q₀ ≠ 0)
    (hQ0d : Q₀ ∈ dense6Q M F Δ (box5 c.d3 c.w3, c.a3) c.b3 cert.e q0 c.m3)
    (hOpen5 : ∀ γ ∈ Δ, ∀ H : Ideal Poly6, H.IsPrime → H ≤ mark6 M F γ →
      baseOf6 (dense6Q M F Δ (box5 c.d3 c.w3, c.a3) c.b3 cert.e q0 (c.m3 - c.i1)) H → d6 H < 5)
    (hOpen4 : ∀ γ ∈ Δ, ∀ V : Ideal Poly6, V.IsPrime → V ≤ mark6 M F γ →
      baseOf6 (dense6Q M F Δ (box5 c.d3 c.w3, c.a3) c.b3 cert.e q0 (c.m3 - c.i2)) V → d6 V < 4)
    (hB2 : ∀ γ ∈ Δ, ∀ W : Ideal Poly6, W.IsPrime → W ≤ mark6 M F γ → d6 W = 3 →
      baseOf6 (dense6Q M F Δ (box5 c.d3 c.w3, c.a3) c.b3 cert.e q0 (c.m3 - c.k3)) W →
      (¬ baseOf6 (dense6Q M F Δ (box5 cert.D cert.w, cert.A) cert.B cert.e q0 cert.m) W) ∨
      ((∃ x y, Axes (liftIdeal (W.comap embPoly56.toRingHom)) x y) ∧
        d5 (W.comap embPoly56.toRingHom) = 3 ∧
        movingAt (liftIdeal (W.comap embPoly56.toRingHom)) 2 ∧
        FreeYZV6 (liftIdeal6 W))) :
    (Δ.card : ℚ) ≤ (c.totalNat cert.D cert.w cert.A cert.B cert.e q0 cert.m hi : ℚ) := by
  have hQ1_ex : ∃ Q₁ : Poly6, Q₁ ≠ 0 ∧ Q₁ ∈ dense6Q M F Δ (box5 cert.D cert.w, cert.A) cert.B cert.e q0 cert.m := by
    have hq1_le : 1 ≤ q0 := hs.1.2.2.2.2.1
    obtain ⟨f, hf0, hf_dense, _⟩ := (cert.tuned hval M F hoh_lo hoh_hi).sample
    have hf6 := embPoly56_mem_dense6 hf_dense
    have hf6Δ : embPoly56 f ∈ dense6 M F Δ ((cert.D, cert.w, cert.w / 2, 0), cert.A) cert.B cert.e cert.m :=
      ⟨hf6.1, fun γ hγ w hw => hf6.2 γ (hΔ hγ) w hw⟩
    have hcap : leClass5 ((cert.D, cert.w, cert.w / 2, 0), cert.A) (box5 cert.D cert.w, cert.A) :=
      ⟨⟨le_rfl, le_rfl, le_rfl, Nat.zero_le _⟩, le_rfl⟩
    have hf6' : embPoly56 f ∈ dense6Q M F Δ (box5 cert.D cert.w, cert.A) cert.B cert.e q0 cert.m := by
      have h1 : embPoly56 f ∈ dense6Q M F Δ ((cert.D, cert.w, cert.w / 2, 0), cert.A) cert.B cert.e 1 cert.m := by
        simpa [dense6Q_one] using hf6Δ
      exact dense6Q_mono_q0 hq1_le (dense6Q_mono_cap hcap le_rfl h1)
    exact ⟨embPoly56 f, fun h0 => hf0 (embPoly56_injective (by simpa using h0)), hf6'⟩
  obtain ⟨Q₁, hQ1, hQ1d⟩ := hQ1_ex
  refine suite3_subT_dense6Q_7065 M F hΔ hoh_lo hoh_hi hs hQ0 hQ0d hQ1 hQ1d hOpen5 hOpen4
    fun γ hγ W hW hWM hdW hb0 => ?_
  rcases hB2 γ hγ W hW hWM hdW hb0 with hnot | ⟨⟨x, y, ha⟩, h3, ht, hfree⟩
  · exact hnot
  · intro hb1
    obtain ⟨f₂, hf2_d, hf2_not, _⟩ := subT_escape6 hval M F hoh_lo hoh_hi hW ha h3 ht hfree
    have hf2Δ : f₂ ∈ dense6 M F Δ ((cert.D, cert.w, cert.w / 2, 0), cert.A) cert.B cert.e cert.m :=
      ⟨hf2_d.1, fun γ' hγ' w hw => hf2_d.2 γ' (hΔ hγ') w hw⟩
    have hcap : leClass5 ((cert.D, cert.w, cert.w / 2, 0), cert.A) (box5 cert.D cert.w, cert.A) :=
      ⟨⟨le_rfl, le_rfl, le_rfl, Nat.zero_le _⟩, le_rfl⟩
    have hf2_q : f₂ ∈ dense6Q M F Δ (box5 cert.D cert.w, cert.A) cert.B cert.e q0 cert.m := by
      have h1 : f₂ ∈ dense6Q M F Δ ((cert.D, cert.w, cert.w / 2, 0), cert.A) cert.B cert.e 1 cert.m := by
        simpa [dense6Q_one] using hf2Δ
      exact dense6Q_mono_q0 hs.1.2.2.2.2.1 (dense6Q_mono_cap hcap le_rfl h1)
    exact hf2_not (hb1 f₂ hf2_q)

end Suite6ExportsSec

end

/-! ### Section 5: Computable Kernel Checker & Certified 36-Band Range-2 `70.65` Table -/

section Suite6Table7065

open K1 (K)
open Koala7000.IsolatedJet22J (p7000)
open Koala7000.StaticDiff (b7000)
open Koala7044.Five (d5)
open Koala7054.Rect (Axes movingAt liftIdeal)
open Koala7065.QuadJetBase (T7065 H7065 Poly6 b7065 Cap5 leCap5 scaleCap5)
open Koala7065.IsolatedJet33J (lamMode1_5)
open Koala7065.QuadSlim (box5)
open Koala7065.QuadBookSpring (twice card4BJDiff11 cardYW)
open Koala7065.QuadColumns (dense6 liftIdeal6 mark6)
open Koala7065.QuadO2Tuned (O2BandCert)
open Koala7065.QuadSubT (FreeYZV6 embPoly56)
open Koala7065.QuadPoolField (baseOf6 d6)
open Koala7065.QuadPoolTower (dense6Q_one)

/-- Certified Range-2 band entry pairing `[lo, hi]` with an `O2BandCert` and `Suite6Cfg`. -/
structure Suite6BandEntry where
  lo : ℕ
  hi : ℕ
  cert : O2BandCert
  cfg : Suite6Cfg
deriving DecidableEq

/-- Computable contiguous-cover check for `Suite6BandEntry`. -/
def suite6CoversFrom : ℕ → ℕ → List Suite6BandEntry → Bool
  | _, _, [] => false
  | cur, hi, [b] => decide (b.lo ≤ cur ∧ cur ≤ b.hi ∧ hi ≤ b.hi)
  | cur, hi, b :: rest =>
      decide (b.lo ≤ cur ∧ cur ≤ b.hi) && suite6CoversFrom (b.hi + 1) hi rest

lemma mem_of_suite6CoversFrom {cur hi h : ℕ} {L : List Suite6BandEntry}
    (hc : suite6CoversFrom cur hi L = true) (hl : cur ≤ h) (hr : h ≤ hi) :
    ∃ b ∈ L, b.lo ≤ h ∧ h ≤ b.hi := by
  induction L generalizing cur with
  | nil => simp [suite6CoversFrom] at hc
  | cons b rest ih =>
    cases rest with
    | nil =>
      simp only [suite6CoversFrom, decide_eq_true_eq] at hc
      exact ⟨b, List.mem_cons_self .., by omega, by omega⟩
    | cons b2 rest2 =>
      simp only [suite6CoversFrom, Bool.and_eq_true, decide_eq_true_eq] at hc
      by_cases hle : h ≤ b.hi
      · exact ⟨b, List.mem_cons_self .., by omega, hle⟩
      · obtain ⟨b', hmem, hlo', hhi'⟩ := ih hc.2 (by omega)
        exact ⟨b', List.mem_cons_of_mem _ hmem, hlo', hhi'⟩

/-- Computable (classical-free) Boolean checker for `Iso6OK`. -/
def iso6OKBool (D_in w_in marks hi : ℕ) (z : Iso6) : Bool :=
  decide (z.n < p7000) && decide (z.W ≤ z.D) && decide (1 ≤ z.D) &&
  decide (1000 * lamMode1_5 T7065 (b7065 + hi) z.cap < 129 * p7000) &&
  decide (3 ≤ z.j_step) && decide (D_in ≤ z.b_deg * z.j_step) && decide (w_in / 2 + 1 ≤ z.b_deg) &&
  decide (0 < z.k_bs) && decide (z.k_bs ≤ z.j_step * z.d_bs) &&
  decide (2 * z.n < (z.d_bs + 1) * (z.j_step * z.d_bs + 2)) &&
  decide (2 * z.n < twice z.j_step z.d_bs (z.k_bs + 1)) &&
  decide (2 * z.b_deg * z.k_bs < (marks + 1) * twice z.j_step z.d_bs z.k_bs) &&
  decide (z.d_bs < p7000) && decide (z.J0 ≤ z.B0) && decide (1 ≤ z.B1) && decide (1 ≤ z.J1) &&
  decide (z.J1 ≤ z.B1) && decide (z.J2 ≤ z.B2) &&
  decide (max z.B0 (max z.B2 (z.j_step * z.d_bs)) < p7000) &&
  decide (max z.B0 (max z.B2 (z.j_step * z.d_bs)) + 2 ≤ z.D) &&
  decide (z.n < card4BJNat z.B0 z.J0) && decide (z.n < card4BJDiff11 z.B1 z.J1) &&
  decide (z.n < cardYW z.B2 z.J2) &&
  decide (z.B0 + z.B1 + z.B2 + z.d_bs * z.j_step ≤ z.D + 4) &&
  decide (z.J0 + z.J1 + z.J2 + z.d_bs * 3 ≤ z.W + 6)

lemma iso6OK_of_bool {D_in w_in marks hi : ℕ} {z : Iso6}
    (h : iso6OKBool D_in w_in marks hi z = true) : Iso6OK D_in w_in marks hi z := by
  simp only [iso6OKBool, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1,a2⟩,a3⟩,a4⟩,a5⟩,a6⟩,a7⟩,a8⟩,a9⟩,a10⟩,a11⟩,a12⟩,a13⟩,a14⟩,a15⟩,a16⟩,a17⟩,a18⟩,a19⟩,a20⟩,a21⟩,a22⟩,a23⟩,a24⟩,a25⟩ := h
  exact ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24,a25⟩

local instance (x y : Cap5) : Decidable (leCap5 x y) := by unfold leCap5; infer_instance

/-- Computable (classical-free) Boolean checker for `Sound6`. -/
def sound6Bool (D2 w2 A2 B2 e q0 m2 lo hi : ℕ) (c : Suite6Cfg) : Bool :=
  decide (201 ≤ lo ∧ lo ≤ hi ∧ hi ≤ 3849 ∧ 0 < e ∧ 0 < q0 ∧ q0 ≤ e) &&
  decide (3 ≤ c.d3 ∧ 3 ≤ c.w3 ∧ c.w3 ≤ c.d3 ∧ 1 ≤ c.a3 ∧ 1 ≤ c.b3 ∧ c.a3 < p7000) &&
  decide (3 ≤ D2 ∧ 3 ≤ w2 ∧ w2 ≤ D2 ∧ 1 ≤ A2 ∧ 1 ≤ B2 ∧ A2 < p7000) &&
  decide (c.i1 ≤ c.i2 ∧ c.i2 ≤ c.k3 ∧ c.k3 ≤ c.j_cl ∧ c.j_cl ≤ c.n3 ∧ c.n3 < c.n4 ∧ c.n4 < c.m3 ∧
    c.j1 ≤ c.n1 ∧ c.n1 < c.n1_C ∧ c.n1_C < m2) &&
  decide (0 < c.p3_cl_0 ∧ 0 < c.p3_cl_1 ∧ 0 < c.p3_S_0 ∧ 0 < c.p3_S_1 ∧
    0 < c.p3_C_0 ∧ 0 < c.p3_C_1 ∧ 0 < c.p3_M_0 ∧ 0 < c.p3_M_1 ∧
    c.sum4_cl ≤ 425000 ∧ c.sum4_S ≤ 425000 ∧ c.sum5_C ≤ 425000 ∧ c.sum6_M m2 ≤ 350000) &&
  decide (0 < c.w4_claw_0 e q0 ∧ 0 < c.w4_claw_1 e q0 ∧ 0 < c.w4_ax_0 e q0 ∧ 0 < c.w4_ax_1 e q0 ∧
    0 < c.w4_aw_0 e q0 ∧ 0 < c.w4_aw_1 e q0 ∧ 0 < c.w4_pl_0 e ∧ 0 < c.w4_pl_1 e ∧
    0 < c.w5_ax_0 e q0 ∧ 0 < c.w5_ax_1 e q0 ∧ 0 < c.w5_pl_0 e ∧ 0 < c.w5_pl_1 e ∧
    0 < c.w6_mk_0 e q0 m2 ∧ 0 < c.w6_mk_1 e q0 m2) &&
  decide (i6ZTuple c.sSky4_0 * c.w4_claw_1 e q0 + i6ZTuple (c.sSky4_1 D2 w2 A2 B2) * c.w4_claw_0 e q0 <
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
      36 * c.w4_pl_0 e * c.w4_pl_1 e * p7000) &&
  decide (c.j_cl + e * c.marks0 ≤ c.n3 ∧ c.marks0 < p7000 ∧ 0 < c.s0 ∧
    c.j1 + e * c.marks1 ≤ c.n1 ∧ c.marks1 < p7000 ∧ 0 < c.s1 ∧
    c.s0 * c.d3 ≤ c.D_hs ∧ c.s0 * c.w3 ≤ c.w_hs ∧ c.s1 * D2 ≤ c.D_hs ∧ c.s1 * w2 ≤ c.w_hs ∧
    c.m_hs + 1 ≤ c.s0 * (c.marks0 + 1) ∧ c.m_hs + 1 ≤ c.s1 * (c.marks1 + 1)) &&
  iso6OKBool c.D_hs c.w_hs c.m_hs hi c.iso_s && iso6OKBool c.D_hs c.w_hs c.m_hs hi c.iso_p &&
  decide (i6ZTuple c.sUG_0 * c.w4_ax_1 e q0 + i6ZTuple (c.sUG_1 D2 w2 A2 B2) * c.w4_ax_0 e q0 ≤
      36 * c.w4_ax_0 e q0 * c.w4_ax_1 e q0 * c.iso_s.n ∧
    i6ZTuple c.sUV_0 * c.w4_aw_1 e q0 + i6ZTuple (c.sUV_1 D2 w2 A2 B2) * c.w4_aw_0 e q0 ≤
      36 * c.w4_aw_0 e q0 * c.w4_aw_1 e q0 * c.iso_p.n) &&
  decide (0 < c.eta5_0 ∧ c.eta5_0 ≤ c.w5_ax_0 e q0 ∧ 0 < c.eta5_1 ∧ c.eta5_1 ≤ c.w5_ax_1 e q0 ∧
    max c.d3 D2 ≤ c.bd0 ∧ max c.w3 w2 ≤ c.bw0 ∧ c.bw0 ≤ c.bd0 ∧
    max c.d3 D2 ≤ c.bd1 ∧ max c.w3 w2 ≤ c.bw1 ∧ c.bw1 ≤ c.bd1 ∧
    leCap5 (scaleCap5 (c.iso_s.K hi * c.eta5_0) c.iso_s.cap) (scaleCap5 (10000 * c.w4_ax_0 e q0) (box5 c.bd0 c.bw0)) ∧
    leCap5 (scaleCap5 (c.iso_s.K hi * c.eta5_1) c.iso_s.cap) (scaleCap5 (10000 * c.w4_ax_1 e q0) (box5 c.bd1 c.bw1)) ∧
    3 * ceilDiv c.eta5_0 (c.w4_ax_0 e q0) ≤ c.bw0 ∧ ceilDiv c.eta5_0 (c.w4_ax_0 e q0) ≤ max c.a3 A2 ∧
    3 * ceilDiv c.eta5_1 (c.w4_ax_1 e q0) ≤ c.bw1 ∧ ceilDiv c.eta5_1 (c.w4_ax_1 e q0) ≤ max c.a3 A2) &&
  decide (1 ≤ c.df ∧ 3 * c.df < p7000 ∧
    (24 : ℤ) * (3 * c.df + 1) * (i6ZTuple c.sFl_0 * c.w4_aw_1 e q0 + i6ZTuple (c.sFl_1 D2 w2 A2 B2) * c.w4_aw_0 e q0) <
      ((c.df + 1) * (c.df + 2) * (c.df + 3) * (c.df + 4) : ℕ) * (36 * c.w4_aw_0 e q0 * c.w4_aw_1 e q0) ∧
    1 ≤ c.df_th ∧ 3 * c.df_th < p7000 ∧ 3 * (4 * (b7065 + hi) + 2) * c.df_th ≤ p7000 ∧
    (24 : ℤ) * (3 * c.df_th + 1) * (i6ZTuple (c.sTh_0 D2 w2 A2 B2) * c.w5_pl_1 e + i6ZTuple (c.sTh_1 D2 w2 A2 B2) * c.w5_pl_0 e) <
      ((c.df_th + 1) * (c.df_th + 2) * (c.df_th + 3) * (c.df_th + 4) : ℕ) * (36 * c.w5_pl_0 e * c.w5_pl_1 e * p7000))

lemma sound6_of_bool {D2 w2 A2 B2 e q0 m2 lo hi : ℕ} {c : Suite6Cfg}
    (h : sound6Bool D2 w2 A2 B2 e q0 m2 lo hi c = true) : Sound6 D2 w2 A2 B2 e q0 m2 lo hi c := by
  simp only [sound6Bool, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, his⟩, hip⟩, h8u⟩, h9⟩, h10⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, h9, h10⟩
  exact ⟨h8.1, h8.2.1, h8.2.2.1, h8.2.2.2.1, h8.2.2.2.2.1, h8.2.2.2.2.2.1, h8.2.2.2.2.2.2.1,
    h8.2.2.2.2.2.2.2.1, h8.2.2.2.2.2.2.2.2.1, h8.2.2.2.2.2.2.2.2.2.1, h8.2.2.2.2.2.2.2.2.2.2.1,
    h8.2.2.2.2.2.2.2.2.2.2.2, iso6OK_of_bool his, iso6OK_of_bool hip, h8u.1, h8u.2⟩

/-- Computable per-band checker for `suite6Bands7065`. -/
def suite6BandOK (b : Suite6BandEntry) : Bool :=
  decide (b.cert.valid T7065 b.lo b.hi) &&
  sound6Bool b.cert.D b.cert.w b.cert.A b.cert.B b.cert.e 1 b.cert.m b.lo b.hi b.cfg &&
  decide (b.cfg.totalNat b.cert.D b.cert.w b.cert.A b.cert.B b.cert.e 1 b.cert.m b.hi ≤ 269648 * 10 ^ 12)

/-- Every band in `L` passes `O2BandCert.valid`, `Sound6` (`q0 = 1`), and `totalNat ≤ 269,648 * 10^12`. -/
def suite6BandsValid (L : List Suite6BandEntry) : Prop :=
  ∀ b ∈ L, b.cert.valid T7065 b.lo b.hi ∧
    Sound6 b.cert.D b.cert.w b.cert.A b.cert.B b.cert.e 1 b.cert.m b.lo b.hi b.cfg ∧
    b.cfg.totalNat b.cert.D b.cert.w b.cert.A b.cert.B b.cert.e 1 b.cert.m b.hi ≤ 269648 * 10 ^ 12

/-- Complete 36-band contiguous `70.65` (`A = 178808`) certificate table covering `[201 .. 3849]`,
peak `262,314 T <= 269,648 T` (`+7,334 T` min slack). -/
def suite6Bands7065 : List Suite6BandEntry :=
  [
    ⟨201, 270, ⟨9000, 2834, 6518, 225000, 10800, 1417, 236, 2000, 236, 2000, 44, 708⟩, ⟨18000, 7200, 450000, 9000, 19810, 12, 24, 42, 9838, 19676, 19808, 44, 575, 707, 7, 1524, 10, 341, 1, 28, 9, 251, 223, 12, 13, 224, 2016000, 634816, 2911, 239220440619648, 8543587164987, 36309, 13719, 44219, 16707, 342, 1351, ⟨738, 7, 317409, 109, 6, 36, 6, 42, 12, 108, 18, 945, 357⟩, ⟨32446, 14, 317409, 120, 294, 67, 24, 162, 48, 758, 129, 2663, 555⟩⟩⟩,
    ⟨271, 360, ⟨9000, 2834, 6518, 225000, 10800, 1417, 236, 2000, 236, 2000, 33, 708⟩, ⟨18000, 7200, 450000, 9000, 15209, 12, 24, 42, 7554, 15108, 15207, 44, 608, 707, 1, 167, 4, 99, 7, 150, 5, 107, 228, 17, 18, 229, 2061000, 648986, 4121, 147939020308121, 6903820947712, 26085, 9318, 30128, 10761, 330, 1350, ⟨889, 7, 324494, 79, 11, 43, 6, 50, 12, 114, 21, 756, 270⟩, ⟨29310, 18, 324494, 89, 369, 62, 24, 148, 48, 702, 126, 2510, 459⟩⟩⟩,
    ⟨361, 480, ⟨9000, 2834, 6603, 225000, 12600, 1417, 236, 2000, 236, 2000, 25, 667⟩, ⟨18000, 7200, 450000, 9000, 11875, 12, 24, 42, 5899, 11798, 11873, 44, 591, 666, 5, 651, 8, 159, 4, 71, 4, 71, 235, 21, 11, 118, 1062000, 334412, 2595, 95960160218002, 5406206209464, 21672, 7830, 24267, 8769, 333, 1349, ⟨1126, 7, 167207, 65, 17, 16, 12, 45, 15, 144, 21, 656, 237⟩, ⟨28141, 7, 167207, 95, 436, 60, 24, 142, 48, 690, 123, 1553, 474⟩⟩⟩,
    ⟨481, 630, ⟨9000, 2834, 6603, 288000, 14400, 1417, 236, 2000, 236, 2000, 19, 531⟩, ⟨18000, 7200, 576000, 9000, 9364, 12, 24, 42, 4652, 9305, 9362, 44, 473, 530, 2, 205, 9, 176, 9, 158, 9, 158, 244, 22, 23, 245, 2205000, 694330, 5634, 64382683894617, 3667368069946, 22613, 8019, 25189, 8931, 353, 1348, ⟨1659, 7, 347166, 63, 26, 21, 12, 49, 18, 170, 27, 677, 240⟩, ⟨31521, 7, 347166, 98, 502, 65, 24, 158, 48, 737, 129, 1642, 489⟩⟩⟩,
    ⟨631, 820, ⟨9000, 2880, 6624, 225000, 18000, 1440, 240, 2000, 240, 2000, 15, 455⟩, ⟨18000, 7200, 450000, 13500, 7984, 12, 24, 42, 3968, 7937, 7982, 30, 409, 454, 10, 1267, 7, 135, 2, 35, 7, 122, 264, 25, 26, 265, 2385000, 763200, 6889, 54759896190217, 3129136925155, 20378, 7704, 22458, 8490, 383, 1346, ⟨1950, 6, 397500, 60, 33, 24, 12, 57, 18, 182, 30, 619, 234⟩, ⟨29246, 8, 381601, 88, 522, 62, 24, 147, 48, 716, 123, 1625, 453⟩⟩⟩,
    ⟨821, 960, ⟨9000, 2880, 6624, 225000, 18000, 1440, 240, 2000, 240, 2000, 13, 405⟩, ⟨18000, 7200, 450000, 13500, 7097, 12, 24, 42, 3528, 7056, 7095, 30, 365, 404, 2, 225, 6, 115, 7, 122, 5, 87, 271, 25, 13, 136, 1224000, 391680, 3535, 45610593515375, 2617001267275, 21992, 8034, 24185, 8836, 387, 1344, ⟨2335, 6, 204000, 61, 40, 28, 12, 67, 18, 200, 33, 657, 240⟩, ⟨30348, 7, 195841, 94, 544, 63, 24, 153, 48, 726, 126, 1596, 474⟩⟩⟩,
    ⟨961, 1080, ⟨9000, 2880, 6624, 225000, 18000, 1440, 240, 2000, 240, 2000, 11, 351⟩, ⟨18000, 7200, 450000, 13500, 6346, 12, 24, 42, 3155, 6311, 6344, 22, 317, 350, 5, 677, 4, 79, 1, 18, 1, 18, 286, 26, 27, 287, 2583000, 826560, 7748, 40854603127186, 2269700173732, 21999, 8062, 24138, 8847, 384, 1343, ⟨2686, 6, 430500, 59, 48, 32, 12, 61, 21, 212, 36, 655, 240⟩, ⟨29545, 8, 413281, 88, 535, 62, 24, 149, 48, 723, 123, 1634, 453⟩⟩⟩,
    ⟨1081, 1180, ⟨9000, 2790, 6584, 225000, 22500, 1395, 232, 2000, 232, 2000, 11, 376⟩, ⟨18000, 7200, 450000, 13500, 6128, 12, 24, 42, 3046, 6093, 6126, 22, 342, 375, 3, 392, 3, 53, 5, 81, 6, 97, 277, 29, 15, 139, 1251000, 387810, 4169, 35507089784198, 2191795665691, 22034, 7200, 24029, 7818, 402, 1342, ⟨2751, 7, 193906, 51, 57, 32, 12, 62, 21, 217, 36, 664, 216⟩, ⟨30261, 8, 193906, 87, 616, 63, 24, 152, 48, 724, 126, 1631, 453⟩⟩⟩,
    ⟨1181, 1260, ⟨9000, 2790, 6584, 288000, 23400, 1395, 232, 2000, 232, 2000, 10, 359⟩, ⟨18000, 7200, 576000, 18000, 6046, 12, 24, 42, 3002, 6004, 6044, 22, 318, 358, 4, 515, 10, 187, 4, 67, 10, 167, 300, 29, 30, 301, 2709000, 839790, 9029, 53990379520599, 3223306240035, 29266, 9111, 32673, 10173, 401, 1341, ⟨2537, 7, 419896, 50, 54, 30, 12, 73, 18, 216, 33, 665, 207⟩, ⟨25362, 8, 419896, 80, 543, 55, 24, 144, 45, 653, 117, 1488, 420⟩⟩⟩,
    ⟨1261, 1340, ⟨9000, 2790, 6584, 288000, 23400, 1395, 232, 2000, 232, 2000, 9, 330⟩, ⟨18000, 7200, 576000, 18000, 5711, 12, 24, 42, 2836, 5673, 5709, 22, 293, 329, 9, 1094, 6, 115, 5, 86, 7, 120, 315, 30, 31, 316, 2844000, 881640, 9795, 53166169111220, 3091056343675, 27995, 9216, 31196, 10270, 392, 1340, ⟨2637, 7, 440821, 49, 57, 31, 12, 60, 21, 208, 36, 638, 210⟩, ⟨23728, 9, 440821, 74, 517, 52, 24, 135, 45, 642, 111, 1491, 396⟩⟩⟩,
    ⟨1341, 1410, ⟨9000, 2790, 6584, 288000, 27000, 1395, 232, 2000, 232, 2000, 9, 350⟩, ⟨18000, 7200, 576000, 18000, 5625, 12, 24, 42, 2793, 5587, 5623, 22, 313, 349, 3, 359, 3, 53, 1, 16, 1, 16, 310, 32, 33, 311, 2799000, 867690, 10262, 50024292123069, 3126518257691, 27399, 8613, 30253, 9510, 400, 1340, ⟨2608, 7, 433846, 46, 61, 31, 12, 75, 18, 206, 36, 630, 198⟩, ⟨23471, 9, 433846, 73, 534, 51, 24, 134, 45, 620, 114, 1458, 396⟩⟩⟩,
    ⟨1411, 1480, ⟨9000, 2790, 6584, 225000, 23400, 1395, 232, 2000, 232, 2000, 8, 303⟩, ⟨18000, 7200, 450000, 18000, 5247, 12, 24, 42, 2610, 5221, 5245, 16, 278, 302, 8, 1209, 7, 130, 5, 86, 8, 137, 326, 32, 11, 109, 981000, 304110, 3596, 36397548227086, 2116136524830, 21332, 7200, 23033, 7287, 386, 1339, ⟨2827, 7, 152056, 47, 65, 33, 12, 64, 21, 223, 36, 645, 204⟩, ⟨22613, 9, 152056, 72, 512, 50, 24, 145, 42, 613, 111, 1452, 387⟩⟩⟩,
    ⟨1481, 1550, ⟨9000, 2790, 6584, 288000, 23400, 1395, 232, 2000, 232, 2000, 8, 309⟩, ⟨18000, 7200, 576000, 18000, 5306, 12, 24, 42, 2636, 5272, 5304, 22, 276, 308, 6, 677, 9, 170, 10, 171, 1, 17, 329, 31, 16, 165, 1485000, 460350, 5279, 50251232858318, 2938668588205, 28387, 9111, 31357, 10065, 383, 1338, ⟨2760, 7, 230176, 48, 62, 32, 12, 63, 21, 218, 36, 645, 207⟩, ⟨22077, 8, 230176, 75, 491, 49, 24, 142, 42, 614, 108, 1401, 393⟩⟩⟩,
    ⟨1551, 1620, ⟨9000, 2744, 6558, 288000, 27000, 1372, 228, 2000, 228, 2000, 8, 323⟩, ⟨18000, 7200, 576000, 18000, 5166, 12, 24, 42, 2566, 5132, 5164, 22, 290, 322, 5, 549, 2, 35, 8, 127, 6, 95, 320, 33, 34, 321, 2889000, 880824, 10913, 45134883880968, 2843142291714, 26891, 8763, 29644, 9657, 396, 1338, ⟨2847, 7, 440413, 45, 70, 33, 12, 64, 21, 209, 39, 617, 201⟩, ⟨22776, 10, 440413, 68, 563, 50, 24, 130, 45, 617, 111, 1473, 378⟩⟩⟩,
    ⟨1621, 1690, ⟨9000, 2790, 6584, 288000, 27000, 1395, 232, 2000, 232, 2000, 7, 293⟩, ⟨18000, 7200, 576000, 18000, 4824, 12, 24, 42, 2397, 4794, 4822, 16, 264, 292, 5, 693, 1, 18, 3, 49, 7, 114, 342, 35, 36, 343, 3087000, 956970, 12347, 44966792765341, 2753068944816, 27224, 8652, 30001, 9537, 384, 1337, ⟨2966, 7, 478486, 44, 75, 34, 12, 67, 21, 218, 39, 623, 198⟩, ⟨20756, 9, 478486, 68, 529, 47, 24, 134, 42, 578, 108, 1367, 372⟩⟩⟩,
    ⟨1691, 1768, ⟨9000, 2790, 6584, 288000, 23400, 1395, 232, 2000, 232, 2000, 7, 284⟩, ⟨18000, 7200, 576000, 18000, 4908, 12, 24, 42, 2439, 4878, 4906, 16, 255, 283, 10, 1411, 10, 189, 7, 120, 10, 171, 348, 34, 35, 349, 3141000, 973710, 12214, 48195681243995, 2811414739233, 27223, 8799, 30013, 9699, 372, 1336, ⟨2888, 7, 486856, 45, 71, 34, 12, 65, 21, 212, 39, 622, 201⟩, ⟨20213, 8, 486856, 71, 502, 46, 24, 131, 42, 578, 105, 1319, 378⟩⟩⟩,
    ⟨1769, 1845, ⟨9000, 2744, 6558, 288000, 27000, 1372, 228, 2000, 228, 2000, 7, 300⟩, ⟨18000, 7200, 576000, 18000, 4791, 12, 24, 42, 2380, 4761, 4789, 16, 271, 299, 5, 688, 8, 139, 6, 95, 5, 79, 340, 36, 37, 341, 3069000, 935704, 12616, 43743769806393, 2762764408824, 26641, 8490, 29235, 9315, 383, 1335, ⟨2928, 7, 467853, 43, 76, 34, 12, 66, 21, 215, 39, 612, 195⟩, ⟨20493, 8, 467853, 71, 552, 46, 24, 132, 42, 586, 105, 1328, 378⟩⟩⟩,
    ⟨1846, 1920, ⟨9000, 2744, 6558, 288000, 27000, 1372, 228, 2000, 228, 2000, 7, 307⟩, ⟨18000, 7200, 576000, 18000, 4685, 12, 24, 42, 2327, 4655, 4683, 16, 278, 306, 2, 269, 9, 149, 8, 121, 10, 151, 332, 37, 38, 333, 2997000, 913752, 12653, 39983478437953, 2643535764492, 26964, 8364, 29514, 9156, 388, 1335, ⟨3072, 7, 456877, 42, 83, 35, 12, 69, 21, 225, 39, 619, 192⟩, ⟨21503, 9, 456877, 69, 552, 48, 24, 138, 42, 614, 105, 1417, 372⟩⟩⟩,
    ⟨1921, 2000, ⟨9000, 2744, 6558, 288000, 27000, 1372, 228, 2000, 228, 2000, 6, 268⟩, ⟨18000, 7200, 576000, 18000, 4421, 12, 24, 42, 2197, 4395, 4419, 12, 243, 267, 7, 1161, 7, 125, 8, 131, 7, 114, 366, 38, 39, 367, 3303000, 1007048, 14312, 43356026814814, 2647696294034, 26515, 8229, 28915, 8976, 368, 1334, ⟨3039, 7, 503525, 41, 85, 35, 12, 68, 21, 223, 39, 609, 189⟩, ⟨18229, 8, 503525, 67, 509, 42, 24, 134, 39, 552, 99, 1260, 357⟩⟩⟩,
    ⟨2001, 2075, ⟨9000, 2700, 6534, 288000, 27000, 1350, 225, 2000, 225, 2000, 6, 269⟩, ⟨18000, 7200, 576000, 18000, 4490, 12, 24, 42, 2232, 4464, 4488, 12, 244, 268, 9, 1517, 10, 181, 9, 149, 2, 33, 372, 38, 39, 373, 3357000, 1007100, 14546, 46139987497030, 2786979110558, 25966, 7920, 28388, 8661, 361, 1333, ⟨2863, 7, 503551, 40, 82, 33, 12, 65, 21, 226, 36, 600, 183⟩, ⟨17173, 10, 503551, 59, 487, 71, 18, 127, 39, 536, 96, 1320, 324⟩⟩⟩,
    ⟨2076, 2145, ⟨9000, 2700, 6534, 288000, 27000, 1350, 225, 2000, 225, 2000, 6, 275⟩, ⟨18000, 7200, 576000, 18000, 4413, 12, 24, 42, 2193, 4387, 4411, 12, 250, 274, 9, 1490, 3, 52, 10, 159, 7, 111, 365, 39, 20, 183, 1647000, 494100, 7319, 43041600895400, 2707018924239, 25733, 8058, 28053, 8787, 365, 1332, ⟨2955, 7, 247051, 40, 85, 34, 12, 67, 21, 217, 39, 594, 186⟩, ⟨17728, 8, 247051, 66, 512, 41, 24, 131, 39, 537, 99, 1233, 354⟩⟩⟩,
    ⟨2146, 2220, ⟨9000, 2654, 6581, 288000, 27000, 1327, 221, 2000, 221, 2000, 6, 276⟩, ⟨18000, 7200, 576000, 18000, 4334, 12, 24, 42, 2154, 4308, 4332, 16, 251, 275, 10, 1243, 1, 17, 9, 140, 2, 31, 359, 39, 1, 9, 81000, 23886, 359, 40027654638841, 2573206369639, 26500, 8094, 28961, 8847, 371, 1332, ⟨3096, 7, 11944, 40, 90, 36, 12, 70, 21, 227, 39, 609, 186⟩, ⟨18573, 10, 11944, 61, 526, 43, 24, 121, 42, 562, 99, 1332, 342⟩⟩⟩,
    ⟨2221, 2295, ⟨9000, 2654, 6581, 288000, 27000, 1327, 221, 2000, 221, 2000, 6, 282⟩, ⟨18000, 7200, 576000, 18000, 4261, 12, 24, 42, 2117, 4235, 4259, 16, 257, 281, 8, 977, 7, 114, 1, 15, 1, 15, 353, 40, 41, 354, 3186000, 939516, 14513, 37385983852147, 2492398923476, 26618, 7962, 28900, 8643, 375, 1331, ⟨3194, 7, 469759, 39, 97, 37, 12, 72, 21, 234, 39, 612, 183⟩, ⟨19162, 10, 469759, 62, 533, 44, 24, 124, 42, 564, 102, 1348, 348⟩⟩⟩,
    ⟨2296, 2365, ⟨9000, 2654, 6581, 225000, 27000, 1327, 221, 2000, 221, 2000, 5, 239⟩, ⟨18000, 7200, 450000, 18000, 3957, 12, 24, 42, 1967, 3935, 3955, 8, 218, 238, 1, 214, 5, 89, 5, 82, 3, 49, 393, 42, 43, 394, 3546000, 1045676, 16941, 40299784512247, 2457303933673, 26475, 7852, 28735, 8523, 354, 1330, ⟨3221, 7, 522839, 38, 102, 37, 12, 72, 21, 236, 39, 607, 180⟩, ⟨16102, 10, 522839, 57, 477, 67, 18, 120, 39, 518, 93, 1271, 315⟩⟩⟩,
    ⟨2366, 2435, ⟨9000, 2610, 6551, 288000, 27000, 1305, 217, 2000, 217, 2000, 5, 241⟩, ⟨18000, 7200, 576000, 18000, 4014, 12, 24, 42, 1996, 3992, 4012, 12, 220, 240, 5, 752, 9, 161, 2, 33, 7, 115, 399, 41, 21, 200, 1800000, 522000, 8399, 42685152635772, 2586978947622, 25475, 7812, 27619, 8472, 347, 1329, ⟨3025, 7, 261001, 38, 94, 35, 12, 68, 21, 222, 39, 587, 180⟩, ⟨15125, 10, 261001, 55, 474, 63, 18, 128, 36, 502, 90, 1239, 303⟩⟩⟩,
    ⟨2436, 2512, ⟨9000, 2610, 6551, 225000, 27000, 1305, 217, 2000, 217, 2000, 5, 244⟩, ⟨18000, 7200, 450000, 18000, 4067, 12, 24, 42, 2022, 4045, 4065, 8, 223, 243, 9, 1981, 8, 143, 2, 33, 9, 148, 404, 43, 44, 405, 3645000, 1057050, 17819, 44996693761428, 2727072349177, 24594, 7353, 26644, 7968, 341, 1329, ⟨2867, 7, 528526, 36, 96, 33, 12, 65, 21, 226, 36, 572, 171⟩, ⟨14335, 9, 528526, 56, 470, 60, 18, 122, 36, 492, 87, 1174, 303⟩⟩⟩,
    ⟨2513, 2600, ⟨9000, 2610, 6551, 288000, 27000, 1305, 217, 2000, 217, 2000, 5, 252⟩, ⟨18000, 7200, 576000, 18000, 4006, 12, 24, 42, 1989, 3979, 4004, 12, 226, 251, 7, 1049, 8, 139, 4, 63, 10, 157, 398, 42, 43, 399, 3591000, 1041390, 17156, 52426074221588, 3328639633116, 30984, 9522, 34180, 10506, 346, 1328, ⟨2988, 7, 520696, 37, 97, 35, 12, 67, 21, 219, 39, 576, 177⟩, ⟨14938, 10, 520696, 55, 454, 63, 18, 127, 36, 496, 90, 1232, 303⟩⟩⟩,
    ⟨2601, 2690, ⟨9000, 2610, 6551, 288000, 27000, 1305, 217, 2000, 217, 2000, 5, 258⟩, ⟨18000, 7200, 576000, 18000, 3941, 12, 24, 42, 1957, 3914, 3939, 12, 232, 257, 5, 737, 8, 133, 9, 136, 10, 151, 391, 44, 45, 392, 3528000, 1023120, 17639, 49088693824365, 3248516503083, 31011, 9354, 34117, 10290, 349, 1327, ⟨3072, 7, 511561, 36, 105, 35, 12, 69, 21, 225, 39, 577, 174⟩, ⟨15357, 10, 511561, 55, 511, 64, 18, 130, 36, 510, 90, 1250, 303⟩⟩⟩,
    ⟨2691, 2775, ⟨9000, 2610, 6551, 288000, 27000, 1305, 217, 2000, 217, 2000, 5, 264⟩, ⟨18000, 7200, 576000, 18000, 3885, 12, 24, 42, 1929, 3858, 3883, 12, 238, 263, 4, 581, 1, 16, 9, 131, 9, 131, 385, 45, 23, 193, 1737000, 503730, 8877, 46343464000365, 3183902106895, 31587, 9381, 34722, 10311, 352, 1326, ⟨3149, 7, 251866, 36, 109, 36, 12, 71, 21, 231, 39, 586, 174⟩, ⟨15741, 12, 251866, 51, 545, 65, 18, 117, 39, 522, 90, 1312, 294⟩⟩⟩,
    ⟨2776, 2860, ⟨9000, 2610, 6551, 288000, 27000, 1305, 217, 2000, 217, 2000, 5, 270⟩, ⟨18000, 7200, 576000, 18000, 3831, 12, 24, 42, 1904, 3809, 3829, 12, 249, 269, 3, 430, 10, 151, 10, 141, 1, 14, 381, 47, 24, 191, 1719000, 498510, 9167, 35382511504836, 2509397979066, 25002, 7386, 26775, 7908, 351, 1325, ⟨3153, 7, 249256, 35, 114, 36, 12, 71, 21, 231, 39, 579, 171⟩, ⟨15763, 12, 249256, 51, 549, 66, 18, 117, 39, 523, 90, 1314, 294⟩⟩⟩,
    ⟨2861, 2945, ⟨9000, 2610, 6551, 288000, 27000, 1305, 217, 2000, 217, 2000, 4, 221⟩, ⟨18000, 7200, 576000, 18000, 3515, 12, 24, 42, 1748, 3497, 3513, 8, 204, 220, 3, 569, 8, 135, 7, 110, 3, 47, 437, 49, 25, 219, 1971000, 571590, 10949, 39569258528741, 2518043724556, 25995, 7200, 27915, 7728, 326, 1324, ⟨3133, 8, 285796, 33, 119, 36, 12, 70, 21, 230, 39, 596, 165⟩, ⟨12529, 10, 285796, 50, 432, 54, 18, 108, 36, 460, 81, 1118, 279⟩⟩⟩,
    ⟨2946, 3080, ⟨9000, 2610, 6551, 288000, 27000, 1305, 217, 2000, 217, 2000, 4, 226⟩, ⟨18000, 7200, 576000, 18000, 3594, 12, 24, 42, 1788, 3576, 3592, 8, 209, 225, 9, 1747, 6, 101, 7, 110, 3, 47, 447, 50, 51, 448, 4032000, 1169280, 22847, 43270670852173, 2753588145138, 23672, 7200, 25358, 7470, 316, 1323, ⟨2857, 7, 584641, 33, 111, 33, 12, 65, 21, 225, 36, 550, 162⟩, ⟨11428, 9, 584641, 50, 413, 50, 18, 114, 33, 436, 78, 1046, 273⟩⟩⟩,
    ⟨3081, 3250, ⟨9000, 2520, 6552, 288000, 27000, 1260, 210, 2000, 210, 2000, 4, 227⟩, ⟨18000, 7200, 576000, 18000, 3622, 12, 24, 42, 1800, 3600, 3620, 8, 206, 226, 9, 1759, 5, 86, 9, 142, 7, 110, 450, 49, 50, 451, 4059000, 1136520, 22549, 55147113594724, 3495239594031, 28901, 8640, 31506, 9418, 314, 1321, ⟨2781, 7, 579858, 33, 106, 33, 12, 63, 21, 219, 36, 542, 162⟩, ⟨11124, 10, 568261, 47, 412, 49, 18, 112, 33, 440, 75, 1067, 261⟩⟩⟩,
    ⟨3251, 3450, ⟨9000, 2520, 6552, 288000, 27000, 1260, 210, 2000, 210, 2000, 4, 238⟩, ⟨18000, 7200, 576000, 18000, 3533, 12, 24, 42, 1755, 3511, 3531, 8, 217, 237, 9, 1714, 1, 16, 3, 44, 8, 117, 439, 52, 53, 440, 3960000, 1108800, 23319, 49894607815384, 3401905078321, 29674, 8502, 32372, 9276, 318, 1319, ⟨2889, 8, 554401, 31, 119, 34, 12, 65, 21, 212, 39, 555, 159⟩, ⟨11553, 12, 554401, 44, 440, 50, 18, 115, 33, 440, 78, 1129, 255⟩⟩⟩,
    ⟨3451, 3650, ⟨9000, 2520, 6552, 288000, 27000, 1260, 210, 2000, 210, 2000, 4, 250⟩, ⟨18000, 7200, 576000, 18000, 3454, 12, 24, 42, 1716, 3432, 3452, 8, 229, 249, 9, 1675, 4, 59, 3, 41, 5, 68, 429, 55, 28, 215, 1935000, 541800, 12039, 45554963055153, 3333289979645, 28730, 8652, 31008, 9339, 320, 1317, ⟨2952, 7, 276429, 32, 124, 34, 12, 67, 21, 217, 39, 538, 162⟩, ⟨11806, 12, 270901, 44, 481, 51, 18, 102, 36, 450, 78, 1127, 258⟩⟩⟩,
    ⟨3651, 3849, ⟨9000, 2520, 6552, 288000, 27000, 1260, 210, 2000, 210, 2000, 4, 263⟩, ⟨18000, 7200, 576000, 18000, 3383, 12, 24, 42, 1680, 3361, 3381, 8, 242, 262, 9, 1639, 3, 41, 10, 127, 3, 38, 420, 58, 59, 421, 3789000, 1060920, 24838, 41902111293094, 3299378841975, 29998, 8358, 32281, 8994, 321, 1316, ⟨3010, 8, 530461, 30, 136, 35, 12, 68, 21, 221, 39, 560, 156⟩, ⟨12037, 14, 530461, 41, 541, 52, 18, 104, 36, 458, 78, 1184, 249⟩⟩⟩
  ]

theorem suite6Bands7065_valid_bool : suite6Bands7065.all suite6BandOK = true := by decide +kernel

theorem suite6Bands7065_valid : suite6BandsValid suite6Bands7065 := fun b hb => by
  have h := List.all_eq_true.mp suite6Bands7065_valid_bool b hb
  simp only [suite6BandOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, sound6_of_bool h.1.2, h.2⟩

theorem suite6Bands7065_covers : suite6CoversFrom 201 3849 suite6Bands7065 = true := by decide +kernel

/-- **Full Range-2 (`201 ≤ h ≤ 3849`) Certified `Suite_3 + SubT` Closure at `70.65` (`<= 269,648 T`):**
Given any `M : ModelAt H7065 u del` (`201 ≤ h ≤ 3849`), finds the certified band `b ∈ suite6Bands7065`
and proves `(Δ.card : ℚ) ≤ (269648 * 10 ^ 12 : ℕ)` for any `Δ ⊆ Γ` carrying a donor in band `b`'s `Pool_3`
box satisfying the `dim 5`, `dim 4`, and Blocker-`B2` `dim 3` conditions. -/
theorem suite3_subT_range2_7065 {u del} (M : P1.ModelAt H7065 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7065 M Γ) {Δ : Finset K} (hΔ : Δ ⊆ Γ)
    (hlo : 201 ≤ M.overhead.toNat) (hhi : M.overhead.toNat ≤ 3849)
    (hband : ∀ b ∈ suite6Bands7065, b.lo ≤ M.overhead.toNat → M.overhead.toNat ≤ b.hi →
      (∃ Q₀ : Poly6, Q₀ ≠ 0 ∧ Q₀ ∈ dense6 M F Δ (box5 b.cfg.d3 b.cfg.w3, b.cfg.a3) b.cfg.b3 b.cert.e b.cfg.m3) ∧
      (∀ γ ∈ Δ, ∀ H : Ideal Poly6, H.IsPrime → H ≤ mark6 M F γ →
        baseOf6 (dense6 M F Δ (box5 b.cfg.d3 b.cfg.w3, b.cfg.a3) b.cfg.b3 b.cert.e (b.cfg.m3 - b.cfg.i1)) H → d6 H < 5) ∧
      (∀ γ ∈ Δ, ∀ V : Ideal Poly6, V.IsPrime → V ≤ mark6 M F γ →
        baseOf6 (dense6 M F Δ (box5 b.cfg.d3 b.cfg.w3, b.cfg.a3) b.cfg.b3 b.cert.e (b.cfg.m3 - b.cfg.i2)) V → d6 V < 4) ∧
      (∀ γ ∈ Δ, ∀ W : Ideal Poly6, W.IsPrime → W ≤ mark6 M F γ → d6 W = 3 →
        baseOf6 (dense6 M F Δ (box5 b.cfg.d3 b.cfg.w3, b.cfg.a3) b.cfg.b3 b.cert.e (b.cfg.m3 - b.cfg.k3)) W →
        (¬ baseOf6 (dense6 M F Δ (box5 b.cert.D b.cert.w, b.cert.A) b.cert.B b.cert.e b.cert.m) W) ∨
        ((∃ x y, Axes (liftIdeal (W.comap embPoly56.toRingHom)) x y) ∧
          d5 (W.comap embPoly56.toRingHom) = 3 ∧
          movingAt (liftIdeal (W.comap embPoly56.toRingHom)) 2 ∧
          FreeYZV6 (liftIdeal6 W)))) :
    (Δ.card : ℚ) ≤ (269648 * 10 ^ 12 : ℕ) := by
  obtain ⟨b, hb_mem, hblo, hbhi⟩ := mem_of_suite6CoversFrom suite6Bands7065_covers hlo hhi
  obtain ⟨hval, hsound, hbud⟩ := suite6Bands7065_valid b hb_mem
  obtain ⟨⟨Q₀, hQ0, hQ0d⟩, hO5, hO4, hB2⟩ := hband b hb_mem hblo hbhi
  have hcnt := suite3_subT_of_cert_7065 M F hΔ hblo hbhi hval hsound hQ0
    (by simpa [dense6Q_one] using hQ0d)
    (fun γ hγ H hH hHM hb => hO5 γ hγ H hH hHM (by simpa [dense6Q_one] using hb))
    (fun γ hγ V hV hVM hb => hO4 γ hγ V hV hVM (by simpa [dense6Q_one] using hb))
    (fun γ hγ W hW hWM hdW hb => by
      simpa [dense6Q_one] using hB2 γ hγ W hW hWM hdW (by simpa [dense6Q_one] using hb))
  exact hcnt.trans (by exact_mod_cast hbud)

end Suite6Table7065

end Koala7065.QuadRouteSuite

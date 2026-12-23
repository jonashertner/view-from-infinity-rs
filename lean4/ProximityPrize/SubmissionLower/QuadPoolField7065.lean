import ProximityPrize.SubmissionLower.QuadSubT7065
import ProximityPrize.SubmissionLower.GraphSurface2InA4_7065
import ProximityPrize.SubmissionLower.Solve14Dimension

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

/-!
# Order-3 `Poly6` / `Jets6` Dimension, Axes, Hasse, `Poly5` Bridge, and Static Splitting (`QuadPoolField7065.lean`)

Foundational commutative-algebra and differential-operator layer for the Order-3 `Poly6`
`Suite_3 + SubT` cutting tower:

1. **Dimension & Graph Locus (`dim6`, `d6`, `locus6`, `graph6`):**
   - `dim6`, `d6`, `ambient_dim6`, `next_dim6`, `strict_dim6`, `trdeg6`, `height_generator6`,
     `small_cast6`, `flat6`, `locus6`, `graph6`, `locus6_dim`, `mark6_eq_locus6`, `dim6_mark6`.
2. **Differential Operators, Axes, Hasse & `dense6` (`movingAt6`, `Axes6`, `hyper_pow6`, `high6`):**
   - `movingAt6`, `awake6`, `Axis6`, `Axes6`, `jac6`, `hyper_pow6`, `powCap6`,
     `pderiv_size6`, `mix6_size6`, `hasseZ6_size6`, `hasseV6_size6`, `pack6_hasseZ6_iter`,
     `pack6_hasseV6_iter`, `dense6_pderiv`, `dense6_mix6`, `high6`, `high6_cancel`, `baseOf6`.
3. **`Poly6 <-> Poly5` Contraction Bridge (`comap56`, `SubTReady6`):**
   - Exact dimension theorem `d5_comap56_bounds`: for any prime `W : Ideal Poly6`,
     `d5 (comap56 W) <= d6 W <= d5 (comap56 W) + 1`, with exact cylinder characterization
     `comap56_cylinder_of_dim_succ` when `d6 W = d5 (comap56 W) + 1`.
   - Direct `SubTReady6` wrappers invoking `QuadSubT7065.subT_escape6` and
     `QuadSubT7065.subT_escape6_range2_7065` cleanly on `d6 = 4` and `d6 = 3` primes.
4. **Static-Factor-Free Predicate & Exact Factorization (`NoStaticFactor6`, `exists_static_moving_factor6`):**
   - `IsStatic6`, `NoStaticFactor6`, `NoStaticFactor6.awake_of_dim5`,
     `exists_static_moving_factor6` splitting any nonzero `Q : Poly6` as `Polynomial.C S_Q * Q_mov`
     with `IsZFree5 S_Q` and `NoStaticFactor6 Q_mov`, cap-subtraction preservation
     `static_moving_factor6_subCap5`, and `window6_strip_static` transporting any `Window6`
     donor directly onto `Γ_mov = Γ \ V(S_Q)` with unchanged window `(g₀, g₁)` and order `m`.
-/

namespace Koala7065.QuadPoolField

noncomputable section

open Polynomial MvPolynomial Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000)
open Koala7044.Five Koala7044.Seed Koala7049.Lift
open Koala7054.Rect (Axes movingAt liftIdeal)
open Koala7065.QuadJetBase (T7065 H7065 Poly5s Poly6 Jets6 Cap5 Class5 Support5Cap HasCap5
  leCap5 leClass5 addCap5 rawCap5 rawCap5_mul hasCap5_rawClass5 hasCap5_rawCap5
  hasCap5_pderiv hasCap5_hasseZ5 hasCap5_zero hasCap5_add hasCap5_C_mul hasCap5_mono
  IsZFree5 hasseZ5 coeff_hasseZ5 specFrob6 specFrob6_C specFrob6_X jetPoint5 staticJetPoint5
  pack6 pack6_C pack6_X)
open Koala7065.QuadSource (hasseZ6 coeff_hasseZ6)
open Koala7065.Bezout5Cap (Size6 pointKer5 emb56Exp emb56Exp_apply_castSucc emb56Exp_apply_last)
open Koala7065.QuadColumns (stepWt6 wordWt6 iterateD6 wordWt6_append iterateD6_append
  mix6 commute6 z_mix6 v_mix6 dmix6 liftIdeal6 mem_pack6 mark6 mark6_isPrime dense6 Window6
  pack6_hasseZ6_one pack6_hasseV6_one)
open Koala7065.QuadO2Tuned (O2BandCert)
open Koala7065.QuadSubT (embCoord56 embCoord56_inj embCoord56_ne3 embJets56 embPoly56
  embJets56_injective embPoly56_injective pack6_embPoly56 pderiv_W_embJets56 pderiv_embJets56
  FreeYZV6 SubTBandEntry subTBands7065 subT_escape6 subT_escape6_range2_7065)
open scoped Classical BigOperators

local instance instCommRingPoly5 : CommRing Poly5 := inferInstance
local instance instCommRingPoly6 : CommRing Poly6 := inferInstance
local instance instIsDomainPoly6 : IsDomain Poly6 := inferInstance

/-! ### Section 1: `Poly6` / `Jets6` Dimension (`dim6`, `d6`), `liftIdeal6`, and Graph Locus -/

/-- Affine Hilbert polynomial dimension in `Jets6`. -/
def dim6 (W : Ideal Jets6) : ℕ :=
  (MvPolynomial.affineHilbertPolynomial W).natDegree

/-- Affine Hilbert polynomial dimension in `Poly5s`. -/
def d5s (I : Ideal Poly5s) : ℕ :=
  (MvPolynomial.affineHilbertPolynomial I).natDegree

/-- Affine Hilbert polynomial dimension in `Poly6`, computed via `liftIdeal6`. -/
def d6 (I : Ideal Poly6) : ℕ :=
  dim6 (liftIdeal6 I)

lemma liftIdeal6_isPrime {I : Ideal Poly6} (hI : I.IsPrime) : (liftIdeal6 I).IsPrime :=
  Ideal.map_isPrime_of_equiv (pack6 BaseField).toRingEquiv

lemma liftIdeal6_bot : liftIdeal6 (⊥ : Ideal Poly6) = ⊥ := by
  simp [liftIdeal6]

lemma liftIdeal6_top : liftIdeal6 (⊤ : Ideal Poly6) = ⊤ :=
  Ideal.map_top _

lemma liftIdeal6_mono {I J : Ideal Poly6} (h : I ≤ J) : liftIdeal6 I ≤ liftIdeal6 J :=
  Ideal.map_mono h

lemma liftIdeal6_strictMono {I J : Ideal Poly6} (h : I < J) : liftIdeal6 I < liftIdeal6 J := by
  refine lt_of_le_of_ne (liftIdeal6_mono h.le) fun he => h.ne ?_
  ext f
  rw [← mem_pack6, he, mem_pack6]

lemma liftIdeal6_sup (I J : Ideal Poly6) : liftIdeal6 (I ⊔ J) = liftIdeal6 I ⊔ liftIdeal6 J :=
  Ideal.map_sup _ I J

lemma liftIdeal6_span_singleton (f : Poly6) :
    liftIdeal6 (Ideal.span {f}) = Ideal.span {pack6 BaseField f} := by
  simp [liftIdeal6, Ideal.map_span]

lemma liftIdeal6_ofList (l : List Poly6) :
    liftIdeal6 (Ideal.ofList l) = Ideal.ofList (l.map (pack6 BaseField)) := by
  simp only [liftIdeal6, Ideal.ofList, Ideal.map_span]
  congr 1; ext x; simp

lemma pack6_eq_zero_iff {f : Poly6} : pack6 BaseField f = 0 ↔ f = 0 :=
  map_eq_zero_iff (pack6 BaseField) (pack6 BaseField).injective

lemma mem_pack6_symm {I : Ideal Poly6} {q : Jets6} :
    (pack6 BaseField).symm q ∈ I ↔ q ∈ liftIdeal6 I := by
  rw [← mem_pack6, AlgEquiv.apply_symm_apply]

lemma ambient_dim6 : d6 (⊥ : Ideal Poly6) = 6 := by
  unfold d6 dim6
  rw [liftIdeal6_bot, MvPolynomial.natDegree_affineHilbertPolynomial_bot, Nat.card_fin]

section TrdegMv
set_option synthInstance.maxHeartbeats 120000

private lemma normalize_trdeg {k Q : Type} [Field k] [CommRing Q] [IsDomain Q] [Algebra k Q]
    {d : ℕ} (ψ : MvPolynomial (Fin d) k →ₐ[k] Q) (hψ : Function.Injective ψ) (hfin : ψ.Finite) :
    Algebra.trdeg k Q = d := by
  let R₀ := MvPolynomial (Fin d) k
  let _ : Algebra R₀ Q := ψ.toRingHom.toAlgebra
  have : Module.Finite R₀ Q := hfin
  have : IsScalarTower k R₀ Q := IsScalarTower.of_algebraMap_eq (fun a => (ψ.commutes a).symm)
  have : FaithfulSMul R₀ Q := (faithfulSMul_iff_algebraMap_injective R₀ Q).mpr hψ
  have : Algebra.IsIntegral R₀ Q := Algebra.IsIntegral.of_finite _ _
  have : Algebra.IsAlgebraic R₀ Q := Algebra.IsIntegral.isAlgebraic
  rw [← trdeg_add_eq k R₀ (A := Q), trdeg_eq_zero (R := R₀), add_zero]
  simp [R₀, MvPolynomial.trdeg_of_isDomain]

lemma trdeg_mv {k : Type} [Field k] {l : ℕ} {J : Ideal (MvPolynomial (Fin l) k)} (hp : J.IsPrime) :
    Algebra.trdeg k (MvPolynomial (Fin l) k ⧸ J) =
      ((MvPolynomial.affineHilbertPolynomial J).natDegree : Cardinal) := by
  let Q := MvPolynomial (Fin l) k ⧸ J
  have : IsDomain Q := Ideal.Quotient.isDomain J
  obtain ⟨d, ψ, hψ, hfin⟩ := exists_finite_inj_algHom_of_fg k Q
  have hd : (MvPolynomial.affineHilbertPolynomial J).natDegree = d := by
    simpa only [Nat.card_fin] using
      MvPolynomial.natDegree_affineHilbertPolynomial_eq_card_of_finite_of_injective ψ hfin hψ
  rw [hd]
  exact normalize_trdeg ψ hψ hfin

end TrdegMv

/-- Coordinate generator image in `MvPolynomial (Fin l) k ⧸ J`. -/
def genMv {k : Type} [Field k] {l : ℕ} (J : Ideal (MvPolynomial (Fin l) k)) (i : Fin l) :
    MvPolynomial (Fin l) k ⧸ J :=
  Ideal.Quotient.mk J (MvPolynomial.X i)

lemma trdeg6 {W : Ideal Jets6} (hp : W.IsPrime) :
    Algebra.trdeg BaseField (Jets6 ⧸ W) = (dim6 W : Cardinal) :=
  trdeg_mv hp

lemma dim6_le_of_le {V W : Ideal Jets6} (h : V ≤ W) : dim6 W ≤ dim6 V :=
  MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le h

lemma d6_le_of_le {I J : Ideal Poly6} (h : I ≤ J) : d6 J ≤ d6 I :=
  dim6_le_of_le (liftIdeal6_mono h)

lemma dim6_le_six (W : Ideal Jets6) : dim6 W ≤ 6 := by
  have h := dim6_le_of_le (bot_le : (⊥ : Ideal Jets6) ≤ W)
  rw [show dim6 (⊥ : Ideal Jets6) = 6 by
    rw [dim6, MvPolynomial.natDegree_affineHilbertPolynomial_bot, Nat.card_fin]] at h
  exact h

lemma d6_le_six (I : Ideal Poly6) : d6 I ≤ 6 := dim6_le_six _

lemma next_dim6_jets {T D : Ideal Jets6} (ht : T.IsPrime) {f : Jets6} (hf : f ∉ T)
    (hm : (T ⊔ Ideal.span {f}).IsMinimalPrime D) :
    dim6 D + 1 = dim6 T :=
  MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hf hm

lemma next_dim6 {T D : Ideal Poly6} (ht : T.IsPrime) {f : Poly6} (hf : f ∉ T)
    (hm : (T ⊔ Ideal.span {f}).IsMinimalPrime D) :
    d6 D + 1 = d6 T := by
  have hsur : Function.Surjective (pack6 BaseField).toRingHom := (pack6 BaseField).surjective
  have hin : Function.Injective (pack6 BaseField).toRingHom := (pack6 BaseField).injective
  have hker : RingHom.ker (pack6 BaseField).toRingHom = ⊥ := by
    ext x
    rw [RingHom.mem_ker, Ideal.mem_bot]
    exact map_eq_zero_iff _ hin
  have ht' : (liftIdeal6 T).IsPrime := liftIdeal6_isPrime ht
  have hf' : pack6 BaseField f ∉ liftIdeal6 T := fun h => hf (mem_pack6.mp h)
  have hm' : (liftIdeal6 T ⊔ Ideal.span {pack6 BaseField f}).IsMinimalPrime (liftIdeal6 D) := by
    have he : liftIdeal6 (T ⊔ Ideal.span {f}) = liftIdeal6 T ⊔ Ideal.span {pack6 BaseField f} := by
      rw [liftIdeal6_sup, liftIdeal6_span_singleton]
    change liftIdeal6 D ∈ (liftIdeal6 T ⊔ Ideal.span {pack6 BaseField f}).minimalPrimes
    rw [← he, liftIdeal6, Ideal.minimalPrimes_map_of_surjective hsur, hker, sup_bot_eq]
    exact ⟨D, hm, rfl⟩
  exact next_dim6_jets ht' hf' hm'

lemma strict_dim6_jets {T D : Ideal Jets6} (ht : T.IsPrime) (hd : D.IsPrime) (hl : T < D) :
    dim6 D < dim6 T := by
  have := hd
  obtain ⟨f, hfd, hf⟩ := Set.not_subset.mp hl.not_ge
  have hh : T ⊔ Ideal.span {f} ≤ D := sup_le hl.le ((Ideal.span_singleton_le_iff_mem D).mpr hfd)
  obtain ⟨Q, hQ, hqd⟩ := Ideal.exists_minimalPrimes_le hh
  have hle : dim6 D ≤ dim6 Q := dim6_le_of_le hqd
  exact lt_of_le_of_lt hle (Nat.lt_of_succ_le (next_dim6_jets ht hf hQ).le)

lemma strict_dim6 {T D : Ideal Poly6} (ht : T.IsPrime) (hd : D.IsPrime) (hl : T < D) :
    d6 D < d6 T :=
  strict_dim6_jets (liftIdeal6_isPrime ht) (liftIdeal6_isPrime hd) (liftIdeal6_strictMono hl)

lemma hyper_height6 {W : Ideal Jets6} (hp : W.IsPrime) (hd : dim6 W = 5) : W.height = 1 := by
  have eq := ENat.natCast_toNat (Koala6979.Link14.ht_finite hp)
  have he : dim6 W + W.height.toNat = 6 := (Koala6979.Link14.dimensions hp _ eq.symm).1
  have he' : W.height.toNat = 1 := by omega
  rw [← eq, he']
  rfl

lemma height_generator6 {W : Ideal Jets6} (hp : W.IsPrime) (hd : dim6 W = 5) :
    ∃ q : Jets6, W = Ideal.span {q} :=
  (UniqueFactorizationMonoid.isPrincipal_of_height_eq_one (hyper_height6 hp hd)).principal

lemma height_generator6_prime {W : Ideal Jets6} (hp : W.IsPrime) (hd : dim6 W = 5) :
    ∃ q : Jets6, W = Ideal.span {q} ∧ Prime q := by
  obtain ⟨q, hq⟩ := height_generator6 hp hd
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0, Ideal.span_singleton_zero] at hq
    have h6 : dim6 W = 6 := by
      rw [hq, dim6, MvPolynomial.natDegree_affineHilbertPolynomial_bot, Nat.card_fin]
    omega
  exact ⟨q, hq, (Ideal.span_singleton_prime hq0).mp (hq ▸ hp)⟩

/-- Minimal primes of `I` all have dimension at least `n`. -/
def below6 (I : Ideal Poly6) (n : ℕ) : Prop :=
  ∀ P : Ideal Poly6, I.IsMinimalPrime P → n ≤ d6 P

lemma below6_bot : below6 (⊥ : Ideal Poly6) 6 := by
  intro P hP
  have hbot : P = ⊥ := le_antisymm (hP.2 ⟨Ideal.isPrime_bot, le_rfl⟩ bot_le) bot_le
  rw [hbot, ambient_dim6]

lemma below6_adjoin {I : Ideal Poly6} {n : ℕ} (h : below6 I (n + 1)) (a : Poly6) :
    below6 (I ⊔ Ideal.span {a}) n := by
  intro P hP
  have := hP.isPrime
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_minimalPrimes_le (le_sup_left.trans hP.le : I ≤ P)
  have hQn := h Q hQ
  by_cases ha : a ∈ Q
  · have hle : I ⊔ Ideal.span {a} ≤ Q :=
      sup_le hQ.le ((Ideal.span_singleton_le_iff_mem Q).mpr ha)
    have heq : P = Q := le_antisymm (hP.2 ⟨hQ.isPrime, hle⟩ hQP) hQP
    rw [heq]; omega
  · have hle : Q ⊔ Ideal.span {a} ≤ P :=
      sup_le hQP (le_sup_right.trans hP.le)
    obtain ⟨R, hR, hRP⟩ := Ideal.exists_minimalPrimes_le hle
    have hIR : I ⊔ Ideal.span {a} ≤ R :=
      sup_le (hQ.le.trans (le_sup_left.trans hR.le)) (le_sup_right.trans hR.le)
    have hPR : P = R := le_antisymm (hP.2 ⟨hR.isPrime, hIR⟩ hRP) hRP
    have hdim := next_dim6 hQ.isPrime ha hR
    rw [hPR]; omega

lemma small_cast6 (W : Ideal Jets6) [W.IsPrime] {n : ℕ} (h0 : 0 < n) (hn : n < p7000) :
    (n : Jets6) ∉ W := by
  have hchar : CharP BaseField p7000 := inferInstance
  have hne : (n : BaseField) ≠ 0 := by
    intro hz
    have hdvd := (CharP.cast_eq_zero_iff BaseField p7000 n).mp hz
    exact absurd (Nat.le_of_dvd h0 hdvd) (not_le_of_gt hn)
  have hu : IsUnit (n : Jets6) := by
    rw [← MvPolynomial.C_eq_natCast]
    exact (isUnit_iff_ne_zero.mpr hne).map MvPolynomial.C
  intro hm
  exact Ideal.IsPrime.ne_top ‹W.IsPrime› (Ideal.eq_top_of_isUnit_mem W hm hu)

lemma flat6 {t : Fin 6} {f : Jets6} (hd : f.degreeOf t < p7000)
    (hp : MvPolynomial.pderiv t f = 0) : f.degreeOf t = 0 := by
  by_contra hne
  have hchar : CharP BaseField p7000 := inferInstance
  have hpos : 0 < f.degreeOf t := Nat.pos_of_ne_zero hne
  have hmem : ∃ m ∈ f.support, m t = f.degreeOf t := by
    have hne' : f.support.Nonempty := by
      rw [MvPolynomial.support_nonempty]
      intro h0; subst h0; simp at hne
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image f.support (fun m => m t) hne'
    refine ⟨m, hm, le_antisymm ?_ ?_⟩
    · rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun m : Fin 6 →₀ ℕ => m t) hm
    · rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.sup_le fun s hs => hmax s hs
  obtain ⟨m, hm, hmt⟩ := hmem
  let u := m - Finsupp.single t 1
  have hu : u + Finsupp.single t 1 = m := by
    ext k
    by_cases hk : k = t
    · subst hk; simp [u]; omega
    · simp [u, hk]
  have hc := MvPolynomial.coeff_pderiv (i := t) f u
  rw [hp, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, hu] at hc
  have hut : u t + 1 = f.degreeOf t := by simp [u]; omega
  rw [← Nat.cast_succ, Nat.succ_eq_add_one, hut] at hc
  have hcast : (f.degreeOf t : BaseField) ≠ 0 := by
    intro hz
    have hdvd := (CharP.cast_eq_zero_iff BaseField p7000 (f.degreeOf t)).mp hz
    exact absurd (Nat.le_of_dvd hpos hdvd) (not_le_of_gt hd)
  exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) hcast hc.symm

/-- The Frobenius graph parameter `z^p7000` in `Poly5s`. -/
def parameter5 : Poly5s := (MvPolynomial.X (4 : Fin 5)) ^ p7000

/-- The Frobenius graph hypersurface `v - z^p7000` in `Poly6`. -/
def graph6 (z : Poly5s) : Poly6 := Polynomial.X - Polynomial.C z

/-- Pullback of a `Poly5s` ideal along `v ↦ z` (`Polynomial.evalRingHom z`). -/
def locus6 (z : Poly5s) (S : Ideal Poly5s) : Ideal Poly6 :=
  S.comap (Polynomial.evalRingHom z)

lemma mem_locus6 {z : Poly5s} {S : Ideal Poly5s} {f : Poly6} :
    f ∈ locus6 z S ↔ Polynomial.eval z f ∈ S := Iff.rfl

lemma specFrob6_eq_eval : specFrob6 = Polynomial.evalRingHom parameter5 := by
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext; intro p; simp [specFrob6_C]
  · simp [specFrob6_X, parameter5]

lemma mem_locus6_parameter5 {S : Ideal Poly5s} {f : Poly6} :
    f ∈ locus6 parameter5 S ↔ specFrob6 f ∈ S := by
  rw [mem_locus6, specFrob6_eq_eval]; rfl

lemma locus6_comap (z : Poly5s) (S : Ideal Poly5s) :
    (locus6 z S).comap Polynomial.C = S := by
  ext f
  rw [Ideal.mem_comap, mem_locus6, Polynomial.eval_C]

lemma graph6_mem (z : Poly5s) (S : Ideal Poly5s) : graph6 z ∈ locus6 z S := by
  rw [graph6, mem_locus6, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
  exact S.zero_mem

lemma locus6_prime {S : Ideal Poly5s} (hs : S.IsPrime) (z : Poly5s) :
    (locus6 z S).IsPrime :=
  Ideal.IsPrime.comap _ (hK := hs)

lemma locus6_eq (z : Poly5s) (S : Ideal Poly5s) :
    locus6 z S = S.map Polynomial.C ⊔ Ideal.span {graph6 z} := by
  apply le_antisymm
  · intro f hf
    have h : f - Polynomial.C (Polynomial.eval z f) ∈ Ideal.span {graph6 z} :=
      Ideal.mem_span_singleton.mpr Polynomial.X_sub_C_dvd_sub_C_eval
    exact ((S.map Polynomial.C ⊔ Ideal.span {graph6 z} : Ideal Poly6).sub_mem_iff_left
      (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (mem_locus6.mp hf)))).mp (Ideal.mem_sup_right h)
  · exact sup_le (Ideal.map_le_iff_le_comap.mpr (locus6_comap z S).ge)
      ((Ideal.span_singleton_le_iff_mem _).mpr (graph6_mem z S))

lemma on_graph6 {z : Poly5s} {D : Ideal Poly6} (hg : graph6 z ∈ D) :
    D = locus6 z (D.comap Polynomial.C) := by
  ext f
  rw [mem_locus6, Ideal.mem_comap]
  have h : f - Polynomial.C (Polynomial.eval z f) ∈ D :=
    D.mem_of_dvd Polynomial.X_sub_C_dvd_sub_C_eval hg
  exact ⟨fun hf => (D.sub_mem_iff_right hf).mp h, fun hf => (D.sub_mem_iff_left hf).mp h⟩

lemma locus6_dim (z : Poly5s) (S : Ideal Poly5s) : d6 (locus6 z S) = d5s S := by
  let E : Poly6 →ₐ[BaseField] Poly5s :=
    Polynomial.eval₂AlgHom (AlgHom.id BaseField Poly5s) z (fun _ => Commute.all _ _)
  let φ := ((Ideal.Quotient.mkₐ BaseField S).comp E).comp (pack6 BaseField).symm.toAlgHom
  have he (f : Poly6) : φ (pack6 BaseField f) = Ideal.Quotient.mk S (Polynomial.eval z f) := by
    simp only [φ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
    rfl
  have hk : liftIdeal6 (locus6 z S) = RingHom.ker φ := by
    ext p
    obtain ⟨u, rfl⟩ := (pack6 BaseField).surjective p
    rw [mem_pack6, mem_locus6, RingHom.mem_ker, he, Ideal.Quotient.eq_zero_iff_mem]
  have hs : Function.Surjective φ := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨pack6 BaseField (Polynomial.C x), ?_⟩
    rw [he, Polynomial.eval_C]
  let e := Ideal.quotientKerAlgEquivOfSurjective hs
  unfold d6 dim6 d5s
  rw [hk]
  exact le_antisymm
    (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_injective e.toAlgHom e.injective)
    (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_injective e.symm.toAlgHom e.symm.injective)

lemma mark6_eq_locus6 {h A_fam : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A_fam M Γ) (γ : K) :
    mark6 M F γ = locus6 parameter5 (pointKer5 (jetPoint5 M F γ)) := by
  ext f
  rw [mem_locus6_parameter5, mark6, RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe]
  rfl

lemma dim6_mark6 {h A_fam : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A_fam M Γ) (γ : K) :
    d6 (mark6 M F γ) = 0 := by
  rw [mark6_eq_locus6, locus6_dim]
  unfold d5s
  let ev : Poly5s →ₐ[BaseField] BaseField := MvPolynomial.aeval (jetPoint5 M F γ)
  have hsurj : Function.Surjective ev := fun c => ⟨MvPolynomial.C c, MvPolynomial.aeval_C _ c⟩
  let e1 : (Poly5s ⧸ pointKer5 (jetPoint5 M F γ)) ≃ₐ[BaseField] BaseField :=
    Ideal.quotientKerAlgEquivOfSurjective hsurj
  let e0 : MvPolynomial (Fin 0) BaseField ≃ₐ[BaseField] BaseField :=
    MvPolynomial.isEmptyAlgEquiv BaseField (Fin 0)
  let qbot : MvPolynomial (Fin 0) BaseField →ₐ[BaseField]
      (MvPolynomial (Fin 0) BaseField ⧸ (⊥ : Ideal (MvPolynomial (Fin 0) BaseField))) :=
    Ideal.Quotient.mkₐ BaseField ⊥
  have hqbot_inj : Function.Injective qbot := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact Ideal.mem_bot.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)
  let e : (Poly5s ⧸ pointKer5 (jetPoint5 M F γ)) →ₐ[BaseField]
      (MvPolynomial (Fin 0) BaseField ⧸ (⊥ : Ideal (MvPolynomial (Fin 0) BaseField))) :=
    qbot.comp (e0.symm.toAlgHom.comp e1.toAlgHom)
  have he_inj : Function.Injective e := hqbot_inj.comp (e0.symm.injective.comp e1.injective)
  have hle := MvPolynomial.natDegree_affineHilbertPolynomial_le_of_injective e he_inj
  rw [MvPolynomial.natDegree_affineHilbertPolynomial_bot, Nat.card_fin] at hle
  omega

/-! ### Section 2: `movingAt6`, `Axes6`, `hyper_pow6`, Hasse/Mix, `dense6`, and `high6` -/

/-- Prime ideal `W : Ideal Jets6` moves in coordinate `t : Fin 6`. -/
def movingAt6 (W : Ideal Jets6) (t : Fin 6) : Prop :=
  ∃ f ∈ W, MvPolynomial.pderiv t f ∉ W

/-- Prime ideal `W : Ideal Jets6` moves in at least one parameter coordinate `z = 4` or `v = 5`. -/
def awake6 (W : Ideal Jets6) : Prop :=
  movingAt6 W 4 ∨ movingAt6 W 5

/-- A jet-axis witness `(t, q)` at `W` (transverse in `t`, flat in `z, v` mod `W`). -/
structure Axis6 (W : Ideal Jets6) (t : Fin 6) (q : Jets6) : Prop where
  mem : q ∈ W
  trans : MvPolynomial.pderiv t q ∉ W
  flatZ : MvPolynomial.pderiv (4 : Fin 6) q ∈ W
  flatV : MvPolynomial.pderiv (5 : Fin 6) q ∈ W

/-- Parameter-axis witness `(x, y)` at `W` (diagonalized in `z = 4` and `v = 5` mod `W`). -/
structure Axes6 (W : Ideal Jets6) (x y : Jets6) : Prop where
  prime : W.IsPrime
  xmem : x ∈ W
  ymem : y ∈ W
  zx : MvPolynomial.pderiv (4 : Fin 6) x ∉ W
  vx : MvPolynomial.pderiv (5 : Fin 6) x ∈ W
  zy : MvPolynomial.pderiv (4 : Fin 6) y ∈ W
  vy : MvPolynomial.pderiv (5 : Fin 6) y ∉ W

/-- Parameter Jacobian determinant in `(z, v) = (4, 5)` on `Jets6`. -/
def jac6 (x y : Jets6) : Jets6 :=
  MvPolynomial.pderiv (4 : Fin 6) x * MvPolynomial.pderiv (5 : Fin 6) y -
  MvPolynomial.pderiv (5 : Fin 6) x * MvPolynomial.pderiv (4 : Fin 6) y

/-- Construct diagonalized `Axes6` from any two elements `x, y ∈ W` with `jac6 x y ∉ W`. -/
lemma Axes6.of_jac {W : Ideal Jets6} (hp : W.IsPrime) {x y : Jets6}
    (hx : x ∈ W) (hy : y ∈ W) (hj : jac6 x y ∉ W) :
    Axes6 W
      (MvPolynomial.pderiv (5 : Fin 6) y * x - MvPolynomial.pderiv (5 : Fin 6) x * y)
      (MvPolynomial.pderiv (4 : Fin 6) x * y - MvPolynomial.pderiv (4 : Fin 6) y * x) where
  prime := hp
  xmem := W.sub_mem (W.mul_mem_left _ hx) (W.mul_mem_left _ hy)
  ymem := W.sub_mem (W.mul_mem_left _ hy) (W.mul_mem_left _ hx)
  zx := by
    intro h
    apply hj
    rw [map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul] at h
    have hrest : MvPolynomial.pderiv 4 (MvPolynomial.pderiv 5 y) * x -
        MvPolynomial.pderiv 4 (MvPolynomial.pderiv 5 x) * y ∈ W :=
      W.sub_mem (W.mul_mem_left _ hx) (W.mul_mem_left _ hy)
    have hdiff := W.sub_mem h hrest
    convert hdiff using 1
    unfold jac6; ring
  vx := by
    rw [map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul]
    have heq : MvPolynomial.pderiv 5 (MvPolynomial.pderiv 5 y) * x +
        MvPolynomial.pderiv 5 y * MvPolynomial.pderiv 5 x -
        (MvPolynomial.pderiv 5 (MvPolynomial.pderiv 5 x) * y +
        MvPolynomial.pderiv 5 x * MvPolynomial.pderiv 5 y) =
        MvPolynomial.pderiv 5 (MvPolynomial.pderiv 5 y) * x -
        MvPolynomial.pderiv 5 (MvPolynomial.pderiv 5 x) * y := by ring
    rw [heq]
    exact W.sub_mem (W.mul_mem_left _ hx) (W.mul_mem_left _ hy)
  zy := by
    rw [map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul]
    have heq : MvPolynomial.pderiv 4 (MvPolynomial.pderiv 4 x) * y +
        MvPolynomial.pderiv 4 x * MvPolynomial.pderiv 4 y -
        (MvPolynomial.pderiv 4 (MvPolynomial.pderiv 4 y) * x +
        MvPolynomial.pderiv 4 y * MvPolynomial.pderiv 4 x) =
        MvPolynomial.pderiv 4 (MvPolynomial.pderiv 4 x) * y -
        MvPolynomial.pderiv 4 (MvPolynomial.pderiv 4 y) * x := by ring
    rw [heq]
    exact W.sub_mem (W.mul_mem_left _ hy) (W.mul_mem_left _ hx)
  vy := by
    intro h
    apply hj
    rw [map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul] at h
    have hrest : MvPolynomial.pderiv 5 (MvPolynomial.pderiv 4 x) * y -
        MvPolynomial.pderiv 5 (MvPolynomial.pderiv 4 y) * x ∈ W :=
      W.sub_mem (W.mul_mem_left _ hy) (W.mul_mem_left _ hx)
    have hdiff := W.sub_mem h hrest
    convert hdiff using 1
    unfold jac6; ring

lemma movingAt6_generator {W : Ideal Jets6} {t : Fin 6} {q : Jets6}
    (h : movingAt6 W t) (he : W = Ideal.span {q}) : MvPolynomial.pderiv t q ∉ W := by
  obtain ⟨p, hp, hz⟩ := h
  obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp (show p ∈ Ideal.span {q} by rwa [← he])
  intro hv
  have hq : q ∈ W := he.symm ▸ Ideal.mem_span_singleton_self q
  apply hz
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  exact W.add_mem (W.mul_mem_right _ hq) (W.mul_mem_left _ hv)

/-- Order-3 hypersurface divisibility: if `W = ⟨q⟩` is prime and moves in `t`, and
`(pderiv t)^[k] f ∈ W` for all `k < n ≤ p7000`, then `q^n ∣ f`. -/
lemma hyper_pow6 {W : Ideal Jets6} {t : Fin 6} {q f : Jets6} {n : ℕ}
    (hp : W.IsPrime) (he : W = Ideal.span {q}) (ha : movingAt6 W t)
    (hn : n ≤ p7000) (hf : ∀ k < n, (MvPolynomial.pderiv t)^[k] f ∈ W) :
    q ^ n ∣ f := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have hd : q ^ n ∣ f := ih (by omega) (fun k hk => hf k (by omega))
    obtain ⟨u, hu⟩ := hd
    have hdu : q ∣ u := by
      rw [← Ideal.mem_span_singleton, ← he]
      have htop : (MvPolynomial.pderiv t)^[n] (q ^ n * u) ∈ W := by
        rw [← hu]; exact hf n (Nat.lt_succ_self n)
      have hiter_add : ∀ (m : ℕ) (a b : Jets6),
          (MvPolynomial.pderiv t)^[m] (a + b) =
            (MvPolynomial.pderiv t)^[m] a + (MvPolynomial.pderiv t)^[m] b := by
        intro m; induction m with
        | zero => intro a b; rfl
        | succ m ihm => intro a b; simp only [Function.iterate_succ_apply, map_add, ihm]
      -- Show `(pderiv t)^[n] (q^n * u) - n! * (pderiv t q)^n * u ∈ W` by induction on `n`!
      have hleib : ∀ (m : ℕ) (g : Jets6),
          (MvPolynomial.pderiv t)^[m] (q ^ m * g) -
            (m.factorial : Jets6) * (MvPolynomial.pderiv t q) ^ m * g ∈ W := by
        intro m
        induction m with
        | zero => intro g; simp [W.zero_mem]
        | succ m ihm =>
          intro g
          have h1 : MvPolynomial.pderiv t (q ^ (m + 1) * g) =
              q ^ m * ((m + 1 : Jets6) * MvPolynomial.pderiv t q * g) +
              q ^ (m + 1) * MvPolynomial.pderiv t g := by
            rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow]
            simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
            ring
          rw [Function.iterate_succ_apply, h1, hiter_add]
          have hqW : q ∈ W := he.symm ▸ Ideal.mem_span_singleton_self q
          -- Second term: `(pderiv t)^[m] (q^(m+1) * pderiv t g) ∈ W` because `q^(m+1)` always leaves a `q`!
          have hrem : ∀ (k : ℕ) (r : Jets6), k ≤ m → (MvPolynomial.pderiv t)^[k] (q ^ (k + 1) * r) ∈ W := by
            intro k
            induction k with
            | zero => intro r _; simpa using W.mul_mem_right r hqW
            | succ k ihk =>
              intro r hkm
              rw [Function.iterate_succ_apply, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow, hiter_add]
              simp only [Nat.add_sub_cancel]
              apply W.add_mem
              · rw [show (↑(k + 1 + 1) : Jets6) * q ^ (k + 1) * MvPolynomial.pderiv t q * r =
                    q ^ (k + 1) * (((k + 2 : ℕ) : Jets6) * MvPolynomial.pderiv t q * r) by push_cast; ring]
                exact ihk _ (by omega)
              · rw [show q ^ (k + 2) * MvPolynomial.pderiv t r =
                    q ^ (k + 1) * (q * MvPolynomial.pderiv t r) by ring]
                exact ihk _ (by omega)
          have h2 := hrem m (MvPolynomial.pderiv t g) le_rfl
          have h3 := ihm ((m + 1 : Jets6) * MvPolynomial.pderiv t q * g)
          have h4 : (m.factorial : Jets6) * MvPolynomial.pderiv t q ^ m *
              ((m + 1 : Jets6) * MvPolynomial.pderiv t q * g) =
              ((m + 1).factorial : Jets6) * MvPolynomial.pderiv t q ^ (m + 1) * g := by
            rw [Nat.factorial_succ, pow_succ]; push_cast; ring
          rw [h4] at h3
          have h5 := W.add_mem h3 h2
          convert h5 using 1
          ring
      have hsub := hleib n u
      have hprod : (n.factorial : Jets6) * (MvPolynomial.pderiv t q) ^ n * u ∈ W :=
        (W.sub_mem_iff_right htop).mp hsub
      have hfac_not : (n.factorial : Jets6) ∉ W := by
        have hndvd : ¬ p7000 ∣ n.factorial := by
          have hp_prime : Nat.Prime p7000 := Bezoutian3Cap7000.prime_p7000
          rw [hp_prime.dvd_factorial]
          omega
        have hchar : CharP BaseField p7000 := inferInstance
        have hne : (n.factorial : BaseField) ≠ 0 := by
          intro hz
          exact hndvd ((CharP.cast_eq_zero_iff BaseField p7000 n.factorial).mp hz)
        have hunit : IsUnit (n.factorial : Jets6) := by
          rw [← MvPolynomial.C_eq_natCast]
          exact (isUnit_iff_ne_zero.mpr hne).map MvPolynomial.C
        intro hm
        exact hp.ne_top (Ideal.eq_top_of_isUnit_mem W hm hunit)
      have hder_not : (MvPolynomial.pderiv t q) ^ n ∉ W := fun hm =>
        movingAt6_generator ha he (hp.mem_of_pow_mem n hm)
      have hleft_not : (n.factorial : Jets6) * (MvPolynomial.pderiv t q) ^ n ∉ W := fun hm =>
        (hp.mem_or_mem hm).elim hfac_not hder_not
      exact (hp.mem_or_mem hprod).resolve_left hleft_not
    obtain ⟨v, hv⟩ := hdu
    exact ⟨v, by rw [hu, hv, pow_succ]; ring⟩

lemma powCap6 {q f : Jets6} {n : ℕ} (h : q ^ n ∣ f) (hn : f ≠ 0) (t : Fin 6) :
    n * q.degreeOf t ≤ f.degreeOf t := by
  obtain ⟨z, rfl⟩ := h
  have hqn : q ^ n ≠ 0 := left_ne_zero_of_mul hn
  have hz : z ≠ 0 := right_ne_zero_of_mul hn
  have hq : q ≠ 0 ∨ n = 0 := by
    by_cases hn0 : n = 0
    · exact Or.inr hn0
    · exact Or.inl fun h0 => hqn (by rw [h0, zero_pow hn0])
  rcases hq with hq0 | rfl
  · rw [MvPolynomial.degreeOf_mul_eq hqn hz, MvPolynomial.degreeOf_pow_eq _ _ _ hq0]
    omega
  · simp

/-- `pack6 BaseField` support-monomial degree bounds from `Size6`. -/
lemma pack6_support_bounds {f : Poly6} {C : Cap5} {A₀ A₁ : ℕ}
    (hf : Size6 f (C, A₀) A₁) {m : Fin 6 →₀ ℕ} (hm : m ∈ (pack6 BaseField f).support) :
    m 5 ≤ A₁ ∧ m 4 ≤ A₀ ∧
    m 0 + m 1 + m 2 + m 3 ≤ C.1 ∧
    m 1 + 2 * m 2 + 3 * m 3 ≤ C.2.1 ∧
    m 2 ≤ C.2.2.1 ∧ m 3 ≤ C.2.2.2 := by
  rw [f.as_sum_range_C_mul_X_pow, map_sum] at hm
  obtain ⟨j, hj, hmj⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
  have hjle : j ≤ A₁ := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hf.1
  rw [map_mul, map_pow, pack6_C, pack6_X, MvPolynomial.X_pow_eq_monomial] at hmj
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hmj)
  have hb_eq : b = Finsupp.single (5 : Fin 6) j :=
    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)
  subst hb_eq
  rw [MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 5)] at ha
  obtain ⟨m5, hm5, rfl⟩ := Finset.mem_image.mp ha
  have hcap := hf.2 j m5 hm5
  have h5 : (Finsupp.mapDomain Fin.castSucc m5 + Finsupp.single (5 : Fin 6) j) 5 = j := by
    change emb56Exp m5 (Fin.last 5) + Finsupp.single (Fin.last 5) j (Fin.last 5) = j
    rw [emb56Exp_apply_last, Finsupp.single_eq_same, zero_add]
  have hcast (k : Fin 5) :
      (Finsupp.mapDomain Fin.castSucc m5 + Finsupp.single (5 : Fin 6) j) k.castSucc = m5 k := by
    change emb56Exp m5 k.castSucc + Finsupp.single (Fin.last 5) j k.castSucc = m5 k
    rw [emb56Exp_apply_castSucc, Finsupp.single_eq_of_ne (Fin.castSucc_ne_last k), add_zero]
  have h0 := hcast 0; have h1 := hcast 1; have h2 := hcast 2
  have h3 := hcast 3; have h4 := hcast 4
  exact ⟨by omega, by rw [show (4 : Fin 6) = (4 : Fin 5).castSucc from rfl, h4]; exact hcap.1,
    by rw [show (0 : Fin 6) = (0 : Fin 5).castSucc from rfl, show (1 : Fin 6) = (1 : Fin 5).castSucc from rfl,
           show (2 : Fin 6) = (2 : Fin 5).castSucc from rfl, show (3 : Fin 6) = (3 : Fin 5).castSucc from rfl,
           h0, h1, h2, h3]; exact hcap.2.1,
    by rw [show (1 : Fin 6) = (1 : Fin 5).castSucc from rfl,
           show (2 : Fin 6) = (2 : Fin 5).castSucc from rfl, show (3 : Fin 6) = (3 : Fin 5).castSucc from rfl,
           h1, h2, h3]; exact hcap.2.2.1,
    by rw [show (2 : Fin 6) = (2 : Fin 5).castSucc from rfl, h2]; exact hcap.2.2.2.1,
    by rw [show (3 : Fin 6) = (3 : Fin 5).castSucc from rfl, h3]; exact hcap.2.2.2.2⟩

lemma size6_of_pack6_bounds {f : Poly6} {C : Cap5} {A₀ A₁ : ℕ}
    (hb : ∀ m ∈ (pack6 BaseField f).support,
      m 5 ≤ A₁ ∧ m 4 ≤ A₀ ∧
      m 0 + m 1 + m 2 + m 3 ≤ C.1 ∧
      m 1 + 2 * m 2 + 3 * m 3 ≤ C.2.1 ∧
      m 2 ≤ C.2.2.1 ∧ m 3 ≤ C.2.2.2) :
    Size6 f (C, A₀) A₁ := by
  have hlast0 (m5 : Fin 5 →₀ ℕ) : Finsupp.mapDomain Fin.castSucc m5 (Fin.last 5) = 0 :=
    emb56Exp_apply_last m5
  have hcoeff_pack6 (g : Poly6) (j : ℕ) (m5 : Fin 5 →₀ ℕ) :
      (pack6 BaseField g).coeff (Finsupp.mapDomain Fin.castSucc m5 + Finsupp.single (5 : Fin 6) j) =
        (g.coeff j).coeff m5 := by
    induction g using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add (pack6 BaseField), Polynomial.coeff_add]
      change ((pack6 BaseField p).coeff + (pack6 BaseField q).coeff) _ =
        ((p.coeff j).coeff + (q.coeff j).coeff) m5
      rw [Finsupp.add_apply, Finsupp.add_apply, hp, hq]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, pack6_C, pack6_X,
        Polynomial.coeff_C_mul_X_pow, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial']
      have h5 : (Finsupp.mapDomain Fin.castSucc m5 + Finsupp.single (5 : Fin 6) j) 5 = j := by
        change emb56Exp m5 (Fin.last 5) + Finsupp.single (Fin.last 5) j (Fin.last 5) = j
        rw [emb56Exp_apply_last, Finsupp.single_eq_same, zero_add]
      by_cases hnj : j = n
      · subst hnj
        have hle : Finsupp.single (5 : Fin 6) j ≤
            Finsupp.mapDomain Fin.castSucc m5 + Finsupp.single (5 : Fin 6) j := le_add_self
        rw [ite_eq_left hle, ite_eq_left rfl]
        have hsub : Finsupp.mapDomain Fin.castSucc m5 + Finsupp.single (5 : Fin 6) j -
            Finsupp.single (5 : Fin 6) j = Finsupp.mapDomain Fin.castSucc m5 := by
          ext k; simp
        rw [hsub, mul_one, MvPolynomial.coeff_rename_mapDomain _ (Fin.castSucc_injective 5)]
      · rw [ite_eq_right hnj, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        split_ifs with hle
        · have hge : n ≤ j := by
            have := hle 5; rw [h5, Finsupp.single_eq_same] at this; exact this
          have hpos : 0 < j - n := by omega
          have hnotmem : Finsupp.mapDomain Fin.castSucc m5 + Finsupp.single (5 : Fin 6) j -
              Finsupp.single (5 : Fin 6) n ∉ (MvPolynomial.rename Fin.castSucc c).support := by
            rw [MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 5)]
            intro hmem
            obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hmem
            have h5s := congrArg (fun u : Fin 6 →₀ ℕ => u (Fin.last 5)) hs
            rw [hlast0 s] at h5s
            have hr : (Finsupp.mapDomain Fin.castSucc m5 + Finsupp.single (5 : Fin 6) j -
                Finsupp.single (5 : Fin 6) n) (Fin.last 5) = j - n := by
              change (Finsupp.mapDomain Fin.castSucc m5 + Finsupp.single (5 : Fin 6) j) 5 -
                Finsupp.single (5 : Fin 6) n 5 = j - n
              rw [h5, Finsupp.single_eq_same]
            rw [hr] at h5s
            omega
          rw [MvPolynomial.notMem_support_iff.mp hnotmem, zero_mul]
        · rfl
  constructor
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    ext m5
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, ← hcoeff_pack6 f j m5]
    by_contra hne
    have hmem : Finsupp.mapDomain Fin.castSucc m5 + Finsupp.single (5 : Fin 6) j ∈
        (pack6 BaseField f).support := MvPolynomial.mem_support_iff.mpr hne
    have h5le := (hb _ hmem).1
    have h5 : (Finsupp.mapDomain Fin.castSucc m5 + Finsupp.single (5 : Fin 6) j) 5 = j := by
      change emb56Exp m5 (Fin.last 5) + Finsupp.single (Fin.last 5) j (Fin.last 5) = j
      rw [emb56Exp_apply_last, Finsupp.single_eq_same, zero_add]
    omega
  · intro j m5 hm5
    have hmem : Finsupp.mapDomain Fin.castSucc m5 + Finsupp.single (5 : Fin 6) j ∈
        (pack6 BaseField f).support := by
      rw [MvPolynomial.mem_support_iff, hcoeff_pack6 f]
      exact MvPolynomial.mem_support_iff.mp hm5
    have hbm := hb _ hmem
    have hcast (k : Fin 5) :
        (Finsupp.mapDomain Fin.castSucc m5 + Finsupp.single (5 : Fin 6) j) k.castSucc = m5 k := by
      change emb56Exp m5 k.castSucc + Finsupp.single (Fin.last 5) j k.castSucc = m5 k
      rw [emb56Exp_apply_castSucc, Finsupp.single_eq_of_ne (Fin.castSucc_ne_last k), add_zero]
    have h0 := hcast 0; have h1 := hcast 1; have h2 := hcast 2
    have h3 := hcast 3; have h4 := hcast 4
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [← h4]; exact hbm.2.1
    · rw [← h0, ← h1, ← h2, ← h3]; exact hbm.2.2.1
    · rw [← h1, ← h2, ← h3]; exact hbm.2.2.2.1
    · rw [← h2]; exact hbm.2.2.2.2.1
    · rw [← h3]; exact hbm.2.2.2.2.2

lemma size6_zero (c : Class5) (b : ℕ) : Size6 0 c b :=
  ⟨by simp, fun _ => by simp [hasCap5_zero]⟩

lemma size6_add {f g : Poly6} {c : Class5} {b : ℕ} (hf : Size6 f c b) (hg : Size6 g c b) :
    Size6 (f + g) c b :=
  ⟨(Polynomial.natDegree_add_le f g).trans (max_le hf.1 hg.1),
   fun j => by rw [Polynomial.coeff_add]; exact hasCap5_add (hf.2 j) (hg.2 j)⟩

lemma size6_smul {f : Poly6} {c : Class5} {b : ℕ} (a : BaseField) (hf : Size6 f c b) :
    Size6 (Polynomial.C (MvPolynomial.C a) * f) c b :=
  ⟨(Polynomial.natDegree_C_mul_le _ _).trans hf.1,
   fun j => by rw [Polynomial.coeff_C_mul]; exact hasCap5_C_mul a (hf.2 j)⟩

lemma size6_mono {f : Poly6} {c1 c2 : Class5} {b1 b2 : ℕ}
    (hc : leClass5 c1 c2) (hb : b1 ≤ b2) (hf : Size6 f c1 b1) : Size6 f c2 b2 :=
  ⟨hf.1.trans hb, fun j => hasCap5_mono hc (hf.2 j)⟩

lemma pderiv_size6 {f : Poly6} {C : Cap5} {A₀ A₁ : ℕ}
    (hf : Size6 f (C, A₀) A₁) (t : Fin 6) :
    Size6 ((pack6 BaseField).symm (MvPolynomial.pderiv t (pack6 BaseField f))) (C, A₀) A₁ := by
  refine size6_of_pack6_bounds fun (m : Fin 6 →₀ ℕ) hm => ?_
  rw [AlgEquiv.apply_symm_apply] at hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  have hm' : m + Finsupp.single t 1 ∈ (pack6 BaseField f).support :=
    MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm)
  have hb := pack6_support_bounds hf hm'
  have hle (k : Fin 6) : m k ≤ (m + Finsupp.single t (1 : ℕ)) k := by simp
  exact ⟨(hle 5).trans hb.1, (hle 4).trans hb.2.1,
    by have := hle 0; have := hle 1; have := hle 2; have := hle 3; omega,
    by have := hle 1; have := hle 2; have := hle 3; omega,
    (hle 2).trans hb.2.2.2.2.1, (hle 3).trans hb.2.2.2.2.2⟩

lemma pderiv_size6_z {f : Poly6} {C : Cap5} {A₀ A₁ : ℕ} (hf : Size6 f (C, A₀) A₁) :
    Size6 ((pack6 BaseField).symm (MvPolynomial.pderiv (4 : Fin 6) (pack6 BaseField f))) (C, A₀ - 1) A₁ := by
  refine size6_of_pack6_bounds fun (m : Fin 6 →₀ ℕ) hm => ?_
  rw [AlgEquiv.apply_symm_apply, MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  have hm' : m + Finsupp.single (4 : Fin 6) 1 ∈ (pack6 BaseField f).support :=
    MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm)
  have hb := pack6_support_bounds hf hm'
  have h4 : (m + Finsupp.single (4 : Fin 6) (1 : ℕ)) 4 = m 4 + 1 := by simp
  have hle (k : Fin 6) : m k ≤ (m + Finsupp.single (4 : Fin 6) (1 : ℕ)) k := by simp
  exact ⟨(hle 5).trans hb.1, by omega,
    by have := hle 0; have := hle 1; have := hle 2; have := hle 3; omega,
    by have := hle 1; have := hle 2; have := hle 3; omega,
    (hle 2).trans hb.2.2.2.2.1, (hle 3).trans hb.2.2.2.2.2⟩

lemma pderiv_size6_v {f : Poly6} {C : Cap5} {A₀ A₁ : ℕ} (hf : Size6 f (C, A₀) A₁) :
    Size6 ((pack6 BaseField).symm (MvPolynomial.pderiv (5 : Fin 6) (pack6 BaseField f))) (C, A₀) (A₁ - 1) := by
  refine size6_of_pack6_bounds fun (m : Fin 6 →₀ ℕ) hm => ?_
  rw [AlgEquiv.apply_symm_apply, MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  have hm' : m + Finsupp.single (5 : Fin 6) 1 ∈ (pack6 BaseField f).support :=
    MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm)
  have hb := pack6_support_bounds hf hm'
  have h5 : (m + Finsupp.single (5 : Fin 6) (1 : ℕ)) 5 = m 5 + 1 := by simp
  have hle (k : Fin 6) : m k ≤ (m + Finsupp.single (5 : Fin 6) (1 : ℕ)) k := by simp
  exact ⟨by omega, (hle 4).trans hb.2.1,
    by have := hle 0; have := hle 1; have := hle 2; have := hle 3; omega,
    by have := hle 1; have := hle 2; have := hle 3; omega,
    (hle 2).trans hb.2.2.2.2.1, (hle 3).trans hb.2.2.2.2.2⟩

lemma mix6_size6 {f : Poly6} {C : Cap5} {A₀ A₁ : ℕ}
    (hf : Size6 f (C, A₀) A₁) (a b : ℕ) :
    Size6 ((pack6 BaseField).symm (mix6 a b (pack6 BaseField f))) (C, A₀ - a) (A₁ - b) := by
  induction b generalizing A₁ with
  | zero =>
    simp only [Nat.sub_zero]
    induction a generalizing A₀ with
    | zero => simpa [mix6] using hf
    | succ a iha =>
      have h1 := iha (A₀ := A₀) hf
      have h2 := pderiv_size6_z h1
      rw [AlgEquiv.apply_symm_apply, z_mix6] at h2
      simpa [Nat.sub_sub] using h2
  | succ b ihb =>
    have h1 := ihb (A₁ := A₁) hf
    have h2 := pderiv_size6_v h1
    rw [AlgEquiv.apply_symm_apply, v_mix6] at h2
    simpa [Nat.sub_sub] using h2

lemma hasseZ6_size6 {f : Poly6} {C : Cap5} {A₀ A₁ : ℕ}
    (hf : Size6 f (C, A₀) A₁) (r : ℕ) :
    Size6 (hasseZ6 r f) (C, A₀ - r) A₁ := by
  refine ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_, fun j => ?_⟩
  · rw [coeff_hasseZ6, Polynomial.coeff_eq_zero_of_natDegree_lt (hf.1.trans_lt hj)]
    ext m; simp [coeff_hasseZ5]
  · rw [coeff_hasseZ6]
    exact hasCap5_hasseZ5 (hf.2 j) r

lemma hasseV6_size6 {f : Poly6} {C : Cap5} {A₀ A₁ : ℕ}
    (hf : Size6 f (C, A₀) A₁) (r : ℕ) :
    Size6 (Polynomial.hasseDeriv r f) (C, A₀) (A₁ - r) := by
  have hdeg := hf.1
  refine ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_, fun j => ?_⟩
  · rw [Polynomial.hasseDeriv_coeff,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < j + r), mul_zero]
  · rw [Polynomial.hasseDeriv_coeff, show (((j + r).choose r : ℕ) : Poly5s) =
      MvPolynomial.C (((j + r).choose r : ℕ) : BaseField) by simp]
    exact hasCap5_C_mul _ (hf.2 (j + r))

lemma pack6_hasseZ6_iter (k : ℕ) (H : Poly6) :
    (k.factorial : Jets6) * pack6 BaseField (hasseZ6 k H) = mix6 k 0 (pack6 BaseField H) := by
  induction k generalizing H with
  | zero =>
    have h0 : hasseZ6 0 H = H := by
      ext j m; rw [coeff_hasseZ6, QuadJetBase.hasseZ5_zero]
    simp [h0, mix6]
  | succ k ih =>
    have hcomp : ((k + 1 : ℕ) : Poly6) * hasseZ6 (k + 1) H = hasseZ6 1 (hasseZ6 k H) := by
      ext j (m : Fin 5 →₀ ℕ)
      rw [show ((k + 1 : ℕ) : Poly6) = Polynomial.C (((k + 1 : ℕ) : Poly5s)) by simp,
        Polynomial.coeff_C_mul, coeff_hasseZ6, coeff_hasseZ6, coeff_hasseZ6]
      rw [show ((k + 1 : ℕ) : Poly5s) = MvPolynomial.C ((k + 1 : ℕ) : BaseField) by simp,
        MvPolynomial.coeff_C_mul, coeff_hasseZ5, coeff_hasseZ5, coeff_hasseZ5]
      have hadd : m + Finsupp.single (4 : Fin 5) 1 + Finsupp.single (4 : Fin 5) k =
          m + Finsupp.single (4 : Fin 5) (k + 1) := by
        ext i; fin_cases i <;> simp [Nat.add_assoc, Nat.add_comm]
      have h4 : (m + Finsupp.single (4 : Fin 5) (1 : ℕ)) 4 = m 4 + 1 := by simp
      rw [hadd, h4, Nat.choose_one_right]
      have hbin : (k + 1) * (m 4 + (k + 1)).choose (k + 1) =
          (m 4 + 1) * (m 4 + 1 + k).choose k := by
        have hs := Nat.choose_succ_right_eq (m 4 + k + 1) k
        have hsub : m 4 + k + 1 - k = m 4 + 1 := by omega
        have h1 : m 4 + k + 1 = m 4 + (k + 1) := by omega
        have h2 : m 4 + 1 + k = m 4 + k + 1 := by omega
        rw [hsub] at hs; rw [← h1, h2]; linarith
      have hidx : m 4 + (k + 1) = m 4 + k + 1 := by omega
      have hidx2 : m 4 + 1 + k = m 4 + k + 1 := by omega
      rw [hidx, hidx2] at hbin
      have hcast : (((k + 1) * (m 4 + k + 1).choose (k + 1) : ℕ) : BaseField) =
          (((m 4 + 1) * (m 4 + k + 1).choose k : ℕ) : BaseField) := congrArg Nat.cast hbin
      rw [hidx, hidx2]
      push_cast at hcast ⊢
      linear_combination hcast * (H.coeff j).coeff (m + Finsupp.single (4 : Fin 5) (k + 1))
    rw [← z_mix6, ← ih H, MvPolynomial.pderiv_mul,
      show MvPolynomial.pderiv (4 : Fin 6) (k.factorial : Jets6) = 0 by
        rw [← MvPolynomial.C_eq_natCast, MvPolynomial.pderiv_C],
      zero_mul, zero_add, pack6_hasseZ6_one, ← hcomp, map_mul, map_natCast, ← mul_assoc,
      ← Nat.cast_mul, Nat.factorial_succ, mul_comm (k + 1)]

lemma pack6_hasseV6_iter (k : ℕ) (H : Poly6) :
    (k.factorial : Jets6) * pack6 BaseField (Polynomial.hasseDeriv k H) =
      mix6 0 k (pack6 BaseField H) := by
  induction k generalizing H with
  | zero => simp [mix6]
  | succ k ih =>
    have hcomp : ((k + 1 : ℕ) : Poly6) * Polynomial.hasseDeriv (k + 1) H =
        Polynomial.hasseDeriv 1 (Polynomial.hasseDeriv k H) := by
      ext j m
      rw [show ((k + 1 : ℕ) : Poly6) = Polynomial.C (((k + 1 : ℕ) : Poly5s)) by simp,
        Polynomial.coeff_C_mul, Polynomial.hasseDeriv_coeff, Polynomial.hasseDeriv_coeff,
        Polynomial.hasseDeriv_coeff, Nat.choose_one_right]
      have hbin : (k + 1) * (j + (k + 1)).choose (k + 1) = (j + 1) * (j + 1 + k).choose k := by
        have hs := Nat.choose_succ_right_eq (j + k + 1) k
        have hsub : j + k + 1 - k = j + 1 := by omega
        have h1 : j + k + 1 = j + (k + 1) := by omega
        have h2 : j + 1 + k = j + k + 1 := by omega
        rw [hsub] at hs; rw [← h1, h2]; linarith
      have hcast : (((k + 1) * (j + (k + 1)).choose (k + 1) : ℕ) : Poly5s) =
          (((j + 1) * (j + 1 + k).choose k : ℕ) : Poly5s) := congrArg Nat.cast hbin
      have hidx : j + 1 + k = j + (k + 1) := by omega
      rw [hidx]
      have hpoly : ((k + 1 : ℕ) : Poly5s) * ((((j + (k + 1)).choose (k + 1) : ℕ) : Poly5s) * H.coeff (j + (k + 1))) =
          ((j + 1 : ℕ) : Poly5s) * ((((j + (k + 1)).choose k : ℕ) : Poly5s) * H.coeff (j + (k + 1))) := by
        rw [← mul_assoc, ← mul_assoc]
        congr 1
        rw [← Nat.cast_mul, ← Nat.cast_mul, hbin, hidx]
      rw [hpoly]
    rw [← v_mix6, ← ih H, MvPolynomial.pderiv_mul,
      show MvPolynomial.pderiv (5 : Fin 6) (k.factorial : Jets6) = 0 by
        rw [← MvPolynomial.C_eq_natCast, MvPolynomial.pderiv_C],
      zero_mul, zero_add, pack6_hasseV6_one, ← hcomp, map_mul, map_natCast, ← mul_assoc,
      ← Nat.cast_mul, Nat.factorial_succ, mul_comm (k + 1)]

lemma dense6_mono_m {h A_fam : ℕ} {u del} {M : P1.ModelAt h u del} {Γ : Finset K}
    {F : P1.FamilyAt A_fam M Γ} {A : Finset K} {C : Class5} {b e m1 m2 : ℕ}
    (hm : m1 ≤ m2) : dense6 M F A C b e m2 ⊆ dense6 M F A C b e m1 :=
  fun _ hf => ⟨hf.1, fun γ hγ w hw => hf.2 γ hγ w (hw.trans hm)⟩

lemma dense6_mono_A {h A_fam : ℕ} {u del} {M : P1.ModelAt h u del} {Γ : Finset K}
    {F : P1.FamilyAt A_fam M Γ} {A1 A2 : Finset K} {C : Class5} {b e m : ℕ}
    (hA : A1 ⊆ A2) : dense6 M F A2 C b e m ⊆ dense6 M F A1 C b e m :=
  fun _ hf => ⟨hf.1, fun γ hγ => hf.2 γ (hA hγ)⟩

lemma dense6_mono_cap {h A_fam : ℕ} {u del} {M : P1.ModelAt h u del} {Γ : Finset K}
    {F : P1.FamilyAt A_fam M Γ} {A : Finset K} {C1 C2 : Class5} {b1 b2 e m : ℕ}
    (hC : leClass5 C1 C2) (hb : b1 ≤ b2) :
    dense6 M F A C1 b1 e m ⊆ dense6 M F A C2 b2 e m :=
  fun _ hf => ⟨size6_mono hC hb hf.1, hf.2⟩

lemma dense6_zero {h A_fam : ℕ} {u del} {M : P1.ModelAt h u del} {Γ : Finset K}
    {F : P1.FamilyAt A_fam M Γ} {A : Finset K} {C : Class5} {b e m : ℕ} :
    (0 : Poly6) ∈ dense6 M F A C b e m :=
  ⟨size6_zero C b, fun _ _ w _ => by
    rw [map_zero, QuadSubT.iterateD6_zero]; exact Ideal.zero_mem _⟩

lemma iterateD6_add (w : List (Fin 6)) (p q : Jets6) :
    iterateD6 w (p + q) = iterateD6 w p + iterateD6 w q := by
  induction w with
  | nil => rfl
  | cons t w ih => simp [iterateD6, ih]

lemma iterateD6_smul (w : List (Fin 6)) (a : BaseField) (p : Jets6) :
    iterateD6 w (MvPolynomial.C a * p) = MvPolynomial.C a * iterateD6 w p := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    simp [iterateD6, ih]

lemma dense6_add {h A_fam : ℕ} {u del} {M : P1.ModelAt h u del} {Γ : Finset K}
    {F : P1.FamilyAt A_fam M Γ} {A : Finset K} {C : Class5} {b e m : ℕ} {f g : Poly6}
    (hf : f ∈ dense6 M F A C b e m) (hg : g ∈ dense6 M F A C b e m) :
    f + g ∈ dense6 M F A C b e m :=
  ⟨size6_add hf.1 hg.1, fun γ hγ w hw => by
    rw [map_add, iterateD6_add]; exact Ideal.add_mem _ (hf.2 γ hγ w hw) (hg.2 γ hγ w hw)⟩

lemma dense6_smul {h A_fam : ℕ} {u del} {M : P1.ModelAt h u del} {Γ : Finset K}
    {F : P1.FamilyAt A_fam M Γ} {A : Finset K} {C : Class5} {b e m : ℕ} {f : Poly6}
    (a : BaseField) (hf : f ∈ dense6 M F A C b e m) :
    Polynomial.C (MvPolynomial.C a) * f ∈ dense6 M F A C b e m :=
  ⟨size6_smul a hf.1, fun γ hγ w hw => by
    rw [map_mul, pack6_C, MvPolynomial.rename_C, iterateD6_smul]
    exact Ideal.mul_mem_left _ _ (hf.2 γ hγ w hw)⟩

lemma dense6_pderiv {h A_fam : ℕ} {u del} {M : P1.ModelAt h u del} {Γ : Finset K}
    {F : P1.FamilyAt A_fam M Γ} {A : Finset K} {C : Class5} {b e m : ℕ} {f : Poly6}
    (hf : f ∈ dense6 M F A C b e m) (t : Fin 6) (hm : stepWt6 e t ≤ m) :
    (pack6 BaseField).symm (MvPolynomial.pderiv t (pack6 BaseField f)) ∈
      dense6 M F A C b e (m - stepWt6 e t) := by
  refine ⟨pderiv_size6 hf.1 t, fun γ hγ w hw => ?_⟩
  rw [AlgEquiv.apply_symm_apply]
  have hw' : wordWt6 e (w ++ [t]) ≤ m := by
    have hstep : wordWt6 e (w ++ [t]) = wordWt6 e w + stepWt6 e t := by
      rw [wordWt6_append]; simp [wordWt6]
    omega
  have := hf.2 γ hγ (w ++ [t]) hw'
  rwa [iterateD6_append, iterateD6, iterateD6] at this

lemma dense6_pderiv_of_le {h A_fam : ℕ} {u del} {M : P1.ModelAt h u del} {Γ : Finset K}
    {F : P1.FamilyAt A_fam M Γ} {A : Finset K} {C : Class5} {b e m n : ℕ} {f : Poly6}
    (hf : f ∈ dense6 M F A C b e m) (t : Fin 6) (hn : n + stepWt6 e t ≤ m) :
    (pack6 BaseField).symm (MvPolynomial.pderiv t (pack6 BaseField f)) ∈
      dense6 M F A C b e n := by
  refine ⟨pderiv_size6 hf.1 t, fun γ hγ w hw => ?_⟩
  rw [AlgEquiv.apply_symm_apply]
  have hw' : wordWt6 e (w ++ [t]) ≤ m := by
    have hstep : wordWt6 e (w ++ [t]) = wordWt6 e w + stepWt6 e t := by
      rw [wordWt6_append]; simp [wordWt6]
    omega
  have := hf.2 γ hγ (w ++ [t]) hw'
  rwa [iterateD6_append, iterateD6, iterateD6] at this

lemma dense6_mix6 {h A_fam : ℕ} {u del} {M : P1.ModelAt h u del} {Γ : Finset K}
    {F : P1.FamilyAt A_fam M Γ} {A : Finset K} {C : Cap5} {A₀ A₁ e m n a b : ℕ} {f : Poly6}
    (hf : f ∈ dense6 M F A (C, A₀) A₁ e m) (hn : n + a + b ≤ m) :
    (pack6 BaseField).symm (mix6 a b (pack6 BaseField f)) ∈
      dense6 M F A (C, A₀) A₁ e n := by
  induction b generalizing n with
  | zero =>
    induction a generalizing n with
    | zero => simpa [mix6] using dense6_mono_m (by omega) hf
    | succ a iha =>
      have h1 := iha (n := n + 1) (by omega)
      have h2 := dense6_pderiv_of_le h1 (4 : Fin 6) (n := n) (by simp [stepWt6])
      rw [AlgEquiv.apply_symm_apply, z_mix6] at h2
      exact h2
  | succ b ihb =>
    have h1 := ihb (n := n + 1) (by omega)
    have h2 := dense6_pderiv_of_le h1 (5 : Fin 6) (n := n) (by simp [stepWt6])
    rw [AlgEquiv.apply_symm_apply, v_mix6] at h2
    exact h2

/-- Weighted derivative vanishing of order `m` in `Jets6` modulo an ideal `J`. -/
def high6 (J : Ideal Jets6) (e m : ℕ) (p : Jets6) : Prop :=
  ∀ w : List (Fin 6), wordWt6 e w < m → iterateD6 w p ∈ J

lemma stepWt6_pos {e : ℕ} (he : 0 < e) (t : Fin 6) : 0 < stepWt6 e t := by
  unfold stepWt6; split <;> omega

lemma high6_step {J : Ideal Jets6} {e m : ℕ} {x : Jets6} (h : high6 J e m x) (i : Fin 6) :
    high6 J e (m - stepWt6 e i) (MvPolynomial.pderiv i x) := by
  intro w hw
  have hc := h (w ++ [i]) (by rw [wordWt6_append]; simp [wordWt6] at hw ⊢; omega)
  rwa [iterateD6_append, iterateD6, iterateD6] at hc

lemma high6_here {J : Ideal Jets6} {e m : ℕ} {x : Jets6} (h : high6 J e m x) (hm : 0 < m) :
    x ∈ J := h [] hm

lemma high6_first {J : Ideal Jets6} {e : ℕ} (he : 0 < e) {x : Jets6} (hx : x ∈ J) :
    high6 J e 1 x := by
  rintro (_ | ⟨i, w⟩) hw
  · exact hx
  · have hp := stepWt6_pos he i
    simp only [wordWt6, List.map_cons, List.sum_cons] at hw
    omega

lemma high6_diff {J : Ideal Jets6} {e : ℕ} (he : 0 < e) (w : List (Fin 6)) {x : Jets6}
    (hx : high6 J e (wordWt6 e w) x) (y : Jets6) :
    iterateD6 w (y * x) - y * iterateD6 w x ∈ J := by
  induction w using List.reverseRecOn generalizing x y with
  | nil => simp [iterateD6]
  | append_singleton w i ih =>
    have hi := stepWt6_pos he i
    have ht : wordWt6 e (w ++ [i]) = wordWt6 e w + stepWt6 e i := by
      rw [wordWt6_append]; simp [wordWt6]
    have hw : high6 J e (wordWt6 e w) x := fun v hv => hx v (by omega)
    have ha := high6_step hx i
    rw [ht, Nat.add_sub_cancel] at ha
    have hh := ih hw (MvPolynomial.pderiv i y)
    have h0 := J.add_mem hh (J.mul_mem_left (MvPolynomial.pderiv i y) (hx w (by omega)))
    rw [sub_add_cancel] at h0
    rw [iterateD6_append, iterateD6_append, iterateD6, iterateD6, iterateD6, iterateD6,
      MvPolynomial.pderiv_mul, iterateD6_add, add_sub_assoc]
    exact J.add_mem h0 (ih ha y)

lemma high6_mul {J : Ideal Jets6} {e m : ℕ} {x : Jets6}
    (h : high6 J e m x) (he : 0 < e) (y : Jets6) : high6 J e m (y * x) := by
  intro w hw
  exact (J.sub_mem_iff_left (J.mul_mem_left y (h w hw))).mp
    (high6_diff he w (fun u hu => h u (hu.trans hw)) y)

lemma high6_cancel {J : Ideal Jets6} {e m : ℕ} {x y : Jets6}
    (h : high6 J e m (y * x)) (he : 0 < e) (hp : J.IsPrime) (hy : y ∉ J) :
    high6 J e m x := by
  suffices ∀ n ≤ m, high6 J e n x from this m le_rfl
  intro n
  induction n with
  | zero => intro _ _ hw; omega
  | succ n ih =>
    intro hn w hw
    have h1 := high6_diff (x := x) he w (fun u hu => ih (by omega) u (by omega)) y
    have h2 := (J.sub_mem_iff_right (h w (by omega))).mp h1
    exact (hp.mem_or_mem h2).resolve_left hy

lemma high6_pow {J : Ideal Jets6} {e : ℕ} (he : 0 < e) {x : Jets6} (hx : x ∈ J) (n : ℕ) :
    high6 J e n (x ^ n) := by
  induction n with
  | zero => intro _ hw; omega
  | succ n ih =>
    intro w hw
    have h1 := high6_diff (x := x ^ n) he w (fun u hu => ih u (by omega)) x
    rw [pow_succ']
    exact (J.sub_mem_iff_left (J.mul_mem_right _ hx)).mp h1

/-- Base-locus predicate on `Poly6`: every element of `U ⊆ Poly6` lies in `P`. -/
def baseOf6 (U : Set Poly6) (P : Ideal Poly6) : Prop :=
  ∀ a ∈ U, a ∈ P

lemma baseOf6_mono {U V : Set Poly6} {P : Ideal Poly6} (h : U ⊆ V) (hb : baseOf6 V P) :
    baseOf6 U P := fun a ha => hb a (h ha)

lemma baseOf6_up {U : Set Poly6} {P Q : Ideal Poly6} (h : P ≤ Q) (hb : baseOf6 U P) :
    baseOf6 U Q := fun a ha => h (hb a ha)

/-! ### Section 3: `Poly6 <-> Poly5` Contraction Bridge (`comap56`, `SubTReady6`) -/

/-- Contraction of a `Poly6` ideal to `Poly5` along `embPoly56` (forgetting `W = X 3`). -/
def comap56 (W : Ideal Poly6) : Ideal Poly5 :=
  W.comap embPoly56.toRingHom

lemma comap56_isPrime {W : Ideal Poly6} (hp : W.IsPrime) : (comap56 W).IsPrime :=
  Ideal.IsPrime.comap embPoly56.toRingHom

lemma liftIdeal_comap56 (W : Ideal Poly6) :
    liftIdeal (comap56 W) = (liftIdeal6 W).comap embJets56.toRingHom := by
  ext q
  obtain ⟨f, rfl⟩ := (pack BaseField).surjective q
  rw [liftIdeal, mem_pack, Ideal.mem_comap, comap56, Ideal.mem_comap,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    ← pack6_embPoly56, mem_pack6]

section Comap56Bridge
set_option synthInstance.maxHeartbeats 120000

private lemma trdeg_le_add_one_of_adjoin_one {k S T : Type} [Field k] [CommRing S] [CommRing T]
    [IsDomain S] [IsDomain T] [Algebra k S] [Algebra k T]
    {d1 d2 : ℕ} (h1 : Algebra.trdeg k S = (d1 : Cardinal)) (h2 : Algebra.trdeg k T = (d2 : Cardinal))
    (ι : S →ₐ[k] T) (hι : Function.Injective ι) (x : T)
    (hgen : ∀ t : T, ∃ l : List (S × ℕ), (l.map fun p => ι p.1 * x ^ p.2).sum = t) :
    d2 ≤ d1 + 1 := by
  let _ : Algebra S T := ι.toRingHom.toAlgebra
  have : IsScalarTower k S T := IsScalarTower.of_algebraMap_eq fun c => (ι.commutes c).symm
  have : FaithfulSMul S T := (faithfulSMul_iff_algebraMap_injective S T).mpr hι
  have hmem_all : ∀ t : T, t ∈ Algebra.adjoin S ({x} : Set T) := by
    intro t
    obtain ⟨l, rfl⟩ := hgen t
    induction l with
    | nil => exact Subalgebra.zero_mem _
    | cons p l ih =>
      rw [List.map_cons, List.sum_cons]
      exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ p.1)
        (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton x)) p.2)) ih
  have : Algebra.IsAlgebraic (Algebra.adjoin S ({x} : Set T)) T :=
    ⟨fun y => isAlgebraic_algebraMap (⟨y, hmem_all y⟩ : Algebra.adjoin S ({x} : Set T))⟩
  have hle1 : Algebra.trdeg S T ≤ 1 := by
    have hcard := Algebra.IsAlgebraic.trdeg_le_cardinalMk S ({x} : Set T) (A := T)
    simpa [Cardinal.mk_singleton] using hcard
  have hadd := trdeg_add_eq k S (A := T)
  rw [h1, h2] at hadd
  have hle : ((d2 : ℕ) : Cardinal) ≤ ((d1 + 1 : ℕ) : Cardinal) := by
    rw [← hadd, Nat.cast_add, Nat.cast_one]
    exact add_le_add le_rfl hle1
  exact Nat.cast_le.mp hle

private lemma dim6_comap_embJets56_bounds {P5 : Ideal Jets5} {P6 : Ideal Jets6}
    (hP5 : P5.IsPrime) (hP6 : P6.IsPrime) (hP5_eq : P5 = P6.comap embJets56.toRingHom) :
    (MvPolynomial.affineHilbertPolynomial P5).natDegree ≤ dim6 P6 ∧
    dim6 P6 ≤ (MvPolynomial.affineHilbertPolynomial P5).natDegree + 1 := by
  have : IsDomain (Jets6 ⧸ P6) := Ideal.Quotient.isDomain P6
  have : IsDomain (Jets5 ⧸ P5) := Ideal.Quotient.isDomain P5
  let ι : (Jets5 ⧸ P5) →ₐ[BaseField] (Jets6 ⧸ P6) :=
    Ideal.Quotient.liftₐ P5 ((Ideal.Quotient.mkₐ BaseField P6).comp embJets56) fun f hf => by
      rw [hP5_eq] at hf
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hf
  have hι_inj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk P6 (embJets56 f) = 0 at hx
    rw [Ideal.Quotient.eq_zero_iff_mem] at hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hP5_eq.symm ▸ hx)
  have hle1 : (MvPolynomial.affineHilbertPolynomial P5).natDegree ≤ dim6 P6 :=
    MvPolynomial.natDegree_affineHilbertPolynomial_le_of_injective ι hι_inj
  have hsum_mul : ∀ (l : List (Jets6 ⧸ P6)) (r : Jets6 ⧸ P6),
      l.sum * r = (l.map (· * r)).sum := by
    intro l r
    induction l with
    | nil => simp
    | cons a l ih => simp [add_mul, ih]
  have hgen : ∀ q : Jets6 ⧸ P6,
      ∃ l : List ((Jets5 ⧸ P5) × ℕ), (l.map fun p => ι p.1 * genMv P6 3 ^ p.2).sum = q := by
    intro q
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    induction f using MvPolynomial.induction_on with
    | C c =>
      refine ⟨[(Ideal.Quotient.mk P5 (MvPolynomial.C c), 0)], ?_⟩
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pow_zero, mul_one, add_zero]
      change Ideal.Quotient.mk P6 (embJets56 (MvPolynomial.C c)) = Ideal.Quotient.mk P6 (MvPolynomial.C c)
      simp [embJets56]
    | add a b ha hb =>
      obtain ⟨la, hla⟩ := ha; obtain ⟨lb, hlb⟩ := hb
      exact ⟨la ++ lb, by rw [List.map_append, List.sum_append, hla, hlb, map_add]⟩
    | mul_X a k ha =>
      obtain ⟨la, hla⟩ := ha
      by_cases hk : k = 3
      · subst hk
        refine ⟨la.map fun p => (p.1, p.2 + 1), ?_⟩
        rw [List.map_map, map_mul, ← hla, hsum_mul, List.map_map]
        congr 1; apply List.map_congr_left; intro p _
        simp only [Function.comp_apply, pow_succ, mul_assoc]; rfl
      · obtain ⟨j, hj⟩ : ∃ j : Fin 5, embCoord56 j = k := by
          fin_cases k
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact (hk rfl).elim
          · exact ⟨3, rfl⟩
          · exact ⟨4, rfl⟩
        refine ⟨la.map fun p => (p.1 * Ideal.Quotient.mk P5 (MvPolynomial.X j), p.2), ?_⟩
        have hXj : ι (Ideal.Quotient.mk P5 (MvPolynomial.X j)) = Ideal.Quotient.mk P6 (MvPolynomial.X k) := by
          change Ideal.Quotient.mk P6 (embJets56 (MvPolynomial.X j)) = Ideal.Quotient.mk P6 (MvPolynomial.X k)
          simp [embJets56, hj]
        rw [List.map_map, map_mul, ← hla, hsum_mul, List.map_map]
        congr 1; apply List.map_congr_left; intro p _
        simp only [Function.comp_apply, map_mul, hXj]
        ring
  exact ⟨hle1, trdeg_le_add_one_of_adjoin_one (trdeg_mv hP5) (trdeg_mv hP6) ι hι_inj (genMv P6 3) hgen⟩

/-- Exact transcendence-degree / dimension bounds under `comap56`:
for every prime `W : Ideal Poly6`, `d5 (comap56 W) ≤ d6 W ≤ d5 (comap56 W) + 1`. -/
theorem d5_comap56_bounds {W : Ideal Poly6} (hp : W.IsPrime) :
    d5 (comap56 W) ≤ d6 W ∧ d6 W ≤ d5 (comap56 W) + 1 := by
  have hW5 : (comap56 W).IsPrime := comap56_isPrime hp
  exact dim6_comap_embJets56_bounds (Ideal.map_isPrime_of_equiv (pack BaseField).toRingEquiv)
    (liftIdeal6_isPrime hp) (liftIdeal_comap56 W)

/-- Exact `W`-cylinder characterization: if `d6 W = d5 (comap56 W) + 1`, then
`liftIdeal6 W = (liftIdeal (comap56 W)).map embJets56.toRingHom` (and `W = (comap56 W).map embPoly56`). -/
theorem comap56_cylinder_of_dim_succ {W : Ideal Poly6} (hp : W.IsPrime)
    (hdim : d6 W = d5 (comap56 W) + 1) :
    liftIdeal6 W = (liftIdeal (comap56 W)).map embJets56.toRingHom ∧
    W = (comap56 W).map embPoly56.toRingHom := by
  set P6 := liftIdeal6 W
  set P5 := liftIdeal (comap56 W)
  have hW5 : (comap56 W).IsPrime := comap56_isPrime hp
  have hP6 : P6.IsPrime := liftIdeal6_isPrime hp
  have hP5 : P5.IsPrime := Ideal.map_isPrime_of_equiv (pack BaseField).toRingEquiv
  have hP5_eq : P5 = P6.comap embJets56.toRingHom := liftIdeal_comap56 W
  -- Identify `Jets6 ≃ₐ[BaseField] Polynomial Jets5` sending `X 3 ↦ Polynomial.X`, `embCoord56 j ↦ C (X j)`.
  let e56 : Jets6 ≃ₐ[BaseField] Polynomial Jets5 :=
    AlgEquiv.ofAlgHom
      (MvPolynomial.aeval ![Polynomial.C (MvPolynomial.X 0), Polynomial.C (MvPolynomial.X 1),
        Polynomial.C (MvPolynomial.X 2), Polynomial.X, Polynomial.C (MvPolynomial.X 3),
        Polynomial.C (MvPolynomial.X 4)])
      (Polynomial.eval₂AlgHom embJets56 (MvPolynomial.X (3 : Fin 6)) (fun _ => Commute.all _ _))
      (by
        apply Polynomial.algHom_ext'
        · apply MvPolynomial.algHom_ext; intro j; fin_cases j <;> simp [embJets56]
        · simp)
      (by
        apply MvPolynomial.algHom_ext; intro k; fin_cases k <;> simp [embJets56])
  have he56_emb : ∀ f : Jets5, e56 (embJets56 f) = Polynomial.C f := fun f => by
    induction f using MvPolynomial.induction_on with
    | C c => simp [e56, embJets56]
    | add a b ha hb => rw [map_add, map_add, ha, hb, Polynomial.C_add]
    | mul_X a j ha =>
      rw [map_mul, map_mul, ha, Polynomial.C_mul]
      congr 1; fin_cases j <;> simp [e56, embJets56]
  have he56_X3 : e56 (MvPolynomial.X (3 : Fin 6)) = Polynomial.X := by simp [e56]
  have hmap_eq : (P5.map embJets56.toRingHom).map e56.toRingHom = P5.map Polynomial.C := by
    rw [Ideal.map_map]
    have hcomp : e56.toRingHom.comp embJets56.toRingHom = Polynomial.C :=
      RingHom.ext fun f => he56_emb f
    rw [hcomp]
  have : IsDomain (Jets5 ⧸ P5) := Ideal.Quotient.isDomain P5
  have hker_C : RingHom.ker (Polynomial.mapRingHom (Ideal.Quotient.mk P5)) =
      P5.map Polynomial.C := by
    ext p
    rw [RingHom.mem_ker, Polynomial.coe_mapRingHom]
    constructor
    · intro h
      rw [p.as_sum_range_C_mul_X_pow]
      refine Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ ?_
      apply Ideal.mem_map_of_mem
      have hk := congrArg (fun q : Polynomial (Jets5 ⧸ P5) => q.coeff k) h
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hk
      exact Ideal.Quotient.eq_zero_iff_mem.mp hk
    · intro hp_mem
      have hcoeff : ∀ q ∈ P5.map (Polynomial.C : Jets5 →+* Polynomial Jets5), ∀ k, q.coeff k ∈ P5 := by
        intro q hq
        refine Submodule.span_induction ?_ (fun _ => by simp) (fun _ _ _ _ hx hy k => by
          rw [Polynomial.coeff_add]; exact P5.add_mem (hx k) (hy k)) (fun a b _ hb k => ?_) hq
        · rintro _ ⟨r, hr, rfl⟩ k
          rw [Polynomial.coeff_C]; split_ifs
          · exact hr
          · exact P5.zero_mem
        · rw [smul_eq_mul, Polynomial.coeff_mul]
          exact P5.sum_mem fun uv _ => P5.mul_mem_left _ (hb uv.2)
      ext k
      rw [Polynomial.coeff_map, Polynomial.coeff_zero, Ideal.Quotient.eq_zero_iff_mem]
      exact hcoeff p hp_mem k
  have hC_prime : (P5.map (Polynomial.C : Jets5 →+* Polynomial Jets5)).IsPrime := by
    rw [← hker_C]; exact RingHom.ker_isPrime _
  have hmap_isPrime : (P5.map embJets56.toRingHom).IsPrime := by
    have hback := Ideal.IsPrime.comap e56.toRingHom (hK := hC_prime)
    rw [← hmap_eq, Ideal.comap_map_of_bijective e56.toRingHom e56.bijective] at hback
    exact hback
  have hle : P5.map embJets56.toRingHom ≤ P6 := Ideal.map_le_iff_le_comap.mpr hP5_eq.le
  -- Compute `dim6 (P5.map embJets56) = d5 (comap56 W) + 1` by cutting with `X 3 ∉ P5.map embJets56`!
  have hX3_not : MvPolynomial.X (3 : Fin 6) ∉ P5.map embJets56.toRingHom := by
    intro hmem
    have hmemC : Polynomial.X ∈ P5.map (Polynomial.C : Jets5 →+* Polynomial Jets5) := by
      rw [← he56_X3, ← hmap_eq]; exact Ideal.mem_map_of_mem _ hmem
    rw [← hker_C, RingHom.mem_ker, Polynomial.coe_mapRingHom] at hmemC
    have h1 := congrArg (fun p : Polynomial (Jets5 ⧸ P5) => p.coeff 1) hmemC
    rw [Polynomial.coeff_map, Polynomial.coeff_X_one, Polynomial.coeff_zero, map_one] at h1
    exact one_ne_zero h1
  let ev0 : Jets6 →ₐ[BaseField] (Jets5 ⧸ P5) :=
    ((Ideal.Quotient.mkₐ BaseField P5).comp (Polynomial.eval₂AlgHom (AlgHom.id BaseField Jets5) 0
      (fun _ => Commute.all _ _))).comp e56.toAlgHom
  have hev0_surj : Function.Surjective ev0 := by
    intro y
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨embJets56 f, ?_⟩
    simp [ev0, he56_emb]
  have hev0_ker : RingHom.ker ev0.toRingHom = P5.map embJets56.toRingHom ⊔ Ideal.span {MvPolynomial.X (3 : Fin 6)} := by
    apply le_antisymm
    · intro q hq
      have hsub : e56 q - Polynomial.C (Polynomial.eval 0 (e56 q)) ∈ Ideal.span {Polynomial.X} :=
        Ideal.mem_span_singleton.mpr (by simpa using Polynomial.X_sub_C_dvd_sub_C_eval (p := e56 q) (a := (0 : Jets5)))
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hsub
      have h0mem : Polynomial.eval 0 (e56 q) ∈ P5 := by
        rw [RingHom.mem_ker] at hq
        exact Ideal.Quotient.eq_zero_iff_mem.mp hq
      have hq_eq : q = embJets56 (Polynomial.eval 0 (e56 q)) + MvPolynomial.X 3 * e56.symm r := by
        apply e56.injective
        rw [map_add, he56_emb, map_mul, he56_X3, AlgEquiv.apply_symm_apply]
        linear_combination hr
      rw [hq_eq]
      exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ h0mem))
        (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨e56.symm r, rfl⟩))
    · refine sup_le (Ideal.map_le_iff_le_comap.mpr fun f hf => ?_)
        ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
      · rw [Ideal.mem_comap, RingHom.mem_ker]
        change Ideal.Quotient.mk P5 (Polynomial.eval 0 (e56 (embJets56 f))) = 0
        rw [he56_emb, Polynomial.eval_C]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hf
      · rw [RingHom.mem_ker]
        change Ideal.Quotient.mk P5 (Polynomial.eval 0 (e56 (MvPolynomial.X 3))) = 0
        rw [he56_X3, Polynomial.eval_X, map_zero]
  have hcut_prime : (P5.map embJets56.toRingHom ⊔ Ideal.span {MvPolynomial.X (3 : Fin 6)}).IsPrime := by
    rw [← hev0_ker]; exact RingHom.ker_isPrime _
  have hcut_min : (P5.map embJets56.toRingHom ⊔ Ideal.span {MvPolynomial.X (3 : Fin 6)}).IsMinimalPrime
      (P5.map embJets56.toRingHom ⊔ Ideal.span {MvPolynomial.X (3 : Fin 6)}) :=
    ⟨⟨hcut_prime, le_rfl⟩, fun _ h _ => h.2⟩
  have hcut_dim : dim6 (P5.map embJets56.toRingHom ⊔ Ideal.span {MvPolynomial.X (3 : Fin 6)}) = d5 (comap56 W) := by
    let eQ := Ideal.quotientKerAlgEquivOfSurjective hev0_surj
    unfold dim6 d5
    rw [← hev0_ker]
    exact le_antisymm
      (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_injective eQ.toAlgHom eQ.injective)
      (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_injective eQ.symm.toAlgHom eQ.symm.injective)
  have hmap_dim : dim6 (P5.map embJets56.toRingHom) = d5 (comap56 W) + 1 := by
    rw [← next_dim6_jets hmap_isPrime hX3_not hcut_min, hcut_dim]
  have hEq6 : P6 = P5.map embJets56.toRingHom := by
    by_contra hne
    have hlt := strict_dim6_jets hmap_isPrime hP6 (lt_of_le_of_ne hle (Ne.symm hne))
    change d6 W < dim6 (P5.map embJets56.toRingHom) at hlt
    omega
  refine ⟨hEq6, ?_⟩
  ext f
  rw [← mem_pack6]
  change pack6 BaseField f ∈ P6 ↔ f ∈ (comap56 W).map embPoly56.toRingHom
  rw [hEq6]
  have hmap_poly : liftIdeal6 ((comap56 W).map embPoly56.toRingHom) = P5.map embJets56.toRingHom := by
    change ((comap56 W).map embPoly56.toRingHom).map (pack6 BaseField).toRingHom =
      ((comap56 W).map (pack BaseField).toRingHom).map embJets56.toRingHom
    rw [Ideal.map_map, Ideal.map_map]
    congr 1
    exact RingHom.ext fun g => pack6_embPoly56 g
  rw [← hmap_poly, mem_pack6]

end Comap56Bridge

lemma d5_comap56_of_d6_four {W : Ideal Poly6} (hp : W.IsPrime) (h4 : d6 W = 4) :
    d5 (comap56 W) = 3 ∨ d5 (comap56 W) = 4 := by
  have ⟨h1, h2⟩ := d5_comap56_bounds hp
  omega

lemma d5_comap56_of_d6_three {W : Ideal Poly6} (hp : W.IsPrime) (h3 : d6 W = 3) :
    d5 (comap56 W) = 2 ∨ d5 (comap56 W) = 3 := by
  have ⟨h1, h2⟩ := d5_comap56_bounds hp
  omega

lemma movingAt_comap56_imp {W : Ideal Poly6} {t : Fin 5}
    (hm : movingAt (liftIdeal (comap56 W)) t) :
    movingAt6 (liftIdeal6 W) (embCoord56 t) := by
  obtain ⟨f, hf, hnot⟩ := hm
  rw [liftIdeal_comap56] at hf hnot
  refine ⟨embJets56 f, hf, ?_⟩
  rw [pderiv_embJets56]
  exact hnot

lemma axes_comap56_imp {W : Ideal Poly6} {x y : Jets5}
    (hp : W.IsPrime) (ha : Axes (liftIdeal (comap56 W)) x y) :
    Axes6 (liftIdeal6 W) (embJets56 x) (embJets56 y) where
  prime := liftIdeal6_isPrime hp
  xmem := by have := ha.xmem; rwa [liftIdeal_comap56] at this
  ymem := by have := ha.ymem; rwa [liftIdeal_comap56] at this
  zx := by
    have := ha.zx; rw [liftIdeal_comap56] at this
    change MvPolynomial.pderiv (embCoord56 3) (embJets56 x) ∉ liftIdeal6 W
    rw [pderiv_embJets56]; exact this
  vx := by
    have := ha.vx; rw [liftIdeal_comap56] at this
    change MvPolynomial.pderiv (embCoord56 4) (embJets56 x) ∈ liftIdeal6 W
    rw [pderiv_embJets56]; exact this
  zy := by
    have := ha.zy; rw [liftIdeal_comap56] at this
    change MvPolynomial.pderiv (embCoord56 3) (embJets56 y) ∈ liftIdeal6 W
    rw [pderiv_embJets56]; exact this
  vy := by
    have := ha.vy; rw [liftIdeal_comap56] at this
    change MvPolynomial.pderiv (embCoord56 4) (embJets56 y) ∉ liftIdeal6 W
    rw [pderiv_embJets56]; exact this

/-- Ready predicate for calling `QuadSubT7065.subT_escape6` / `subT_escape6_range2_7065`
directly on a `Poly6` prime `W` (works for BOTH `d6 W = 4` `W`-cylinders and `d6 W = 3`
algebraic-in-`W` primes!). -/
structure SubTReady6 (W : Ideal Poly6) : Prop where
  prime : W.IsPrime
  dim5_eq3 : d5 (comap56 W) = 3
  hasAxes5 : ∃ x y : Jets5, Axes (liftIdeal (comap56 W)) x y
  movingE5 : movingAt (liftIdeal (comap56 W)) 2
  freeYZV : FreeYZV6 (liftIdeal6 W)

lemma SubTReady6.escape {W : Ideal Poly6} (h : SubTReady6 W)
    {p : O2BandCert} {H_fam A_fam lo hi : ℕ}
    (hv : p.valid A_fam lo hi)
    {u del} (M : P1.ModelAt H_fam u del) {Γ : Finset K} (F : P1.FamilyAt A_fam M Γ)
    (hl : lo ≤ M.overhead.toNat) (hr : M.overhead.toNat ≤ hi) :
    ∃ f₂ ∈ dense6 M F Γ ((p.D, p.w, p.w / 2, 0), p.A) p.B p.e p.m,
      f₂ ∉ W ∧ MvPolynomial.pderiv (3 : Fin 6) (pack6 BaseField f₂) = 0 := by
  obtain ⟨x, y, ha⟩ := h.hasAxes5
  exact subT_escape6 hv M F hl hr h.prime ha h.dim5_eq3 h.movingE5 h.freeYZV

lemma SubTReady6.escape_range2_7065 {W : Ideal Poly6} (h : SubTReady6 W)
    {u del} (M : P1.ModelAt H7065 u del) {Γ : Finset K} (F : P1.FamilyAt T7065 M Γ)
    (hlo : 201 ≤ M.overhead.toNat) (hhi : M.overhead.toNat ≤ 3849) :
    ∃ e ∈ subTBands7065, e.lo ≤ M.overhead.toNat ∧ M.overhead.toNat ≤ e.hi ∧
      e.budgetT ≤ 232114 ∧
      ∃ f₂ ∈ dense6 M F Γ ((e.cert.D, e.cert.w, e.cert.w / 2, 0), e.cert.A) e.cert.B e.cert.e e.cert.m,
        f₂ ∉ W ∧ MvPolynomial.pderiv (3 : Fin 6) (pack6 BaseField f₂) = 0 := by
  obtain ⟨x, y, ha⟩ := h.hasAxes5
  exact subT_escape6_range2_7065 M F hlo hhi h.prime ha h.dim5_eq3 h.movingE5 h.freeYZV

/-! ### Section 4: `NoStaticFactor6` & Exact Static/Moving Factorization Splitting -/

/-- A `Poly6` polynomial is static (`z, v`-free) if it is `Polynomial.C R` for some `IsZFree5 R`. -/
def IsStatic6 (Q : Poly6) : Prop :=
  Q.natDegree = 0 ∧ IsZFree5 (Q.coeff 0)

/-- `Q : Poly6` has no nonconstant static (`z, v`-free) factor `R : Poly5s` dividing `Q`. -/
def NoStaticFactor6 (Q : Poly6) : Prop :=
  ∀ R : Poly5s, IsZFree5 R → Polynomial.C R ∣ Q → IsUnit R

lemma isZFree5_one : IsZFree5 (1 : Poly5s) := by
  intro m hm
  have hm0 : m = 0 := Finset.mem_singleton.mp (MvPolynomial.support_C_subset hm)
  simp [hm0]

lemma isZFree5_mul {R S : Poly5s} (hR : IsZFree5 R) (hS : IsZFree5 S) : IsZFree5 (R * S) := by
  intro m hm
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul R S hm)
  simp [hR a ha, hS b hb]

lemma isUnit_poly5s_iff {R : Poly5s} : IsUnit R ↔ R ≠ 0 ∧ R.totalDegree = 0 := by
  constructor
  · intro hu
    refine ⟨hu.ne_zero, ?_⟩
    obtain ⟨v, hv⟩ := hu
    have hv1 : (v : Poly5s) ≠ 0 := v.ne_zero
    have hv2 : ((v⁻¹ : Poly5sˣ) : Poly5s) ≠ 0 := (v⁻¹).ne_zero
    have h0 : ((v : Poly5s) * ((v⁻¹ : Poly5sˣ) : Poly5s)).totalDegree = 0 := by
      rw [Units.mul_inv]; simp
    rw [MvPolynomial.totalDegree_mul_of_isDomain hv1 hv2] at h0
    have : (v : Poly5s) = R := hv
    rw [← this]; omega
  · rintro ⟨hne, hdeg⟩
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg
    have hc0 : R.coeff 0 ≠ 0 := fun h => hne (hC.trans (by rw [h, map_zero]))
    rw [hC]
    exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C

lemma totalDegree_pack6_C (R : Poly5s) :
    (pack6 BaseField (Polynomial.C R)).totalDegree = R.totalDegree := by
  rw [pack6_C]
  unfold MvPolynomial.totalDegree
  rw [MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 5), Finset.sup_image]
  refine Finset.sup_congr rfl fun m _ => ?_
  change (Finsupp.mapDomain Fin.castSucc m).sum (fun _ n => n) = m.sum (fun _ n => n)
  exact Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)

lemma pderiv_z_pack6_C_static {R : Poly5s} (hR : IsZFree5 R) :
    MvPolynomial.pderiv (4 : Fin 6) (pack6 BaseField (Polynomial.C R)) = 0 := by
  rw [pack6_C, show (4 : Fin 6) = (4 : Fin 5).castSucc from rfl,
    MvPolynomial.pderiv_rename (Fin.castSucc_injective 5)]
  have h0 : MvPolynomial.pderiv (4 : Fin 5) R = 0 := by
    apply MvPolynomial.pderiv_eq_zero_of_degreeOf_eq_zero
    rw [MvPolynomial.degreeOf_eq_sup]
    exact Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => (hR m hm).le)
  rw [h0, map_zero]

lemma pderiv_v_pack6_C (R : Poly5s) :
    MvPolynomial.pderiv (5 : Fin 6) (pack6 BaseField (Polynomial.C R)) = 0 := by
  rw [pack6_C]
  induction R using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p k hp =>
    rw [map_mul, MvPolynomial.rename_X, MvPolynomial.pderiv_mul, hp,
      show (5 : Fin 6) = Fin.last 5 from rfl,
      MvPolynomial.pderiv_X_of_ne (Fin.castSucc_ne_last k)]
    simp

lemma mix6_mul_C_static {R : Poly5s} (hR : IsZFree5 R) (a b : ℕ) (q : Jets6) :
    mix6 a b (pack6 BaseField (Polynomial.C R) * q) =
      pack6 BaseField (Polynomial.C R) * mix6 a b q := by
  induction b with
  | zero =>
    induction a with
    | zero => rfl
    | succ a iha =>
      rw [← z_mix6, iha, MvPolynomial.pderiv_mul, pderiv_z_pack6_C_static hR, zero_mul, zero_add,
        z_mix6]
  | succ b ihb =>
    rw [← v_mix6, ihb, MvPolynomial.pderiv_mul, pderiv_v_pack6_C R, zero_mul, zero_add, v_mix6]

/-- If `Q : Poly6` is nonzero, static-factor-free (`NoStaticFactor6 Q`), and `Size6 Q (C, A₀) A₁`
with `A₀ < p7000`, `A₁ < p7000`, then EVERY dim-5 prime `V` containing `Q` is moving in `z` or `v`! -/
theorem NoStaticFactor6.awake_of_dim5 {Q : Poly6} {C : Cap5} {A₀ A₁ : ℕ}
    (hQ : Q ≠ 0) (hnsf : NoStaticFactor6 Q) (hsz : Size6 Q (C, A₀) A₁)
    (hA0 : A₀ < p7000) (hA1 : A₁ < p7000)
    {V : Ideal Poly6} (hV : V.IsPrime) (hdim : d6 V = 5) (hQV : Q ∈ V) :
    awake6 (liftIdeal6 V) := by
  have hVp : (liftIdeal6 V).IsPrime := liftIdeal6_isPrime hV
  obtain ⟨q, hq, hq_prime⟩ := height_generator6_prime hVp hdim
  have hq0 : q ≠ 0 := hq_prime.ne_zero
  have hdvd : q ∣ pack6 BaseField Q :=
    Ideal.mem_span_singleton.mp (hq ▸ mem_pack6.mpr hQV)
  have hQne : pack6 BaseField Q ≠ 0 := pack6_eq_zero_iff.not.mpr hQ
  have hdeg4 : q.degreeOf 4 ≤ A₀ := by
    have h1 := powCap6 (n := 1) (by simpa using hdvd) hQne 4
    have h2 : (pack6 BaseField Q).degreeOf 4 ≤ A₀ := by
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Finset.sup_le fun m hm => (pack6_support_bounds hsz hm).2.1
    omega
  have hdeg5 : q.degreeOf 5 ≤ A₁ := by
    have h1 := powCap6 (n := 1) (by simpa using hdvd) hQne 5
    have h2 : (pack6 BaseField Q).degreeOf 5 ≤ A₁ := by
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Finset.sup_le fun m hm => (pack6_support_bounds hsz hm).1
    omega
  have hnot_both_zero : q.degreeOf 4 ≠ 0 ∨ q.degreeOf 5 ≠ 0 := by
    by_contra hboth
    push Not at hboth
    obtain ⟨h4z, h5z⟩ := hboth
    have hR_exists : ∃ R : Poly5s, IsZFree5 R ∧ q = pack6 BaseField (Polynomial.C R) := by
      have hq5 : ∀ m ∈ q.support, m 5 = 0 := fun m hm => by
        have hle : m 5 ≤ q.degreeOf 5 := by
          rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 6 →₀ ℕ => s 5) hm
        omega
      have hq4 : ∀ m ∈ q.support, m 4 = 0 := fun m hm => by
        have hle : m 4 ≤ q.degreeOf 4 := by
          rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 6 →₀ ℕ => s 4) hm
        omega
      let R : Poly5s := ∑ m ∈ q.support,
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun k : Fin 5 => m k.castSucc) (q.coeff m)
      have hq_eq : q = pack6 BaseField (Polynomial.C R) := by
        rw [pack6_C, map_sum]
        conv_lhs => rw [q.as_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [MvPolynomial.rename_monomial]
        refine congrArg (fun u => MvPolynomial.monomial u (q.coeff m)) ?_
        ext k
        refine Fin.lastCases ?_ (fun i => ?_) k
        · change m (Fin.last 5) = emb56Exp _ (Fin.last 5)
          rw [emb56Exp_apply_last]; exact hq5 m hm
        · change m i.castSucc = emb56Exp _ i.castSucc
          rw [emb56Exp_apply_castSucc]; simp
      have hRz : IsZFree5 R := fun m5 hm5 => by
        have hmem : Finsupp.mapDomain Fin.castSucc m5 ∈ q.support := by
          rw [hq_eq, pack6_C, MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 5)]
          exact Finset.mem_image_of_mem _ hm5
        have h4 := hq4 _ hmem
        change emb56Exp m5 (4 : Fin 5).castSucc = 0 at h4
        rwa [emb56Exp_apply_castSucc] at h4
      exact ⟨R, hRz, hq_eq⟩
    obtain ⟨R, hRz, hq_eq⟩ := hR_exists
    have hRdvd : Polynomial.C R ∣ Q := by
      obtain ⟨s, hs⟩ := hdvd
      refine ⟨(pack6 BaseField).symm s, (pack6 BaseField).injective ?_⟩
      rw [map_mul, AlgEquiv.apply_symm_apply, ← hq_eq, hs]
    have hRunit : IsUnit R := hnsf R hRz hRdvd
    have hqunit : IsUnit q := by
      rw [hq_eq]
      exact (hRunit.map Polynomial.C).map (pack6 BaseField)
    exact hq_prime.not_isUnit hqunit
  have hder_not_mem (t : Fin 6) (hdt : MvPolynomial.pderiv t q ≠ 0) :
      MvPolynomial.pderiv t q ∉ liftIdeal6 V := by
    rw [hq, Ideal.mem_span_singleton]
    rintro ⟨u, hu⟩
    have hu0 : u ≠ 0 := fun h0 => hdt (by rw [hu, h0, mul_zero])
    have hqt : q.degreeOf t ≠ 0 := fun h0 => hdt (MvPolynomial.pderiv_eq_zero_of_degreeOf_eq_zero h0)
    have hle := MvPolynomial.degreeOf_pderiv_le_sub_one t q
    rw [hu, MvPolynomial.degreeOf_mul_eq hq0 hu0] at hle
    omega
  rcases hnot_both_zero with h4ne | h5ne
  · left
    refine ⟨q, hq.symm ▸ Ideal.mem_span_singleton_self q, hder_not_mem 4 ?_⟩
    intro h0; exact h4ne (flat6 (lt_of_le_of_lt hdeg4 hA0) h0)
  · right
    refine ⟨q, hq.symm ▸ Ideal.mem_span_singleton_self q, hder_not_mem 5 ?_⟩
    intro h0; exact h5ne (flat6 (lt_of_le_of_lt hdeg5 hA1) h0)

/-- Exact static-vs-moving factorization of any nonzero `Q : Poly6`:
splits `Q = Polynomial.C S_Q * Q_mov` where `S_Q : Poly5s` is static (`IsZFree5 S_Q`, `S_Q ≠ 0`)
and `Q_mov : Poly6` is static-factor-free (`NoStaticFactor6 Q_mov`, `Q_mov ≠ 0`). -/
theorem exists_static_moving_factor6 (Q : Poly6) (hQ : Q ≠ 0) :
    ∃ (S_Q : Poly5s) (Q_mov : Poly6),
      IsZFree5 S_Q ∧ S_Q ≠ 0 ∧ NoStaticFactor6 Q_mov ∧ Q_mov ≠ 0 ∧
      Q = Polynomial.C S_Q * Q_mov := by
  induction Q using WellFounded.induction
      (measure (fun f : Poly6 => (pack6 BaseField f).totalDegree)).wf with
  | h Q ih =>
    by_cases hnsf : NoStaticFactor6 Q
    · exact ⟨1, Q, isZFree5_one, one_ne_zero, hnsf, hQ, by simp⟩
    · unfold NoStaticFactor6 at hnsf
      push Not at hnsf
      obtain ⟨R, hRz, ⟨Q₁, hQeq⟩, hRnu⟩ := hnsf
      have hR0 : R ≠ 0 := fun h0 => hQ (by rw [hQeq, h0, map_zero, zero_mul])
      have hQ10 : Q₁ ≠ 0 := fun h0 => hQ (by rw [hQeq, h0, mul_zero])
      have hRdeg : 0 < R.totalDegree := by
        by_contra h0
        exact hRnu (isUnit_poly5s_iff.mpr ⟨hR0, by omega⟩)
      have hlt : (pack6 BaseField Q₁).totalDegree < (pack6 BaseField Q).totalDegree := by
        have hCR0 : pack6 BaseField (Polynomial.C R) ≠ 0 :=
          pack6_eq_zero_iff.not.mpr (Polynomial.C_ne_zero.mpr hR0)
        have hQ1p0 : pack6 BaseField Q₁ ≠ 0 := pack6_eq_zero_iff.not.mpr hQ10
        rw [hQeq, map_mul, MvPolynomial.totalDegree_mul_of_isDomain hCR0 hQ1p0, totalDegree_pack6_C]
        omega
      obtain ⟨S₁, Q_mov, hS1z, hS10, hmov_nsf, hmov0, hQ1eq⟩ := ih Q₁ hlt hQ10
      refine ⟨R * S₁, Q_mov, isZFree5_mul hRz hS1z, mul_ne_zero hR0 hS10, hmov_nsf, hmov0, ?_⟩
      rw [hQeq, hQ1eq, map_mul, mul_assoc]

/-- Componentwise subtraction of `Cap5` bounds. -/
def subCap5 (C S : Cap5) : Cap5 :=
  (C.1 - S.1, C.2.1 - S.2.1, C.2.2.1 - S.2.2.1, C.2.2.2 - S.2.2.2)

lemma subCap5_le (C S : Cap5) : leCap5 (subCap5 C S) C :=
  ⟨Nat.sub_le _ _, Nat.sub_le _ _, Nat.sub_le _ _, Nat.sub_le _ _⟩

/-- Exact cap/degree preservation and subtraction under `Q = Polynomial.C S_Q * Q_mov` (`IsZFree5 S_Q`). -/
theorem static_moving_factor6_subCap5 {Q Q_mov : Poly6} {S_Q : Poly5s} {C : Cap5} {A₀ A₁ : ℕ}
    (hQ : Q ≠ 0) (hsz : Size6 Q (C, A₀) A₁) (hSz : IsZFree5 S_Q) (hS0 : S_Q ≠ 0)
    (heq : Q = Polynomial.C S_Q * Q_mov) :
    Size6 Q_mov (subCap5 C (rawCap5 S_Q), A₀) A₁ ∧
    Size6 Q_mov (C, A₀) A₁ ∧
    HasCap5 S_Q (rawCap5 S_Q, 0) ∧
    leCap5 (rawCap5 S_Q) C := by
  have hQmov0 : Q_mov ≠ 0 := fun h0 => hQ (by rw [heq, h0, mul_zero])
  have hcoeff (j : ℕ) : Q.coeff j = S_Q * Q_mov.coeff j := by
    rw [heq, Polynomial.coeff_C_mul]
  have hnatDeg : Q_mov.natDegree ≤ A₁ := by
    have hdeg := hsz.1
    have hmul : Q.natDegree = Q_mov.natDegree := by
      rw [heq, Polynomial.natDegree_C_mul hS0]
    omega
  have hS_deg4 : S_Q.degreeOf 4 = 0 := by
    rw [MvPolynomial.degreeOf_eq_sup]
    exact Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => (hSz m hm).le)
  have hsub_cap : Size6 Q_mov (subCap5 C (rawCap5 S_Q), A₀) A₁ := by
    refine ⟨hnatDeg, fun j m hm => ?_⟩
    have hqj0 : Q_mov.coeff j ≠ 0 := MvPolynomial.support_nonempty.mp ⟨m, hm⟩
    have hQj0 : Q.coeff j ≠ 0 := by rw [hcoeff j]; exact mul_ne_zero hS0 hqj0
    have hraw_eq : rawCap5 (Q.coeff j) = addCap5 (rawCap5 S_Q) (rawCap5 (Q_mov.coeff j)) := by
      rw [hcoeff j]; exact rawCap5_mul hS0 hqj0
    have hraw_le_C : leCap5 (rawCap5 (Q.coeff j)) C := by
      have hcap := hsz.2 j
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        · unfold rawCap5
          exact Finset.sup_le fun u hu => by
            have := hcap u hu
            simp only [Support5Cap, Set.mem_ofPred_eq] at this
            omega
    have hm_raw : m 0 + m 1 + m 2 + m 3 ≤ (rawCap5 (Q_mov.coeff j)).1 ∧
        m 1 + 2 * m 2 + 3 * m 3 ≤ (rawCap5 (Q_mov.coeff j)).2.1 ∧
        m 2 ≤ (rawCap5 (Q_mov.coeff j)).2.2.1 ∧
        m 3 ≤ (rawCap5 (Q_mov.coeff j)).2.2.2 := by
      have hinv := hasCap5_rawClass5 (Q_mov.coeff j) m hm
      exact ⟨hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2⟩
    have hm4_le : m 4 ≤ A₀ := by
      have h1 : m 4 ≤ (Q_mov.coeff j).degreeOf 4 := by
        rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 4) hm
      have h2 : (Q.coeff j).degreeOf 4 = (Q_mov.coeff j).degreeOf 4 := by
        rw [hcoeff j, MvPolynomial.degreeOf_mul_eq hS0 hqj0, hS_deg4, zero_add]
      have h3 : (Q.coeff j).degreeOf 4 ≤ A₀ := by
        rw [MvPolynomial.degreeOf_eq_sup]
        exact Finset.sup_le fun u hu => (hsz.2 j u hu).1
      omega
    have hadd_le : leCap5 (addCap5 (rawCap5 S_Q) (rawCap5 (Q_mov.coeff j))) C := by
      rw [← hraw_eq]; exact hraw_le_C
    simp only [leCap5, addCap5] at hadd_le
    refine ⟨hm4_le, ?_, ?_, ?_, ?_⟩
    · simp only [subCap5]; omega
    · simp only [subCap5]; omega
    · simp only [subCap5]; omega
    · simp only [subCap5]; omega
  have hS_le_C : leCap5 (rawCap5 S_Q) C := by
    have hQj0 : Q.coeff Q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
    have hqj0 : Q_mov.coeff Q.natDegree ≠ 0 := by
      intro h0; exact hQj0 (by rw [hcoeff, h0, mul_zero])
    have hraw_eq : rawCap5 (Q.coeff Q.natDegree) =
        addCap5 (rawCap5 S_Q) (rawCap5 (Q_mov.coeff Q.natDegree)) := by
      rw [hcoeff]; exact rawCap5_mul hS0 hqj0
    have hraw_le_C : leCap5 (rawCap5 (Q.coeff Q.natDegree)) C := by
      have hcap := hsz.2 Q.natDegree
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        · unfold rawCap5
          exact Finset.sup_le fun u hu => by
            have := hcap u hu
            simp only [Support5Cap, Set.mem_ofPred_eq] at this
            omega
    rw [hraw_eq] at hraw_le_C
    simp only [leCap5, addCap5] at hraw_le_C ⊢
    exact ⟨by omega, by omega, by omega, by omega⟩
  exact ⟨hsub_cap,
    size6_mono (c1 := (subCap5 C (rawCap5 S_Q), A₀)) (c2 := (C, A₀))
      ⟨subCap5_le C (rawCap5 S_Q), le_rfl⟩ le_rfl hsub_cap,
    hasCap5_rawCap5 hSz, hS_le_C⟩

/-- Evaluation bridge: `Polynomial.C S_Q ∈ mark6 M F γ ↔ eval (staticJetPoint5 M F γ) S_Q = 0`. -/
lemma mem_mark6_C_static_iff {h A_fam : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A_fam M Γ) (γ : K) {S_Q : Poly5s} (hSz : IsZFree5 S_Q) :
    Polynomial.C S_Q ∈ mark6 M F γ ↔
      MvPolynomial.eval (staticJetPoint5 M F γ) S_Q = 0 := by
  rw [mark6, RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    specFrob6_C]
  have heq : MvPolynomial.aeval (jetPoint5 M F γ) S_Q = MvPolynomial.eval (staticJetPoint5 M F γ) S_Q := by
    rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.eval_eq']
    conv_lhs => rw [S_Q.as_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [MvPolynomial.eval₂Hom_monomial, Algebra.algebraMap_self, RingHom.id_apply,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    fin_cases k
    · rfl
    · rfl
    · rfl
    · rfl
    · change jetPoint5 M F γ (4 : Fin 5) ^ m 4 = staticJetPoint5 M F γ (4 : Fin 5) ^ m 4
      rw [hSz m hm, pow_zero, pow_zero]
  rw [heq]

/-- **Static-Factor Stripping on `Window6` Donors (`window6_strip_static_sharp`):**
Given any nonzero `Q` witnessing `Window6 (dense6 M F Γ (C, A₀) A₁ e m) g₀ g₁` (`0 < e`),
splits `Q = Polynomial.C S_Q * Q_mov` (`IsZFree5 S_Q`, `NoStaticFactor6 Q_mov`) and proves that
`Q_mov` witnesses `Window6 (dense6 M F Γ_mov (subCap5 C (rawCap5 S_Q), A₀) A₁ e m) g₀ g₁`
on `Γ_mov := Γ.filter (fun γ => MvPolynomial.eval (staticJetPoint5 M F γ) S_Q ≠ 0)`. -/
theorem window6_strip_static_sharp {h A_fam : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A_fam M Γ) {C : Cap5} {A₀ A₁ e m g₀ g₁ : ℕ} (he : 0 < e)
    (hwin : Window6 (dense6 M F Γ (C, A₀) A₁ e m) g₀ g₁) :
    ∃ (S_Q : Poly5s) (Q_mov : Poly6),
      IsZFree5 S_Q ∧ S_Q ≠ 0 ∧ HasCap5 S_Q (rawCap5 S_Q, 0) ∧ leCap5 (rawCap5 S_Q) C ∧
      NoStaticFactor6 Q_mov ∧ Q_mov ≠ 0 ∧
      let Γ_mov := Γ.filter (fun γ => MvPolynomial.eval (staticJetPoint5 M F γ) S_Q ≠ 0)
      Q_mov ∈ dense6 M F Γ_mov (subCap5 C (rawCap5 S_Q), A₀) A₁ e m ∧
      (∀ i ≤ g₀, ∀ j ≤ g₁, ∃ r ∈ dense6 M F Γ_mov (subCap5 C (rawCap5 S_Q), A₀) A₁ e m,
        pack6 BaseField r = mix6 i j (pack6 BaseField Q_mov)) := by
  obtain ⟨Q, hQ0, hQd, hQwin⟩ := hwin
  obtain ⟨S_Q, Q_mov, hSz, hS0, hmov_nsf, hmov0, hQeq⟩ := exists_static_moving_factor6 Q hQ0
  obtain ⟨hsz_sub, _, hScap, hSle⟩ := static_moving_factor6_subCap5 hQ0 hQd.1 hSz hS0 hQeq
  let Γ_mov := Γ.filter (fun γ => MvPolynomial.eval (staticJetPoint5 M F γ) S_Q ≠ 0)
  have hmem_ij : ∀ i ≤ g₀, ∀ j ≤ g₁,
      (pack6 BaseField).symm (mix6 i j (pack6 BaseField Q_mov)) ∈
        dense6 M F Γ_mov (subCap5 C (rawCap5 S_Q), A₀) A₁ e m := by
    intro i hi j hj
    obtain ⟨r, hrd, hr_eq⟩ := hQwin i hi j hj
    have hprod : pack6 BaseField r =
        pack6 BaseField (Polynomial.C S_Q) * mix6 i j (pack6 BaseField Q_mov) := by
      rw [hr_eq, hQeq, map_mul, mix6_mul_C_static hSz i j]
    have hsz_ij : Size6 ((pack6 BaseField).symm (mix6 i j (pack6 BaseField Q_mov)))
        (subCap5 C (rawCap5 S_Q), A₀) A₁ :=
      size6_mono (c1 := (subCap5 C (rawCap5 S_Q), A₀ - i)) (c2 := (subCap5 C (rawCap5 S_Q), A₀))
        ⟨⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, Nat.sub_le _ _⟩ (Nat.sub_le _ _) (mix6_size6 hsz_sub i j)
    refine ⟨hsz_ij, fun γ hγ w hw => ?_⟩
    rw [AlgEquiv.apply_symm_apply]
    obtain ⟨hγΓ, hγS⟩ := Finset.mem_filter.mp hγ
    have hSnot : pack6 BaseField (Polynomial.C S_Q) ∉ liftIdeal6 (mark6 M F γ) := by
      rw [mem_pack6, mem_mark6_C_static_iff M F γ hSz]; exact hγS
    have hhigh_r : high6 (liftIdeal6 (mark6 M F γ)) e (m + 1)
        (pack6 BaseField (Polynomial.C S_Q) * mix6 i j (pack6 BaseField Q_mov)) := by
      rw [← hprod]
      exact fun u hu => hrd.2 γ hγΓ u (Nat.le_of_lt_succ hu)
    exact high6_cancel hhigh_r he (liftIdeal6_isPrime (mark6_isPrime M F γ)) hSnot w
      (Nat.lt_succ_of_le hw)
  refine ⟨S_Q, Q_mov, hSz, hS0, hScap, hSle, hmov_nsf, hmov0, ?_, ?_⟩
  · simpa [mix6] using hmem_ij 0 (Nat.zero_le _) 0 (Nat.zero_le _)
  · intro i hi j hj
    exact ⟨(pack6 BaseField).symm (mix6 i j (pack6 BaseField Q_mov)), hmem_ij i hi j hj,
      AlgEquiv.apply_symm_apply _ _⟩

/-- Convenience wrapper returning `Window6` at the original cap `(C, A₀)` on `Γ_mov`. -/
theorem window6_strip_static {h A_fam : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A_fam M Γ) {C : Cap5} {A₀ A₁ e m g₀ g₁ : ℕ} (he : 0 < e)
    (hwin : Window6 (dense6 M F Γ (C, A₀) A₁ e m) g₀ g₁) :
    ∃ (S_Q : Poly5s) (Q_mov : Poly6),
      IsZFree5 S_Q ∧ S_Q ≠ 0 ∧ HasCap5 S_Q (rawCap5 S_Q, 0) ∧ leCap5 (rawCap5 S_Q) C ∧
      NoStaticFactor6 Q_mov ∧ Q_mov ≠ 0 ∧
      Window6 (dense6 M F (Γ.filter (fun γ => MvPolynomial.eval (staticJetPoint5 M F γ) S_Q ≠ 0))
        (C, A₀) A₁ e m) g₀ g₁ ∧
      Q_mov ∈ dense6 M F (Γ.filter (fun γ => MvPolynomial.eval (staticJetPoint5 M F γ) S_Q ≠ 0))
        (C, A₀) A₁ e m := by
  obtain ⟨S_Q, Q_mov, hSz, hS0, hScap, hSle, hmov_nsf, hmov0, hQmov_d, hQmov_w⟩ :=
    window6_strip_static_sharp M F he hwin
  have hsub := dense6_mono_cap (C1 := (subCap5 C (rawCap5 S_Q), A₀)) (C2 := (C, A₀))
    (b1 := A₁) (b2 := A₁) (hC := ⟨subCap5_le C (rawCap5 S_Q), le_rfl⟩) (hb := le_rfl)
    (M := M) (F := F) (A := Γ.filter (fun γ => MvPolynomial.eval (staticJetPoint5 M F γ) S_Q ≠ 0))
    (e := e) (m := m)
  refine ⟨S_Q, Q_mov, hSz, hS0, hScap, hSle, hmov_nsf, hmov0,
    ⟨Q_mov, hmov0, hsub hQmov_d, fun i hi j hj => ?_⟩, hsub hQmov_d⟩
  obtain ⟨r, hr, hreq⟩ := hQmov_w i hi j hj
  exact ⟨r, hsub hr, hreq⟩

end

end Koala7065.QuadPoolField

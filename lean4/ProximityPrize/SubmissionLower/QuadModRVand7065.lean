import ProximityPrize.SubmissionLower.QuadModRBlock7065

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

/-!
# Order-3 `w`-Triangular Reduction, Modular 2-Var Interface, and `lb_vand2` (`QuadModRVand7065.lean`)

Completes the Order-3 `(q, g)` block lower-bound engine on top of `QuadModRBlock7065.lean`:
1. **`projW` & `twoVarBlockImage` (`TwoVarBlockLB`):**
   Projects any `(q, g)` block onto `e 3 = d` (`W`-degree `d`), yielding the exact 1-line
   `w`-block-lower-triangular reduction `finrank_blockImage_ge_sum_twoVar` and a clean modular
   `TwoVarBlockLB F pCap lb2` interface (so any sharper 2-variable waterfall drops straight in).
2. **5-Line Falling-Factorial Vandermonde Lower Bound (`twoVarBlock_finrank_ge_vand2`):**
   Proves `TwoVarBlockLB F pCap twoVarVand2LB` over any field `F` with `∀ n, 0 < n → n < pCap → (n : F) ≠ 0`,
   handling BOTH stabilized AND finite-`q` non-stabilized blocks uniformly.
3. **Full Block & Node-Rank Lower Bounds (`quad_block_lb_both`, `quadLocalRank_ge_rank3LB`):**
   Combines `g ≥ 0` exact full rank, `M ≥ J + 1` exact full rank, stabilized `s <-> M` swap dual
   (`stabLBBoth`), and direct `w`-sum (`quadBlockLBDir`), then sums over independent `(q, g)`
   blocks inside `quadSpace k W B J C D` whenever `k * B + m ≤ W`!
-/

namespace Koala7065.QuadModRVand

open Polynomial MvPolynomial Finset
open Koala7065.QuadNodeRank (JetPolys3 quadGrade quadJetOrder QuadBox quadBlockG contactWeight
  coeff3 mono3 coeff3_zero coeff3_add coeff3_smul coeff3_sum coeff3_mono3 mono3_decomp
  jetPolys3_ext jetPolys3_as_sum mem_supp3_iff supp3 pureQuadShift pureQuadShift_C
  pureQuadShift_X0 pureQuadShift_X1 pureQuadShift_X2 pureQuadShift_X3 pureQuadShift_mem_block
  recenter3 recenter3_mem_quadBoxSubmodule quadShift quadShift_apply quadTrunc coeff3_quadTrunc
  quadBoxSubmodule blockSubspace blockColSet mem_blockColSet blockImage totalBlockImage
  finite_totalBlockImage quadColCount quadBlockNom quadSpace)
open Koala7065.QuadModRBlock (p3Count twoVarVand2LB quadBlockLBDir stabLBBoth quadBlockLBBoth
  rank3LB pureQuadShift_mono3_support_ge exp4 exp4_0 exp4_1 exp4_2 exp4_3 phiPlusImage
  finrank_phiPlus_swap finrank_blockImage_eq_phiPlus finrank_phiPlusImage_of_M_ge
  finrank_blockImage_eq_nom_of_nonneg)
open scoped Polynomial BigOperators

noncomputable section

section TwoVarReduction

open Classical
variable {F : Type*} [Field F]

/-- Keep ONLY monomials with `e 3 = d` and divide them by `X 3 ^ d`. -/
private def projWFun (d : ℕ) (P : JetPolys3 F) : JetPolys3 F :=
  ∑ ea ∈ (supp3 P).filter (fun ea => ea.1 3 = d),
    mono3 (exp4 (ea.1 0) (ea.1 1) (ea.1 2) 0) ea.2 (coeff3 P ea.1 ea.2)

private lemma coeff3_projWFun (d : ℕ) (P : JetPolys3 F) (e : Fin 4 →₀ ℕ) (a : ℕ) :
    coeff3 (projWFun d P) e a = if e 3 = 0 then coeff3 P (exp4 (e 0) (e 1) (e 2) d) a else 0 := by
  unfold projWFun
  rw [coeff3_sum]; simp_rw [coeff3_mono3]
  split_ifs with he3
  · let ea0 := (exp4 (e 0) (e 1) (e 2) d, a)
    by_cases hs : ea0 ∈ supp3 P
    · have hmem : ea0 ∈ (supp3 P).filter (fun ea => ea.1 3 = d) := Finset.mem_filter.mpr ⟨hs, rfl⟩
      rw [Finset.sum_eq_single ea0]
      · have heq : exp4 (ea0.1 0) (ea0.1 1) (ea0.1 2) 0 = e := by ext j; fin_cases j <;> simp [ea0, he3]
        rw [ite_eq_left ⟨heq, rfl⟩]
      · intro ea hea hne; rw [ite_eq_right]; rintro ⟨h1, rfl⟩; apply hne
        have hd := (Finset.mem_filter.mp hea).2
        apply Prod.ext
        · ext j; fin_cases j <;> simp [ea0, hd]
          · simpa using congrArg (fun f : Fin 4 →₀ ℕ => f 0) h1
          · simpa using congrArg (fun f : Fin 4 →₀ ℕ => f 1) h1
          · simpa using congrArg (fun f : Fin 4 →₀ ℕ => f 2) h1
        · rfl
      · intro h'; exact (h' hmem).elim
    · rw [Finset.sum_eq_zero]
      · by_contra hnz; exact hs (mem_supp3_iff.mpr (Ne.symm hnz))
      · intro ea hea; rw [ite_eq_right]; rintro ⟨h1, rfl⟩; apply hs
        have hd := (Finset.mem_filter.mp hea).2
        have heq : ea = ea0 := by
          apply Prod.ext
          · ext j; fin_cases j <;> simp [ea0, hd]
            · simpa using congrArg (fun f : Fin 4 →₀ ℕ => f 0) h1
            · simpa using congrArg (fun f : Fin 4 →₀ ℕ => f 1) h1
            · simpa using congrArg (fun f : Fin 4 →₀ ℕ => f 2) h1
          · rfl
        rw [← heq]; exact (Finset.mem_filter.mp hea).1
  · apply Finset.sum_eq_zero; intro ea _; rw [ite_eq_right]; rintro ⟨h1, _⟩
    exact he3 (by simpa using congrArg (fun f : Fin 4 →₀ ℕ => f 3) h1.symm)

/-- Linear projection `projW d : JetPolys3 F →ₗ[F] JetPolys3 F` extracting the `X 3 ^ d` slice. -/
def projW (d : ℕ) : JetPolys3 F →ₗ[F] JetPolys3 F where
  toFun := projWFun d
  map_add' P Q := by
    apply jetPolys3_ext; intro e a
    rw [coeff3_add, coeff3_projWFun, coeff3_projWFun, coeff3_projWFun, coeff3_add]; split_ifs <;> simp
  map_smul' c P := by
    apply jetPolys3_ext; intro e a
    simp only [RingHom.id_apply, coeff3_smul]
    rw [coeff3_projWFun, coeff3_projWFun, coeff3_smul]; split_ifs <;> simp

lemma coeff3_projW (d : ℕ) (P : JetPolys3 F) (e : Fin 4 →₀ ℕ) (a : ℕ) :
    coeff3 (projW d P) e a = if e 3 = 0 then coeff3 P (exp4 (e 0) (e 1) (e 2) d) a else 0 :=
  coeff3_projWFun d P e a

/-- Exact 2-variable (`W`-exponent `0`) projected block image `twoVarBlockImage F q' g' J' C' m'`. -/
def twoVarBlockImage (F : Type*) [Field F] (q' : ℕ) (g' : ℤ) (J' C' m' : ℕ) :
    Submodule F (JetPolys3 F) :=
  Submodule.map (projW 0) (blockImage (F := F) m' q' J' C' 0 q' g')

/-- Clean modular interface for ANY 2-variable `B(s, J, M)` block lower bound `lb2`.
Dropping in a tighter 2-variable bound (e.g. `157% -> 107%`) only requires providing ONE
`TwoVarBlockLB F pCap lb2` instance! -/
def TwoVarBlockLB (F : Type*) [Field F] (pCap : ℕ) (lb2 : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (q' : ℕ) (g' : ℤ) (J' C' m' : ℕ),
    min (q' + 1) ((m' : ℤ) - g' - (q' : ℤ)).toNat ≤ pCap →
    lb2 q' g' J' C' m' ≤ Module.finrank F (twoVarBlockImage F q' g' J' C' m')

/-- **1-Line `w`-Block-Lower-Triangular Reduction (`finrank_blockImage_ge_sum_twoVar`):**
`∑_{d=0}^{min D (min q (J/3))} finrank (twoVarBlockImage (q - d) (g + 3d) (J - 3d) C m) ≤ finrank (blockImage m B J C D q g)`. -/
theorem finrank_blockImage_ge_sum_twoVar {m B J C D q : ℕ} {g : ℤ} (hqB : q ≤ B) :
    ∑ d ∈ Finset.range (min D (min q (J / 3)) + 1),
      Module.finrank F (twoVarBlockImage F (q - d) (g + 3 * (d : ℤ)) (J - 3 * d) C m) ≤
    Module.finrank F (blockImage (F := F) m B J C D q g) := by
  let Fsub (d : ℕ) : Submodule F (JetPolys3 F) :=
    Submodule.span F ((((blockColSet B J C D q g).filter (fun ea => d ≤ ea.1 3)).image fun ea =>
      quadTrunc m (pureQuadShift (mono3 ea.1 ea.2 (1 : F)))) : Set (JetPolys3 F))
  have hF_fin : ∀ d, Module.Finite F (Fsub d) := fun d =>
    Module.Finite.span_of_finite F (Finset.finite_toSet _)
  have hF_anti : ∀ d, Fsub (d + 1) ≤ Fsub d := fun d => by
    dsimp only [Fsub]; rw [Submodule.span_le]; intro _ hmem
    rw [Finset.mem_coe, Finset.mem_image] at hmem; obtain ⟨ea, hea, rfl⟩ := hmem
    have hf := Finset.mem_filter.mp hea
    exact Submodule.subset_span (Finset.mem_image.mpr ⟨ea, Finset.mem_filter.mpr ⟨hf.1, by omega⟩, rfl⟩)
  have hF_zero : Fsub 0 = blockImage (F := F) m B J C D q g := by
    dsimp only [Fsub]; unfold blockImage; congr 2; ext ea; simp
  have hF_ker : ∀ d, Fsub (d + 1) ≤ LinearMap.ker (projW d) := fun d => by
    dsimp only [Fsub]; rw [Submodule.span_le]; intro _ hmem
    rw [Finset.mem_coe, Finset.mem_image] at hmem; obtain ⟨ea, hea, rfl⟩ := hmem
    rw [SetLike.mem_coe, LinearMap.mem_ker]; apply jetPolys3_ext; intro e a
    rw [coeff3_projW, coeff3_zero]; split_ifs with he3
    · rw [coeff3_quadTrunc]; split_ifs with hlt
      · by_contra hnz
        have hge := (pureQuadShift_mono3_support_ge hnz).1
        have hd := (Finset.mem_filter.mp hea).2
        simp at hge; omega
      · rfl
    · rfl
  have hmap_ge : ∀ d ∈ Finset.range (min D (min q (J / 3)) + 1),
      twoVarBlockImage F (q - d) (g + 3 * (d : ℤ)) (J - 3 * d) C m ≤
        Submodule.map (projW d) (Fsub d) := by
    intro d hd; rw [Finset.mem_range] at hd
    rw [twoVarBlockImage, blockImage, Submodule.map_span, Submodule.span_le]
    intro _ hmem
    rw [Set.mem_image] at hmem; obtain ⟨_, hmem2, rfl⟩ := hmem
    rw [Finset.mem_coe, Finset.mem_image] at hmem2; obtain ⟨ea, hea, rfl⟩ := hmem2
    unfold blockColSet at hea; rw [ite_eq_left le_rfl] at hea
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_Icc] at hea
    obtain ⟨d0, hd0, c, hc, b, ⟨hlo, hhi⟩, hEq⟩ := hea
    have hd0_zero : d0 = 0 := by omega
    subst hd0_zero; cases hEq
    set a0 : ℕ := q - d - b - c - 0
    set aX : ℕ := (g + 3 * (d : ℤ) + (b : ℤ) + 2 * (c : ℤ) + 3 * (0 : ℤ)).toNat
    let e_full := exp4 (q - b - c - d) b c d
    have hbox_full : QuadBox B J C D e_full := by
      unfold QuadBox quadGrade quadJetOrder; simp [e_full]; omega
    have hq_full : quadGrade e_full = q := by unfold quadGrade; simp [e_full]; omega
    have hg_full : quadBlockG e_full aX = g := by
      dsimp only [aX]; unfold quadBlockG quadJetOrder; simp [e_full]; omega
    have hmem_F : quadTrunc m (pureQuadShift (mono3 e_full aX (1 : F))) ∈ Fsub d :=
      Submodule.subset_span (Finset.mem_image.mpr ⟨(e_full, aX),
        Finset.mem_filter.mpr ⟨mem_blockColSet hbox_full hq_full hg_full, by simp [e_full]⟩, rfl⟩)
    refine ⟨quadTrunc m (pureQuadShift (mono3 e_full aX 1)), hmem_F, ?_⟩
    apply jetPolys3_ext; intro e a
    rw [coeff3_projW, coeff3_projW]
    have hcw_eq : contactWeight (exp4 (e 0) (e 1) (e 2) d) a =
        contactWeight (exp4 (e 0) (e 1) (e 2) 0) a := by
      unfold contactWeight; simp
    have hmul_W : mono3 e_full aX (1 : F) = mono3 (exp4 a0 b c 0) aX 1 * (MvPolynomial.X 3 : JetPolys3 F) ^ d := by
      rw [mono3_decomp, mono3_decomp]
      have ha0_eq : q - b - c - d = a0 := by omega
      simp [e_full, ha0_eq, pow_zero]; ring
    have hpq_mul : pureQuadShift (mono3 e_full aX (1 : F)) =
        pureQuadShift (mono3 (exp4 a0 b c 0) aX 1) * (MvPolynomial.X 3 : JetPolys3 F) ^ d := by
      rw [hmul_W, map_mul, map_pow, pureQuadShift_X3]
    have hcoeff_W : ∀ (P : JetPolys3 F),
        coeff3 (P * (MvPolynomial.X 3 : JetPolys3 F) ^ d) (exp4 (e 0) (e 1) (e 2) d) a =
          coeff3 P (exp4 (e 0) (e 1) (e 2) 0) a := by
      intro P
      have hXpow : (MvPolynomial.X 3 : JetPolys3 F) ^ d = MvPolynomial.monomial (Finsupp.single 3 d) 1 := by
        rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_single_index (by simp)]
      rw [hXpow, mul_comm]; unfold coeff3; rw [MvPolynomial.coeff_monomial_mul', ite_eq_left (by
        rw [Finsupp.le_def]; intro j; fin_cases j <;> simp)]
      rw [one_mul]
      have hsub : exp4 (e 0) (e 1) (e 2) d - Finsupp.single 3 d = exp4 (e 0) (e 1) (e 2) 0 := by
        ext j; fin_cases j <;> simp
      rw [hsub]
    have he_eq0 : Finsupp.equivFunOnFinite.symm ![q - d - b - c - 0, b, c, 0] = exp4 a0 b c 0 := rfl
    rw [he_eq0]
    split_ifs with he3
    · rw [coeff3_quadTrunc, coeff3_quadTrunc, hcw_eq]
      split_ifs with hlt
      · rw [hpq_mul, hcoeff_W]; rfl
      · rfl
    · rfl
  -- Helper: rank-nullity on `JetPolys3 F` submodules without `AddCommGroup` vs `AddCommMonoid` friction.
  have hrn_sub : ∀ (gMap : JetPolys3 F →ₗ[F] JetPolys3 F) (V : Submodule F (JetPolys3 F)) [Module.Finite F V],
      Module.finrank F (LinearMap.range (gMap.domRestrict V)) +
        Module.finrank F (V ⊓ LinearMap.ker gMap : Submodule F (JetPolys3 F)) =
        Module.finrank F V := fun gMap V _ => by
    have : IsNoetherian F V := isNoetherian_of_isNoetherianRing_of_finite F V
    let K : Submodule F (JetPolys3 F) := V ⊓ LinearMap.ker gMap
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl K
    let W : Submodule F (JetPolys3 F) := V ⊓ C
    have hKW_inf : K ⊓ W = ⊥ := by
      rw [eq_bot_iff]; intro x ⟨hxK, hxW⟩
      have : x ∈ K ⊓ C := ⟨hxK, hxW.2⟩; rwa [hC.inf_eq_bot] at this
    have hKW_sup : K ⊔ W = V := by
      have hmod : (K ⊔ C) ⊓ V = K ⊔ (C ⊓ V) := sup_inf_assoc_of_le C (inf_le_left : K ≤ V)
      rw [hC.sup_eq_top, top_inf_eq, inf_comm C V] at hmod; exact hmod.symm
    have : Module.Finite F K :=
      Module.Finite.of_injective (Submodule.inclusion (inf_le_left : K ≤ V)) (Submodule.inclusion_injective _)
    have : Module.Finite F W :=
      Module.Finite.of_injective (Submodule.inclusion (inf_le_left : W ≤ V)) (Submodule.inclusion_injective _)
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq K W
    rw [hKW_sup, hKW_inf, finrank_bot, add_zero] at hsum
    have hinj : Function.Injective (gMap.domRestrict W) := by
      intro w₁ w₂ heq; apply Subtype.ext
      have hsub : w₁.1 - w₂.1 ∈ K ⊓ W := by
        refine ⟨⟨Submodule.sub_mem V w₁.2.1 w₂.2.1, ?_⟩, Submodule.sub_mem W w₁.2 w₂.2⟩
        change gMap (w₁.1 - w₂.1) = 0
        have h1 : gMap w₁.1 = gMap w₂.1 := heq
        rw [map_sub, h1, sub_self]
      rw [hKW_inf, Submodule.mem_bot, sub_eq_zero] at hsub; exact hsub
    have hrange : LinearMap.range (gMap.domRestrict W) = LinearMap.range (gMap.domRestrict V) := by
      apply le_antisymm
      · rintro y ⟨w, rfl⟩; exact ⟨⟨w.1, w.2.1⟩, rfl⟩
      · rintro y ⟨v, rfl⟩
        have hv : v.1 ∈ K ⊔ W := hKW_sup.symm ▸ v.2
        rw [Submodule.mem_sup] at hv; obtain ⟨k, hk, w, hw, hkw⟩ := hv
        refine ⟨⟨w, hw⟩, ?_⟩; change gMap w = gMap v.1
        rw [← hkw, map_add, LinearMap.mem_ker.mp hk.2, zero_add]
    have heq_W : Module.finrank F (LinearMap.range (gMap.domRestrict V)) = Module.finrank F W := by
      rw [← hrange]; exact LinearMap.finrank_range_of_inj hinj
    have hK_eq : Module.finrank F K = Module.finrank F (V ⊓ LinearMap.ker gMap : Submodule F (JetPolys3 F)) := rfl
    omega
  -- Telescope: `∑_{d < n} finrank (twoVarBlockImage ...) + finrank (Fsub n) ≤ finrank (Fsub 0)`!
  have htele : ∀ n ≤ min D (min q (J / 3)) + 1,
      (∑ d ∈ Finset.range n,
        Module.finrank F (twoVarBlockImage F (q - d) (g + 3 * (d : ℤ)) (J - 3 * d) C m)) +
        Module.finrank F (Fsub n) ≤
      Module.finrank F (Fsub 0) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have ih' := ih (by omega)
      have : Module.Finite F (Fsub n) := hF_fin n
      have : IsNoetherian F (Fsub n) := isNoetherian_of_isNoetherianRing_of_finite F (Fsub n)
      let f : Fsub n →ₗ[F] JetPolys3 F := (projW n).domRestrict (Fsub n)
      have hrn := hrn_sub (projW n) (Fsub n)
      have hrange : LinearMap.range f = Submodule.map (projW n) (Fsub n) := by
        ext y; simp [f, LinearMap.mem_range, Submodule.mem_map]
      have hfin_map : Module.Finite F (Submodule.map (projW n) (Fsub n)) := by
        rw [← hrange]; exact Module.Finite.range f
      have hle_map : Module.finrank F (twoVarBlockImage F (q - n) (g + 3 * (n : ℤ)) (J - 3 * n) C m) ≤
          Module.finrank F (LinearMap.range f) := by
        rw [hrange]; exact Submodule.finrank_mono (hmap_ge n (Finset.mem_range.mpr hn))
      have hfin_inf : Module.Finite F (Fsub n ⊓ LinearMap.ker (projW n) : Submodule F (JetPolys3 F)) :=
        Module.Finite.of_injective (Submodule.inclusion inf_le_left) (Submodule.inclusion_injective inf_le_left)
      have hle_ker : Module.finrank F (Fsub (n + 1)) ≤
          Module.finrank F (Fsub n ⊓ LinearMap.ker (projW n) : Submodule F (JetPolys3 F)) :=
        Submodule.finrank_mono (le_inf (hF_anti n) (hF_ker n))
      rw [Finset.sum_range_succ]
      dsimp only [f] at hle_map
      omega
  have hfinal := htele (min D (min q (J / 3)) + 1) le_rfl
  rw [hF_zero] at hfinal
  omega

end TwoVarReduction

/-! ### Section 2: 5-Line Falling-Factorial Vandermonde Lower Bound (`twoVarBlock_finrank_ge_vand2`) -/

section Vandermonde2

open Classical
variable {F : Type*} [Field F]

abbrev Poly2F (F : Type*) [CommSemiring F] := MvPolynomial (Fin 2) F

def exp2 (a b : ℕ) : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![a, b]

@[simp] lemma exp2_0 (a b : ℕ) : exp2 a b 0 = a := rfl
@[simp] lemma exp2_1 (a b : ℕ) : exp2 a b 1 = b := rfl

/-- Falling factorial identity in `F`: `∏_{l < r} ((n : F) - l) = (r! : F) * (n.choose r : F)`. -/
private lemma prod_sub_eq_factorial_mul_choose (n r : ℕ) :
    (∏ l ∈ Finset.range r, ((n : F) - (l : F))) = (r.factorial : F) * (n.choose r : F) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, ih]
    by_cases hle : r ≤ n
    · have hnat : r.factorial * n.choose r * (n - r) = (r + 1).factorial * n.choose (r + 1) := by
        have h1 := Nat.choose_succ_right_eq n r
        have h2 : (r + 1).factorial = (r + 1) * r.factorial := Nat.factorial_succ r
        rw [h2]; nlinarith
      have hcast : ((n : F) - (r : F)) = ((n - r : ℕ) : F) := by rw [Nat.cast_sub hle]
      rw [hcast]
      have hcast2 : ((r.factorial * n.choose r * (n - r) : ℕ) : F) =
          (((r + 1).factorial * n.choose (r + 1) : ℕ) : F) := congrArg Nat.cast hnat
      push_cast at hcast2; exact hcast2
    · have hgt : n < r := by omega
      have hc1 : n.choose r = 0 := Nat.choose_eq_zero_of_lt hgt
      have hc2 : n.choose (r + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hc1, hc2]

/-- **5-Line Falling-Factorial Vandermonde Linear Independence:**
For any `k` distinct naturals `x : Fin k → ℕ` with `∀ i, x i < pCap`, if `k ≤ pCap` and
`∀ n, 0 < n → n < pCap → (n : F) ≠ 0`, then the `k` vectors
`v_i(r) := ((x i).choose r : F)` (`i, r : Fin k`) are linearly independent over `F`! -/
private lemma choose_cols_linearIndependent {pCap k : ℕ}
    (hp : ∀ n : ℕ, 0 < n → n < pCap → (n : F) ≠ 0)
    (hk : k ≤ pCap) (x : Fin k → ℕ)
    (hx_inj : Function.Injective x) (hx_lt : ∀ i, x i < pCap) :
    LinearIndependent F (fun i : Fin k => (fun r : Fin k => ((x i).choose r.1 : F))) := by
  let M : (Fin k → F) →ₗ[F] (Fin k → F) :=
    { toFun := fun α r => ∑ i : Fin k, α i * ((x i).choose r.1 : F)
      map_add' := fun α β => by ext r; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c α => by
        ext r; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]; ring_nf }
  let Mt : (Fin k → F) →ₗ[F] (Fin k → F) :=
    { toFun := fun β i => ∑ r : Fin k, β r * ((x i).choose r.1 : F)
      map_add' := fun β γ => by ext i; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c β => by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]; ring_nf }
  -- Step 1: Prove `Mt` is injective using polynomial root counting!
  have hMt_inj : Function.Injective Mt := by
    rw [injective_iff_map_eq_zero]
    intro β hβ
    have hfac_ne : ∀ r : Fin k, (r.1.factorial : F) ≠ 0 := fun r => by
      have hind : ∀ m : ℕ, m < pCap → (m.factorial : F) ≠ 0 := fun m => by
        induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm; rw [Nat.factorial_succ, Nat.cast_mul]
          exact mul_ne_zero (hp (m + 1) (Nat.succ_pos m) hm) (ih (by omega))
      exact hind r.1 (by omega)
    let Q (r : ℕ) : Polynomial F := ∏ l ∈ Finset.range r, (Polynomial.X - Polynomial.C (l : F))
    have hQ_monic : ∀ r, (Q r).Monic := fun r =>
      Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
    have hQ_deg : ∀ r, (Q r).natDegree = r := fun r => by
      dsimp only [Q]
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
      trans (∑ _l ∈ Finset.range r, 1)
      · exact Finset.sum_congr rfl fun l _ => Polynomial.natDegree_X_sub_C (l : F)
      · simp
    let P : Polynomial F := ∑ r : Fin k, Polynomial.C (β r / (r.1.factorial : F)) * Q r.1
    have hP_eval : ∀ i : Fin k, P.eval ((x i : ℕ) : F) = 0 := fun i => by
      have hi := congrFun hβ i
      dsimp only [Mt, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hi
      dsimp only [P]
      change Polynomial.evalRingHom ((x i : ℕ) : F) (∑ r : Fin k, Polynomial.C (β r / (r.1.factorial : F)) * Q r.1) = 0
      rw [map_sum]
      trans (∑ r : Fin k, β r * ((x i).choose r.1 : F))
      · apply Finset.sum_congr rfl; intro r _
        change (Polynomial.C (β r / (r.1.factorial : F)) * Q r.1).eval ((x i : ℕ) : F) = _
        rw [Polynomial.eval_mul, Polynomial.eval_C]
        have hQev : (Q r.1).eval ((x i : ℕ) : F) = (r.1.factorial : F) * ((x i).choose r.1 : F) := by
          dsimp only [Q]; rw [Polynomial.eval_prod]
          simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          exact prod_sub_eq_factorial_mul_choose (x i) r.1
        rw [hQev]; field_simp [hfac_ne r]
      · exact hi
    have hpts_inj : Function.Injective (fun i : Fin k => ((x i : ℕ) : F)) := fun i j hij => by
      dsimp only at hij
      apply hx_inj
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h0 : ((x j - x i : ℕ) : F) = 0 := by rw [Nat.cast_sub (le_of_lt hlt), hij, sub_self]
        exact hp (x j - x i) (by omega) (by have := hx_lt j; omega) h0
      · have h0 : ((x i - x j : ℕ) : F) = 0 := by rw [Nat.cast_sub (le_of_lt hgt), hij, sub_self]
        exact hp (x i - x j) (by omega) (by have := hx_lt i; omega) h0
    have hP_zero : P = 0 := by
      by_contra hPne
      have hdeg_lt : P.natDegree < k := by
        cases k with
        | zero => exact (hPne (by simp [P])).elim
        | succ k' =>
          refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le (Finset.univ : Finset (Fin (k' + 1))) _ (n := k') ?_) (Nat.lt_succ_self k')
          intro r _
          calc (Polynomial.C (β r / (r.1.factorial : F)) * Q r.1).natDegree
              ≤ (Polynomial.C (β r / (r.1.factorial : F))).natDegree + (Q r.1).natDegree :=
                Polynomial.natDegree_mul_le
            _ = r.1 := by rw [Polynomial.natDegree_C, zero_add, hQ_deg]
            _ ≤ k' := Nat.lt_succ_iff.mp r.2
      let rootsFin : Finset F := Finset.univ.image fun i : Fin k => ((x i : ℕ) : F)
      have hsub : rootsFin.val ⊆ P.roots := by
        intro a ha
        have ha' : a ∈ rootsFin := ha
        rw [Finset.mem_image] at ha'
        obtain ⟨i, _, rfl⟩ := ha'
        exact (Polynomial.mem_roots hPne).mpr (hP_eval i)
      have hcard_le : k ≤ P.roots.card := by
        calc k = (Finset.univ : Finset (Fin k)).card := by simp
          _ = rootsFin.card := (Finset.card_image_of_injective _ hpts_inj).symm
          _ = rootsFin.val.card := rfl
          _ ≤ P.roots.card := Multiset.card_le_card (Multiset.subset_iff.mpr hsub |> fun _ => by
              rw [Multiset.le_iff_subset rootsFin.nodup]; exact hsub)
      have hle_deg := Polynomial.card_roots' P
      omega
    -- Step 2: From `P = 0` and strictly increasing monic degrees `deg (Q r) = r`, deduce `β = 0`!
    ext r0
    by_contra hne
    have hnonempty : (Finset.univ.filter fun r : Fin k => β r ≠ 0).Nonempty :=
      ⟨r0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
    let S := Finset.univ.filter fun r : Fin k => β r ≠ 0
    let rmax : Fin k := S.max' hnonempty
    have hrmax_mem : rmax ∈ S := Finset.max'_mem S hnonempty
    have hrmax_ne : β rmax ≠ 0 := (Finset.mem_filter.mp hrmax_mem).2
    have hcoeff0 : P.coeff rmax.1 = 0 := by rw [hP_zero, Polynomial.coeff_zero]
    dsimp only [P] at hcoeff0
    rw [Polynomial.finsetSum_coeff] at hcoeff0
    rw [Finset.sum_eq_single rmax] at hcoeff0
    · have hlead : (Q rmax.1).coeff (Q rmax.1).natDegree = 1 := by
        rw [Polynomial.coeff_natDegree, (hQ_monic rmax.1).leadingCoeff]
      rw [hQ_deg rmax.1] at hlead
      rw [Polynomial.coeff_C_mul, hlead, mul_one, div_eq_zero_iff] at hcoeff0
      exact hcoeff0.elim hrmax_ne (hfac_ne rmax)
    · intro r _ hne_r
      by_cases hβr : β r = 0
      · simp [hβr]
      · have hrS : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβr⟩
        have hlt : r.1 < rmax.1 := lt_of_le_of_ne (Finset.le_max' S r hrS) (fun h => hne_r (Fin.ext h))
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hQ_deg]; exact hlt),
          mul_zero]
    · intro h'; exact (h' (Finset.mem_univ _)).elim
  -- Step 3: `Mt` injective on `Fin k → F` implies `Mt` surjective, hence `M` (its dual transpose) is injective!
  have hMt_surj : Function.Surjective Mt := LinearMap.injective_iff_surjective.mp hMt_inj
  rw [Fintype.linearIndependent_iff]
  intro α hα i0
  obtain ⟨β, hβ⟩ := hMt_surj (Pi.single i0 (1 : F))
  have hpair : ∑ r : Fin k, β r * (∑ i : Fin k, α i * ((x i).choose r.1 : F)) = 0 := by
    apply Finset.sum_eq_zero; intro r _
    have hr := congrFun hα r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr
    rw [hr, mul_zero]
  have hswap : ∑ r : Fin k, β r * (∑ i : Fin k, α i * ((x i).choose r.1 : F)) =
      ∑ i : Fin k, α i * Mt β i := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    dsimp only [Mt, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r _; ring
  rw [hswap, hβ] at hpair
  simpa [Pi.single_apply] using hpair

/-- Coefficient of `exp2 r (t - r)` in `(1 + u + v)^e0 * (u + v)^(t - c) * v^c` (`r ≤ t`, `c ≤ t`):
1. Every monomial `(a, b)` in the product has `a + b ≥ t`.
2. At `a + b = t`, the coefficient of `exp2 r (t - r)` is `((t - c).choose r : F)`! -/
private lemma coeff_vand2_vec (e0 t c : ℕ) (hc : c ≤ t) :
    let u : Poly2F F := MvPolynomial.X 0
    let v : Poly2F F := MvPolynomial.X 1
    let P : Poly2F F := (1 + u + v) ^ e0 * (u + v) ^ (t - c) * v ^ c
    (∀ d : Fin 2 →₀ ℕ, d 0 + d 1 < t → P.coeff d = 0) ∧
    (∀ r : ℕ, r ≤ t → P.coeff (exp2 r (t - r)) = ((t - c).choose r : F)) := by
  intro u v P
  have hdeg_mul : ∀ {k₁ k₂ : ℕ} {A B : Poly2F F},
      (∀ d, d 0 + d 1 < k₁ → A.coeff d = 0) → (∀ d, d 0 + d 1 < k₂ → B.coeff d = 0) →
      ∀ d, d 0 + d 1 < k₁ + k₂ → (A * B).coeff d = 0 := by
    intro k₁ k₂ A B hA hB d hd
    rw [MvPolynomial.coeff_mul]
    apply Finset.sum_eq_zero; rintro ⟨d₁, d₂⟩ hmem
    rw [Finset.mem_antidiagonal] at hmem
    have hsum : (d₁ 0 + d₁ 1) + (d₂ 0 + d₂ 1) = d 0 + d 1 := by
      have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hmem
      have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hmem
      simp at h0 h1; omega
    by_cases h1 : d₁ 0 + d₁ 1 < k₁
    · rw [hA d₁ h1, zero_mul]
    · rw [hB d₂ (by omega), mul_zero]
  have hdeg_pow : ∀ {k₁ : ℕ} {A : Poly2F F} (n : ℕ),
      (∀ d, d 0 + d 1 < k₁ → A.coeff d = 0) →
      ∀ d, d 0 + d 1 < n * k₁ → (A ^ n).coeff d = 0 := by
    intro k₁ A n hA
    induction n with
    | zero => intro d hd; simp at hd
    | succ n ih => rw [pow_succ, Nat.succ_mul]; exact hdeg_mul ih hA
  have h_uv : ∀ d : Fin 2 →₀ ℕ, d 0 + d 1 < 1 → (u + v).coeff d = 0 := fun d hd => by
    have hd0 : d = 0 := by ext j; fin_cases j <;> simp <;> omega
    subst hd0; simp [u, v, MvPolynomial.coeff_X]
  have h_v : ∀ d : Fin 2 →₀ ℕ, d 0 + d 1 < 1 → v.coeff d = 0 := fun d hd => by
    have hd0 : d = 0 := by ext j; fin_cases j <;> simp <;> omega
    subst hd0; simp [v, MvPolynomial.coeff_X]
  have hQ_ge : ∀ d : Fin 2 →₀ ℕ, d 0 + d 1 < t → ((u + v) ^ (t - c) * v ^ c).coeff d = 0 := by
    intro d hd
    have h1 := hdeg_mul (hdeg_pow (t - c) h_uv) (hdeg_pow c h_v) d (by omega)
    exact h1
  constructor
  · intro d hd
    have h0 : ∀ d' : Fin 2 →₀ ℕ, d' 0 + d' 1 < 0 → ((1 + u + v) ^ e0).coeff d' = 0 := fun _ h => by omega
    have h1 := hdeg_mul h0 hQ_ge d (by omega)
    simpa [P, mul_assoc] using h1
  · intro r hr
    -- Split `(1 + u + v)^e0 = 1 + R` where `R` has `coeff 0 = 0`, so every term of `R` has `d 0 + d 1 ≥ 1`!
    let R : Poly2F F := (1 + u + v) ^ e0 - 1
    have hR_ge : ∀ d : Fin 2 →₀ ℕ, d 0 + d 1 < 1 → R.coeff d = 0 := fun d hd => by
      have hd0 : d = 0 := by ext j; fin_cases j <;> simp <;> omega
      subst hd0; dsimp only [R]
      rw [← MvPolynomial.constantCoeff_eq, map_sub, map_pow, map_add, map_add, map_one,
        MvPolynomial.constantCoeff_X, MvPolynomial.constantCoeff_X]
      simp
    have hP_split : P = (u + v) ^ (t - c) * v ^ c + R * ((u + v) ^ (t - c) * v ^ c) := by
      dsimp only [P, R]; ring
    rw [hP_split, MvPolynomial.coeff_add,
      hdeg_mul hR_ge hQ_ge (exp2 r (t - r)) (by simp; omega), add_zero]
    -- Compute `((u + v) ^ (t - c) * v ^ c).coeff (exp2 r (t - r))` via `add_pow`!
    rw [add_pow, Finset.sum_mul, MvPolynomial.coeff_sum]
    have hterm (k : ℕ) : (u ^ k * v ^ (t - c - k) * ↑((t - c).choose k) * v ^ c).coeff (exp2 r (t - r)) =
        if k = r ∧ r ≤ t - c then ((t - c).choose k : F) else 0 := by
      have hmon : u ^ k * v ^ (t - c - k) * ↑((t - c).choose k) * v ^ c =
          MvPolynomial.monomial (exp2 k (t - c - k + c)) ((t - c).choose k : F) := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_two]
        simp only [exp2_0, exp2_1, pow_add, map_natCast, u, v]; ring
      rw [hmon, MvPolynomial.coeff_monomial]
      by_cases hkr : k = r ∧ r ≤ t - c
      · have heq : exp2 k (t - c - k + c) = exp2 r (t - r) := by
          ext j; fin_cases j <;> simp <;> omega
        rw [ite_eq_left heq, ite_eq_left hkr]
      · rw [ite_eq_right hkr, ite_eq_right]
        intro heq; apply hkr
        have h0 : k = r := by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
        have h1 : t - c - k + c = t - r := by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
        exact ⟨h0, by omega⟩
    rw [Finset.sum_congr rfl fun k _ => hterm k]
    by_cases hle : r ≤ t - c
    · rw [Finset.sum_eq_single r]
      · rw [ite_eq_left ⟨rfl, hle⟩]
      · intro k _ hne; rw [ite_eq_right (fun h => hne h.1)]
      · intro h'; exact (h' (Finset.mem_range.mpr (by omega))).elim
    · rw [Finset.sum_eq_zero, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      intro k _; rw [ite_eq_right (fun h => hle h.2)]

/-- **Main 2-Variable Vandermonde Lower Bound (`twoVarBlock_finrank_ge_vand2`):**
Over ANY field `F` with `∀ n, 0 < n → n < pCap → (n : F) ≠ 0`, `twoVarVand2LB` is a valid
`TwoVarBlockLB F pCap` lower bound on BOTH stabilized AND finite-`q'` blocks! -/
theorem twoVarBlock_finrank_ge_vand2 {pCap : ℕ}
    (hp : ∀ n : ℕ, 0 < n → n < pCap → (n : F) ≠ 0) :
    TwoVarBlockLB F pCap twoVarVand2LB := by
  intro q' g' J' C' m' hpCap
  unfold twoVarVand2LB
  set M' : ℕ := ((m' : ℤ) - g' - (q' : ℤ)).toNat
  dsimp only
  split_ifs with hM0
  · exact Nat.zero_le _
  · -- Linear map `ev2Lin : JetPolys3 F →ₗ[F] Poly2F F` via `(Y, Z, E, W) ↦ (u, 1, -v, 0)` and `X_poly ↦ 1`!
    let ev2 : JetPolys3 F →+* Poly2F F :=
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Polynomial.evalRingHom 1))
        ![MvPolynomial.X 0, 1, -MvPolynomial.X 1, 0]
    let ev2Lin : JetPolys3 F →ₗ[F] Poly2F F :=
      { toFun := ev2
        map_add' := map_add ev2
        map_smul' := fun c P => by
          change ev2 (c • P) = c • ev2 P
          have hsm : c • P = MvPolynomial.C (Polynomial.C c) * P := by
            rw [Algebra.smul_def]; rfl
          rw [hsm, map_mul]
          have hC : ev2 (MvPolynomial.C (Polynomial.C c)) = MvPolynomial.C c := by simp [ev2]
          rw [hC, Algebra.smul_def, MvPolynomial.algebraMap_eq] }
    have hev2_mono : ∀ (e : Fin 4 →₀ ℕ) (a : ℕ) (c : F),
        ev2Lin (mono3 e a c) =
          if e 3 = 0 then MvPolynomial.monomial (exp2 (e 0) (e 2)) ((-1 : F) ^ (e 2) * c) else 0 := by
      intro e a c
      change ev2 (mono3 e a c) = _
      rw [mono3_decomp, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]
      simp only [ev2, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', RingHom.comp_apply,
        Polynomial.coe_evalRingHom, Polynomial.eval_monomial, one_pow, mul_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      split_ifs with he3
      · rw [he3, pow_zero, mul_one, MvPolynomial.monomial_eq,
          Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_two,
          exp2_0, exp2_1, map_mul, map_pow, map_neg, map_one, neg_pow]
        ring
      · simp [zero_pow he3]
    -- Truncation `trunc2 : Poly2F F →ₗ[F] Poly2F F` matching `quadTrunc m'` on `blockSubspace q' g'`!
    let keep2 (d : Fin 2 →₀ ℕ) : Prop :=
      d 0 + d 1 ≤ q' ∧ d 1 + 3 * d 0 < M' ∧ 0 ≤ g' + (q' : ℤ) + (d 1 : ℤ) - (d 0 : ℤ)
    let trunc2Fun (P : Poly2F F) : Poly2F F :=
      ∑ d ∈ P.support.filter (fun d => keep2 d), MvPolynomial.monomial d (P.coeff d)
    have hcoeff_trunc2Fun (P : Poly2F F) (d : Fin 2 →₀ ℕ) :
        (trunc2Fun P).coeff d = if keep2 d then P.coeff d else 0 := by
      unfold trunc2Fun
      rw [MvPolynomial.coeff_sum]; simp_rw [MvPolynomial.coeff_monomial]; rw [Finset.sum_ite_eq']
      by_cases hk : keep2 d
      · by_cases hs : d ∈ P.support
        · simp [hk, hs]
        · simp [hk, hs, MvPolynomial.notMem_support_iff.mp hs]
      · simp [hk]
    let trunc2 : Poly2F F →ₗ[F] Poly2F F :=
      { toFun := trunc2Fun
        map_add' := fun P Q => by
          ext d; rw [MvPolynomial.coeff_add, hcoeff_trunc2Fun, hcoeff_trunc2Fun, hcoeff_trunc2Fun,
            MvPolynomial.coeff_add]; split_ifs <;> simp
        map_smul' := fun c P => by
          ext d; simp only [RingHom.id_apply, MvPolynomial.coeff_smul, smul_eq_mul]
          rw [hcoeff_trunc2Fun, hcoeff_trunc2Fun, MvPolynomial.coeff_smul, smul_eq_mul]; split_ifs <;> simp }
    have hcoeff_trunc2 (P : Poly2F F) (d : Fin 2 →₀ ℕ) :
        (trunc2 P).coeff d = if keep2 d then P.coeff d else 0 := hcoeff_trunc2Fun P d
    have hev2_trunc : ∀ Q ∈ blockSubspace (F := F) q' g',
        ev2Lin (projW 0 (quadTrunc m' Q)) = trunc2 (ev2Lin Q) := by
      intro Q hQ
      have hsum_ev2 : ∀ R : JetPolys3 F, ev2Lin R =
          ∑ ea ∈ supp3 R,
            if ea.1 3 = 0 then MvPolynomial.monomial (exp2 (ea.1 0) (ea.1 2)) ((-1 : F) ^ (ea.1 2) * coeff3 R ea.1 ea.2)
            else 0 := fun R => by
        conv_lhs => rw [jetPolys3_as_sum R, map_sum]
        apply Finset.sum_congr rfl; intro ea _; exact hev2_mono ea.1 ea.2 _
      ext d
      rw [hcoeff_trunc2, hsum_ev2, hsum_ev2, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
      have huniq : ∀ R ∈ blockSubspace (F := F) q' g',
          (∑ ea ∈ supp3 R,
            (if ea.1 3 = 0 then MvPolynomial.monomial (exp2 (ea.1 0) (ea.1 2)) ((-1 : F) ^ (ea.1 2) * coeff3 R ea.1 ea.2)
             else 0)).coeff d =
          if d 0 + d 1 ≤ q' ∧ 0 ≤ g' + (q' : ℤ) + (d 1 : ℤ) - (d 0 : ℤ) then
            (-1 : F) ^ (d 1) * coeff3 R (exp4 (d 0) (q' - d 0 - d 1) (d 1) 0)
              (g' + (q' : ℤ) + (d 1 : ℤ) - (d 0 : ℤ)).toNat
          else 0 := by
        intro R hR
        rw [MvPolynomial.coeff_sum]
        split_ifs with hcond
        · let ea0 := (exp4 (d 0) (q' - d 0 - d 1) (d 1) 0, (g' + (q' : ℤ) + (d 1 : ℤ) - (d 0 : ℤ)).toNat)
          by_cases hs : ea0 ∈ supp3 R
          · rw [Finset.sum_eq_single ea0]
            · have heq : exp2 (ea0.1 0) (ea0.1 2) = d := by ext j; fin_cases j <;> simp [ea0]
              rw [ite_eq_left (by simp [ea0]), MvPolynomial.coeff_monomial, ite_eq_left heq]; simp [ea0]
            · intro ea hea hne
              split_ifs with he3
              · rw [MvPolynomial.coeff_monomial, ite_eq_right]; intro heq; apply hne
                have hbg := hR ea.1 ea.2 (mem_supp3_iff.mp hea)
                have h0 : ea.1 0 = d 0 := by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
                have h2 : ea.1 2 = d 1 := by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
                apply Prod.ext
                · ext j; fin_cases j <;> simp [ea0, h0, h2, he3]
                  unfold quadGrade at hbg; omega
                · dsimp only [ea0]; unfold quadGrade quadBlockG quadJetOrder at hbg; omega
              · simp
            · intro h'; exact (h' hs).elim
          · rw [Finset.sum_eq_zero]
            · have hc0 : coeff3 R ea0.1 ea0.2 = 0 := by by_contra h; exact hs (mem_supp3_iff.mpr h)
              change 0 = (-1 : F) ^ (d 1) * coeff3 R ea0.1 ea0.2; rw [hc0, mul_zero]
            · intro ea hea
              split_ifs with he3
              · rw [MvPolynomial.coeff_monomial, ite_eq_right]; intro heq; apply hs
                have hbg := hR ea.1 ea.2 (mem_supp3_iff.mp hea)
                have h0 : ea.1 0 = d 0 := by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
                have h2 : ea.1 2 = d 1 := by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
                have heq_ea : ea = ea0 := by
                  apply Prod.ext
                  · ext j; fin_cases j <;> simp [ea0, h0, h2, he3]
                    unfold quadGrade at hbg; omega
                  · dsimp only [ea0]; unfold quadGrade quadBlockG quadJetOrder at hbg; omega
                rwa [← heq_ea]
              · simp
        · apply Finset.sum_eq_zero; intro ea hea
          split_ifs with he3
          · rw [MvPolynomial.coeff_monomial, ite_eq_right]; intro heq; apply hcond
            have hbg := hR ea.1 ea.2 (mem_supp3_iff.mp hea)
            have h0 : ea.1 0 = d 0 := by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
            have h2 : ea.1 2 = d 1 := by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
            unfold quadGrade quadBlockG quadJetOrder at hbg; omega
          · simp
      have hproj_blk : projW 0 (quadTrunc m' Q) ∈ blockSubspace (F := F) q' g' := by
        intro e a hnz; rw [coeff3_projW] at hnz
        split_ifs at hnz with he3
        · rw [coeff3_quadTrunc] at hnz; split_ifs at hnz with hlt
          · have hbg := hQ _ _ hnz
            have he_eq : exp4 (e 0) (e 1) (e 2) 0 = e := by ext j; fin_cases j <;> simp [he3]
            rwa [he_eq] at hbg
          · exact (hnz rfl).elim
        · exact (hnz rfl).elim
      have hL := huniq _ hproj_blk
      have hR := huniq Q hQ
      rw [MvPolynomial.coeff_sum] at hL hR
      rw [hL, hR]
      by_cases hcond : d 0 + d 1 ≤ q' ∧ 0 ≤ g' + (q' : ℤ) + (d 1 : ℤ) - (d 0 : ℤ)
      · rw [ite_eq_left hcond, ite_eq_left hcond, coeff3_projW, ite_eq_left (by simp), coeff3_quadTrunc]
        have he4 : exp4 (exp4 (d 0) (q' - d 0 - d 1) (d 1) 0 0)
            (exp4 (d 0) (q' - d 0 - d 1) (d 1) 0 1)
            (exp4 (d 0) (q' - d 0 - d 1) (d 1) 0 2) 0 = exp4 (d 0) (q' - d 0 - d 1) (d 1) 0 := by
          ext j; fin_cases j <;> simp
        rw [he4]
        have hcw_iff : contactWeight (exp4 (d 0) (q' - d 0 - d 1) (d 1) 0)
            (g' + (q' : ℤ) + (d 1 : ℤ) - (d 0 : ℤ)).toNat < m' ↔ d 1 + 3 * d 0 < M' := by
          unfold contactWeight; simp only [exp4_0]; omega
        by_cases hMlt : d 1 + 3 * d 0 < M'
        · rw [ite_eq_left (hcw_iff.mpr hMlt), ite_eq_left ⟨hcond.1, hMlt, hcond.2⟩]
        · rw [ite_eq_right (fun h => hMlt (hcw_iff.mp h)), mul_zero, ite_eq_right (fun h => hMlt h.2.1)]
      · rw [ite_eq_right hcond, ite_eq_right hcond, ite_eq_right (fun h => hcond ⟨h.1, h.2.2⟩)]
    -- Map `twoVarBlockImage` into `Poly2F F` via `ev2Lin`:
    let Img2 : Submodule F (Poly2F F) := Submodule.map ev2Lin (twoVarBlockImage F q' g' J' C' m')
    have hfin_twoVar : Module.Finite F (twoVarBlockImage F q' g' J' C' m') := by
      unfold twoVarBlockImage blockImage
      haveI : Module.Finite F (Submodule.span F (((blockColSet q' J' C' 0 q' g').image fun ea =>
          quadTrunc m' (pureQuadShift (mono3 ea.1 ea.2 (1 : F)))) : Set (JetPolys3 F))) :=
        Module.Finite.span_of_finite F (Finset.finite_toSet _)
      exact Module.Finite.map _ (projW 0)
    have hfin_Img2 : Module.Finite F Img2 := Module.Finite.map _ ev2Lin
    have hImg2_le : Module.finrank F Img2 ≤ Module.finrank F (twoVarBlockImage F q' g' J' C' m') := by
      let f := ev2Lin.domRestrict (twoVarBlockImage F q' g' J' C' m')
      have hr : LinearMap.range f = Img2 := by ext y; simp [f, Img2, LinearMap.mem_range, Submodule.mem_map]
      rw [← hr]; exact LinearMap.finrank_range_le f
    -- Show every `trunc2 ((1 + u + v)^(q' - c - hi_c) * (u + v)^(t - c) * v^c)` lies in `Img2`!
    let u : Poly2F F := MvPolynomial.X 0
    let v : Poly2F F := MvPolynomial.X 1
    have hcol_in_Img2 : ∀ (c b : ℕ), c ≤ min C' (min q' (J' / 2)) →
        (-g' - 2 * (c : ℤ)).toNat ≤ b → b ≤ min (q' - c) (J' - 2 * c) →
        trunc2 ((1 + u + v) ^ (q' - b - c) * v ^ c) ∈ Img2 := by
      intro c b hc hlo hhi
      let e := exp4 (q' - b - c) b c 0
      let aX := (g' + (b : ℤ) + 2 * (c : ℤ)).toNat
      have hbox : QuadBox q' J' C' 0 e := by unfold QuadBox quadGrade quadJetOrder; simp [e]; omega
      have hq : quadGrade e = q' := by unfold quadGrade; simp [e]; omega
      have hg : quadBlockG e aX = g' := by dsimp only [aX]; unfold quadBlockG quadJetOrder; simp [e]; omega
      have hmem_blk : quadTrunc m' (pureQuadShift (mono3 e aX (1 : F))) ∈ blockImage m' q' J' C' 0 q' g' :=
        Submodule.subset_span (Finset.mem_image.mpr ⟨(e, aX), mem_blockColSet hbox hq hg, rfl⟩)
      have hmem_tv : projW 0 (quadTrunc m' (pureQuadShift (mono3 e aX (1 : F)))) ∈ twoVarBlockImage F q' g' J' C' m' :=
        ⟨_, hmem_blk, rfl⟩
      have hmem_img : (-1 : F) ^ c • ev2Lin (projW 0 (quadTrunc m' (pureQuadShift (mono3 e aX (1 : F))))) ∈ Img2 :=
        Submodule.smul_mem _ _ ⟨_, hmem_tv, rfl⟩
      rw [hev2_trunc _ (by rw [← hq, ← hg]; exact pureQuadShift_mem_block)] at hmem_img
      have hev_pq : ev2Lin (pureQuadShift (mono3 e aX (1 : F))) =
          (-1 : F) ^ c • ((1 + u + v) ^ (q' - b - c) * v ^ c) := by
        change ev2 (pureQuadShift (mono3 e aX (1 : F))) = _
        have hpq : pureQuadShift (mono3 e aX (1 : F)) =
            MvPolynomial.C (Polynomial.monomial aX (1 : F)) *
              (MvPolynomial.X 0 + MvPolynomial.C Polynomial.X * MvPolynomial.X 1 -
                MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 2 + MvPolynomial.C (Polynomial.X ^ 3) * MvPolynomial.X 3) ^ e 0 *
              (MvPolynomial.X 1 : JetPolys3 F) ^ e 1 * (MvPolynomial.X 2 : JetPolys3 F) ^ e 2 *
              (MvPolynomial.X 3 : JetPolys3 F) ^ e 3 := by
          rw [mono3_decomp, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
            pureQuadShift_C, pureQuadShift_X0, pureQuadShift_X1, pureQuadShift_X2, pureQuadShift_X3]
          ring
        rw [hpq, map_mul, map_mul, map_mul, map_mul, map_pow ev2, map_pow ev2, map_pow ev2, map_pow ev2]
        have hC : ev2 (MvPolynomial.C (Polynomial.monomial aX (1 : F))) = 1 := by simp [ev2]
        have hX0 : ev2 (MvPolynomial.X 0 + MvPolynomial.C Polynomial.X * MvPolynomial.X 1 -
            MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 2 + MvPolynomial.C (Polynomial.X ^ 3) * MvPolynomial.X 3) =
            1 + u + v := by simp [ev2, u, v]; ring
        have hX1 : ev2 (MvPolynomial.X 1) = 1 := by simp [ev2]
        have hX2 : ev2 (MvPolynomial.X 2) = -v := by simp [ev2, v]
        have hX3 : ev2 (MvPolynomial.X 3) = 0 := by simp [ev2]
        rw [hC, hX0, hX1, hX2, hX3, one_mul, one_pow, mul_one, show e 3 = 0 by rfl, pow_zero, mul_one,
          show e 0 = q' - b - c by rfl, show e 2 = c by rfl, neg_pow,
          Algebra.smul_def, MvPolynomial.algebraMap_eq, map_pow, map_neg, map_one]
        ring
      rw [hev_pq, map_smul, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul] at hmem_img
      exact hmem_img
    have hvand_in_Img2 : ∀ (t c : ℕ), c ≤ min C' (min q' (min (J' / 2) t)) →
        let lo : ℕ := (-g' - 2 * (c : ℤ)).toNat
        let hi : ℕ := min (q' - c) (J' - 2 * c)
        lo ≤ hi → t - c ≤ hi - lo →
        trunc2 ((1 + u + v) ^ (q' - c - hi) * (u + v) ^ (t - c) * v ^ c) ∈ Img2 := by
      intro t c hc lo hi hle htc
      have hexp : (1 + u + v) ^ (q' - c - hi) * (u + v) ^ (t - c) * v ^ c =
          ∑ k ∈ Finset.range (t - c + 1),
            ((-1 : F) ^ (t - c - k) * ((t - c).choose k : F)) •
              ((1 + u + v) ^ (q' - (hi - k) - c) * v ^ c) := by
        have hsub : u + v = (1 + u + v) + (-1 : Poly2F F) := by ring
        rw [hsub, add_pow (1 + u + v) (-1 : Poly2F F), Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro k hk; rw [Finset.mem_range] at hk
        have hpow_eq : q' - (hi - k) - c = (q' - c - hi) + k := by omega
        rw [hpow_eq, pow_add, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, map_pow,
          map_neg, map_one, map_natCast]
        ring
      rw [hexp, map_sum]
      apply Submodule.sum_mem; intro k hk; rw [Finset.mem_range] at hk
      rw [map_smul]; apply Submodule.smul_mem
      exact hcol_in_Img2 c (hi - k) (by omega) (by omega) (by omega)
    -- For each `t < min (q' + 1) M'`, pick a subset `T_t ⊆ S_t` of cardinality `min K_t cap_t`!
    let N_t := min (q' + 1) M'
    let S_t (t : ℕ) : Finset ℕ :=
      (Finset.range (min C' (min q' (min (J' / 2) t)) + 1)).filter fun (c : ℕ) =>
        let lo : ℕ := (-g' - 2 * (c : ℤ)).toNat
        let hi : ℕ := min (q' - c) (J' - 2 * c)
        lo ≤ hi ∧ t - c ≤ hi - lo
    let cap_t (t : ℕ) : ℕ :=
      let cap_r1 : ℕ := (g' + (q' : ℤ) + (t : ℤ)).toNat / 2
      let cap_r2 : ℕ := (M' - 1 - t) / 2
      if 0 ≤ g' + (q' : ℤ) + (t : ℤ) then min t (min cap_r1 cap_r2) + 1 else 0
    have hex_T : ∀ t : Fin N_t, ∃ T : Finset ℕ, T ⊆ S_t t.1 ∧ T.card = min (S_t t.1).card (cap_t t.1) :=
      fun t => Finset.exists_subset_card_eq (min_le_left _ _)
    choose T hT_sub hT_card using hex_T
    let vec (p : Σ t : Fin N_t, T t) : Poly2F F :=
      let hi : ℕ := min (q' - p.2.1) (J' - 2 * p.2.1)
      trunc2 ((1 + u + v) ^ (q' - p.2.1 - hi) * (u + v) ^ (p.1.1 - p.2.1) * v ^ p.2.1)
    have hvec_mem : ∀ p, vec p ∈ Img2 := fun ⟨t, ⟨c, hc⟩⟩ => by
      have hcS := Finset.mem_filter.mp (hT_sub t hc)
      exact hvand_in_Img2 t.1 c (by have := Finset.mem_range.mp hcS.1; omega) hcS.2.1 hcS.2.2
    -- Prove `LinearIndependent F vec` by minimal `t₀` + `choose_cols_linearIndependent`!
    have hvec_li : LinearIndependent F vec := by
      rw [Fintype.linearIndependent_iff]
      intro α hα
      by_contra hnot
      push Not at hnot
      obtain ⟨p0, hp0⟩ := hnot
      let badT : Finset (Fin N_t) := Finset.univ.filter fun t => ∃ c : T t, α ⟨t, c⟩ ≠ 0
      have hbad_ne : badT.Nonempty := ⟨p0.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p0.2, hp0⟩⟩⟩
      let t0 : Fin N_t := badT.min' hbad_ne
      have ht0_mem : t0 ∈ badT := Finset.min'_mem badT hbad_ne
      obtain ⟨c0, hc0_ne⟩ := (Finset.mem_filter.mp ht0_mem).2
      let k := (T t0).card
      have hk_eq : k = min (S_t t0.1).card (cap_t t0.1) := hT_card t0
      have hk_le_cap : k ≤ cap_t t0.1 := hk_eq ▸ min_le_right _ _
      have hk_pos : 0 < k := Finset.card_pos.mpr ⟨c0.1, c0.2⟩
      have hcap_pos : 0 < cap_t t0.1 := lt_of_lt_of_le hk_pos hk_le_cap
      have hgqt_nn : 0 ≤ g' + (q' : ℤ) + (t0.1 : ℤ) := by
        by_contra hneg; dsimp only [cap_t] at hcap_pos; rw [ite_eq_right hneg] at hcap_pos; omega
      -- Every `r < k` satisfies `keep2 (exp2 r (t0.1 - r))`!
      have hkeep_r : ∀ r : Fin k, keep2 (exp2 r.1 (t0.1 - r.1)) ∧ r.1 ≤ t0.1 := by
        intro r
        have hr_lt : r.1 < cap_t t0.1 := lt_of_lt_of_le r.2 hk_le_cap
        dsimp only [cap_t] at hr_lt; rw [ite_eq_left hgqt_nn] at hr_lt
        have hr_t : r.1 ≤ t0.1 := by omega
        have hr_r1 : r.1 ≤ (g' + (q' : ℤ) + (t0.1 : ℤ)).toNat / 2 := by omega
        have hr_r2 : r.1 ≤ (M' - 1 - t0.1) / 2 := by omega
        have ht0_lt : t0.1 < N_t := t0.2
        refine ⟨⟨by simp; omega, by simp; omega, by simp; omega⟩, hr_t⟩
      -- Extract coefficient at `exp2 r (t0.1 - r)` for every `r : Fin k`!
      have hsum_t0 : ∀ r : Fin k,
          ∑ c : T t0, α ⟨t0, c⟩ * (((t0.1 - c.1).choose r.1) : F) = 0 := by
        intro r
        have hcoef := congrArg (fun P : Poly2F F => P.coeff (exp2 r.1 (t0.1 - r.1))) hα
        rw [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero] at hcoef
        change _ = (0 : F) at hcoef
        rw [Fintype.sum_sigma] at hcoef
        rw [Finset.sum_eq_single t0] at hcoef
        · rw [← hcoef]; apply Finset.sum_congr rfl; intro c _
          rw [MvPolynomial.coeff_smul, smul_eq_mul]
          congr 1
          dsimp only [vec]; rw [hcoeff_trunc2, ite_eq_left (hkeep_r r).1]
          have hc_le : c.1 ≤ t0.1 := by
            have := Finset.mem_range.mp (Finset.mem_filter.mp (hT_sub t0 c.2)).1; omega
          exact ((coeff_vand2_vec (F := F) _ t0.1 c.1 hc_le).2 r.1 (hkeep_r r).2).symm
        · intro t _ hne_t
          rcases lt_or_gt_of_ne hne_t with hlt | hgt
          · apply Finset.sum_eq_zero; intro c _
            have hα0 : α ⟨t, c⟩ = 0 := by
              by_contra hnz
              have ht_bad : t ∈ badT := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨c, hnz⟩⟩
              exact not_le_of_gt hlt (Finset.min'_le badT t ht_bad)
            rw [hα0, zero_smul]; simp
          · apply Finset.sum_eq_zero; intro c _
            rw [MvPolynomial.coeff_smul, smul_eq_mul]
            dsimp only [vec]; rw [hcoeff_trunc2, ite_eq_left (hkeep_r r).1]
            have hc_le : c.1 ≤ t.1 := by
              have := Finset.mem_range.mp (Finset.mem_filter.mp (hT_sub t c.2)).1; omega
            have hdeg_lt : (exp2 r.1 (t0.1 - r.1)) 0 + (exp2 r.1 (t0.1 - r.1)) 1 < t.1 := by
              simp; have := (hkeep_r r).2; have hval : t0.1 < t.1 := hgt; omega
            rw [(coeff_vand2_vec _ t.1 c.1 hc_le).1 _ hdeg_lt, mul_zero]
        · intro h'; exact (h' (Finset.mem_univ _)).elim
      -- Apply `choose_cols_linearIndependent` to `T t0 ≃ Fin k`!
      let eT : Fin k ≃ T t0 := (Fintype.equivFinOfCardEq (Fintype.card_coe (T t0))).symm
      let x : Fin k → ℕ := fun i => t0.1 - (eT i).1
      have hx_lt : ∀ i, x i < pCap := fun i => by have := t0.2; dsimp only [x]; omega
      have hx_inj : Function.Injective x := fun i j hij => by
        have hci : (eT i).1 ≤ t0.1 := by
          have := Finset.mem_range.mp (Finset.mem_filter.mp (hT_sub t0 (eT i).2)).1; omega
        have hcj : (eT j).1 ≤ t0.1 := by
          have := Finset.mem_range.mp (Finset.mem_filter.mp (hT_sub t0 (eT j).2)).1; omega
        apply eT.injective; apply Subtype.ext; dsimp only [x] at hij; omega
      have hk_le_pCap : k ≤ pCap := by
        have hr_le : cap_t t0.1 ≤ t0.1 + 1 := by
          dsimp only [cap_t]; rw [ite_eq_left hgqt_nn]; omega
        have := t0.2; omega
      have hli_k := choose_cols_linearIndependent (F := F) hp hk_le_pCap x hx_inj hx_lt
      have hcomb : ∑ i : Fin k, α ⟨t0, eT i⟩ • (fun r : Fin k => ((x i).choose r.1 : F)) = 0 := by
        ext r; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        have hsum_eq : ∑ i : Fin k, α ⟨t0, eT i⟩ * ((x i).choose r.1 : F) =
            ∑ c : T t0, α ⟨t0, c⟩ * ((t0.1 - c.1).choose r.1 : F) :=
          Fintype.sum_equiv eT _ _ fun _ => rfl
        rw [hsum_eq]; exact hsum_t0 r
      have hzero := (Fintype.linearIndependent_iff.mp hli_k) (fun i => α ⟨t0, eT i⟩) hcomb (eT.symm c0)
      rw [Equiv.apply_symm_apply] at hzero
      exact hc0_ne hzero
    -- Conclude `∑_{t < N_t} min K_t cap_t ≤ finrank F Img2 ≤ finrank F (twoVarBlockImage ...)`!
    have hspan_le : Submodule.span F (Set.range vec) ≤ Img2 := by
      rw [Submodule.span_le]; rintro _ ⟨p, rfl⟩; exact hvec_mem p
    have hcard_sigma : Fintype.card (Σ t : Fin N_t, T t) =
        ∑ t ∈ Finset.range N_t, min (S_t t).card (cap_t t) := by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_coe]
      trans (∑ x : Fin N_t, if h : x.1 < N_t then (T ⟨x.1, h⟩).card else 0)
      · apply Finset.sum_congr rfl; intro x _; simp [x.2]
      · rw [Fin.sum_univ_eq_sum_range (fun t => if h : t < N_t then (T ⟨t, h⟩).card else 0)]
        apply Finset.sum_congr rfl; intro t ht; rw [Finset.mem_range] at ht
        rw [dif_pos ht, hT_card ⟨t, ht⟩]
    calc (∑ t ∈ Finset.range N_t, min (S_t t).card (cap_t t))
        = Fintype.card (Σ t : Fin N_t, T t) := hcard_sigma.symm
      _ = Module.finrank F (Submodule.span F (Set.range vec)) := (finrank_span_eq_card hvec_li).symm
      _ ≤ Module.finrank F Img2 := Submodule.finrank_mono hspan_le
      _ ≤ Module.finrank F (twoVarBlockImage F q' g' J' C' m') := hImg2_le

end Vandermonde2

/-! ### Section 3: Full Block & Total Node-Rank Lower Bounds (`quad_block_lb_both`, `quadLocalRank_ge_rank3LB`) -/

section FullRankLowerBound

open Classical
variable {F : Type*} [Field F]

/-- Direct `(q, g)` block lower bound from any `TwoVarBlockLB F pCap lb2`. -/
theorem finrank_blockImage_ge_lbDir {pCap : ℕ} {lb2 : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ}
    (hlb2 : TwoVarBlockLB F pCap lb2) {m B J C D q : ℕ} {g : ℤ}
    (hq_lt : q + 1 ≤ pCap) :
    quadBlockLBDir lb2 m B J C D q g ≤ Module.finrank F (blockImage (F := F) m B J C D q g) := by
  unfold quadBlockLBDir
  split_ifs with hqB
  · refine (Finset.sum_le_sum fun d hd => ?_).trans (finrank_blockImage_ge_sum_twoVar hqB)
    exact hlb2 (q - d) (g + 3 * (d : ℤ)) (J - 3 * d) C m (by omega)
  · exact Nat.zero_le _

/-- Stabilized `s <-> M` block lower bound `stabLBBoth lb2 s J M ≤ finrank (phiPlusImage F s J M)`. -/
theorem finrank_phiPlusImage_ge_stabLBBoth {pCap : ℕ} {lb2 : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ}
    (hlb2 : TwoVarBlockLB F pCap lb2) {s J M : ℕ}
    (hs : 1 ≤ s) (hsJ : s ≤ J) (hM : 1 ≤ M) (hMJ : M ≤ J) (hJM_lt : J + 1 ≤ pCap) :
    stabLBBoth lb2 s J M ≤ Module.finrank F (phiPlusImage F s J M) := by
  unfold stabLBBoth
  set qRef : ℕ := max J (s + (M - 1) / 3)
  set qRef' : ℕ := max J (M + (s - 1) / 3)
  have hdir : quadBlockLBDir lb2 (M + qRef - s) qRef J (J / 2) (J / 3) qRef (-(s : ℤ)) ≤
      Module.finrank F (phiPlusImage F s J M) := by
    have hM_eq : ((M + qRef - s : ℕ) + (s : ℤ) - (qRef : ℤ)).toNat = M := by omega
    have hstab : s + (((M + qRef - s : ℕ) + (s : ℤ) - (qRef : ℤ)).toNat - 1) / 3 ≤ qRef := by
      rw [hM_eq]; omega
    have hblk := finrank_blockImage_eq_phiPlus (F := F) (m := M + qRef - s) (B := qRef) (J := J)
      (C := J / 2) (D := J / 3) (q := qRef) (s := s) le_rfl (le_max_left _ _) le_rfl le_rfl hstab
    rw [hM_eq] at hblk; rw [← hblk]
    unfold quadBlockLBDir; rw [ite_eq_left le_rfl]
    refine (Finset.sum_le_sum fun d hd => ?_).trans (finrank_blockImage_ge_sum_twoVar le_rfl)
    refine hlb2 (qRef - d) (-(s : ℤ) + 3 * (d : ℤ)) (J - 3 * d) (J / 2) (M + qRef - s) ?_
    have hM' : (((M + qRef - s : ℕ) : ℤ) - (-(s : ℤ) + 3 * (d : ℤ)) - ((qRef - d : ℕ) : ℤ)).toNat ≤ M := by
      rw [Finset.mem_range] at hd; omega
    omega
  have hdual : quadBlockLBDir lb2 (s + qRef' - M) qRef' J (J / 2) (J / 3) qRef' (-(M : ℤ)) +
      p3Count M - p3Count s ≤ Module.finrank F (phiPlusImage F s J M) := by
    have hs_eq : ((s + qRef' - M : ℕ) + (M : ℤ) - (qRef' : ℤ)).toNat = s := by omega
    have hstab' : M + (((s + qRef' - M : ℕ) + (M : ℤ) - (qRef' : ℤ)).toNat - 1) / 3 ≤ qRef' := by
      rw [hs_eq]; omega
    have hblk' := finrank_blockImage_eq_phiPlus (F := F) (m := s + qRef' - M) (B := qRef') (J := J)
      (C := J / 2) (D := J / 3) (q := qRef') (s := M) le_rfl (le_max_left _ _) le_rfl le_rfl hstab'
    rw [hs_eq] at hblk'
    have hlb' : quadBlockLBDir lb2 (s + qRef' - M) qRef' J (J / 2) (J / 3) qRef' (-(M : ℤ)) ≤
        Module.finrank F (phiPlusImage F M J s) := by
      rw [← hblk']
      unfold quadBlockLBDir; rw [ite_eq_left le_rfl]
      refine (Finset.sum_le_sum fun d hd => ?_).trans (finrank_blockImage_ge_sum_twoVar le_rfl)
      refine hlb2 (qRef' - d) (-(M : ℤ) + 3 * (d : ℤ)) (J - 3 * d) (J / 2) (s + qRef' - M) ?_
      have hs' : (((s + qRef' - M : ℕ) : ℤ) - (-(M : ℤ) + 3 * (d : ℤ)) - ((qRef' - d : ℕ) : ℤ)).toNat ≤ s := by
        rw [Finset.mem_range] at hd; omega
      omega
    have hsw := finrank_phiPlus_swap (F := F) (s := s) (J := J) (M := M) (by omega) (by omega)
    omega
  exact max_le hdir hdual

/-- **Main `(q, g)` Block Lower Bound (`quad_block_lb_both`):**
For any `TwoVarBlockLB F pCap lb2` with `B + 1 ≤ pCap` and `J + 1 ≤ pCap`,
`quadBlockLBBoth lb2 m B J C D q g ≤ finrank F (blockImage m B J C D q g)`. -/
theorem quad_block_lb_both {pCap : ℕ} {lb2 : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ}
    (hlb2 : TwoVarBlockLB F pCap lb2) {m B J C D q : ℕ} {g : ℤ}
    (hB_lt : B + 1 ≤ pCap) (hJ_lt : J + 1 ≤ pCap) :
    quadBlockLBBoth lb2 m B J C D q g ≤ Module.finrank F (blockImage (F := F) m B J C D q g) := by
  unfold quadBlockLBBoth
  dsimp only
  split_ifs with hqB hCD hg hstab hMge hM1
  · rw [finrank_blockImage_eq_nom_of_nonneg hqB hg hCD.1 hCD.2]
  · obtain ⟨hs1, hsJ, hJq, hst⟩ := hstab
    set s : ℕ := (-g).toNat
    set M : ℕ := ((m : ℤ) - g - (q : ℤ)).toNat
    have hg_eq : g = -(s : ℤ) := by omega
    have hM_eq : ((m : ℤ) + (s : ℤ) - (q : ℤ)).toNat = M := by omega
    rw [hg_eq, finrank_blockImage_eq_phiPlus hqB hJq hCD.1 hCD.2 (by omega), hM_eq,
      finrank_phiPlusImage_of_M_ge (by omega) hMge]
    -- Show `quadColCount B J C D q g ≤ p3Count (J + 1) - p3Count s` (in fact equal!).
    have hcol_le : quadColCount B J C D q (-(s : ℤ)) ≤ p3Count (J + 1) - p3Count s := by
      have hcard : ((Koala7065.QuadModRBlock.exps3Lt (J + 1)).filter (fun e => s ≤ Koala7065.QuadModRBlock.wt3 e)).card =
          p3Count (J + 1) - p3Count s := by
        have hsplit : (Koala7065.QuadModRBlock.exps3Lt (J + 1)).filter (fun e => s ≤ Koala7065.QuadModRBlock.wt3 e) =
            Koala7065.QuadModRBlock.exps3Lt (J + 1) \ Koala7065.QuadModRBlock.exps3Lt s := by
          ext e; simp only [Finset.mem_filter, Finset.mem_sdiff, Koala7065.QuadModRBlock.mem_exps3Lt_iff]; omega
        have hsub : Koala7065.QuadModRBlock.exps3Lt s ⊆ Koala7065.QuadModRBlock.exps3Lt (J + 1) := fun e he =>
          Koala7065.QuadModRBlock.mem_exps3Lt_iff.mpr ((Koala7065.QuadModRBlock.mem_exps3Lt_iff.mp he).trans_le (by omega))
        rw [hsplit, Finset.card_sdiff_of_subset hsub, Koala7065.QuadModRBlock.card_exps3Lt,
          Koala7065.QuadModRBlock.card_exps3Lt]
      rw [← hcard]
      let Tset := (Finset.range (min D (min q (J / 3)) + 1)).biUnion fun d =>
        (Finset.range (min C (min (q - d) ((J - 3 * d) / 2)) + 1)).biUnion fun c =>
          let hi : ℕ := min (q - d - c) (J - 3 * d - 2 * c)
          let lo : ℕ := (-(-(s : ℤ)) - 2 * (c : ℤ) - 3 * (d : ℤ)).toNat
          (Finset.Icc lo hi).image fun b => Koala7065.QuadModRBlock.exp3 b c d
      have hsub : Tset ⊆ (Koala7065.QuadModRBlock.exps3Lt (J + 1)).filter (fun e => s ≤ Koala7065.QuadModRBlock.wt3 e) := by
        intro e he
        simp only [Tset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_Icc] at he
        obtain ⟨d, hd, c, hc, b, ⟨hlo, hhi⟩, rfl⟩ := he
        refine Finset.mem_filter.mpr ⟨Koala7065.QuadModRBlock.mem_exps3Lt_iff.mpr ?_, ?_⟩
        · unfold Koala7065.QuadModRBlock.wt3; simp; omega
        · unfold Koala7065.QuadModRBlock.wt3; simp; omega
      have hcard_T : Tset.card = quadColCount B J C D q (-(s : ℤ)) := by
        unfold Tset quadColCount; rw [ite_eq_left hqB]
        rw [Finset.card_biUnion]
        · apply Finset.sum_congr rfl; intro d _
          rw [Finset.card_biUnion]
          · apply Finset.sum_congr rfl; intro c _
            rw [Finset.card_image_of_injective, Nat.card_Icc]
            intro b₁ b₂ h; simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 0) h
          · intro c₁ _ c₂ _ hne
            exact Finset.disjoint_left.mpr fun e h1 h2 => by
              rw [Finset.mem_image] at h1 h2; obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, hEq⟩ := h2
              exact hne (by simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 1) hEq.symm)
        · intro d₁ _ d₂ _ hne
          exact Finset.disjoint_left.mpr fun e h1 h2 => by
            simp only [Finset.mem_biUnion, Finset.mem_image] at h1 h2
            obtain ⟨_, _, _, _, rfl⟩ := h1; obtain ⟨_, _, _, _, hEq⟩ := h2
            exact hne (by simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 2) hEq.symm)
      rw [← hcard_T]; exact Finset.card_le_card hsub
    exact hcol_le
  · obtain ⟨hs1, hsJ, hJq, hst⟩ := hstab
    set s : ℕ := (-g).toNat
    set M : ℕ := ((m : ℤ) - g - (q : ℤ)).toNat
    have hg_eq : g = -(s : ℤ) := by omega
    have hM_eq : ((m : ℤ) + (s : ℤ) - (q : ℤ)).toNat = M := by omega
    apply max_le (finrank_blockImage_ge_lbDir hlb2 (by omega))
    rw [hg_eq, finrank_blockImage_eq_phiPlus hqB hJq hCD.1 hCD.2 (by omega), hM_eq]
    exact finrank_phiPlusImage_ge_stabLBBoth hlb2 hs1 hsJ hM1 (by omega) hJ_lt
  · exact Nat.zero_le _
  · exact finrank_blockImage_ge_lbDir hlb2 (by omega)
  · exact finrank_blockImage_ge_lbDir hlb2 (by omega)
  · exact Nat.zero_le _

/-- `recenter3 (-x) (-r)` is the exact algebra inverse of `recenter3 x r`. -/
private lemma recenter3_comp_neg (x r : F) :
    (recenter3 x r).comp (recenter3 (-x) (-r)) = AlgHom.id F (JetPolys3 F) := by
  have hcomp_C : ∀ q : Polynomial F,
      recenter3 x r (recenter3 (-x) (-r) (MvPolynomial.C q)) = MvPolynomial.C q := by
    intro q
    simp only [recenter3, AlgHom.comp_apply, AlgHom.restrictScalars_apply, MvPolynomial.mapAlgHom_apply,
      MvPolynomial.map_C, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    change MvPolynomial.C (Polynomial.taylor x (Polynomial.taylor (-x) q)) = MvPolynomial.C q
    rw [Polynomial.taylor_apply, Polynomial.taylor_apply, Polynomial.comp_assoc, Polynomial.add_comp,
      Polynomial.X_comp, Polynomial.C_comp, add_assoc, ← Polynomial.C_add, add_neg_cancel,
      Polynomial.C_0, add_zero, Polynomial.comp_X]
  apply AlgHom.toRingHom_injective
  apply MvPolynomial.ringHom_ext
  · intro q; exact hcomp_C q
  · intro i; fin_cases i
    · change recenter3 x r (recenter3 (-x) (-r) (MvPolynomial.X 0)) = MvPolynomial.X 0
      have h1 : recenter3 (-x) (-r) (MvPolynomial.X 0) = MvPolynomial.C (Polynomial.C (-r)) + MvPolynomial.X 0 := by
        simp [recenter3]
      have h2 : recenter3 x r (MvPolynomial.X 0) = MvPolynomial.C (Polynomial.C r) + MvPolynomial.X 0 := by
        simp [recenter3]
      have h3 : recenter3 x r (MvPolynomial.C (Polynomial.C (-r))) = MvPolynomial.C (Polynomial.C (-r)) := by
        simp [recenter3]
      rw [h1, map_add, h2, h3, ← add_assoc, ← map_add, ← map_add, neg_add_cancel, map_zero, map_zero, zero_add]
    · change recenter3 x r (recenter3 (-x) (-r) (MvPolynomial.X 1)) = MvPolynomial.X 1; simp [recenter3]
    · change recenter3 x r (recenter3 (-x) (-r) (MvPolynomial.X 2)) = MvPolynomial.X 2; simp [recenter3]
    · change recenter3 x r (recenter3 (-x) (-r) (MvPolynomial.X 3)) = MvPolynomial.X 3; simp [recenter3]

/-- `recenter3 (-x) (-r)` maps every monomial `(e, a)` of `QuadBox B J C D` with
`a + k * quadGrade e ≤ W + quadJetOrder e` straight into `quadSpace k W B J C D`! -/
private lemma recenter3_neg_mono3_mem_quadSpace {k W B J C D : ℕ} (x r : F)
    {e : Fin 4 →₀ ℕ} {a : ℕ} (hbox : QuadBox B J C D e)
    (hwt : a + k * quadGrade e ≤ W + quadJetOrder e) :
    recenter3 (-x) (-r) (mono3 e a (1 : F)) ∈ quadSpace k W B J C D := by
  have hbox_mem : recenter3 (-x) (-r) (mono3 e a (1 : F)) ∈ quadBoxSubmodule B J C D :=
    recenter3_mem_quadBoxSubmodule (-x) (-r) (by
      intro d b hnz; rw [coeff3_mono3] at hnz; split_ifs at hnz with h
      · rwa [← h.1]
      · exact (hnz rfl).elim)
  refine ⟨hbox_mem, ?_⟩
  intro d b hnz
  rw [mono3_decomp, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow] at hnz
  have hX0 : recenter3 (-x) (-r) (MvPolynomial.X 0) = MvPolynomial.X 0 + MvPolynomial.C (Polynomial.C (-r)) := by
    simp [recenter3, add_comm]
  have hX1 : recenter3 (-x) (-r) (MvPolynomial.X 1) = MvPolynomial.X 1 := by simp [recenter3]
  have hX2 : recenter3 (-x) (-r) (MvPolynomial.X 2) = MvPolynomial.X 2 := by simp [recenter3]
  have hX3 : recenter3 (-x) (-r) (MvPolynomial.X 3) = MvPolynomial.X 3 := by simp [recenter3]
  have hC : recenter3 (-x) (-r) (MvPolynomial.C (Polynomial.monomial a (1 : F))) =
      MvPolynomial.C ((Polynomial.monomial a (1 : F)).comp (Polynomial.X + Polynomial.C (-x))) := by
    simp [recenter3, Polynomial.taylor_apply]
  rw [hC, hX0, hX1, hX2, hX3, add_pow] at hnz
  set qx : Polynomial F := (Polynomial.monomial a (1 : F)).comp (Polynomial.X + Polynomial.C (-x))
  have hqx_deg : qx.natDegree ≤ a := by
    dsimp only [qx]
    calc ((Polynomial.monomial a (1 : F)).comp (Polynomial.X + Polynomial.C (-x))).natDegree
        ≤ (Polynomial.monomial a (1 : F)).natDegree * (Polynomial.X + Polynomial.C (-x)).natDegree :=
          Polynomial.natDegree_comp_le
      _ ≤ a * 1 := Nat.mul_le_mul (Polynomial.natDegree_monomial_le _)
          (by rw [Polynomial.natDegree_X_add_C])
      _ = a := mul_one a
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, coeff3_sum] at hnz
  obtain ⟨j, hj, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
  rw [Finset.mem_range] at hj
  have hterm_eq : MvPolynomial.C qx *
      ((MvPolynomial.X 0 : JetPolys3 F) ^ j * (MvPolynomial.C (Polynomial.C (-r))) ^ (e 0 - j) *
        (((e 0).choose j : ℕ) : JetPolys3 F) *
      MvPolynomial.X 1 ^ e 1 * MvPolynomial.X 2 ^ e 2 * MvPolynomial.X 3 ^ e 3) =
      MvPolynomial.monomial (exp4 j (e 1) (e 2) (e 3))
        (qx * Polynomial.C ((-r) ^ (e 0 - j) * ((e 0).choose j : F))) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro i; simp), Fin.prod_univ_four,
      exp4_0, exp4_1, exp4_2, exp4_3]
    simp only [map_mul, map_pow, map_natCast]
    ring
  rw [hterm_eq] at hterm
  unfold coeff3 at hterm
  rw [MvPolynomial.coeff_monomial] at hterm
  split_ifs at hterm with hd_eq
  · have hb_le : b ≤ a := by
      by_contra hgt
      have hdeg_lt : (qx * Polynomial.C ((-r) ^ (e 0 - j) * ((e 0).choose j : F))).natDegree < b := by
        calc (qx * Polynomial.C ((-r) ^ (e 0 - j) * ((e 0).choose j : F))).natDegree
            ≤ qx.natDegree + (Polynomial.C ((-r) ^ (e 0 - j) * ((e 0).choose j : F))).natDegree :=
              Polynomial.natDegree_mul_le
          _ = qx.natDegree := by rw [Polynomial.natDegree_C, add_zero]
          _ ≤ a := hqx_deg
          _ < b := by omega
      exact hterm (Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt)
    have hq_le : quadGrade d ≤ quadGrade e := by
      rw [← hd_eq]; unfold quadGrade; simp; omega
    have hj_eq : quadJetOrder d = quadJetOrder e := by
      rw [← hd_eq]; unfold quadJetOrder; simp
    have hmul_le : k * quadGrade d ≤ k * quadGrade e := Nat.mul_le_mul_left k hq_le
    rw [hj_eq]; omega
  · exact (hterm (by simp)).elim

/-- **Total Node-Rank Lower Bound (`quadLocalRank_ge_rank3LB`):**
Whenever `k * B + m ≤ W`, `B + 1 ≤ pCap`, and `J + 1 ≤ pCap`, ANY `TwoVarBlockLB F pCap lb2`
gives `rank3LB lb2 m B J C D ≤ finrank F (range ((quadTrunc m ∘ quadShift x r)|_{quadSpace k W B J C D}))`! -/
theorem quadLocalRank_ge_rank3LB {pCap : ℕ} {lb2 : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ}
    (hlb2 : TwoVarBlockLB F pCap lb2) {k W m B J C D : ℕ} (x r : F)
    (hW : k * B + m ≤ W) (hB_lt : B + 1 ≤ pCap) (hJ_lt : J + 1 ≤ pCap) :
    rank3LB lb2 m B J C D ≤
      Module.finrank F (LinearMap.range
        (((quadTrunc m).comp (quadShift x r).toLinearMap).domRestrict (quadSpace k W B J C D))) := by
  let Rng := LinearMap.range (((quadTrunc m).comp (quadShift x r).toLinearMap).domRestrict (quadSpace k W B J C D))
  have hRng_le : Rng ≤ totalBlockImage m B J C D := by
    rintro _ ⟨⟨P, hP⟩, rfl⟩
    exact Koala7065.QuadNodeRank.quadTrunc_pureQuadShift_mem_totalBlockImage
      (recenter3_mem_quadBoxSubmodule x r hP.1)
  have : Module.Finite F (totalBlockImage (F := F) m B J C D) := finite_totalBlockImage m B J C D
  have : IsNoetherian F (totalBlockImage (F := F) m B J C D) :=
    isNoetherian_of_isNoetherianRing_of_finite F (totalBlockImage (F := F) m B J C D)
  have hfin_Rng : Module.Finite F Rng :=
    Module.Finite.of_injective (Submodule.inclusion hRng_le) (Submodule.inclusion_injective hRng_le)
  -- Step 1: Show `totalBlockImage m B J C D ≤ Rng` (hence equality!) whenever `k * B + m ≤ W`!
  have htot_le : totalBlockImage (F := F) m B J C D ≤ Rng := by
    unfold totalBlockImage
    rw [iSup_le_iff]; intro p; rw [iSup_le_iff]; intro hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    rw [blockImage, Submodule.span_le]; intro _ hmem
    rw [Finset.mem_coe, Finset.mem_image] at hmem; obtain ⟨ea, hea, rfl⟩ := hmem
    have hinfo : QuadBox B J C D ea.1 ∧ ea.2 < m + quadJetOrder ea.1 := by
      unfold blockColSet at hea; rw [ite_eq_left (by omega)] at hea
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_Icc] at hea
      obtain ⟨d, hd, c, hc, b, ⟨hlo, hhi⟩, hEq⟩ := hea; cases hEq
      refine ⟨⟨by unfold quadGrade; simp [Finsupp.equivFunOnFinite]; omega,
        by unfold quadJetOrder; simp [Finsupp.equivFunOnFinite]; omega,
        by simp [Finsupp.equivFunOnFinite]; omega,
        by simp [Finsupp.equivFunOnFinite]; omega⟩, ?_⟩
      unfold quadJetOrder; simp [Finsupp.equivFunOnFinite]; omega
    have hwt : ea.2 + k * quadGrade ea.1 ≤ W + quadJetOrder ea.1 := by
      have h1 : k * quadGrade ea.1 ≤ k * B := Nat.mul_le_mul_left k hinfo.1.1
      omega
    refine ⟨⟨recenter3 (-x) (-r) (mono3 ea.1 ea.2 1), recenter3_neg_mono3_mem_quadSpace x r hinfo.1 hwt⟩, ?_⟩
    change quadTrunc m (quadShift x r (recenter3 (-x) (-r) (mono3 ea.1 ea.2 1))) = _
    rw [quadShift_apply, ← AlgHom.comp_apply (recenter3 x r) (recenter3 (-x) (-r)), recenter3_comp_neg, AlgHom.id_apply]
  -- Step 2: Distinct `(q, u)` blocks `blockImage m B J C D q (u - J) ≤ blockSubspace q (u - J)` are independent!
  have hblk_sub : ∀ p : ℕ × ℕ, blockImage (F := F) m B J C D p.1 ((p.2 : ℤ) - (J : ℤ)) ≤
      blockSubspace p.1 ((p.2 : ℤ) - (J : ℤ)) := fun p => by
    rw [blockImage, Submodule.span_le]; intro _ hmem
    rw [Finset.mem_coe, Finset.mem_image] at hmem; obtain ⟨ea, hea, rfl⟩ := hmem
    intro e' a' hnz; rw [coeff3_quadTrunc] at hnz; split_ifs at hnz with hlt
    · have hqg : quadGrade ea.1 = p.1 ∧ quadBlockG ea.1 ea.2 = (p.2 : ℤ) - (J : ℤ) := by
        unfold blockColSet at hea
        split_ifs at hea with hq
        · simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_Icc] at hea
          obtain ⟨d, _, c, _, b, _, hEq⟩ := hea; cases hEq
          exact ⟨by unfold quadGrade; simp [Finsupp.equivFunOnFinite]; omega,
            by unfold quadBlockG quadJetOrder; simp [Finsupp.equivFunOnFinite]; omega⟩
        · simp at hea
      exact (by rw [← hqg.1, ← hqg.2]; exact pureQuadShift_mem_block :
        pureQuadShift (mono3 ea.1 ea.2 (1 : F)) ∈ blockSubspace p.1 ((p.2 : ℤ) - (J : ℤ))) e' a' hnz
    · exact (hnz rfl).elim
  have hsum_finrank : ∀ s : Finset (ℕ × ℕ),
      Module.Finite F (⨆ p ∈ s, blockImage (F := F) m B J C D p.1 ((p.2 : ℤ) - (J : ℤ)) :
        Submodule F (JetPolys3 F)) ∧
      (∀ P ∈ (⨆ p ∈ s, blockImage (F := F) m B J C D p.1 ((p.2 : ℤ) - (J : ℤ)) :
        Submodule F (JetPolys3 F)), ∀ e a, coeff3 P e a ≠ 0 →
        ∃ p ∈ s, quadGrade e = p.1 ∧ quadBlockG e a = (p.2 : ℤ) - (J : ℤ)) ∧
      Module.finrank F (⨆ p ∈ s, blockImage (F := F) m B J C D p.1 ((p.2 : ℤ) - (J : ℤ)) :
        Submodule F (JetPolys3 F)) =
      ∑ p ∈ s, Module.finrank F (blockImage (F := F) m B J C D p.1 ((p.2 : ℤ) - (J : ℤ))) := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      have hbot : (⨆ p ∈ (∅ : Finset (ℕ × ℕ)), blockImage (F := F) m B J C D p.1 ((p.2 : ℤ) - (J : ℤ))) = ⊥ := by simp
      rw [hbot, Finset.sum_empty, finrank_bot]
      exact ⟨inferInstance, fun P hP e a hnz => by rw [(Submodule.mem_bot F).mp hP, coeff3_zero] at hnz; exact (hnz rfl).elim, rfl⟩
    | cons a s ha ih =>
      have hsup : (⨆ p ∈ Finset.cons a s ha, blockImage (F := F) m B J C D p.1 ((p.2 : ℤ) - (J : ℤ))) =
          blockImage (F := F) m B J C D a.1 ((a.2 : ℤ) - (J : ℤ)) ⊔
          ⨆ p ∈ s, blockImage (F := F) m B J C D p.1 ((p.2 : ℤ) - (J : ℤ)) := by
        rw [Finset.cons_eq_insert, Finset.iSup_insert]
      rw [hsup, Finset.sum_cons]
      have : Module.Finite F (blockImage (F := F) m B J C D a.1 ((a.2 : ℤ) - (J : ℤ))) :=
        Module.Finite.span_of_finite F (Finset.finite_toSet _)
      have := ih.1
      have hdisj : (blockImage (F := F) m B J C D a.1 ((a.2 : ℤ) - (J : ℤ)) ⊓
          ⨆ p ∈ s, blockImage (F := F) m B J C D p.1 ((p.2 : ℤ) - (J : ℤ))) = ⊥ := by
        rw [eq_bot_iff]; intro P ⟨hPa, hPs⟩
        rw [Submodule.mem_bot]; apply jetPolys3_ext; intro e b
        rw [coeff3_zero]; by_contra hnz
        have h1 := hblk_sub a hPa e b hnz
        obtain ⟨p, hps, h2⟩ := ih.2.1 P hPs e b hnz
        have heq : a = p := Prod.ext (by omega) (by omega)
        exact ha (heq ▸ hps)
      refine ⟨inferInstance, ?_, ?_⟩
      · intro P hP e b hnz
        rw [Submodule.mem_sup] at hP
        obtain ⟨P1, hP1, P2, hP2, rfl⟩ := hP
        rw [coeff3_add] at hnz
        by_cases h1 : coeff3 P1 e b = 0
        · rw [h1, zero_add] at hnz
          obtain ⟨p, hps, hp⟩ := ih.2.1 P2 hP2 e b hnz
          exact ⟨p, Finset.mem_cons_of_mem hps, hp⟩
        · exact ⟨a, Finset.mem_cons_self _ _, hblk_sub a hP1 e b h1⟩
      · have hadd := Submodule.finrank_sup_add_finrank_inf_eq
          (blockImage (F := F) m B J C D a.1 ((a.2 : ℤ) - (J : ℤ)))
          (⨆ p ∈ s, blockImage (F := F) m B J C D p.1 ((p.2 : ℤ) - (J : ℤ)))
        rw [hdisj, finrank_bot, add_zero, ih.2.2] at hadd
        exact hadd
  calc rank3LB lb2 m B J C D
      = ∑ p ∈ Finset.range (B + 1) ×ˢ Finset.range (m + J),
          quadBlockLBBoth lb2 m B J C D p.1 ((p.2 : ℤ) - (J : ℤ)) := by
        unfold rank3LB; rw [Finset.sum_product]
    _ ≤ ∑ p ∈ Finset.range (B + 1) ×ˢ Finset.range (m + J),
          Module.finrank F (blockImage (F := F) m B J C D p.1 ((p.2 : ℤ) - (J : ℤ))) :=
        Finset.sum_le_sum fun p _ => quad_block_lb_both hlb2 hB_lt hJ_lt
    _ = Module.finrank F (totalBlockImage (F := F) m B J C D) := (hsum_finrank _).2.2.symm
    _ ≤ Module.finrank F Rng := Submodule.finrank_mono htot_le

end FullRankLowerBound

end

end Koala7065.QuadModRVand

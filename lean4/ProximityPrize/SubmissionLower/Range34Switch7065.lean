import ProximityPrize.SubmissionLower.Protocol7000
import ProximityPrize.SubmissionLower.RefinedThin7000
import ProximityPrize.SubmissionLower.Anchor6978
import ProximityPrize.SubmissionLower.RankStep7000
import ProximityPrize.SubmissionLower.Height1640Scale7065
import ProximityPrize.SubmissionLower.Prices7034
import ProximityPrize.SubmissionLower.FarShortGeometry
import ProximityPrize.SubmissionLower.Far7000Geometry

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 24000

/-!
# Range 1, Range 3, Range 4, and Master 70.65 Bridge (`Range34Switch7065.lean`)

Complete certified outer windows and master protocol bridge for KoalaBear `70.65` bits
(`p/q = 261/821`, `A = 178,808`, `E = 83,336`, `L = 47,736`, `gap = 47,737`, `H = 35,599`):

- **Front Rank 1..4 (`RankStep7000`)**: upgraded with `Koala7039.joined` on Rank 4
  (`<= 56,076 T` on `w12`/`w21` vs `274,658 T` before, `<= 104,567 T` on Rank 3,
  all `<= 250,000 T`).
- **Range 1 (`Height1640Scale7065`)**: `1 <= h <= 200`, `<= 261,855,586,787,903,766` (`261,856 T`).
- **Range 3 (`Koala7034` / `Prices7034`)**: `3,850 <= h <= 4,476`, `<= 265,000,000,000,000,000` (`265,000 T`).
- **Range 4a (`FarShortGeometry`)**: `4,477 <= h <= 4,635`, `<= 252,600,000,000,000,000` (`252,600 T`).
- **Range 4b (`Far7000Geometry`)**: `4,636 <= h <= 35,599`, `<= 263,600,000,000,000,000` (`263,600 T`).

`protocol_7065_of_scalar_and_range2` exposes the clean handoff interface for Phase B
(`QuadRangeCount7065`, covering `201 <= h <= 3,849`) plus any `ScalarList 178808 lCap`
with `lCap <= 9,869,000,000,000,000` (in particular `lCap = 2,150,000,000,000,000`).
-/

namespace Koala7065.Switch

open Koala7000.Protocol (MarkBound claim_of_list_and_marks)
open Koala7000Front
open Koala7000Direction (Direction)
open Koala7000Normalize (from_direction)
open ProximityPrize.Benchmark

noncomputable section

abbrev A7065 : ℕ := 178808
abbrev H7065 : ℕ := 35599
abbrev countBudget7065 : ℕ := 274980728111395087
abbrev nominalListCap7065 : ℕ := 2150000000000000
abbrev nominalMcaCap7065 : ℕ := 272830728111395087
abbrev rankFee7065 : ℕ := 75851018356103
abbrev fullAnchorFee7065 : ℕ := 75851018641711

abbrev lowEnd7065 : ℕ := 200
abbrev range2Lo7065 : ℕ := 201
abbrev range2Hi7065 : ℕ := 3849
abbrev range3Lo7065 : ℕ := 3850
abbrev range3Hi7065 : ℕ := 4476
abbrev farShortLo7065 : ℕ := 4477
abbrev farShortHi7065 : ℕ := 4635
abbrev far7000Lo7065 : ℕ := 4636

def anchorReserve7065 (w : ℕ) : ℕ :=
  2130706433 * ((35599 - w) / 2) + 35599 + 262144 + 1

def windowBudget7065 (mCap w : ℕ) : ℕ :=
  mCap - rankFee7065 - anchorReserve7065 w

abbrev lowBudget7065 : ℕ := 272716952648940273
abbrev midBudget7065 : ℕ := 272717165719583573
abbrev range3Budget7065 : ℕ := 272721054258823798
abbrev farBudget7065 : ℕ := 272721721169937327

abbrev WindowBound7065 (lo hi : ℤ) (cap : ℕ) : Prop :=
  ∀ (u : Words) (D : Finset I) (M : AnchorModel u D) (Γ : Finset K),
    AnchoredFamily M Γ → lo ≤ M.overhead → M.overhead ≤ hi → Γ.card ≤ cap

theorem windowBudget7065_1_eq : windowBudget7065 nominalMcaCap7065 1 = lowBudget7065 := by
  unfold windowBudget7065 anchorReserve7065; decide

theorem windowBudget7065_201_eq : windowBudget7065 nominalMcaCap7065 201 = midBudget7065 := by
  unfold windowBudget7065 anchorReserve7065; decide

theorem windowBudget7065_3850_eq : windowBudget7065 nominalMcaCap7065 3850 = range3Budget7065 := by
  unfold windowBudget7065 anchorReserve7065; decide

theorem windowBudget7065_4477_eq : windowBudget7065 nominalMcaCap7065 4477 = farBudget7065 := by
  unfold windowBudget7065 anchorReserve7065; decide

/-- Certified Range 1 window (`1 <= h <= 200`) at `70.65`: `<= 261,855,586,787,903,766`. -/
theorem range1_7065 : WindowBound7065 1 200 261855586787903766 :=
  fun _ _ M _ F hlo hhi =>
    Koala7065.Height1640Scale.priced_7065 M F (by decide) hlo hhi

/-- Certified Range 3 window (`3,850 <= h <= 4,476`) at `70.65`: `<= 265,000,000,000,000,000`. -/
theorem range3_7065 : WindowBound7065 3850 4476 265000000000000000 :=
  fun _ _ M _ F hlo hhi => Koala7034.last_bound M F hlo hhi

/-- Certified Range 4a `FarShort` window (`4,477 <= h <= 4,635`) at `70.65`: `<= 252,600,000,000,000,000`. -/
theorem far_short_7065 : WindowBound7065 4477 4635 252600000000000000 :=
  fun _ _ M _ F hlo hhi => Research7000.FarShortTerminalCount.count M F hlo hhi

/-- Certified Range 4b `Far7000` window (`4,636 <= h <= 35,599`) at `70.65`: `<= 263,600,000,000,000,000`. -/
theorem far_7000_7065 : WindowBound7065 4636 35599 263600000000000000 :=
  fun _ _ M _ F hlo hhi => Research7000.Far7000TerminalCount.count M F hlo hhi

/-- Combined certified Range 4 window (`4,477 <= h <= 35,599`) at `70.65`: `<= 263,600,000,000,000,000`. -/
theorem range4_7065 : WindowBound7065 4477 35599 263600000000000000 := by
  intro u D M Γ F hlo hhi
  by_cases hhigh : 4636 ≤ M.overhead
  · exact far_7000_7065 u D M Γ F hhigh hhi
  · exact (far_short_7065 u D M Γ F hlo (by omega)).trans (by decide)

/-- Combined certified Range 3 + Range 4 window (`3,850 <= h <= 35,599`) at `70.65`: `<= 265,000,000,000,000,000`. -/
theorem range34_7065 : WindowBound7065 3850 35599 265000000000000000 := by
  intro u D M Γ F hlo hhi
  by_cases hfar : 4477 ≤ M.overhead
  · exact (range4_7065 u D M Γ F hfar hhi).trans (by decide)
  · exact range3_7065 u D M Γ F hlo (by omega)

private theorem anchorReserve7065_le (w : ℕ) : anchorReserve7065 w ≤ anchorReserve7065 0 := by
  unfold anchorReserve7065
  have hsub : (35599 - w) / 2 ≤ (35599 - 0) / 2 := Nat.div_le_div_right (Nat.sub_le _ _)
  have hmul := Nat.mul_le_mul_left 2130706433 hsub
  omega

/-- Master Phase A -> Phase B handoff bridge for `70.65` (`261 / 821`, `A = 178,808`).
Given any certified `ScalarList 178808 lCap` with `lCap <= 2,150,000,000,000,000`
and Phase B's Range 2 bound on `201 <= h <= 3,849`, proves `ProtocolClaim 7065 261 821`. -/
theorem protocol_7065_of_scalar_and_range2 {lCap : ℕ}
    (hlCap : lCap ≤ nominalListCap7065)
    (hList : CJ0.ScalarList A7065 lCap)
    (hRange2 : WindowBound7065 201 3849 (windowBudget7065 (countBudget7065 - lCap) 201)) :
    ProtocolClaim 7065 261 821 := by
  let mCap := countBudget7065 - lCap
  have hlCap' : lCap ≤ 2150000000000000 := hlCap
  have hBudget : mCap + lCap ≤ countBudget7065 := by
    change (274980728111395087 - lCap) + lCap ≤ 274980728111395087; omega
  refine claim_of_list_and_marks hBudget hList ?_
  intro u Γ hΓ
  rcases Koala7000.RankStep.rank_direction_step u Γ hΓ with hDone | ⟨D, F, N, _, hNcard, hNavoid⟩
  · have hRankCap : nominalMcaCap7065 ≤ mCap := by
      change 272830728111395087 ≤ 274980728111395087 - lCap; omega
    exact hDone.trans hRankCap
  · rcases from_direction F N hNavoid with hSmall | ⟨book, hbookSub, hbookFull, M, ⟨hFam⟩, hbookOver⟩
    · have hcheap : fullAnchorFee7065 + rankFee7065 ≤ mCap := by
        change 75851018641711 + 75851018356103 ≤ 274980728111395087 - lCap; omega
      exact (hNcard.trans (Nat.add_le_add_right hSmall rankFee7065)).trans hcheap
    · have hpart : (N \ book).card + book.card = N.card :=
        Finset.card_sdiff_add_card_eq_card hbookSub
      have hNcard' : Γ.card ≤ N.card + 75851018356103 := hNcard
      have htotal : Γ.card ≤ (N \ book).card + book.card + rankFee7065 := by
        change Γ.card ≤ (N \ book).card + book.card + 75851018356103; omega
      have hwmax : M.overhead ≤ (35599 : ℤ) := by
        have hh : M.E.natDegree + amplitudeDegree M.A₀ M.A₁ ≤ 35599 := M.height_bound
        change (M.E.natDegree : ℤ) - M.factor.natDegree - amplitudeDegree M.A₀ M.A₁ ≤ 35599
        omega
      by_cases hw0 : M.overhead ≤ 0
      · have hL : (N \ book).card ≤ lCap :=
          P1.anchored_list_count hList M (N \ book) hFam hw0
        have hnonpos : lCap + fullAnchorFee7065 + rankFee7065 ≤ mCap := by
          change lCap + 75851018641711 + 75851018356103 ≤ 274980728111395087 - lCap; omega
        exact (htotal.trans (Nat.add_le_add_right (Nat.add_le_add hL hbookFull) rankFee7065)).trans
          hnonpos
      · have hpos : 1 ≤ M.overhead := by omega
        by_cases h1 : M.overhead ≤ 200
        · have hC := range1_7065 u D M (N \ book) hFam hpos h1
          have hBook : book.card ≤ anchorReserve7065 1 := hbookOver 1 hpos
          have hFit : 261855586787903766 + anchorReserve7065 1 + rankFee7065 ≤ mCap := by
            have har : anchorReserve7065 1 = 37924444098711 := by unfold anchorReserve7065; decide
            rw [har]
            change 261855586787903766 + 37924444098711 + 75851018356103 ≤ 274980728111395087 - lCap
            omega
          exact (htotal.trans (Nat.add_le_add_right (Nat.add_le_add hC hBook) rankFee7065)).trans hFit
        · by_cases h2 : M.overhead ≤ 3849
          · have hC := hRange2 u D M (N \ book) hFam (by omega) h2
            have hBook : book.card ≤ anchorReserve7065 201 := hbookOver 201 (by omega)
            have h0 : anchorReserve7065 0 + rankFee7065 ≤ mCap := by
              have har : anchorReserve7065 0 = 37924444098711 := by unfold anchorReserve7065; decide
              rw [har]
              change 37924444098711 + 75851018356103 ≤ 274980728111395087 - lCap
              omega
            have hA := anchorReserve7065_le 201
            have hFit : windowBudget7065 mCap 201 + anchorReserve7065 201 + rankFee7065 ≤ mCap := by
              unfold windowBudget7065; omega
            exact (htotal.trans (Nat.add_le_add_right (Nat.add_le_add hC hBook) rankFee7065)).trans hFit
          · have hC := range34_7065 u D M (N \ book) hFam (by omega) hwmax
            have hBook : book.card ≤ anchorReserve7065 3850 := hbookOver 3850 (by omega)
            have hFit : 265000000000000000 + anchorReserve7065 3850 + rankFee7065 ≤ mCap := by
              have har : anchorReserve7065 3850 = 33822834215186 := by unfold anchorReserve7065; decide
              rw [har]
              change 265000000000000000 + 33822834215186 + 75851018356103 ≤ 274980728111395087 - lCap
              omega
            exact (htotal.trans (Nat.add_le_add_right (Nat.add_le_add hC hBook) rankFee7065)).trans hFit

end
end Koala7065.Switch

# Lean 4 implementation plan

These are proposed declarations for ProximityPrize/SubmissionLower/.
No Lean build is claimed. Use the v13 and v14 interfaces in the
pinned archives. Setup bundles the field, R, sites, word, finite
candidate set Fset, k and agreement conditions of README.md.
Lin10 extends it by the linear W decic support reduction. Use
WithTop Nat for raw orders, explicit truncated orders in Nat, and
Int for signed rank differences and certificate dot products.

| New module | Estimated lines | Main proposed declaration and dependencies |
|---|---:|---|
| QuadPencilLocal15 | 1600 | pencil_length (h : Setup) (hp : Pencil h) (x : h.Site) proves omega (i x) <= truncDim x. Use QuadSepShift14, total-degree truncation, explicit independent kernel vectors, and two finite charge-four row checks. |
| QuadPencilGlobal15 | 1900 | pencil_sum (h : Setup) (hp : Pencil h) proves sumOmega h hp <= resultantCap h hp. Use the preceding lemma, a Sylvester cokernel over the local series ring, its determinant, and the weight calculation. |
| QuadContent15 | 1100 | content_price (h : Setup) (hp : Pencil h) (v : ValidContentRow h hp) proves h.Fset.card <= v.price. Use QuadAdaptive14, QuadDebit14, QuadPencilGlobal15 and the hit budget of the content factor. |
| QuadSharedBlocks15 | 2000 | profile_mem (h : Lin10) (x : h.Site) proves actualProfile h x belongs to profileSet h. Use QuadRootProfiles14, Gauss multiplicativity, common-factor division and the shared half-slope test. |
| QuadSharedPrices15 | 1650 | block_price (h : Lin10) (v : ValidBlockDual h) proves cappedSum h <= v.bound. Use profile_mem, determinant costs for the blocks, match counts and integer slope checks. Include repeat15. |
| QuadRepeatedLine15 | 1300 | repeated_price (h : Lin10) (hp : Pattern h fourOneTwo) proves h.Fset.card <= widePrice. Combine QuadSharedPrices15 with the two lengths, one possible deletion and the v13 paired debit. |
| QuadCenterModule15 | 1500 | order_multi (h : Lin10) (r : ValidCenterRow h) (x : GoodSite h) proves r.lower x <= ordAt x r.eval. Use QuadCenter14 and truncated free modules. Check that each input column belongs to the span of the proposed pivots, then verify sparse products there. |
| QuadCenterRadical15 | 1200 | pure_power (r : ValidSpanTrace) (v : Point r) proves evalAt v r.target = 0. Induct on row insertions, variable products and pure-power implications in a field. |
| QuadTriple15 | 1450 | triple (h : Lin10) (h8 : degY h.F = 8) (hu : h.U != 0) (big : linearPrice h < h.Fset.card) proves exists u, tripleRoot h.F u. Use sq13, QuadCenterModule15, QuadCenterRadical15 and the two scalings over an algebraic extension. |
| QuadZeroCenter15 | 2100 | zero_center (h : Lin10) (hu : h.U = 0) (he : height h <= centerEnd h.A) (big : linearPrice h < h.Fset.card) (h8 : degY h.F = 8) proves h.B = 0 and h.C = 0 and h.D = 0. Use QuadCenter14, the v14 light case, determinant rows and the moments in center15. |
| QuadSeven15 | 1050 | seven_polar (h : Lin10) (h7 : degY h.F = 7) (big : linearPrice h < h.Fset.card) gives the leading coefficient alternative or affine common root in seven15.md. Use QuadCenterModule15 and the primitive line division, including the corrected degree-four trial. |
| QuadSchedule15 | 1250 | all_decic (h : Setup) (hb : h.b = 10) (he : height h <= lastDecic h.A) proves h.Fset.card <= decicPrice h. Split W degree, then pattern, then polar cases. Use the v14 schedule or a new sufficient test at each leaf. |

Encode all finite certificates as data checked by proved sound
Boolean checkers. For large tables split checks by polar and
factor profiles. The polynomial elimination only needs implications
from row combinations and injectivity of base change. The local
resultant proof needs surjectivity onto a nilpotent truncation even
when a leading coefficient vanishes. It must not assume the full
Sylvester matrix stays invertible after specialization. Keep
QuadPrefixSlice7065, QuadOrdinary7065 and GraphSurface2InA4_7065
behind the inherited whole-list interfaces. A theorem about
all heights above lastDecic has no corresponding proof here.

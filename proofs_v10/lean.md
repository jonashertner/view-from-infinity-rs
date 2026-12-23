# Lean 4 formalization plan

These are proposed theorem interfaces. The v10 development has not been compiled. The plan targets at most 2200 lines per module under ProximityPrize/SubmissionLower/. The line count and availability of each interface in the current checkout are unverified.

Use a structure M containing the field, distinct labels, word, height, agreement and window inequalities of README.md. Let Valid M R S require the primitive equation with its exact jet degree, irreducibility over the rational function field, true weight, and both membership tests on each member of the finite set S. Use natural counts, integer rank differences and rational costs until taking floors. All local orders use truncated naturals for a specified precision unless an exact order is required. Infinity must be represented separately when a partial vanishes identically.

~~~lean
theorem row_vanishes (h : annihilates F rows)
    (hc : rowCombination rows cert target) :
    evalRow target F = 0

theorem rank_forces (v : Valid M R S)
    (hcov : CoversHits M S lengths m)
    (hgap : upperRank M R box lengths < signedRank M R box m) :
    HasProperEquation M R S box

theorem polar_step (v : Valid M R S) (hs : Supported R ceilings)
    (hx : price < S.card) (hc : ValidReduction M R ceilings cert price) :
    Supported R (reduce ceilings cert)

theorem minimal_price (v : Valid M R S) (hs : FinalLinear R)
    (x : Site M) (hj : cappedOrder M R x ∈ Finset.Icc 4 7) :
    (minimalHits M R S x).card ≤ priceAt M (cappedOrder M R x)

theorem terminal_septic (v : Valid M R S) (hs : FinalLinear R) :
    S.card ≤ terminalPrice M

theorem septic_strong (v : Valid M R S) (hb : jetDegree R = 7)
    (hr : 4 ≤ orderWeight R) :
    S.card ≤ 1 + surfacePrice M 7 4800

theorem septic (v : Valid M R S) (hb : jetDegree R = 7) :
    S.card ≤ 269498604662787483

theorem higher (v : Valid M R S)
    (hb : (jetDegree R = 8 ∧ 2 ≤ wDegree R) ∨
          (jetDegree R = 9 ∧ wDegree R = 3)) :
    S.card ≤ 74461378330242305

theorem four_cap (v : Valid M R S) (hb : jetDegree R = 30)
    (hr : 4 ≤ orderWeight R) (ho : orderSum M R ≤ 5494297) :
    S.card ≤ 266636351732553410
~~~

The abstract price in polar_step has to include the price of its chosen rank witness and possible exceptional members. No reduction can use a polar whose leading coefficient is unproved. A step is a proof by contradiction under the oversized-list hypothesis. Carry the original candidate set through the induction.

## Modules in dependency order

1. **Prices10** imports GraphSurface2InA4_7065, QuadOrdinary7065, QuadWeightedBezout7065 and QuadPrefixSlice7065. Supply the pinned zero separant, proper intersection and linear positive-index lemmas if absent. Keep the hypotheses on the two different charts separate.
2. **Evaluation10** implements the signed dimension bound, cofactor multiplication and variable hit-length injection of v8 flags.md. Use univariate division for common-hit recovery.
3. **MixedBasis10** proves the two triangular changes and leading independence in v9 mixed.md. Record the exact rank and convexity.
4. **RankSum10** gives closed sums of positive parts, first and second moments and the tangent inequalities. Reflect large comparisons using certified natural and integer arithmetic.
5. **LocalRows10** expands the physical substitution in a basis. Carry the linear combinations of original rows through elimination. Transport equalities from the prime field to L.
6. **Polar10** proves the one and two derivative order inequalities on hits and misses. Prove polar_step and induct on the total number of allowed columns.
7. **QuadCubic10** imports Polar10 and verifies the translation identities and rational center argument of upper.md.
8. **Lengths10** proves both adaptive comparisons of polar.md and pure.md using the member with least total length in the remaining set.
9. **Quartic10** handles the horizontal quartic and the two extra identities in last.md by row_vanishes, then evaluates the small degree table.
10. **ShiftPivot10** proves the shifted monomial inequality, the rational denominator induction and minimal_price. The late scalar criterion in universal.md reuses its Taylor expansion.
11. **SurfaceWeight10** proves the improved padding formula and weighted intersection price. Use a power lift outside the finite set of coordinate values, including the single-polynomial fiber case.
12. **Terminal10** assembles the disjoint threshold count, the survivor rank and the two septic conclusions.
13. **Higher10** checks the combined polar in higher.md, the two alternative lengths and the cubic reductions.
14. **FourthBasis10** proves the rank inequalities of enhance.md. The input uses the upper estimate and the cofactor uses the lower estimate. Prove the summed correction by interval counting.
15. **Coverage10** checks the exact prices, integer score inequalities and monotonicity. State four_cap separately from the unrestricted theorems.

For the shortest septic path omit modules 13 and 14. With actual derivative weight at least four, only the stronger septic theorem is needed, so modules 10 and 11 can also be omitted. The Python logs are regression data. A Lean proof must check the sparse combinations and inequalities internally.

In Coverage10 add the coefficient extraction in center.md by homogeneous degree and derivative weight, followed by the root bound and the two-length comparison of Lengths10. This path uses MixedBasis10 independently of FourthBasis10.

~~~lean
theorem top_nine (v : Valid M R S) (hb : jetDegree R = 30)
    (ht : 9 ≤ topHorizontal R) :
    S.card ≤ 215571040318731594
~~~

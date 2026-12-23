# Lean 4 implementation plan

These are proposed interfaces in ProximityPrize/SubmissionLower/.
They have not been compiled. Use the existing base field, physical
shift, jet evaluation and filtered degree interfaces. Keep each file
below 2200 lines as a design target. Separate certificate arrays from
the proof that a checked certificate implies a bound.

1. QuadLocalLength13. In a Noetherian local domain with derivation,
   prove localDerivativeCut (h : length (A / H) = m) (hp : m < p)
   (ht : t in maximalIdeal) (hu : IsUnit (delta t)) returning
   an index i in 1..m with IsUnit (iterate delta i H). Use powers of
   the maximal ideal, Nakayama, quotient extension and Leibniz.
2. QuadIsolated13. Combine filtered cuts with lengths in v12 flow,
   QuadPrefixSlice7065 for the curve hit, and the stable prime criterion.
   Prove isolatedBound (cover : Jets S subset V Q) (proper : R does
   not divide Q) (small : b*d < p) (mass : stableMass R Q = e)
   giving A times card S at most (bd-e)(d+b-1)ND + AeD(D+b-1).
   Assign each point to one containing component. Use the disjoint
   nonisolated alternative from GraphSurface2InA4_7065 and v12.
3. QuadRankPair13. Prove rankDifferenceLe at one site by the pivot
   shift of rank13.md. Formalize the finite sums first, then the
   stride recurrences by telescoping, checked by exact integer reflection.
4. QuadRankEnvelope13. Sum over sites with exceptions. Prove
   rankTest (hgap : 0 < surplus) returning a proper auxiliary equation.
   Reuse the weighted cut and zero-separant prices. Keep the ordinary
   price from QuadOrdinary7065 available as an independent alternative.
5. QuadPolarRows13. Use prime-field row reductions with a residual
   checker proving membership in the row span, then extend scalars.
   Prove polarOrder at a received point, also after translation by
   a rational function regular there.
6. QuadGroup13. Group by multiplicity via primitive factorization.
   Prove sylvesterOrderLe using permutations, the resultant degree
   sum and nonvanishing for coprime groups. Record the weighted
   minimum and division lemmas separately.
7. QuadLinear13. Reflect CHAIN, CERT and AD. Prove linearReduction
   and patternBound by induction on the successive support ceilings.
8. QuadCenters13. Formalize the quadratic and cubic mean comparisons,
   the d=7 squared cubic, and the two translated chains for d=8.
   Keep the zero affine polar as a separate necessary identity.
9. QuadQuadratic13. Check the quadratic support reductions and
   supplementary polynomial certificates by induction. Separate
   nonzero and repeated corrected cubic.
10. QuadTwoCenters13. Prove the shifted quintuple-root identity by
    clearing 3, then compare coefficients. Split the two rational
    centers, charge exceptional denominators and sum the last
    inequalities. Conclude card S <= 106112503129385854 for W degree two.
11. QuadData13. Store exact certificate data for the shape comparisons.
12. QuadWindow13. Prove the conditional static bound for actual W
    degree one with a paid pattern, take the maximum over W degrees,
    and compute the monotone endpoints. State the budget comparison
    separately from any protocol claim.

The first two modules are independent of the decic certificates.
A production implementation still needs formal proofs of the imported
mathematical lemmas where only prior proof notes are available. No
axiom asserting the existence of the small auxiliary Q is justified.

## Additional interfaces and planning estimates

13. QuadCurveCut13. Import QuadLocalLength13, QuadIsolated13 and
    the v12 filtered-curve lemmas. Prove curveDetector (q : PrimeCurve)
    (small : degree q < p) (moving : Nonstable q delta) returning
    g in q with degree at most degree q and delta g outside q. Prove
    curveSumBound via a finite assignment and the proper cut. Add
    the two-generator version of localDerivativeCut.
14. QuadClearing13. Import the Taylor recursion. Prove linearClear
    (hu : wDegree R = 1) (hi : 4 <= i) (hk : i <= k+1) giving a
    numerator of degree at most 1+(b-1)(i-3) for the digit times
    P^(i-3). Use restrictedConeBound with the flow lemma and the
    extra E exponent cap. Counterexample families can remain
    independent of the counting theorem.
15. QuadHigherRank13. Import QuadRankPair13, QuadRankEnvelope13 and
    the v10 received-center bound. Prove higherRankBound
    (hb : 11 <= b) (hb' : b <= 30) (h : threshold b <= H0)
    giving card S <= 204683731990166998. Feed support alternatives
    into QuadWindow13 only after their hypotheses have been checked.

| Proposed file number | Estimated lines |
|---|---:|
|1|950|
|2|1800|
|3|2050|
|4|1600|
|5|1450|
|6|2000|
|7|2050|
|8|2100|
|9|1850|
|10|2100|
|11|1250|
|12|1050|
|13|2150|
|14|2000|
|15|1800|

The file numbers group the subjects. Build file 12 last. These are
planning estimates assuming the indicated dependencies are available.

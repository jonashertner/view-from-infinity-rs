# Proposed Lean 4 interfaces for v12

These are proposed signatures in mathematical shorthand. No Lean build or repository changes are claimed. Target the existing ProximityPrize/SubmissionLower/ namespace in at most 15 files, aiming for at most 2200 lines per file. Size and availability of the commutative algebra dependencies require a repository audit. The earlier handwritten v8 through v11 lemmas used here remain prerequisites where absent from the repository.

Let S hold the data in README.md including the finite field, injection of sites, word, k, A, R, exact b and u, ceilings and the primitive irreducible equation hypotheses. Let C be a Finset of polynomials over L and H a proof of ListSpec S C, comprising the pointwise degree, agreement and identity hypotheses. Use natural cardinalities and floors after clearing positive denominators. Use a separate name hor for horizontal degree. Define NonSep S f by vanishing of the separant identically, and Positive S f by membership in a positive-dimensional component of the genuine open coefficient equations over the algebraic closure. Define UnusedZero S by vanishing of the cleared numerator F in families.md on R.

## Dependencies and modules

Reuse the filtered degree, localization and proper-hit induction of QuadPrefixSlice7065, the zero-separant interface of QuadOrdinary7065 and the proper-intersection machinery of GraphSurface2InA4_7065. The names below are local targets.

| File suffix | Main output |
|---|---|
|MovingDegree12|`irreducible C -> 0 < dim C -> JetInverse C J D -> deg C <= deg J * D^(dim C-1)`. Prove saturation preserves the section leading term using the indeterminate evaluation form. Keep residue field degrees in dimension zero.|
|TrueJet12|`avoids P q -> stable delta q -> F in q -> TrueJetPrime S q` by truncated Leibniz to p and the bound bk<p. Prove the rational inverse for coefficient families and the reverse stability implication.|
|LengthCut12|`coprime F G -> fits F a -> fits G d -> sumLengthMass F G <= massAmbient * a * d`. Use two nonzero divisors and cyclic prime filtrations. Include the length-one stability lemma.|
|SurfacePrime12|`notStable q -> ord q F = m -> m < p -> deltaIter m F notin q` on the smooth chart. Use the dimension-one regular localization and the derivative of a uniformizer.|
|Families12|`H -> UnusedZero S -> C.card <= jetfamily b k A` and `H -> not (UnusedZero S) -> (C.filter (NonSep S or Positive S)).card <= proper b k A`. Assign points to the first containing component.|
|Variation12|`polynomialFlow P V -> independentE P -> P * deriv J = 3 * partialE V * J`. Then deduce the top-weight critical order by local coefficient comparison and injectivity of integers below p.|
|ThreeCuts12|`H -> u = 1 -> independentE P -> actualWeight S <= r -> C.card <= total b k A r` for the range of (3) in flow.md. Use one hit on each thick curve after eliminating common hits by the Vandermonde inverse.|
|PairGrade12|`gradeEmbedding i j q -> rankDiff i j <= pivotDiff i j + unmatched i j q` by minimum weight, triangular completion and grade pairing.|
|RankBoxes12|`H -> b = 9 -> Profile S bound -> sumCapped S <= bound -> C.card <= rankPrice S` for each box. Prove the finite sum formulas by splitting at integer breakpoints and use signed widths. Include variable lengths.|
|Grouped12|`siteData S x -> sylvesterOrder S x >= assignment S x` and the degree budgets for the content, derivative and cross resultants of groups indexed by multiplicity.|
|QuadNine12|`H -> b = 9 -> u = 2 -> C.card <= quadPrice k A` by the v11 support lemma, row certificates and the 33 grouped cases.|
|LinearSupport12|`H -> b = 9 -> u = 1 -> C.card > linearPrice k A -> ResidualEW S`. Use the g-one and flow alternatives first, then the corrected sextic and successive polars.|
|Trace12|`ResidualEW S -> squarefreeFive S -> 1679483 <= sumCapped S -> False` with the additional H=5 and polar hypotheses in ewres.md. Include the H<=4 and other grouped tests as separate lemmas.|
|RationalRoot12|`H -> alignedRoot S a b e -> weightedHits S f >= L*A + g*(A-k-e)` for each member with nonzero af-b, interpreted in integers. Deduce all three repeated-linear cases by long division and the certificates.|
|Assembly12|`H -> S.b = 9 -> C.card <= nonicPrice S.u S.k S.A` and the fixed-budget corollary through b=9. State higher-degree implications separately. No lemma may assert the remaining isolated allowance without a new proof.|

For finite verification, generate lists of row combinations in the prime field, check the combinations and extend to L. For each integer certificate prove the local inequalities by reflection on the stated finite ranges, then apply summation and the symbolic global degree budgets. The box inequalities can use exact finite sums and monotonicity from the worst endpoints. Treat primality and lower-level rank lemmas as explicit dependencies. Keep the numerical search out of the trusted proof.

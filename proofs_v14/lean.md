# Lean 4 blueprint

These are proposed interfaces in ProximityPrize/SubmissionLower/. They have not been compiled. The names below identify mathematical targets, not declarations asserted to exist. Use the v13 blueprint for the underlying flag and jet intersection lemmas. In particular the implementation depends on the inherited v8, v10, v12 and v13 mathematical results where the pinned notes use them. A Python replay cannot discharge those dependencies in Lean.

Let P denote the fixed prime, L the extension field, S a finite set of distinct prime-field sites, w the word, R the equation, and F the finite list. Let Setup contain the field, weight, height, agreement, irreducibility and solution hypotheses in README.md. Orders can be WithTop Nat, casting to integers only after proving finiteness. Use integer counts for all strict comparisons. Avoid representing a negative score margin by Nat subtraction.

| Proposed module | Target lines | Dependencies and main declaration |
|---|---:|---|
|QuadSepShift14|900|Physical shift, Hasse Taylor. sep_order (x : S) gives p_x+1 >= s_x and the leading coefficient identity for positive order.|
|QuadSepHits14|700|QuadSepShift14, polynomial divisibility. hit_order_sum (f : F) (hne : evalJet f (partialW R) != 0) gives sum over hits <= (b-1)k+3.|
|QuadScale14|1450|QuadRankPair13, truncated series. scaled_basis (ha : T <= a) (hcnt : PivotCounts T) identifies the graded rank with surviving pivots.|
|QuadProfile14|1700|QuadScale14. stride_correct (t : Nat) certifies the sorted four-line envelope and triangular sums.|
|QuadDebit14|1150|QuadProfile14 and QuadRankEnvelope13. debit_le (x : S) (len : Nat) bounds local rank by C(len,s_x).|
|QuadAdaptive14|1200|QuadSepHits14, QuadDebit14 and weighted intersection. adaptive_price (hs : Setup) (hc : ValidRow b r cert) (hg : 0 < gap cert k A) gives F.card <= price cert, including zero separants.|
|QuadSchedule14|1400|QuadAdaptive14. uniform_price (hs : Setup) (h : height <= endAll A b) returns F.card <= uniformPrice b. Check all 170 witnesses separately from their monotone extension.|
|QuadPolarProducts14|1900|QuadPolarRows13. product_order (cert : QuadraticRow) (ok : checkRow cert = true) gives the claimed translated coefficient bounds. Use a sparse Sym2 basis over the prime field.|
|QuadCenter14|1900|QuadPolarProducts14. center_dichotomy (hU : U = 0) returns the c,d cases of polar14.md. Include light14.md chains via row certificates.|
|QuadRootProfiles14|1850|Gauss valuation on products, valued splitting field and Sylvester determinants. local_profile (x : S) (hu : unitLeading F x) returns the two finite multiplicity lists with their inequalities.|
|QuadRootDual14|1500|QuadRootProfiles14. grouped_order and complement_order verify clusters14.py and roots14.py certificates with integer weights.|
|QuadCone14|2050|Filtered degrees and the v12 flow construction. support_mass (hs : Support14 R u l) proves the explicit upper bound (3) via rational polygon sums.|
|QuadComponent14|2050|QuadCone14, QuadLocalLength13 and QuadPrefixSlice7065. component_price and projected_witness implement (4) and (5) including the stable surface exception.|
|QuadBudget14|1250|QuadSchedule14, QuadRootDual14, QuadCenter14, QuadComponent14, inherited proper and zero parts from GraphSurface2InA4_7065 and QuadOrdinary7065 when applicable. close_prefix (hs : Setup) (hc : height <= commonEnd A) proves F.card <= 269648998068151729.|

In QuadSchedule14 verify the integer identities for n,d,H,J and price with a proved reflection checker or primitive recurrence equations. Pair basis counts must be checked at both caps. In QuadBudget14 keep support alternatives separate, and use each debit proof only on the list left after removing the zero part. Do not promote the conditional isolated-point allowance into a theorem. The numerical obstruction in shadow14.md is optional and supplies no lemma needed for the successful cases. The line counts are planning estimates only.

# KoalaBear v10 | A whole-list bound through degree seven

**Partial result. Every septic in the stated window is covered, at every height and agreement.** The proof also covers all degree-eight equations quadratic or cubic in W, and degree-nine equations cubic in W. The first unresolved case is degree eight linear in W. Unconditional closure through degree 30 and the corresponding full protocol scores are open.

## The theorem

Let \(p=2130706433,\ L=\mathbb F_{p^6}\). Fix \(N=262144\) distinct prime-field sites and an arbitrary L-valued word. Put \(k=131071+h,\ 201\le h\le3849,\ K=134920\). Count distinct polynomials f over L of degree at most k having at least A agreements and satisfying
\[
 R(X,f,f^{[1]},f^{[2]},f^{[3]})=0
\]
identically, using Hasse derivatives. The polynomial R is fixed, irreducible in the four jet variables \(Y,Z,E,W\) over \(L(X)\) and taken primitive in X. Its exact jet degree is b, with true weight at most bk at weights \(1,k,k-1,k-2,k-3\) on \(X,Y,Z,E,W\). We use the v9 window
\[
 5\le b\le30,\quad 4\le r\le12,\quad 2\le c\le6,\quad
 1\le u\le3,\quad 2u\le c,\quad 2c-u\le r\le b+c.
\]
Here r and c bound \(z+2e+3j\) and \(e+2j\) on each monomial \(Y^i Z^z E^e W^j\). The actual W degree is u. Use actual maxima in cofactor subtractions. Write H for maximum \(z+e+j\), g for maximum \(e+j\), and \(H_0\) for maximum \(z+e+j\) at degree b. These hypotheses allow varying hit sets, arbitrary singularities and positive-dimensional families. All assertions are for one R.

With the supplied allowance **269648998068151729** held fixed, the following are integer upper bounds at maximum height. They apply at every smaller height. The broad bound permits r to be a loose cap. When the actual maximum derivative weight is at least four, the sharper column applies.

| Score | A | All septics | Broad slack | Septics with actual weight at least four | Sharper slack |
|---:|---:|---:|---:|---:|---:|
|70.65|178808|267972729882497538|1676268185654191|189468821593758125|80180176474393604|
|70.68|178779|268102810099705105|1546187968446624|189530294601855680|80118703466296049|
|70.70|178759|268192569716766959|1456428351384770|189572707212520524|80076290855631205|
|70.72|178740|268277878519087180|1371119549064549|189613012380569269|80035985687582460|
|71.00|178469|269498604662787483|150393405364246|190189293299432743|79459704768718986|

The comparison uses the 70.65 allowance throughout. The other scores are sensitivity checks on this mathematical gate. They do not recompute the remaining protocol expenditures. All intermediate agreements are covered by monotonicity. See [verification.txt](verification.txt) for the exact rows headed "Terminal price" and "Pure degree 4800".

## Proof map and disjoint counting

Use the pinned v8 flags.md and v9 mixed.md rank lemmas contained in koala_v9.zip. At a site x with value w let \(s_x\) be the order of
\[
 R(x+t,w+tZ-t^2E+t^3W+t^4\eta,Z,E,W).
\]
For a monomial box and integral lengths at sites, compare the global evaluation rank with its restriction to each candidate's own hits. A strict inequality forces a second equation coprime to R. This is the common counting step. On writing \(L_i=N(1+2(i-1)k)/A\), the ordinary prices are
\[
 S_b=\lfloor b(b-1)(L_{b-1}+b-2)^2\rfloor,\qquad
 T_{b,D}=\lfloor bD L_b^2\rfloor.
\]
The first counts identically zero separants. The second counts the remaining solutions when the second equation has jet degree at most D. The final support case uses a smaller weighted version of the second price.

Use these alternatives for each fixed septic.

1. For \(u\ge2\), [upper.md](upper.md) gives \(S_7+T_{7,800}\le31835676014713788\). Local row reduction removes top Y coefficients. A translation invariant of the quadratic W coefficient resolves a case where individual polar estimates fail.
2. For \(u=1,\ g\ge2\), [polar.md](polar.md) and [last.md](last.md) give \(1+S_7+T_{7,4800}\le190189293299432743\). The one extra member covers an exceptional root in an adaptive test. The argument uses alternative contradictions under a single oversized-list hypothesis. There is no charge per elimination.
3. For \(u=g=1\), [pure.md](pure.md) proves the same bound except on its final support. All terms there have derivative weight at most three. This proves the sharper column whenever the actual maximum is at least four.
4. On that last support [pivot.md](pivot.md) first removes zero separants. Next it counts a single sublist by adding two incidence statistics before taking a threshold. A vanishing pivot increases the order of the separant. A nonzero pivot permits a rational parametrization whose denominators are powers of the same local polynomial. On the survivors variable lengths force a proper second equation, counted once by the reduced weighted price. This gives the broad column after taking the maximum over the alternatives.

[Higher degrees](higher.md) uses the same local elimination and an additional combination of three polars. The maximum costs at 71.00 are as follows.

| Case | Whole-list bound |
|---|---:|
|Degree 5, pinned v8|240702112412487960|
|Degree 6, pinned v9|197945520982196972|
|Degree 8, quadratic W|74461378330242305|
|Degree 8, cubic W|49582269960625875|
|Degree 9, cubic W|72944443047918175|

## What extends to larger degrees

* [universal.md](universal.md) gives a two-parameter recovery test when the leading fourth-digit pivot vanishes. A later linear combination of two binomial coefficients suffices. It works at arbitrary physical order under the stated weight conditions.
* [enhance.md](enhance.md) uses four simultaneous degree caps. A lower rank for the cofactor and an upper rank for the input give a sufficient physical order sum at degree 30 of **5494297**, up from 5449985 at the weakest agreement. The new test costs at most 266636351732553410. In the window of actual weights 4 through 12 it covers \(H_0\ge9\) in 150 of 152 profiles. For \((H,c,r)=(11,6,12),(12,6,12)\) the cutoffs are respectively 5500635 and 5494297, sufficient for \(H_0\ge10\). The profile count concerns degree constraints, not a proportion of candidate lists.
* [center.md](center.md) covers **all degree-30 equations with top horizontal degree at least nine**, including the last two profiles above. The bound is 215571040318731594. One coefficient of output degree 29 shows that, apart from at most one polynomial, each candidate has at least 43537 hits of order below 21 on the boundary. The same argument improves the horizontal-degree thresholds at degrees 8, 15, 19, 22 and 26. In particular an unresolved linear W octic must have top horizontal degree at most two.
* The pinned v9 sweep.md test applies independently across degrees. Its degree-30 price is 215571040318731593 at the weakest agreement, under its own condition. A smaller price for one test cannot be used with the weaker hypothesis of a different test.
* The remaining unrestricted cases are linear W at degree 8, linear and quadratic W at degree 9, and degrees 10 through 30. In particular the small-support denominator argument has no universal analogue here for several high digits in the leading row. The available estimates do not show that every such R has sufficiently small total order or sufficiently many usable pivots. At degree 30 and 71.00 the unrestricted fallback from v8 wide.md is 2336431410812685063954. This upper estimate misses the allowance. It provides no counterexample to the requested list theorem.

## Replay

Run from the extracted directory with Python 3.12 and a POSIX shell.

~~~sh
sh run.sh
python3 -B tables.py 7065 3849 7 4 2 1
~~~

The second command looks up a score in centibits, height, b, r, c and u. The first checks SHA256SUMS and the v9 pin
**9846c9b23b0d926ec5fad237be00921c36fd95fcacc4b36477b85466a5bc6da1**.
It replays the predecessor including earlier controls in a temporary directory, runs all new and retained checks, then compares verification.txt, grid.csv and centibits.csv byte for byte. The success marker is EXACT_DIFF_ZERO. The source audit rejects floating and complex literals, float conversion, true division and the two forbidden dash characters. All calculations use the Python standard library.

The grid stores all 3649 heights at five checkpoints. It compresses 1202 cap tuples by their identical price formulas. The all-b columns use the unrestricted fallback where needed. W-specific columns use exact W degree. The site-test columns require the pinned v9 sweep hypothesis. The other table gives maximum-height prices for all 36 centibit thresholds, checked by integer powers. [lean.md](lean.md) describes proposed proof interfaces. The mathematical argument and finite certificates have not been checked by Lean.

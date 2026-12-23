# KoalaBear v14 | Physical orders and the degree 30 window

**Partial result.** Every equation in the degree 5 through 30 window meets the fixed list bound for every height from 201 through 764 at 70.65, and through 335 at 71.00. These are unconditional single-equation bounds. They do not cover all heights through 3849. Across that entire height interval the consecutive unrestricted result remains degrees 5 through 9. The decic endpoint at 70.65 improves from 2001 to 2117. The restriction still needed in higher decic cases concerns linear W.

## Scope and numerical results

Take p=2130706433, L the field of p^6 elements, N=262144 distinct sites in the prime field, and any L-valued received word. Let k=131071+h with 201<=h<=3849. Count distinct polynomials f over L of degree at most k agreeing at A or more sites and satisfying

    R(X,f,f^[1],f^[2],f^[3]) = 0

identically, using Hasse derivatives. R is one primitive polynomial over L[X], irreducible over L(X) in the four jet slots Y,Z,E,W, of exact total jet degree b and weight at most bk under weights (1,k,k-1,k-2,k-3). Write r,c for upper caps on z+2e+3j and e+2j on monomials with horizontal powers z,e,j in Z,E,W, respectively. Write u for actual W degree. The window is

    5 <= b <= 30,   4 <= r <= 12,   2 <= c <= 6,
    1 <= u <= 3,    2u <= c,       2c-u <= r <= b+c.

Use actual maxima in the rank tests. No common hit set, isolated-point condition or everywhere nonvanishing separant is assumed in the whole-list columns.

The fixed allowance at every agreement is **269648998068151729**. The common degree 5 through 30 upper bound over the certified height prefixes is **268599997024164454**, leaving **1049001043987275**. This conservative maximum is attained in the degree 20 price calculation. Degree 11 at actual derivative weight 5 limits the height. The score labels use the supplied conversion with this fixed comparator. These tests alone do not certify complete protocol scores.

| Score | A | Last h for all degrees | Last h for degree 30 alone | Last h for all decics | Decic bound at that h | EW patterns through 3849 |
|---:|---:|---:|---:|---:|---:|---:|
|70.65|178808|764|1336|2117|240105318775954114|46 of 55|
|70.68|178779|727|1299|2080|239905794746095173|46 of 55|
|70.70|178759|702|1274|2054|239765651254340678|46 of 55|
|70.72|178740|678|1250|2030|239636341725689930|46 of 55|
|71.00|178469|335|907|1684|237777271120199457|45 of 55|

Each endpoint means the last certified height of the stated test. The decic upper bounds increase with height, so the displayed bounds cover the shorter heights too. The exact per-degree schedules are in centibits.csv, columns h10 through h30. The results in the first and third height columns are consecutive in degree. Larger individual endpoints in between do not extend the common range.

## Proof and accounting

1. [Formal orders](local14.md) proves the local separant identity and the per-solution hit budget. Absence of W in the highest total jet layer does **not** save k. A primitive irreducible control achieves the entire budget on the zero solution. A different control attains equality at all N sites at order four, including with an EW term. Neither exhibits a large list.
2. [First jet scaling](pair14.md) gives exact pivot ranks on the high homogeneous layers and certified low-layer bounds. [Larger caps](tune14.md) raises the sufficient decic order limit to 1894958 at 70.65 and 1878363 at 71.00 at maximal k.
3. [Adaptive lengths](sep14.md) combines the separant budget with the rank bounds. Equation (1) and the 170 entries of sep14.ROWS require no bound on the number of equality sites. Use the inherited derivative-weight-three bound through degree 30 and weight-four bound through degree 20 for the other supports. In degrees 5 through 9 take the v13 whole-list tests. In degree 10 use the disjoint cases by W degree in tables.py. This proves the common result by taking the largest of alternative bounds on the same single equation. The zero-separant part and any deletions are charged once within each applicable proof.
4. Equation (2) of sep14.md supplies separate, conditional full-height tests. At 71.00 a decic of actual charge five passes at up to 93332 equality sites with D=10000 and price 75831686386140963. For degree 30, charges 4, 5, 6, smaller boxes suffice at 54208, 26699, 9231 sites respectively. Only specific order ranges need counting. For charge four the range is 16 through 29. The verifier checks every order, including the two endpoints. At D=10000,T=4300 the best tested charge-twelve price at degree 30 is 2459565892755911000, over budget.
5. [Limits of nonlinear schedules](shadow14.md) gives an exact optimization over all individual site lengths for a two-type abstract instance at maximal height. The four partial budgets alone do not force the desired signed-width test in the specified boxes. The obstruction for the largest boxes uses the implemented upper debit. No general impossibility theorem for other rank comparisons or actual polynomial lists is claimed.
6. [Cluster bounds](clusters14.md) use weighted root orders on repeated EW factors. [Quadratic identities](polar14.md) and [translated chains](light14.md) treat the case of a vanishing affine polar. In the notation of those notes c=0, d nonzero passes at all heights with 908 units left in the order test. [Common factors](roots14.md) settles squarefree F of degree eight with B=C=D=0 across all heights, including every possible common factor with G. Its worst order sum is 1873653.
7. [Component-specific cuts](component14.md) give an additional all-height support test with EW. In particular linear W decics with z+j<=1 and z+2e+3j<=5 on every monomial cost at most 257113843470182256. The more restrictive degree 30 test costs 249346276431378240. The separate witness test reaches projected curve degree 21780 for degree 30 linear W, subject to the specified stable surface exception. No blanket small-degree claim is made about occupied curves.

For the decic assembly use v13 lin13.md to reduce the oversized linear W case to charge five and F=[EW]R of Y degree 5 through 8. The EW-free case uses v13 cone13.md. For each of the 55 patterns take the furthest valid height of v13 or the new grouped, centered or square tests in tables.py. The general group order bound is nondecreasing in k and the rank cutoff nonincreasing. The new tests requiring additional properties of F or a polar have separate columns or proof notes. They are not applied to an entire factor pattern without checking those properties. The maximum of the inherited linear price and the new pair and tune prices suffices on the resulting prefix. Quadratic and cubic W decics retain v13 bounds.

## What remains

At maximum height the first unresolved degree is ten. For example, in the squarefree degree-eight EW pattern with vanishing affine polar, the c nonzero, d zero test stops at h=3267 for 70.65 and 2812 for 71.00. The constant nonzero D branch with c=d=0 stops at 3757 and 3322. Some instances are separately covered by support or rank conditions. The general EW pattern endpoints are in patterns.csv. Higher degrees also have unrestricted open cases. Weight four beyond degree 20 and weight five through degree 30 are not unconditionally paid at all heights. An additional constraint on simultaneous high physical orders and equality, or another bound on isolated nonzero-separant members, is still needed for the full target. No isolated allowance is treated as a proved count.

## Replay and files

With Python 3.12 and a POSIX shell run the following in the extracted directory.

~~~sh
sh run.sh
python3 -B tables.py 7065 764 30 12 6 3
~~~

The second command looks up centibits, height, b, r, c, u. The first checks SHA256SUMS, source syntax and typography, replays the pinned predecessor recursively including its controls, runs twelve new jobs and compares three CSV files and verification.txt byte for byte. Its success marker is EXACT_DIFF_ZERO. Temporary space is needed for the nested archives. The predecessor is koala_v13.zip with SHA-256 93ffa367ef186b2c0f9c8f9584dfc80cca70bcdccc9d088c02b11c01185ae09f. Its helper sources are also present at the top level and checked against the pin. The copied tables module is named tables13.py.

The grid groups 1202 cap tuples by shared formulas at 18245 score-height rows. Each all_b entry gives the unrestricted estimate, retaining the inherited fallback when a test fails. Negative slack indicates failure of a sufficient bound. The M_eta columns give sufficient counts for their actual derivative charge, and negative entries give no certificate. Support and witness columns require their named hypotheses. The 36 centibit rows use integer powers to check the agreement conversion. The [Lean plan](lean.md) is a blueprint only. The replay verifies the arithmetic and finite certificates. The mathematical arguments have not been compiled in Lean.

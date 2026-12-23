# KoalaBear v12 | Nonics and moving evaluation

**Partial result. The full list for one equation is within the fixed allowance for every degree 5 through 9, every requested height, and every requested threshold.** Both linear and quadratic W nonics are covered. For degree nine the worst bound is **243622686975893576**, with **26026311092258153** to spare.

The variation determinant extends to weight four. All equations of actual derivative weight at most four are covered through degree 20. A separate argument bounds all positive-dimensional polynomial families and the zero-separant part even at degree 30. The isolated remainder still prevents an unconditional result for arbitrary degrees 10 through 30. No full protocol score is claimed.

## Statement

Let \(p=2130706433\), \(L=\mathbb F_{p^6}\). Use \(N=262144\) distinct prime-field sites, an arbitrary L-valued word, \(k=131071+h\), \(201\le h\le3849\) and \(K=134920\). Count distinct \(f\in L[X]\) of degree at most k agreeing at at least A sites and satisfying
\[
                      R(X,f,f^{[1]},f^{[2]},f^{[3]})=0
\]
identically. Brackets denote Hasse derivatives. Take one R primitive in X and irreducible in \(L(X)[Y,Z,E,W]\), of exact jet degree b and weight at most bk at weights \(1,k,k-1,k-2,k-3\) on \(X,Y,Z,E,W\). The cap window is
\[
 5\le b\le30,\quad 4\le r\le12,\quad 2\le c\le6,\quad
 1\le u\le3,\qquad 2u\le c,\qquad 2c-u\le r\le b+c.
\]
For horizontal exponents \((z,e,j)\) in Z,E,W the caps r,c bound \(z+2e+3j\) and \(e+2j\) respectively, and u is the actual W degree. Use actual maxima when subtracting cofactor caps. Write H for maximum \(z+e+j\), g for maximum \(e+j\), and \(H_i\) for maximum horizontal degree on the jet layer of degree \(b-i\) when present. There is no common-hit, isolation, or generic-smoothness assumption.

## Nonic bounds at the worst height

| Score | A | Linear W and maximum | Slack vs 269648998068151729 | Quadratic W | Cubic W |
|---:|---:|---:|---:|---:|---:|
|70.65|178808|242699799839826354|26949198228325375|86943581331064158|72668116207963739|
|70.68|178779|242778543596093150|26870454472058579|86971790106313570|72691693319926014|
|70.70|178759|242832871965245501|26816126102906228|86991252433585475|72707960083196621|
|70.72|178740|242884500808982627|26764497259169102|87009747696174034|72723418566344730|
|71.00|178469|243622686975893576|26026311092258153|87274191871326611|72944443047918175|

All comparisons use the same supplied 70.65 gate allowance. The threshold tests at other scores change A only. The estimates increase weakly with k and decrease weakly with A. The largest entry among all degrees 5 through 9 is the inherited septic bound 269498604662787483, leaving 150393405364246. Each degree is an alternative for one R.

## Proof of the nonic claim

Use the degree 5 through 8 results in the pinned v11 archive and its predecessors. For b=9 the order \(s_x\) is the t order of
\[
 R(x+t,w_x+tZ-t^2E+t^3W+t^4\eta,Z,E,W).
\]
Set \(s=\min(s_x,9-H_0)\) at each site. Primitivity and the top layer give at most 12 sites with excess and total excess at most 432 by v10 upper.md. The older inputs are the signed dimension and weighted intersection lemmas of v8 flags.md and weighted.md, the mixed rank of v9 mixed.md, the polar and basis lemmas of v10 polar.md and enhance.md and the nonic support tests of v11.

The new [paired rank comparison](rank12.md) bounds the difference between the input and cofactor ranks directly on matched grades. The larger [second pairing](rankplus.md) covers a capped order sum through 1679482 for derivative weight five and upper weight three. In both cases the cofactor subtracted globally is still a multiple of R. The auxiliary grade multiplier only proves a rank inequality. In the numerical price function the input with last two entries zero encodes the upper bound D+T on auxiliary weight at parameter one. No vanishing horizontal coefficients are inferred from this encoding.

For each equation use the following exhaustive alternatives.

1. Cubic W uses the inherited 800 comparison of v10 and v11. For quadratic W, v11 nonic.md first bounds the list or leaves a restricted support. [Quadratic W](quadratic.md) handles that entire support. The surviving coefficient of W squared has Y degree five, six or seven. Simultaneous resultants over all 33 multiplicity patterns give an order sum at most 1620042 where an oversized list would need at least 1630000.
2. For linear W with g=1 use v11 octlow.md. Its reduced support has weight at most four, with E squared absent. The v11 chart bounds apply. For g at least two, [linear W](linear.md) reduces to \(H_0\le2,H\le5,c\le3,r\le5\). If the EW term is absent, the W coefficient is independent of E, so use [the three-coordinate bound](flow.md) at weight at most five.
3. With EW present let F be its coefficient and d its Y degree. The corrected sextic argument excludes d=7. For H=2 the polar and grouped tests in linear.md and [ewres.md](ewres.md) cover all lower d. For H at least three and top horizontal degree two the successive polar identities and variable lengths in linear.md suffice. At smaller top horizontal degree the same file covers d at most three and all but the pure fourth power in degree four. The grouped tests in ewres.md cover degree six and reduce degree five to a squarefree quintic and two mixed patterns. [Rational-root lengths](pure.md) cover the pure power and both mixed patterns.
4. For the squarefree quintic with H=5 the corrected trace in ewres.md is itself a rational root. Its denominator is charged at finite poles and at infinity. Counting its agreements, its derivative and the full resultant together bounds the order sum by 1679481, inside the 1679482 range above. The smaller H case uses a separate certificate in the same file.

All support deductions in this contradiction argument hold on the original list if its size exceeds the largest relevant bound. In a test that deletes exceptional members, charge them once inside that test, then separate identically zero separants from the remaining proper intersection. Alternative tests on the whole list combine by maximum. This is implemented by tables.unconditional and tables.nonic_linear. No allowance from a different partition is added.

## What generalizes

* The [moving evaluation inequality](flow.md) saves one power of the degree D of the rational Taylor inverse. For an actual irreducible polynomial family C of positive dimension l with birational generic jet image J and inverse of common degree D, it gives \(\deg C\le \deg J\, D^{l-1}\). It uses the section \(f(X)=v\) at an indeterminate X with a new transcendental value v. It requires no specialization of a generic parameter at a received label.
* [The weight-four variation formula](flow.md) gives \(J'/J=3V_E/P\) in the polynomial-flow case. In the proportional leading case it also forces local degree \(j+2\) and determinant order \(2j\) at ordinary critical points. The degree inequality accounts for whole families even when the unused Taylor numerator vanishes. For a proper numerator, local intersection lengths pay for a further hit on nontransverse curves. At 71.00 the resulting weight-four estimate is 268599997024164454 at b=20 and 283574894088768990 at b=21. The weight-five bound with EW absent reaches b=10 at 249586266552211443.
* [All W degrees](families.md) gives two alternatives. If the first unused Taylor numerator vanishes identically on the equation, the full list costs at most 55290565777875626 through b=30. Otherwise zero separants together with all members in positive-dimensional polynomial families cost at most 27734262550923386. In that alternative proving an upper bound of 241914735517228343 on the remaining isolated members would suffice. This last number is the available allowance only.
* The inherited derivative-weight-three argument reaches b=30, and the cubic W result reaches b=11. For the broader window the unrestricted degree-30 estimate is still 2336431410812685063954 at 71.00. Failure of an estimate does not exhibit a large list.

## Replay

Use Python 3.12, its standard library, and a POSIX shell. Extract the archive, enter koala_v12 and run

~~~sh
sh run.sh
python3 -B tables.py 7065 3849 9 5 3 1
~~~

The first command validates SHA256SUMS, audits source and text, checks inherited helper bytes, replays the unchanged koala_v11.zip including ancestral controls, runs nine v12 jobs and compares verification.txt and both tables byte for byte. The final marker is EXACT_DIFF_ZERO. The predecessor SHA-256 is **7381a37570c4d0101b74551e788078762c039788eae628d3a03fd06493e4d577**. The second command looks up centibits, height, b, r, c and u.

The grid covers 3649 heights at five scores and groups 1202 cap tuples sharing formulas. The centibits table uses exact integer power comparisons for all 36 thresholds at maximum k. The all columns are unrestricted upper bounds, with the fallback where unresolved. W, g1, r3, r4 and r5_noEW columns require the indicated supports. The site_test columns require the inherited sweep test. The jetfamily and proper_nonisolated columns use the distinct alternatives in families.md. Isolated allowances are never added as established bounds. Signed slacks include failures.

The replay checks finite arithmetic, elimination certificates and control identities. The mathematical arguments are handwritten. The [Lean plan](lean.md) lists the outstanding formalization work.

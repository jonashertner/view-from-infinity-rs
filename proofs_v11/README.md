# KoalaBear v11 | The octic bound and a variation argument

**Partial result. All degrees 5 through 8 are covered at every requested height and agreement.** The new case is degree eight linear in W, including top horizontal degrees zero, one and two. For one octic the worst full-list bound is **261061028759393093**, leaving **8587969308758636** against the fixed allowance.

Two extensions reach beyond the octics. Actual derivative weight three is covered through degree 30, including polynomial flows with a vanishing unused coefficient. Cubic W is covered through degree 11. General degree nine is still open. This package cannot certify any of the requested full protocol scores.

## Exact statement

Let \(p=2130706433,\ L=\mathbb F_{p^6}\). Fix \(N=262144\) distinct prime-field sites, an arbitrary L-valued word, \(k=131071+h,\ 201\le h\le3849\), and \(K=134920\). Count distinct polynomials f over L of degree at most k with at least A agreements and
\[
 R(X,f,f^{[1]},f^{[2]},f^{[3]})=0
\]
as a polynomial identity. Brackets denote Hasse derivatives. Take one R primitive in X, irreducible in \(L(X)[Y,Z,E,W]\), of exact jet degree b and weight at most bk at weights \(1,k,k-1,k-2,k-3\) on \(X,Y,Z,E,W\). The cap window is
\[
 5\le b\le30,\quad 4\le r\le12,\quad 2\le c\le6,\quad
 1\le u\le3,\quad 2u\le c,\quad 2c-u\le r\le b+c.
\]
On a horizontal monomial \(Z^z E^e W^j\), r and c bound \(z+2e+3j\) and \(e+2j\), while u is the actual W degree. We allow loose caps. Use actual maxima for cofactor subtractions and for support tests. Write H for maximum horizontal degree \(z+e+j\), g for maximum \(e+j\), and \(H_i\) for maximum horizontal degree on the homogeneous jet layer of degree \(b-i\) when present. No assumption on common hit sets, isolation, or smoothness is used.

### Worst height over the whole octic class

| Score | A | Octic upper bound | Slack vs 269648998068151729 | Weight three, worst through b=30 |
|---:|---:|---:|---:|---:|
|70.65|178808|259579612549543056|10069385518608673|231341215576977725|
|70.68|178779|259705902197665860|9943095870485869|231416274045595283|
|70.70|178759|259793046251480270|9855951816671459|231468059791975205|
|70.72|178740|259875869226382321|9773128841769408|231517272353466718|
|71.00|178469|261061028759393093|8587969308758636|232220910659113550|

These bounds increase with k and with decreasing A. All comparisons use the supplied 70.65 allowance. The other scores test the same mathematical gate with different agreement thresholds. The budget outside this gate has not been recalculated.

## How the octic proof fits together

The local statistic \(s_x\) is the t order of
\[
 R(x+t,w_x+tZ-t^2E+t^3W+t^4\eta,Z,E,W).
\]
The inherited mixed rank test compares an evaluation rank lower bound with a sum of local bounds. Each member contributes its own hit lengths. A strict comparison forces a second polynomial equation coprime to R. The precise input lemmas are in v8 flags.md, v9 mixed.md and sweep.md, and v10 upper.md inside the predecessor archive chain. With \(L_i=N(1+2(i-1)k)/A\), the two ordinary prices are
\[
 S_b=\lfloor b(b-1)(L_{b-1}+b-2)^2\rfloor,\qquad
 T_{b,D}=\lfloor bD L_b^2\rfloor .
\]
The first counts identically zero separants, and the second counts the remaining sublist subject to a second proper equation of jet degree at most D. In [chart.md](chart.md) the smaller weighted singular bound is also available.

1. Quadratic and cubic W octics are inherited from v10. Their bounds are at most 74461378330242305 and 49582269960625875.
2. For linear W with \(g=1\), [octlow.md](octlow.md) either pays \(S_8+T_{8,800}\) or reduces the actual derivative weight to at most four. Here the \(E^2\) coefficient is absent. The same argument works at degree nine.
3. For linear W with \(g\ge2\), [octhigh.md](octhigh.md) uses simultaneous polar equations. A successful rank comparison pays at most \(12+S_8+T_{8,1200}\). Otherwise the top horizontal degree is at most two and the only possible term above derivative weight four is EW at \(H_0=2\). [octlow.md](octlow.md) covers that case by a resultant and a rational center. On the weight-four remainder a corrected fourth polar covers nonzero \([Y^6E^2]R\). These two tests each cost at most \(2+S_8+T_{8,2000}\).
4. Apply the three-coordinate argument of [chart.md](chart.md). At actual weight three use (1). At weight four with no degree-eight term of weight four, the reduced mass is \(67/2\). Otherwise the only possible top term of weight four is \(Y^6ZW\), since \(H_0\le2\) and the \(Y^6E^2\) case is paid. In (2) of chart.md, a has Y degree six and C has smaller Y degree or vanishes. The exceptional ratio is impossible. The unused Taylor equation is proper and replaces one incidence factor. The maximum of these alternatives is evaluated by tables.octic.

At a fixed R these are alternative implications for the whole list. In particular, earlier support reductions in the oversized-list contradiction do not remove members or use a portion of the budget. In an individual rank test remove the exceptional roots of its nonzero polars once, then count identically zero separants and the remaining proper intersection. In the three-coordinate test count the zero separants and the complementary chart. The two types of test combine by maximum.

## What generalizes and what remains

* [wronskian.md](wronskian.md) proves the weight-three extension. If the unused coefficient vanishes, the highest-weight flow gives a polynomial trajectory. The determinant of its three initial-value variations restricts the denominator to at most three simple roots. A local weight argument halves the denominator payment at multiple roots. The combined mass is at most \(99/4\).
* At actual weight four the unused coefficient test covers all degrees through ten outside the explicit proportionality (2) of chart.md. With g equal to one, degree nine is covered with no support hypothesis, at cost at most 223111726980153623.
* [nonic.md](nonic.md) covers every cubic W equation at b equal to 10 and 11 for at most 102416062159558612 and 247421917945465599. Degree nine cubic W was already covered. For quadratic W at degree nine, [nine.md](nine.md) uses a simultaneous resultant estimate to cover \(H_0=2\) for at most 151908021936378170. Above 191296206788654622 only \(H_0=0,1\) can survive. The quadratic part must be \(Q(X,Y)W^2\) with Q of Y degree four, five or six. Actual derivative weight must be six. General linear W at degree nine with \(g\ge2\) also remains unresolved.
* [received.md](received.md) gives an equation in the received value for any output row and a sufficient support test at every homogeneous layer. At degree 30 the bound 215571040318731593 applies if \(H_1\ge11\), \(H_2\ge12\), or both \(H_0=8,H_1\ge10\). The pinned v10 test for \(H_0\ge9\) still applies with one additional member. The unrestricted degree-30 fallback at 71.00 is 2336431410812685063954. Its negative slack is a limitation of the estimate, not evidence of a large list.

## Verification

Extract the archive and run from koala_v11 with Python 3.12 and a POSIX shell.

~~~sh
sh run.sh
python3 -B tables.py 7065 3849 8 4 2 1
~~~

The first command checks SHA256SUMS, audits exact arithmetic and text, replays the pinned v10 archive including all ancestral controls, recomputes the v11 checks and compares verification.txt and both tables byte for byte. The final marker is EXACT_DIFF_ZERO. The unchanged v10 SHA-256 is **2dab5c1ee0de40c80bd82b86a37cad9e3a192cfe510182e215670bd39da98e7e**. The second command looks up centibits, height, b, r, c, u.

The grid covers all 3649 heights at five agreements, compressing 1202 admissible cap tuples by identical price formulas. The centibits table covers 36 thresholds by integer power tests. Columns named all give unconditional bounds, using the fallback in unresolved degrees. Columns g1 and r3 require those actual support conditions. The b9_W2_top2 column requires top horizontal degree two. The b9_W2_outside_residual column assumes failure of at least one necessary condition listed in nine.md for the lower top degrees, or top degree at least two. Site-test columns require the pinned sweep threshold. Negative slack is retained. The scripts certify the finite calculations and test identities. The handwritten proofs and [Lean blueprint](lean.md) have not been checked in Lean.


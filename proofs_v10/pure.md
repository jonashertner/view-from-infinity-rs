# Linear W septics with g equal to one

Keep the notation and hypotheses of upper.md and polar.md. If \(g=\max(e+w)=1\) and R involves W, the same whole-list bound
\[
                     1+S_7+T_{7,4800}\le190189293299432743
\]
holds unless \(H_0\le1\) and the support is contained in
\[
      R=P(X,Y)W+(B(X,Y)+D(X,Y)Z)E+\sum_{i=0}^3 A_i(X,Y)Z^i,
\]
with \(\deg_Y(P,B,A_1)\le5+H_0\), \(\deg_Y D,\deg_Y A_2\le4\), \(\deg_Y A_3\le2\) and \(\deg_Y A_0\le7\). The exceptional family includes horizontal degree one. In this theorem the polar of a horizontal coefficient is always a Y Hasse derivative.

## Constant lengths

The case \(H=1\) already has the displayed form. Otherwise the mixed degree c is two. Use the two-polar comparison, the cap \(s=\min(s_x,7-H_0)\) and the constant-length boxes of polar.md. As before each capped limit exceeds \(4N\), so assume \(H_0\le2\). Start the same iteration excluding all triples with \(e+w>1\). On the remaining support H is at most three. When \(H_0=2\), all horizontal degree-two terms of Y degree five have been removed. This contradicts the definition of \(H_0\). For the other two values of \(H_0\), the possible horizontal terms are the displayed terms, together with ZW of Y degree at most four, and with Y degree at most three allowed in the coefficient of Z cubed at \(H_0=0\).

Delete the Y degree-four term in ZW by the first adaptive test below at \(H=3\). When \(H=2\) the constant-length bound 1274875 for that term is already within the limit 1278337. Resume the iteration. It removes all lower ZW terms. At \(H_0=0\) apply the second adaptive test to the Y degree-three term in the Z cubed coefficient. Its presence requires \(H=3\).

## Adaptive tests

Both tests have exact \(H=3,c=2\). They use the following parameters, with D the degree of the auxiliary equation, B and C the other box parameters, L the ordinary length and d the increase at the indicated capped orders. The price includes one possible exceptional polynomial whose affine polar vanishes identically.

| Horizontal term | D | B | C | L | d | Capped orders with longer length |
|---|---|---|---|---|---|---|
| ZW | 2000 | 553 | 390 | 1525 | 52 | 0, 1, 2, 3, 5 |
| Z cubed | 4800 | 1344 | 960 | 3667 | 128 | 0, 1, 2, 4, 5, 6 |

Use the tangent at order four for both lengths. With J' denoting cofactor rank put
\[
 \sigma=J'(L-4)-J'(L-5),\quad
 \delta=J'(L+d-4)-J'(L+d-5)-\sigma.
\]
Keep G and n from polar.md and use the indicator I of the sites lengthened in the table. Relative to the constant-length baseline at order four the net local rank cost is at most
\[
                 B_m(s)=(s-4)\sigma+I((s-4)\delta-G+mnd)
\]
with m the miss indicator. Indeed the cost uses the cofactor slope for the chosen length and subtracts the global contribution of that length increase at each hit. The increased lengths use only orders strictly below the cap, so the exceptional allowance remains \(336\sigma\).

Under the hypothesis that the tested term is present, let V be the lower order of its affine polar and U that of its top polar, of Y derivative orders three and four in the first test or two and three in the second. Write \(D_V,D_U\) for their degree bounds after evaluation. The exact finite tests in pure.py verify, on both miss values and all capped orders,
\[
                1000 B_m(s)\le\sigma\{a+p(V-1)+rU+l m\}
\]
using these constants.

| Test | a | p | r | l | \(D_V\) | \(D_U\) | Effective capped sum, floored | Limit |
|---|---|---|---|---|---|---|---|---|
| ZW | 0 | 1450 | 600 | 1450 | 269844 | 134924 | 1262024 | 1267794 |
| Z cubed | -1000 | 1380 | 2623 | 1409 | 269843 | 134923 | 1268857 | 1269798 |

The effective sum before flooring is \(4N+(aN+p(D_V-N)+rD_U+l(N-A_*))/1000\). Each strict integer comparison ensures this sum is below its limit. This comparison applies on every member except possibly the unique polynomial root of the affine polar, because the top polar is a nonzero polynomial in X alone. Take the minimum total hit length over the remaining nonzero separant list as in polar.md. Each test bounds the original list by itself, with no addition of costs from different tests.

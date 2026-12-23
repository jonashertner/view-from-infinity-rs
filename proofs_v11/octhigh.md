# Coupled polar tests at weight five

**Statement.** Suppose the primitive static equation has total jet degree eight, is linear in W and has \(g=\max(e+w)\ge2\). Use \(q=(z,e,w)\) for the horizontal exponents and put
\[
 h_q=z+e+w,\quad c_q=e+2w,\quad r_q=z+2e+3w,\qquad
 H=\max h_q,\quad c=\max c_q.
\]
Here \(H_0\) is the maximum horizontal degree among terms of total jet degree eight. Keep \(c\le6\), \(r_q\le12\) and the true weight cap \(8k\). As in v10 upper.md take \(N=262144\), \(k\le K=134920\) and \(A\ge A_*=178469\).

If the list is larger than
\[
 C=\left\lfloor56\left(\frac{N(1+12k)}A+6\right)^2\right\rfloor+
 \left\lfloor9600\left(\frac{N(1+14k)}A\right)^2\right\rfloor+12
 \le74215050524602546,
\]
then \(H_0\le2\) and every term has \(r_q\le4\) except possibly EW when \(H_0=2\). In particular \(g=2\). The remaining horizontal coefficients have the following Y degree ceilings. A blank means absence.

| Horizontal term | \(H_0\le1\) | \(H_0=2\) |
|---|---:|---:|
| constant | 8 | 8 |
| Z, E, W | 7 | 7 |
| Z squared, ZE, ZW, E squared | 5 | 6 |
| Z cubed, Z squared E | 4 | 3 |
| Z fourth | 2 | 2 |
| EW | | 6 |

The proof is an implication for the same R and the same list at every stage. A separate estimate for a surviving support, for instance the EW argument in octlow.md, combines with this one by maximum.

## Initial reductions

Write \(F_q=[Z^zE^eW^w]R\). For a site x let \(s_x\) be the order in t after the shift
\[
 X=x+t,\quad Y=w_x+tZ-t^2E+t^3W+t^4\eta.
\]
Cap at \(s=\min(s_x,8-H_0)\). As in v10 upper.md, \(\sum_x(s_x-s)\le384\). Indeed, in total horizontal degree eight at the cap order with eta zero one sees the horizontal top part in jet degree eight times \(Z^{8-H_0}\) after removing its Y power. A chosen nonzero coefficient has X degree at most twelve. At its roots the crude order bound is 32 by primitivity and the highest nonvanishing Y power after specializing X.

Use the mixed box and cofactor argument of pinned v9 mixed.md and sweep.md. Take a box \((D,B,F)\) and its cofactor \((D-8,B-H,F-c)\). Denote the two local rank functions by \(J,J'\), the monomial counts by \(n_0,n_1\), and the degree sums by \(d_0,d_1\). Put \(n=n_0-n_1\), \(d=d_0-d_1-8n_1\). Our two choices of \((D,B,F,L_0)\) are
\[
 (800,221,156,610),\qquad (1200,331,234,915).
\]
For constant length the sufficient upper bound for the capped sum is
\[
 5N+\left\lfloor\frac{nA_*L_0-Kd-N(J(L_0)-J'(L_0-5))-1}
 {J'(L_0-5)-J'(L_0-6)}\right\rfloor-384.
\]
This is the convex cofactor tangent at order five. In octhigh.py, hist groups the mixed rank exponents by value, storing sums of \(1,t,t^2\) for horizontal index t to use sweep.stats. Direct mixed.data checks are included.

When \(H_0\ge4\), the first box covers \(4N\) for all compatible H and c. When \(H_0=3\) we have \(H\le7\). The same box covers \(5N\) except possibly at \((H,c)=(7,6)\), where the second box gives 1319627, exceeding \(5N=1310720\).

Assume the displayed list price fails. Start with all \(w\le1, h_q\le7, c_q\le6,r_q\le12\) and ceilings \(d_q=8-h_q-\mathbf1_{h_q>H_0}\). At each round take upper bounds on H and c from the current support, and take the minimum capped limit over the compatible profiles \(2\le H,2\le c\le H+1\). Use the second box when both upper bounds are at most five and three respectively, the first otherwise.

Apply the two-polar test of v10 polar.md at degree eight. Specifically, if a proposed top coefficient of \(F_q\) were present then each Y Hasse derivative of order \(i\le d_q\) would be nonzero, since \(p=2130706433>8\). Evaluating at a list member costs degree \((8-h_q-i)K+r_q\). Any two chosen tests are simultaneously nonzero on some member by the root bound over the rational function field. Use the local shift rows of v10 upper.md at orders through \(8-H_0\) and polar.dual, with the new degree costs. Whenever the resulting capped sum bound meets the limit, discard the proposed top coefficient. After nine rounds the common enlarged support for the first two cases is the first column above with EW of Y degree at most five added. For the third case use the second column. In both columns also include
\[
  (ZE^2,Z^2W,Z^3E,Z^5)\quad\text{with ceilings}\quad(3,3,2,0).
\]
Here the last term is absent for \(H_0=2\). Use the common enlarged support for \(H_0\le1\) and check all capped orders through eight in that case.

## Simultaneous polars

The key step is to test several linear combinations together. For an integer l and a vector V over the prime field on weight-five horizontal triples, supported where \(h_q\le l\), put
\[
 Q_{l,V}=\sum_q V_q\partial_Y^{[l-h_q]}F_q.
\]
The Y degree is at most \(8-l\), and after evaluating at any code polynomial the X degree is at most \((8-l)K+5\). For a tuple of probes indexed by i either some probe vanishes as a polynomial in X,Y, giving a new identity to use at every site, or at most \(\sum_i(8-l_i)\le12\) members have any zero evaluation. Handle the latter case by the following single rank test on the complement.

To obtain miss and hit orders \(m_i(s),h_i(s)\), use variables \(v_{a,j,q}=[t^a y^j]F_q(x+t,w_x+y)\) up to \(a<T\), where T is the largest capped order under consideration. Set unavailable columns to zero. In addition to the physical shift rows below s, include all coefficient rows of identities from earlier steps. For a probe these coefficient rows are
\[
 [t^a y^j]Q_{l,V}(x+t,w_x+y)
 =\sum_q V_q\binom{j+l-h_q}{l-h_q}v_{a,j+l-h_q,q}.
\]
This is just the translated Hasse derivative. For a probe being tested take the minimum of s and the values \(a+\epsilon j\) over rows outside the resulting span, with \(\epsilon=0\) for misses and 1 for hits. The bounds follow since all rows in the span annihilate the actual variables, and \(f(x+t)-w_x\) is divisible by t on hits. This calculation requires only prime-field elimination. In particular a polynomial identity is valid for all centers, including sites missed by the chosen member.

For positive integers \(a_i\), set
\[
 v_s=\sum_i a_i m_i(s),\quad g_s=\sum_i a_i h_i(s),\quad
 U=\sum_i a_i((8-l_i)K+5),\quad L_s=L+v_s-g_s .
\]
Every remaining member satisfies
\[
 \sum_{\rm hits}L_s\ge LA_*-U+\sum_{\rm sites}v_s .
\]
Indeed the summed orders of the nonzero evaluated probes weighted by \(a_i\) are at most U, while each hit adds \(g_s-v_s\) to the guaranteed site order. The lengths are positive and at most L. With \(\sigma=J'(L)-J'(L-1)\) the verifier checks
\[
 n(LA_*-U)-Kd-384\sigma >
 N\left(J(L_s)-J'(L_s-s)-n v_s\right)
\]
at every s and for every compatible profile. The true-order correction is at most \(384\sigma\) by convexity. Averaging the strict inequalities over sites and restoring \(n\sum v_s\) gives strict rank separation. As in v10 higher.md the two ordinary whole-list prices on the remaining list are the zero separant and proper intersection counts in C. Adding at most twelve excluded members contradicts the assumed list size.

## Checking the finite certificate

Thus at least one probe is identically zero at each step. In TREE0 and TREE2 the last entry is the root. An entry gives a reference L and a tuple of probes, each encoded by l, the nonzero entries of V (triple digits in Z,E,W order), a reference weight and a child index. For example the first identity forced in both trees is
\[
 \partial_Y^{[3]}F_{120}+2\partial_Y^{[2]}F_{310}=0.
\]
A child adds its indicated identity. Multiple zero probes require only one child, and the verifier checks every child separately. There is no addition of prices along paths or across children.

At each node the upper bounds on H,c are recomputed using even just the identity rows, before any site equations. The same rows at a leaf (index -1) must annihilate every forbidden horizontal coefficient, proving the claimed support over the polynomial ring. Indeed, in the identity rows at order zero one may take the Y center to be zero and the X center to be an indeterminate. Then the annihilated entries are polynomial coefficients over the rational function field. The code checks each visit even if a child index is shared. For each profile it tests the reference weights or their positive rounded rescaling by the ratio of cofactor slope divided by n to the corresponding value at the two upper bounds. The same factor may scale \(L-L_0\), and a finite offset list is tried. Only the direct strict inequalities for the final integer choices are used.

| T | Entries | Order comparisons | Least strict margin | Largest root debit |
|---:|---:|---:|---:|---:|
| 8 | 74 | 10431 | 87252525501 | 12 |
| 6 | 6 | 294 | 158474986647 | 7 |

For Lean the new ingredients are linear Hasse combinations at equal weight, row membership with previously proved identities, the summed order inequality for one common sublist, and induction on the decreasing child indices.

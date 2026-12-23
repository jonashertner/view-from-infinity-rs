# Octics quadratic or cubic in W

Under the assumptions of upper.md, change the total jet degree to eight. Write
\[
 C_D=\left\lfloor56\left(\frac{N(1+12k)}A+6\right)^2\right\rfloor+
 \left\lfloor8D\left(\frac{N(1+14k)}A\right)^2\right\rfloor .
\]
For W degree three the whole list has size at most \(C_{800}\le49582269960625875\). For W degree two the bound is \(C_{1204}+4\le74461378330242305\). These are separate bounds for the two cases.

## First reductions

Apply upper.md Sections 1 and 2 at degree eight. In detail, keep the box \((800,221,156)\), use the cofactor box \((792,221-H,156-c)\), and use the integer tangent at order five. Thus use \(J'(605)-J'(604)\) for the slope of the cofactor rank, measure the gap at the local cost \(J(610)-J'(605)\), subtract \(8n'\) in the degree difference, and replace \(4N\) by \(5N\) in (U1). Cap at \(s=\min(s_x,8-H_0)\) with surcharge \(12\cdot32=384\). The minimum capped limit is 1298256, covering \(H_0\ge4\).

Assume an oversized list. Start with \(h_q\le7\), \(d=8-h_q-\mathbf1_{h_q>H_0}\), and the same horizontal restrictions on u,c,r as in upper.md. Apply (U2) with degree bound \((8-h_q-j)K+r_q\), using the same slopes with numerator and denominator at most seven. In higher.py, walk verifies all removals. The table gives the number of rounds with removals, the least surplus of a removal, and the outcome.

| \(H_0\) | u | Rounds | Surplus | Outcome |
|---:|---:|---:|---:|---|
|0|3|7|3455|no cubic term|
|1|3|7|3455|no cubic term|
|2|3|7|3455|no cubic term|
|3|3|7|3766|no cubic term|
|0|2|9|3455|support I|
|1|2|9|3455|support I|
|2|2|9|3455|support II|
|3|2|10|3766|no quadratic term|

This finishes degree three in W. In the other case each printed support is an upper bound, with \(2\le H\le5\) in I and \(2\le H\le4\) in II. Both have \(c=4\) exactly. All quadratic W terms are \(F(X,Y)W^2\). Let \(B=[ZEW]R,\ C=[Z^3W]R\), taking horizontal coefficients with the other horizontal exponents zero. Then
\[
 \deg_Y(F,B,C)\le(5,3,2)\text{ in I},\qquad
 \deg_Y(F,B,C)\le(6,3,2)\text{ in II}.
\]

## One polarization followed by the leading coefficient

Form
\[
 G=\partial_Y^{[3]}F+\partial_Y^{[2]}B+\partial_Y^{[1]}C .
\]
Every summand removes total jet degree five and derivative weight six, so \(G(X,f)\) has degree at most \(3K+6\), with \(\deg_Y G\le3\). Either use a nonzero G, or if G is the zero polynomial use F. In the latter case \(\deg_Y F\le4\), since the Y degrees above one in G can come only from the first summand and the relevant binomial coefficients are units. Also \(F(X,f)\) has degree at most \(6K+6\). It is essential that F itself is nonzero as the W degree is exactly two.

For the tested polynomial Q, at each site use a lower bound m on \(\operatorname{ord}_x Q(X,f)\) and a stronger lower bound h for a hit. Put \(v_+=\max(v,0)\).

| Q | s range | m | h |
|---|---|---|---|
| G in I | \(0\le s\le8-H_0\) | \((s-5)_+\) | \((s-3)_+-\mathbf1_{s\ge7}\) |
| G in II | \(0\le s\le6\) | 0 | \((s-3)_+\) |
| F when \(G=0\) | \(0\le s\le8-H_0\) | \(\mathbf1_{s\ge4}+(s-6)_+\) | \(s-\mathbf1_{s\ge4}-\mathbf1_{s=8}\) |

Here is a finite row certificate of these local claims. As in upper.md Section 2, introduce variables \(v_{a,i,q}\) for the coefficient at \(t^a y^i\) of \(F_q(x+t,w+y)\), with forbidden columns zero. For any a,i put
\[
 D_{a,i}=\sum_{(q,j)\in\{((0,0,2),3),((1,1,1),2),((3,0,1),1)\}}
   \binom{j+i}j v_{a,j+i,q}.
\]
This is exactly the coefficient of \(t^a y^i\) of \(G(x+t,w+y)\). For each s form the physical shift rows of upper.md below order s. For the F test only, lower the Y degree of F to four and append \(D_{a,i}=0\) for \(a<s\) and all i. For every \(0\le i\le\deg_Y Q\) and \(0\le a<\max(m,h-i)\), check row membership of \(D_{a,i}\) for Q equal to G, or \(v_{a,i,(0,0,2)}\) for Q equal to F. All memberships reduce to zero by the prime-field pivot algorithm in polar_check. This proves both claims, since \(f(x+t)-w\) has order at least one on hits. For example the additional row at \(a=0,i=1\) links the fourth Y coefficient of F to the third of B and second of C, both zero at order at least four. This is why even a miss then contributes to the bound for F.

## Turning the two order bounds into a list count

Use Q equal to G whenever \(G\ne0\). Otherwise use F. Remove at most four list members for which \(Q(X,f)\) is identically zero, by the root bound over \(L(X)\). Use
\[
 (d_0,j_0)=(3K+6,2)\ \text{for G},\qquad
 (d_0,j_0)=(6K+6,3)\ \text{for F}.
\]
The site length at capped order s is
\[
 \ell_s=903+\delta(j_0-h+m),\qquad \delta=29-2H.
\]
Every remaining member has
\[
 \sum_{\rm hits}(h-m)\le d_0-\sum_{\rm sites}m,\qquad
 \sum_{\rm hits}\ell_s\ge M_0+\delta\sum_{\rm sites}m,\quad
 M_0=903A_*-\delta(d_0-j_0A_*).
\]
These use the univariate root bound and \(903+\delta j_0>0\).

In mixed.md notation use boxes \((1204,319,223)\) and \((1196,319-H,219)\). Write n for the difference in counts and d for the difference in degree sums minus eight times the cofactor count. Denote their ranks by \(J,J'\). Set \(l_{\max}=903+\delta j_0\) and \(\sigma=J'(l_{\max})-J'(l_{\max}-1)\). The local cost at true order \(s_x\) is bounded by
\[
   J(\ell_s)-J'(\ell_s-s)+(s_x-s)\sigma
\]
by convexity. The routine adaptive checks \(n,d,\sigma,M_0>0\), \(0<\ell_s\le l_{\max}\), and the strict comparisons
\[
 nM_0-Kd-384\sigma>
 N\left(J(\ell_s)-J'(\ell_s-s)-n\delta m\right)
\]
for every H in the indicated ranges and every capped s. For G the test at s three covers lower orders by monotonicity at fixed length. The least margin is 927700715546. Averaging the comparisons over sites and restoring \(n\delta\sum m\) on both sides gives strict rank separation for the remaining list. Thus the ordinary zero separant and proper intersection prices sum to \(C_{1204}\) there. Only the one chosen Q is charged, giving at most four more. This contradicts the assumed oversized list and completes the proof.

For Lean the extra steps beyond upper.md are row membership for the three-term sum, degree comparison in the identity \(G=0\), and a finite table of the variable length inequalities. They require no simultaneous choice of hit supports.

## An extra case at degree nine

The same first reductions also finish every equation of total jet degree nine with \(u=3\). The price is
\[
 \left\lfloor72\left(\frac{N(1+14k)}A+7\right)^2\right\rfloor+
 \left\lfloor7200\left(\frac{N(1+16k)}A\right)^2\right\rfloor
 \le72944443047918175.
\]
Here \(c=6\) necessarily and \(3\le H\le9\). Keep length 610 and tangent five, subtract nine times the cofactor count in the degree difference, and take cofactor box \((791,221-H,150)\). Cap at \(9-H_0\) with surcharge 432. The seven capped limits in increasing H order are
\[
 1549005,\ 1536987,\ 1525017,\ 1513088,\ 1501197,\ 1489339,\ 1477508.
\]
Thus \(H_0\ge4\) suffices immediately. Otherwise start with \(h_q\le8\) and \(d=9-h_q-\mathbf1_{h_q>H_0}\), taking the same upper and derivative weight restrictions. Apply (U2) with degree bound \((9-h_q-j)K+r_q\). At each step take the least of the limits up to the current upper bound on H. For \(H_0=0,1,2,3\), respectively, cubic_nine removes all third powers of W in \(12,12,11,13\) rounds, with least surpluses \(22463,36634,31546,17\). There is no second stage or additional charge.

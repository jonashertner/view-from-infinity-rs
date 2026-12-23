# Two polar derivatives and adaptive lengths for septics

Use Theorem U in upper.md for notation. For W degree one and \(g=\max(e+w)\ge2\) the list has size at most
\[
                1+S_7+T_{7,4800}\le190189293299432743
\]
unless all of the following hold. Here \(w\) in the maximum denotes a W exponent.

* \(H=4, c=2, H_0\le1\), hence \(g=2\).
* The possible horizontal coefficients and their maximum Y degrees are

| Monomial | 1 | W | E | Z | E squared | ZW | ZE | Z squared | Z squared E | Z cubed | Z fourth |
|---|---|---|---|---|---|---|---|---|---|---|---|
| Maximum | 7 | \(5+H_0\) | \(5+H_0\) | \(5+H_0\) | 3 | 4 | 4 | 4 | 1 | \(3-H_0\) | 1 |

* Both the E squared and Z fourth coefficients are nonzero and
\[
                 [Y^3E^2]R=-2[YZ^4]R .
\]
The two sides can both be zero.

## Constant lengths

Use the mixed rank comparison and capped order \(s\) from upper.md. For the ordinary price use its (U1) with \((D,B,F,L)=(2000,553,390,1525)\) if \(H,c\le4\), and its original box otherwise. The cofactor box is \((D-7,B-H,F-c)\). All \(2\le H\le7, 2\le c\le\min(H+1,6)\) are checked. Every capped limit exceeds \(4N\), eliminating \(H_0\ge3\). In all remaining tests a support with maximum horizontal and mixed degrees uses the minimum limit over profiles bounded by those two maxima. The capped limits for \((H,c)=(2,2),(3,2),(4,2)\) are 1278337, 1267794, 1257278 respectively.

Use exactly the local coefficient elimination and initial support from upper.md with W exponent at most one. For horizontal triple q with present Y ceiling d, let \(v_i(s,m)\) be the lower order of the i-th Y Hasse derivative evaluated at a list member as in upper.md, with miss indicator m. Put \(D_i=(7-h_q-i)K+r_q\). If the degree d coefficient is nonzero, choose one member on which the i-th and j-th derivatives are both nonzero polynomials. This is possible since at most fourteen polynomial roots are excluded over the rational function field. For each positive integer l and nonnegative integers a,b form
\[
 x_m=\max_s\{ls-av_i(s,m)-bv_j(s,m)\}.
\]
Since \(x_1\ge x_0\), this bounds the sum of s by
\[
 \left\lfloor\frac{x_0 A_*+x_1(N-A_*)+aD_i+bD_j}{l}\right\rfloor .
\]
The verifier takes \(l\le4,1\le a\le10,0\le b\le10, j\le i\le d\), with b zero at equal indices. A candidate pair can be skipped if its degree cost alone exceeds the current bound, since both maxima include zero at zero order. Under the supposition of an oversized list remove all top coefficients with a sufficient bound and repeat.

For each remaining \(H_0\) this stops at \(H\le4,c\le2\) with only \(Z^4\) possible in horizontal degree four. At \(H_0=2\) use the first adaptive test below on the entire residual support. Otherwise the support has the displayed bounds. If the actual H is smaller than four delete the Z fourth entry and repeat. This stops with \([E^2]R\) at most affine in Y, necessarily nonzero by g. Use the second adaptive test below.

## Adaptive comparison

Let n be the difference of box counts, J and J' the local ranks of source and cofactor, and \(\sigma=J'(L-4)-J'(L-5)\). Increase the length by d at sites with capped \(s\le4\). Use the following parameters.

| H | c | D | B | F | L | d |
|---|---|---|---|---|---|---|
| 2 | 2 | 2000 | 553 | 390 | 1525 | 61 |
| 3 | 2 | 4800 | 1344 | 960 | 3667 | 128 |
| 4 | 2 | 2000 | 553 | 390 | 1525 | 46 |

At H three use the exact enlarged limit printed in polar.py. Put
\[
 G=nd-\{J(L+d)-J'(L+d-4)-J(L)+J'(L-4)\}.
\]
The exact checks give \(100G\ge46\sigma,100nd\le146\sigma\). At a lengthened site the cofactor slope at four has only increased. Thus for \(s\le4\) its local rank price increases by at most \(nd-G\), comparing the two tangents at four. To justify the exceptional-site allowance with this comparison, the lengthened sites have actual order equal to capped order because \(7-H_0\ge5\).

For each candidate use its own hits to pay the additional global rank \(nd(1-m)\) per such site. The following inequality is verified pointwise for the polar v specified below:
\[
 100(s-4)+\mathbf1_{s\le4}(146m-46)
             \le146(v+m-j)-46.
\]
For polar degree bound D' it therefore suffices to compare the integer
\[
 4N+\left\lfloor\frac{146(D'+N-A_*-jN)-46N}{100}\right\rfloor
\]
to the capped limit. The rank comparison uses this displayed quantity **without the floor**. The code checks that the floored number is strictly smaller than the limit. Discard any candidate where the selected polar vanishes identically. In either test the polar has Y degree at most one and is nonzero, so this costs at most one. For the remaining nonzero separant list use the minimum sum of lengths over its actual hit sets in (1) of v8 flags.md. The summed pointwise inequalities give the strict comparison even on the minimizing member. Empty sublists cost zero.

1. At \(H_0=2\), one horizontal quadratic has Y degree five. Take its fourth Y Hasse derivative, \(j=0\) in the inequality and \(D'\le K+4\). The capped number is at most 1247144 after flooring. For H three here use the enlarged box too.
2. At \(H_0\le1, H\le3\), take the E squared coefficient itself, \(j=2, D'=5K+4\). The capped number after flooring is 1269616.

## The residual cubic coefficient

Assume \(H_0\le1, H=4\) and a list exceeding the stated allowance. Write \(a=[YZ^4]R, b=[Z^4]R|_{Y=0}, c_3=[Y^3 E^2]R\) and \(U_i=\#\{s\ge i\}\). The local row tests give
\[
  \operatorname{ord}_x a\ge\mathbf1_{s\ge2}+(s-5)_+,\qquad
  \operatorname{ord}_x(b+w_xa)\ge\mathbf1_{s\ge1}+\mathbf1_{s\ge5}+\mathbf1_{s\ge7}.
\]
If a is nonzero, then \(U_2+U_6+U_7\le 2K+4\). Otherwise b is nonzero since \(H=4\), giving \(U_1+U_6+U_7\le3K+4\). In both cases
\[
        U_4+U_5\ge\sum s-2N-3K-4>2K+4
\]
because a capped sum at most 1257200 has already been paid. Now \(c_3+2a\) vanishes at order-four sites by the local table. At every site with \(s\ge5\), the shifted sum of coefficients
\[
 [t^4 Z^3 E^2]B+3[t^3 Z^4 E]B+5[t^2 Z^5]B=c_3'(x)+2a'(x)
\]
vanishes as well. The verifier checks this on each translated basis monomial of the indicated support. The polynomial has degree at most \(2K+4\), so these multiplicities force the claimed identity. This argument allows a to vanish identically.

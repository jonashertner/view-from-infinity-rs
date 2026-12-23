# Simultaneous factor profiles for linear W decics

## Result and accounting

Take the oversized-list reduction of v13 lin13.md, group13.md and
gcd13.md. In particular assume the EW coefficient F has Y degree d,
the derivative charge is five, and the top horizontal degree is at most
two. Let s be the physical order capped at ten minus this top degree
and let S be its sum over the N sites. We use the two v14 tune14.md
rows as alternative whole-list criteria, with maximum price
40251872497357639. The v13 support and preliminary reductions keep
their own whole-list prices. All these alternatives are combined by
maximum, never charged together. No substitution of a factor of F for R
is made.

The following are sufficient final heights, with columns in order of
decreasing agreement. The S column bounds the surviving first-nonzero
polar tests at maximum k and minimum A.

| Pattern of F | S | 178808 | 178779 | 178759 | 178740 | 178469 |
|---|---|---|---|---|---|---|
| 5 simple | 1870059 | 3849 | 3849 | 3849 | 3849 | 3849 |
| 6 simple | 1876433 | 3849 | 3849 | 3849 | 3849 | 3849 |
| 7 simple | 1927366 | 3023 | 2987 | 2962 | 2938 | 2598 |
| 3 simple and one double | 1877264 | 3849 | 3849 | 3849 | 3849 | 3849 |

Degrees in each pattern are counted over an algebraic closure of the
rational function field. The estimates work even when a squarefree
group is reducible.

## Preliminary equations

Keep v13 notation F, B, G, C, D for the coefficients of EW, ZE squared
(i.e. Z times E squared), Z squared times W, Z cubed times E, and Z to
the fifth power. Brackets on these coefficients denote Hasse
derivatives in Y. Use P8, the identity B[5]+2C[4]=0, and the support
residual(1) for top degrees zero and one or residual(2) for top degree
two. The G degree is at most five by gcd13.md, using its squarefree
test when d is seven. For d five also impose G[5]-C[4]=0 by the same
reference.

On the three squarefree patterns put V=D[2]. This scalar is absent
on top face two. On the other two faces, if V is nonzero, its degree
is at most 3k+5. Write v for the lower bound on its order from physical
row reduction. Let u be the determinant lower bound for the order of
the nonzero resultant of F with its Y derivative. Let f_d denote the
lower order on the leading coefficient of F. The verifier checks the
following pointwise inequalities before imposing V=0.

* For d five, 8s is at most 20+7v+u.
* For d six, 8s is at most 22+5v+u.
* For d seven, s is at most 5+v+f_d.

The sum of u is at most
\(d(d-1)k+(2d-1)((8-d)k+5)\) by the Sylvester index sum.
The sum of f_d is at most \((8-d)k+5\).
These bounds suffice for tune14 at the worst endpoint, hence V=0
on an oversized list. For the repeated pattern omit this step.

Now take the first nonzero polar Q in the corresponding v13 gcd13.md
chain, skipping the initial identity already imposed for d five. On
the repeated pattern only, interchange Q3 and Q4 to test Q3 first. Include
all preceding equations. At least one such Q exists, since otherwise
uncentered elimination forces degree below d, checked by shifted.
Write e for its exact Y degree and l for horizontal degree plus Hasse
index. The weight of Q with weights (1,k) on (X,Y) is at most
\((10-l)k+5\). The routine cols computes lower order vectors f,g at
each capped s for the coefficients of F,Q in y=Y-w at a site. As in
lin13.md these are obtained by reducing coefficient probes against the
physical shift equations modulo T to power s, with T=X-x, including
all translated polar identities. The longer table uses the face one
support through order ten. The verifier checks domination on face two
through eight. Truncate g at e.

## A shared slope excludes two initial terms

On the six-simple pattern the last step is Q=F[1]+B+G. If e=5
and s=8 the row bounds are
\[
 f=(6,5,4,3,2,2,1),\qquad g=(5,4,3,2,2,1).
\]
Write A and B' for the coefficients of \(T^2y^4,Ty^6\) in F,
respectively. Direct probe reduction gives the coefficients of
\(T^2y^3,Ty^5\) in Q as A and \(5B'/2\). These are the only
possible minimum terms for F and Q at weights (1,1/2), at respective
weights 4 and 7/2. If a common root in y has valuation 1/2, divide
by the corresponding power of a square root of T and reduce at the
valuation. For its nonzero scaled residue z we obtain
\[
 A+B'z^2=A+(5/2)B'z^2=0.
\]
Since p exceeds five, both A and B' vanish. Increase the four stated
coefficient lower bounds by one. This test is used only on profiles
that actually require a common root at this slope.

## Divide the common part before taking the resultant

Factor F over the rational function field, with integral primitive
squarefree groups \(P_i\), grouped by multiplicity \(r_i\) in F
and by \(z_i\), the lesser of that multiplicity and the multiplicity
in Q. The routine split enumerates all partitions by z within each
group of the input pattern. Let \(n_i=\deg_Y P_i\) and
\(E_i=\mathrm{wt}_{1,k} P_i-n_i k\ge0\). Put
\[
 H=\prod P_i^{z_i},\quad J=\prod P_i^{r_i-z_i},\quad
 F=C_* HJ,\quad Q=H U.
\]
Gauss's lemma gives integral U. In particular J,U are relatively
prime, even with repeated factors in F. Write
\(a=\deg_Y H, m=d-a, t=e-a\).
In the tested chains e is at most d. U may be scalar. When both J
and U are scalars we use J=1 and the empty resultant 1.

At a site clip each valuation of a root of a primitive group in the
centered variable y to [0,1], writing q for the result, with a zero
root given value one. The possible multisets are covered by
roots14.profiles. Indeed a slope of reduced denominator v strictly
between zero and one has multiplicity divisible by v. To see this,
the minimum valuation of the coefficients plus index times a variable
weight is additive under products by multiplication of initial forms.
Over a splitting valued field it is the leading coefficient order plus
the sum of the minima of the weight and the untruncated root orders.
At a slope change two integer coefficient orders tie, so the jump in
index is a multiple of v. At weight zero the primitive minimum is zero,
hence for weights \(0\le z\le1\) the minimum for a primitive group is
exactly \(W_i(z)=\sum_q\min(z,q)\). This also accounts for roots
going to infinity.

Test all rational z in [0,1] with denominator at most eight, using
840 as the scale. Put \(L(v,z)=\min_j(v_j+jz)\). The following
local columns are simultaneous lower bounds. Round fractional order
bounds upwards after each indicated maximum or total.

1. Constant one.
2. Order of \(C_*\), bounded below by the maximum of
   \(L(f,z)-\sum r_i W_i(z)\).
3. Content order of U, bounded below by the minimum of the integers
   \(u_j=\lceil\max_z (L(g,z)-\sum z_i W_i(z)-jz)\rceil\),
   for \(0\le j\le t\). These bound the individual coefficient
   orders by additivity for Q=HU.
4. Order of Res(J,U), bounded below by the ceiling of the sum of
   \(L(u,q)\) over roots of J with multiplicity.
5. For each group, the order of its derivative resultant, bounded
   below by the ceiling of the sum of pairwise minima over ordered
   distinct roots.
6. For each pair of groups the corresponding cross resultant, with
   the ceiling of the sum of pairwise minima over their Cartesian product.
7. For each group the indicator that all its clipped valuations are
   positive.

For column four a negative root order loses at most t times its
absolute value relative to evaluation at weight zero. The leading
coefficient of primitive J in the resultant compensates exactly this
allowance. For columns five and six the order of a difference is at
least the minimum of the clipped orders plus both negative parts
(each taken nonpositive). The leading coefficients again compensate
these losses. In column five the exponent of the leading coefficient
is \(2n_i-1\), at least \(2(n_i-1)\). Squarefreeness and the degree
bound below p guarantee nonzero derivative resultants.

Global budgets for the columns, in the same order, are
\[
\begin{aligned}
 &N,\\
 &(8-d)k+5-\sum r_i E_i,\\
 &(10-l-e)k+5-\sum z_i E_i,\\
 &m((10-l-a)k+5-\sum z_i E_i)+t\sum(r_i-z_i)E_i,\\
 &n_i(n_i-1)k+(2n_i-1)E_i,\\
 &n_i n_j k+n_j E_i+n_i E_j,\\
 &k+N-A+E_i.
\end{aligned}
\]
The first six follow from additive weight, the content degree and
the Sylvester index sum. For the last, when all root orders are
positive the specialization is a unit times \((Y-w)^{n_i}\).
Thus the mean root is defined and equals the received value. Pick
one list member unequal to all these rational means, possible on
an oversized list since there are at most seven groups. At each
such hit the cleared difference of this member and the mean vanishes.
Its degree is at most \(k+E_i\), and the member misses at most N-A
sites. There is no common-hit assumption or extra list charge.

## Coincidence of the two means

On the repeated pattern the second polar Q4 is tested after Q3 has
vanished. In the case e=3 with triples (3,1,0) and (1,2,2), use one
further split. If the mean of the cubic group is identically the
root of the line, full alignment of the cubic implies alignment of
the line. Indeed the cubic leading coefficient is a unit at every
such site. Its rational mean is regular there, so the equal root of
the primitive line is regular and has the same value. Delete local
states violating this implication. Otherwise simultaneous alignment
costs a zero of the nonzero numerator of the difference of the means.
Its degree is at most \(k+E_1+E_2\), by the bounds on leading and
penultimate coefficients. Add a column for that indicator with this
budget. The two alternative rows in expanded give 1875270 and
1873473, respectively, at the worst endpoint. No common hit is needed
to compare the means.

## Verification

Each key of CERT specifies pattern, chain position, e and the tuple
of triples \((n_i,r_i,z_i)\). The code checks exhaustiveness, a positive
denominator and nonnegative integer multipliers. Their dot product
with every local row dominates s times the denominator. For each
excess variable the dot product with its global budget coefficient
is nonpositive. Summing and discarding those terms gives an integer
upper bound on S by flooring after division by the denominator.
Maximize over possible first nonzero polars and all their keys.
The resulting bound is nondecreasing in k and nonincreasing in
agreement. The tune14 cutoff has opposite monotonicity in both.
This proves the table by integer bisection. All row operations
are over the given prime field, hence the relations remain valid
over its extensions.

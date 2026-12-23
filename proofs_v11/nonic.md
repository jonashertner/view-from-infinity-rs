# Several successive polars, with a paired test

Use the hypotheses of v10 upper.md with characteristic 2130706433,
\(N=262144,\ k\le K=134920,\ A_{actual}\ge A_*=178469\).
Write b for exact total jet degree and u for exact W degree. Assume
upper and derivative weights at most 6 and 12 respectively and
true weight at most bk. These bounds apply to the whole list.

| b | u | Bound | Scope |
|---:|---:|---:|---|
|10|3|102416062159558612|All|
|11|3|247421917945465599|All|
|9|2|87274191871326611|Unless all residual conditions below hold|

At b=9 write \(H_0\) for the largest horizontal degree on the degree-nine
face. The possibilities for a larger list are

* \(H_0=0,1\), horizontal degree at most six and quadratic W part
  \((F+ZG)W^2\) with Y degrees at most 6,5 respectively.
  The only possible degree-six horizontal monomial is \(Z^6\), with coefficient in X alone.
* \(H_0=2\), horizontal degree at most five and quadratic W part
  \(F W^2\) with Y degree at most seven.

In both cases the upper weight is exactly four. The full remaining support
bounds are the three `Nonic support` rows in the replay, with each triple
in Z,E,W order followed by the maximum Y degree. Every polar in
`PROGRAM[9,H0]` must vanish identically as a polynomial in X,Y.
We do not infer a bound for solutions satisfying all these necessary conditions.

## Reduction and costs

Argue by contradiction from a list exceeding the stated bound.
Use the following mixed boxes (total, horizontal, upper, nominal length).

    BOX  800   221   156   610
    MID 1400   387   273  1068
    BIG 2950   793   560  2242

Only b=11 needs BIG. For a box \((D,B,C,L)\) and actual horizontal
and upper degrees H,c, take the cofactor box \((D-b,B-H,C-c)\).
Write \(n=n_0-n_1,\ d=d_0-d_1-bn_1\), using the two counts and sums
of total degrees, and J and J' for the respective local ranks as functions
of length. At site x of true physical order \(s_x\), cap at
\(s=\min(s_x,b-H_0)\). As in v10 upper.md the total excess is at most
\(12\cdot4b\).

Use the mixed rank formula (M) and global injection of v9 mixed.md.
The sufficient separation test at arbitrary lengths \(\ell_x\) is
\[
 n M-Kd>\sum_x \big(J(\ell_x)-J'(\ell_x-s_x)\big)
\]
if every retained member has sum of lengths on hits at least M.
Indeed the local cofactor argument applies independently at each site,
while the global degree budget uses only M.
This gives a proper intersection on the nonzero separant part.
The cost is `prices.zero(b,K,A)` plus
\[
 \left\lfloor{(b+12)(D+B+C)N^2(4+(2b+17)K)^2\over24 A_*^2}\right\rfloor
\]
plus at most \(2b\) deleted members. Here the weighted proper intersection
bound uses parameter one, and horizontal plus upper
degree bounds the derivative weight on the mixed box. Take the maximum
across the allowed boxes. Each successful implication alone bounds the
original list.

At fixed length L, take \(t=\lfloor 7b/10\rfloor\),
\(\sigma=J'(L-t)-J'(L-t-1)\). The sufficient capped order limit is
\[
 Nt+\left\lfloor{nLA_*-Kd-N(J(L)-J'(L-t))-1\over\sigma}\right\rfloor-48b.
\]
This uses convexity of J'. Take the minimum over all profiles
\(u\le H\le H_{max}, 2u\le c\le\min(2H,c_{max})\), maximizing over
the permitted boxes first. In `raw` use BOX only, then use BOX and MID.
Start with every allowed horizontal triple q of degree h and Y degree
up to \(b-h-\mathbf1_{h>H_0}\). Remove leading coefficients as in
v10 upper.md (U2), recomputing after each simultaneous round.
Terminate if the cap alone fits the limit or no W degree u term remains.
The surviving cubic cases all have \(H_0\le3\) and the only possible
W degree three term is \(F(X,Y)W^3\), so F is nonzero.

## Polar certificates

Each record is a polar Q, multiplier and base length. For
\(q=(z,e,v),\ F_q=[Z^zE^eW^v]R\) define
\[
 Q=\sum_{q,j}\alpha_{qj}\partial_Y^{[j]}F_q.
\]
Within one polar, \(n_Q=z+e+v+j\) and \(r_Q=z+2e+3v\) are constant.
Consequently \(Q(X,f)\) has degree at most \(D_Q=(b-n_Q)K+r_Q\).

Test polars in the recorded order. Each test proves Q identically
zero under the oversized list hypothesis. For the test suppose Q
is nonzero. At base length 1132 simultaneously use the known
nonzero F, adding its degree and order bounds to those of Q.
Delete the at most \(2b\) members where any tested polynomial
vanishes identically after substituting f. This uses only the root
bound over the field of rational functions. Earlier tests incurred
no deletions once their polar was shown to be identically zero.

For each s use the physical shift matrix of upper.md. Append the
order-a coefficient of every previously proved zero polar translated
by the received value w, for all \(a<s\) and every Y power i. This
coefficient is the row
\[
 \sum_{q,j}\alpha_{qj}\binom{i+j}{j}v_{a,i+j,q}
\]
in the local variables \(v_{a,i,q}=[t^ay^i]F_q(x+t,w+y)\).
Forbidden columns are zero. For a new polar take the minimum m of
a and the minimum h of a+i over such rows outside the span, both
capped at s. These give an order lower bound m at every site and h on
hits. Membership is checked by finite field row reduction, retaining
earlier pivots. After proving an identity the same rows with no t
index, over the unshifted coefficients in Y, permit further removals
at the top of each Y range by unit row membership (`clean_eq`).

A zero multiplier requests (U2) with degree \(D_Q\) and orders m,h.
Otherwise use the indicated box by base length (below 900, below 1500,
or larger, respectively). For each profile try the recorded positive
multiplier \(\delta\) and base length T, or the finite alternatives
in `trial` within the same box. Use
\[
 m_s=\delta\sum_Q m,\qquad
 \ell_s=T-\delta\sum_Q(h-m),\qquad
 V=TA_*-\delta\sum_Q D_Q .
\]
Summing the univariate degree inequalities proves the hit length
lower bound \(V+\sum_x m_s\). Set
\(\sigma=J'(T)-J'(T-1)\). The certificate checks, for every s,
\[
 nV-Kd-48b\sigma >
 N\left(J(\ell_s)-J'(\ell_s-s)-n m_s\right).
\]
All lengths are positive and at most T, so convexity pays the full
capping excess. Average these inequalities over sites and restore
the miss terms to get strict separation. Thus the tested polar must
vanish. In particular the paired test at b=11 and \(H_0<3\) proves
\[
 \partial_Y^{[5]}F+\partial_Y^{[4]}F_{1,1,2}
          +\partial_Y^{[3]}F_{3,0,2}=0.
\]
The b=11, \(H_0=3\) route uses BIG for the single polar
\(\partial_Y^{[5]}F\). Every surviving cubic program eventually
proves F itself zero, the required contradiction.

For efficient replay, `moments` tabulates the orders in (M) by
arithmetic progressions of step two and four, splitting each step-two
progression into two step-four progressions. Prefix sums of their counts
and first two moments, also weighted by the horizontal index t where
needed, evaluate (M) by differences of triangular numbers in `stats`.
The script compares these formulas with `mixed.data` on small boxes
and BOX. For formalization one can instead compute (M) directly.

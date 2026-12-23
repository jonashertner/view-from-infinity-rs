# Quadratic W nonics from simultaneous resultants

Assume the original static equation hypotheses for total jet degree nine
and W degree two. The **whole list** has size at most
**87274191871326611** for \(k\le K=134920\),
\(A_{\rm actual}\ge A_*=178469\), \(N=262144\).
Use the pinned v11 nonic.md and assume a larger list. The only remaining
cases have \(H_0=0,1,2\), upper weight four and horizontal degree H from
two to six. The derivative weight r is six or seven. Write
\(s=\min(s_x,9-H_0)\) for the capped physical order at a site.
The new rank test of rank12.py with upper weight four gives
\[
   \sum_x s\ge 1581000\quad(r=7),\qquad
   \sum_x s\ge 1630000\quad(r=6).                         \tag{Q1}
\]
Here \(H\ge3\) if \(r=7\), as derivative weight is horizontal plus
upper weight on each monomial. We use weaker integer thresholds so that
the other steps can be checked separately. All tests are implications
from the same oversized list hypothesis. Their costs enter through a
maximum. In particular we do not use the higher list price of v11 nine.md.

## More polar eliminations

Start with the support returned by v11 nonic.py after all its linear
identities. The triple indexing a coefficient is in Z,E,W order.
For \(H_0=0,1\), repeat the initial batches of v11 lowtop.py using
the first threshold in (Q1), also valid for r six. In each batch, for
each triple, try its current maximum Y degree. Use the two-polar
test from the last section of nine.md on its Y Hasse derivatives
including order zero. Each trial gives an upper bound below 1581000.
Apply the resulting ceiling decreases and reduce by all earlier
identities as in nonic.md. Function start checks these steps, arriving
at the support table CEILINGS with the adjustment for \(H_0=1\).
For \(H_0=2\) no preliminary batches are needed.

Now the derivative weight is six and the quadratic part is exactly
\(Q(X,Y)W^2\), with Q nonzero. Put \(d=\deg_Y Q\). All further tests
use the second threshold in (Q1). At \(H_0=2\), degrees zero through
six fail the two-polar test on Q alone, with maximum 1624965. Only
degree seven remains. At \(H_0=0,1\) the ceiling is six. Degrees zero
through three fail as in lowtop.py, including two batches in degree
three with Q among the known polynomials. For degrees four through
six use the simultaneous batches STEPS in the indicated sequence.
For each listed triple, suppose its coefficient has the current
maximum Y degree. All of its Y Hasse derivatives up to this degree
are then nonzero, since the characteristic exceeds nine. The same
holds through degree d for Q. Apply the two-polar test in the last
section of nine.md to their combined table. A member avoiding the
two exceptional root sets always exists, since the two nonzero
polynomials have at most 18 roots in total over the rational function
field. The polar tests use the full physical shift matrix with all
previously established identities from v11 nonic.py. Each upper bound
on the sum of s is at most 1619064. Thus we may decrement each of these
degree ceilings by one, deleting the term at a negative ceiling.
The established linear identities can reduce ceilings further via
the same coefficient membership test as in nonic.md.

In degree four, the final two-polar bound using Q alone is 1588264.
For degrees five, six and seven, the rows below give lower bounds
\(v_j\) for the order at x of \([y^j]Q(X,w+y)\), with w the received
value at x. Read the rows for \(s=0,\ldots,9\) and columns for
\(j=0,\ldots,6\), omitting the last column for degree five and the
last row when \(H_0=1\). For degree seven take rows zero through
seven with one extra zero appended on the right.

    0000000
    1000000
    2100000
    3210000
    3211000
    4321100
    5432110
    6543211
    6544322
    7654433

The verifier tests each required zero coefficient in the local row
space over the prime field. Extending scalars leaves each relation valid.

## Group factors by multiplicity

Factor in the polynomial ring over the coefficient field
\[
                   Q=C(X)\prod_{i=1}^t F_i(X,Y)^{r_i}
\]
by collecting all primitive positive Y degree irreducibles with the
same multiplicity into a single squarefree polynomial \(F_i\).
The positive \(r_i\) are strictly increasing, the \(F_i\) are pairwise
coprime and primitive, and \(n_i=\deg_Y F_i\) satisfy \(\sum r_i n_i=d\).
Give X weight one, Y weight k. Put
\(e_i=\mathrm{wt}(F_i)-n_i k\ge0\).
Weighted degree is additive on products by multiplication of the
nonzero highest forms. The two W slots give
\[
       \deg C+\sum_i r_i e_i\le (7-d)K+6.                  \tag{Q2}
\]
At a site put \(c=\min(s,\operatorname{ord}_x C)\).
Let \(a_i\) be the total multiplicity of \(F_i\) at \((x,w)\),
and \(b_i\) the root multiplicity at w of \(F_i(x,Y)\).
This specialization is nonzero by primitivity, even when the leading
coefficient vanishes. Thus
\(0\le a_i\le b_i\le n_i\) and either both are zero or both positive.
The necessary local conditions are
\[
 c\ge\min_j v_j,\qquad
 c+\sum_i r_i a_i\ge\min_j(v_j+j),\qquad
 \sum_i r_i b_i\ge\#\{j:v_j>c\}.                         \tag{Q3}
\]
Indeed the primitive product has a coefficient of order zero.
Multiplicities add, and reduction after removing the content shows
that the initial Y coefficients with \(v_j>c\) vanish. The rows
are nonincreasing and bounded by s, so truncation at s preserves
all three tests.

## Separate global costs, joint local inequality

For degree one factors charge \(D_i(x)=a_i\).
Pick any member f for which \(F_i(X,f)\ne0\), possible since at most
one member is a root. Each charged site that is a hit gives a distinct
root of this polynomial. For higher degree factors let \(D_i(x)\) be
the order of \(\operatorname{Res}_Y(F_i,\partial_Y F_i)\).
For every pair \(i<j\) let \(B_{ij}(x)\) be the order of
\(\operatorname{Res}_Y(F_i,F_j)\).
The resultants are nonzero by coprimality and separability over the
rational function field. In particular each irreducible has positive
Y degree smaller than the characteristic, so its derivative is nonzero.
We have
\[
 \sum_x D_i(x)\le L_i+(2n_i-1)e_i,\quad
 L_i=\begin{cases}
 K+N-A_* & n_i=1,\\
 n_i(n_i-1)K & n_i>1,
 \end{cases}
\]
\[
 \sum_x B_{ij}(x)\le n_i n_j K+n_j e_i+n_i e_j.
\]
For polynomials of degrees n and m and excesses e and g, the
Sylvester terms each select m coefficients of the first and n of the
second with index sum nm. This follows by subtracting the row shifts
from the sum of the column indices. The resulting degree is bounded
by \(nmK+me+ng\). A derivative has degree \(n-1\) and excess at most e.

Translate Y by the constant w, which preserves the resultant by
translation of roots over a splitting field. For \(F_i\), coefficient j
then has order at least
\[
                u_{ij}=\max(a_i-j,\mathbf1_{j<b_i}).
\]
For the single squarefree pattern \(((d,1),)\) use instead
\(u_{1j}=\max(0,v_j-c)\), from division by C.
A lower bound for each resultant order is the minimum sum of these
entry orders over Sylvester determinant assignments. A derivative
uses the next coefficient index. Functions cross and nine.assign
compute this minimum row by row, retaining the smallest cost at each
set of occupied columns. This uses no assumption of distinct minimizing
terms or of preservation of degree under specialization.

For each pattern the entry CERT in quadratic.py is a tuple of
nonnegative integers
\((l,\alpha,\beta,(p_i)_i,(q_{ij})_{i<j})\), with \(l>0\)
and pairs in lexicographic order. The verifier enumerates all
tuples satisfying (Q3) in the stated ranges and checks
\[
 l s\le\alpha+\beta c+\sum_i p_i D_i(x)+\sum_{i<j}q_{ij} B_{ij}(x)
\]
using only the lower bounds just proved. It also checks
\[
        (2n_i-1)p_i+\sum_{j\ne i} q_{ij} n_j\le\beta r_i,
\]
where the pair weights are extended symmetrically. Summing over sites
and using (Q2) therefore gives the integer upper bound
\[
 \left\lfloor
 \frac{\alpha N+\beta((7-d)K+6)+\sum_i p_i L_i+
                \sum_{i<j}q_{ij} n_i n_j K}{l}
 \right\rfloor .
\]
All seven patterns for five, eleven for six and fifteen for seven
are exhausted. The largest bounds are 1610619 for five, 1620042 for six
and 1617719 for seven. The largest overall occurs for a squarefree cubic
times the cube of a coprime linear factor, up to content. Its certificate is
\((9,21,12,2,23,2)\). All contradict (Q1), finishing this branch.

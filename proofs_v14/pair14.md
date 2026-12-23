# Exact local ranks after scaling by the first jet

Take the field, order, true-weight and list assumptions of v13 rank13.md.
For total jet degree 10 and **actual** derivative charge 5, the whole-list
price **169444858412425963** is sufficient under the following upper
limits on the sum of capped physical orders. These limits use \(k=134920\).

| Minimum agreement | Sufficient upper limit |
|---|---|
| 178469 | 1877160 |
| 178740 | 1890525 |
| 178759 | 1891462 |
| 178779 | 1892448 |
| 178808 | 1893878 |

The method computes the local ranks exactly for the high homogeneous
degrees of each of two jet boxes. It makes no assumption about the
horizontal or mixed degrees, the leading form, or the hit sets.

## First jet scaling

Use total and derivative caps \(D,T\). Fix a site, translate \(Y\) by
the received value and take a homogeneous degree \(a\) in the translated
jet variables. Use the graded decomposition of v10 enhance.md. For
clarity, scale the first, second and third slots by the local parameter
to powers \(1,2,3\) and call the scaled variables \(z,E,W\). With the
signed fourth variable \(\eta\) the translated slot is \(z-E+W-\eta\).
Dehomogenize it to 1. Then
\[
 z=1+E-W+\eta .
\]
The remaining weights are \(1,2,3\) on \(E,W,\eta\). At Laurent charge
\(l\) the space before truncation is spanned by
\[
 z^q E^e W^j,\qquad q+e+j\le a,\qquad l\le q+2e+3j\le T.
\]
Indeed the nonnegative coefficient shift is \(q+2e+3j-l\). Retain
weights strictly below \(L+l-a\) at physical length \(L\). The two
grades \(a,l\) are determined on output and the ranks add. Only finitely
many grades can survive.

Suppose \(a\ge T\). The total constraint is redundant. Multiply every
row by \(z^{-T}\), a unit of weight zero in the completed ring. Put
\[
 x=z^{-1},\qquad u=E x^2,\qquad v=W x^3,\qquad n=T-l .
\]
The entire space now consists of the span of
\[
 x^\alpha u^\beta v^\gamma,\qquad
 \alpha+2\beta+3\gamma\le T,\qquad \alpha\le n.
\]
In fact \(\alpha=T-q-2e-3j\), \(\beta=e\), \(\gamma=j\).
The change is birational with algebraically independent coordinates
and the new monomials are independent. A negative \(n\) gives zero.

Order the series terms first by increasing weight, then by decreasing
\(\eta\) exponent, then by decreasing \(W\) exponent. At a given weight
and the two tie breakers the remaining exponent is determined. Leading
monomials multiply because this order is preserved by addition of
exponents. With \(Q=x-1\) and \(B=Q+u\), the following rows give
six choices. The costs are upper bounds on the two left sides of the
displayed inequalities for the transformed space. The pivot column
omits its nonzero scalar.

| Row | Pivot | Charge cost | \(x\) degree |
|---|---|---|---|
| \(Q\) | \(E\) | 1 | 1 |
| \(u\) | \(E\) | 2 | 0 |
| \(B\) | \(W\) | 2 | 1 |
| \(v\) | \(W\) | 3 | 0 |
| \(B-v-Qu\) | \(\eta\) | 3 | 1 |
| \(Bu+Qv\) | \(E^3\) | 4 | 1 |

For the pivot check expand \(x=1-y+y^2-y^3\) through weight three
with \(y=E-W+\eta\). The terms of weight two in \(B\) are \(W-E^2\).
They cancel against \(v+Qu\), and the coefficient of \(\eta\) in the
difference is \(-1\). In the last row the weight-three part is
\(E(W-E^2)-EW=-E^3\). These identities also hold modulo the pinned
prime and are checked directly in pair14.py.

## Certifying a full basis

Write \(i,j,h\) for the desired exponents of \(E,W,\eta\) and
\(w=i+2j+3h\). Use \(w\le T\) and define
\[
 d=2i+3j+4h-T,\qquad M=\min(\lfloor i/3\rfloor,T-w),
 \qquad n_*=\max\{h,d-M,\lceil(d+h)/2\rceil\}.
\]
There is a product with this pivot for every \(n\ge n_*\). To see this
use \(r\) copies of the last row, \(h\) copies of the fifth, then the
first four rows to supply the remaining \(i-3r\) and \(j\).
The smallest charge with fixed \(r\) is \(w+r\). The choices with no
extra \(x\) degrees beyond \(h+r\) use charge \(2i+3j+3h-2r\). Each
available switch reduces this by one at the cost of one \(x\) degree.
Thus \(0\le r\le M\) requires exactly
\(\max(h+r,d-r)\) units of \(x\) degree at minimum. Its minimum over
these r is \(n_*\), since one needs \(d-n\le r\le n-h\) within
\([0,M]\).

For each of the two actual caps \(T=1020,1015\) the script certifies
the following finite identity at every \(0\le n\le T\).
\[
 \#\{(i,j,h)\ge0\mid w\le T,\ n_*=n\}
 =
 \sum_{\gamma=0}^{\lfloor(T-n)/3\rfloor}
       \big(1+\lfloor(T-n-3\gamma)/2\rfloor\big).
\]
Here the right side counts new monomials with \(\alpha=n\). No
\(n_*\) exceeds \(T\) since using the cheapest rows costs at most
\(i+j+h\le T\) units of \(x\) degree. Summing the equality up to any
given n proves that the products with distinct pivots form a basis
there. Every weight cut has rank equal to the number of surviving
pivots. This proves exactness for the certified caps without assuming
a general identity at untested caps.

For the computation fix \(h,j\), set \(m=T-3h-2j,\ z_0=j-m\) and
write \(i=3a_0+r\), \(0\le r<3\), \(0\le i\le m\). Then
\[
 n_*-h=\max(0,\ 3a_0+r+\lceil z_0/2\rceil,\
                5a_0+2r+z_0,\ 9a_0+3r+z_0-m).
\]
Consider the four lines by increasing slope. At the first unprocessed
integer, the current line is used up to the last integer where it
dominates all later lines, taking an empty interval if needed. A line
once beaten cannot reappear. On each interval \(n_*\) and \(w+n_*\)
run through arithmetic progressions. The script records their starts
and one-past ends in arrays, then recovers frequencies by stride prefix
sums. It also checks the method by direct enumeration for caps 2 to 36.

## Counting and budget

Each pivot survives for \(L+T-a-w-n_*\) values of n when this number
is positive, and zero otherwise. For \(T\le a\le D\) its total
contribution is therefore
\[
 \operatorname{Tri}(L-w-n_*)-
 \operatorname{Tri}(L-w-n_*-(D-T+1)),\quad
 \operatorname{Tri}(x)=x_+(x_++1)/2 .
\]
For \(a<T\) keep the lower rank of v13 rank13.md and use the full
unpaired correction there for the input only. This uses the same
summation with total cap \(T-1\). In the lower formula the term \(t=T\)
has zero count and zero contribution since \(g=U=0\), and all other
terms obey the original bounds. The upper correction with the relaxed
horizontal cap T is still valid, since relaxing only enlarges the
candidate correction. In the sample function the argument is
\(L-(T-1)-1=L-T\).

Use \(D=2400,T=1020,L=1817\) and subtract 10 and 5 from the first
two caps for the cofactor. The input lower count J plus the low-degree
correction bounds the full input rank. Let H be the cofactor lower
count at \(L-7\) and \(\sigma\) its backward slope there. Both parts of
the cofactor count are convex in length by their sums of positive parts.
The verified constants are
\[
\begin{aligned}
 n_B-n_C &=1065996921,\qquad d_B-d_C-10n_C=1300783611380,\\
 J&=29647225191295,\qquad \mathrm{extra}=93194031,\\
 H&=29004486739462,\qquad \sigma=39274299661.
\end{aligned}
\]
Here \(n_B,n_C\) are monomial counts and \(d_B,d_C\) their total-degree
sums. Write \(s_x\) for physical order and \(s=\min(s_x,10-H_0)\) for
the capped order as in v13. An exceptional site must kill a fixed
nonzero coefficient of the degree-ten, horizontal-degree-\(H_0\)
part, by examining the leading term after the contact substitution.
Its degree in X is at most the actual charge 5 by true weight.
Primitivity gives \(s_x\le40\) by the fourth-variable coefficient
test of v10 upper.md. Thus \(\sum s_x\le\sum s+200\).

Use the v13 global flag comparison with the two additive caps. At
order \(s_x\) the rank debit is at most
\(J+\mathrm{extra}-H+\sigma(s_x-7)\). Hence the sufficient upper
limit on \(\sum s\) is
\[
 7N-200+\left\lfloor\frac{1065996921\,A L-1300783611380\,k
 -N(J+\mathrm{extra}-H)-1}{\sigma}\right\rfloor .
\]
This uses the worst hit threshold only and allows varying hit sets.
The v13 weighted proper intersection price at parameter one uses
\(D+T=3420\). Add the ordinary zero-separant price and 18 spare
deletions as in rank13.md. The result is the stated whole-list price
at \(k=134920,A=178469\), valid also for all smaller allowed k and
larger A. The test remains conditional on the order sum.

## Larger degrees

The wider function certifies an additional 200 sufficient limits for
\(11\le b\le30,\ 3\le R\le12\), with R the actual derivative charge.
Use \(D=800,T=344\), subtract \(b,R\) respectively and maximize the
limit over integral lengths 580 to 644. Each call checks the pivot-count
identity at its own caps. Replace 7 by \(\lfloor7b/10\rfloor\), 200 by
\(4Rb\) and the other constants by their recomputed values in the decic
formula. The monomial and degree sums adjust to \(D-b\) by removing
the final b homogeneous degrees, each with the same monomial count
because \(D-b\ge T\). Three cumulative sums of the profile frequencies
give the triangular sum evaluated at index length minus one. Use the
weighted price from v13 wider13.md, minimized over parameters 0 to 9.

For each b the printed raw horizontal threshold is b minus the floor
of the minimum sufficient limit divided by N. When \(H_0\) reaches
this threshold the capped sum is at most \(N(b-H_0)\), so no further
order information is needed. The column of maximum prices takes
the largest of the ten optimized whole-list prices for that b.
These remain alternatives to the adaptive comparisons of v13.

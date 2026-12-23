# Longer conditions away from a rational root

Suppose A or more hits are required and a primitive linear polynomial
aY-b of weight at most k+e has been identified, using weights one on X
and k on Y. Call a site aligned if the received value satisfies this
linear equation there. Use length L on aligned sites and L+g elsewhere.
After deleting at most one candidate, every member supplies total hit
length at least

    A L + g(A-k-e).

Indeed af-b is nonzero for every remaining f. At most k+e of its hits
can be aligned. This remains true at zeros of a. The bound can be
used directly in the flag dimension formula without common supports.

## The three applications

Use the nonic linear-W notation of linear.md with EW present, H from
3 through 5 and top horizontal degree zero or one. Let F be the EW
coefficient. Consider

    F = C(X) (aY-b)^r J(X,Y),     (j,r) = (0,4), (2,3), (3,2).

Here j is the degree of J in Y, J is primitive and squarefree and
coprime to aY-b, and J=1 for j=0. The factors have weights k+e and
jk+f, with e,f nonnegative. Thus

    deg C + r e + f <= (7-j-r)K + 5.

Use the supports surviving ewres.md for degree five. For degree four
use the raw ceilings in linear.md with the Z squared W degree at most
four, the first identity B[4]+2C[3]=0 of linear.md and F of degree
four. The C in that identity denotes the horizontal coefficient,
separate from the content C here. The rows V4 and V5 in pure.py give
orders v_i for the coefficient of y^i in F(X,w+y), w the received
value, checked by prime-field elimination. Each row is nonincreasing
with adjacent differences at most one.

At a site of capped order s let c be the order of the content truncated
at s. Necessarily c is at least the last entry of v by primitivity.
Put m=1 for alignment and 0 otherwise. For J at the same center use

    u_i = max(0, v_(rm+i) - c),       0 <= i <= j.

Indeed in the unaligned case division by a unit in the local series
ring preserves the descending order bounds. In the aligned case
divide by the r-th power of y minus a series of order at least one,
up to a unit in X. Each coefficient of the quotient is a sum over
indices rm+i+l of terms with at least l additional orders by ordinary
long division. The adjacent difference bound suffices. At least one
u_i must be zero. Content truncation is valid since all entries are
at most s.

For j positive use the following three order charges.

* The discriminant charge is the Sylvester assignment for J and its Y
  derivative on u, as in quadratic.md. Its global bound is
  j(j-1)K+(2j-1)f.
* If the mean of the roots of J differs from b/a, use the nonzero
  polynomial a times the penultimate coefficient plus j b times the
  leading coefficient of J. It has degree at most K+e+f and at an
  aligned site its order is at least u_(j-1), by translation and the
  adjacent difference bound. If the mean equals b/a, no such charge
  is used. Instead an unaligned site with u_(j-1)>0 is impossible.
  Indeed u_j=0 and the leading coefficient must be a unit by
  primitivity. The mean then specializes to w, forcing alignment
  by the cleared identity and primitivity of aY-b.
* The cross charge m min_i(i+u_i) is paid by the nonzero resultant of
  J and aY-b, of degree at most jK+je+f. This follows by evaluation
  after clearing the denominator.

## Exact rank comparison

Use rank12.md with L=679. For j=0 take g=86. For j=2 take g=62.
For j=3 take g=62 for equal means and 30 otherwise. Lengths satisfy
the grade restriction there. At each length the unused correction is
at most 70000000 and the full correction at most 3000000000, by
rank12.correction with worst H=5. Write U for the input lower count
minus the cofactor lower count at length reduced by s, plus 70000000.
Add a global fee of 12 times 3000000000 plus 432 times the cofactor
backward slope at L+g, covering all cap exceptions by convexity.

For each H and mean alternative the certificate entries divided by
their first entry are constants q, beta, x, y, z. Direct enumeration
checks, writing d,t,b' for the three local charges,

    U <= q + beta c + x d + y t + z b',
    beta r >= n g + y + j z,     beta >= (2j-1)x + y + z.

Here n is the positive monomial count difference in rank12.md. Terms
absent for j=0 have coefficient zero. Summing absorbs n g e for
the hit length as well as all e and f terms by the content budget.
With d0 the adjusted degree sum of rank12.md, pure.py verifies

    n (A L + g(A-K)) - d0 K > fee + q N + beta ((7-j-r)K+5)
                                   + K (j(j-1)x + y + j z)

using A=178469. Thus the paired rank argument applies, including the
one deletion in its spare allowance. Each pattern gives a whole-list
price at most 54438482075537103 under its stated support conditions.

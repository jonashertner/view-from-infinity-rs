# Rational centers on the zero affine branch

Use the linear W decic case of v13 lin13.md, derivative charge five,
top horizontal degree two, EW coefficient F of Y degree eight and
zero affine polar as in v14 polar14.md. Write B,C,D,G for the
coefficients of ZE^2, Z^3 E, Z^5, Z^2 W, respectively. Subscripts
denote Y Hasse derivatives and c=C3, d=D1. The branch condition is
B4+2c=0. Capped physical orders s are through eight.

**Conclusion.** Both c,d nonzero and the case c=d=0 with D nonzero
are paid at every height. When c is nonzero and d=0 the certified
endpoints are 3849 at A=178808,178779,178759,178740 and 3631 at
A=178469. The proof takes the maximum of the prices of the inherited
reductions and tune14. No assumption on the factorization of F is
used. For c=0 and d nonzero use light14. The case B=C=D=0
requires a separate test, for example roots14 when F is squarefree.

## Certificate convention

Suppose the list exceeds that maximum. Then the capped sum of s must
exceed tune14.cutoff(k,A), at least 1878363 on the window. Use the
v14 polar14 identities throughout. We give a sequence of tests.
A test either bounds the sum directly or assumes a trial polynomial is
nonzero, obtains the bound and hence forces the polynomial to vanish
identically for the next test. No prices are summed.

In center15.py, systems uses exactly the charge-five support S and
linear equations from polar14. A tag q with derivative index j denotes
a polynomial of weight at most wk+5, w=10-|q|-j. All linear
combinations have equal w and use ordinary field arithmetic. Linear
equations in X,Y are imposed at all translated powers via pivots.
Orders at a site follow by elementary elimination on the physical
shift modulo t^s, t=X-x. An order bound r means each coefficient
below r reduces to zero. Capping a lower bound at s remains valid.

For a rational center u=M/L in lowest terms let
e=max(deg L,deg M-k), ignoring zero M. A match means Lw(x)=M at x.
Here L is a unit. When using identities at u away from poles, apply
the change from light14.md, f=u+lambda g. Take lambda=1 at a match
and lambda=u(x)-w(x) at a mismatch. Taylor substitution on all slots
including the fourth preserves the order, and the new displacement
from the word to the center is 0 or 1. The support S is downward
closed in horizontal powers. No higher charge contributes to the
charge-five rows. Each term in a linear combination acquires the
same lambda power |q|+j. Thus a prior identity at u can be inserted
into the equations below s at the indicated displacement. The probe
on translated coefficient i has multiplier binom(i,j) times the
displacement to power i-j, for i at least j. The order rows in the
code run from s=0 to 8 first for matches, then for mismatches.

Two useful rules also handle poles without exclusions.

* For a trial polynomial H of Y degree at most n, L^n H(u) has
  degree at most wK+5+n e. At a match use its translated order at
  u. At a mismatch use the smallest order of H_0 through H_n at
  the word, using only global identities. This follows by expanding
  in powers of M-Lw(x), with nonnegative L powers. In the code cap
  implements this rule.
* If H of exact Y degree n vanishes to order r at u, divide by
  (LY-M)^r. Gauss's lemma gives an integral polynomial, since
  LY-M is primitive. Its leading coefficient has degree at most
  (w-n)K+5-r e by additivity of weighted degree. At a match use
  the leading coefficient order of H. At a mismatch LY-M has
  unit constant coefficient about the word. Its inverse power has
  integral coefficients there. Hence the leading quotient
  coefficient has at least the minimum order of H_0 through
  H_(n-r) at the word.

A column (x,y,row) has total charge at most x+y e. The verifier
checks every tuple (l,a,multipliers) by the inequalities

    l s <= a + sum_i multiplier_i row_i,
    sum_i multiplier_i y_i <= 0.

The resulting bound is floor((a N + sum_i multiplier_i x_i)/l).
This holds for arbitrary lists and arbitrary e. Once e<=5, a fixed
center test skips at most five poles and adds 40 to the sum bound.
Use w(K+5)+5 for a trial at u, since n<=w. The match indicator
costs at most K+5+N-A by taking any list member other than u and
counting zeros of Lf-M on its hits. The nonzero F8 costs five.

## The case c=d=0 and D nonzero

By polar14,

    C=-3D(Y-u),   B=2D(Y-u)^2.

Use all resulting linear identities in EQ. The basic charge is the
order of D/L^2, costing 5K+5-2e by the quotient rule on B. Use
the D row at a match and the B row at a mismatch.

Write j for the degree of G, using j=2 also for smaller degrees and
the zero polynomial. The tests in group(j) first force G1(u)=0.
When j>=3 use the leading quotient charge of G1 with r=1. At j=3
this already gives a direct bound. At j=5 the trial V=F1+G forces
V(u)=0. At j=4 first force G2(u)=D. Now 2G1-B1 has a double
root at u, since the first derivative there is 4G2(u)-2B2(u).
Its leading coefficient is 8G4. Use its leading quotient charge
with r=2 to force V(u)=0. In the remaining j=2 group first force
G2(u)=D and then G(u)=0. This gives G=B/2.

Whenever V(u)=0 its degree seven and leading coefficient 8F8
give e<=5 by the quotient rule. The fixed tests use the orders
of D, the match indicator, F8 and the trial at u, successively

    G2-D, G3, F1, G4, G5, F2.

They finish with a direct bound, using all earlier identities at u.
For G=B/2, if F1(u)=0 then this fixed test applies. Otherwise
use the basic charge and F1(u) together with the degree-seven test
below on J=F1+3G. The two alternatives in last give at most
1830659 and 1849575. Across all these tests the largest bound is
1872979.

## The case c nonzero

Use the rational center of polar14 defined by C2+3d=3c(Y-u).
The following vanish at u by that proof.

    U=C2+3d,    Q=C1+3D,    R1=B2-2D.

Here U is local notation for this polar only. Let T=B2+4C1+10D.
The basic charges are c/L^2 and, if d is nonzero, d/L, costing
3K+5-2e and 4K+5-e. The identities Q-3T/8=3c(Y-u)^2 and
T=-8d(Y-u) justify the mismatch charges min(ord Q,ord T) and
ord T at the word. If d=0 impose T=0 globally, use Q alone and
include B(u)=0. Define

    V1=F1+B+G,   A1=F2+B1+C+G1,   A2=B2-3D+G2.

When d is nonzero the two basic charges and V1(u) give 1875445
if V1(u) is nonzero, even using zero at mismatches for V1.
Thus V1(u)=0. Whenever V1(u)=0 use e<=5 as before. The tests
cubic_fixed use the basic charges, match indicator, F8 and trial
at u, in order. With d nonzero the trials are

    A1, A2, B, F, F1, B1, C, F2, B4.

The last identity would contradict B4=-2c. With d=0 the trials
are A1,A2,G3,F followed by a direct bound.

It remains to treat d=0 with V1(u) nonzero. Set X1=B1+2C+G1.
If X1(u) is nonzero, use its degree-four cap and the basic
charge, with certificate (8,19,13,6). If X1(u)=0 and G5 is
nonzero, X1 has degree four and leading coefficient 5G5. Use
its leading quotient charge with r=1 together with the basic
charge and V1(u), giving 1838820. Otherwise X1(u)=0 and G5=0.
Apply the degree-seven test on V1. Use the basic charge, adding
the V1(u) column in the repeated case. The squarefree and repeated
caps are 1881959 and 1869542 at K.

Only two certificates here need the variable cutoff. Replace K
by k in their degree budgets. Their bounds are

    floor((19N+13(3k+5)+6(6k+5))/8),
    floor((67N+3(3k+5)+2(42k+65))/16).

They are nondecreasing in k and the tune14 cutoff is nonincreasing.
The code finds the exact height endpoint for this comparison.

## Degree-seven test

Both polynomials used have leading coefficient 8F8 and weight at most
7k+5. In the squarefree case use the nonzero derivative resultant.
Its 13 Sylvester entries per determinant term have total Y index 49
in the original polynomial, by summing the column numbers minus
row shifts and adding seven for the derivative rows. Thus its
X degree is at most 42K+65. At each site take the minimum assignment
cost of the Sylvester matrix using the orders at the translated
word. The determinant is unchanged by this translation. The inherited
deriv routine computes the minimum. For V1 at matches the equations
at u are available, but the resultant rows are still taken at the word.

For a repeated factor use any primitive representative of positive
Y degree g occurring at least twice. Its weighted degree is at most
gk+5 by additivity and the top degree budget. At s>=7 the degree-seven
polynomial reduces modulo t to a multiple of (Y-w(x))^6, as the
verifier checks. Away from at most five zeros of F8 the repeated
factor must reduce to a scalar times (Y-w(x))^g since there is room
for at most one other root counted with multiplicity. Hence its
mean root, minus the next-to-leading coefficient divided by g times
the leading coefficient, equals the word there. Its numerator and
denominator have degrees at most k+5 and 5. Count zeros on hits of
a list member different from this mean as before. There are at most
K+10+N-A sites with s>=7, including the exceptional sites.

Every derivative in these new rows has index at most ten. The
degrees, including the resultant bound 42K+65 and all cleared trial
bounds using 2e<=5K+5, are below the characteristic. No division
by a multiplicity zero in the field occurs.

## A further restriction at c nonzero and d zero

There are two unconditional quadratic identities on a putative
oversized list in this branch. They hold even for the heights above
the cutoff in the conclusion. Write Y5=F5+G4-c and evaluate the
following at u.

    35 (F1+G) G5 = Y5 X1,
    2 X1 G3 = (G2-D)^2.

For example, in the second equation X1 has derivative 2(G2-D)
at u and second Hasse derivative 3G3 there. Thus this is a
constraint on three consecutive Taylor coefficients of a quartic.

The polynomial tested for the first is the left minus right.
For the second use the following polynomial before evaluation.

    18 X1 G3 - 9 G2^2 - 18 G2 D - 12 G2 C1 - 144 G4 B - C1^2.

At u use B=0 and C1=-3D. The reductions in degree in Y are
important. Their bounds are six and four respectively, despite
the larger formal degrees of some products. The weight bounds
are 9k+10 and 10k+10. A third expression is independent of Y
and has weight at most 4k+10.

    Z0 = -504 F4 F8 + 315 F7 Y5 - 135 F6^2 - 225 F6 G5
         + 840 C2 F8 - 630 G3 F8 - 90 G5^2.

To verify these degree assertions, moments eliminates all linear
identities on the global coefficients first, then convolves each
product and collects equal unordered pairs. The same operation on
the physical systems below each s gives the following local orders.
Use the constant coefficient in Y at matches after translation to
u and all coefficients at mismatches. Even the order s coefficients
are included as unconstrained variables in the local check.

    polynomial     match        mismatch
    first          001112466    000000112
    second         000122467    000001224
    Z0             000000023    000000023

The ten extra units in each degree budget allow two charge-five
factors. For the first two trials combine the basic c charge with
the respective cleared evaluation. The certificates (2,5,3,1)
and (8,31,7,3) give 1869652 and 1875931, proving both identities.
If Z0 and X1(u) are both nonzero, use the basic charge, X1(u)
and Z0 with (5,24,3,1,2). The bound is

    floor((24N + 3(3k+5) + 6k+5 + 2(4k+10))/5).

This extends this subcase through h=3833 at A=178469. At K the
bound 1878931 is still 568 above the tune14 threshold. No
nonvanishing hypothesis is used in the main conclusion above.

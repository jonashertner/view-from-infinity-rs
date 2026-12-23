# Decics quadratic in W

Under the static hypotheses with total jet degree ten, W degree two,
true weight at most 10k, A at least 178469 and k at most K = 134920,
the **whole list** has size at most **106112503129385854** (rank13.PRICE).
The proof uses the same oversized-list hypothesis throughout. All
partitions concern a fixed equation. No list prices for different
coefficient possibilities are added.

## Reducing the support

Assume a larger list. Set h equal to the largest horizontal degree
z+e+w in a term of total jet degree ten. At each site use
s = min(physical order,10-h). With maximum derivative weight at most R
and at least six, rank13.md forces

    sum s > min(CUTOFF[r] for 6 <= r <= R).

In particular h at least four is impossible. For h from zero to three
start with all columns (z,e,w) of upper weight e+2w at most six,
derivative weight z+2e+3w at most twelve and w at most two. The initial
Y degree ceiling is 10-z-e-w minus one if z+e+w exceeds h.

The routine initial tests the current top coefficient in each column to
be reduced, using upper.matrix_orders on this full allowed support.
These are linear equations over the prime field on the raw coefficients
in t = X-x and y = Y-word(x) given by the substitution

    y = t Z - t^2 E + t^3 W + t^4 eta.

The equations for powers below s hold by definition. A unit vector in
the row space proves the corresponding coefficient zero. These equations
and their implications remain valid after scalar extension.

If a tested column attains its current ceiling d, its Y Hasse derivatives
up to d are nonzero since the characteristic exceeds ten. For derivative
i on column q its weight is at most (10-sum(q)-i)K + grade(q).
At a site the orders of the translated coefficients give bounds on the
order after substituting an arbitrary candidate, taking a minimum over
indices j at least i and adding j-i at hits before taking the minimum.
Choose a single candidate avoiding the roots of the tested derivatives
over the rational function field. At most twenty candidates are excluded
for two tests. For positive scale l and nonnegative multipliers a,b,
take c equal to the maximum of l s minus the weighted order bounds for
hits. Let c+r be the maximum also allowing misses. If D and E are the
two weight ceilings, then

    l sum s <= c N + r (N-A) + a D + b E.

The verifier uses upper.witness for one derivative or polar.dual for two.
An upper bound within the rank cutoff allows a decrement. Simultaneous
decrements in one round all use the same old support. The verifier stops
at grade eight for h=3, when even 7N is too small. For smaller h it
reaches grade six with no quadratic term except Q W^2. Its recorded
upper bounds MAXIMA are enlarged to work for all three h, except that
degree eight in Q requires h=2. Testing Q of degree zero or one directly
also fails. For all subsequent steps use sum s > 1862500 and include rows
through eight for degree eight, ten otherwise, always allowing every
value of s below the indicated cap.

## Resultant certificates with a supplementary polynomial

Use the factorization, local inequalities and simultaneous determinant
bounds of v12 quadratic.md, sections "Group factors by multiplicity"
and "Separate global costs, joint local inequality". The only change
in the content budget (Q2) for Q of Y degree d is

    deg(content) + sum r_i e_i <= (8-d)K+6.

This follows by subtracting the weight of W squared. As there, each
factor of Y degree n_i is primitive, squarefree and of multiplicity r_i,
with weight n_i k + e_i. The grouped multiplicities are strictly
increasing. The determinant assignments apply in every specialization,
including at vanishing leading coefficients.

At each stage the current rows v are lower bounds on the orders of
the y coefficients of Q, replaced by running minima from the left.
They are computed by nonic.pivots, using all known identities as well
as the physical shift rows. A triple (q,j,c) in an identity means c
times the order j Hasse Y derivative of column q. To translate this
identity take its y coefficient i, giving the factor binom(i+j,j)
on raw coefficient i+j. The routine nine.shifted uses these same
identities globally to drop coefficients proved zero. Thus the order
of the stages matters.

A stage of CAPS consists of a test polynomial P (a sum of such triples)
and a dictionary of certificates indexed by the grouped patterns.
Append a last weight g to the certificate of v12 quadratic.md. If P
is nonzero, choose a candidate f with P(X,f) nonzero. There are at
most ten exceptions. The degree of that evaluation is at most H =
(10-n)K+r, with n = sum(q)+j and r = grade(q) shared by every triple.
Its order at each site is at least z_s, the minimum coefficient order
of the translated P capped at s, verified in nonic.table. Allow the
extra term g z_s on the right of the local certificate, adding g H to
the global numerator. This argument uses all sites and does not require
that f hits any particular site. It also works for an X polynomial
with known order bounds z_s and degree H.

For each still possible pattern, check_pattern enumerates the content
orders and multiplicities from (Q3) in v12 quadratic.md and checks
the augmented inequalities. The first entry is the positive scale,
then constant and content weights, then the individual and pair prices,
then g. All entries are nonnegative. The verified floor is at most
1862500. A pattern with g=0 is excluded unconditionally at that stage.
Since each nonterminal stage covers every remaining pattern, P vanishes
identically and is available at the next stage. The thirteen successive
tests in degree six include some redundant consequences to simplify replay.
Only a repeated linear factor of multiplicity four in degree four,
and a repeated linear factor with residual squarefree degree 2,3,4
in degree six, still require the adaptive argument below in degrees
through seven.

## The corrected cubic in degree eight

After the four identities of CAPS[8], write B and C for the columns
ZEW and Z cubed W. Write brackets for Hasse derivatives in Y and set

    L = Q[5] + B[4] + C[3].

The leading coefficient of L is
56 times that of Q because B and C have degrees at most five and four.
Its weight is at most 3k+6. Routine cubic verifies that the four orders
of L at s = 6,7,8 dominate, respectively,

    1000   2100   3210.

If L is squarefree its derivative resultant is nonzero of degree at most
6K+30, and has orders at least 2 and 6 at s = 7 and 8 by the Sylvester
assignment. This is the extra polynomial in the terminal degree-eight
certificates. It closes seven of the eight surviving grouped patterns
when L is squarefree. The remaining pattern ((6,1),(1,2)) uses these
same charges together with adaptive lengths.

If L has a multiple root it has a repeated linear factor, by its degree
and the characteristic. Thus over the rational function field it is
proportional to (Y-u)^2(Y-g). Write these as primitive linear factors.
Their excesses satisfy 2e_u+e_g <= 6. Away from at most six zeros of
the leading coefficient, at s=6 the word equals u or g, at s=7 it
equals u, and at s=8 both equal the word. This follows from the
displayed coefficient orders. In particular if u and g differ then
there are at most K+12 sites of order eight by the linear resultant.

## Adaptive exclusions

Use v12 pure.md with D the degree of Q, a repeated primitive linear
factor of multiplicity r and a residual factor of degree j=D-r.
The content budget there becomes (8-D)K+6. Use the last verified
rows v of the identity sequence before the terminal certificates. For
each row the adjacent difference is zero or one. Division by the
repeated factor therefore gives the same local order vector

    u_i = max(0, v_(r a + i) - c),

where a is one if the word is aligned with the linear factor and zero
otherwise, and c is the truncated content order. The residual factor
is primitive and coprime to the distinguished linear factor. It must
be squarefree only for a nonzero derivative resultant price. 
The tuples ADAPT contain base length, length increment, scale, constant,
content, derivative resultant, trace and cross prices, optionally a last
corrected cubic price. Index by (D,j,mean aligned). As in pure.md
the different mean pays the trace bound and equal mean excludes the
corresponding unaligned local rows. Use the rank13.md box at each length,
the tangent upper estimate at s=7 and the site-independent correction
diff at site parameter zero. Add the maximum of 12 full corrections
plus 480 slopes, both increasing with length. A single deletion for
the aligned polynomial is inside the spare allowance. The increment
is applied off alignment, so the total hit length is at least

    A base + gap (A-k-e),

where e is the excess of the linear factor. The two resource inequalities
in test absorb the excesses as in pure.md. For (D,j)=(8,6) add the
extra price times the local corrected cubic resultant orders, paying
that price times 6K+30 globally, only under squarefreeness of L.
Every dimension surplus is strictly positive. This finishes the squarefree cubic and all lower Y degrees.

## Local formula in the remaining repeated cubic case

Write q for the leading coefficient of Q. Its degree is at most six.
Work at the good sites where q does not vanish. These include every
site except at most six. Since the two primitive linear factors of L
have leading coefficients dividing 56q, both u and g are regular
there. The last physical row spaces in degree eight give two facts.

* At s at least five all coefficients of B and C vanish modulo X-x.
  Thus the specialization of Q[5] is 56q(Y-u)^2(Y-g).
* The orders of the coefficients of Q in y = Y-word(x) dominate
  the following rows for s from zero through eight.

      000000000
      100000000
      210000000
      321000000
      321100000
      432110000
      543211000
      654321100
      654322110

In particular at s at least five the specialized Q has the word as a
root of multiplicity at least s. At such a good site put
z=Y-u(x), a=word(x)-u(x), delta=g(x)-u(x). The specialized Q divided
by q(x) has its top four coefficients those of
z^8 - (8/3) delta z^7. This follows from the fifth Hasse derivative
since the binomial coefficients at indices five through eight are
1,6,21,56, all invertible. Its first five coefficients at z=a are
zero. These data determine it uniquely, since a difference of degree
at most four cannot be a nonzero multiple of (z-a)^5. It equals

    (z-a)^5 (z^3 + (5a - 8 delta/3) z^2
             + (15a^2 - 40a delta/3) z + 35a^3 - 40a^2 delta).

The verifier multiplies this formula symbolically after clearing 3.
In particular its value at z=0 is 5a^7(8 delta - 7a). If a is nonzero
and this value is zero, substitution of delta = 7a/8 gives first
derivative at zero equal to -(10/3)a^7. Thus a double root at u(x)
forces a=0. If a=0, the value at z=delta is -(5/3)delta^8.
These implications hold in the given characteristic.

There are more than K+12 good sites with s at least seven. Indeed
otherwise the capped sum would be at most 6N+2(K+12+6), below the
threshold. Recall that at such sites the word is u(x), while at
s=6 it may be u(x) or g(x).

## Order-five alignment

First note that if all good sites at s at least five have word u(x),
the rank comparison succeeds. Use length 1105 where the primitive
linear factor for u vanishes at the word and 1220 elsewhere. With
one deletion every candidate gives total hit length at least
1105 A + 115(A-K-6). The order is at most four on the longer sites
except for at most six at which it is at most eight. Taking the worse
of the two possible costs on each of the N-6 ordinary and six
potentially exceptional sites with the tangent and correction fee
as above gives positive margin 114026548194448.

If the grouped pattern has a degree-one factor of multiplicity at
least two, write its root as v. Its excess is at most three and its
leading coefficient divides q. At every good site of order at least
seven it must specialize to the word, since all other factors together
have degree at most six. Comparing v with u by cross multiplication
gives a polynomial of degree at most K+6 with more than K+12 roots,
hence v=u identically. Now u(x) is a double root at every good site,
so the local formula proves order-five alignment. The remaining
patterns are ((8,1)), ((4,2)) and ((4,1),(2,2)).

If u=g identically, the word is u(x) at every good site with s at
least six. The value Q(X,u) with denominator cleared to power eight
has degree at most 8K+6+8e_u, at most 8K+30. At a site where the word is
u(x), its order is at least m = min_i(i+v_i), using the displayed
order row v. This is at least 2(s-5), so if the polynomial were
nonzero the capped sum would be at most

    5N + (8K+30)//2 + 6*3 = 1850433.

Thus Q(X,u) is zero and the local formula with delta zero forces
alignment already at s=5. This excludes the triple root case.

## Two distinct centers

There are at most K+12 sites of order eight, as proved above by
cross multiplication of the two distinct centers. Apply the grouped
certificate with a last local charge of one at s=8 only, and global
allowance K+12 for that charge. The certificate (4,14,7,2,4) for
((4,2)) gives 1861966. The certificate (12,65,13,1,8,0,11) for
((4,1),(2,2)) gives 1858454. Only squarefree Q remains.

The rational function Q(X,g) is nonzero. Otherwise every good site
of order at least seven would have delta=0 by the local formula
with a=0, contradicting the number of zeros possible for u-g.

Suppose Q(X,u) is zero. Then Q[1](X,u) is nonzero by squarefreeness.
At s=6 the good sites have a=0 or a=delta. The local value formula
rules out a=delta nonzero. Hence all good sites at s at least six
have a=0. With denominator cleared to power seven, Q[1](X,u) has
degree at most 7K+6+7e_u. At good sites of alignment its order is
at least min_i(i+v_(i+1)). Writing h for its actual order, the rows
give at all good sites

    5s <= 25 + 2h + 5 indicator(s=8).

At the other six possible sites allow a further 15 each. Thus the
sum of s is at most 1823456.

Finally assume both Q(X,u) and Q(X,g) are nonzero. Write U and G
for their respective site orders after clearing denominators to
power eight. Let D be the order of the nonzero resultant of Q and
Q[1]. On every good site one has

    33s <= 152 + D + 8U + 5G.

Indeed for s through five the determinant bound alone suffices.
For s=6 one of U,G is at least five, for s=7 U is at least six,
and for s=8 both are at least six. The determinant bounds in these
three rows are 21,31,34. The resultant degree is at most 56K+15*6
because Q has weight at most 8k+6. Using e_u at most three and e_g
at most six gives

    33 sum s <= 152N + 56K + 90 + 8(8K+30) + 5(8K+54)
                + 6(33*8-152).

The floor after division is 1861647. This final contradiction proves
the claimed bound without a restriction on the corrected cubic.

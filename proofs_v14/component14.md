# Differential cuts on individual components

These estimates use the v13 field, weight, agreement and height assumptions.
The numerical comparator at every agreement is the fixed 70.65 allowance.
The first result is an **unconditional support test**, including equations
with EW. The second gives a new sufficient condition on degrees of
individual occupied curves. The two estimates are alternatives.

## Four jet slots with a change of the second derivative

Assume the given R is linear in W, with total jet degree b between
10 and 30 and n=b-1. Work over the field of rational functions in X
over the algebraic closure of the constants. Optionally change slots by

    E_new = E + L(Y,Z),
    W_new = W + (L_X + Z L_Y + 2E L_Z)/3.

Here L has total degree at most two with rational-function coefficients.
Take L=0 for the direct support test. This is an invertible triangular
polynomial change over that field. The hypotheses on the original
equation are unchanged. It is the transformed polynomial, with the old
slots expressed in the new, whose support is tested below. We again
write E,W for the new slots. The change allows some terms including
Z squared times W in the original equation. No rational function of a
generic parameter is evaluated at a site.

Let u and l be integers between zero and b-2 and between zero and b-3,
respectively. Here u is a filtration parameter, independent of W degree.
For each monomial with exponents y,z,e,w in the four slots put

    T = y+z+e+w,    H = z+w,    C = e+2w,    J = z+2e+3w,
    a = 1 if L has degree two and H>0, else 0,
    d = max(4a, u times the indicator of z+e+w>0).

The support test is

    H <= 1,       J <= 5,
    T+l H+a <= b,       4T+u C+d <= 4b.                       (1)

In particular at b=10 with no change of slots, **every equation with
H<=1 and J<=5 qualifies**, with no other support restriction. In this
paragraph H counts only Z and W. E can occur in their coefficients.

Here are whole-list bounds at k=134920, A=178469. They apply to all
lower heights and larger agreements in the stated window.

| b | u | l | mass bound M | upper bound | slack |
|---|---|---|---|---|---|
| 10 | 0 | 0 | 417/4 | 257113843470182256 | 12535154597969473 |
| 21 | 0 | 18 | 413/4 | 258919157262431587 | 10729840805720142 |
| 27 | 25 | 0 | 1679/16 | 266682637578838334 | 2966360489313395 |
| 30 | 27 | 27 | 1637/16 | 262491338386272527 | 7157659681879202 |
| 30 | 28 | 25 | 291652/2793 | 267673699048850667 | 1975299019301062 |
| 30 | 28 | 27 | 289815/2989 | 249346276431378240 | 20302721636773489 |

The choice (u,l)=(b-2,b-3) works for every b from 10 through 30.
The verifier also prints the coordinatewise minimal pairs for this
test. A control at every such degree is

    R = Y^b + (E+Z^2)(W+4EZ/3) + Z

in the original slots. This has derivative weight five, true weight
bk and W coefficient E+Z squared that is coprime to the remaining
terms by reduction at E=-Z squared. The linear polynomial in W is
therefore irreducible. With L=Z squared the transformed equation is
Y^b+EW+Z, satisfying (1) at the indicated pair. The example checks
the scope of the change. These bounds do not require the existence
of a large list for a control.

## Filtration and leading coefficient

Write the new equation as R, with P=R_W. Set

    T0 = partial_X + Z partial_Y + 2(E-L) partial_Z + 3W partial_E,
    delta = P T0 - (T0 R) partial_W.

This derivation preserves R and is the original cleared derivation in
the new coordinates on R. Indeed the first three slots transform by
the chain rule and the last is determined by differentiating R on
P nonzero. Since P is independent of W, delta P = P T0 P.

Use the following cost-t exponent space on the quotient by R, obtained
by restricting all monomials satisfying

    H <= t,  J <= 3t,  T+l H <= nt,  4T+u C <= (4n-2u)t.          (2)

Each coordinate costs at most one. The increments of delta and the
costs of P and T0 P are at most one. Here are the termwise checks.
T0 raises H and J by at most one each, by the degree bound on L.
Applied to a term of R, it raises T+l H by at most a+l, and
4T+u C by at most d. Differentiation by W loses 1,3,1+l,4+2u
in the respective rows of (2). For a term of P the W subtraction
is already made. Its originating term has w=1, so a,d there allow
the largest possible increments of T0 on an arbitrary monomial.
This proves all four bounds.

Write F_i for the i-th iterate of delta/P on Y divided by i factorial.
The original first three digits after Y are Z, E-L and W-(T0 L)/3,
of costs at most 1,2,3. From i=3 on, N_i=P^(i-3) F_i satisfies

    (i+1)N_(i+1) = delta N_i - (i-3)(T0 P)N_i.

Hence N_i costs at most i. Padding by powers of P puts the digits
through i over one denominator, all at cost at most i+1.
The relevant indices are less than p.

For a ring of dimension j the mass is j factorial times the leading
coefficient of its filtered restriction dimensions. We use the
filtered cut and length accounting of v12 flow.md. The rational
inequalities in (2) give a finitely generated cone filtration as
in v11 chart.md. Here is an explicit upper bound on the mass of R.
Subtract from the count of input monomials the cofactor count with
the four right sides reduced by 1,5,b,4b respectively. Multiplication
by R injects these cofactors into the kernel by (1).

At unit scale the horizontal region is

    Omega = {z,e,w >= 0, z+w <= 1, z+2e+3w <= 3}.

Its volume is 5/12 by integration in e over the unit z,w triangle.
The available height in y is the minimum f of the two functions

    n-z-e-w-l(z+w),      n-z-e-w-u(2+e+2w)/4.

Both are nonnegative at every vertex of Omega and hence throughout.
For each horizontal exponent inside the reduced caps the cofactor
subtraction leaves at most b positions in y, as both bounds drop
by b exactly. The resulting mass contribution is at most 5b/2.

For an affine triangle in z,e,w let I be the integral of f pulled
back to the standard triangle of area 1/2 by its three vertices.
The full upper bound is

    M = 5b/2 + 15 I((0,3/2,0),(1,1,0),(0,0,1))
               + 6 I((1,0,0),(1,1,0),(0,0,1)).                 (3)

Indeed the five removed J layers each approach the first triangle.
Summing over z,w uses density one half, because z+3w has prescribed
parity and e is then determined. The removed H layer approaches the
second triangle, at density one in e,w. Their intersection has only
linearly many horizontal exponents for dilation t, hence contributes
zero to the cubic coefficient. These assertions follow directly by
dividing by t cubed, scaling the two free coordinates by 1/t and
taking the Riemann sums. For parity one may use pairs of consecutive z
values, with at most one extra value per w. Thus the coefficients in
(3) are exact after the mass normalization by six.

For the integral, add the integral of the first height to that of
the negative part min(0,g) of the second minus the first. If g has
ordered vertex values x<=y<=z with x<0<=y, its contribution is
x cubed divided by 6(y-x)(z-x), by cutting the negative triangle
at its two edge zeros. With y<0<z subtract the corresponding positive
triangle z cubed divided by 6(z-x)(z-y) from (x+y+z)/6. Same-sign
and boundary cases follow immediately. This is the rational
calculation in component14.py.

## Counting without transversality

Use D=1+n(k-2) in the **original** four slots, valid by v13 ram13.md.
Write a=k+1 in this paragraph. The whole-list price is

    prices.zero(b,k,A) + max(27 b D^2,
         b D (12 D + 3 n) + floor(M a(a+1)(a+2))).             (4)

The zero-separant count occurs only once. We use the alternatives
of v12 families.md with this common clearing degree. If the unused
digit F_a vanishes identically, the full-family argument gives the
first price. Otherwise reserve the proper-family price of the second
alternative for all positive-dimensional coefficient components.
The change of slots is an isomorphism on the generic jet space, so the
remaining points in this second case still correspond to isolated
solutions. It remains to prove the last term in (4).

On R, cut by N_a. Ignore surfaces inside P=0. Every stable surface
in this cut is a true family by the truncated Taylor argument since
bk<p, so contains no remaining point on the open chart. Each other
surface S has mass h and local length m. Summing mh gives at most
Ma. In the original ordinary degree filtration the sum of degrees
with lengths is at most bD<p, so m<p. At the generic point of S the
ring of R is regular of dimension one by P nonzero. Since S is
nonstable a uniformizer has unit delta derivative. Thus delta^m N_a
cuts S properly by the product rule and m<p. It contains the actual
points by differentiation at the indeterminate. The new curve masses
with local lengths sum to at most h(a+m).

Assign first every remaining point on a surface with m>=2 to one
such surface and then to one of its curves. On any curve of mass g,
one further proper hit bounds the assigned set by g N a/A, where
N denotes the domain size. Indeed v common hits give a Vandermonde
system on the last v Taylor digits at distinct nonzero displacements
from X. Eliminating those digits gives a further proper hit of cost
at most k-v+1 capturing fraction at least (A-v)/(N-v), as in v12
flow.md. Use v<=k for nonsingletons and k+1<=A to obtain the stated
bound. A singleton is covered since any nonconstant coordinate on a
curve costs one. As N<2A and 2a(a+m)<=m(a+1)(a+2) for m>=2, this
charge is at most mh(a+1)(a+2) per such surface.

All surfaces through any point left now have m=1 and are nonstable.
Use the cuts N_a and delta N_a there. Assign each point just once to
a curve of this intersection. At its generic prime the sum of local
curve lengths from the containing surfaces is the length j modulo
the two cuts. This is the local length formula of v13 curve13.md,
applied only where no stable or thicker surface is present. Equivalently
the first quotient in the regular local ring is one-dimensional
Cohen-Macaulay, and the second cut misses its minimal primes.
Lengths add by prime filtration since the kernel and cokernel lengths
cancel on the finite-length factors. If j>=2 use the proper-hit
charge above, bounded by jg(a+2). If j=1 then delta squared applied
to N_a cuts properly at cost a+2, or its vanishing makes the local
prime generated by the two cuts stable. In the latter case contraction
gives a true curve and no isolated points. In either case this uses
at most h(a+1)(a+2) per simple surface after summing the available
lengths. Together the charges are at most Ma(a+1)(a+2) as claimed.

## A smaller local witness from the projected curve

Return to v13 curve13.md and its individual occupied nonstable curves
on the chart P nonzero. This result is independent of (1). It applies
to arbitrary W degree. Write C for one curve, and use one of two
ambient spaces.

* In general take C in R, set h to its ordinary degree there and M0=b.
* For linear W, project to Y,Z,E and take h to be the ordinary degree
  of the projected curve closure, M0=1. This projection is an
  isomorphism on P nonzero since W=V/P. The cleared derivation there
  is P times the sum of partial_X, Z partial_Y and 2E partial_Z,
  plus 3V partial_E. This holds even with EW present. It raises
  ordinary degree by at most n and intertwines the two derivations.

In the second case all local witnesses found in the three slots pull
back unchanged to the original chart. The total degree accounting
in v13 remains in its original filtration.

Let m be the least integer with (m+2)(m+3)>6h, and put

    j0 = floor(M0 m(m+n)/h).

Here m is nonnegative and 6h >= (m+1)(m+2). Thus j0 <= 6 M0 n and even j0+1 <= 5221 < p. Then a witness in the sense of v13, vanishing on C
with first delta derivative nonzero on C, has degree at most

    m + n j0                                                     (5)

with just the following possible exception. All polynomials in
Y,Z,E of degree at most m vanishing on C are multiples of one
irreducible polynomial Q in those three variables, and some surface
in the pullback of Q through C is stable under delta. In three
ambient slots this simply means Q divides delta Q. In four slots
the pullback is taken on R. This is an explicit local test on the
component. The exceptional situation remains possible.

**Proof.** The rank of the space of polynomials of degree at most m
on a curve of degree h is at most h(m+1). To see this take m+1 general
hyperplanes on its projective closure with disjoint sections, each
of length h. A nonzero restriction of degree m cannot vanish on all
of them, since its projective zero scheme has length mh by multiplication
in the homogeneous coordinate ring. Evaluating homogeneous forms of
degree m into the corresponding line bundles on these finite sections
thus proves the rank bound. The hyperplanes may be chosen over a purely
transcendental extension and the rank is unchanged. No separability of
a coordinate projection is needed. As binom(m+3,3)>h(m+1), a relation in
Y,Z,E exists. Take an irreducible factor Q that vanishes on C.

First suppose no stable surface of Q contains C. In the local ring of
the ambient space at C, the cuts Q and delta Q intersect properly.
In three slots this follows from irreducibility. In four slots, any
surface under consideration in R cut by Q projects dominantly onto
Q=0. In fact its generic W is algebraic over the projected field
since P is nonzero there, so the projected dimension is two. After
passing to the field of the plane hypersurface Q, the remaining
equation in W has simple roots on P nonzero. Thus the Q cut has
length one on each such surface. If delta Q vanished generically there,
Q would generate the localized prime and the surface would be stable.

The local length j modulo the two cuts consequently satisfies

    h j <= M0 m(m+n).

For the local version, intersect first with Q and then with delta Q
on just those surfaces through C. Each is cut properly at the second
step, and the same length formula used for (4) applies. Other surfaces
where properness fails need not be cut. Choose a regular function t
vanishing on C with delta t a unit at its generic point by nonstability.
In the local ring, t^j belongs to the ideal of Q and delta Q, since a
local ring of length j has maximal ideal with j-th power zero.
Applying delta^j yields the unit j! (delta t)^j modulo the prime.
Consequently some derivative through index j+1 of Q is nonzero on C.
The preceding derivative gives (5). This argument uses no derivatives
of order at least p.

It remains to justify the form of the exception. If every irreducible
choice has a stable surface through C, two distinct choices Q1,Q2 would
give two such primes. Modulo the sum of these primes the two relations
are zero. In the local ring at C their common cut has length at most
M0 m squared divided by h, by the same proper-cut argument. In four
slots properness here follows from dominance onto Q1=0, which is not
contained in Q2=0. The sum of the two stable primes is a proper stable
ideal containing this cut. The power argument with t now contradicts
its stability, since the length is at most j0<p. Thus there is only
one possible irreducible factor vanishing on C. Primality gives the
stated divisibility for every relation of the indicated degree.

## Exact scope of the component test

Let d be the corresponding sufficient ordinary witness degree in
v13 curve13.md. When h<=d the original plane projection lemma applies
directly in the chosen ambient space, since d<p. For larger h the
following endpoints suffice if the stated exception is excluded on
each occupied curve that needs (5). Each bound on h is per curve.
There is no assumption in the first result (4) about this table.

| b | ambient choice | d | sufficient h |
|---|---|---|---|
|10|general|4536|2664666|
|10|linear W projection|18206|54930978|
|14|general|1529|28496|
|20|linear W projection|1995|591261|
|30|linear W projection|533|21780|
|30|three-slot cone, weight four|86249|1234889334|
|30|three-slot cone, weight five|43908|318813571|

The last two rows use the v13 three-slot cone price and require
absence of EW. The verifier computes d at the largest height and
smallest agreement and tests (5) at the lowest h in each bin

    (m+1)(m+2) <= 6h < (m+2)(m+3),

where the length estimate is largest. The full-list comparison for
a fixed d extends by monotonicity. For example, a projected curve
in the b=30 linear case with h=21780 uses m=359 and j0=6, costing
at most 533. The condition need only be tested on the curves with
assigned isolated points. A union is charged once through the
original sum of degrees or masses in v13. No general h cutoff or
exclusion of invariant surfaces is deduced here.

Run component14.py with the local copies of the v13 helpers.
The script checks the transition bounds, volumes, incidence and
characteristic inequalities, and schedule comparisons exactly.

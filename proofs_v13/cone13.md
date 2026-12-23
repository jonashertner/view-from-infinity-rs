# Linear W without EW. The sharp raw increment polytope

Take the README parameters and the moving-evaluation and filtered-cut
lemmas of v12 flow.md. The following whole-list estimates apply when

    R = P(X,Y,Z) W - V(X,Y,Z,E),     P nonzero,    r = 4 or 5

with r a ceiling on derivative weight. Thus no E occurs in the W
coefficient. Write n=b-1 and m=r-2. At the largest k and smallest A
the uniform b=11, r=5 upper bound is **251633051431967449**, leaving
18015946636184280 of the fixed allowance.

## The cost filtration

Use coordinates Y,Z,E and the derivation

    delta = P partial_X + P Z partial_Y + 2P E partial_Z + 3V partial_E.

Write (y,z,e) for exponents and T=y+z+e, J=z+2e. The raw cost-one
polytope is the nonnegative part of

    T <= n,     J <= m,     e <= 1.                             (1)

The last inequality is essential when r=5. Even though J permits an
increase of 3, the V derivative increases e by at most 1 because V has
E degree at most 2. The other three summands increase e by at most 1.
The T and J inequalities follow by adding exponents and subtracting
the differentiated index. The same bounds hold for multiplication by
P and by (delta P)/P, since the latter is
P_X + Z P_Y + 2E P_Z. The cost-t space uses the t-fold dilation.

Here are the precise rules allowing the other polytopes below to be
substituted. Use intersections of finitely many rational inequalities
with nonnegative normal vectors and positive right sides, bounded
and containing a neighborhood of zero in the nonnegative octant.
Retain the T bound, allow cost at most one for each signed increment
of delta, P and (delta P)/P, and require costs at most 1,1,2 on Y,Z,E.
Each defining weighted degree is additive under products over the
rational function field, so deleting factors preserves upper bounds.

Indeed, writing D0=delta/P in the localization, the Taylor numerators
of v12 flow.md obey

    N_i = P^(i-2) D0^i Y / i!,     N_2 = E,
    (i+1) N_(i+1) = delta N_i - (i-2) ((delta P)/P) N_i.

The indicated costs imply cost at most i for these numerators through
k+1 and at most i+1 for all digits through i with one common denominator.
The separant is P and its identically zero part costs prices.zero once.
Use D=n(k+1) and let M be six times the cost-one volume. The price is

    prices.zero + max(27D^2,
        9D^2 + 3D(D+n) + floor(M(k+1)(k+2)(k+3))).              (2)

For clarity, the two alternatives in v12 flow.md are the zero and
nonzero polynomial cases for N_(k+1). In the second, remove true
surfaces and curves using the moving-evaluation lemma. The product F
of distinct remaining numerator factors away from P has cost at most
k+1. Its first two delta derivatives have costs at most k+2 and k+3.
The first cuts F properly by the stable-prime lemma. The filtered
length argument therefore charges at most M(k+1)(k+2) curve mass
with multiplicity. The second derivative cuts properly at cost k+3,
or length one forces stability, or length at least two pays for a
further proper hit at factor N(k+1)/A < 2(k+3). Even if E has cost
two, every curve has mass at least 1/2 by the powers of a nonconstant
coordinate, sufficient for the singleton charge. Thus the isolated
part and all previously removed parts have (2) as an upper
bound. All jet coordinates use the indeterminate X.

## Volume and extremizers

At J=u use e from 0 to min(1,u/2) and y from 0 to n-u+e.
There is no clipping since n>=m. Integration gives

    M4 = 6n-6,      M5 = 12n-18.

In the worst corner k=134920, A=178469 the last successful and first
failing raw comparisons are as follows.

|r|b|M|price|signed slack|
|---|---|---|---|---|
|4|20|108|268599997024164454|1049001043987275|
|4|21|114|283574894088768990|-13925896020617261|
|5|11|102|251633051431967449|18015946636184280|
|5|12|114|281343698255963518|-11694700187811789|

For sharpness of the **raw increment method**, require uniform validity
of the one-step inequalities for all monomials under delta, including
coefficient differentiation. Even a single permitted irreducible
example forces the whole polytope (1). Take

    V=1,     P=sum_{j=0}^{m-1} Y^(n-j) Z^j.

The equation PW-1 is primitive and linear in W, hence irreducible,
and satisfies the exact caps b,r and true weight at most bk.
On X,Y,Z the images under delta are P, PZ, 2PE. Comparing each
output exponent with its input forces, simultaneously,

    (n,0,0),   (n-m,m,0),   (n-1,0,1),   (n-m+1,m-2,1).

The last two coincide if m=2. On the plane T=n these are precisely
the lifts of the corners of z+2e<=m, e<=1 in the nonnegative quadrant.
Convexity followed by decreasing y forces all of (1). This proves
minimal volume within the specified filtration rules. It does not
assert sharpness for actual iterates, factor cancellations or lists.

## Restrictions allowing larger b

For an integer 0<=c<m and integer lambda>=0 with
lambda(m-c)<=n-m, impose on each monomial of R, of jet degree B
and derivative weight j,

    B + lambda max(0,j-2-c) <= b.                              (3)

Add T+lambda J<=n+lambda c to (1). All delta increments from this
monomial have T at most B-1 and J at most j-2, even for the Z and E
transport terms from P. The multiplication increments satisfy the
same bounds. The parameter condition ensures unit costs for the
coordinates and no clipping of the allowed y interval. Its length
drops by lambda max(0,u-c) on the section J=u. The savings in M per
unit lambda are six times the integral of
max(0,u-c) min(1,u/2) from 0 to m. In order of c from zero they are

    r=4   8, 5/2
    r=5   23, 23/2, 3.

The largest successful b in these respective schedules through b=30
are (30,30) and (23,18,14). The script prints the least sufficient
lambda at every b beyond the raw ceiling. In particular for r=4 and
b=30 it suffices that all weight-four terms have jet degree at most 5
with lower weights unrestricted (c=1, lambda=25). For r=5 and b=12
it suffices that every weight-five term has jet degree at most 10
(c=2, lambda=2).

A second option assumes P independent of Z and V at most linear in E.
Replace the last two bounds in (1) by v z+u e<=q, where (v,u,q)
comes from the next table. Require also v z<=q on the coefficient of
E in V. Transport contributes at most max(v,u-v), terms of V without
E contribute at most vr-u, and its E terms at most q. These are
all at most q, and u<=2q handles the seed E. On the triangle of
allowed (z,e), the average y length is n-q/(3v)-q/(3u), so

    M = q^2 (3nuv-q(v+u)) / (uv)^2.

|r|v|u|q|max Z degree in V_E|last b covered|price there|
|---|---|---|---|---|---|---|
|4|1|3|2|2|28|261879584777791105|
|4|2|5|3|1|30|193544475119543762|
|5|1|4|3|3|18|263938445131445982|
|5|1|3|2|2|28|261879584777791105|

All schedules are alternatives on the fixed equation. Their prices
increase with k and do not increase with A. The code verifies each
transition on the entire allowed support and checks the normalized
volumes independently by third differences of lattice counts on
integral dilations.

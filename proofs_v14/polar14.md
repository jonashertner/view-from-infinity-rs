# Quadratic polar identities on the zero affine branch

Use the degree-ten linear W case of v13 lin13.md with EW coefficient
F of exact Y degree eight. Use the support there for top horizontal
degree two and capped orders s through eight. Adopt zero13.md on the
branch U=0. In particular B,C,D,G are the coefficients of Z E^2,
Z^3 E, Z^5, Z^2 W respectively, with Y degree bounds
4,3,1,5. Subscripts below denote Hasse derivatives in Y. Work by
contradiction with a list exceeding the maximum of the preceding
whole-list prices and the pair14 price. This gives

    B4 + 2 C3 = 0,     3 B3 + 8 C2 + 18 D1 = 0.

The following arguments apply independently of the factor pattern of F.

## Five polynomial identities

Let c=C3, d=D1. In particular these are polynomials in X alone. The
five rows in polar14.py, array rels, vanish identically in X,Y.
Each row represents the sum of the products of the two tagged polars
times the displayed multiplier. Two useful rows read

    3c (B2 - 2D) + 4(C2 + 2d)(C2 + 3d) = 0,
    3c (C1 + 3D) = C2(C2 + 3d).

For the proof give polar j in horizontal column q weight
10 minus the horizontal degree minus j. Every product within a row
has the same weight w. Its X degree is at most wk+10 by true weight,
since each factor has derivative charge five. At each site translate
X by x and Y by the word value and use the physical linear equations
of lin13.md to express each coefficient of X order below s as a
linear form in free entries. Include the earlier linear identities
and all their translates. Substituting these forms into each product
and collecting commutative monomials gives lower orders for the
entire polynomial in the translated Y. Here are the rows in order.

    w    lower orders at s=0 through 8
    6    000011234
    8    000112345
    8    000122345
    8    000122345
   10    001223456

The functions norm, form, mm, check_rel implement this finite
certificate modulo 2130706433. Lower orders on every translated
coefficient apply to every untranslated coefficient since translation
is invertible over the constant field. If any coefficient is nonzero,
summing orders on that coefficient gives

    sum s <= (7-w/2) N + wk + 10 <= 1873498.

This meets the pair14 limit 1877160 even at the hardest endpoint.

## A common rational center

Suppose c is nonzero. Over the rational function field define u by
C2 + 3d = 3c(Y-u), and put z=Y-u. Write

    P = C1 + 3D,     T = B2 + 4 C1 + 10D.

The two rows above give P=C2 z and B2-2D=-4(C2+2d)z,
so T=-8dz and P-3T/8=3c z^2.
The last row of rels at u further gives

    c B(u) = d (B1(u) + 10 C(u)).

Indeed C2(u)=-3d, C1(u)=-3D(u) and B2(u)=2D(u).
Thus if d vanishes identically the center is a rational root of B.

Write u=M/L in lowest terms with L nonzero. Define e as the
maximum of deg L and (deg M minus k), ignoring zero M. By Gauss's
lemma c/L^2 and d/L are polynomials. This follows by taking primitive powers
of LY-M in the identities for P-3T/8 and T. Their respective
degree bounds are 3k+5-2e and 4k+5-e, because these products
have weighted degrees at most 5k+5 with Y weight k and the
weighted degree of LY-M is k+e. Omit the second bound if d=0.

Let m be one if LY-M is zero at the site and its word value, zero
otherwise. At m=1 the denominator is a unit by coprimality, so the
local charges for the two quotients are the orders of c,d. At m=0
evaluate the two identities at the word value. The primitive factor
is now a unit, giving the minimum of the P,T orders as a lower bound for the first
quotient and the T order for the second. For d=0 use T=0 as an
additional identity in the local system and charge only the P order
at m=0. The verifier computes the following valid lower bounds.

    m=1    000011112    001111222
    m=0    000111233    000111233
    m=0 when d=0    001112233

## Adaptive lengths

Exclude at most one polynomial equal to u. At every remaining member
there are at most k+e hits with m=1 by substitution in LY-M.
Use length H-gm, giving hit length at least HA-g(k+e). Use pair14
with the same two caps at both lengths. Its price includes this
possible deletion. For length h let J and J' be the input and
cofactor ranks and use the local cost

    J(h) - J'(h-s) + sample(1020,0,0,h-1020).

The last term covers the low degree correction regardless of the
cofactor. High homogeneous degrees have exact ranks by pair14.md.
Use the pair14 fee of 200 times the larger of the two cofactor
backward slopes at the full lengths. Convexity of the cofactor rank
pays for the total order excess above the cap of at most 200.
Write n and b for the common count
and adjusted degree differences.

For the two local charges x,y above, cert checks all 18 states for

    r cost <= q + i x + j y,      2i+j >= rng.

Use (H,g,r,q,i,j) equal to

    (1879,81,1,545592416839,38748191815,22455792185)  when d is nonzero
    (1854,52,2,1186271311229,77923564341,0)           when d is zero.

Summing pays for e. The sufficient strict inequality is

    r(n(HA-gk) - bk - fee) - Nq - i(3k+5) - j(4k+5) > 0.

It decreases with k. This is one whole-list test at a given
equation, with no summation of costs from different equations.

| A | Last h when c,d nonzero | Last h when c nonzero and d zero |
|---|---|---|
|178808|3849|3267|
|178779|3849|3228|
|178759|3849|3201|
|178740|3849|3175|
|178469|3527|2812|

## Vanishing cubic coefficient

If c=0 the two displayed quadratic equations force C2=-3d, and the linear
identity then forces B3=2d. When d also vanishes there is an
additional dichotomy. Put M0=3B2+2C1 and J0=3B1+4C. The
weight-six and first weight-eight rows reduce to

    4 F8 J0 = F7 M0,     15 G5 J0 = 6 G4 M0.

Thus if M0 is nonzero the means satisfy 5 G5 F7 = 8 G4 F8.
If M0 is zero then J0 is zero since F8 is nonzero. Three times
the final row reduces to 4(C1+3D)(C1+27D)=0. Only C1=-3D
needs to be retained. Indeed if C1=-27D with D nonzero, the
orders of D dominate both its own row and the row for C1+3D.
The function flat verifies s at most two plus twice that order.
This gives sum s at most 2N+10k+10, within the pair14 cutoff.
Consequently the M0=0 branch has B2=2D as well.
The function flat_checks verifies the restricted forms on all pairs
of basis vectors, sufficient by quadratic homogeneity and odd characteristic.

## Eliminating nonzero M0 whenever c=d=0

M0 is constant in Y since B3=C2=0. If both M0 and D are
nonzero, use their order rows 000111233 and 011112223. At
every site s is at most two plus the sum of the two orders.
Both X degrees are at most 5k+5, so the sum of s is at most
2N+10k+10. Thus a nonzero M0 requires D=0.

Now the last quadratic relation reduces to C1(B2+2C1)=0.
If C1 is zero, the M0 row improves to 000112233 and s is at
most two plus twice the M0 order. This gives the same contradiction.
Otherwise B2+2C1=0. The orders of M0 and J0 are at least
001111233 and 001112334, evaluating J0 at the word. Let m be
one where F7 at the word vanishes and zero elsewhere. At m=0
the identity 4 F8 J0=F7 M0 implies that M0 has at least the
order of J0. A member f has at most k+5 hits with m=1 after
excluding at most one f, since F7 has leading coefficient 8F8
and weight at most k+5.

Use H=1872 and g=54. With v the M0 lower order, raised to the
maximum with the J0 row for m=0, all states satisfy

    cost <= 505778925883 + 59085493379 v.

Substituting hit length at least HA-g(k+5) and total v at most
5k+5 gives strict slack 420144165177531 even at the hardest
endpoint. Thus M0=0 in every case with c=d=0.

## A second square on the same branch

Now B2=2D, C1=-3D and 3B1=-4C. These make 9DB-2C^2
constant in Y by differentiation, since its degree is below the
characteristic. The order rows at the word for D,C,B are
011112223, 011122334 and 011223345 respectively. Hence
twice s is at most eight plus the order of this polynomial.
Its X degree is at most 12k+10. If nonzero it forces

    2 sum s <= 8N + 12k + 10 <= 2 times the pair14 limit.

Consequently 9DB=2C^2. If D=0 then C=0 and B is independent
of Y. Its row gives s at most three plus its order. The degree
bound 7k+5 implies B=0 by the rank cutoff.

Otherwise C=-3D(Y-u) for a rational u, and B=2D(Y-u)^2.
Use the same primitive LY-M notation for this new u. Then
D/L^2 has degree at most 5k+5-2e by the bound on B. At
m=1 charge its order by the D row, and at m=0 by the B row.
Use the preceding adaptive certificate with

    (H,g,r,q,i,j) = (1897,74,1,568269774956,39441886077,0).

In the strict inequality replace the term i(3k+5) by i(5k+5).
For the agreements in the table above the endpoints are respectively
3757, 3720, 3694, 3670 and 3322. The function endpoint takes
the agreement and a second argument 2 for this test, 1 for c
nonzero and d zero, and 0 for both nonzero. Neither the case
B=C=D=0 nor c=0 with d nonzero has a new full height cutoff here.

## Two alternatives for c zero and d nonzero

There is a further reduction even on this last branch. Since C2=-3d
and B3=2d, both of the following are constant in Y.

    R1 = 3B2 + 4C1 + 6D,     R2 = B2 + 2C1 + 6D.

The function fork verifies the order rows 000111233 and 000112223.
At every site s is at most two plus their sum. If both are nonzero,
the upper bound 2N+10k+10 again applies. Thus R1 or R2 vanishes.
Substitution in the weight ten row gives the following factorizations.

    R1 = 0    implies    9d(B1+10C) = 2(C1+3D)(C1+42D).
    R2 = 0    implies    d(B1+10C) = 6D(C1+2D).

The script verifies the residual quadratic forms by evaluation at
three values of each indeterminate, since both individual degrees
are at most two. No assumption that the two alternatives are
disjoint is needed.

# A triple root at the rational center

Use the linear W decic reduction in v13 lin13.md with actual derivative
charge five and F the coefficient of EW, of Y degree eight. Let B,C,D,G
be the coefficients of ZE squared, Z cubed times E, Z to the fifth,
and Z squared times W, respectively. Here ZE squared means Z times
the square of E. Subscripts are Hasse derivatives in Y. Write

    U = B4 + 2 C3,     H = F6 + G5 - C4.

Suppose U is nonzero. For every height and threshold in the brief, if
the list exceeds the maximum of the inherited linear price and v14
pair and tune prices then F has a root of multiplicity at least three
in L(X). This excludes every pattern with only simple and double
roots in this branch. The argument imposes no separant equality count.

## The first five identities and the two centers

The top horizontal degree is two. Write s for the physical order
capped at eight. A sum at most 1878363 suffices at the largest k
and smallest A by tune14, and therefore throughout the range. Use
the initial resultant test of sq13.md. Its hypotheses hold here
independently of the factorization of F. In particular the polar P8
gives B5+2 C4=0, U has slope 5 B5+8 C4 = -2 C4 and H has leading
coefficient 28 F8. The resultant test bounds the sum by 1858106
for constant nonzero U and by 1858111 if U is linear and coprime
to H. Thus U is linear with root u=M/L in lowest terms, H(u)=0
and B5 is nonzero. Here and below L in a denominator denotes the
polynomial denominator of u. The primitive linear factor LY-M divides
H of weight at most 2k+5, leaving a factor of weight at least k.
Consequently deg M <= k+5 and deg L <= 5. Skip the zeros of L at
cost at most 40 in the sum of s.

The two cases are F7(u) nonzero and zero, since H'=7 F7. These are
the simple and double cases for H. In each use precisely the first
five identities of the corresponding sq13 chain after P8, U(u)=0
and H(u)=0. The program rechecks their costs with the uniform cutoff.
No subsequent conclusion of those chains is assumed.

## Local equations over series

A coordinate z such as B2 is the indicated Y derivative of the
coefficient of the horizontal monomial q, evaluated at u. Put
w(z)=10-|q|-j for derivative index j, using ordinary total degree
for |q|. A product of d coordinates with weight sum w, multiplied
by L to power w, has polynomial degree at most w(k+5)+5d. Indeed
the term with Y exponent i before differentiation costs at most
(10-|q|-i)k+5 and evaluation after differentiation contributes
M to power i-j and L to power 10-|q|-i in the numerator.
Each trial below has a common d and w over all its terms.

At a remaining site make the invertible local change f=u+lambda g,
where lambda is 1 at a match of u with the received word and is
u(x)-w_x otherwise. Thus the received value for g is zero or
minus one. The change on all free Taylor slots is affine invertible
over the local series ring. This includes the fourth free slot
because transferring the jets of u back to x recovers u(x) modulo
the fourth power of the local parameter t. The physical order
is preserved. Since q has maximal derivative charge, lowering a
different horizontal monomial cannot contribute to q. Consequently
z transforms by the factor lambda to power 10-w(z) and the trial
transforms by the common unit lambda to power 10d-w.

Use the physical linear system of sq13.trans with all earlier
identities appended. In these rows the coefficient evaluating
a derivative j at the center, on column (a,i,q) of order a below
s and Y displacement degree i at least j, is

    binom(i,j) m^(i-j)

where m is zero at a match and one otherwise, with zeroth powers
equal to one. Reduction over the prime field expresses each probe
as a linear form in independent variables.

For a simultaneous product test, form one vector of truncated
series of coordinate values for each free variable in the linear
system. Enlarge their span to the module over the local series
ring modulo t to power s. This retains every feasible tuple. The
routine basis performs elimination using the lexicographically first
position (order,coordinate) of each vector. For a given leading
coordinate, store a normalized pivot of least order seen. On
encountering a lower order replace the pivot and reduce the old
pivot. Otherwise subtract a scalar times a nonnegative shift of
the stored pivot. These operations preserve the generated module
and cancellation strictly advances the leading position. There
are only finitely many pivot decreases. Add independent tails
of order s to every coordinate, also when s=0. Substitution with
formal independent multipliers now covers all possible lifts.
The convolution mm collects equal commutative monomials through
orders strictly below min(13,2s+1). Vanishing there as polynomials
in the multipliers persists when the multipliers are series, so
the computed minimum is a valid lower bound even for a product
whose order exceeds s.

## Certificates and elimination

For each trial assumed nonzero, the charges in order are C4,
F8, the match indicator, F7 at u in the simple case only, and
the trial. Their global bounds in the same order are

    2K+5, 5, K+5+N-A, [K+10], w(K+5)+5d.

For the match charge choose a list member different from u. At
its hits where the center matches, Lf-M has a zero, and the
remaining sites number at most N-A. All other charges use the
degree bounds above. For each of the 18 combinations of s and
match state, the verifier checks that scale times s is bounded
by a constant plus a nonnegative linear combination of the
local lower bounds. Sum the inequality, use N copies of the
constant, divide down by scale and add 40. The resulting upper
bounds contradict the necessary order sum, forcing the trials
to vanish.

| Case | Number of trials | Largest upper bound |
|---|---:|---:|
| Double, quadratic | 27 | 1877452 |
| Simple, linear | 1 | 1865877 |
| Simple, cubic | 66 | 1877466 |

The simple linear trial is 11 B2+13 C1+17 G2. Append it to the
physical systems before the cubic checks. The complete lists of
coefficients and integer inequalities are DOUBLE and SIMPLE in
split15.py.

To check the consequences, over an algebraic extension choose
rho with rho squared equal to F8 divided by B5. Replace each z
by rho to power w(z) times z divided by F8. All trials are
homogeneous in both gradings and F8 and B5 are now one. For
a simple center append an inverse variable with F7 inv=1 after
scaling. The routine eliminate inserts the equations as rows,
multiplies stored equations of degree at most two by individual
variables for up to six rounds and uses linear elimination through
degree three. The integer monomial key stores degree above the
three-bit exponents, so there is no carry. If the row span contains
a pure positive power, the underlying variable vanishes in a
field and can itself be inserted. Only consequences of the system
are used. Both cases give zero for B0,B1,F0,F1,F2,G0,G1.
Undoing the nonzero scalings gives F(u)=F1(u)=F2(u)=0, as claimed.
All differentiation indices are at most ten, products use at most
three factors and even 24(K+5)+15 is below the characteristic.

# Sharpness of clearing by the separant

This concerns generic Taylor coordinates before imposing the
polynomial-solution ideal. It applies even with one actual member
and many sites of high physical order. It is not a counterexample
to any list bound.

Use the README field, parameters and Hasse coordinates. For every b
from 5 through 30 put n=b-1 and

    R = Y^n (W-Y) + C H,
    H = (1+E)W - Z                    if u=1,
    H = W^u + W - Z                   if u=2 or 3.

Take C=1 or choose M distinct sites (M=A or M=N) and set C equal
to their monic root polynomial to the power s=floor((b-max(2,u))k/M).
The exact jet caps are (b,r,c,u) with (r,c)=(5,3),(6,4),(9,6),
respectively, and true weight bk since the lower part costs at most
deg(C)+max(2,u)k. The equation is primitive and irreducible even
over the algebraic closure of the rational function field since
one can solve for Z with constant nonzero slope -C. With word zero,
f=0 is a genuine solution with separant C, nonzero as a polynomial.
At each selected site the physical order is exactly s. Indeed s<n,
the Y^n term starts at order at least n, and H at order zero has a
nonzero coefficient of the free first jet. At b=30, k=134920 and
M=178808 we obtain orders 21,21,20 for u=1,2,3.

Let P=R_W, T=partial_X+Z partial_Y+2E partial_Z+3W partial_E,
J=T R and delta=P T-J partial_W. Write D=delta/P on R and
F_i=D^i Y divided by i factorial. All assertions hold through
i=k+3. These are the **least nonnegative** exponents q for which
N_i=P^q F_i is polynomial in the specified coordinates, starting
at the first indicated i.

| Ring of numerators | First i | q |
|---|---:|---:|
| Four coordinates modulo R, u=1 | 4 | i-3 |
| Four coordinates modulo R, u=2,3 | 4 | 2i-7 |
| Three coordinates Y,Z,E after solving W, u=1 | 3 | 2i-5 |

At those exponents the least total jet degree of the numerator is
**1+nq** in every row. The linear four-coordinate bound is universal
for linear W degree, including EW. Thus on this chart the common
degree through the unused digit k+1 can be reduced to 1+n(k-2)
including padding. This argument alone gives no corresponding gain
in W degrees two or three.

## Four coordinates

Start with q=1, N_4=-J/4. In linear W degree, P is independent
of W and delta P=P T P. Thus

    (i+1) N_(i+1) = delta N_i - q (T P) N_i,

increasing q by one. For the examples reduce in the coordinate ring
by P, where E=-1-Y^n/C and Z=-Y^b/C, leaving Y,W free.
These substitutions commute with partial_W. Here J is quadratic
in W with top coefficient 3C and T P has linear coefficient 3C.
Consequently the reduced N_i has W degree i-2. Its leading coefficient
is multiplied at each step by -3C(2i-5)/(i+1), never zero.

In W degree two or three the recurrence is

    (i+1) N_(i+1) = P delta N_i - q (delta P) N_i,

increasing q by two. On eliminating Z the ring is polynomial in Y,E,W.
Now P=Y^n+C(1+u W^(u-1)). Every irreducible factor of P avoids
P_W=C u(u-1) W^(u-2) and also J, because J has E coefficient -2C
and the eliminated Z is independent of E. Modulo any such factor,
delta P reduces to -J P_W. The initial N_4 and every multiplier
q J P_W/(i+1) are nonzero there.

## Three coordinates in the linear case

Write V=Y^b+CZ, so W=V/P. Use
D=partial_X+Z partial_Y+2E partial_Z+3(V/P) partial_E.
Start with N_3=V and q=1. The recurrence

    (i+1) N_(i+1) = P^2 D N_i - q (P D P) N_i

increases q by two. Modulo the prime P in this polynomial ring it
reduces to multiplication by -3q C V/(i+1), nonzero since V has
nonzero Z coefficient.

## Numerator degree, including reduction modulo R

In four coordinates delta raises total degree by at most n, T preserves
the filtration and P has degree n. In three coordinates P^2 D raises
degree by at most 2n. Thus each recurrence gives the upper bound 1+nq.
The universal linear bound follows also if P has degree less than n.
For sharpness in the examples take highest allowed homogeneous parts.
The top equation is Y^n(W-Y) and the top separant is Y^n. On the
component W=Y, division by Y^n gives the leading derivation

    D0 = Z partial_Y + 2E partial_Z + 3Y partial_E.

Indeed the top of J restricted to W=Y is -Y^n Z, so the leading
derivation sends W to Z as required. On the three-coordinate chart
the same assertion follows from top V=Y^b. Differentiation in X
contributes nothing to these top terms, all constant in X.
Restricting the homogeneous recurrence gives for the top of N_i

    Y^(nq) D0^i Y / i!.

This holds initially from F_3 or F_4 and by the product rule at each
step, the derivative of Y^(nq) cancelling the q term. As D0^3 Y=6Y,
the result is nonzero. Any nonzero multiple of R has leading form
divisible by W-Y. Hence no reduction modulo R can erase this term.

All earlier digits have strictly smaller pole powers. Thus even a
linear combination with rational-function coefficients and nonzero
last coefficient needs the last denominator power. More precisely,
the examples have polynomial coordinate rings, and in each case
the numerator is coprime to P by the reductions above. Any
polynomial clearing factor is therefore divisible by P^q in that
ring. This is a divisibility assertion, not a lower bound on the
degree of an arbitrary multiple represented modulo R.

For a Taylor hit cut through digit t, with t at least the first
index of its row, the cleared numerator at exponent q for digit t
also has degree exactly 1+nq. Indeed after restriction the top
combination is

    Y^(nq) sum_(i=0)^t (x-X)^i D0^i Y / i!.

The word term has smaller degree in the jet variables. The displayed
sum is nonzero by comparing the power t of X, since the site x is
constant, X is indeterminate, and D0^t Y is a nonzero linear form
independent of X. This shows why a uniform primitive-part saving at
the separant cannot work for the nonlinear examples. Other filtrations,
different clearing multiples, extra equations on true jets, or
cancellation after restriction to a chosen component are not ruled out.

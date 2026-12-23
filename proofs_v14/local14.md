# Theorem A. Physical derivatives and two limits on their use

Use the v13 field, degree and agreement conventions. At a site x
with word value a, put t=X-x and denote the following substitution
on polynomials by a tilde.

    X = x+t,      Y = a+tZ-t^2 E+t^3 W+t^4 eta.

Keep Z,E,W,eta independent. Let s be the **uncapped** t-order
of R tilde and p_x that of P tilde, where P is the W partial of R.
Use infinite order for zero and zero coefficients at negative indices.
A nonzero R stays nonzero by inverting t and solving for eta.

## Local and global bounds

The chain rule gives these exact identities, with R_j denoting the
ordinary partial in slot j and the tilde on the right applying to
the indicated partial.

    partial_eta(R tilde) = t^4 (R_Y tilde)
    partial_W  (R tilde) = P tilde + t^3 (R_Y tilde)
    partial_E  (R tilde) = R_E tilde - t^2 (R_Y tilde)
    partial_Z  (R tilde) = R_Z tilde + t (R_Y tilde).

Each left side is divisible by t^s. In particular

    p_x >= max(0,s-1).

Write J for the eta partial of the coefficient of t^s in R
tilde. The coefficient of t^(s-1) in P tilde equals minus J.
Thus p_x=s-1 holds exactly when J is nonzero. This requires
s at least four since the first line has a factor t^4. On equality
sites all the following leading terms are exact.

| Partial after substitution | Order | Leading coefficient |
|---|---|---|
| P | s-1 | -J |
| R_E | s-2 | J |
| R_Z | s-3 | -J |
| R_Y | s-4 | J |

These conclusions use no division by a derivative. At all other
sites p_x is at least s. With any downward cap, the lower bound
continues to hold with capped s. Equality with the capped value
minus one requires that the cap did not lower s.

For a polynomial f of degree at most k put P_f equal to P at its
third Hasse jet. Assume P_f is nonzero. At a hit, substitute the
three jet entries of f(x+t) into Z,E,W. There is a regular choice
of eta because f(x+t)-a-tZ+t^2 E-t^3 W vanishes modulo t^4
by the Hasse Taylor formula based at x+t. Thus ord_x P_f is at
least p_x. Every differentiated monomial loses weight k-3 or
disappears. The root bound gives

    sum over the hits of p_x <= deg P_f <= (b-1)k+3.

In particular if M_eta counts all sites with J nonzero, then

    sum over the hits of s <= (b-1)k+3 + number of equality hits
                           <= (b-1)k+3 + M_eta.
A solution with P_f zero needs separate treatment.
Neither the local identity nor the global sum requires common hits.

## The top jet layer can omit W with no degree saving

Fix any allowed k and any b from 5 to 30. Write (b-1)k+3=mN+r,
with 0<=r<N. Form P0 as the monic product of the N site factors
with multiplicity m, using multiplicity m+1 at r of them. Here m
is at least two. Take the zero word and

    R = Y^b + Y Z^4 + P0 W.

This polynomial is primitive and linear in W with nonzero scalar
leading coefficient over the rational function field, hence
irreducible. It has exact jet degree b, derivative charge four and
true weight bk. No degree-b jet term contains W. The zero solution
hits all sites and has P_f=P0 nonzero. The physical order is one
from t Z^5, and p_x is the chosen multiplicity at each site.
Thus both the X-degree and hit sum attain (b-1)k+3.

There is also a derivative-charge-five example with EW at every
production b from 6 to 30. Use

    R = Y^b + Y Z^5 + (P0 + Y^(b-3) E) W.

The leading W coefficient is coprime to the rest since the latter
is independent of E and P0 is a nonzero scalar over L(X).
Primitivity follows from the unit coefficient of Y^b.
The extra term has jet degree b-1. Its true weight is (b-1)k-5.
The chosen multiplicities are at most b-3 since
(b-1)134920+3 < (b-3)262144 for b>=6.
Consequently the extra term in P cannot lower p_x, and the
eta-free scalar coefficient of P tilde is still P0 on setting
Z,E,W,eta to zero. The zero solution achieves the same equality.

Both examples concern the top layer by **total jet degree**.
If all W-containing monomials instead have strictly smaller
true weight than bk, that different hypothesis does save degree.

## Equality can occur at every site

Let D be the monic domain polynomial of degree N. By the Chinese
remainder theorem choose B1,B2,B3 of degrees below 4N with residues
-t,t^2,-t^3 respectively modulo t^4 at every site. Set

    R = Y^10 + Y + B1 Z + B2 E + B3 W + D^2 Y^2 Z^4.

For the production range 4N-1+k-1<=10k and 2N+6k-4<=10k.
This primitive decic is linear in W with nonzero coefficient B3
in L(X), hence irreducible. Its derivative charge is four.
With the zero word, f=0 is a solution with P_f=B3 nonzero.
The shifted linear terms give t^4 eta plus terms divisible by
t^4 independent of eta. The last term has order four and its
leading coefficient is independent of eta. Therefore at every
site s=4, J=1 and p_x=3.

One can add D^2 Y^2 E W for charge five with EW. Its weight is
2N+4k-5, the same local conclusions hold, and P_f remains B3.
Over L(X) the W coefficient is coprime to the remaining part
since a common factor would divide its leading Z coefficient
D^2 Y^2 and would have to divide B3+D^2 Y^2 E. Again the
equation is primitive and irreducible.

In both versions M_eta=N=262144, the total physical order is
1048576 and the separant order sum is 786432. These observations
exclude any smaller unconditional bound on M_eta under just
the stated local and degree assumptions with a nonzero-separant
solution. They do not supply a large list or force simultaneous
large physical orders.

## Exact checks

The script local14.py checks the chain rule by sparse polynomial
operations over primes 97 and 2130706433. For an explicit simultaneous
construction take D=X^N-1 and the subgroup of order N. The small
test uses N=8. Let H(T) be one minus the binomial series of
(1+T) raised to the negative reciprocal of N through degree three.
For 1<=j<=3 use

    Bj = (-X)^j times the truncation of H(T)^j below T^4 at T=D.

At X=x+t and x^N=1, the series H(D) equals t times the inverse
of X modulo t^4. Indeed the unique Nth root of 1+D with constant
term one is X times the inverse of x. Hence these polynomials
give the required simultaneous residues. The verifier computes
the expansions at x=1. Substituting X=x(1+v) at any other root
preserves D and multiplies Bj by x^j, carrying the check to
t=xv. For P0 only the order and nonzero leading term of the
unit factors matter. Both local multiplicities are tested.

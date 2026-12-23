# All polynomial families for arbitrary W degree

Use the setup in README.md. There is a useful general reduction beyond
the nonic result. It applies for all the cap tuples without a bound on
the number of singular prefix branches. Here "isolated" refers to the
actual coefficient equations over the algebraic closure of L, with
the zero-separant locus removed. No assumption about dimensions of
components of a three-equation prolongation is needed.

Let n=b-1 and D=1+2nk. Write S for prices.zero. The following
alternatives are properties of the equation.

1. If the first unused Taylor numerator vanishes identically on R,
   the **whole list** costs at most S + 27 b D^2.
2. Otherwise the zero-separant part together with **all** members on
   positive-dimensional polynomial families costs at most

       S + b D (12 D + 3 n).

   Only the remaining isolated members need another argument.

These are separate estimates. For example at b=30 and the most
demanding height and agreement the first is 55290565777875626.
The second is 27734262550923386. Its residual allowance for isolated
members is 241914735517228343.

## Generic chart

Use B and the algebraically closed constant field from flow.md. If
there is no solution with nonzero separant the assertion follows from
S. Otherwise R stays irreducible over B. In a finite Galois extension
of the constants splitting any proposed factorization, normalize
factors to have initial coefficient one in a fixed monomial order.
Their orbits give products over L(X). Irreducibility there implies a
single orbit without repetition. A solution over L(X) belongs to every
conjugate if it belongs to one, forcing zero separant if there is more
than one. All finite extensions of the finite constant field are
Galois, so this argument suffices for B.

Let P be the W partial of R. On the hypersurface over B use

    T = partial_X + Z partial_Y + 2E partial_Z + 3W partial_E,
    delta = P T - (T R) partial_W.

This is the ordinary equation derivation with denominator cleared.
It preserves R and raises total jet degree by at most n. On the
localization at P, the derivation delta/P gives the Taylor digits
starting with Y,Z,E,W. For i>=4 take the i-th iterate on Y divided
by i factorial and clear with P to power 2(i-3)-1. At i=4 the
numerator is -(T R)/4. For a numerator H and current power q the
next one is

    (P delta H - q H delta P)/(i+1).

Thus total degree is at most 1+nq. All digits through k and the
first unused numerator at k+1 have degree at most D after the
appropriate clearing. Write F for the latter numerator.

The Taylor inversion, true-jet correspondence and stable-prime
argument of flow.md apply verbatim with the fourth slot W retained.
In particular a stable prime containing F and avoiding P yields only
true jets off P, since the truncated Leibniz map sends W to the third
Hasse derivative, and the substituted degree is at most bk<p. The
inverse to each true jet component is given with common degree D.
This gives alternative 1 by (1) of flow.md on the full hypersurface.

## Multiplicity at a surface

In alternative 2 the surface components of the intersection with F
have sum of degrees with local lengths at most bD. This follows by
the ordinary filtered cut and prime filtration in flow.md. Discard
components in P=0. Any remaining stable surface contains only true
jets off P. All true surfaces occur this way by the correspondence
and stability in flow.md. Charge them at most 9 b D^2 by (1).

At the generic prime of each remaining surface the local ring on R
is a discrete valuation ring. Indeed the nonzero W partial makes
this a smooth hypersurface there and the prime has height one.
Equivalently, localize the polynomial ring at this prime above R.
It is regular of dimension two, and R is outside the square of the
maximal ideal by its W partial. Quotienting by R leaves a regular
local domain of dimension one. For a uniformizer t write F as a unit
times t to the power m, the local length used above. The derivation
extends to this localization, and delta t is a unit since the prime
is not stable. As m <= bD <= 234760830 < p, each differentiation
lowers a positive order through m by exactly one. Consequently the
m-th delta derivative of F cuts the surface properly, of cost at
most D+mn. Every actual polynomial jet on that surface lies in the
cut by differentiating at the indeterminate. No parameter of a
generic family is specialized at a received label.

Every true curve outside the previously counted surfaces is therefore
a component of one of these cuts. Summing the ordinary degrees gives
at most bD(D+n), since both the sum of the surface degrees and the
sum with multiplicities are at most bD. Apply (1) for curves to
charge at most 3 bD(D+n). Count intersections of families only once,
in the first family containing the member. Adding S gives alternative
2. This proves no upper bound on the size of the isolated remainder
by itself.

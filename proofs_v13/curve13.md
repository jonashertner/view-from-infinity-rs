# Curve equations in place of the last Taylor cut

Use the hypotheses and notation of isolated.md. The first result needs
no common auxiliary equation. The equations detecting different
curves may differ and may involve rational functions of X.

## Individual component bound

Use n=b-1. In this section replace D by 1+n(2k-5) for arbitrary W
degree and by 1+n(k-2) for linear W. These are common clearing degree
bounds through digit k+1 by ram13.md. Padding earlier numerators to
the final denominator adds at most n times the difference of the
clearing exponents, so every use of the common degree in v12
families.md applies. The exponent is at most 2k and bk<p.

Treat the full-family alternative of v12 families.md separately.
In the proper alternative first reserve

    base = prices.zero(b,k,A) + b D (12 D + 3 n).

This pays once for identically zero separants and for all positive
dimensional coefficient families on the open chart. Use the v12
construction up to its curves. More explicitly, on R cut by F. For
each nonstable surface outside P=0 having local intersection length m,
cut by delta^m F. This is proper by the uniformizer argument in v12
families.md, since m <= bD < p.
The curves have total ordinary degree at most H=bD(D+n).
Stable primes containing F and avoiding P give true families by
the truncated Taylor argument with bk<p. Consequently every remaining
point lies on some nonstable curve C in this collection. Assign
it to the first such curve, writing h_C for the degree over B.

Let e_C be the least degree of a polynomial g in the prime of C
with delta g outside that prime. Nonstability gives existence. Every
assigned jet kills delta g by the chain rule over B at the indeterminate.
One proper cut gives the following bounds, summing only over occupied
curves.

    number on C <= h_C (e_C + n)
    full list   <= base + sum_C h_C (e_C + n).                 (1)

In particular e_C <= h_C whenever h_C < p. Choose a transcendental
coordinate t among the jet slots on C. For each other coordinate y,
the plane projection has a single irreducible relation g_y(t,y).
Its total degree is at most h_C since the ordinary filtered coordinate
ring of the plane image injects into that of C, and both have linear
Hilbert growth. Over B(t) each g_y has positive degree less than p in
y and remains irreducible by primitivity. It is separable. Quotienting
by all these relations over B(t) gives a product of fields, since
adjoining roots one slot at a time factors squarefree polynomials over
fields. Localization at the prime of C leaves a field. Thus the g_y
generate the localized prime. If delta g_y vanished on C for every y,
Leibniz and the quotient rule would give stability after localization,
and then by contraction on the polynomial ring. This is impossible.

This also proves a variant for curves of any degree with locally
generating equations of degrees at most e, using that e directly.
For the largest endpoint H=1837026971337600 and n=29. The sufficient
degree is 102, since 131 H plus base is 268383978835651136. A weighted
mean of e_C at most 102 suffices too. At b=10 the sufficient degree
is 4536. At b=30 with linear W the sufficient degree increases to 533.
No such bound on all nonstable curves has been established.

For linear W with P independent of E one may use the three-slot
chart and cone filtration of cone13.md with lambda=0 instead. Keep
the v12 full-family alternative. In the other alternative use zero
plus flow.smaller, take the nonstable curves from the squarefree first
cut and its derivative after stable factors have been removed, and
use their filtered masses in (1). Their sum is at most
cone13.mass(b,r)(k+1)(k+2). Each ordinary linear slot costs at most
one for r=4,5, and delta increases cone cost by at most one. Thus
replace n by one in (1) for a witness of ordinary degree e_C in
these three slots. For the plane projection argument use ordinary
degree. At b=30 the sufficient ordinary witness degrees are 86249
and 43908 for the two respective ceilings. All displayed cutoffs
suffice in the full height window by monotonicity of the costs at
fixed witness degree.

## Two proper cuts with one auxiliary equation

Revert to the D and base of isolated.md, so D=1+2nk.
Suppose a polynomial Q of degree d covers the isolated points,
and R,Q,delta Q cut properly in succession on P nonzero, with
no surface there surviving the third equation. The isolated price
is at most

    b d (d+n) max(D,d+2n),                                    (2)

and the maximum can be replaced by d+2n if every occupied curve
in this intersection is nonstable. Indeed the sum of degrees
times local lengths j on the curves is at most b d (d+n).
For clarity, intersect the surfaces of R,Q with delta Q using
the hypersurface cut with lengths of v12 flow.md. At a generic
curve prime the local ring of R modulo Q has dimension one and
is Cohen-Macaulay since the two equations are a regular sequence.
The cutting element misses all minimal primes. Length modulo this
element is the sum of the corresponding branch lengths times generic
surface lengths. One can see this by filtering by primes and taking
length of cokernel minus length of kernel of multiplication, additive
by the exact sequence of kernels and cokernels. Finite-length factors
contribute zero. This also explains why no global transversality
or multiplicity-one assumption is needed.

For a nonstable curve with j<p choose t as in isolated.md, with
delta t a unit. Locally on R one has t^j in the ideal of Q,delta Q.
Applying delta^j shows that a derivative of one generator through
index j cuts properly, since j! is invertible. Its degree is at most
d+(j+1)n <= j(d+2n). For j>=p the one-hit argument in isolated.md
costs ND/A per degree, smaller than p. For a stable curve either F
cuts properly at cost D per degree or the curve is true off P,
excluding isolated members. This proves (2). At b=30 after charging
base, the sufficient d is 32086, increasing to 200501 for the
all-nonstable version. These are conditional tests. In particular
the properness of the last cut cannot be inferred from Q being
coprime to R.

## Order four and saturation

In a trial relation sum_i c_i U4^i of degree m with U4 degree l,
substitution on the open chart gives the numerator

    sum_i c_i (-TR)^i (4P)^(l-i),

of degree at most m+ln. This follows termwise from deg c_i <= m-i.
The kernel before clearing is exactly the saturation of (R,R')
by P, where R'=TR+4P U4. Polynomial division by the monic linear
equation after localization and contraction proves this. A nonzero
class therefore gives a candidate for isolated.md. Counting modulo
the two generators without controlling saturation can overstate rank.

For example take n=b-1 from 9 through 29 and R=Y^n W-Z^2(1+Z^3),
primitive and irreducible by coprimality of its two W coefficients.
The weight is at most bk and derivative weight is five. Put

    J = n Y^(n-1) W^2 - (4+10Z^3) E W + 4Z(1+Z^3) U4.
    Y^n J = Z(1+Z^3) R' + (n Y^(n-1) W-(4+10Z^3) E) R.

At Y=Z=0 both generators vanish but J=-4EW need not vanish.
Thus even this low-degree example has a genuine extra kernel.
No improved rank from order four is assumed.

The script curve13.py checks the integer cutoffs, the displayed
identity and degree arithmetic, maximal-ideal power examples, and
plane projections. For the first projection control use the curve
(t,t^q,0,0) on W-Z E Y^(b-2)=0. There delta(Z-Y^q)=-q t^(2q-1).
For the second use coordinates t^q and t^(q+i) to check a separable
power relation, which need not itself be the minimal relation.

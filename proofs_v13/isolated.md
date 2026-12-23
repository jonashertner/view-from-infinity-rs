# Differential cuts for isolated solutions

Use README.md and n=b-1, D=1+2nk and L0=ND/A.
Consider isolated coefficient solutions on the nonzero-separant chart.
Isolation is in the geometric locus of polynomial solutions before imposing
the word. Write B for the rational functions in X over the algebraic
closure of the constant field. As in v12 families.md, R is irreducible
over B whenever this chart has an L-valued solution. Use ordinary degrees
over B, retaining field degrees of closed points.

Suppose a polynomial Q over B of total jet degree d is zero on the jets
of a set of these isolated solutions, but nonzero modulo R, with bd<p.
The cut on R has surface components with local lengths. Discard those
contained in the vanishing of the separant P. Let e be the sum of degrees
times lengths for the remaining surfaces whose primes are stable under
the equation derivation. Then the set costs at most

    floor((bd-e)(d+n)L0 + e D(D+n)).                         (1)

The complete list costs at most the proper nonisolated price in v12
families.md plus (1) if the first unused Taylor numerator F is nonzero
modulo R and the cut covers all remaining isolated members. If F is zero
modulo R the v12 full-family bound applies directly.

The first term replaces one Taylor evaluation by a differential cut
of degree independent of k at fixed b and d. This saves a dimension
for finite sets even when all points in the set are isolated. The
second term pays for invariant surfaces including singular or thick
curve sections. Since 0 <= e <= bd, the larger of the two endpoint
prices suffices without information on e. If the total degree with
lengths of retained surfaces is smaller, replace bd in (1) by that degree.

## Local lemma

Let a finite type domain over B carry a derivation delta, allowed
to differentiate coefficients. Let a nonzero polynomial function H
vanish at a height-one prime q, and let m be the length of the quotient
by H localized there. Suppose q is not stable and m<p. Then at least
one of delta H through delta^m H does not vanish at q.

Indeed take t in q with delta t a unit at q. The derivation extends to
the local ring by the quotient rule. In the quotient by H, the m-th
power of its maximal ideal is zero. This follows from strict decrease of
successive powers until zero by Nakayama's lemma and the length bound.
Thus t^m=H u locally. If all the asserted derivatives belonged to the
maximal ideal, the m-th derivative of the right side would be zero in
the residue field by Leibniz. The left side gives m! times (delta t)^m,
which is nonzero. This needs no smoothness or simple-root assumption.

## Counting

Use the derivation of v12 families.md on R,

    T = partial_X + Z partial_Y + 2E partial_Z + 3W partial_E,
    delta = P T - (T R) partial_W,      P = partial_W R.

It raises total jet degree by at most n. At an actual jet delta acts
by P times ordinary differentiation, so every derivative of an
equation on that jet vanishes there. This is true at the indeterminate
X even if P vanishes at some of the evaluation sites. Use the filtered
cut with local lengths proved in v12 flow.md, first with R,Q, and
assign a member to just one containing surface outside P=0.

On an unstable surface of length m and ordinary degree g use the lemma
in the domain of R with H=Q. The resulting derivative cuts out curves
of total degree at most g(d+mn). On each curve the v8 flags.md
proper-hit argument costs at most L0 times its degree. Explicitly, v
common hits of a nonsingleton assigned subset give v independent
Vandermonde equations in the last v Taylor digits at X. A further
proper hit captures at least (A-v)/(N-v) of the subset. On that
subset its equation has cleared degree at most 1+2n(k-v), so the
product with the inverse fraction is at most L0 since k+1<=A.
This equation cuts the curve properly because a member of the subset
misses. Singletons are covered as L0>=1. The charge is at most
mg(d+n)L0. Summing gives the first term.

On a stable surface the derivation descends to its coordinate ring.
If F vanishes identically, every point off P there is a true jet by
the stable-prime lemma of v12 families.md and none is isolated. Otherwise
intersect this surface with F, of degree at most D, to get curves
with total degree times lengths at most gD. A stable curve in this
cut is itself true off P and contributes no isolated solutions. These
uses of the stable-prime lemma follow from Taylor expansion through
order p-1 with bk<p and the birational correspondence with actual
coefficient solutions on P nonzero.

For an unstable curve of degree h and length j<p use the local lemma
in the stable surface with H=F. Its proper derivative cut costs
at most h(D+jn)<=jh(D+n) points, including at singular points.
If j>=p simply use the one-hit bound hL0, covered by jh(D+n) as
N D < A p throughout the window. This gives gD(D+n) on that surface,
also covered with its original multiplicity. Summation proves (1).
Every intersection of components is assigned only once.

## Numerical check and limitation

At b=30, k=134920, A=178469 the sufficient auxiliary degree is 131
with unknown stable mass, or 26472 with zero stable mass. The respective
complete-list bounds are 268393714293978086 and 269643127813100284.
The next degrees fail these two estimates. The code checks all five
thresholds at every b. Monotonicity in k and the reciprocal agreement
extends the sufficient tests to smaller heights. There is no general
existence proof here for this small a Q. For example, just using the
unused F can cost D in degree. Nor is transversality automatic.
For R=W-Y^(b-1)E and Q=E the surface is invariant and carries
all affine linear solutions. The chart check in isolated.py uses
R=W-Z^2 and Q=E^m to exercise the opposite case with length m.

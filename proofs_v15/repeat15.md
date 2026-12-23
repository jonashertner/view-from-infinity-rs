# Degree eight with repeated factors and B=C=D=0

Use the v13 linear-W reduction and the notation in split15.md. Assume
B=C=D=0. Treat six simple roots and one double root or four double
roots. The squarefree case is v14 roots14.md.

Split the primitive squarefree products in F first by multiplicity r
and then by the indicator x for dividing G, assigning each irreducible
factor to one block. A block (n,r,x) has positive Y degree n. When
G is zero take x=1 throughout. Otherwise sum n over blocks with x=1
is at most five. This gives the exhaustive cases() of repeat15.py.
Weighted degree is additive, so each block has weight at most nk+5
and G has weight at most 7k+5. Ignore at most five sites from the
leading coefficient of F, charging 40. Every block leader is now a
unit.

Use the proof and coefficient order tables of v14 roots14.md for
F,G,T=F+yG where y is displacement from the received value. When G
is identically zero use the stronger F row. Each block has a descending
list of root valuations z relative to the received value, clipped at
one. The list occurs in profiles(n) on scale 840 by the slope
multiplicity lemma in that note. The list of F contains r copies
of each list. The verifier retains every capped order s satisfying

    sum over F of min(h,z) >= W(f_s,h),   W(a,h)=min_j(a_j+jh),

for every fraction h in [0,1] of denominator at most eight. This
uses additivity of minimum weight, with f_s the F row.

The dual columns after the constant of cost N are as follows.

* Within a block, sum min(z,z') over ordered distinct indices and
  round up. The derivative resultant pays n(n-1)K+5(2n-1).
* Between blocks of sizes n,m, use all cross pairs once and round up.
  The cross resultant pays nmK+5(n+m). Both estimates use the
  ultrametric inequality for each difference, the determinant index
  sum, squarefreeness, pairwise coprimality and characteristic above
  eight.
* For each block the indicator for all z positive costs K+5+N-A.
  Its mean root then matches the word. Count zeros after clearing
  denominators on any member different from the mean.
* For each block with x=0 take the ceiling of the sum of W(g_s,z)
  for z=1 and max(W(g_s,z),W(t_s,z)-z) for z<1, using the G and T
  rows. At a root T equals yG and z<1 is the actual order. Hence
  the nonzero resultant with G pays this charge. Its cost for
  e=deg G<=5 is at most e(nK+5)+n(7K+5)-enK<=7nK+5(n+5).

Each DUAL row contains a positive denominator and nonnegative
multipliers in this order. The verifier checks that their dot product
with the local columns dominates s times the denominator. Sum, floor
and restore 40. The worst bound in 18 cases is 1850151, below the
minimum tune14 cutoff 1878363. Use the maximum of the preceding
linear-W prices and the tune14 price. All new Y indices are at
most eight and 56K+75 is below the characteristic.

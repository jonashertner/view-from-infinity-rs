# KoalaBear v15 | Physical orders at shared roots

**Partial result.** At 70.65 every decic now passes through height
3023, up from 2117. At 71.00 the endpoint rises from 1684 to 2598.
At 70.65 only three of the 55 EW factor patterns remain open at
height 3849. All three have degree seven in Y. The full-height,
unrestricted result still covers degrees 5 through 9. Degrees 5
through 30 together are certified on the shorter height intervals
in the table. Full-height closure through 30 remains open.

## Problem and certified ranges

Let p=2130706433. Work over L of size p^6, with any N=262144
distinct prime-field sites and any L-valued word. Set k=131071+h
for 201<=h<=3849 and K=134920. For a single primitive polynomial R
over L[X], irreducible in L(X)[Y,Z,E,W], count distinct f over L
of degree at most k with at least A hits and satisfying identically

    R(X,f,f^[1],f^[2],f^[3]) = 0.

Derivatives are Hasse derivatives. The exact total jet degree is b
and the weight is at most bk for weights 1,k,k-1,k-2,k-3 in order.
Use caps r,c on z+2e+3j and e+2j for exponents of Z,E,W and
actual W degree u. The window is

    5<=b<=30, 4<=r<=12, 2<=c<=6, 1<=u<=3,
    2u<=c, 2c-u<=r<=b+c.

Every score uses the same supplied single-equation allowance
**269648998068151729**. A height in this table certifies all heights
from 201 through that endpoint. The decic count is the upper bound
at the indicated decic endpoint. The score labels specify agreements.
The rest of a protocol-level proof is outside this calculation.

| Score | A | Last h for b=5..30 | Last h for b=30 | Last h for b=10 | Decic upper bound | Decic slack | EW patterns through 3849 |
|---:|---:|---:|---:|---:|---:|---:|---:|
|70.65|178808|764|1336|3023|245032481463123164|24616516605028565|52 of 55|
|70.68|178779|727|1299|2987|244835708976693492|24813289091458237|52 of 55|
|70.70|178759|702|1274|2962|244699122139058703|24949875929093026|52 of 55|
|70.72|178740|678|1250|2938|244568044683870982|25080953384280747|52 of 55|
|71.00|178469|335|907|2598|242716163964840827|26932834103310902|49 of 55|

The upper bound on the common degree and height ranges is
268599997024164454, leaving 1049001043987275. This part is
inherited from v14. Degree 11 at derivative charge five still
limits the common range. No common hit set or isolation condition
is needed in these bounds.

## How simultaneous high orders are controlled

Write s for physical order at the received value, and p_x for
physical order of the separant R_W, as in the pinned local14.md.
The local inequality p_x>=s-1 allows equality, and equality can
hold at every site. An X-dependent coefficient can use its entire
weight even if the highest jet layer lacks W. We use neither a
saving of k from that absence nor a numerical cap on the number
of equality sites in the new unconditional tests.

* [Intersection lengths](global15.md) handles R_W=H(U+ZV) with
  U,V coprime in L[X,Y]. After charging the multiplicity of H,
  a residual order i costs at least max(0,i(i-1)-1) in a single
  global resultant. The proof uses the relation between the first
  two forms at each site. It works even at equality sites. For
  b=30 and actual charge four the unrestricted-in-height bound
  is 10574702666231601 when H depends only on X. Allowing arbitrary
  H of weight below 4k+4 through 71.00 or below 6k+4 at 70.65 gives
  19052227490326762. Larger common factors still need analysis.
* [Factor profiles](groups15.md) keeps the multiplicity of each
  common factor of F=[EW]R and a polar before taking a resultant.
  It gives full-height bounds for five simple roots, six simple
  roots and three simple roots plus one double root. It gives the
  new limiting height for seven simple roots. [A repeated line](extra15.md)
  treats four simple roots plus one double root by changing the
  site length where that line matches the word.
* [A forced triple root](split15.md) treats degree eight F with
  nonzero affine polar B4+2C3. In both cases for the auxiliary
  quadratic at its rational center, polynomial relations among the
  translated coefficients force F,F1,F2 to vanish there on an
  oversized list. The largest order sum used to force the new
  relations is 1877466, below the uniform cutoff 1878363.
* [Zero affine polar](center15.md) treats the other rational
  centers and gives two additional necessary identities at high
  orders. With the notation there, c nonzero and d zero is the
  only one of the nontrivial center tests stopping below full
  height at the five listed agreements. It reaches 3631 at 71.00.
  For c=0,d nonzero use light14. For c=d=D=0 the v14 reductions
  give B=C=D=0. Use roots14 for squarefree F, and [repeated
  blocks](repeat15.md) for six simple roots and one double root
  or four double roots. The latter proof handles every possible
  common part with G, including G=0.

## Single-equation accounting

Apply the inherited whole-list reductions in the nested v13 and
v14 archives. In particular, for b=10 use disjoint cases by actual
W degree. Quadratic and cubic W already pass at all heights. For
linear W the reductions of lin13.md and cone13.md leave the actual
charge-five case with nonzero F of Y degree five through eight and
top horizontal degree at most two. Take the pattern given by the
counts of geometric roots of each multiplicity. Apply the best
certified height for that pattern in tables.frontier, retaining
every earlier v14 test. The three degree-eight updates each have
only simple and double roots, so the triple-root contradiction
covers their entire nonzero affine branch. The zero affine branch
uses the separate exhaustive choices above. The other degree-eight
patterns already pass by inherited tests.

For fixed b=10,k,A use the maximum of the v13 linear price and the
v14 pair and tune prices where these linear tests succeed. This
covers the smaller adaptive and static prices, including any
exceptional members within each test. Then take the maximum over
the three W degrees. No bounds on disjoint subsets from different
methods are added. Each auxiliary-equation test uses its own
zero-separant allowance once. For b>=11 use the inherited uniform
tests, independently of any additional support-restricted result.
All displayed decic endpoints use nondecreasing degree budgets and
nonincreasing order cutoffs in k or the explicit grid comparison.

## Exact open decic patterns

Here n x m means n distinct roots of multiplicity m. Entries are
the last certified heights. A smaller value identifies a gap in the
test, with no implication that a violating list exists.

| EW pattern | 70.65 | 70.68 | 70.70 | 70.72 | 71.00 |
|---|---:|---:|---:|---:|---:|
|7x1|3023|2987|2962|2938|2598|
|5x1 1x2|3064|3026|3000|2975|2623|
|1x1 3x2|3323|3284|3257|3231|2865|
|8x1|3849|3849|3849|3849|3631|
|6x1 1x2|3849|3849|3849|3849|3631|
|4x2|3849|3849|3849|3849|3631|

[Necessary degree-seven equations](seven15.md) give a further
split in the three degree-seven patterns. If G6 is nonzero, it
must equal -F7 and three additional coefficient relations hold.
Otherwise the affine polars have a common rational root. With
nonzero U, the next polar Q4 also vanishes there at all heights
through 70.72 and through height 3795 at 71.00. These necessary
conditions are not counted as closures of the three patterns.

The limiting seven-simple bound at K is 1927366. Against tune14
this leaves an order-sum gap of 32408 at 70.65 and 49003 at
71.00. At 71.00 the degree-eight obstruction is narrower than
the pattern names suggest. The remaining center has zero affine
polar, c nonzero, d zero and V1(u) nonzero in center15 notation.
Higher degrees have further open supports, including separants
outside the affine test. The inherited conditional equality-count
columns do not supply the missing unconditional step.

## Reproduction

Use Python 3.12 and a POSIX shell in the extracted directory.

~~~sh
sh run.sh
python3 -B tables.py 7065 3023 10 5 2 1
~~~

The first command checks SHA256SUMS, syntax, arithmetic restrictions
and typography, recursively replays koala_v14.zip including Controls
1 through 6, runs the eight v15 jobs, and compares verification.txt
and the three CSV files byte for byte. Success ends in EXACT_DIFF_ZERO.
Allow temporary disk space for the nested archives. The pinned v14
SHA-256 is d4769485f70c877dfe8872870b59c1f6ee3bcc9595207b2b2c109440206a2159.
Inherited helper sources are checked against that pin. The old table
generator is named tables14.py here. The second command is an example
lookup with arguments score in centibits, h, b, r, c, u.

[Grid](grid.csv) covers 18245 score-height rows grouped by common
formulas for 1202 legal tuples. [Centibits](centibits.csv) covers
all 36 centibit agreements at K with the per-degree height schedules.
[Patterns](patterns.csv) compares all 55 patterns to v14 at each
agreement. In the grid, all_b uses an inherited fallback on failure.
Negative slack marks a failed test. Affine columns require the
stated shape and content hypothesis. Empty affine prices give no
certification. M_eta and support columns retain their stated extra
hypotheses. The [Lean plan](lean.md) is uncompiled. Arithmetic
replay checks finite certificates and does not formalize the proofs.

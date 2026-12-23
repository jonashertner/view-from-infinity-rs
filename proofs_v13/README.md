# KoalaBear v13 | Differential cuts and degree ten

**Partial result. All decics quadratic in W are covered at all 3649 heights.**
Their whole-list bound is **106112503129385854**. Decics cubic in W
were already covered. With no further restriction on W, this work
covers degree ten through height **2001 at 70.65** and **1572 at
71.00**. Degrees five through nine retain full height coverage.
The first remaining case is linear in W with derivative weight five
and a nonzero coefficient of EW. General coverage through degree
30 and an unconditional protocol score remain open.

## Statement and accounting

Let p=2130706433, L the field of p^6 elements, and N=262144.
Take N distinct prime-field sites and an arbitrary L-valued word.
Let k=131071+h, 201 <= h <= 3849. Count the distinct f in L[X]
of degree at most k agreeing at A or more sites with

    R(X,f,f^[1],f^[2],f^[3]) = 0

identically, with Hasse derivatives. Take a single primitive equation
irreducible in L(X)[Y,Z,E,W] of exact total jet degree b from 5 to 30
and weight at most bk at weights (1,k,k-1,k-2,k-3). For horizontal
exponents (z,e,j) of Z,E,W, use caps r on z+2e+3j and c on e+2j,
and actual W degree u. The window is

    4 <= r <= 12,   2 <= c <= 6,   1 <= u <= 3,
    2u <= c,   2c-u <= r <= b+c.

In rank tests use actual maxima when reducing the cofactor. H0 is the
maximum horizontal degree z+e+j in the top jet layer. No common set
of hits, smoothness, or isolation is assumed in the full-list table.

The comparator is the fixed 70.65 allowance 269648998068151729
at every agreement. The other columns measure sensitivity to agreement
with the same allowance. Each row below covers all h from 201 to
the stated endpoint. Prices and slacks are at that endpoint.

| Score | A | Last h for all decics | Whole-list upper bound | Slack | EW patterns covered through 3849 |
|---|---:|---:|---:|---:|---:|
|70.65|178808|2001|239479279472382321|30169718595769408|44 of 55|
|70.68|178779|1965|239285491704853250|30363506363298479|43 of 55|
|70.70|178759|1939|239145589911095052|30503408157056677|43 of 55|
|70.72|178740|1915|239016503437427900|30632494630723829|43 of 55|
|71.00|178469|1572|237176716483080219|32472281585071510|42 of 55|

## Proof map

* [Differential cuts](isolated.md) give an analogue of moving evaluation
  for isolated points covered by a proper jet equation Q. On a
  noninvariant surface of intersection length m, a derivative of
  Q through index m cuts properly. This replaces one hit cut by
  a degree controlled by Q and the vector field. Length pays for
  repeated components. At b=30 and the hardest endpoint the resulting
  sufficient ordinary degree of Q is 26472 with zero invariant
  surface mass and 131 with unrestricted mass. Neither the existence
  of such a Q nor zero invariant mass is automatic.
* [Individual curve equations](curve13.md) replace the last high
  degree cut by one derivative of a local defining equation. This
  also works on different curves with different equations. At b=30
  degree 102 suffices, or 533 for linear W, when the derivative cuts
  properly. Curves of those ordinary degrees automatically qualify.
  No general degree estimate proving this hypothesis is known here.
  The same note gives a two-cut criterion and an order-four example
  where saturation removes a spurious component.
* [Clearing powers](ram13.md) prove a smaller common denominator for
  linear W with all four jet coordinates retained, including EW.
  Quadratic and cubic W examples attain the general exponents.
* [Weight-five cone](cone13.md) covers all linear W without EW at
  derivative weight at most five through b=11, for at most
  251633051431967449 at b=11. For weight four the raw convex
  increment estimate is sharp within the stated rules and still
  stops at degree 20. At b=30 one sufficient extra condition is
  B + 8 max(0,j-2) <= 30 for every monomial of jet degree B
  and derivative weight j.
* [General ranks](wider13.md) give 200 sufficient physical order
  limits and uniform top-layer tests. For degrees 11 to 14 it
  suffices that H0 >= 4. At degree 30 the capped sum 5635694
  suffices regardless of top support. In particular, the price
  201999319969823263 there is an upper bound only under that test.
* [Two-cap rank](rank13.md) and [height sensitivity](sensitiv.md)
  give the numerical comparisons used throughout. The site order
  s is the order under the physical shift capped at 10-H0.
  The exceptional excess is included. The larger box is used only
  where the larger price is allowed.
* [Quadratic W](quad13.md) handles the complete quadratic alternative.
  The key degree-eight case uses a corrected cubic. A repeated root
  gives two rational centers. The top four coefficients and the first
  five vanishing conditions at a received value determine the local
  octic. This forces alignment or pays for the two evaluations.
  The largest final repeated-cubic order bound is 1861966 against
  the sufficient 1862500. The cubic W estimate from v12 is at most
  102416062159558612 throughout.
* [Linear W](lin13.md) reduces an oversized list to derivative weight
  five with F=[EW]R of Y degree 5 through 8. The v12 flow theorem
  handles lower weights and absent EW. Use the maximum of that
  price, the ordinary comparison with spare deletions, and the
  rank13 wide price. This is at most 249586266552211443 where a
  linear test applies.
* [Grouped factors](group13.md), [adaptive lengths](align13.md),
  [two mean roots](pair13.md) and [the cubic square](ewseven.md)
  give the 55 pattern thresholds. In patterns.csv each item ixj
  means that the product of the distinct primitive Y factors of
  multiplicity j has degree i. For a given equation choose the best
  applicable test. The minimum of the 55 heights covers all F.
  The first failing pattern at the displayed endpoints is 8x1.
  [Polar resultants](gcd13.md) impose extra restrictions even inside
  the unpaid patterns.
* For 8x1, [rational translation](sq13.md) rules out nonzero U
  through at least 3639 at 70.65 and 3166 at 71.00. If U vanishes,
  [the next identity](zero13.md) is necessary. That case remains
  unresolved. At 71.00 the next pattern 7x1 first fails the grouped
  schedule at 1904. The filters are sufficient tests. Their failures
  provide no large-list examples.

The W degree, the factor pattern and each equality of rational
functions are properties of the fixed equation. Take maxima across
these alternatives. Within a chosen rank proof the zero-separant
cost, any exceptional deletions and the remaining intersection are
charged once. The isolated argument has its own disjoint assignment.
It is an alternative to the full-list tests. The unrestricted v12
fallback at degree 30, maximum h and 71.00 is 2336431410812685063954,
far above the allowance. The inherited weight-four result through
b=20 and degree-three derivative-weight result through b=30 stand.

## Exact replay

Use Python 3.12 with its standard library and a POSIX shell. From
the extracted directory run

~~~sh
sh run.sh
python3 -B tables.py 7065 2001 10 5 3 1
~~~

The first command audits source and hashes, replays the pinned
archives including ancestral controls, runs 17 v13 jobs, then
compares the verification transcript and all three CSV tables
byte for byte. Its success marker is EXACT_DIFF_ZERO. The second
command looks up score in centibits, height, b, r, c and u.
The executable checks finite-field linear algebra, inequalities
and certificates. The general proofs are mathematical arguments.
[Lean blueprint](lean.md) describes proposed formalization. No
new Lean build or independent proof certification is claimed.

* koala_v12.zip SHA-256
  5ce0f64afeb422b404a4495529e7052adcffd3aa05331b309693fd68f769ff25
* koala_foundations.zip SHA-256
  f1ec44454453aec050da6d10f1765cc9163a6bf6608eab3c2a2ce5bf1b421461

The grid groups 1202 cap tuples sharing formulas at five agreements
and 3649 heights. The centibits table checks all 36 scores at maximum
height by integer powers and prints the sufficient decic endpoint.
Read all_b as the unrestricted estimate at degree b, including
the fallback. The linear10_test and b30_Q columns are conditional.
The W columns use actual W degree. All inherited support, site,
family and residual allowance columns retain their v12 meanings.
The budget remaining for isolated points is an allowance only.

The b11_r5_noEW and b30_r4_c0_lam8 columns use the support conditions
above. The b30_curve and b30_linear_curve prices apply to the proper
alternative under the indicated witness-degree cutoffs. H in their
column names is the total curve degree ceiling. Verification.txt
also gives the 200 rank thresholds and further conditional cutoffs.
All counts in this package use individual polynomials as the unit.

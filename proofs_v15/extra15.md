# A repeated line and four simple roots

For the linear W decic reduction of groups15.md, the pattern
\(((4,1),(1,2))\) is excluded on an oversized list for every height
and agreement in the brief. The proof combines the divided-polynomial
profiles with a site length selected by the root of the repeated line.
The adaptive test uses the v13 wide price 170036288967598322. Combine
it by maximum with the earlier whole-list alternatives.

## Static steps

Use the notation, group construction, columns and budget vectors of
groups15.md. In particular F is the coefficient of EW. It has degree
six here. Impose P8 and the v13 gcd13.md bound on G of degree five.
Take the first nonzero polar in the degree-six chain of that reference
in its original order. Do not impose D[2]=0 in advance. The program
verifies the reduction of the top degree if the chain is exhausted,
and the validity of the longer tables on top face two.

On reaching stage 5 (zero based) the current polar is Q3. Its
degree-five coefficient is \((5/2)[Y^6]F\) by the preceding identities,
as checked by uncentered reduction. In particular it has degree exactly
five. At capped order eight use the same shared slope improvement of
groups15.md, verified again in support(). It requires only a shared
root of valuation one half, with no simplicity condition. In the notation
\(F=C_* HJ, Q_3=HU\) this leading coefficient relation also gives
\[
 \mathrm{lc}(U)=(5/2) C_*\,\mathrm{lc}(J).
\]
Consequently the content lower bound for F is also a lower bound on
the order of the leading coefficient of U. If every clipped root
valuation of J is positive then the primitive polynomial J has unit
leading coefficient, so the reverse lower bound is valid as well.
The code makes these two updates before bounding content and the
resultant with U.

For all but three of the 49 possible keys, direct verification of the
integer duals gives S at most 1877757. This is within the v14 tune14
limit 1878363 at the worst endpoint. Here and below it suffices to
test the maximum k and minimum A because all budget constants increase
weakly with k and decrease weakly with A.

## Three adaptive tests

Write I for the column indicating that the repeated line has root w
at the site, and E for its excess. Use length \(L=L_0-gI\).
Remove the single possible member identically equal to its root, covered
by the spare allowance in the wide price. Every remaining member has
hit length at least \(L_0 A-g(k+E)\) by the line height bound. No
other deletions are needed for the indicator columns of groups15.md.
For those columns one may select any member unequal to the finitely
many rational means if the list is oversized.

Use the exact v13 align13.data comparison with total and derivative
caps (2400,1032) and cofactor caps (2390,1027). In its notation n and d
are the adjusted count and degree sum. Let \(C_L(s)\) be its local
debit, including the paired correction, and let fee be the maximum
of the two fees returned by data at the two lengths. This covers at
most twelve exceptional sites and their raw orders, using the same
slope and full correction as in v14 clusters14.md.
For the nonnegative integer vector y in AD, let r be a local column
row, B the constant vector of budgets and \(v_i\) its excess slopes.
The program checks
\[
 y\cdot r\ge C_L(s),\qquad
 y\cdot v_i+ng\mathbf1_{i=\text{line}}\le0.
\]
Hence a lower bound on the rank difference is
\[
 n(L_0 A-gk)-dk-\mathrm{fee}-y\cdot B.
\]
All three keys have the four-simple group coprime to the polar.
The index z is the exponent of the repeated line in the common part.

| Stage | Polar degree | z | L0 | g | Minimum rank difference |
|---|---|---|---|---|---|
| 0 | 4 | 2 | 1980 | 90 | 452815572131344 |
| 5 | 5 | 1 | 1920 | 90 | 286152128256850 |
| 5 | 5 | 2 | 1980 | 120 | 42823672091620 |

Each strict inequality independently gives the proper auxiliary
equation and the stated whole-list price. The program checks 16627
local rows including the static keys.

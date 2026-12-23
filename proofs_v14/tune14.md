# Larger decic boxes at actual derivative charge five

Use pair14.md with total jet degree 10, derivative charge exactly 5
and \(T=2250\). Two choices of total cap and length share the same
pivot-count certificates for \(T\) and \(T-5\). Each row gives a
whole-list bound by itself.

| \(D\) | \(L\) | Price |
|---|---|---|
| 5270 | 4015 | 40180696122197682 |
| 5304 | 4033 | 40251872497357639 |

For either row use the full unpaired upper correction at degrees below
the derivative cap and the exact rank above and including the cap.
In a box of total cap d and derivative cap t, each homogeneous layer
from t through d consists of exactly the same horizontal monomials
homogenized in Y. Their number per layer is the sum of the profile
frequencies in pair14.py. Thus the monomial count beyond the low
layers is that number times \(d+1-t\), and their degree sum is this
new count times \((d+t)/2\). This gives the constants of tune14.py
using the v13 lower counts only through homogeneous degree \(t-1\).
The test checks the exact high ranks by the triangular sum as well
as three cumulative sums. The cutoff for each row is the one in
pair14.md with the recomputed constants and that row's L.

Use the weighted intersection bound of v13 wider13.md with parameter
6 and the actual derivative charge 5. The input and auxiliary
weighted degrees are bounded by \(40\) and \(D+6T\), respectively.
The separant has weight at most \(21\), the fourth slot has weight
\(19\), and the recursion uses \(48\) for the per-step charge.
Hence the proper price is
\[
 \left\lfloor
 \frac{40(D+6T)N^2(19+48K)^2}{178469^2\cdot7\cdot13\cdot19}
 \right\rfloor .
\]
Add the inherited zero-separant price and 18 spare deletions.

For the specified height and agreement use whichever single row has
the larger sufficient order limit. The common upper price is the
larger of the two displayed prices. At the worst height \(k=134920\)
this gives the following limits on the capped order sum.

| Minimum agreement | Sufficient maximum sum |
|---|---|
|178469|1878363|
|178740|1891621|
|178759|1892553|
|178779|1893534|
|178808|1894958|

The function cutoff accepts k and agreement so that smaller k can
be priced directly. These computations do not force the site orders.

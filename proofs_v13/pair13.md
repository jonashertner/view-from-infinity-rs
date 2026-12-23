# Two mean roots at the same sites

In lin13.md suppose F = C H J^2 with primitive squarefree H,J
of Y degrees two and three, respectively, and coprime.
This entire pattern is excluded above the wide price.

By group13.md the content and both excesses together cost at most
five, even counting the cubic excess twice. Discard exactly five
sites from the local comparisons, including all zeros of the
leading coefficient of F. Charge each discarded site at capped
order at most eight. The cap fee of rank13.md still covers excess
over the cap at all sites.

Write u,v for the mean roots of H,J, the negative penultimate
coefficient divided by the degree times the leading coefficient.
Their numerators and denominators have degrees at most k+5 and 5.
At a retained site use (a,b),(c,d) for the total and specialized
multiplicities of H,J at the received point. Use m,t for the
indicators that u,v equal the word there.

* b=1 precludes m, b=2 forces m, d=2 precludes t, d=3 forces t
  by the root sum with multiplicities.
* For integers 1 <= x <= 8 and 0 <= y <= x,

      min(xa,yb)+2 min(xc,yd) >= min_i(x V_i+y i),

  where V is the raw order row for F. Minimum weight of a product
  adds by taking initial forms. An ordinary lowest-degree term of
  H has weight at most xa and the specialized initial term has
  weight yb. The same estimates apply to J.
* Write D,E for the Sylvester lower bounds of group13.md on H and
  J against their derivatives. Their sums are at most 2k+15 and
  6k+25. A nonzero H(v) or J(v), cleared in the respective degree,
  has degree at most 2k+15 or 3k+20. Their local orders are at
  least a times t or c times t by substitution.

For an oversized list either indicator has sum at most k+5+N-A
by taking a candidate different from the corresponding rational
function. For u distinct from v the sum of mt is at most k+10
by cross multiplication. Check these alternatives in order.

1. If u=v then m=t. Use 3s <= 13+2m+E+3D.
2. If J(v)=0 identically then after centering at v the monic
   cubic is y times (y squared plus a scalar). Hence d cannot
   equal two, t forces d positive and d=3 forces c at least two.
   Use s <= 4+3t+mt.
3. If H(v)=0 identically then H splits with one root v. Thus t
   implies b positive, b=2 implies t and b=2 forces a=2, since
   both rational roots are regular and equal the word there.
   Use 2s <= 10+2ct+D.
4. Otherwise use the rank charges in align13.md with L=1830 and
   g=0. The local inequality is

       5 cost(L,s) <= 3053903049149 + 122532649944 ct
                       + 40891433033 at + 81641216911 D.

   Charge five sites at the maximum cost through s=8 before
   multiplying the global inequality by five.

The first three bounds on the sum of capped orders are 1821412,
1839326 and 1850442. The last strict dimension comparison has
positive numerator 5043215532654 at the worst endpoints. All use
the same wide price with no sum over alternatives.

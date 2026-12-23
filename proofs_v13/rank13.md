# A two-cap comparison for all horizontal profiles

Use the same coefficient field, irreducibility, true-weight bound, degree and agreement hypotheses as in v12. Let b be the total jet degree and R the **actual** maximum derivative weight, counting the slots Y,Z,E,W with weights 0,1,2,3 respectively. Write P for the equation. For the v13 decic test \(b=10\), retain the capped order
\(s=\min(s_x,b-H_0)\) of rank12.md. At \(N=262144,\ k\le K=134920,\ A\ge A_*=178469\)
the following bounds on \(\sum s\) suffice for a whole-list price of
**106112503129385854**, independently of the horizontal and mixed maxima.

| R | exact sufficient limit | rounded down for use |
|---:|---:|---:|
| 5 | 1869226 | 1869000 |
| 6 | 1862592 | 1862500 |
| 7 | 1847744 | 1847500 |
| 8 | 1841119 | 1841000 |
| 9 | 1826216 | 1826000 |
| 10 | 1819594 | 1819500 |
| 11 | 1804628 | 1804500 |
| 12 | 1798005 | 1798000 |

## Pairing at general derivative weight

Use total and derivative caps D and T. Equivalently, use v12 rankplus.md with
horizontal and mixed caps also T, so both are redundant. Subtract b and R
in the cofactor, retaining only the two caps. Indeed the two degrees are
additive in products and the resulting cofactor also has horizontal and
mixed degrees at most \(T-R\). We require \(D\ge T+2b+2,\ T\ge R\).
Only \(5\le R\le12\) is used in the table.

Use the grade pair of homogeneous degree a after Y translation and
Laurent charge l from v10 enhance.md. Put \(u=\lfloor R/2\rfloor,\ z=R-2u\).
In the scaled coordinates of rankplus.md, write Z for the scaled first
slot after Y, so \(Z=1+E-W+\eta\). On the dehomogenized spaces the
auxiliary multiplier is
\[
                 (Z-1)^z E^u .
\]
It has minimum weight \(u+z\) and initial ordinary part
\((E-W+\eta)^z E^u\), with minimum-weight term \(E^{u+z}\).
For \(s_x=s\) use this to pair the input grade \((a,l)\)
with the cofactor grade \((a-s-u+z,l-2u)\) when
\[
                     T+b\le a\le D-b+u-z .
\]
The cofactor degree is then between \(T-R\) and \(D-b\). The monomials
in the multiplier raise charge by at least \(2u\) and at most R.
The resulting horizontal degree is at most T, so homogenization to
a with the translated Y is permitted. At input length L and cofactor
length \(L-s\) the weight cutoffs differ by \(u+z\), exactly the
minimum weight. Consequently the multiplied subspace has truncated
rank equal to the actual rank of the paired cofactor grade. As in
rank12.md, this is only a comparison of dimensions. The actual
local cofactor kernel is supplied by multiplication by P.

The triangular pivot shift is
\((t-u-z,v,r)\mapsto(t,v,r)\). Indeed this adds \(u+z\) to the
ordinary degree and multiplies the first pivot term by \(E^{u+z}\).
Each pivot occurs in the input label set since that set is intrinsic.
Complete the multiplied subspace by input basis rows with unused pivots.
Labels counted in the lower rank correspond exactly in the paired part.
Thus, beyond the difference of the two lower counts, only unused
input labels in the upper correction need be charged.

## Exact correction used

For \(0\le t\le T,\ 0\le v\le\min(t,T-t)\), put
\[
 c=T-t,\quad h=\min(v,c-v),\quad q=t-v,\quad l_0=c-v-h,
 \quad d=D+1-L-T+2t+v-h .
\]
As in rankplus.md the full correction summed over r is at most
\[
 S(h,q,l_0,d)=\sum_{r=1}^h\sum_{i=1}^r
   (1+\min(q,l_0+r,d+2r-i)-i)_+ .
\]
This allows all a with the relaxed horizontal cap, even low a.
For paired labels put \(h'=\min(v,c-u-v)\) and \(q'=q-z+h'-h\).
The shifted cofactor upper bound in place of
\(\min(q,l_0+r)\) is exactly \(\min(q',l_0+r)\).
Indeed \(c'=T-R-(t-u-z)=c-u\). Shifting the Laurent index by
\(2u\) and t by \(u+z\) adds \(u+h'-h\) to the two
cofactor branches \(q-u-z,\ c'-v-h'+r\).
Hence subtract
\[
             S(h',q',l_0,d-b+u-z)-S(h',q',l_0,d-D-1+T+b)
\]
when \(q\ge u+z\) and \(h'>0\), and zero otherwise.
The two terms enforce the upper and lower endpoints of the
a interval, where the relaxed cap is exact. Write full for
the total before this subtraction and extra for the total after it.

## Simultaneous computation for every length

Here is the integer summation used by rank13.py. For a fixed D,T, the
function ranks produces all lower counts J and backward slopes at
once. Use the v10 enhance.md integral formula. With \(g=D+1-t\),
take the two intervals of j from zero through h split at \(c-t\).
Use \((b_0,p)=(0,2)\) for \(j\le c-t\) and \((c-t,1)\) otherwise,
now using \(b_0\) as a summation offset. Set
\[
 x=L-3v-h+2b_0+2pj,\qquad U=T-2t+v-b_0-pj .
\]
Here \(U\le T-t\) because \(v\le t,c\). Each j contributes
\[
 U x_++\operatorname{Tri}(x)-\operatorname{Tri}(x+U-g),
 \qquad \operatorname{Tri}(x)=x_+(x_++1)/2 .
\]
The second backward difference in L is a point mass U at \(x=1\),
plus a step there and minus a step at \(x+U-g=1\). As j descends,
the first two locations advance in strides \(2p\), their respective
heights increasing by p and zero. The last advances in strides p
with constant height. Emit the second stride differences for
the affine-height sequence and first stride differences for the
constant ones. Prefix sums in those strides restore the point masses
and the starts of steps. Three ordinary prefix sums for the step
starts, two for the point masses, now give J.

For S write \(j=r-i\) and let \(w=e-i-2j\) where
\(i\le e\le\min(q,l_0+r)\). The required count has \(w\le d\).
Here \(0\le j<h,\ 1\le i\le M_j=\min(h-j,q)\). Write
\(A_j=(m-j)_+\) with \(m=\max(0,\min(h,q-l_0))\).
For \(i\le A_j\) the upper e endpoint is \(l_0+i+j\), otherwise q.
Thus the generating Laurent polynomial counting w equals
\[
 \sum_{j=0}^{h-1}
 \frac{M_j z^{-2j}-A_j z^{l_0+1-j}}{1-z}
 -\sum_{j=0}^{h-1}
 \frac{z^{q+1-M_j-2j}-z^{q+1-A_j-2j}}{(1-z)^2}.
\]
This follows by two geometric sums. Use zero if h or q is nonpositive.
The array index in emit is \(-T+2t+v-h_{\rm input}-w\), plus a
fixed offset. For the unrestricted and shifted profiles use h and
\(h'\), respectively, in the geometric sums, retaining the input h
in the array index. Split \(M_j=(h-j)-(\max(0,h-q)-j)_+\).
The two numerators now use affine heights in strides one and two,
and constant heights in the same strides, respectively. Restore them
by stride prefixes as before. Each denominator factor corresponds to
one ordinary suffix sum since the exponent has negative sign in the
index. One more suffix sum gives the desired cumulative count.
The code stores both arrays with offset \(8T+12\). All indices before
this offset have absolute value at most \(6T+8\) in emit, and lie
between \(-6T-8\) and \(D+6T+8\) for ranks, by the displayed
progressions. Sampling a cumulative count outside its support uses
the constant extension at that end.

## Price and lengths

Use \(D=1500,T=635,L=1145\). Denote by n,d the count difference
and adjusted degree difference as in rank12.md, and by J and J' the
two lower counts. Apply its last dimension comparison at tangent
\(b-3=7\), with backward slope \(\sigma\) of J' at \(L-7\).
The sufficient limit is
\[
 7N-48b+
 \left\lfloor\frac{nA_*L-Kd-N(J(L)-J'(L-7)+\mathrm{extra})
                -12(\mathrm{full}-\mathrm{extra})-1}{\sigma}\right\rfloor .
\]
For varying lengths the rank13.diff function returns extra and full
at the specified length. Use extra at capped order s and add the
maximum difference full minus extra for each of at most twelve
exceptional sites, as well as \(48b\) times the maximum cofactor
slope to account for raw order excess. The same proof works because
the comparisons are sitewise. The global comparison then uses the
common lower bound on the sum of lengths at each member's hits.
For a proper second equation use v8 weighted.md at parameter one,
with maximum monomial weight bounded directly by \(D+T\). The
arguments to weighted.price encode that sum only. Its four nested
caps are not needed independently in the weighted intersection proof.
Add prices.zero for the zero-separant part and 18 spare deletions.

## Sharper bounds for R equal to five or six

Use \(D=2400,T=1032,L=1830\) and a charge depending on the capped
site order. At every ordinary site \(s_x=s\), extend the pairing
through \(a\le D-\max(0,b-u+z-s)\). The paired cofactor degree is
still at most \(D-b\). Thus in the first shifted S term replace
\(d-b+u-z\) by \(d-\max(0,b-u+z-s)\). Denote the remaining upper
correction by \(\mathrm{extra}_s\). The verifier checks the 11 possible
values of s and uses an upper line with slope m, where
\(m=40834936047\) for R five, \(m=40760270955\) for R six.
Put
\[
 q=\max_{0\le s\le10}\big(J(L)-J'(L-s)+\mathrm{extra}_s-ms\big).
\]
The full upper correction is independent of s. With \(\sigma\)
the backward slope of J' at L, allow a total additional debit
\(E=12\,\mathrm{full}+480\sigma\). This includes the cap exceptions
without requiring any pairing at those sites. Thus an alternative
sufficient limit, at agreement lower bound A, is
\[
                \left\lfloor(nAL-Kd-Nq-E-1)/m\right\rfloor ,
\]
where d here is again the adjusted degree sum. The whole-list
price in this alternative is **170036288967598322**.
The two rank boxes are independent sufficient tests.

| A | R five | R six |
|---:|---:|---:|
|178469|1872772|1866162|
|178740|1886028|1881339|
|178759|1886957|1882403|
|178779|1887935|1883523|
|178808|1889354|1885147|

The function diff accepts this additional site order as a last
argument. The default zero gives the first, uniform correction.

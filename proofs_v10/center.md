# One homogeneous degree below the top

This argument uses the correlation between the received value and the order of R at a site. It resolves both degree-30 profiles that fall short of the horizontal degree nine target in enhance.md. It uses the simpler mixed box from v9, independently of the fourth cap.

## A linear equation in the received value

Let \(d=b-H_0\ge1\). Choose a nonzero coefficient
\[
 F(X)=[Y^d Z^z E^e W^j]R,\qquad z+e+j=H_0,\qquad r_0=z+2e+3j .
\]
In the physical substitution of upper.md take the coefficient of
\[
                t^{d-1} Z^{z+d-1}E^eW^j\eta^0 .
\]
It is
\[
                  d F(x) w_x+G(x),\qquad \deg_X G\le k+r_0.       \tag{1}
\]
Indeed its total output degree is \(b-1\), so a jet monomial of degree b must use the received value exactly once. It has at least d factors Y, and using its remaining Y factors costs at least \(d-1\) orders. Equality requires exactly d, all remaining factors going to \(tZ\), with no coefficient shift. This gives precisely the first term. In degree \(b-1\) there is no received value. A term of original derivative weight r' must gain \(r_0+d-1-r'\) units of derivative weight by replacing Y, using exactly that much t order. The remaining shift on its X coefficient is \(r'-r_0\), which must be nonnegative for a contribution. That coefficient has degree at most \(k+r'\). Its Hasse derivative of order \(r'-r_0\) therefore has degree at most \(k+r_0\). Their signed sum is G. Lower jet degrees cannot contribute. The column check in center.py verifies all contributing exponents for the six boundary values below.

At every site of actual order \(s_x\ge d\), (1) vanishes. Since \(d<p\) and \(F\ne0\), at most one polynomial f satisfies \(dFf+G=0\) identically. Remove it if present. For every other candidate this polynomial has degree at most \(k+12\), so at most \(k+12\) of its hits can have order at least d. This holds even at zeros of F since no division at x was used. Thus at least
\[
                    A_*-K-12=43537
\]
of its hits occur at order strictly less than d. The statement is individual to each member. It rules out the balanced all-order-21 configuration in pinned v9 balance.md for \(H_0=9\) and a list with two or more members.

## Turning those hits into length

Take the v9 mixed box \((800,221,156)\), the cofactor box with \((b,H,c)\) subtracted, and \(L=610\). Let J and J' be their physical ranks, n the count difference and p' the degree sum difference less b times the cofactor count. Put
\[
 T=J(L)-J'(L-d),\qquad \sigma=J'(L-d)-J'(L-d-1).
\]
Give every site of order below d length \(L+i\), and every other site length L. The comparison uses
\[
 J(L+i)-J'(L+i-d+1)\le T,\qquad
 n(A_*L+43537i)-Kp'-NT-48b\sigma>0 .                             \tag{2}
\]
The first inequality bounds every lengthened site's local rank. At a site of order at least d the bound is \(T+(s_x-d)\sigma\) by convexity of J'. The coefficient of \(t^dZ^{z+d}E^eW^j\) in degree b is \(F(x)\), so at most twelve sites have \(s_x>d\). At those use primitivity and \(s_x\le4b\). Now (2) proves strict rank separation on the remaining nonzero separant list by the signed global comparison. Count the removed single member, then zero separants, then this proper intersection at the pinned v9 sweep price. The result is one plus that price.

The table gives the minimum of the floor of the second left side of (2) divided by \(\sigma\), over all \(1\le H\le\min(12,b)\) and \(2\le c\le\min(6,2H)\). The last column is the maximum bound for all scores and heights in README.md. For strictly larger \(H_0\) use the original v9 sweep threshold, so the column also applies above the stated boundary.

| b | Minimum \(H_0\) | d at boundary | i | Minimum normalized surplus | List bound |
|---:|---:|---:|---:|---:|---:|
|8|3|5|8|48254|42266596808710171|
|15|5|10|6|25887|100779921612052679|
|19|6|13|6|5177|131845455382199135|
|22|7|15|5|44391|154755118596613688|
|26|8|18|5|23471|185267752622702517|
|30|9|21|5|2684|215571040318731594|

The argument only uses the leading term for the exceptional surcharge and one lower homogeneous degree for the additional 43537 hits. It leaves smaller \(H_0\) untreated in general.

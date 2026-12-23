# A second test when the fourth digit disappears

This alternative test works throughout the degree window. At one site normalize the shifted polynomial by its actual order,
\[
 t^{-s_x}R(x+t,w_x+tZ-t^2E+t^3W+t^4\eta,Z,E,W)=\sum_{j\ge0} t^jG_j .
\]
Give \(Z,E,W,\eta\) weights \(1,2,3,6\). Suppose
\[
 \operatorname{wt}G_j\le3+3j,\quad G_0=aW+F(Z,E),\quad
 a\ne0,\quad [\eta]G_1=b_1,
\]
where a and \(b_1\) are scalars. Require
\[
 a\binom i3-b_1\binom{i-1}3\ne0\qquad(3\le i\le k).
\]
The fourth-digit coefficient in the leading row is identically zero. Instead, order \(i-3\) determines \(c_i\) from earlier digits by the displayed scalar. Indeed the only ways to use this digit are the W term of the leading row or, for \(i\ge4\), the eta term of the next row. The expansions are those of pivot.md. By induction the digit \(c_{3+j}\) is polynomial of weight at most \(3+3j\) in \(c_1,c_2\) of weights one and two. In slots of index l at offset q the required input costs at most the slot weight plus \(3q\), including slot four since it starts with a digit of weight at most six. This proves the weight induction on removing the pivot.

The common-hit argument of pivot.md now uses dimension two, two lifts, and cost at most \(3U\) per dimension. For \(k-r\ge3\) the last retained weight is at most \(3+3(k-r-3)\le3(k-r-1)\). Otherwise weight at most two suffices and \(2N/(A-k)\le3U\). Thus the fixed-site bound is \(J=\lfloor9U^2/2\rfloor\). If M sites pass and \(M>N-A\), each member hits at least \(M+A-N\) of them. This gives a whole-list bound
\[
                  \left\lfloor MJ/(M+A-N)\right\rfloor .
\]
At the weakest endpoint even \(M=N-A+1=83676\) suffices, with bound 14788590770888232. This test needs no separant exclusion. It gives no conclusion from the number of sites where the scalar vanishes.

An example at the origin with received value zero, for every \(5\le b\le30\), is
\[
 X^3W+(Y-XZ+X^2E-X^3W)+X^6 ZW+Y^b .
\]
It is primitive and irreducible over the rational function field by the E coefficient \(X^2\), and its true weight is bk. The shifted order is three with \(G_0=W,\ G_1=\eta\). The scalar is \(\binom{i-1}2\), a unit since \(3\le i\le k<p\). The shifted term from \(X^6 ZW\) is at index three. For the power of Y, a term with exponents \(z,e,w,m\) has index \(z+2e+3w+4m-3\) and weight \(z+2e+3w+6m\), checked in universal.py. The example demonstrates the local criterion only. No assertion about the number of such sites on this equation is needed.

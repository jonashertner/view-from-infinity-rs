# Weight three through degree thirty

Assume the actual maximum derivative weight is three. In chart.md we have
\[
 P=P(Y),\qquad V=(a(Y)Z+d(Y))E+\sum_{j=0}^3 g_j(Y)Z^j,\qquad t=\deg_Y P.
\]
Coefficients are over \(L(X)\). If \(N_{k+1}\ne0\), chart.md already suffices at all degrees through 30 by the first unused coefficient. This note handles the alternative \(N_{k+1}=0\) as an identity in the three slots. It is important to use this alternative only for a polynomial identity, not vanishing on a finite list.

## The highest derivative weight flow

Grade the initial coordinates by \(J=z+2e\), with Y and all rational functions of X,Y of weight zero. The weight-one part of the derivation is
\[
 H=Z\partial_Y+2E\partial_Z+3(aZE+g_3Z^3)P^{-1}\partial_E.
\]
All other parts have weight at most zero. Thus \(H^{k+1}Y=0\), by taking the weight \(k+1\) part. In particular all later iterates on Y vanish too.

Freeze X in this flow. With indeterminate T set
\[
 y(T)=\sum_{i=0}^k (H^iY)T^i/i!,\qquad n=\deg_T y.
\]
Here \(2\le n\le k\) since the initial three coefficients are Y,Z,E. It satisfies the **polynomial identity**
\[
 P(y)y'''=3a(y)y'y''+6g_3(y)(y')^3.                       \tag{1}
\]
Indeed the Taylor map for H modulo \(T^p\) is multiplicative by the iterated Leibniz rule. It sends the initial slots to \(y,y',y''/2\) because all later iterates are zero. Apply it to the cleared equation. The degree in T of either side is at most \(bk<p\), so congruence gives equality. No analytic continuation or generic evaluation at a site is involved.

Take the matrix of partial derivatives of \((y,y',y''/2)\) with respect to \((Y,Z,E)\) and write JF for its determinant. The three rows start at the identity. Differentiating (1), the time derivatives of the first two rows are the second and twice the third. The derivative of the last row is a linear combination of the three, with last coefficient \(3a(y)y'/P(y)\). Thus
\[
 \mathrm{JF}(0)=1,\qquad \deg \mathrm{JF}\le3n-3,\qquad
 \frac{\mathrm{JF}'}{\mathrm{JF}}=\frac{3a(y)y'}{P(y)} .       \tag{2}
\]
The left side vanishes at infinity, in the sense of degree at most minus one. Since \(n<p\), we have \(\deg a\le t-1\). Now (1) implies \(\deg g_3\le t-2\) by comparing degrees after division by \(P(y)\). Zero polynomials are allowed in both conclusions.

## At most three simple roots

Take a simple root \(\beta\) of P over an algebraic closure of \(L(X)\). Use the full derivation of chart.md here. Reduction of the recurrence at \(Y=\beta\) starts at a nonzero \(\bar V\), by irreducibility. At each step the numerator modulo P's linear factor is \(\bar V\) times a function of Z only. That function picks up the factor
\[
 \frac{3(a(\beta)Z+d(\beta))-(i-2)(P_X(\beta)+ZP_Y(\beta))}{i+1}.
\]
Here \(P_X\) is the coefficient derivative before specialization. Since the unused numerator vanishes, \(3a(\beta)=j P_Y(\beta)\) for an integer \(1\le j\le k-2\).

Return to (2). At a zero of \(y-\beta\) of multiplicity e, the residue on the right is \(je\) **in the field**. At e equal to one the determinant therefore has order at least one. For \(e\ge2\), compare order \(e-3\) in (1) divided by \(P(y)\), in a local Laurent expansion. The cubic term has order at least \(2e-3\). If the leading coefficient of \(y-\beta\) is c, the other coefficients are \(ce(e-1)(e-2)\) and \(jce^2(e-1)\). Consequently \(e-2=je\) in the field, including e equal to two, which is impossible for that e. In particular at a ramified root the determinant order is at least \(e-2\), since \(0\le e-2<p\). This avoids any assumption that the integer product je is less than p.

For s distinct simple roots of P these fibers have total multiplicity sn and are disjoint. Each ramified point loses at most two from this total, at most its contribution \(e-1\) to the degree of \(y'\) since \(e\ge3\). Hence
\[
 sn-(n-1)\le\deg \mathrm{JF}\le3n-3,\qquad s\le3.             \tag{3}
\]
All uses of roots may take place over algebraic closures. The T derivatives treat X and the initial slots as constants.

## Repeated roots need only half the denominator

At a root of multiplicity h at least two, give rational functions of Y their pole order there, Z weight zero, and E weight \(h/2\). Use the maximum of the resulting weights of the monomials in Z,E. Coefficient differentiation in Y or in X raises order by at most one. For the latter, extend the derivation in X to the splitting field of P, which is separable since \(t<p\), and differentiate at fixed Y. This also follows by writing each rational coefficient in powers of \(Y-\beta\).

Write \(l\) for the pole order of \((aZ+d)/P\) at this root. If \(l>h/2\), the unique leading part of the full derivation is the term of order l in \(3(aZ+d)E\partial_E/P\). Indeed \(\partial_X,Z\partial_Y\) cost at most one, \(2E\partial_Z\) costs at most \(h/2\), and the E-independent forcing times \(\partial_E\) costs at most \(h-h/2\). Acting on E, iteration of that leading part multiplies by a fixed nonzero leading coefficient at every step. This contradicts \(\mathcal D^{k+1}Y=2\mathcal D^{k-1}E=0\). Thus each step raises weight by at most \(h/2\).

Write the monic associate of P as \(P_s P_r\), where \(P_s\) consists of the simple roots only and \(P_r\) retains full multiplicities at the other roots. Up to digit i a common denominator is
\[
               P_s^i P_r^{\lceil i/2\rceil}.
\]
At simple roots use the original recurrence. At repeated roots the preceding estimate suffices since E starts at weight \(h/2\) at digit two. These are all possible poles, and we can clear over the splitting field. The degree of the common denominator is at most \((i+1)t_0\), where \(t_0=(t+s)/2\).

## Combined volume

Put \(L_0=b-1-t\). Measure rational degree by numerator degree minus denominator degree at the weights of \(T_0+L_0J\), where \(T_0\) is ordinary total degree in Y,Z,E. One full derivation step costs at most \(L_0\). Indeed the part raising J by one has ordinary degree increment at most zero by (2) and the bound for \(g_3\). All other parts raise J by at most zero and ordinary degree by at most \(b-1-t\) or zero. Coefficient differentiation in X does not raise rational degree. Starting at Y, the cleared digits through i and the common denominator therefore fit cost \(i+1\) for
\[
 J\le1,\qquad T_0+L_0 J\le t_0+L_0+1.
\]
The same integration and counting as chart.md gives the mass
\[
 \tfrac32(t_0+L_0+1)-\tfrac34-L_0
 =\frac{3(t+s)+2(b-1-t)+3}{4}\le\frac{99}{4}.
\]
The two alternatives for the unused coefficient are mutually exclusive properties of R. Take the larger bound, then the minimum with the uncut chart bound, paying the zero separants once. The worst price at 71.00 is 232220910659113550. The check in wronskian.py covers both alternatives, including every degree, the residue reduction for every possible e, and tests the determinant row identity modulo p.


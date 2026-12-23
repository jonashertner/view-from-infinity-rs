# Nonics with horizontal degree two on the top face

Continue the quadratic W case of nonic.md at \(H_0=2\). Write \(Q=[W^2]R\) with zero Z and E powers. The whole list has size at most 151908021936378170 unless the residual conditions in nonic.md hold, \([ZEW]R=0\), and Q has Y degree exactly six. All arguments below assume a larger list. The code continues from the same program of linear identities, using their consequences for the available Y degrees.

## A larger mixed box

Here \(2\le H\le5,c=4\) and the residual support has derivative weight at most six. Use \((D,B,C,L)=(8000,2144,1512,6072)\). The proper intersection proof of v10 pivot.md applies with weights \(1+j\) on jet slot j. R costs at most 15 and its separant at most 11 since differentiating in W removes weight four. Thus in the clearing induction \(w=4,d=11,c_{\rm step}=23\), with \(d+w=15\) and \(4+23K\le23A_*\). The auxiliary equation costs at most \(D+B+C\). The price including zero separants and four possible polynomial exceptions is
\[
 4+\operatorname{zero}(9,K,A_*)+
 \left\lfloor\frac{15(D+B+C)N^2(4+23K)^2}{24 A_*^2}\right\rfloor .
\]
This exceeds the previous nonic price, so a maximum suffices.

Use the capped orders \(s=\min(s_x,7)\) and \(U_i=\#\{s\ge i\}\). The constant length test of nonic.md with tangent at six has least capped limit 1590766. We have
\[
                   \sum s\ge T=1590767 .
\]
To eliminate \([ZEW]R\), assume it is nonzero. This coefficient has Y degree at most four. The local table of nonic.py gives order bounds on misses and hits in increasing order of s
\[
 (0,0),(0,1),(0,1),(0,2),(1,2),(1,3),(1,4),(1,5).
\]
For \(H=3,4,5\) use the one-polar adaptive test of nonic.md with respective base and step \((6479,144),(6462,133),(6445,123)\). For entry \((m,x)\) spend length base minus step times \(x-m\). The polar degree bound is \(6K+6\). The script verifies the strictly positive comparisons for every site order. For H two this term is absent already. Append its vanishing to the program.

For Q of exact Y degree zero through five the two-polar bounds of octlow.md now give at most 1541290, impossible. In the remaining degree-seven case let \(q_i=[y^i]Q(X,w+y)\) at received value w. The minimum orders of the eight coefficients are bounded below by these rows for s from zero through seven.

    00000000
    10000000
    21000000
    32100000
    33210000
    43221000
    54322100
    65432210

In particular the multiplicity at \((x,w)\) is at least \(s-1\), and in Y at least s after specialization.

## A repeated low degree factor

Apply the Sylvester argument of octlow.md. For Q the resultant with the Y derivative has order at least \(10s-39\) from the table. The script minimizes the sum of entry orders over the determinant assignments by adding rows and retaining the minimum for each set of occupied columns. In a derivative row the original coefficient index is one higher. Since
\[
                     10T-39N>42K+78
\]
there is a repeated irreducible factor of Y degree n from one to three. By additivity of weighted degree the factor has weight at most \(nk+6\). At most six sites are bad, meaning Q loses degree.

At good sites with \(s\ge6\) every repeated factor specializes to a scalar times \((Y-w)^n\). Its two-variable multiplicity is at least \(n-1\) at six and n at seven, by counting deficits from seven with multiplicity. For \(n=2\) its derivative resultant therefore has order at least one and two, respectively, by specialization and multiplicity. For \(n=3\) these bounds become three and six, using the assignment calculation with orders \((2,1,1,0)\) at six. This is impossible because
\[
 U_6+U_7-12\ge T-5N-12>2K+18,\quad
 3(T-5N-12)>6K+30.
\]

## Propagation for an affine factor

Write its root as \(u=P_0/P_1\), where \(\deg P_1\le6,\ \deg P_0\le k+6\). Define
\[
          C_j=P_1^{7-j}[y^j]Q(X,u+y),\qquad
          \deg C_j\le(7-j)K+6(8-j).
\]
At every good site with \(w=u(x)\), expansion at w gives order at least \(\min_{i\ge j}(\operatorname{ord}q_i+i-j)\). Whenever all good sites counted in \(U_i\) satisfy this equality of values, we get \(U_i\le B=K+N-A_*+20\) by choosing a candidate distinct from u and counting roots of \(P_1 f-P_0\), plus misses and bad sites.

At orders six and seven the affine root agrees, and \(C_5\) has order at least one and two respectively. Thus \(C_5=0\) by the same \(2K+18\) comparison. At a good site of order five a failure to agree would give Q proportional to \((Y-u(x))^2(Y-w)^5\), whose fifth coefficient about the affine root is \(10(u(x)-w)^2\) up to the scalar. Hence agreement extends through five.

If the affine factor occurs exactly twice, divide out both copies. The residual polynomial has Y degree five and weight at most \(5k+6\). Evaluating it at u and multiplying by \(P_1^5\) gives a nonzero polynomial of degree at most \(5K+36\). At aligned good sites of orders five, six and seven its orders are at least two, three and four by subtracting two from the two-variable multiplicity. This is impossible since
\[
 2U_5+U_6+U_7-24\ge4(T-4N)/3-24>5K+36.
\]
Therefore the affine factor occurs at least three times. At a good site of order four with distinct values Q would specialize to a multiple of \((Y-u(x))^3(Y-w)^4\), again contradicting \(C_5=0\) by the coefficient \(6(u(x)-w)^2\). So \(U_4\le B\).

The resulting \(U_7\ge T-3N-3B>K+18\) gives \(C_6=0\) from its simple zeros at good sites of order seven. The orders of \(C_3\) are at least two, two and three on aligned good sites of orders five, six and seven. Thus
\[
 2U_5+U_7-18\ge T-3N-B-18>4K+30
\]
gives \(C_3=0\). About u only powers seven and four remain because of the triple factor. Every nonzero root is simple in characteristic greater than seven, so \(U_3\le B\). Likewise \(C_4\) has orders at least one, two and two on the same three classes. Since
\[
 U_5+U_6-12\ge2(T-2N-2B)/3-12>3K+24,
\]
this coefficient vanishes too. We have a pure seventh power up to scalar and \(U_2\le B\). Now \(T\le N+6B\) is false. This ends the degree-seven argument. No conclusion about degree six is needed or implied by this reduction.

## Further restrictions in degree six

In the last Y degree Q cannot be squarefree over the rational function field and cannot have an affine factor of multiplicity three or higher. Indeed with Y degree six the same row bounds apply, ignoring the final column. The assignment test still gives \(10s-39\). The derivative resultant now has degree at most \(30K+11(K+6)=41K+66\), forcing a repeated factor.

For an affine factor with multiplicity \(r\ge3\), write
\(Q=C(X)F^rG\) with F primitive affine and G primitive of Y degree \(6-r\), coprime to F. Let \(e\) be the excess of the weight of F over k, \(e'\) that of G over \((6-r)k\). Both are nonnegative and
\[
              \deg C+re+e'\le K+6 .
\]
At x put \(c_x=\operatorname{ord}_x C\). Call the site aligned when \(F(x,w)=0\). There are at most \(K+e+N-A_*\) aligned sites by evaluating F on a member not annihilated identically. Everywhere \(s\le6+c_x\), since if \(c_x=0\) order seven would imply a zero specialized polynomial, contrary to primitivity. At an unaligned site \(s\le7-r+c_x\) by the two-variable multiplicity bound on Q and the fact that G specializes to a nonzero polynomial of degree at most \(6-r\). Thus for \(r\ge4\)
\[
 \sum s\le(7-r)N+(r-1)(K+N-A_*)+K+6<T.
\]

For \(r=3\) let u be the root of F. At aligned sites it is regular since a primitive affine polynomial cannot lose its leading coefficient and vanish there. F has multiplicity one. Thus
\[
 s\le4+c_x+\operatorname{ord}_x G(X,u).
\]
Clearing the third power of the affine denominator gives a nonzero polynomial of degree at most \(3K+e'+3e\). At unaligned sites the previous bound is already \(4+c_x\). Consequently
\(\sum s\le4N+4K+6<T\). The surviving degree-six case must therefore have a repeated irreducible factor of Y degree two or three, or a repeated affine factor of multiplicity exactly two.

## Closing degree six by two simultaneous resultants

Use the coefficient orders above with the last column omitted, denoted by \(v_{s,j}\), for \(0\le j\le6\). Define
\[
                 \delta_x=6+c_x-s .
\]
This is nonnegative even when the leading coefficient specializes to zero. A site with zero deficit has two-variable multiplicity at least five on the primitive part. For any repeated primitive irreducible factor F of Y degree n and multiplicity r, write the same content decomposition as above, with excesses e over \(nk\) and \(e'\) over \((6-rn)k\). There are at least
\[
           T-5N-\deg C\ge145121+re+e'
\]
zero-deficit sites. At each, F must have two-variable multiplicity n. Indeed every primitive factor has nonzero specialization, hence multiplicity at most its Y degree. A loss of even one from F costs at least two on the primitive product.

If \(n=2,3\), the resultant of F and its Y derivative has order at least \(n(n-1)\) at each such site and degree at most \(n(n-1)K+(2n-1)e\) by the Sylvester determinant. It is nonzero since \(n<p\). This is impossible as \(145121>K\) and \(2n(n-1)\ge2n-1\). Two distinct repeated affine factors are also impossible. Their resultant is nonzero of degree at most K plus both excesses, yet vanishes at every zero-deficit site, and the count includes at least both excesses. Along with the exclusions above this gives
\[
         Q=C F^2G,\quad \deg_Y F=1,\quad \deg_Y G=4,
         \qquad G\text{ squarefree and coprime to }F .
\]

At a site put \(D_x=\operatorname{ord}_x\operatorname{Res}_Y(G,G_Y)\), \(B_x=\operatorname{ord}_x\operatorname{Res}_Y(F,G)\). Both are finite. The key estimate is
\[
                 D_x+4B_x\ge20-8\delta_x-c_x .
\]
To see this, the rows v are nonincreasing and successive entries drop by at most one. On an aligned site the leading coefficient of F is a unit. Translate to the regular affine root u, losing no order bound since \(u-w\) has positive order. Divide by C and by the unit times the square of the centered variable. Thus the orders for G there are bounded below by \((v_{s,i+2}-c_x)_+\). The constant coefficient gives \(B_x\ge (3-\delta_x)_+\) by the two-variable multiplicity. At an unaligned site divide instead in the series ring about w by the unit \(F^2\). The lower bounds become \((v_{s,i}-c_x)_+\) by monotonicity. Use only \(B_x\ge0\) there. The derivative resultant is unchanged by either translation. The assignment computation of deficit.py proves the estimate for both choices, enumerating \(v_{s,6}\le c_x\le3\) since larger content gives a nonpositive right side. Here the leading coefficient of Q need not be a unit.

Summing the estimates and using the weighted degrees gives
\[
 8T-28N-9\deg C
 \le 12K+7e'+4(4K+4e+e')
 \quad\Longrightarrow\quad
 8T-28N\le 28K+11(K+6).
\]
The last inequality fails by 124158. This finishes the entire \(H_0=2\) quadratic W nonic case at the price stated at the start of this note.

## Lower top degrees

Suppose \(H_0\in\{0,1\}\) in the quadratic W nonic. For a list larger than **191296206788654622**, the following are necessary.

* All support conditions in nonic.md hold, and actual derivative weight is at most six.
* The quadratic part is precisely \(Q(X,Y)W^2\) with Q of Y degree four, five or six. In particular \(ZW^2\) is absent.
* In the case of Y degree six, \(Z^6\) is also absent and \(H\le5\).

Use the same larger mixed box as above. Initially derivative weight is at most seven on the surviving support, so replace 15,11,23 by 16,12,25 respectively in the weighted proper intersection calculation, and allow 18 exceptional members. This gives the stated price. The order threshold for \(2\le H\le6\) is 1581370, with the stronger 1590766 once \(H\le5\). Here the cap on site orders is \(9-H_0\).

The exact eliminations are in lowtop.py. As in octlow.md, assuming a horizontal coefficient reaches its current degree bound, use all its Y Hasse derivatives as available nonzero polynomials. The two-polar test uses a single list member avoiding the at most 18 exceptional roots of the two selected polynomials. For clarity, if a pair gives hit and miss orders \(h_s,m_s\) after nonnegative integer combination, with combined degree D, and
\[
     l s\le h_s+C,\qquad l s\le m_s+C+J,\qquad J\ge0,\quad l>0,
\]
then \(\sum s\le\lfloor(D+CN+J(N-A_*))/l\rfloor\). This is the test implemented by polar.dual. No independence is required between the two readings. The first group of steps removes \(E^2W,E^3,ZW^2\) and reduces other Y ceilings. Each group charges a maximum, since under the single oversized hypothesis every step is a polynomial identity.

Quadratic W is present, so Q is now nonzero. Test its exact Y degree. Degrees zero through two fail the two-polar bound directly. In degree three first allow the four Q polars alongside the polars of each trial coefficient. This excludes \(Z^6\), lowers H to at most five, and permits a second round at the stronger threshold. The remaining Q orders contradict the threshold. In degree six one joint test excludes \(Z^6\). These implications do not exclude all three surviving Y degrees.

# Linear W nonics with horizontal degree in E,W at least two

Use the hypotheses of v11 octhigh.md at degree nine. Write Fq for the horizontal coefficient of triple q in Z,E,W order. Use N=262144,K=134920,A=178469 as upper degree and lower agreement conventions. Assume a list larger than both the D=800 ordinary mixed price and the paired rank12 price. Apply the first reductions of octhigh to the capped order s=min(raw,9-H0) with surcharge 432 and tangent at six. Use nonic.tier with (800,221,156,610) minimized over compatible H>=2 and 2<=c<=min(6,H+1). Test each top coefficient via two Y polars as in octhigh with heights (9-z-e-w-i)K+z+2e+3w. This gives H0<=2, H<=5, c<=3 and derivative weight at most five. The only possible weight-five terms F=F011, B=F120, G=F201, C=F310, D=F500 have Y degree ceilings (6,4,5,3,1) for H0<=1, and (7,4,4,3,0) at H0=2. Assume F occurs, so the paired comparison gives sum s>=T=1658001.

## Corrected sextic and trace

If F has degree seven then H0=2. The corrected polar Q=F_Y+B+G has degree six and weight at most 6k+5. At x let w be the received value. Here are lower orders of the coefficients of Q at center w and its resultant with its Y derivative.
~~~
s   0123456   resultant
0   0000000       0
1   0000000       0
2   1000000       0
3   2100000       2
4   2110000       3
5   3211000       7
6   4321100      13
7   5432110      21
~~~
Use physical shift rows through order s-1 as in v11 octhigh, testing B and G columns plus the next F column multiplied by its Y index. For the resultant minimize over Sylvester permutations as in v11 nine. Translation preserves the resultant. Since 8T-35N>30K+55, its order sum would exceed the degree bound from v11 octlow. Hence Q has an irreducible positive-Y-degree factor of degree j occurring twice or more since the characteristic exceeds six.

Let Ui count sites with s>=i. Ignore at most five sites where the leading coefficient vanishes. Each degree j factor has weight at most jk+5 by additivity, and specializes without degree loss elsewhere. At s>=6 a repeated factor specializes to a multiple of (Y-w)^j since Q has at most one other root counting multiplicity. At seven its two-variable multiplicity is j since Q has multiplicity at least five and one unit lost on a repeated factor would lose two units. For j=2,3 the factor's nonzero resultant with its derivative has local order at least j-1 at six and d=j(j-1) at seven. The first uses the Sylvester assignment with orders (1,...,1,0), the second the multiplicity bound in octlow. But
~~~
 (j-1)(T-5N)+(d-2(j-1))(T-6N)-5d>dK+5(2j-1)
~~~
using U6+U7>=T-5N and U7>=T-6N. This excludes both degrees.

Write the repeated linear factor as aY-b, put u=b/a, and let v=-[Y^5]Q/(6[Y^6]Q) be the mean of the six roots. Here deg a<=5, deg b<=K+5. At most B'=K+5+N-A+5=218605 sites can match u or be ignored by evaluating af-b for one member different from u. If u differs from v, then U7<=K+10 by clearing denominators, since both centers equal w there. Ignored sites of order seven are also zeros of the cleared numerator since both the degree-six and centered degree-five coefficients vanish.

Whenever u=v all unignored sites of order at least five match u. Indeed there are at least four copies of w and two copies of u, and their mean would differ from u if the values differed. Hence U5<=B' then.

In either case the factor occurs at least three times. Otherwise evaluate Q/(aY-b)^2 at u and multiply by a^4, obtaining a nonzero polynomial of degree at most 4K+25. Its local orders at six and seven are at least two and three since multiplicities subtract and u matches there. For distinct centers the lower sum before discards is 2U6+U7>=2(T-5N)-(K+10). For equal centers it is at least 3(T-4N-B')/2. Both exceed 4K+25+15.

Now U5<=B' unconditionally by triple multiplicity. Hence U7>=T-4N-2B'>K+10, forcing u=v. The same mean argument with three copies each gives U4<=B'. The factor must occur at least four times since otherwise measuring the residual cubic at u after clearing a^3 gives degree at most 3K+20 and order sum at least U6+U7-10>=T-3N-2B'-10>3K+20. With four copies of u, the two copies of w at order at least three force U3<=B'. This contradicts T>2N+5B'.

## Further forced identities

Using Y Hasse derivatives, test the following polars successively.
~~~
B[4]+2 C[3]
F[5]+G[4]-C[3]
F[1]+B+G
~~~
At every step include all earlier coefficient identities at every center as in octhigh. On a nonzero polar choose a list member with nonzero evaluation. For order i derivatives of a coefficient with horizontal degree h the degree debit is (9-h-i)K+5, common across a row. Thus the one-polar dual in linear.py bounds sum s. The first row gives at most 1588266, forcing the identity in every EW case. At H0=2 and H>=3 the second gives 1664240, forcing the identity by rank12.STRONG. Its linear term in Y is six times the degree-six coefficient of F, so F now has degree at most five. At H0=2 and H=5 the third gives 1668513, forcing that identity by rank12.H5. The following tests treat lower EW degrees.

## Adaptive rank with a polar

Here 3<=H<=5. Use the actual cofactor caps of rank12 and the worst H=5 correction. For a nonzero polar of height at most h in X after evaluation, let m_s and j_s be the order lower bounds at misses and hits from nonic.table. At most nine polynomials in the list can annul it identically by its Y degree. For every other member take

~~~
ell_s = L-a(j_s-m_s).
~~~

The sum of ell_s over its hits is at least LA-ah+a sum m_s, the final sum over all sites. This follows by adding the local polar orders and using their global bound h. Use the notation n,d,J,J' of rank12, taking the backward slope sigma of J' at L. For these varying lengths a sufficient positive dimension test is

~~~
n(LA-ah)-Kd-432 sigma-12 max_s(full_s-extra_s)
 > N max_s(J(ell_s)-J'(ell_s-s)+extra_s-na m_s).
~~~

Indeed the preceding common lower bound on weighted agreement permits the same global degree widths as in rank12 with that agreement in place of LA. At a site where the raw physical order exceeds s, allow the full error and use the slope sigma to pay the excess. Convexity and ell_s<=L justify this common slope. All ell_s are at least 679, the lower limit for pairing. Use signed widths as in the global flag lemma. The weighted intersection price is unchanged, with the excluded rows covered by the 18 deletions. Tests are alternatives on the original list so the maximum price suffices.

For H0=2 use the known bound deg F<=5 and the first two forced identities above. Test first F[1]+B+G with (L,a)=(751,18) and then F[2]-C with (742,21), adding each identity once forced. The top coefficients now force deg F<=4, checked by linear elimination on their Y coefficients. Test F itself with this cap and (742,21), excluding all these cases. For H0<=1 use the enlarged support from H0=1, allow capped orders through nine, and include only B[4]+2 C[3]. Test F with degree cap three and (742,21), excluding deg F<=3.

## Horizontal degree two and residual quartic

For H=2 test each possible degree d of F from zero to five. Every Y Hasse derivative up to d is nonzero since d is below the characteristic. Apply the two-polar bound to F using the support restricted to H<=2, with no forced identities needed. For d=5 and H0<=1 use the sum of its third, fourth and fifth Y polar orders, each with weight one half. Specifically for weights a_i divided by b, the bound on b sum s is the sum of a_i times the corresponding heights, plus A times the maximum of b s minus the weighted hit orders, plus N-A times the analogous miss maximum. The maximizing miss expression is at least the hit maximum, so at least A hits suffice. Use a common list member not annulling any polar. The largest bound on sum s is 1650164.

It remains here to record the lower order data for 3<=H<=5, H0<=1 and d=4 or 5. Include B[4]+2 C[3] and enlarge the support to that of H0=1, testing s through nine. If deg G=5, the two-polar bound using F and G gives at most 1580570. Hence deg G<=4. Lower bounds on the orders in X of the successive centered Y coefficients of F, starting with degree zero, are
~~~
s     d=4     d=5
0    00000   000000
1    10000   100000
2    21000   210000
3    21100   211000
4    32110   321100
5    43211   432110
6    54321   543211
7    54322   543221
8    65432   654322
9    76543   765433
~~~
Each forced zero in these orders is checked by reduction against the local physical rows and coefficient identities. For degree four use the grouped factors and coefficient assignment of quadratic.md with height excess (7-d)K+5 in place of (7-d)K+6, since the derivative weight of EW is five. The certificates in linear.py give the following bounds on sum s.
~~~
((1,1),(1,3))  1643784
((2,1),(1,2))  1641645
((4,1),)       1652588
((2,2),)       1601457
~~~
The fourth power pattern and degree five use the companion arguments. The degree six case is also treated separately.

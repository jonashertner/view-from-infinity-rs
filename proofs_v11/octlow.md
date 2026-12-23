# Linear W with g equal to one

Assume the static hypotheses, \(b\in\{8,9\}\), W present and \(g=\max(e+w)=1\) on horizontal exponents \((z,e,w)\). Thus the mixed degree \(c=\max(e+2w)\) is two. Put \(N=262144, K=134920, A_*=178469\).

**Conclusion.** Either the entire list has size at most \(S_b+T_{b,800}\) of v8 flags.md, bounded by 49582269960625875 for eight and 72944443047918175 for nine, or \(H_0\le2\) and the following table gives all allowed horizontal terms and their Y degree ceilings. Write \(d=b-8\).

| Term | \(H_0=0\) | \(H_0=1\) | \(H_0=2\) |
|---|---:|---:|---:|
| 1 | 8+d | 8+d | 8+d |
| W, E, Z | 6+d | 7+d | 7+d |
| ZW, ZE, Z squared | 5+d | 5+d | 6+d |
| Z squared E | 3+d | 3+d | 3+d |
| Z cubed | 4+d | 4+d | 3+d |
| Z fourth | 2+d | 2+d | 2+d |

In particular \(H=\max(z+e+w)\le4\) and \(r=\max(z+2e+3w)\le4\). Entering this residual case costs nothing.

## Order test

Use the shifted order \(s_x\) of v10 upper.md and cap at \(s=\min(s_x,b-H_0)\), with \(H_0\) the maximum horizontal degree in the degree-b part. At zero eta the coefficient of order \(b-H_0\) and horizontal degree b is the top horizontal part with Y removed times \(Z^{b-H_0}\). A nonzero coefficient of that part has degree at most twelve in X by true weight. At its at most twelve roots primitivity bounds the order by \(4b\) as in v10 upper.md. Hence the excess over the capped sum is at most \(48b\).

Apply (U1) of v10 upper.md with b in place of seven, \(t=\lfloor 2b/3\rfloor\) in place of the tangent order four and the above excess. Use the same mixed box \((800,221,156)\), cofactor box \((800-b,221-H,154)\), and length 610. Thus the cofactor slope is \(J'(610-t)-J'(609-t)\). Both signed differences and the slope are positive. For \(1\le H\le b\) the minimum capped limits are 1397360 and 1577212, at least \((b-3)N\) in each case. This disposes of \(H_0\ge3\).

## Polar induction

Assume a larger list. At the three remaining values of \(H_0\) start all triples with \(e+w\le1\), \(z+e+w<b\) and ceiling \(d_q=b-z-e-w-\mathbf1_{z+e+w>H_0}\). Use the minimum available order test over \(1\le H\le\max_q(z+e+w)\) in the current support.

Suppose the top Y power of a horizontal coefficient \(F_q\) is present. Apply the two-polar criterion of v10 polar.md, adding \((b-7)K\) to each septic degree expression, giving \(D_j=(b-z-e-w-j)K+z+2e+3w\). There is a single member making both polar evaluations nonzero, since the characteristic exceeds b and the two polynomials together exclude at most \(2b\) members over the rational function field. The local matrix of v10 upper.md uses all orders through \(b-H_0\).

Each time the capped sum bound meets the order test, the proposed top Y power is impossible. Reduce those ceilings together and repeat. The first three runs take seven rounds each and the last three take eight. Their printed final supports are exactly the table above. These implications are all made for the same R, with no addition of costs across rounds.

# The EW coefficient at horizontal top degree two

Here \(b=8,H_0=2\), W is linear, \(g=2\), and every horizontal term other than EW has derivative weight at most four. Suppose
\(Q=[EW]R\ne0\), where this takes Z exponent zero. Then the whole list costs at most \(S_8+T_{8,2000}\le123480611652555852\).

In this case \(2\le H\le4,c=3\). Use the preceding order test with box \((2000,553,390)\), length 1525, tangent at five and excess 384. The least capped limit is 1426620. Assume the stated bound fails, so
\[
 \sum s\ge T=1426621,\qquad s=\min(s_x,6),\qquad U_i=\#\{x:s\ge i\}.
\]
For exact Y degree zero through five of Q, apply the two-polar calculation above to Q alone, using the full allowed support. The six upper bounds are 1071669, 1155344, 1239019, 1322694, 1318421, 1402096. Thus Q has Y degree six.

At a site with received value w let \(q_i(X)=[y^i]Q(X,w+y)\). The matrix test gives these lower bounds on the orders of \(q_0,\ldots,q_6\).
\[
\begin{array}{c|rrrrrrr}
s=4&3&2&2&1&0&0&0\\
s=5&4&3&2&2&1&0&0\\
s=6&5&4&3&2&2&1&0
\end{array}
\]
Also \(q_0(x)=0\) if \(s\ge1\). The table implies multiplicity at least \(s-1\) in the two variables at \((x,w)\) and multiplicity at least s in the specialized Y polynomial for these three rows.

## Resultants with the Y derivative

For a polynomial F of Y degree n with coefficient heights \(\deg_X F_i\le(n-i)K+5\), the resultant with its Y derivative has degree at most \(n(n-1)K+5(2n-1)\). Indeed every Sylvester determinant term uses \(2n-1\) coefficients with sum of original Y indices \(n^2\), by adding output column numbers, subtracting row shifts, then adding n for the differentiated rows. Translation by w preserves the resultant. At a point of multiplicity at least m, \(0\le m\le n\), its order is at least \(m(m-1)\). A Sylvester row of shift i has entries in column j of order at least \((a-j)_+\) with \(a=m+i\) on F rows and \(a=m-1+i\) on derivative rows. Both shifts start at zero and run through \(n-2,n-1\) respectively. Minimum assignment cost pairs sorted a with sorted j by the two-term convex exchange inequality. The finite sums are checked for all \(m\le n\le6\).

For squarefree Q over the rational function field this resultant is nonzero since the characteristic exceeds six. The local bound is at least \(8s-28\) at every site, giving
\[
         8T-28N=4072904>30K+55.
\]
Consequently Q has an irreducible factor F of positive Y degree n occurring at least twice. Work in the polynomial ring, clearing contents by Gauss's lemma. The Y leading coefficient of Q has X degree at most five. All factors of positive Y degree n have weighted degree at least \(nk\), and weighted degrees add under multiplication. Since Q has weight at most \(6k+5\), each F obeys the displayed coefficient bounds.

Ignore at most five sites where Q loses degree. At \(s\ge5\) every repeated factor F specializes to a scalar times \((Y-w)^n\), since Q has at most one other root counting multiplicity. At \(s=6\), the two-variable multiplicity of F is n. Indeed multiplicities add, no factor can exceed its Y degree here, and a repeated factor with a deficit would force a deficit of at least two for Q. If \(n=2,3\), the nonzero resultant of F with its Y derivative has order at least one at the former sites and at least \(n(n-1)\) at the latter. Using \(U_5+U_6\ge T-4N,\ U_6\ge T-5N\) gives the contradiction
\[
 T-4N+(n(n-1)-2)(T-5N)-5n(n-1)>n(n-1)K+5(2n-1).
\]

## A moving center for the repeated affine factor

The remaining F has \(n=1\). Choose a candidate with \(F(X,f)\ne0\). Thus \(U_5\le B=K+5+N-A_*+5\) by its degree, the number of misses and the five ignored sites. Write \(a_i=[Y^i]Q\), put \(u=-a_5/(6a_6)\), and define
\[
 C_i=(6a_6)^{6-i}[y^i]Q(X,u+y).
\]
Each \(C_i\) has degree at most \((6-i)(K+5)+5\) by expanding at zero. At every unignored site with \(s=6\), \(u(x)=w\) by \(q_5(x)=0\). Expansion using the \(q_j\) instead now bounds the order of \(C_i\) by at least \(\min_{j\ge i}(\operatorname{ord}_x q_j+j-i)\), in particular at least \(5,4,3,2,2\) for \(i=0,\ldots,4\). Since \(U_6\ge T-4N-B\), even twice \(U_6-5\) exceeds \(2K+15\). Hence \(C_4=0\).

At an unignored site of order at least four the specialized F must now vanish at w. Otherwise Q specializes to
\(a_6(x)(Y-w)^4(Y-v)^2\) with \(v\ne w\), from the two multiplicities. Its center is \((4w+2v)/6\), and the centered fourth coefficient divided by \(a_6(x)\) equals \(-2(w-v)^2/3\), impossible. Thus \(U_4\le B\) by the same candidate. But
\[
 U_6\ge T-3N-2B>3K/2+100.
\]
The other four \(C_i\) must vanish too by the indicated orders and degrees. The fifth coefficient vanishes by construction. Thus \(Q=a_6(Y-u)^6\) over the rational function field. At all unignored sites of order at least one, \(q_0(x)=0\) forces \(w=u(x)\). Choose a candidate distinct from u and apply the degree bound \(K+5\) to \(6a_6 f+a_5\). Then \(U_1\le B\), contradicting \(6B<T\). This proves the EW claim.

# A corrected fourth polar for E squared

Under \(b=8,H_0=2,r\le4\), W present and \([Y^6 E^2]R\ne0\), the whole list costs at most \(2+S_8+T_{8,2000}\le123480611652555854\). This includes any proportionality between the coefficients of ZW and E squared. No extra restriction on the coefficients of \(Z^2E,Z^4\) is needed. Their Y degrees may be four and three respectively.

Let \(F_q\) be the coefficient of precisely the indicated horizontal monomial. Define
\[
 D=\partial_Y^{[4]} F_{E^2}+\partial_Y^{[3]}F_{Z^2E}
                            +2\partial_Y^{[2]}F_{Z^4}.
\]
Its leading term in Y is \(15[Y^6E^2]R\) times \(Y^2\). It therefore vanishes identically on at most two members. On all others the polynomial \(D(X,f)\) has degree at most \(2K+4\).

At x with received value w write B for the physical substitution in the order test. Denote by \(L_{a,i,l}\) its coefficient of \(t^{4+a+i-l} Z^{4+i+l} E^{2-l}\), with W and eta exponents zero. Then
\[
 [t^a y^i]D(x+t,w+y)=\sum_{l=0}^2 c_l L_{a,i,l},
\]
where \((c_0,c_1,c_2)=(1,4,9)\) for \((a,i)=(0,0),(1,0)\) and \((5,24,63)\) for \((a,i)=(0,1)\). This follows by expanding each input \(t^j y^m Z^z E^e W^v\), using \(y=tZ-t^2 E+t^3 W+t^4\eta\). The integer certificate in octlow.py checks every such input, including all shifts j below six. Higher shifts cannot contribute. Thus on hits \(D(X,f)\) has order at least \((s-4)_+\). For any remaining member
\[
               \sum_{\rm hits}(s-4)_+\le2K+4.
\]

Use mixed box \((2000,553,390)\), cofactor box \((1992,553-H,388)\). Put \(i=\max(s,4)-5\), and give this site length \(L_i=1525-47i\). Every remaining member covers length at least
\[
                L_{\rm min}=1525A_*-47(2K+4-A_*).
\]
Use the same counts, degree sums and rank functions as above. For \(2\le H\le4\), \(i=-1,0,1\), the script verifies
\[
 (n-n')L_{\rm min}-K(d_0-d'_0-8n')-384\sigma
       > N\{J(L_i)-J'(L_i-5-i)\},\quad
 \sigma=J'(1472)-J'(1471).
\]
Orders below four cost no more than the comparison at four. Only order six can incur excess and its length is 1478. Hence convexity bounds the total extra cost by \(384\sigma\). Averaging the strict tests over the sites gives the second equation on the remaining nonzero separant list by the signed rank comparison. Charge the two possible exceptions once, then the zero separants and the proper intersection on disjoint parts. This proves the stated bound.

# Every septic quadratic or cubic in W

**Theorem U.** Use the pinned v9 setup with total jet degree seven and W degree \(u=2\) or 3. Put \(N=262144\), \(k=131071+h\), \(201\le h\le3849\), \(K=134920\), \(A\ge A_*=178469\). The whole list has size at most
\[
 \left\lfloor42\left(\frac{N(1+10k)}A+5\right)^2\right\rfloor
 +\left\lfloor5600\left(\frac{N(1+12k)}A\right)^2\right\rfloor
 \le31835676014713788 .
\]
The estimate includes nonisolated solutions and allows different hit sets. The proof removes possible highest Y coefficients successively under the hypothesis of an oversized list. A translation invariant handles the one coefficient resisting the elementary tests.

## 1. Order budget

Take the primitive part in X. Write H for degree in \(Z,E,W\) together and c for degree at weights \((0,1,2)\) on those slots. Write \(H_0\) for the maximum horizontal degree in the part of jet degree seven. At site x with word value w let \(s_x\) be the t order of
\[
 B=R(x+t,w+tZ-t^2E+t^3W+t^4\eta,Z,E,W).
\]
Use \(s=\min(s_x,7-H_0)\) and \(U_j=\#\{x:s\ge j\}\). The cost of capping is at most \(12\cdot28=336\) in the sum of orders. Indeed at \(\eta=0\) the horizontal degree-seven part at order \(7-H_0\) is \(Z^{7-H_0}\) times the corresponding leading horizontal coefficient with its Y power removed. A nonzero X coefficient has degree at most twelve by true weight. At its roots primitivity gives \(s_x\le28\) by extracting a coefficient of \(t^{4i}\eta^i\).

Use the mixed box \((800,221,156)\), cofactor box \((793,221-H,156-c)\), and length 610 of v9 mixed.md and sweep.md. For the two boxes use \((n,d,J)\) and \((n',d',J')\), recording the number of jet monomials, sum of total jet degrees and the local rank function. Put
\[
 \sigma=J'(606)-J'(605),\qquad
 G=(n-n')610A_*-(d-d'-7n')K-N(J(610)-J'(606)).
\]
Both signed dimension differences and \(\sigma\) are positive. It suffices that
\[
 \sum_x s\le B(H,c)=4N+\lfloor (G-1)/\sigma\rfloor-336.       \tag{U1}
\]
This is the integer tangent at order four in v9 sweep.md. The cofactor subtraction makes the local rank concave in order. The strict comparison forces a second equation of jet degree at most 800 on the complement of the zero separant list. The two disjoint prices in the theorem are the ordinary prices of v8 flags.md on the zero separant list and that proper intersection.

All profiles have \(2\le H\le7\), \(4\le c\le\min(2H,6)\). The minimum of (U1) is 1119029, so \(H_0\ge3\) is covered. The verifier prints all sixteen limits. In the remaining proof a tentative support supplies upper bounds on H and c. We always take the minimum of (U1) over all profiles satisfying these bounds.

## 2. Removing coefficients

Suppose the theorem fails, so the list has more than seven members. Fix \(H_0\in\{0,1,2\}\) and the exact u. For each horizontal exponent triple \(q=(z,e,v)\) store an upper bound d on the Y degree of \(F_q=[Z^z E^e W^v]R\). Initialize with all nonnegative triples with \(h_q=z+e+v\le6\), \(v\le u\), \(e+2v\le6\), \(r_q=z+2e+3v\le12\), and
\[
                    d=7-h_q-\mathbf1_{h_q>H_0}.
\]
This contains the actual support and is preserved by translation in Y. A negative d means the triple is absent.

For each order \(s=0,\ldots,7-H_0\), write \(y=Y-w\). Use independent variables for coefficients of \(t^a y^i Z^z E^e W^v\) in the local expansion of R for all allowed triples, \(0\le i\le d\), \(0\le a<s\). Require every coefficient of B below order s to vanish. A unit column contributes
\[
 (-1)^k\binom{i}{j}\binom{i-j}{k}\binom{i-j-k}{l}
\]
to row
\[
        (a+j+2k+3l+4m,\ z+j,\ e+k,\ v+l,\ m),\qquad j+k+l+m=i,
\]
where all indices are nonnegative and the first row index is below s. The four expansion indices are local dummy indices.

Define \(m_i(s)\) for this q as the first a whose coefficient unit vector is outside the row span, using s if all are in it. Then
\[
               \operatorname{ord}_x [y^i]F_q(X,w+y)\ge m_i(s).
\]
Indeed each row annihilates the actual coefficients. Row operations over the prime field suffice in every extension. The script processes rows in increasing t order, keeping each normalized pivot at its greatest nonzero column. Earlier rows do not involve newly introduced columns, so earlier certified zeros persist.

If the coefficient at d is nonzero, then for each \(0\le j\le d\) the Y Hasse derivative of order j is a nonzero polynomial of degree \(d-j\) in Y, since \(p>7\). Pick a list member f making \(Q=(\partial_Y^{[j]} F_q)(X,f)\) nonzero by the root bound over \(L(X)\). True weight gives \(\deg Q\le D=(7-h_q-j)K+r_q\). With \(\epsilon=1\) for a hit of f and zero otherwise, translation gives
\[
 \operatorname{ord}_x Q\ge b_\epsilon(s)
   =\min_{j\le i\le d} \{m_i(s)+(i-j)\epsilon\}.
\]
For positive coprime integers \(a,b\le7\), compute
\[
 c_\epsilon=\max_{0\le s\le7-H_0}\{bs-a b_\epsilon(s)\}.
\]
The order-zero column gives \(c_0\ge c_1\ge0\). Summing and using at least \(A_*\) hits yields
\[
             \sum_x s\le
     \left\lfloor\frac{aD+c_0(N-A_*)+c_1 A_*}{b}\right\rfloor .        \tag{U2}
\]
The representative f and derivative j can change between tests. Each test is a separate implication for the sum determined by R and the word.

Take the minimum of (U2) over the displayed ranges of j,a,b. If it is at most the current limit, a nonzero coefficient at d would prove the theorem, contradicting the oversized list. Decrease d by one at each such triple simultaneously, then recompute. Each round uses only hypotheses from earlier rounds.

## 3. The remaining leading coefficient

Only \(H_0=u=2\) needs an additional step. The checked support at that round has \(H\le4,c\le4\), with
\[
 [W^2]R=F(X,Y)=\sum_{i=0}^5 a_i(X)Y^i,\qquad
 [Z^3W]R=T_0(X)+T(X)Y .
\]
The limit is 1203224 and \(s\le5\). We show that \(a_5\ne0\) suffices. The X degrees satisfy \(\deg a_i\le (5-i)K+6\), \(\deg T\le2K+6\).

Set \(q_i=[y^i]F(X,w+y)\), keeping w constant in X. Write \(B_{azevm}\) for coefficients in B with exponents of \(t,Z,E,W,\eta\) in that order. All left sides below are evaluated at x. Direct expansion gives
\[
\begin{aligned}
 T &=B_{14010},& q_2&=B_{22020},\\
 q_3 &=B_{33020}-B_{14010},& q_4&=B_{44020},\\
 q_2'&=B_{32020}-B_{42011},&
 q_3'-T'&=B_{43020}-2B_{24010}.
\end{aligned}
\]
For example \(B_{43020}\) contains \(q_3'+T'\) plus twice the local \(y^2Z^2W\) coefficient. Subtracting twice \(B_{24010}\) cancels that coefficient and changes the sign of \(T'\). The checker verifies all six identities on every input monomial of each X order zero through four.

The polynomial
\[
 G_3=5a_5(a_3-T)-2a_4^2
     =5a_5(q_3-T)-2q_4^2
\]
is independent of the site, since \(q_4=a_4+5wa_5\) and \(q_3=a_3+4wa_4+10w^2a_5\). Every site at order five gives a double zero. If \(G_3\ne0\), its degree is at most \(2K+12\), so \(\sum s\le4N+U_5\le4N+K+6=1183502\).

Now let \(G_3=0\) and use the rational center \(u_*=-a_4/(5a_5)\). Except at up to six zeros of \(a_5\), this center is regular. At each nonexceptional site of order at least four, \(q_3(x)=T(x)=0\), hence \(q_4(x)=0\) and \(u_*(x)=w\). The polynomial
\[
          G_2=(5a_5)^3 (\partial_Y^{[2]}F)(X,u_*)
\]
has degree at most \(3K+24\) by expansion. Each nonexceptional site with \(s\ge4\) contributes a zero by \(q_2(x)=0\), and each such site with \(s=5\) contributes a double zero. Indeed \(q_2'(x)=0\) and the linear term in \(u_*-w\) has coefficient \(3q_3(x)=0\) at that site. Therefore if \(G_2\ne0\),
\[
             \sum s\le3N+U_4+U_5\le3N+3K+24+12=1191228 .
\]

If \(G_2=0\), expansion at the center has cubic coefficient T because its quartic coefficient is zero and \(G_3=0\). Its quadratic coefficient is zero. At every nonexceptional site with \(s\ge3\),
\[
    0=q_2(x)=3T(x)(w-u_*(x))+10a_5(x)(w-u_*(x))^3 .
\]
Here \(T(x)=0\), so the center equals w. Choose a list member with \(5a_5 f+a_4\ne0\), possible since at most one makes the relation an identity. This polynomial has degree at most \(K+6\) and vanishes on every hit of order at least three outside the six exceptions. Hence
\[
             \sum s\le2N+3U_3\le2N+3(N-A_*+K+12)=1180109.
\]
All three alternatives are below 1203224. Thus decrease the Y bound at \((0,0,2)\) from five to four, then continue (U2).

## 4. Finite certificate

The table lists the numbers of highest coefficients removed in successive rounds. A star marks the sole use of Section 3. The last column is the minimum margin in (U1) over the ordinary tests that remove a coefficient.

| \(H_0\) | u | Successive numbers | Least margin |
|---:|---:|---|---:|
| 0 | 3 | 19,18,26,10,12,9 | 70882 |
| 1 | 3 | 19,18,26,10,12,9 | 78570 |
| 2 | 3 | 21,20,27,15,10 | 34372 |
| 0 | 2 | 19,18,23,9,10,7,7,2,3,3,2 | 12017 |
| 1 | 2 | 19,18,23,9,10,7,8,4,3,3,2 | 12017 |
| 2 | 2 | 20,18,24,13,8,7,4,1*,1,1,3,3,2 | 15449 |

All terms of W degree u disappear, contradicting the exact W degree. This proves the bound without adding charges from different coefficients, centers or profiles. The computation in upper.py uses mixed.py and recomputes the table without numerical optimization libraries.

For Lean separate equality of each row expansion on unit columns, verification of row-span inclusions by pivot combinations, and the finite list of integer inequalities (U2). Induct on the number of permitted monomials. The center argument needs only Hasse expansion through order five and a univariate root bound.

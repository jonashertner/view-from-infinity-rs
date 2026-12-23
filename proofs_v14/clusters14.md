# Simultaneous alignment of factors of the EW coefficient

Use the degree ten support of v13 lin13.md with W linear, actual derivative weight five, \(F=[EW]R\) of Y degree \(d=7\) or 8, and the identity P8. Put \(N=262144\), \(k\le134920\), \(A\ge178469\). As in v13 group13.md let \(s\) at a site \((x,w)\) denote the physical order capped at \(10-H_0\), and write \(S=\sum_x s\). The cap is eight when \(d=8\). For \(d=7\) use the longer table through ten. Each test below concerns the entire list on its stated factor pattern. The rank comparisons use the prices in v13 rank13.md, including the allowance for deletions.

## Local weights and global degrees

Write \(F=C(X)\prod_i P_i(X,Y)^{r_i}\) with \(P_i\) the primitive squarefree group of positive Y degree \(n_i\) and multiplicity \(r_i\), grouped over the coefficient field by increasing multiplicity. In particular these groups need not be irreducible. Define
\[
 e_i=\operatorname{wt}_{1,k} P_i-kn_i,\qquad
 \deg C+\sum_i r_i e_i\le (8-d)k+5.
\]
Each excess is nonnegative by the leading term. The inequality follows from additivity of weighted degree and the weight \(2k-5\) of EW.

Set \(T=X-x\), \(y=Y-w\). Use \(v_j\) from `align13.vals(d)[s]`, the v13 lower order of \([y^j]F(x+T,w+y)\) obtained by linear elimination in the physical shift. Put \(c=\min(s,\operatorname{ord}_x C)\). Since the primitive product has a unit coefficient, \(c\ge\min_j v_j\). For each group let \(a_i\) be the total multiplicity at \((x,w)\), and \(b_i\) the multiplicity of w in \(P_i(x,Y)\). Primitivity gives a nonzero specialization, hence \(0\le a_i\le b_i\le n_i\) and both are zero or both positive.

Give \((T,y)\) the integer weights \((t,z)\), with \(1\le t\le8\) and \(0\le z\le t\). Minimum weight is additive on products because initial forms multiply in a domain, even for \(z=0\). The term of total degree \(a_i\) and the term \(T^0y^{b_i}\) bound the minimum weight of the group from above. Thus
\[
 ct+\sum_i r_i\min(a_i t,b_i z)\ \ge\ \min_j(t v_j+zj).
\]
Clipping content preserves this inequality since \(v_0\le s\). The function `states` enumerates a superset of all local states by these tests.

For \(n_i\ge2\) let \(D_i\) be the determinant assignment lower bound for the order of \(\operatorname{Res}_Y(P_i,\partial_Y P_i)\). In the translated coefficients use
\[
 w_j=\max(a_i-j,\mathbf1_{j<b_i}).
\]
These are order lower bounds by both multiplicities. The function `deriv` minimizes the sum of the selected \(w_j\) in the Sylvester determinant, taking \(w_{j+1}\) for a derivative coefficient of index j. The resultant is translation invariant and nonzero by squarefreeness and characteristic greater than eight. A term selects \(n_i-1\) coefficients of the group and \(n_i\) of its derivative with combined index sum \(n_i(n_i-1)\) after removing the row shifts. The coefficient degrees are at most \((n_i-j)k+e_i\) and \((n_i-1-j)k+e_i\) respectively. Consequently
\[
 \sum_x D_i\le n_i(n_i-1)k+(2n_i-1)e_i.
\]

Let \(I_i=\mathbf1_{b_i=n_i}\). Write \(L_i,M_i\) for the leading and penultimate coefficients of \(P_i\). Whenever \(I_i=1\), specialization is a nonzero multiple of \((Y-w)^{n_i}\). Thus \(L_i(x)\ne0\) and the mean root \(u_i=-M_i/(n_i L_i)\) specializes to w. Delete at most two list members equal identically to one of these means. For every remaining member f, each hit with \(I_i=1\) is a root of the nonzero polynomial \(n_i L_i f+M_i\) of degree at most \(k+e_i\). In particular
\[
 \sum_{x\text{ hit by }f} I_i\le k+e_i,\qquad
 \sum_x I_i\le k+e_i+N-A.
\]
The latter uses any one remaining member. If none remains the list is already bounded. All mean conditions may hold simultaneously, and no common hit set is assumed.

## Cubic and quadratic groups, and the fourth power of a line

For C32, the pattern \(((3,1),(2,2))\), enumeration in `clusters14.check` proves
\[
 3s\le11+6c+3D_2+D_1+I_1.
\]
The excess coefficients are 6 and 9, at most \(6r_i\). Therefore
\[
 S\le\left\lfloor\frac{11N+6(k+5)+6k+6k+(k+N-A)}3\right\rfloor
 \le1843589.
\]
For Q4, the pattern \(((2,2),(1,4))\), the certified inequality is
\[
 s\le2+2c+4I_2+2I_1.
\]
Charging excess and content at rate two yields
\[
 S\le2N+10+6(k+N-A)\le1835868.
\]
Both bounds are within the weight five limit 1869000 of v13 rank13.md.

## Quadratic squared and linear cubed

For Q3, the pattern \(((2,2),(1,3))\), use site length
\[
 L=2050-90I_1-180I_2.
\]
Each undeleted member has total hit length at least \(2050A-270k-90e_1-180e_2\). Use the wide comparison from v13 rank13.md with total and derivative caps \((2400,1032)\) and cofactor caps \((2390,1027)\). In v13 align13.md notation let n be the monomial count difference and \(d_0\) the jet degree sum difference minus ten times the cofactor count. With lower rank functions \(J,J'\) for these boxes let
\[
 C_L(s)=J(L)-J'(L-s)+\mathrm{extra}_{L,s},\qquad
 \sigma_L=J'(L)-J'(L-1).
\]
The values from `align13.data` are
\[
 n=1091498233,\qquad d_0=1332733142630,\qquad
 \mathrm{fee}=\max_L(480\sigma_L+12\,\mathrm{full}_L)=24723761372688,
\]
where the maximum uses the four possible lengths. Indeed the cap can fail at at most twelve sites by the top coefficient argument in v13 lin13.md. At each such site the raw order is at most 40 by primitivity. Inverting the shift to recover the original polynomial costs at most four orders per power of the auxiliary variable and its degree is at most ten. Thus convexity of the cofactor count charges at most \(40\sigma_L\) at that site beyond the capped order, and the full correction suffices without pairing. Taking the maximum of the combined debit per site gives the stated fee.

Set \((q,B,x_0)=(617851978384,83436443437,13728206280)\). On every enumerated local state the verifier proves
\[
 C_L(s)\le q+Bc+x_0D_1.
\]
After charging the length loss, the excess coefficients are \(90n+3x_0\le2B\) and \(180n\le3B\). Hence the signed rank difference is at least
\[
 n(2050A-270k)-d_0 k-\mathrm{fee}-Nq-B(k+5)-2kx_0
 \ \ge\ 2810242266960641>0.
\]
The minimum occurs at the largest k and smallest A. This is the strict criterion of v13 align13.md for a proper second equation. The wide whole-list price 170036288967598322 allows the two deletions.

## Square of a primitive quartic

For \(((4,2),)\) write \(F=CJ^2\) with J primitive squarefree, excess e and leading coefficients \(\ell,m\) of degrees at most \(e,k+e\). Here \(\deg C+2e\le5\), so \(e\le2\). Omit zeros of \(C\ell\), at most five sites contributing at most 40 to S. On every other site, minimum weight doubles on squaring and C is a unit. The order of \([y^j]J(X,w+y)\) is at least
\[
 p_j=\max_{1\le t\le8,\ 0\le z\le t}
 \left\lceil\frac{\min_i(t v_i+z(i-2j))}{2t}\right\rceil.
\]
The resulting profiles and determinant minima D, computed by `profile` and `deriv`, are

| s | \((p_0,p_1,p_2,p_3,p_4)\) | D |
|---|---|---|
| 0 | (0,0,0,0,0) | 0 |
| 1, 2 | (1,0,0,0,0) | 0 |
| 3 | (1,1,0,0,0) | 1 |
| 4 | (2,1,0,0,0) | 2 |
| 5 | (2,1,1,0,0) | 3 |
| 6 | (3,2,1,0,0) | 6 |
| 7, 8 | (3,2,1,1,0) | 7 |

Put \(u=-m/(4\ell)\). First suppose \(J(X,u)\ne0\). At \(s\ge7\) the specialized roots all equal w, so \(u(x)=w\) and \(\min_j(j+p_j)\ge3\). Thus the polynomial \(\ell^4J(X,u)\) of degree at most \(4k+5e\le4k+10\) has order at least three there. The rows satisfy
\[
 9s\le36+3D+15\mathbf1_{s\ge7}.
\]
Using \(\sum D\le12k+7e\le12k+14\) gives
\[
 S\le40+\left\lfloor\frac{36N+3(12k+14)+5(4k+10)}9\right\rfloor.
\]

If \(J(X,u)=0\) identically, squarefreeness gives \(J_Y(X,u)\ne0\). At \(s\ge5\) the table forces at least a triple root w. Since \(u(x)\) is also a root and the sum of the four roots is \(4u(x)\), either it equals w or \(4u(x)=3w+u(x)\), again forcing equality. Hence the order of \(\ell^3J_Y(X,u)\) there is at least \(\min_{j\ge1}(j-1+p_j)\). The table gives
\[
 s\le4+2\min_{j\ge1}(j-1+p_j)
\]
for these sites. For smaller s the constant four suffices. The cleared derivative has degree at most \(3k+4e\le3k+8\), so \(S\le40+4N+2(3k+8)\).

The function `square_bound` takes the maximum of these mutually exclusive bounds before comparing with any rank cutoff.

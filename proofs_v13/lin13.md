# Linear W in degree ten

Consider one primitive equation under the degree-ten hypotheses in README.md. Let
\(q=(z,e,w)\) denote powers of \(Z,E,W\), with \(w\le 1\).
Write \(H,c,r\) for the actual maxima of \(|q|,e+2w,z+2e+3w\), and
\(H_0\) for the maximum horizontal degree on the degree-ten layer.
Assume a list larger than the ordinary, adaptive, fixed derivative and weight-four flow prices used below. Then \(H_0\le 2\), \(r\le 5\), and the following table bounds Y degrees. The only extra terms allowed are the five explicitly shown on the last five lines.

| Term | \(H_0=0\) | \(H_0=1\) | \(H_0=2\) |
|---|---:|---:|---:|
| constant | 10 | 10 | 10 |
| Z, E, W | 8 | 9 | 9 |
| Z squared, ZE, ZW, E squared | 7 | 7 | 8 |
| Z cubed, Z squared E | 6 | 6 | 6 |
| Z fourth | 5 | 5 | 4 |
| EW (F) | 7 | 7 | 8 |
| Z E squared (B) | 5 | 5 | 5 |
| Z squared W (G) | 6 | 6 | 5 |
| Z cubed E (C) | 4 | 4 | 4 |
| Z fifth (D) | 2 | 2 | 1 |

Moreover \(B^{[5]}+2C^{[4]}=0\), using Hasse derivatives in Y.
This is an equation of polynomials over the base field. It holds also when some terms of the support are absent. The function `residual` and tuple `P8` in lin13.py encode this conclusion.

## Initial support

Use \(K=134920,A=178469,N=262144\). At every site x with received value v let s be the physical order capped at \(10-H_0\). By the top coefficient test of v10 upper.md the cap reduces the total by at most 480 and affects at most twelve sites. Use the mixed box of v11 nonic.md with input caps \((800,221,156)\) and length 610, cofactor caps reduced by \((10,H,c)\), and tangent at s=7. For nonnegative degrees the signed-width argument applies also if some nominal widths are negative. The price of the ordinary test is at most 102703594151061925. The function `limit` takes the minimum cutoff from `nonic.tier` over all possible H and c inside the current support maxima, since W occurs and \(2\le c\le H+1\).

The unrestricted cutoff is at least 1656195, exceeding \(6N\). Thus \(H_0\le 3\). Initialize \(S_q=10-|q|-\mathbf1_{|q|>H_0}\) on \(|q|\le9\) satisfying the caps. The omitted horizontal degree ten is impossible. Let \(P_q(X,Y)\) be the coefficient at q. Test whether \(\deg_Y P_q=S_q\). If it is, every Hasse polar through that order is nonzero since the characteristic is larger than ten. Evaluate any two of these nonzero polars at the same list member avoiding their at most twenty rational roots. Its availability follows from the oversized list assumption. For a polar of index i the degree in X is at most
\[
 (10-|q|-i)K+z+2e+3w .
\]
Use physical shift elimination and the two-polar dual of v10 polar.md, also used in v12 linear.md. At a hit each centered Y power contributes at least its index to the order and at a miss it contributes at least zero. Whenever this gives an upper bound on the sum of s within the cutoff, reduce that degree ceiling by one. Simultaneous reductions in a round use only the preceding ceilings. The routine `raw` verifies that nine rounds suffice for all four possible top faces, yielding \(r\le7\).

## Fixed polar certificates

For \(r=7,6,5\), in descending order, use the corresponding rank13 derivative cutoff. The only cutoffs needed in this section are 1835008, 1858108, 1858111, respectively. In particular they are all at least \(7N\), excluding \(H_0=3\) when \(r\ge5\). If \(r\le4\) from the start use the v12 flow result, which covers the full list at b=10. Include its price when asserting the support implication for this case.

The certificate `CHAIN[h,r]` uses h=0 for both top faces zero and one, enlarging to the face-one support and allowing s through ten. For h=2 use s through eight. At a stage of derivative weight r discard the higher weights already excluded. A polar is a list of triples \((q,i,u)\) denoting the sum of \(u P_q^{[i]}\). Every summand has the same \(l=|q|+i\) and r. Suppose the polar is nonzero. Its height bound at a list member outside its rational roots is \(M=(10-l)K+r\).

At order s, `nonic.pivots` performs row reduction over the prime field on the coefficients of
\[
 R(x+t,v+tZ-t^2 E+t^3 W+t^4\eta,Z,E,W)
 \pmod{t^s}.
\]
Columns are coefficients of \(P_q(x+t,v+y)\) at powers \((a,j)\) of \((t,y)\). Include every earlier identity of this chain at all centered powers. The probe at \((a,j)\) for the current polar uses the columns \((a,j+i,q)\) with factors \(u\binom{j+i}i\). Every probe reducing to zero must vanish, independently of any information in higher coefficients. Thus `table` returns valid lower orders \((m_s,j_s)\) at misses and hits.

For each certificate multiplier pair \((a,b)\) with \(b>0\), sum over sites to get
\[
 b\sum s\le aM+(N-A)\max_s(bs-am_s)+A\max_s(bs-aj_s).
\]
This uses \(m_s\le j_s\) and the individual hit count. The largest integer bounds for weights 7,6,5 are respectively 1781239, 1858108, 1858111 at h=0, and 1763316, 1858108, 1858106 at h=2. Each is sufficient, forcing the polar to vanish identically.

## Varying lengths

The zero multiplier pair denotes the adaptive test in CHAIN, on the coefficient of E cubed at h=0, r=6. Here M=944446. For s from zero through ten the orders are
~~~
(0,0) (0,1) (0,2) (1,2) (1,2) (1,3) (2,4) (3,4) (3,5) (3,6) (4,7).
~~~
If this coefficient is nonzero exclude at most seven exceptional members annulling it. Use the rank13 comparison with D=900, T=376, L=703, and \(L_s=L-18(j_s-m_s)\). For every other member the weighted hit sum is at least \(LA-18 M+18\sum m_s\). Use the rank13 input and cofactor counts n and d after subtraction, with \(J,J'\) the two lower rank functions and \(\sigma\) the backward slope of \(J'\) at L. Set \((e_s,f_s)\) to the paired correction and the full correction at length \(L_s\). As in v12 linear.md, a sufficient condition for a second equation is
\[
 n(LA-18 M)-Kd-480\sigma-12\max_s(f_s-e_s)
 >N\max_s\{J(L_s)-J'(L_s-s)+e_s-18nm_s\}.
\]
Indeed at the exceptional sites use full correction and convexity of \(J'\) to charge the excess at slope at most \(\sigma\). The exact gap is 22127316065649. The weighted price including the exceptional deletions is at most 63775932554964489. Hence the polar vanishes as well.

Finally apply coefficient elimination via `nine.shifted`, using ordinary uncentered Y powers in the identities. At r=7 and 6 it eliminates every term of weight r. At r=5 it gives the stated ceilings and includes the identity P8. If r was smaller these weight-five coefficients are zero. Each test operates on the same original list. Its full-list price need only be compared by maximum with the others.

## Low degree of F

If EW occurs and F has Y degree at most four, the r=5 support
just proved allows an additional adaptive test using F itself.
Use M=1079365 and the following orders through s=10, omitting
entries beyond the site cap.
~~~
(0,0) (0,1) (0,2) (0,2) (0,3) (1,4) (1,5) (2,5) (2,6) (3,7) (4,8).
~~~
Use the preceding adaptive formula with D=1500, T=635, L=1235
and coefficient 33 in place of 18 throughout. The exact gap
is 34094778109378. The rank13 price 106112503129385854 allows
the deletion of at most four members annulling F. Consequently
the remaining nonzero F has degree at least five.

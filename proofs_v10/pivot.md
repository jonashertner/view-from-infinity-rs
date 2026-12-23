# Clearing a variable pivot and counting its zero set

Use the assumptions of README.md and the support left by pure.md. Thus H ranges from one through three, mixed degree is two, W is linear, and the sum of derivative indices of a monomial is at most three. Write
\(A_*=178469,\ K=134920,\ U=N(k+1)/A\).
The proof counts the entire list for a fixed R, including nonisolated points. The three disjoint prices appear at the end.

## Recovering a hit from three digits

Use the shifted polynomial B of upper.md, its actual order \(s_x\), and \(s=\min(s_x,7-H_0)\). At sites with \(s\ge4\) let S be the coefficient of \(t^s\eta\) in B. Since \(s<8\), no higher power of eta occurs at this order. In fact S depends on Z alone, as certified below. From
\[
 B_\eta=t^4\overline{R_Y},\qquad B_W=\overline{R_W}+t^3\overline{R_Y}
\]
where the bar denotes the same substitution, \(R_W(f)\) has order at least \(s-1\) on every hit. The coefficient there is \(-S(c_1)\) for \(c_i=[t^i]f(x+t)\). Call equality of orders a minimal hit. If the pivot vanishes the order is at least s, including when the cap was strict.

At a hit the free slots of B numbered \(l=1,2,3\) have expansions
\(\sum_{i\ge l}\binom il c_i t^{i-l}\). Slot four is
\[
 \eta=-\sum_{i\ge4}\binom{i-1}3 c_i t^{i-4},
\]
by the alternating binomial identity for the inverse shift. Use order \(s-1+q\) for \(1\le q\le k-3\). The coefficient of \(c_{3+q}\) is
\(-\binom{q+2}3 S(c_1)\). All other inputs have lower indices. Indeed B starts at s, and only slot four permits the maximal index, once, in the leading row. The binomial is a unit since \(k<p\).

The following integer weights \(x',y',z'\) are on the low digits \(c_1,c_2,c_3\). Here B' is an intercept, d bounds the weight of S, and L is a slope.

| s | x' | y' | z' | B' | d | L | \(L^3/(x'y'z')\) |
|---:|---:|---:|---:|---:|---:|---:|---:|
|4|1|3|5|5|2|4|64/15|
|5|4|19|34|34|12|27|19683/2584|
|6|3|19|35|35|12|28|3136/285|
|7|3|19|35|35|15|31|29791/1995|

Here is the finite certificate used in pivot.py. Use the input columns of upper.md with horizontal monomials \(1,W,E,Z,ZE,Z^2,Z^3\) and respective Y limits \(7,6,6,6,4,4,2\), also imposing total degree seven or less, and at degree seven horizontal degree at most \(\min(1,7-s)\). These are upper limits after subtracting the received value. Use all coefficient shifts through s. Eliminate the shifted rows of order less than s over the prime field. For each output monomial in \(Z,E,W,\eta\) keep its earliest shifted row with nonzero remainder in this elimination. A zero remainder certifies that the coefficient vanishes on every admissible input. Higher input shifts cannot introduce an earlier monomial, since the same input at shift s is free of all constraints and has the identical expansion translated in order. This uses the shifted output rows themselves, retaining cancellations among input columns.

At order s the eta coefficients have only Z powers through \(2,3,4,4\) respectively. In each retained row of order a assign a digit index to each slot l from l through 4, using 4 as a placeholder for an arbitrary \(3+i_j,\ i_j\ge1\). With h placeholders, low weight M, and assigned indices I define
\[
 \delta=a+\sum I-h-s+1-\sum l,\qquad q=\delta+\sum_j i_j .
\]
The only zero delta is the pivot with one high factor. Every other case satisfies
\[
 \delta\ge1,\qquad M+(h-1)B'\le d+(L-d)\delta.                     \tag{1}
\]
These are finite tests over every assignment. Later rows with the same monomial increase delta. A zero delta moved to a later row has \(M\le d\), so (1) still holds.

On minimal hits the q-th high digit thus has denominator \(S^q\) and numerator weight at most \(Lq+B'\). For a nonpivot product use earlier denominators, divide by the pivot and pad by \(\delta-1\) powers of S. The resulting weight is at most
\[
 M+L(q-\delta)+hB'+(\delta-1)d\le Lq+B'.
\]
The same bound covers earlier digits and the padded denominator. This is an induction using S only on its nonzero locus.

At a fixed site this gives a list bound \(L^3 U^3/(x'y'z')\). To see it, use the reciprocal polynomial \(u^k(f(x+1/u)-w_x)\) on the other sites, transforming the word by the same rule. If r additional sites are common to a nonsingleton, \(r\le k-1\). Interpolation at the r distinct nonzero reciprocal labels recovers the last r Taylor digits from the earlier ones. For \(r\le k-3\) a further hit therefore costs at most \(L(k-3-r)+B'\le L(k-1-r)\) in weight. The inverse retained fraction is at most \((N-1-r)/(A-1-r)\). The product is at most LU since each factor of
\((k-1-r)(N-1-r)/(A-1-r)\), grouped as the first over the third and the second alone, decreases with r, and the value at zero is at most U. For larger r use \(B'N/(A-k)\le LU\).

For clarity, replace each low variable of weight e by a constant plus an e-th power, choosing each constant outside the finite set of coordinates over an algebraic closure. There are \(x'y'z'\) distinct lifts per polynomial. Weighted costs become ordinary degrees. A site chosen among the noncommon sites by averaging cuts the current component properly, since one assigned point misses it and the denominator is nonzero. The proper cut degree inequality and induction on dimension give degree times \((LU)^{\dim}\) lifts. At dimension zero use the point bound. For one polynomial on a positive-dimensional component, cut a varying coordinate at its at most \(\max(x',y',z')\le LU\) fiber values. Assign overlaps only once. Start on affine three-space and divide by the fiber size. This is the same argument as pinned v8 weighted.md.

## Turning extra vanishing into a second equation

Remove the identically zero separant list at cost \(S_7\) of v8 flags.md. For the other f put
\[
 v_f=\sum_{\rm hits}\max(0,\max_{0\le j\le3}(j-\operatorname{ord}_xR_j(f))),
 \qquad z_f=\#\{\text{minimal hits at }s\ge4\}.
\]
The subscripts j mean partials in jet slots. Use the pinned v4 sites.md estimate (1) for linear W, relaxing the fractions to one. It gives \(\sum_f v_f\le NV\), where
\[
 V=\sum_{m=1}^3m\left\lfloor
  6^{3-m}\left(12(k-5+m)(N-1)/(A-1)\right)^2\right\rfloor .
\]
The integer checks use the larger left side at \(A_*\) and smaller right side at 178808 for each k to get \(NV\le450 C_*\), with \(C_*=(3435/100)U^3\). Put
\[
 (p_3,p_4,p_5,p_6,p_7)=(0,427,763,1101,1494)/3435,
 \qquad Q_*=\sum_x p_{\max(3,s)} .
\]
The local prices give \(\sum_f z_f\le C_*Q_*\). Hence all f with \(v_f+z_f>450+Q_*\) cost at most \(\lfloor C_*\rfloor\). This is one removal using the sum of the two statistics.

For every survivor the degree bound \(6k+3\) on its nonzero separant gives
\[
 \sum_{\rm hits}(s-3)_+\le6K+3-3A_*+450+Q_* .
\]
Indeed at a hit of capped order at most three, v pays any deficit below three. At larger orders the separant order is at least s except for the one unit paid by a minimal hit. No limit on the number of zero pivots was assumed.

Use mixed boxes \(\mathcal B=(D,B_1,C)\) and \(\mathcal C=(D-7,B_1-H,C-2)\) of pinned v9 mixed.md. The length at each site is \(\ell_i=\ell-\Delta(i-3)\), \(i=\max(3,s)\).

|H|D|\(B_1\)|C|\(\ell\)|\(\Delta\)|
|---:|---:|---:|---:|---:|---:|
|1|800|250|129|651|29|
|2|800|230|146|654|28|
|3|3600|1029|748|2973|121|

Use the differences n of monomial counts and d of total degree sums, subtracting also seven times the cofactor count from d. Put
\[
 M_0=\ell A_*-\Delta(6K+3-3A_*+450),\quad
 J_i=J_{\mathcal B}(\ell_i)-J_{\mathcal C}(\ell_i-i),\quad
 \sigma=J_{\mathcal C}(\ell)-J_{\mathcal C}(\ell-1).
\]
Each candidate covers length at least \(M=\lceil M_0-\Delta Q_*\rceil\) at its own hits. Without a proper second equation the evaluation rank is at least \(nM-kd\) by the signed global comparison in pinned v8 flags.md. The local upper rank sums to at most \(\sum_x J_i+336\sigma\) by convexity, the cap correction in upper.md and monotonicity for \(s<3\). The checks in pivot.py give positive n,d and
\[
             n M_0-Kd-336\sigma>N(J_i+n\Delta p_i)
                        \qquad(3\le i\le7).
\]
Average over the N sites. This absorbs the entire \(n\Delta Q_*\) and contradicts the lower rank. Therefore one polynomial in the input box, nonzero and not divisible by R, vanishes on the survivor list.

## Charging the intersection with the reduced derivative degree

Use the proof of v8 weighted.md with weights \(1+16j\) on slots \(j=0,1,2,3\). The present support has derivative order at most three, so R has weight at most 55 and the separant P at most 6. The auxiliary equation has weight at most \(D+16(B_1+C)\) by addition of the horizontal and mixed bounds. Write \(w=49,d=6,c=2d+16=28\).

At indeterminate X expand the solution jets in a fresh variable. At offset j above slot three, the pivot is \(\binom{3+j}3 P\). Each nonpivot term at expansion order j with h high indices \(3+i_r\) has gap \(\delta=j-\sum i_r\ge0\), strictly positive when \(h\le1\). Removing the h inputs leaves weight at most \(d+w-hw+16\delta\) on low variables, since each unit of index increase uses a unit of gap after removing the offsets. Induction gives denominator \(P^{2j-1}\), numerator weight at most \(w+cj-d\). The padding exponent \(2\delta+h-2\) is nonnegative and
\[
 d+w-hw+16\delta+h(w-d)+c(j-\delta)+(2\delta+h-2)d=w+cj-d.
\]
Through absolute index i all representatives therefore cost at most \(w+ci\), including the common denominator.

Use the four power lifts of v8 weighted.md. Coprimality survives by clearing a univariate Bezout identity over the other coordinates for each variable, so the lifted intersection has dimension at most two and degree at most \(55(D+16(B_1+C))\). For r common hits recover the last r Taylor digits by the Vandermonde matrix on \(x-X\). These are nonzero at indeterminate X. No generic constant is specialized to a site. The dimension induction above applies with
\[
 (w+c(k-r))(N-r)/(A-r)\le N(w+ck)/A
\]
because \(w+ck\le cA\). This latter check matters here since \(w>c\). Dividing by the lift count gives the last price. In full the three disjoint parts cost at most
\[
 S_7+\lfloor C_*\rfloor+
 \max_H\left\lfloor
 \frac{55(D+16(B_1+C))N^2(49+28k)^2}{17\cdot33\cdot49\, A^2}
 \right\rfloor .
\]
The maximum selects a support case for the fixed equation. It is never a sum over supports.

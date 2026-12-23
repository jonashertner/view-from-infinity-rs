# Grouped resultant bounds for EW

Continue with the support, notation and oversized list of lin13.md. Include
the larger whole-list price 170036288967598322 from rank13.md throughout.
Assume EW occurs and put \(d=\deg_Y F\), so \(5\le d\le 8\).
In the following numerical tests k is the actual degree ceiling, at most
134920, and A is the actual agreement lower bound, at least 178469.

## Degrees of groups

As in v12 quadratic.md, factor
\[
 F=C_*(X)\prod_i P_i(X,Y)^{r_i}
\]
over the coefficient field. Each primitive squarefree group \(P_i\)
is the product of all positive-Y-degree irreducible factors of multiplicity
\(r_i\). Write \(n_i=\deg_Y P_i\). The pattern is the tuple of
pairs \((n_i,r_i)\) ordered by increasing multiplicity, so
\(\sum n_i r_i=d\). This convention groups by multiplicity even when
a group splits over the rational function field.

For \(e_i=\mathrm{wt}_{1,k}(P_i)-kn_i\ge0\), additivity of
weighted degree on products gives
\[
 \deg C_*+\sum_i r_i e_i\le (8-d)k+5
\]
since EW has weight \(2k-5\). Apply the local prime-field row test in
lin13.md with the reduced support, F degree d and P8. Let \(v_j\) be
the resulting order lower bound for \([y^j]F(X,w+y)\) at site x,
received value w, capped order s. The verified rows decrease weakly in j.
They depend only on d and s. In particular using the longest table
for each d also tests every shorter site cap.

Put \(c=\min(s,\operatorname{ord}_x C_*)\). Let \(a_i\) be the
total multiplicity of \(P_i\) at \((x,w)\) and \(b_i\) the multiplicity
of w in \(P_i(x,Y)\). Primitivity gives nonzero specialization, so
\(0\le a_i\le b_i\le n_i\), with both zero or both positive. Then
\[
 c\ge\min v_j,\qquad
 c+\sum r_i a_i\ge\min_j(j+v_j),\qquad
 \sum r_i b_i\ge\#\{j:v_j>c\}.
\]
The first assertion uses a unit coefficient of the primitive product.
The second uses additivity of total multiplicity. The third follows
by removing content and specializing, since the forced vanishing
coefficients form an initial segment. All remain valid at c=s.

## Global charges

For degree one set \(D_i(x)=a_i\). A member not annulling
\(P_i\) has at least A hits. Each hit with \(a_i=1\) contributes a
root of the substituted polynomial, so \(\sum D_i\le k+N-A+e_i\).
For larger degrees use the local order \(D_i(x)\) of the Y resultant
of \(P_i\) and its Y derivative. For each pair use the order
\(B_{ij}(x)\) of their Y resultant. All these resultants are nonzero
by coprimality, squarefreeness and degrees below the characteristic.
A Sylvester determinant for degrees n,m uses m coefficients of the
first polynomial and n of the second with index sum nm, by subtraction
of row shifts. The derivative has excess at most that of the original.
Consequently
\[
 \sum_x D_i(x)\le n_i(n_i-1)k+(2n_i-1)e_i\quad(n_i>1),\qquad
 \sum_x B_{ij}(x)\le n_i n_j k+n_j e_i+n_i e_j .
\]

Translation of Y by w preserves resultants. Coefficient j of a translated
group has order at least \(\max(a_i-j,\mathbf1_{j<b_i})\). For the
single group pattern \(((d,1),)\) one may instead use
\(\max(v_j-c,0)\). Lower bounds on the local resultant orders now follow
by minimizing sums over all determinant assignments, taking the next
coefficient for a derivative. Functions quadratic.cross and quadratic.deriv
perform these minima without any genericity assumption.

For each pattern, group13.CERT lists
\((l,\alpha,\beta,(p_i),(q_{ij})_{i<j})\), with pairs in lexicographic
order. Function check_pattern tests every admissible local tuple for
\[
 ls\le\alpha+\beta c+\sum_i p_i D_i(x)+\sum_{i<j}q_{ij}B_{ij}(x).
\]
Function bound checks that the resulting coefficient of each \(e_i\)
is at most \(\beta r_i\). Thus summing, replacing the total excess
and content by the bound above, and rounding down after dividing by l
gives the asserted upper bound for the sum of capped orders.

## Height sensitivity

Use the larger rank13 box, with k and A substituted directly in its
final limit. The fixed correction and slope do not depend on them.
The price at the worst endpoints suffices. The group upper bound is
nondecreasing with k and the sufficient limit nonincreasing, so binary
search gives a certified final height for every pattern. The following
are sufficient heights, with no claim of optimality.

| A | patterns paid through 3849 out of 55 | height through which all 55 are paid |
|---:|---:|---:|
|178808|35|1112|
|178779|34|1074|
|178759|34|1048|
|178740|34|1023|
|178469|32|671|

Each pattern is a property of the equation and the full-list price is
compared by maximum. Neither a sum over groups nor a sum over patterns
of separate list sizes enters the proof.

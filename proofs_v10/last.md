# Completing the horizontal quartic in polar.md

This proves that the last exception in polar.md has the same whole-list bound as the other cases there. The extra identities are forced by two different comparisons of zeros. Write
\[
 B=[Z^4]R,\quad C=[E^2]R,\quad D=[Z^2 E]R
\]
for coefficients in X,Y (with all other horizontal powers zero). The support from polar.md gives B and C nonzero, degrees in Y at most 1,3,1 respectively, and \(C_3=-2B_1\), with subscripts denoting Y coefficients. Use the larger support obtained by allowing the W, E and Z coefficients degree six and the cubic Z coefficient degree three simultaneously. It suffices to contradict \(\sum s>1257200\) by (U1) with the box for \((H,c)=(4,2)\) in polar.md. We may assume the list has more than fourteen members.

## Finite part of the certificate

In last.py the twelve triples of exact Y degrees are
\[
 (\deg B,\deg C)\in\{(0,0),(0,1),(0,2),(1,3)\},\qquad
 \deg D\in\{-1,0,1\},
\]
where -1 means zero. Use the row certificate of upper.md with each of the exact degrees as its own ceiling, and include the displayed linear identity in every X order when B is affine. All seven orders are tested even when the cap is smaller. Use the dual inequality of polar.md on any two nonzero Y polars, now allowing them to come from different coefficients among B,C,D. This change is valid since at most fourteen exceptional members are excluded when picking a witness, and both weights use the same hit indicator. The verifier gives the following upper bounds in order of increasing D degree. The two starred entries use the additional identities proved below before the dual inequality.

| Degrees B,C | D absent | D constant | D affine |
|---|---:|---:|---:|
|0,0|1071672|944448|1198892|
|0,1|1071672|1071672|1206592|
|0,2|1240731|1135282|1218957*|
|1,3|1239022*|1071672|1155347|

The complete integer maximization and local membership tests in the scripts form part of the proof. In each added local test a coefficient with index j means the coefficient of \((Y-w_x)^j\), denoted by a tilde. Write \(U_i=\#\{x:s\ge i\}\).

## B affine and D absent

At every site the order of \(B_1\) is at least the sum of the indicators for \(s\ge2,6,7\). Hence \(U_2+U_6+U_7\le2K+4\). The polynomial
\[
                        C_2+6B_0=\widetilde C_2+6\widetilde B_0
\]
is translation invariant by the relation on the leading coefficients. Its order is at least the sum of the indicators for \(s\ge3,5\). If nonzero its degree is at most \(3K+4\), giving \(\sum s\le 2K+4+2N+3K+4\). So this polynomial vanishes identically. Append the new identity in every coefficient order. In particular \(\widetilde B_0\) now has at least a double zero when \(s\ge4\) and a simple zero when \(s\ge1\). Using a member with \(B(X,f)\ne0\) yields \(U_1+U_4\le3K+4+N-A_*\). This already pays since \(U_3+U_5\le U_1+U_4\). The dual test gives the slightly lower value in the table.

## B constant, C quadratic and D affine in Y

Here \(U_1+U_5+U_7\le3K+4\) from B. The polynomial
\[
                         C_2+D_1+2B_0
\]
has order at least the sum of the indicators for \(s\ge3,4\). These are leading coefficients, so no translation terms arise. If it is nonzero, \(U_3+U_4\le3K+4\). As \(U_2+U_6\le U_1+U_5\), this gives \(\sum s\le3(3K+4)\). Therefore append its identical vanishing. For example, now \(C_2\) has order at least three at \(s=6,7\). The last dual bound follows also by using the valuation of \(D(X,f)\) plus half the valuation of \(C_2\), with an added allowance of \(3/2\) per site and one per miss. This completes the proof. No cost for the failed tests is added.

# Top horizontal degree and site orders through degree thirty

Under the README hypotheses with \(11\le b\le30\), the following
sufficient conditions each give a whole-list bound of
**204683731990166998**. There is no requirement on the lower homogeneous
layers beyond the hypotheses. The minimum agreement is 178469 and the
maximum degree is 134920, so the comparison applies to every height and
agreement in the stated range.

* The top horizontal degree \(H_0\) is at least the entry in the table.
* Alternatively, the sum of the capped physical orders
  \(s=\min(s_x,b-H_0)\) is at most the limit printed by
  `wider13.py` for the actual derivative weight R. At degree thirty,
  for example, **5635694** suffices for all R, at the smaller price
  **201999319969823263**.

| b | Minimum sufficient \(H_0\) | Maximum price |
|---:|---:|---:|
| 11 to 14 | 4 | 108228416265081512 |
| 15 to 17 | 5 | 110409596837362241 |
| 18 to 21 | 6 | 139126896186469296 |
| 22 to 25 | 7 | 167365846368066344 |
| 26 to 29 | 8 | 204683731990166998 |
| 30 | 9 | 201999319969823263 |

## Order certificates

Write \(A=178469,K=134920,N=262144\). Use the envelope of rank13.md with
\(D=800,T=344,580\le L\le645\), testing each length independently.
The actual R ranges from 3 to 12. Its lower endpoint follows from the
positive W degree. The same pairing applies at R three and four. Indeed,
for \(u=\lfloor R/2\rfloor,z=R-2u\) the paired degree
\(a-s-u+z\) lies between \(T-R\) and \(D-b\) throughout
\[
 T+b\le a\le D-\max(0,b-u+z-s).
\]
All multiplier and pivot identities use only \(2u+z=R\), \(u\ge1\),
\(b\ge u\) and \(D\ge T+2b+2\). In particular the odd case uses
\((Z-1)E^u\) in the scaled coordinates even at R three.

Use n and d for the count difference and adjusted degree sum of rank13.md,
and \(J,J'\) for its two lower ranks. Write
\[
 C_L(s)=J(L)-J'(L-s)+\mathrm{extra}_{L,s},\qquad
 E_L=12\,\mathrm{full}_L+48b\big(J'(L)-J'(L-1)\big).
\]
At all but at most twelve sites the physical comparison costs at most
\(C_L(s)\). At the remaining sites, use the unpaired full correction
and replace s by the raw order in the cofactor lower count.
The top coefficient and primitivity argument of v10 upper.md bounds
the sum of the raw excesses by \(48b\). Convexity of the cofactor lower
rank therefore makes \(E_L\) sufficient for the total extra cost.
With \(x=\lfloor7b/10\rfloor\) put
\[
 m=C_L(x+1)-C_L(x),\quad q=\max_{0\le s\le b}(C_L(s)-ms).
\]
The verifier checks positivity of m,n,d and uses the greatest of the
following limits over the 66 lengths:
\[
 \left\lfloor\frac{nAL-Kd-Nq-E_L-1}{m}\right\rfloor .
\]
The line \(q+ms\) is checked for every s. These are 200 sufficient
limits covering every b and R. Each output row gives b, the horizontal
threshold after the refinement below, the maximum price, the minimum
normalized adaptive surplus (zero if unused), then the ten limits in
increasing R order.

For speed, at a fixed derivative cap t we use the rank arrays at total
caps D and \(D+1\). Let p be the difference of their monomial counts.
For each of the final b homogeneous layers the same p monomials in the
horizontal variables occur because \(D-b\ge t\). Thus reducing D by b
removes \(bp\) columns and total degree \(p(bD-b(b-1)/2)\).
For the rank difference put \(V(L)=J_{D+1,t}(L)-J_{D,t}(L)\).
The formula in rank13.md involves D only through the final triangular
term with argument \(x+U-(D+1-t_0)\), where \(t_0\) indexes the
ordinary degree in that formula and x has coefficient one in L.
Consequently
\[
 J_{D-b,t}(L)=J_{D,t}(L)-\sum_{i=1}^b V(L+i).
\]
Checks compare this shortcut with direct arrays and the shifted correction
with the slow finite sums.

## Received-value refinement

The direct test \(N(b-H_0)\) proves every horizontal entry except
possibly equality at \(b=14,17,21,25,29\). In those five boundary cases
put \(h=b-H_0\) locally, unrelated to the overhead parameter. Apply
the v10 center.md argument. Choose a nonzero coefficient
\(F=[Y^h Z^z E^e W^j]P\) with \(z+e+j=H_0\) in the equation P.
The physical coefficient at
\(t^{h-1}Z^{z+h-1}E^eW^j\), with no fourth-digit variable, is
\(hF(x)w_x+G(x)\) for \(\deg G\le K+12\).
In degree b exactly one Y must contribute the received value, all
others costing at least one order. Equality thus requires the chosen
term and only first-slot replacements. Degree \(b-1\) contributes
independently of the word with coefficient degree at most \(K+12\)
by true weight. Smaller degrees do not contribute.

Since \(1\le h<p\), at most one candidate f satisfies \(hFf+G=0\)
identically. Set that candidate aside. Every other f has at least
\(A-K-12=43537\) hits with \(s<h\), by the root bound applied to this
polynomial. Use length \(L+i\) there and length L at order h, assigning
lengths globally by site order. For each profile not already covered,
the verifier checks
\[
 C_{L+i}(s)\le C_L(h)\quad(0\le s<h),\qquad
 n(AL+43537i)-Kd-NC_L(h)-E_L>0 .
\]
Only order h can have raw excess. Thus the exceptional cost still uses
L. This proves strict separation on the remaining nonzero-separant
list. The box choices are as follows.

| b | R | D | T | L | i |
|---:|---:|---:|---:|---:|---:|
|14|up to 10|800|344|610|8|
|14|11 or 12|1000|414|761|10|
|17|all|800|344|611|7|
|21|all|800|344|608|7|
|25|all|800|344|605|7|
|29|up to 11|800|344|601|7|
|29|12|800|368|609|7|

## Price

Use v8 weighted.md with the actual derivative weight R in the static
equation. For \(0\le a\le9\), the four jet weights are \(1+ia\),
\(0\le i\le3\). Thus the static weight is at most \(b+Ra\), that
of the separant at most \(d_a=b-1+(R-3)a\), and the auxiliary
weight at most \(D+aT\). With \(w=1+3a,c=2d_a+a\), the same recursion
and lifting proof applies verbatim since \(d_a+w=b+Ra\) and
\(1\le w\le c\), \(w<p\). Add the inherited zero-separant price and
18 spare deletions to the minimum over a of
\[
 \left\lfloor
 \frac{(b+Ra)(D+aT)N^2(w+cK)^2}
 {A^2(1+a)(1+2a)w}
 \right\rfloor .
\]
The 18 include the single possible center exception. The whole-list
prices are alternatives for a fixed equation. No order test is added
to another and no claim is made for smaller horizontal degrees when
their separate order tests fail.

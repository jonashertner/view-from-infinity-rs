# A fourth simultaneous cap, with lower and upper physical ranks

This test applies to arbitrary primitive R. It supplements the mixed flag by a cap T on the sum of the horizontal and mixed charges. Let
\[
 Y^i Z^q E^e W^j,\quad i+q+e+j\le D,\quad q+e+j\le H,
 \quad e+2j\le C,\quad q+2e+3j\le T,
 \qquad D\ge H,\ T\ge H .
\]
Write J for physical rank, permitting arbitrary coefficient shifts modulo length L in the site uniformizer. We compute \(J_-\le J\le J_+\). The subtraction argument uses the lower bound on cofactors and the upper bound on inputs. In particular the lower bound by itself cannot price the input.

## Proof

Translate Y by the received value, and fix total degree a after translation. Use the homogeneous coordinates
\[
 y=Y-w=z-E+W-\eta,\quad
 (z,E,W,\eta)=(\tau Z,\tau^2 E_{old},\tau^3 W_{old},-\tau^4\eta_{old}).
\]
Here and below new horizontal names denote the scaled coordinates. A coefficient shift by \(\tau^m\) produces the Laurent prefactor \(\tau^{-b_0}\), where \(b_0=q+2e+3j-m\). The output monomial and its order determine \(a,b_0\), so the ranks add. At fixed grade one can use exactly the monomials with charge at least \(b_0\). The weight filtration on \((z,E,W,\eta)\) has weights 1,2,3,4. Changing z to y preserves it in both directions. Dehomogenizing y to 1 leaves
\[
             z=1+U,\quad U=E-W+\eta
\]
and weights 1,2,3 in \((E,W,\eta)\), retaining weights strictly below \(L+b_0-a\). This records the full truncated output at fixed degree.

Put \(M=\min(a,H)\). For fixed e,j the allowed q interval starts at \(l'=\max(0,b_0-2e-3j)\) and ends at \(\min(M-e-j,T-2e-3j)\). Index by \(t=e+j+q-l'\). The resulting constraints are
\[
 0\le t\le M,\quad A_0=t+b_0-T\le e+j\le t,\quad
 e+2j\le c=\min(C,T-t),\quad 2e+3j\ge B_0=b_0+t-M.
\]
Set \(l_j=\max(0,A_0-j,\lceil(B_0-3j)/2\rceil)\) and index now by \(v=j+e-l_j\). Equivalently
\[
 0\le v\le\min(t,c),\quad A_0\le c-v,\quad
 \max(0,A_0-t+v,B_0-2(c-v),\lceil(B_0-2(t-v))/3\rceil)\le j\le h=\min(v,c-v).
\]
The two reindexings here only count dimensions of the input before truncation.

For each r from zero to one less than the interval length choose any j
in the interval satisfying \(j+r\le h\). The value of j may depend on r.
Put
\[
 l=l_j,\quad u=\min(l,r),\quad m=l-u,\quad
 d=v-j-r,\quad p=t-v-l.
\]
Use as a starting polynomial
\[
 W^j(E-U)^d E^m (W-E+U)^{r-u} (WU-E(E-U))^u U^p .
\]
In z,E,W it has horizontal degree at most t, mixed degree at most \(v+j+r+m\le c\), and charge between \(3j+2l\) and \(M_*=t+v+j+r+m\le T\). The mixed bound uses \(j+r\le h\) if \(m=0\), and \(j+l\le c-v\) otherwise.

We must raise the minimum charge by \(\delta=(b_0-3j-2l)_+\le M-t\). First multiply by z to the power \(\min(\delta,T-M_*)\). If further units are needed, use these replacements, one per factor and in the listed order.

| Original | Replacement | Gain |
|---|---|---:|
| \(E-U\) | \(E-zU\) | 1 |
| \(W-E+U\) | \(W-zE+zU\) or \(W-(2z-1)E+z^2 U\) | 1 or 2 |
| \(WU-E(E-U)\) | \(WU-E(E-zU)\) | 1 |

Each raises the minimum charge by at least its gain, preserves the upper charge and mixed bounds and raises horizontal degree by at most its gain. Exactly
\[
 w_*=(A_0-j-m)_+\le u
\]
last-row replacements are needed, by subtracting \(T-M_*+d+2(r-u)\) from the required gain. Thus the modified polynomial belongs to the input span, homogenizing with y as needed.

After substituting \(z=1+U\) the initial ordinary degree t is unchanged by every operation. Its homogeneous part is the starting polynomial. Its least weight is \(t+v+r\), because the two parenthesized factors with W have initial forms \(\eta\) and \(E\eta-W^2\). At this weight the largest eta exponent is r, on the term \(E^{t-v}W^{v-r}\eta^r\). Independence follows by taking the smallest ordinary degree, then smallest weight there, then largest eta exponent. This proves that the modified rows form a basis before truncation and that all with \(t+v+r<L+b_0-a\) are still independent after truncation. For the upper bound each of the first two replacement types preserves the lower weight bound on its factor. In particular the second two-unit modification adds \(-2UE+2U^2+U^3\) of weight at least three. The last type adds \(EU^2\) of weight three rather than four. Hence rows with \(t+v+r-w_*\ge L+b_0-a\) vanish.

## Integrated formulas

For each \(0\le t\le H\), \(0\le v\le\min(t,c)\), \(0\le r\le h\), let
\[
 j=h-r,\quad B=\min(2(t-v)+3j,2(c-v)+j),\quad
 \theta=T-v+\min(c-t,j),\quad u_0=\min(H-t,\theta-B).
\]
The interval condition for j is exactly \(t\le a\le D,\ b_0\le\min(B+M-t,\theta)\). Here \(\theta\ge B\) by \(c\le T-t\) and \(j\le c-v\). Unrestricted at very negative grade each triple occurs once per a. The count and degree sum contributions are \(D-t+1\) and \((D-t+1)(D+t)/2\). Summing the strict survival inequality in \(b_0\), then a, gives the convex lower contribution
\[
      u_0 x_+ + \sum_{i=0}^{D-t-u_0}(x-i)_+,\qquad x=L-2t-v-r+B.
\]
For fast evaluation split the j sum at \(j=c-t\). Up to that point,
\(x=L-3v-h+4j\) and \(\theta-B=T-2t+v-2j\). Afterwards,
\(x=L-3v-h+2(c-t)+2j\) and \(\theta-B=T-t-c+v-j\).
Split again where \(u_0\) changes branch. Sum
\[
 u_0 x_+ + \operatorname{Tri}(x)-\operatorname{Tri}(x+u_0-D+t-1),\qquad
 \operatorname{Tri}(z)=z_+(z_++1)/2
\]
by summing constants, j and its square after trimming to positive arguments.
The backward slope is the sum of
\(u_0\mathbf1_{x>0}+x_+-(x+u_0-D+t-1)_+\).

### Both endpoints of the admissible interval

For the upper correction the actual chosen index may be any
\(j'\in[j_{\rm left},j]\), where \(j=h-r\). Its required number of final
replacements is exactly
\[
  \max(0,\min(r,A_0-j',A_0+r-\lceil (B_0-j')/2\rceil)).
\]
This follows by expanding the maximum defining \(l_{j'}\).
Minimize by choosing the better endpoint. The second entry of the inner
minimum is smallest on the right and the third is smallest on the left.
Relax M to H in this minimum to obtain an upper bound w. Indeed
\(B_0-j_{\rm left}\) is nondecreasing in \(B_0\) since every branch of the
left endpoint increases by at most one per step. Equivalently, with
\(b_*=A_0+T-H\), \(l_* =\max(0,A_0-t+v,b_*-2(c-v),\lceil (b_*-2(t-v))/3\rceil)\),
\[
 w=\max(0,\min(r,A_0-j,A_0+r-\lceil(b_*-l_*)/2\rceil)).
\]
It is nondecreasing in \(A_0\). For each \(b_0\le B+u_0\) with \(w>0\), add one
to the lower rank for each integer
\[
 \max(t,t+b_0-B,a_0)\le a<\min(D+1,a_0+w),\qquad a_0=L+b_0-t-v-r .
\]
This gives the desired upper rank. If \(T\ge H+C\) the correction vanishes.
Indeed \(A_0\le B+H-T\le2(c-v)+j-C\) and \(j+r\le v\) imply
\(A_0+2r+j\le T-H\), so even the right endpoint needs no final replacements.

For a fast sum when \(L+T\ge3H+C\), put \(a'=A_0-j\).
Only positive \(a'\) matter and then \(a_0\ge t\) since \(v+r\le c\).
Let
\[
  p=T-H-2h,\quad g=(-x)_+,\quad d_*=D+1-L-T+2t+v+r-j.
\]
The correction counts pairs \((a',i)\) with \(g<i\le r\) and
\[
 i+\max\big(0,\min(i+p+j,\ c-v-h,\ \lceil(p+t-v)/2\rceil,
                   \ \lceil(i+p+t-v-r-1)/2\rceil)\big)
 \le a'\le\min(B+u_0+t-T-j,d_*-i).
\]
To obtain the lower endpoint, the third inner entry defining w is at least i
if any one of the four terms defining \(l_*\) suffices. Substitute the four
terms in order. For the fourth, use
\(\lceil(b_*-\lceil (b_*-2d)/3\rceil)/2\rceil
=\lfloor(b_*+d+1)/3\rfloor\), with \(d=t-v\).
For an early exit let \(q=\min(B+u_0+t-T-j,d_*-g-1)\).
It suffices to iterate up to w evaluated at \(a'=q\), and one can skip
\(q-p\le 2g+1\) since the right endpoint alone gives
\(w\le\max(0,\lfloor(a'-p)/2\rfloor)\).

## Application

Use the global flag proof with the four additive degrees. If R has respective exact maxima \((b,h_R,c_R,r_R)\), subtract these four from the input caps to get the cofactor box. In the tangent formula of sweep.md use the input upper rank and the cofactor lower rank with its own backward difference. Price the second polynomial by \(D+aT\) at weight parameter a. All checks use the worst endpoints \(k=134920,A=178469\). The formulas yield sufficient order sums for the following individual profiles.

| R profile | Input D,H,C,T | Length | Tangent | Sufficient sum | Whole-list price |
|---|---|---:|---:|---:|---:|
| 7,4,2,4 | 581,158,114,268 | 442 | 4 | 1252023 | 23165815468375426 |
| 7,4,3,5 | 581,158,114,268 | 442 | 4 | 1227063 | 23165815468375426 |
| 30,12,6,12 | 981,286,206,471 | 746 | 21 | 5494297 | 266636351732553410 |

The final box is checked with individual cofactor boxes on all 152 profiles
\[
 1\le h_R\le12,\quad 2\le c_R\le\min(2h_R,6),\quad
 \max(4,h_R,c_R+\lceil c_R/2\rceil)\le r_R\le\min(12,h_R+c_R).
\]
Indeed the horizontal degree of a term attaining mixed degree c is at
least \(\lceil c/2\rceil\). The last row gives the minimum over these
profiles. All except \((12,6,12)\) and \((11,6,12)\) also cover
\(21N+1440\), sufficient for \(H_0\ge9\) by the top coefficient test of
v9 sweep.md. This tests exactly the window \(4\le r_R\le 12\).
The input lengths and caps in these tests are chosen as witnesses,
without an optimality claim.

These are sufficient conditions only. The sextic and earlier mixed tests remain independent alternatives. Small direct matrices over the pinned prime check both sides of the rank sandwich.

# Pairing the two physical rank calculations

Use the v11 hypotheses on a primitive nonic R. Write H,c,R' for the
actual maxima of horizontal degree, mixed degree, derivative weight.
For \(s_x\) the physical order at x and \(H_0\) the top horizontal degree,
take \(s=\min(s_x,9-H_0)\). The whole list has size at most
**54438482075537103** if the sum of s satisfies any applicable row.

| H | c | R' | Sufficient maximum sum |
|---:|---:|---:|---:|
|2 to 6|4|6|1635000|
|3 to 6|4|7|1608000|
|2 to 5|3|5|1658000|
|3 to 5|3|5|1666000|
|5|3|5|1669300|
|3 to 5|2|5|1666000|

The two graded bases from v10 enhance.md allow their errors in physical
rank to cancel in part. The pairing below compares dimensions. The
polynomial R remains the multiplier in the actual cofactor subtraction.

## The grade comparison

Use input caps \((D,B,C,T)=(900,335,230,380)\), in order of total,
horizontal, mixed and derivative weights, and length L=685. Subtract
\((b,H,c,R')\) for cofactor caps, b=9. In the notation of enhance.md,
a grade consists of a translated homogeneous degree a and Laurent
charge l (there called \(b_0\)). At fixed grade put
\[
 M=\min(a,B),\quad 0\le t\le M,\quad C_t=\min(C,T-t),\quad
 0\le v\le\min(t,C_t),\quad h=\min(v,C_t-v),\quad 0\le r\le h.
\]
A basis label \((t,v,r)\) occurs if and only if
\[
 l\le U=\min\{2(t-v)+3j+M-t,\ 2(C_t-v)+j+M-t,
                   T-v+C_t-t,\ T-v+j\},\qquad j=h-r .
\]
Its initial ordinary degree after dehomogenization is t.
In that part the minimum weight is \(t+v+r\), with greatest eta
exponent r there, on \(E^{t-v}W^{v-r}\eta^r\). These distinct
triangular labels give the lower count of those satisfying
\(a<L+l-t-v-r\), summed by `enhance.fast`. Call its total J.
The corresponding total for the cofactor, at its own length, is J'.

Use the right endpoint j in that construction. Put
\[
 e=t+l-T-j,\qquad p=T-B-2h,\qquad
 w=\max(0,\min(r,e,\lfloor(e-p)/2\rfloor)).
\]
By the last replacement estimate of enhance.md this bounds the
possible loss of weight of the entire vector. Indeed substitute
\(A_0=e+j, B_0\ge A_0+T-B\) into the endpoint formula.
Thus only rows with
\[
             0\le a-(L+l-t-v-r)<w                      \tag{1}
\]
can contribute in addition to J. They have \(e>0\) and
\(a\ge L-t+1\ge B+b\), since \(v+r\le C_t\).
In particular M=B there.

## Canceling some of (1)

Assume first that \(s_x=s\). Use an auxiliary monomial
\(Z^z E^i W^y (Y-w_x)^s\), where
\[
 (z,i,y)=
 \begin{cases}
 (0,0,2)&c=4,\\
 (0,1,1)&c=3,\ H=2,\\
 (1,2,0)&\text{otherwise}.
 \end{cases}
\]
Put \(m=z+i+y\), \(q=z+2i+3y\). We have \(m\le H,\ i+2y\le c,\ q\le R'\).
For every grade with \(B+b\le a\le D-b+m\) pair the cofactor grade
\((a-s-m,l-q)\) with the input grade \((a,l)\). These are valid
homogeneous degrees since \(0\le s\le b\) and \(B\ge m\).
The auxiliary multiplication respects the caps at these degrees
and preserves the coefficient shift. In scaled dehomogeneous
coordinates the multiplier becomes
\((1+E-W+\eta)^z E^i W^y\), of minimum weight \(i+2y=q-m\).
This equals the difference between the weight cutoffs
\(L+l-a\) and \((L-s)+(l-q)-(a-s-m)\). Therefore the rank of the
multiplied rows is exactly the actual cofactor rank in the paired
grade. Indeed the minimum weight of a nonzero polynomial is
additive under multiplication since the graded polynomial ring
is a domain.

The triangular labels of the multiplied rows are precisely
\((t'+i+y,v'+y,r)\) from cofactor labels \((t',v',r)\).
These belong to the input label set since any nonzero row in the
input span has a triangular pivot from that set, by taking the
first contributing basis pivot. Complete the multiplied rows to
a basis by using the input basis rows with unused labels. The
shifted labels contributing to J correspond exactly to those
contributing to J' in this pairing. Thus the actual rank
difference is at most \(J(L)-J'(L-s)\) plus the contribution of
(1) from unused input labels only. The grades left over require
only the unpaired input upper and cofactor lower estimates.

## Counting the unused labels

For a fixed input label put
\[
 q_*=U+t-T-j,\quad d_*=D+1-L-T+2t+v+r-j .
\]
Writing \(a=L+l-t-v-r+i_0-1\), the number from (1) is
\[
 \operatorname{shape}(q_*,d_*,r,p)
 =\#\{1\le i_0\le r,\ \max(i_0,2i_0+p)\le e\le\min(q_*,d_*-i_0)\}.
\]
The code splits the sum at \(-p\) and \(d_*-q_*\).
Subtract \(\operatorname{shape}(U_C+q+t-T-j,d_*-(b-m),r,p)\)
if the cofactor indices \((t-i-y,v-y,r)\) are valid. Here \(U_C\)
uses those indices with the cofactor caps, and \(M_C=B-H\)
since \(a-s-m\ge B-H\). This subtracts exactly the rows restricted
by the pairing and the additional cofactor condition \(l-q\le U_C\).
For the correction only we may shrink cofactor horizontal and mixed
caps to the worst values in a group. This only removes paired
labels, by inclusion and intrinsic pivots. In code the groups
are \(c=4,H\le6\), \(c=3,H=2\), and \(2\le c\le3,3\le H\le5\),
each at fixed \(R'\). Denote the resulting total unpaired by
extra and the total before subtracting by full.

## Applying the flag

By the top coefficient argument of v10 upper.md there are at most
12 sites with \(s_x>s\) and the excess summed over them is at
most \(48b\). At such sites allow full in place of extra and
use \(J'(L-s_x)\), extended by zero for nonpositive lengths.
The cofactor lower count is convex in length. Its backward
slope at \(L-6\) is denoted by \(\sigma\).
Use the global flag argument of v8 flags.md with these four
additive caps. Let \(n_B,d_B\) denote the number and degree sum
of input monomials, \(n_C,d_C\) those for cofactors,
\(n=n_B-n_C,\ d=d_B-d_C-bn_C\). With \(K=134920,A_*=178469\),
the positive dimension test follows if
\[
 \sum s\le 6N-48b+
 \left\lfloor\frac{nA_*L-Kd-N(J(L)-J'(L-6)+
 \mathrm{extra})-12(\mathrm{full}-\mathrm{extra})-1}{\sigma}\right\rfloor .
\]
Indeed the line supporting J' bounds the cost of all deviations
by \(\sigma(\sum s_x-6N)\). All profiles have \(n,d,\sigma>0\).
Use the weighted intersection price of v8 weighted.md with
parameter 1, auxiliary weight at most \(D+T\), and include
the zero separant price plus 18 spare deletions as in v11.
This gives the stated whole-list price. The thresholds are
sufficient conditions without any assertion of optimality.

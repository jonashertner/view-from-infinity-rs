# Additional grouped resultant tests for EW

Continue from linear.md, with the same hypothetical oversized list.
Write d for the exact Y degree of F. We use capped orders, so the
thresholds 1658001 if H=2 and 1666001 if H>=3 apply here. Take
the linear.py support ceilings, enlarged at H=2 to the full
horizontal-degree-two support allowed by the top face, except
that we fix d. The extra allowance in (Q2) of quadratic.md is
now exactly five in place of six because EW has derivative weight
five. All factor groups, multiplicities, truncated content and
resultant costs (Q3) are otherwise unchanged.

We also charge a simultaneous polar P as in linear.md. All summands
have a common horizontal degree plus Y derivative index q and
derivative weight five. If P is nonzero, evaluate at a list member
outside its at most nine rational roots. The height is at most
M=(9-q)K+5. If h(s) is the least order of its centered coefficients
certified by the physical shift matrix (taking s if all vanish
through s-1), this gives a debit of at least h(s) at every site.
Thus append a nonnegative integer g to each certificate in the
format of quadratic.md, add g h(s) on the right of the local
inequality there, and add g M in the numerator of the resulting
global bound. The excess constraints are unchanged. With no trial
polar take g=0. The verifier checks all local tuples, taking the
coefficient orders from the prime field row spaces with all earlier
identities imposed, including their translated coefficient equations.

For H=2 the largest bounds on the sum of capped orders are 1595959
in degree five and 1630101 in degree six, for every allowed top face.
For H>=3 and H0=2 the degree-six case is already excluded by linear.md.
Suppose H>=3 and H0<=1. Use B[4]+2C[3]=0 from linear.md, where
brackets denote Y Hasse derivatives. In degree six, testing G[5]
gives 1660536, so G has degree at most four. Now the grouped
resultant test without a trial polar gives 1660838, excluding d=6.

In degree five the two-polar bound on F and G assuming degree
five for G is at most 1666000, hence G has degree at most four.
The following successive nonzero polar tests give the stated
upper bounds, forcing each identity before using it in the next
test.

    D[1]                    1656026
    F[5]+G[4]-C[3]          1643707
    3B[3]+8C[2]             1662633
    B[2]+4C[1]+10D          1647555

In particular D is independent of Y. The grouped test now excludes
all degree-five patterns except ((2,1),(1,3)), ((3,1),(1,2)) and
((5,1)), in the (degree,multiplicity) notation of quadratic.md.

## Squarefree quintic via a corrected trace

Still take H0<=1 and d=5. For ((5,1),) the primitive part is
squarefree. If H<=4 then D is absent. Recompute the local orders
with this deletion. The certificate (16,43,27,3,0) gives 1665825,
a contradiction. If H=5 use rankplus, with its larger price included
in the oversized list hypothesis. The required sum of capped orders
is at least 1679483. The successive nonzero polar tests are

    12F[4]+15G[3]-20C[2]             1675435
    3F[3]+5G[2]-10C[1]-32D           1595962
    10F[2]+16B[1]+25G[1]+28C         1667267

All three vanish identically. At a site let w denote its received
value, and q_i the coefficient of y^i in F(X,w+y). Put a=q_5 and
u=-[Y^4]F/(5a), the mean of the roots. Thus q_4=5a(w-u).
The local row tests give the following lower bounds v_i on orders
of q_i, and z on the order of q_3+D. Omit s=9 when H0=1.

    s  v_0 through v_5    z
    0       000000        0
    1       100000        0
    2       211000        0
    3       211100        1
    4       321110        1
    5       432211        2
    6       543221        2
    7       543221        3
    8       654332        4
    9       765443        4

The polynomial 5a(q_3+D)-2q_4^2 is independent of w by expansion
of the two shifted coefficients, using that D is independent of Y.
Its degree is at most 6K+10, while its order is at least
min(v_5+z,2v_4)>=s-3. If nonzero this gives sum s<=1595962.
Therefore
\[
                  q_3+D=10a(w-u)^2.
\]
Raise v_4 to max(v_4,ceil((v_5+z)/2)). Consider a^4 F(X,u).
This is polynomial since its top term has coefficient a.
For each i the coefficient q_i has degree at most (7-i)k+5,
and a and q_4 have degrees at most 2k+5 and 3k+5. Expanding about w
gives degree at most 15K+25 and order at least
\[
             \min_{0\le i\le4} v_i+i v_4+(4-i)v_5 \ge 2s-5.
\]
The i=5 term has the same lower bound as the i=4 term after cancelling a.
If nonzero we get sum s<=1667272. Thus F(X,u)=0.

## Simultaneous match, denominator and separant costs

The two polynomials
\[
 T=a^3 F_Y(X,u),\qquad R_* = \operatorname{Res}_Y(F,F_Y)
\]
are both nonzero by squarefreeness over the rational function field.
They have degrees at most 12K+20 and 38K+45, respectively, by the
same expansion and the Sylvester degree bound in quadratic.md.
For the second bound take degree five and excess at most 2K+5,
giving 20K+9(2K+5).

Write u=b/e in lowest terms. Call a site a match (m=1) if e(x) is
nonzero and u(x)=w, and otherwise put m=0. Put
\[
 \delta=\max(0,\deg b-\deg e-K),\quad E_*=\deg e+\delta,
\]
where zero numerator gives delta zero. Take a member f different from u.
The nonzero polynomial ef-b has degree at most K+E_* and
vanishes at each matching hit, hence sum m<=K+N-A+E_*.
At finite poles of u the trace identity implies
ord a>=2 ord e. At infinity, using w=0 in that same identity,
deg(a u^2)<=4K+5 implies deg a<=2K+5-2 delta when delta>0.
The ordinary degree estimate gives the same conclusion for delta zero.

Let U=v_5 at matches, and U=z elsewhere. Then
\[
                \sum U+2E_*\le 2K+5.
\]
Indeed at a nonmatch ord(w-u)=-ord e, so ord a>=z+2 ord e.
At a match ord a>=v_5 suffices. In particular
\[
          28\sum m+14\sum U\le 28(K+N-A)+14(2K+5).
\]

For the local charge make a copy V of the improved v. At a match,
raise V_4 to at least V_5+1. At a nonmatch, raise V_4 to at least z
and then V_5 to at least V_4. These are valid by q_4=5a(w-u) and
the trace identity. Put
\[
 t=\min_{1\le i\le4} V_i+(i-1)V_4+(4-i)V_5,\qquad
 r=\mathrm{assign}(5,V).
\]
The expansion of T gives order at least t, and r is the same
Sylvester lower bound as in quadratic.md for the order of R_*.
The verifier checks both match states in all rows, giving
\[
                  25s\le 38+28m+14U+t+4r.
\]
Summation gives the contradiction
\[
 \sum s\le
 \left\lfloor\frac{38N+28(K+N-A)+14(2K+5)+12K+20+4(38K+45)}{25}
 \right\rfloor=1679481.
\]
The two mixed multiplicity patterns are separate from this trace
argument, which requires a nonzero resultant.

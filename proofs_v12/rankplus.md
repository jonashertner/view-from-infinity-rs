# A larger derivative box for nonics

For **every** nonic with \(c=3,\ R'=5\), including all \(2\le H\le5\),
the capped order condition \(\sum s\le1679482\) gives the
whole-list bound **243622686975893576**. Use the notation and
hypotheses of rank12.md. Put
\[
 (D,B,C,T,L)=(4050,1724,1149,1724,3082).
\]
The horizontal cap is redundant since \(B=T\). In the cofactor
use \(B'=T'=T-5\), also redundant, because the degree-five
derivative cap is attained. Thus these boxes apply unchanged
even for horizontal degree two.

## A new grade pairing

Only pair input grades \(B+9\le a\le D-8\) at uncapped sites
(\(s=s_x\)). On the scaled dehomogenized spaces use the auxiliary
multiplier
\[
                   (z-1)E^2=(E-W+\eta)E^2 .
\]
Pair the cofactor grade \((a-s-1,l-4)\) with \((a,l)\).
This is a valid inclusion before weight truncation. The two
monomials increase charge by 4 and 5, respectively, so each
input charge is at least l and at most T. Mixed degree increases
by two. The new horizontal degree is at most T, so everything
can be homogenized to degree a with the translated Y slot. The
cofactor degree lies in the allowed range and is at least \(B'\).
This procedure need not define a global multiplication on
polynomials. The ranks are compared separately on each pair of
grades. The minimum weight three is the difference of the weight
cutoffs, so actual rank transfers exactly. The initial term
\(E^3\) shifts triangular labels from \((t-3,v,r)\) to \((t,v,r)\).
As in rank12.md, subtract these paired labels from the upper
correction. The cofactor rank actually killed by R is unchanged.

## Direct summation

In the right-endpoint upper estimate (1) of rank12.md relax
\(M\) to B even at low a, enlarging the grade range and only
increasing w. Count also invalid low a if necessary. Set
\[
 c_t=\min(C,T-t),\quad h=\min(v,c_t-v),\quad
 q=t-v,\quad l_0=c_t-v-h,\quad d=D+1-L-T+2t+v-h .
\]
Then the full correction per pair \(t,v\) is bounded by
\[
 S(h,q,l_0,d)=\sum_{r=1}^h\sum_{i=1}^r
  (1+\min(q,l_0+r,d+2r-i)-i)_+ .
\]
Indeed \(p=-2h\) makes the lower e bound just i, and \(q_*\)
reduces to \(\min(q,l_0+r)\). Now set
\[
 c'=\min(C-3,T-t-2),\quad h'=\min(v,c'-v),\quad
 q'=q-1+h'-h,\quad l'=c'-v-h+2 .
\]
The shifted grade upper bound becomes
\(\min(q',l'+r)\), by substituting \(t-3,v,r\) and the charge
shift 4 in the corresponding cofactor bound. This is at most
the input bound since \(c'\le c_t-2\). Omit the subtraction if
\(t-v<3\) or \(h'\le0\), since the cofactor index must be valid.
Subtract
\[
             S(h',q',l',d-8)-S(h',q',l',d-D-1+B+9)
\]
to remove exactly the permitted labels at \(B+9\le a\le D-8\).
In this interval the relaxed horizontal cap is exact.

For speed set \(j=r-i\). For \(0\le j<h\), let
\(x=\min(l_0+j,d+2j)\) and \(M_j=\min(h-j,q)\).
When \(x\ge0,\ q>0\), summation over i gives
\[
 M_j(1+x)-\operatorname{Tri}(x-q+M_j)+\operatorname{Tri}(x-q),
 \qquad\operatorname{Tri}(u)=u_+(u_++1)/2 .
\]
The other cases contribute zero. Split at the changes of affine
branch of x and \(M_j\), summing quadratic polynomials exactly.
Use the last dimension comparison of rank12.md, including all
12 possible exceptional sites. The weighted cost uses \(D+T\)
in place of the earlier auxiliary weight with the same spare 18.

# A line times a squared cubic in the EW coefficient

Use group13.md with the single grouped pattern
\(((1,1),(3,2))\). Write the coefficient as \(F=C H J^2\)
with C the X content, H a primitive line in Y and J a primitive
squarefree cubic in Y, coprime to H. Put \(e_H,e_J\) for their excesses.
Then
\[
 \deg C+e_H+2e_J\le k+5.
\]
Write \(T=J^{[2]}_Y\), nonzero and linear in Y. Its excess is
at most \(e_J\) since the characteristic exceeds three.

At each site translate to \(y=Y-w\), where w is the received value.
Use s and the vector v of eight order lower bounds from group13.md.
Put \(b=\min(s,\operatorname{ord}_x C)\), and set a equal to one
if \(H(x,w)=0\), zero otherwise. The seven coefficient orders of \(J^2\)
are at least
\[
                  u_i=\max(0,v_{i+a}-b).
\]
Indeed for a=0 divide starting at the constant coefficient, which is
a unit for H, and use monotonicity of v. For a=1 start from the top
coefficient, since H has unit slope by primitivity and its constant
term has positive order. The possible decrease by one from an index
to the next in v is absorbed by that positive order. In particular
\(\min_i u_i=0\), by primitivity of J.

The cubic coefficients therefore have orders at least
\[
 c_j=\max_{1\le t\le7,\ 0\le z\le t}
 \left\lceil\frac{\min_i(t u_i+z(i-2j))}{2t}\right\rceil .
\]
In fact, give the site parameter weight t and y weight z.
The least weight of the square equals twice the least weight of J,
because the initial polynomial has nonzero square. This proves each
inequality separately, with no hypothesis on a specialized Newton
polygon. In particular the proof allows leading coefficients
vanishing at the site.

Let \(r=a c_0\) and \(p=a c_2\). The orders of the resultants of H
against J and T are at least r and p respectively, even if a
resultant vanishes identically. For a=1 substitute the regular local
root of H and use \(c_j\ge c_0-j\) and \(c_3\ge c_2-1\).
For a=0 the bounds are zero. The determinant test of group13.md
gives the derivative resultant of J order at least
\(D=\operatorname{deriv}(c)\).
The verifier enumerates all 121 remaining triples \((s,b,a)\).
It checks
\[
  10s\le42+20b+17p+3D+r.
\]
When H and T are coprime, sum and use their resultant degree costs
\(k+e_H+e_J,6k+5e_J,3k+3e_H+e_J\) for p,D,r in that order.
The excess coefficients are 20 and 33, at most 20 and 40.
This gives
\[
 10\sum s\le42N+20(k+5)+38k.
\]

Otherwise \(T=G(X)H\) by primitivity, hence \(e_H\le e_J\).
At every site either a=1 or \(c_2=0\). Indeed, if a=0 and
\(c_2>0\), then \(T(x,w)=0\), so \(G(x)=0\). The top coefficient
of J thus vanishes too, while \(c_0,c_1,c_2\) are positive by
monotonicity. This contradicts primitivity. On the remaining rows
the verifier checks
\[
  4s\le22+5b+3r.
\]
The excess cost \(9e_H+3e_J\le5e_H+10e_J\) gives
\[
 4\sum s\le22N+5(k+5)+9k.
\]
The larger of the two integer bounds is 1914018 at the upper degree
endpoint. Applying sensitiv.md gives last heights
3168, 3129, 3102, 3077, 2711 in order of decreasing agreement from
178808 through 178469, with the same whole-list price.

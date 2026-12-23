# Received-value equations in all homogeneous layers

The order \(s_x\) is for the physical substitution in README.md. Let
\[
 B(X,U;t)=R(X+t,U+tZ-t^2E+t^3W+t^4\eta,Z,E,W).
\]
For any horizontal exponent vector \(\alpha\) on \(Z,E,W,\eta\), let \(Q(X,U)\) be the coefficient of \(t^m\) and that vector. Write \(v=\deg_U Q\), and let \(\rho\) be the weight of the vector with weights \(1,2,3,4\).

## General test

For a nonzero Q, put \(D=(b-|\alpha|)k+\rho-m\). Unless there are at most v candidates, we have
\[
 \boxed{\displaystyle\sum_x s_x\le Nm+4(D+v(N-A)).}          \tag{1}
\]
There is also a stronger discrete version. Apart from at most v candidates, each f has
\[
 \sum_x\left(\left\lceil (s_x-m)_+/4\right\rceil
                - v\,{\bf 1}_{f(x)\ne w_x}\right)_+ \le D.       \tag{2}
\]
In particular every site of order greater than m gives the received-value constraint \(Q(x,w_x)=0\). As in octhigh.md one can convert the hit and miss terms of (2) directly to variable lengths.

For the degree claim, if the input horizontal monomial has weight r, the Y substitutions use \(\rho-r\) orders and the shift of the X coefficient uses \(m-\rho+r\) orders. The true weight inequality then gives degree at most D after substitution of f. For local orders, the operators representing differentiation in U and X on B are
\[
 t^{-4}\partial_\eta,\qquad
 \partial_t-(Z-2tE+3t^2W+4t^3\eta)t^{-4}\partial_\eta .
\]
They lower t order by at most four each, including on iteration. Thus if \(s_x>m+4l\), every mixed derivative of Q through order l vanishes at \((x,w_x)\). Only \(l\le4b<p\) is needed since primitivity gives \(s_x\le4b\) by the highest Y term after X specialization. At a hit the resulting two-variable multiplicity transfers to \(Q(X,f)\). On a miss expand in the displacement from \(w_x\), losing at most v. At most v polynomials annihilate Q identically by the root bound over \(L(X)\). This proves (2) and then (1).

## A support inequality for every layer

Let \(H_j\) be the greatest horizontal degree at jet degree \(b-j\), ignoring absent layers. Then
\[
           \sum_x s_x\ \le\ (b-j-H_j)N+4(jK+12)                 \tag{3}
\]
for **each nonempty layer**, even for the empty list. First take a strict record h in horizontal degree at layer i, including the initial layer. Pick a nonzero coefficient of \(Y^{b-i-h}Z^z E^e W^w\) there. In B look at the coefficient
\[
        t^m Z^{m+z}E^e W^w,\qquad m=b-i-h.
\]
Every earlier layer has lower horizontal degree and needs more than m Y replacements to reach output degree \(b-i\). Later layers cannot reach that degree. In layer i exactly m replacements by \(tZ\) and zero coefficient shift are necessary. The coefficient is therefore the chosen polynomial in X alone. Its degree is at most \(iK+12\). The derivative estimate without any list member proves (3) for this record. For general j take the first maximum through j. Replacing h by \(H_j\) and i by j can only increase the right side as \(4K>N\).

A height-specific version for the same record uses \(4\deg_X Q\) in place of \(4(iK+12)\). When \(i=1\) and \(H_1>H_0\) one may also use
\[
 (b-1-H_1)N+\min(4,1+H_1-H_0)(K+12)+48b.                    \tag{4}
\]
Indeed after capping at \(b-H_0\), only the roots of Q can exceed m and the excess beyond the cap totals at most \(48b\) as in octhigh.md.

## Several centers

Put \(d=b-H_0\ge1\). Apply pinned v10 center.md to **all** degree-b terms of horizontal degree \(H_0\). For each nonzero coefficient F this gives a row \(d F(X)U+G(X)\) of height at most \(k+12\) with \(\deg F\le12\). If any two rows have distinct rational roots, their cross product is nonzero of degree at most \(k+24\). Every site of order at least d is a root, even if a leading coefficient vanishes. Therefore
\[
        \sum_x s_x\le(d-1)N+K+24+48b .                          \tag{5}
\]
Otherwise there is one common rational center and the v10 individual hit test still applies.

## Quantitative scope

Compare with the pinned v9 sweep thresholds reproduced by sweep.py. The rows of received.py show sufficient horizontal degrees for each of the first four layers, taken individually, and for (5). For example in degree 30 the pinned result for \(H_0\ge9\) is supplemented by unconditional coverage whenever **\(H_1\ge11\) or \(H_2\ge12\)**, regardless of \(H_0\). At \(H_0=8,\ H_1\ge10\), (4) gives 5386972, leaving 63013 below the threshold. These tests give the v9 site price, at most 215571040318731593 at degree 30. A stronger condition with a smaller price and a weaker condition with a larger price cannot be interchanged. In particular a polynomial with small horizontal support in all layers need not satisfy these comparisons.


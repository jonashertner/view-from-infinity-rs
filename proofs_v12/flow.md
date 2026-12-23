# Moving evaluations and differential cuts

Fix the field, R and the size parameters of README.md. All derivative indices in the jet are Hasse indices. Count identically zero separants once using \(S'_b\), the smaller of the v8 estimates in wide.md (10), implemented as prices.zero. In the following the separant is a nonzero rational function along each solution, but may vanish at received sites.

## A degree inequality for actual polynomial families

Write \(K_0=\overline L\), \(B=K_0(X)\). In coefficient space of polynomials of degree at most k, let C be an irreducible closed variety of dimension \(l>0\) over \(K_0\). Use ordinary affine degree here. Over B map its generic f to jet coordinates at X including \(Y=f(X)\). Suppose this is birational onto the image closure J, with inverse given on an open set by polynomials of degree at most D over one common polynomial of degree at most D, \(D\ge1\). Then
\[
                         \deg C\le D^{l-1}\deg J.                 \tag{1}
\]

Adjoin a transcendental value v over B. Cut by \(f(X)=v\). This linear function on C is nonconstant, since two distinct vectors have distinct polynomial values at the indeterminate. The section over \(B(v)\) is integral. Its coordinate ring is the localization of \(B[C]\) in all nonzero polynomials in the linear function. It meets any prescribed dense open over B and has dimension \(l-1\). The same holds on J, and the sections are birational.

The section of C has degree exactly \(\deg C\) over this field, retaining field degrees even in dimension zero. In the projective closure multiplication by the hyperplane form is injective in the homogeneous coordinate ring. The first difference of the Hilbert polynomial gives the section degree. No component at infinity is contained in the hyperplane with coefficients \(1,X,\ldots,X^k\) on the polynomial coordinates. A point of that component over \(K_0\) has at least one nonzero polynomial coordinate. The components stay irreducible under extension from the algebraically closed field. Thus saturation by the homogenizing variable removes only a submodule supported in lower dimension and preserves the leading coefficient. For J we only need the upper bound \(\deg J\) on its section. Pull polynomials of degree at most t on the first section to the second and clear the common denominator to power t. This injects the restrictions into those of degree at most Dt. Compare Hilbert leading terms to get (1). No generic site or value is substituted at an actual label.

The number assigned to C is at most \(3^l\deg C\). For two or more candidates at most k sites are common hits. With v common hits there is a proper further hit capturing fraction at least \((A-v)/(N-v)>1/3\). A proper linear cut does not increase total degree. Induct on dimension, with a singleton automatic. Assign overlaps to the first containing component.

For example use all four jet slots on a family of dimension three. The image closure is a component of R. The Taylor clearing from v4 jet.md gives \(D=1+2(b-1)k\), since original coefficients are linear combinations of the cleared digits. The sum of image degrees is at most b by uniqueness of the Taylor inverse. This gives \(27bD^2\) for this part for **every** shape. The price \(S'_b+27bD^2\) applies to the whole list if every nonzero-separant solution lies on such a family. It does not make this hypothesis automatic.

## Linear W and a polynomial derivation

Assume \(R=P(X,Y,Z)W-V(X,Y,Z,E)\) with \(P\ne0\). In particular the W coefficient is independent of E. Put \(n=b-1,\ m=r-2\) for a derivative-weight ceiling \(4\le r\le b+1\). Work in \(A_0=B[Y,Z,E]\) with the derivations
\[
 {\cal D}=\partial_X+Z\partial_Y+2E\partial_Z+3V P^{-1}\partial_E,
 \qquad \delta=P{\cal D}.
\]
The first acts in the localization at P and the second preserves the polynomial ring. For \(F_i={\cal D}^iY/i!\), the numerator \(N_i=P^{i-2}F_i\) for \(i\ge2\) satisfies
\[
 N_2=E,\quad N_3=V,\qquad
 (i+1)N_{i+1}=\delta N_i-(i-2)({\cal D}P)N_i .                 \tag{2}
\]
Use indices up to \(k+1\). Put \(T=y+z+e,\ J_0=z+2e\) on monomials in Y,Z,E. The cost-t space is given by \(T\le nt,\ J_0\le mt\). Both terms on the right raise cost by at most one. P costs at most n in T and \(m-1\) in \(J_0\), and the V term loses one in T and two in \(J_0\) by differentiation. Coefficient differentiation in X does not raise either degree. Thus \(N_i\) has cost at most i. All digits through i have cost at most \(i+1\) with one common denominator of that cost by padding with P. In particular use \(D=n(k+1)\) in (1).

The coefficient locus of polynomial solutions is closed by comparison of coefficients. Remove identically zero separants. Over B its open part with P invertible maps isomorphically to the **true jets**, triples with P invertible where
\[
                      y(t)=\sum_{i=0}^k F_i(t-X)^i
\]
satisfies R identically at t. To see the inverse for variable coefficients, Taylor-expand at X treating these coefficients as constants in the expansion. Each next unknown has multiplier a nonzero binomial times P, hence the universal recursion evaluates to the true Taylor coefficients. Equivalently this holds on the dense constant-coefficient points by the chain rule and hence as rational identities on their closures. Keep only components meeting the open set. They have equal dimensions in both descriptions. Each component of the true jets corresponds to a coefficient component over \(K_0\), since the coefficient equations are over that algebraically closed field. Its ideal in \(A_0\) is stable under \(\delta\), by differentiating relations on the dense set of constant-coefficient solutions.

Conversely a prime ideal avoiding P, stable under \(\delta\) and containing \(N_{k+1}\), gives only true jets on this open set. In the localized fraction field the derivation \({\cal D}\) descends and all iterates of Y from index \(k+1\) on vanish. The map \(a\mapsto\sum_{i<p}{\cal D}^i a\,s^i/i!\) modulo \(s^p\) is multiplicative by Leibniz. It sends X to \(X+s\) and the three coordinates to the polynomial trajectory and its first two Hasse derivatives. The equation gives zero modulo \(s^p\). Its substituted degree is at most \(bk<p\), so it is an exact identity. This argument uses primes over B and requires no extension of its derivation to an inseparable field.

## One partition of the nonzero-separant locus

If \(N_{k+1}=0\) as a polynomial, the zero prime gives the full jet space. By (1) this alternative costs at most \(27D^2\). This includes all the proportionality exceptions in v11 chart.md for which the unused numerator actually vanishes.

Otherwise set \(a=k+1\). The true surface components have total jet degree at most D by \(N_a\ne0\). They cost at most \(9D^2\) by (1). Remove them from the list. Let F be the product of the distinct irreducible factors of \(N_a\) over B that do not divide P and do not give true surfaces. If this product is empty, we are done. Its cost is at most a since both degrees are additive and nonnegative on products. Put
\[
                         G=\delta F,\qquad H=\delta G .
\]
F and G are coprime. A common prime factor q would divide \(\delta q\) by the product rule since F is squarefree, making its principal ideal stable and its open part true. Each remaining candidate satisfies \(F=G=H=0\) by differentiation at the indeterminate. Every remaining true curve is a component of \(F=G=0\), by the same differentiation on a dense set. These curves have total ordinary jet degree at most \(D(D+n)\). Thus they cost at most \(3D(D+n)\) by (1). Remove them as well.

For the isolated remainder use the cost filtration of (2). The mass of a j-dimensional coordinate ring means \(j!\) times the leading coefficient of the dimension of its cost-t restrictions. Existence follows by the squeezed Veronese argument of v11 chart.md (the cone here is rational, the constant has cost one, and all coordinates occur). The mass on three-space is
\[
            M=6\int_0^m (u/2)(n-3u/4)\,du
             =3nm^2/2-3m^3/4 .
\]
Indeed at \(J_0=u\) the allowed e interval has length \(u/2\), and \(n\ge m\) ensures no clipping. The explicit even-dilation lattice sum is checked in flow.py.

The sum of the masses of the curve components of \(F=G=0\), **with local lengths**, is at most \(Ma(a+1)\). Here are algebraic details. Multiplication by F on the polynomial ring, then G on its quotient, are injective by coprimality. For a filtered ring with restriction dimensions \(h(t)\), a non-zero-divisor of cost q leaves at most \(h(t)-h(t-q)\) restrictions on its quotient at t. Sum this inequality to t and compare leading powers, using the same Veronese squeeze for the quotient even with nilpotents. This multiplies mass by at most q. The quotient by F,G when nonzero has dimension one with all minimal primes of height two by the principal ideal theorem and coprimality.

To see the length contribution, filter this quotient module by finitely many successive cyclic quotients \(A_0/\mathfrak p\) for primes \(\mathfrak p\). At each stage choose a nonzero element of the remaining module with maximal annihilator among nonzero elements. Its annihilator is prime, and the process stops by the ascending chain condition. Multiplying each chosen representative by cost-bounded polynomials supplies the restriction dimension of its cyclic quotient shifted by a fixed cost. Independent sets lift independently through the filtration. Localizing at a minimal prime retains exactly its copies, each of length one. Comparing linear leading terms proves the claimed upper bound on their weighted sum. This also proves the ordinary degree version used above with the total-degree filtration.

Assign each remaining point to one containing curve avoiding P. Let the curve mass be h.

* If H cuts properly, it costs at most \(h(a+2)\) points by the same filtered inequality, with nonzero divisor H on the curve.
* If H vanishes there and the local length is one, F,G generate the prime ideal after localization. The localized ideal is stable since \(\delta F=G,\ \delta G=H\). Contraction gives a stable prime, hence a true curve or a curve on a true surface. No isolated candidates are assigned.
* Otherwise the local length is at least two. Pay at most \(hN(k+1)/A\) by one ordinary hit cut. For v common hits recover the last v Taylor digits from the preceding ones by the Vandermonde matrix at the distinct nonzero displacements from X. A further hit proper on the assigned set costs at most \(k-v+1\) on the curve after clearing P powers. Averaging gives factor \((N-v)(k-v+1)/(A-v)\le N(k+1)/A\) since \(k+1\le A\). A singleton is covered as \(h\ge1\) by a nonconstant coordinate of cost one. This price is below \(2h(a+2)\), paid by the length.

Thus the complete bound is
\[
 S'_b+\max\{27D^2,\quad 9D^2+3D(D+n)+
          \lfloor M(k+1)(k+2)(k+3)\rfloor\}.                  \tag{3}
\]
The maximum is between properties of the equation. The summands in the second alternative cover disjoint assignments. For \(b\le20\) and \(r=4\) as ceiling, and for \(b\le10\) and \(r=5\) as ceiling with P independent of E, (3) fits the full numerical budget over the requested range. The next failing estimates at the worst endpoint are 283574894088768990 and 282948489802951655 respectively. Neither is a lower bound on the actual list.

## Weight-four variation

In the vanishing case take partials of \((y,y',y''/2)\) with respect to the three independent initial coordinates, and let J be the determinant. Primes denote t derivatives, with initial slots and X held fixed. At \(t=X\) the matrix is the identity. Differentiating its rows gives the second row, twice the third row, and a combination of all three with last coefficient \(3V_E/P\), evaluated along the trajectory. This uses independence of P from E. Consequently
\[
                   \deg_t J\le 3k-3,\qquad J'/J=3 V_E/P .
\]
Every finite pole of that ratio must be simple and its residue must be the field image of an integer in \([1,3k-3]\), with their integer sum at most \(3k-3\). At infinity the ratio has degree at most minus one, allowing zero.

There is also a restriction on the leading flow of the exceptional weight-four case in v11 chart.md. Write \(P=a_0(Y)Z+b_0(Y)\), \(V=C(Y)E^2+D_1(Y,Z)E+G_1(Y,Z)\), with X dependence understood. Suppose \(a_0 C\ne0\) and \(3C/(2a_0)=j/(j+1)\) for \(1\le j\le k-2\). Retain the top weight under weights zero, one, two for Y,Z,E. The derivation raising weight by one is the autonomous one with P replaced by \(a_0 Z\) and V by \(C E^2+D_2Z^2E+G_4Z^4\), using the indicated Z coefficients. This follows by scaling Z and E by powers one and two of an indeterminate and expanding at infinity. The coefficient derivative has weight zero. Vanishing of the iterate at \(k+1\) implies vanishing for this top derivation by taking its highest possible weight. Apply the same truncated Leibniz argument, freezing X, to obtain a polynomial y of degree at most k solving
\[
 y'y'''=\frac{j}{j+1}(y'')^2+
     (3D_2/a_0)(y')^2 y''+(6G_4/a_0)(y')^4 .
\]
The corresponding determinant satisfies
\[
 J'/J=\frac{2j}{j+1}y''/y'+(3D_2/a_0)y'.
\]
In particular \(\deg_Y D_2\le\deg_Y a_0-1\) by comparing at infinity in this last formula, and the trajectory equation then gives \(\deg_Y G_4\le\deg_Y a_0-2\). Here \(\deg_t y\ge2\) and is below p. At a critical point of local degree i at least two with \(a_0(y)\ne0\), the terms of order \(2i-4\) give
\(i-2=j(i-1)/(j+1)\), hence \(i=j+2\) as integers since the indices are below p. The determinant order there is \(2j\), since both its degree and \(2j\) are below p. The controlled family \(y=B+C_1(t+a_1)^d\) shows that the vanishing alternative and the critical order can be genuine. These restrictions are independent checks on the exceptional case. Bound (1) handles it even without a classification of all such flows.

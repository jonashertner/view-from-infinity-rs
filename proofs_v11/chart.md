# Counting from three initial coordinates

No ordinary received site is needed. This argument covers every linear W equation of actual derivative weight three through degree 24 directly (see wronskian.md through degree 30) and all weight-four equations with g equal to one through degree ten.

Use the notation in README.md. Suppose the actual derivative weight is \(r\le4\). Then \(r\ge3\) since W occurs. We have
\[
 R=P(Y,Z)W-V(Y,Z,E),\quad P=a(Y)Z+b_0(Y),\quad
 V=C(Y)E^2+D(Y,Z)E+G(Y,Z).
\]
The coefficients can depend on X. Count identically zero separants by the smaller of the two pinned v8 wide.md (10) and original prices, written \(S'_b\) and implemented as prices.zero. For the other polynomials P is invertible in the rational function field after evaluation.

Put \(m=r-2,\ U=N(k+1)/A,\ M=3m^2(b-1)/2-3m^3/4\).
At r equal to four one may **subtract 5/2** from M if no term of degree b has derivative weight four. The list bound is
\[
 S'_b+\lfloor M U^3\rfloor.                                    \tag{1}
\]
If the first unused Taylor coefficient is a nonzero rational function of three initial slots, replace one U by \(k+1\). At actual weight four this replacement always works except possibly when
\[
 a C\ne0,\qquad 3(j+1) C=2j a\quad\text{for some }1\le j\le k-2. \tag{2}
\]
These are identities over the rational function field in X and Y. If g is one, C vanishes.

## Support

On \(L(X)(Y,Z,E)\) use the derivation
\[
 \mathcal D=\partial_X+Z\partial_Y+2E\partial_Z+3(V/P)\partial_E,
 \qquad F_i=\mathcal D^i Y/i!.
\]
Use only indices through \(k+1<p\). Evaluation on candidates with nonzero P commutes with the derivations by the chain rule. Thus \(F_{k+1}\) evaluates to zero. Set \(N_i=P^{i-2}F_i\) for \(i\ge2\). Then
\[
 N_2=E,\quad N_3=V,\quad
 (i+1)N_{i+1}=P\mathcal D N_i-(i-2)(\mathcal D P)N_i .
\]
The right side is polynomial because P has no E.

For a nonnegative exponent triple of the initial slots put \(T=y+z+e,\ J=z+2e\). Use the region
\[
 T\le b-1,\quad J\le m,
 \qquad T+J\le b\quad\text{only in the reduced case at }m=2.
\]
Each recurrence step increases these forms by at most their respective bounds. The P terms cost P plus at most one in J, with no increase in T beyond P. The V term consumes one E, saving one in T and two in J. The extra inequality uses the exclusion of simultaneous maxima. Padding by P satisfies the same bounds. Y,Z fit dilation one and E fits dilation two. The digits through index t with common denominator \(P^{\max(t-2,0)}\) have cleared numerators and denominator fitting cost \(t+1\). The unused numerator costs at most \(k+1\) by starting at E with cost two.

Six times the volume is
\[
  3\int_0^m u(b-1-3u/4)\,du=M.
\]
At fixed \(J=u\), e runs from zero to \(u/2\), and the average of \(z+e\) is \(3u/4\). The reduced region removes \(3\int_1^2 u(u-1)\,du=5/2\). All Y lengths remain nonnegative for \(b\ge5\).

## Counting

Use all monomials in each integral dilation as the filtration on affine three-space over an algebraic closure of \(L(X)\). The integral points of the cone of costs and exponents generate a finitely generated semigroup. Take integral generators on its rational extreme rays, write a point as a nonnegative real combination, and subtract integer parts of the coefficients. Only finitely many integral remainders are possible. Include the cost-one constant. On a j-dimensional irreducible component the restrictions have leading term \(h_j n^j/j!\) at cost n, by the squeezed Veronese argument of pinned v5 regular.md. Indeed grouping powers of generators into blocks of a common multiple of their costs leaves a bounded number of remainders. All coordinates occur at finite costs. The ordinary projective graph Hilbert polynomial gives the leading term and equal-dimensional additivity. At the top the mass follows directly by lattice counting. A proper cut of cost q charges total child mass at most \(q h_j\). Multiply restrictions at \(n-q\) by the cut, inject into the kernel at n, then sum the dimension inequalities over n and compare leading terms. Empty cuts cost nothing.

Each candidate supplies one distinct point with P nonzero. On a component with multiple candidates let v be the number of sites hit by all of them. Then \(v\le k\). Write values by Taylor expansion about X. The last v coefficients are affine functions of the earlier ones on this subset since the matrix on those columns is a Vandermonde times nonzero powers of site minus X. Thus a further hit is imposed there by a cleared equation of cost at most \(k-v+1\). Some such site captures at least the fraction \((A-v)/(N-v)\), and some member misses it, so the cut is proper. The charged factor is at most U since \(k+1\le A\). Induction gives \(h_j U^j\), using a varying coordinate of cost at most two to handle a singleton above dimension zero. If \(N_{k+1}\ne0\), its proper cut replaces the first incidence step. A nonzero constant leaves no candidates.

## When can the unused coefficient vanish?

For \(C\ne0\), the E degree of \(N_i\) is at most \(i-1\). The coefficient of that power at index three is C and is independent of Z. At each subsequent step it stays independent of Z and is multiplied by
\[
           (3(i-1)C-2(i-2)a)/(i+1).
\]
The term with \(\partial_Z\) kills the leading coefficient. This proves (2) in this case.

If \(C=0, a\ne0\), reduce the recurrence modulo P over \(L(X,Y)\). The initial V is nonzero modulo P by irreducibility, since a common factor there lifts by Gauss to a common factor in \(L(X)[Y,Z,E]\). In the residue polynomial ring in E, the step before dividing by \(i+1\) is
\[
      3\bar V\partial_E-(i-2)(2aE+\beta).
\]
The first term does not raise E degree and the second raises it by one with nonzero multiplier. No step gives zero.

Finally suppose \(C=a=0\) and r is exactly four. If \([Z^2]D\ne0\), use weights 0,1,2 on Y,Z,E and compute directly on the rational digits, polynomial in Z,E over \(L(X,Y)\). The only part raising weight by two is
\[
  3\bigl(([Z^2]D)Z^2 E+([Z^4]G)Z^4\bigr)\partial_E/b_0 .
\]
Starting at E its iterates always have a nonzero E term. Otherwise \(q=[Z^4]G\ne0\). Change the weights to 0,2,5. The leading derivation raising weight by three is
\[
                  2E\partial_Z+3(q/b_0) Z^4\partial_E .
\]
All other terms raise weight by at most two. Substitute \(Z=t^2,E=dt^5\) with \(5d^2=3q/b_0\) over an algebraic extension. The leading derivation acts as \(dt^4\partial_t\). Its successive factors on E are \(d(5+3i)\), nonzero in the required range. The highest weight parts therefore never vanish. This finishes the dichotomy.

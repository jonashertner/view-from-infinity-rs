# A global intersection bound for affine separants

Use the v14 ambient problem, actual derivative charge r, and retained sites of v14 sep14.md. Here 21 <= b <= 30 and 4 <= r <= 12. The hypothesis is

    R_W = H(X,Y) (U(X,Y) + Z V(X,Y)) != 0,

with H the full common factor in L[X,Y], including factors in X alone. Thus U and V are coprime. If one is zero we take the other to be 1. This covers all r=4 separants, with the numerical conclusions below depending on H. The intersection estimate uses the physical orders at *all* retained sites. There is no bound assumed on the number of separant equality sites.

For example at b=30, r=4, the full list fits at every height through 71.00 if H depends on X alone, of any permitted degree. It also fits for arbitrary H of (1,k)-weight below 4k+4, or below 6k+4 at 70.65. These are sufficient tests.

## Local length

Write t=X-x and y=Y-w_x at a retained site of raw physical order s in [0,b]. Write nu for total multiplicity in t,y and set

    j=min(s,nu(H)),    i=max(0,s-1-j),    omega(i)=max(0,i(i-1)-1).

A polynomial in t,y has physical order nu, since substitution y=tZ in its first form is injective in each homogeneous degree. The v14 chain rule gives physical order at least s-1 for the separant. Hence Q=U+ZV has physical order at least i. With the physical substitution y=tZ-t^2 E+t^3 W+t^4 eta, the operator t partial_Z + partial_E applied after substitution gives exactly t times the shifted V. At E=W=eta=0 this gives nu(V)>=i-1 and hence nu(U)>=i-1. Also

    nu(tU+yV)>=i+1

by the same specialization of tQ. In particular a unit coefficient forces i<=1.

For i>=2 put m=i-1. In L[t,y] truncated at total degree 2m (degrees strictly below 2m retained), quotienting by U,V gives dimension at least omega(i). Indeed the multiplication map into this truncation uses two copies of inputs of degrees below m. Target dimension minus input dimension is m^2. The kernel also contains the m-1 independent pairs (tD,yD) with D ranging over a basis of forms of degree m-2, by the last inequality. This gives m^2+m-1 as claimed.

### One extra unit at charge four

When r=4 and H is a unit locally, the bound improves to i(i-1). Assume i>=2, so m=s-2 in [1,28]. The coefficients of pure y^m in HU and pure y^(m+1) in HV at t=0 vanish. Here is a finite linear certificate. Use all columns

    t^a y^d Z^z E^e W^l,    d+z+e+l<=30,    z+2e+3l<=4,

truncating at t-order s after the physical substitution. For every m, global15.probes uses nonic.pivots to form the span of all coefficient rows of this substitution at powers of t below s over the prime field. Reducing the unit coordinate rows (0,m,0,0,1) and (0,m+1,1,0,1) gives zero, with the latter column absent for m=28. Thus the vanishing holds over L too. Translation by x,w_x preserves the column bounds.

Write U_m=-yG and V_m=tG for the homogeneous parts of degree m, using the pencil inequality above. The first probe implies t divides G. Since V_m already has a t factor the second probe implies t divides V_(m+1) and therefore the degree m+2 form C of tU+yV. If G=0, truncating below 2m+1 with inputs below m gives dimension at least (m+1)^2. Otherwise m>=2. Truncate below 2m+1 with inputs below m+1. The dimension difference is m^2-1. The kernel contains m independent pairs (tD,yD) for forms D of degree m-1. For one more pair take D=G/t of degree m-2. Its image has only the degree 2m contribution CG/t. Add a pair of degree m forms (J,L') solving

    -yJ+tL'=-C/t.

This is possible by homogeneous degree, and the image cancels. The lower input degree makes this kernel vector independent of the first m. This proves the improved bound.

## Global resultant and content

For both U,V nonzero the local dimensions above are bounded by the t-order of Res_Y(U,V). Indeed over L[[t]] the Sylvester cokernel surjects onto the truncated quotient used at the site. To see surjectivity, set a=deg_Y U and c=deg_Y V. At least one specialization at t=0 is nonzero by coprimality. Modulo t, powers of y below the order of that specialization generate, so degrees below a+c suffice. Lift successively using nilpotence of t on the truncated quotient. Sylvester relations vanish in the quotient. Smith reduction gives the claimed dimension bound since the resultant is nonzero. If a+c=0 a local unit makes the bound trivial. Thus the sum over sites is at most the X-degree of the resultant, even when leading coefficients drop at individual sites.

Let E0 be the (1,k)-weight of H and put

    h0=max(0,floor((E0-4)/k)),    u=b-1-h0,    delta=E0-h0 k-4.

Here h0 is a content index, distinct from height, and u is a residual degree parameter. We have -4<=delta<k. The weights of U,V are at most uk-delta and (u-1)k-delta respectively, by multiplicativity of top weight and the bound (b-1)k+3 for the separant. For u>=2 set

    D_u=u(u-1)k+4(2u-1).

Summing indices in each Sylvester term gives

    deg_X Res <= c(uk-delta)+a((u-1)k-delta)-ac k
              <= D_u-(2u-2)max(0,delta).

For delta<=0 maximize at a=u,c=u-1. For delta>0 maximize at a=u-1,c=u-2, giving (u(u-1)-1)k-(2u-3)delta. Both assertions follow from the signs of the two separate slopes. For u=1 and V nonzero, delta>=0 and V is a unit. For a zero coefficient the sum of omega(i) is zero and the same upper bound for u>=2 suffices.

## Direct test for H in L[X]

In this case sum j <= E0 over all retained sites. If u>=2 we have

    sum i(i-1) <= D_u-(2u-2)max(0,delta)+bonus,

with bonus N, reduced to min(N,E0) for r=4 by the extra unit at sites with H nonvanishing. For integer l>=1 use i(i-1)>=2l i-l(l+1). Since s<=1+j+i, this gives the bound computed by global15.direct. Specifically, for fixed h0 use

    N+h0 k+4+min_l floor((l(l+1)N+D_u+bonus0)/(2l))

for sum s. Use l<=u-1 and bonus0=N, except for r=4 and u>=3 where l<=u-2 and bonus0=min(N,h0 k+4). These ranges ensure the saving (2u-2)max(0,delta) pays the possible increase in 2l E0 and in the bonus. For u=1 use 2N+h0 k+4, since i<=1 and V nonzero forces E0<=(b-2)k+4. The maximum over h0=0..b-2 suffices. If one coefficient is zero, Q is either 1 or Z, so sum s<=N+E0<=N+(b-1)k+3, already covered by the u=1 row.

For the numerical step use v14 sep14.md with its paired rank bound C(length,s) and (n,d)=prep(D,T,b,r). Omit sites s>b, at most r by the degree b homogeneous part of R as in that proof. For BOX row (D,T,q,J,a0), take length q on retained sites. Set m0=C(q,J+1)-C(q,J) and H0=max(C(q,s)-m0 s) over 0<=s<=b. The verifier checks positivity of m0 and uses

    n q(A0-r) - k d - N H0 - m0 direct(b,r,k) > 0.

Here A0 is the agreement threshold. The left side is nonincreasing in k so binary search verifies a height interval. The common whole-list price is cost(b,r,a0,D,T) from v14, including zero separants. No hit set is fixed in advance.

## Content test for arbitrary H

For a solution with nonzero evaluated separant, H(X,f) is nonzero and sum j over its hits is at most E0. Each CONTENT row (D,T,q,g,x,v) at (b,r,h0) uses length q-g j. On retained hits the total length is at least q(A0-r)-g E0. Compute

    B=max(0, max_{0<=j<=s<=b} [v C(q-g j,s)-x omega(max(0,s-1-j))]).

Using the global resultant bound to pay the sum of omega gives the sufficient inequality

    v n(q(A0-r)-4g)-N B-4x(2u-1)
      > k [v(d+h0 g n)+u(u-1)x+max(0,v n g-(2u-2)x)].

Indeed the last maximum absorbs the dependence on delta using max(0,delta)<=k. This uses cost(b,r,9,D,T) including zero separants. The direct and content tests are alternatives with separate prices.

## Coverage and replay

The output of global15.py gives b,r, then either the direct order bound at K or the content index, then the price and five last heights in the usual score order. For H in L[X] the direct test covers all heights at r=4 for b=25..30 and r=5 for b=28..30 through 71.00. At 70.65 these ranges extend to b=23..30 and b=25..30, with r=6 also covered at b=28..30. For b=30,r=4 the content rows h0=0..3 through 71.00 and h0=0..5 at 70.65 all cost 19,052,227,490,326,762. No inference for larger content or other separant shapes follows just from these rows.

The verifier checks the Sylvester weight envelope, integer supporting lines, and explicit truncated multiplication maps over fields of sizes 97 and 2130706433. The two unit probes use the production field. The differentiated indices, box checks, characteristic bounds and zero-separant accounting are inherited from v14 with the smaller boxes checked here. All new local truncations have degree at most 57. Multiplicity and resultant lengths are integer counts.

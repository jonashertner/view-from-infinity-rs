# An obstruction for arbitrary length schedules in specified boxes

This result concerns a numerical relaxation. It does **not** construct a large polynomial list. It identifies what can be inferred from the four partial budgets, the agreement count, the formal two-cap rank difference and the signed-width estimate in sep14.md. In particular it tests a larger class than just affine schedules.

Fix k=134920. For each agreement A write

    (b-1)k+3 = p0 A + e,        0 <= e < A.
    t = floor(eN / A).

Give t sites type 1 with physical order p0+2, and the remaining sites type 0 with order p0+1. At either type put the four partial orders at their simultaneous equality values in local14.md. Allow every hit set selecting e sites of type 1 and A-e of type 0. All such sets use the exact separant budget. For the partial in slot i=0,1,2,3 the sum is

    p0 A + e - (3-i) A <= (b-1)k + i.

At the tested parameters both types have strictly more sites than required hits and both orders belong to [4,b]. Thus there is no positive combination of these four *individual hit upper bounds* ruling this pattern out. This argument concerns the information in those bounds alone. For example, it imposes no compatibility condition between hit sets of different polynomials.

Write n,d for the box differences in sep14.md. With site order s the formal rank difference (before replacing the formal jets by actual ones) has the following lower bound at length l.

    Cmin(l,s) = max(0, J(D,T,l) - J(D-b,T-r,l-s) - E(T-r,l-s)).

Indeed the input lower and cofactor upper estimates apply in this direction too. The actual formal difference is nonnegative by multiplication by R whenever the row occurs. Equivalently one can define the abstract test using this nonnegative part as its optimistic cost. This covers the test in sep14.md as well as using the exact formal rank difference. It need not apply to stronger local equations on the jets of solutions.

Allow an arbitrary nonnegative integer length at each site, even different lengths at sites of the same type. A guaranteed total hit length cannot exceed the average length on the allowed hit sets. A group of m sites with i required hits therefore contributes at most

    max over l>=0 of  n i l - m Cmin(l,s)

to n times the guaranteed length minus the sum of formal differences. To see this, the mean hit weight in the group is i/m times the sum of its lengths. Bound each individual term by the largest possible value and add. The two independent maxima are attained in this optimistic comparison by constant lengths within each group. This also bounds any random mixtures of such margins.

The search ends at D+2T. Beyond that index all high counts on either side are affine since the pivot weight plus its first allowed x degree is at most twice the derivative cap. The low counts have terminal slope by the checked arrays and their positive-part representations, whose terminal slopes equal their monomial counts. The correction vanishes at and beyond the endpoint by monotonicity in the defining inequalities of rank13.md and a direct check there. Thus the unsigned rank difference has slope n. Its value there is nonnegative as well, from the input layer gain or by direct substitution in the verifier. Since i<m, the objective then decreases.

At D=800,T=344 the table gives exact upper bounds on the best signed-width surplus, after subtracting kd. A positive number is required for a successful comparison.

| b | r | A=178808 | A=178469 |
|---:|---:|---:|---:|
|10|5|-73721688837088|-83478223733476|
|30|4|-79040139066778|-93633053550313|
|30|12|-138078978058270|-163029352532116|

The code large14.py also uses Cmin for D=700,T=344 on (30,4) and D=2376,T=1020 on (10,5). For D=10000,T=4300 on (10,5), (30,4), (30,5) the claim is narrower. There we replace Cmin by the actual upper debit C used in sep14.md throughout the maximization. The same proof of the finite cutoff works since both low corrections vanish at the endpoint. This last test diagnoses the chosen comparison only. The gap between the two approximations to the low-grade ranks prevents inferring the stronger statement for the large boxes. The full five-agreement values, maximizing lengths and group sizes are in verification.txt. These are separate tests. The calculation leaves open other boxes, other global dimension bounds, algebraic constraints on joint profiles and restrictions coming from actual lists. The all-equality example of local14.md has much lower physical orders.

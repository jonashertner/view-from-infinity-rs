# Adaptive physical lengths for all three separant degrees

Here r is the **actual** maximum derivative charge of the input, distinct from a user-supplied upper cap. Use the field and equation in README.md. The same schedule works for all solutions with nonzero evaluated separant, even when their hit sets differ. We use the independent order and derivative bounds of local14.md.

## Counts and their signs

Use input monomials of total degree at most D and derivative charge at most T, and cofactor caps D-b,T-r. Let n be the difference in the numbers of monomials, d the difference of their degree sums after adding b to each cofactor degree. Both are positive at every certificate. For a box with caps d0,t0 let J(d0,t0,L) be the lower formal rank computed in pair14.md, with high homogeneous grades exact. Let

    E(t0,L) = sample(t0,0,0,L-t0).

For positive L the formal rank lies between J and J+E. For nonpositive L use zero for both. In fact the full low-degree correction of v13 rank13.md applies to the low box of total degree t0-1. The high-grade basis identity in pair14.md is checked at every t0 used here. The function prefix extends its cumulative array by extra zeros before summation to accommodate larger L. For an order s site use

    C(L,s) = J(D,T,L) + E(T,L) - J(D-b,T-r,L-s).

Here and below s is the uncapped physical order. The actual local cost is at most C. To check the subtraction, extend coefficients to arbitrary series in the local parameter. Multiplication by R maps the cofactor box into the input box. A series polynomial survives the cofactor truncation at L-s exactly when its product survives the input truncation at L, by additivity of the physical order. That product vanishes on every actual solution at this site.

For completeness, let M be a common integer lower bound on the total length of hits per solution. Take coefficient columns of X-degree strictly less than M minus k times jet degree. If the solutions admit no proper second relation with the specified jet caps, the global evaluation rank is at least nM-kd. Indeed a kernel polynomial must be a multiple of R over the rational function field, hence a polynomial multiple by primitivity. Both caps are additive. For uniform weight k per jet, R has weight at least bk, so each cofactor width is at most the positive part of M minus k times its degree shifted by b. Replacing input and cofactor widths by signed widths gives a lower bound on their difference. Multiplying cofactor monomials by one fixed degree b monomial in R pairs them injectively with input monomials of identical shifted widths. The discarded negative corrections thus have nonnegative net contribution. Restriction to each member's hit jets is injective on the global image by the univariate root bound. Consequently

    nM - kd > sum of local costs

forces a proper second relation. This is the two-cap specialization of the v8 flag argument. It uses no rank from a fourth prolonged equation.

## A common schedule

Let q and g be nonnegative integers with q>gb+b. Omit sites with s>b, assigning zero length there. Their count e is at most r. Indeed take the maximum horizontal degree H on the degree b layer. The degree b part of the transformed equation has, at order b-H, coefficient equal to the top horizontal form at X=x times Z to power b-H. Terms from smaller jet degrees cannot affect this homogeneous part. One nonzero coefficient of the form has X-degree at most r.

On remaining sites set

    m_x = 1 if p_x=s-1, otherwise 0,
    L_x = q - g(s-m_x).

The fourth coefficient identity gives s-m_x<=p_x, with equality sites possible only at s>=4. This capped penalty gives at least the length from the affine separant rule, including when p_x>s. For arbitrary rational intercept and nonnegative slope the original rule max(0,ceil(intercept-slope*p_x)) gives at least ceil(A*intercept-slope*((b-1)k+3)) in total on hits when all sites are retained and the intercept is nonnegative. The schedules verified here use the integer form just displayed. Even if all omitted sites are hits we have

    M = Aq - g((b-1)k+3) - eq.

Let H and J1 be the maxima of C(q-gs,s) over 0<=s<=b and of C(q-g(s-1),s) over 4<=s<=b, respectively. With B=max(H,J1) it suffices that

    n(Aq-3g) - N B - r max(0,nq-B) > k(d+n g(b-1)).             (1)

This uses at most (N-e)B in the local ranks. In particular it places **no condition on the number of equality sites**. When J1>H let M_eta count equality sites, including any omitted ones. A sufficient alternative inequality is

    (J1-H) M_eta < n(Aq-3g) - N H - r max(0,nq-H)
                    - k(d+n g(b-1)).                            (2)

The strict signs explain the subtraction of one before floor division. A negative calculated threshold in (2) certifies no instance.

For each successful test use the proper intersection bound of v8 weighted.md with actual charge r as in v13 wider13.md. With parameter a the jet weights are 1,1+a,1+2a,1+3a. Put w=1+3a, d0=b-1+(r-3)a and c=2d0+a. The inputs to that proof are d0+w=b+ra, c>=w, separant weight at most d0, auxiliary weight at most D+aT, and w below the characteristic. They hold also for the larger a used here. The price is

    floor((b+ra)(D+aT) N^2 (w+cK)^2 / (178469^2 (1+a)(1+2a)w))

plus the v13 ordinary zero-separant bound zero(b,K,178469) and 18 spare units. The tests require no point deletions from the nonzero-separant list. The latter units merely preserve the inherited convention. All differentiated jet or series indices are below p. In particular D<=10000, T<=4300, 4D<=40000, k+4<=134924, b<=30, q<=10795 and even DK<=1349200000. Products of counts and final list bounds are ordinary integers, with no reduction modulo p.

## Scope

The 170 rows in sep14.py cover r=5..12 for b=11..20 and r=4..12 for b=21..30. For actual r=3 use v12 guard, and at r=4 through degree 20 use v12 flow. These are full alternatives chosen by support. The uniform height is the minimum of the individual endpoints and its price is the maximum of the individual prices. The verifier checks every witness at the hardest agreement and recomputes (1) for each other agreement. The coefficients in (1) are independent of k, and the right side increases strictly with k. All shorter heights therefore pass.

For (2), sep14.TRIALS and large14.BIG give the additional selected box tests. The grid reports the largest certified M_eta cutoff from the indicated tests at each agreement and height, clipped above at N. A sufficient condition for a particular actual r carries the price of its own row, never a sum over rows. The search is finite and does not certify optimality over choices of box. See shadow14.md for an obstruction even with unrestricted length choices in particular boxes.

## Only some equality sites need to be counted

There is a strictly more local test than (2). Charge an equality site of order s at most

    max(0,C(q-g(s-1),s)-H)

above the baseline H. Replace the left side of (2) by the sum of these charges on retained equality sites. All other sites are already covered by H or the omission allowance. The maximum single charge is J1-H. In particular only the following inclusive ranges have positive charges at b=30. The displayed count limits apply to equality sites **in the range alone**. There is no restriction on the number of equality sites outside the range.

| Actual r | D,T | g,q | Positive range | Count at 70.65 | Count at 71.00 | Whole-list bound |
|---:|---:|---:|---:|---:|---:|---:|
|4|700,344|10,726|16..29|90176|54208|14064918228417188|
|5|729,344|10,757|14..29|63939|26699|24144234899639630|
|6|700,344|9,721|14..29|48780|9231|37820557119762353|

The individual charges and the intermediate agreements are verified by band14.py. Its criterion function accepts a histogram of raw (s,p_x) pairs and computes the direct signed surplus, retaining negative corrections as well. A positive surplus and a price below the comparator suffice. For instance the example with s=4 everywhere illustrates why a count of all equality sites loses information. Nothing here proves that an arbitrary equation obeys one of these count limits.

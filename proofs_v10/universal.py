"""Late pivot certificates and the weight change for the supplemental equation."""
from math import comb
from fractions import Fraction as F

N, A, K, p = 262144, 178469, 134920, 2130706433
budget = 269648998068151729
for i in range(3, K+1):
    x, y = comb(i,3), comb(i-1,3)
    assert x-y == comb(i-1,2) and (x-y) % p
    assert 3+3*(i-3) >= i
for degree in range(5,31):
    for m in range(degree+1):
        for w in range(degree-m+1):
            for e in range(degree-m-w+1):
                z = degree-m-w-e
                j = z+2*e+3*w+4*m-3
                assert j >= 2 and z+2*e+3*w+6*m <= 3+3*j
    assert max(6+K-1+K-3,degree*K) == degree*K
for t in (0,16):
    w,d = 1+3*t,6
    c = 2*d+t
    assert w+c*K <= c*A
    for h in range(8):
        for gap in range(int(h<=1),11):
            j = 5*h+gap
            pad = 2*gap+h-2
            assert pad>=0
            assert d+w-h*w+t*gap+h*(w-d)+c*(j-gap)+pad*d == w+c*j-d
    for r in range(K+1):
        assert (w+c*(K-r))*(N-r)*A <= (w+c*K)*N*(A-r)
    print('gradient weights',t,w,d,c)
for a in (178808,178779,178759,178740,A):
    U = F(N*(K+1),a)
    cost = int(9*U**2*F(1,2))
    first = (N-a)*(budget+1)//(budget+1-cost)+1
    def bound(m):
        return m*cost//(m+a-N)
    assert bound(first)<=budget and (first==N-a+1 or bound(first-1)>budget)
    print('late pivot A, site cost, sufficient sites, bound',a,cost,first,bound(first))
print('LATE_PIVOT_OK')

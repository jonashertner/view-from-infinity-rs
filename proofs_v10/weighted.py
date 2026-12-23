"""Nonzero-separant chart with weighted jet costs, using integer arithmetic."""
from itertools import product
from math import comb, prod

P = 2130706433
N = 262144
K = 134920
SCORES = (178808,178779,178759,178740,178469)


def price(b,box,k,A,a):
    """Price after one proper intersection, excluding the zero separant."""
    D,B,C,J = box
    w = 1+3*a
    d = b-1+9*a
    den = A*A*(1+a)*(1+2*a)*w
    return (b+12*a)*(D+a*(B+C+J))*(N*(w+(2*d+a)*k))**2//den


def bounds():
    box = (800,213,112,74)
    for b in range(5,31):
        for a in range(13):
            w = 1+3*a
            d = b-1+9*a
            c = 2*d+a
            assert b+12*a == d+w and c >= w and w < P
            for h in range(b+1):
                for delta in range(int(h<2),6):
                    # Only the sum of positive high offsets enters the calculation.
                    total = h*7
                    j = total+delta
                    pad = 2*j-2-(2*total-h)
                    low = d+w-h*w+a*delta
                    assert pad >= 0
                    assert low+h*w+c*total-h*d+pad*d == w+c*j-d
            for A in SCORES:
                num = (d+w)*(800+a*399)*(N*(w+c*K))**2
                den = A*A*prod(1+i*a for i in range(4))
                val = price(b,box,K,A,a)
                assert val*den <= num < (val+1)*den
                if a == 0:
                    assert val == b*800*(N*(1+2*(b-1)*K))**2//(A*A)
    # Worst k and smallest A for W+c*k <= c*A and the prefix price.
    assert K+1 <= min(SCORES) <= N
    for r in range(K+1):
        A = min(SCORES)
        assert (K+1-r)*(N-r)*A <= (K+1)*N*(A-r)
    print('weighted b ordinary best_price best_a, box', *box, 'k', K, 'A', min(SCORES))
    for b in (5,8,10,15,20,25,30):
        options = [price(b,box,K,min(SCORES),a) for a in range(13)]
        print(b,options[0],min(options),options.index(min(options)))
    assert price(30,box,K,178469,6) == 218929670678854877


def mul(f,g):
    out = [0]*(len(f)+len(g)-1)
    for i,a in enumerate(f):
        for j,b in enumerate(g):
            out[i+j] = (out[i+j]+a*b)%P
    return out


def test_polynomial(f):
    def slot(j):
        return [comb(i,j)*f[i]%P for i in range(j,len(f))]
    y,z,e,w = map(slot,range(4))
    row = mul(mul(y,y),mul(mul(w,w),w))
    for i,a in enumerate(mul(z,e)):
        row[i] = (row[i]+a)%P
    return row


def taylor(f,x):
    return [sum(comb(i,j)*f[i]*pow(x,i-j,P) for i in range(j,len(f)))%P
            for j in range(len(f))]


def jet_test():
    # f = X^9 + 2 X^7 + 3 X^5 + X + 5. Center x chosen with nonzero pivot.
    f = [5,1,0,0,0,3,0,2,0,1]
    x = 5
    coeff = taylor(f,x)
    beta = taylor(test_polynomial(f),x)
    assert beta == test_polynomial(coeff)
    k = len(f)-1
    assert len(beta)-1 == 5*k-9
    known = coeff[:4]
    sep = 3*known[0]**2*known[3]**2%P
    assert sep
    for j in range(1,k-2):
        probe = known+[0]*(k+1-len(known))
        pivot = comb(j+3,3)*sep%P
        base = test_polynomial(probe)[j]
        probe[j+3] = 1
        assert (test_polynomial(probe)[j]-base)%P == pivot
        answer = (beta[j]-base)*pow(pivot,-1,P)%P
        assert answer == coeff[j+3]
        known.append(answer)
    assert known == coeff
    # The lifted coordinates for a=1 lie in F_p[s] with s^2+s+1=0.
    assert P%3 == 2 and P%4 == 1
    def cmul(x,y):
        r,s = x
        u,v = y
        return ((r*u-s*v)%P,(r*v+s*u-s*v)%P)
    def cpow(x,n):
        z = (1,0)
        for _ in range(n):
            z = cmul(z,x)
        return z
    root = next(pow(v,(P-1)//4,P) for v in range(2,50)
                if pow(v,(P-1)//2,P) == P-1)
    gens = [(1,0),(P-1,0),(0,1),(root,0)]
    choices = [tuple(cpow(g,i) for i in range(j+1)) for j,g in enumerate(gens)]
    lifts = set(product(*choices))
    assert len(lifts) == 24
    for point in lifts:
        assert all(cpow(u,i+1)==(1,0) for i,u in enumerate(point))
        slots = [(coeff[i]-1+cpow(u,i+1)[0])%P for i,u in enumerate(point)]
        assert slots == coeff[:4]
        assert test_polynomial(slots)[0] == beta[0]
        assert slots[2] == coeff[2]
    print('weighted finite-field pivot, lifted points',sep,len(lifts))


if __name__ == '__main__':
    bounds()
    jet_test()
    print('WEIGHTED_EXACT_OK')

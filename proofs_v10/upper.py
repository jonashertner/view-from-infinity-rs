"""Septic proof for W degrees two and three. Exact arithmetic only."""
from collections import defaultdict
from itertools import product
from math import comb, gcd
from fractions import Fraction
from flags import N, K, A, P, LIMIT, SCORES, cost
from mixed import data

BOX = (800,221,156)
L = 610
SURCHARGE = 12*28
SLOPES = [(a,b) for a in range(1,8) for b in range(1,8) if gcd(a,b)==1]


def budgets():
    counts = {}
    n,d,j = data(*BOX,L)
    for H in range(2,8):
        for c in range(4,min(2*H,6)+1):
            sub = (793,221-H,156-c)
            n0,d0,j0 = data(*sub,L-4)
            step = j0-data(*sub,L-5)[2]
            count = n-n0
            degree = d-d0-7*n0
            assert min(count,degree,step)>0
            gap = count*A*L-degree*K-(j-j0)*N
            limit = 4*N+(gap-1)//step
            assert (limit-4*N)*step < gap <= (limit+1-4*N)*step
            counts[H,c] = limit-SURCHARGE
    assert min(counts.values())>=4*N
    print('Septic W2 W3 capped sum limits', sorted(counts.items()))
    return counts


def put(row,key,val):
    x = (row.get(key,0)+val)%P
    if x:
        row[key] = x
    else:
        row.pop(key,None)


def reduce_row(row,pivots):
    row = row.copy()
    while row:
        key = max(row)
        if key not in pivots:
            break
        v = row[key]
        for index,c in pivots[key].items():
            put(row,index,-v*c)
    return row


def expansion(z,e,w,y):
    for j in range(y+1):
        for k in range(y-j+1):
            for l in range(y-j-k+1):
                m = y-j-k-l
                coeff = comb(y,j)*comb(y-j,k)*comb(y-j-k,l)*(-1)**k
                yield j+2*k+3*l+4*m,(z+j,e+k,w+l,m),coeff


def matrix_orders(support,cap):
    # Rows are indexed by the output t order and four remaining exponents.
    # Columns refer to raw coefficients at X=x+t and Y=w_x+y.
    rows = [defaultdict(dict) for _ in range(cap)]
    for (z,e,w),d in support.items():
        for i in range(d+1):
            for t,q,c in expansion(z,e,w,i):
                for a in range(cap-t):
                    put(rows[a+t][q],(a,i,z,e,w),c)
    pivots = {}
    orders = defaultdict(lambda:[0])
    for s,group in enumerate(rows,1):
        for equation in group.values():
            r = reduce_row(equation,pivots)
            if r:
                key = max(r)
                inv = pow(r[key],-1,P)
                pivots[key] = {i:n*inv%P for i,n in r.items()}
        for (z,e,w),d in support.items():
            for i in range(d+1):
                series = orders[i,z,e,w]
                a = series[-1]
                while a<s and not reduce_row({(a,i,z,e,w):1},pivots):
                    a += 1
                series.append(a)
    return orders


def witness(orders,z,e,w,d,total=7):
    # Returns the best integer sum bound and its witnessing j, a, b.
    best = None
    for j in range(d+1):
        deg = (total-z-e-w-j)*K+z+2*e+3*w
        entries = list(zip(*(orders[i,z,e,w] for i in range(j,d+1))))
        miss = [min(v) for v in entries]
        hit = [min(c+i for i,c in enumerate(v)) for v in entries]
        for a,b in SLOPES:
            c0 = max(b*s-a*v for s,v in enumerate(miss))
            c1 = max(b*s-a*v for s,v in enumerate(hit))
            assert c0>=c1>=0
            price = (a*deg+c0*(N-A)+c1*A)//b
            result = (price,j,a,b,c0,c1)
            if best is None or result<best:
                best = result
    return best


def center(support,limit):
    # Only horizontal degree four or less, no other W^2, and [Z^3 W]
    # has Y degree at most one. Verify the coefficient identities directly.
    assert max(map(sum,support))<=4 and support[0,0,2]==5
    assert all(w<2 or (z,e,w)==(0,0,2) for z,e,w in support)
    assert support.get((3,0,1),-1)<=1
    for (z,e,w),d in support.items():
        for i in range(d+1):
            for a in range(5):
                shifted = defaultdict(int)
                for t,q,c in expansion(z,e,w,i):
                    shifted[a+t,*q] += c
                v = (a,i,z,e,w)
                assert shifted[1,4,0,1,0] == int(v==(0,1,3,0,1))
                assert shifted[2,2,0,2,0] == int(v==(0,2,0,0,2))
                assert shifted[3,3,0,2,0]-shifted[1,4,0,1,0] == int(v==(0,3,0,0,2))
                assert shifted[4,4,0,2,0] == int(v==(0,4,0,0,2))
                assert shifted[3,2,0,2,0]-shifted[4,2,0,1,1] == int(v==(1,2,0,0,2))
                assert shifted[4,3,0,2,0]-2*shifted[2,4,0,1,0] == (
                    int(v==(1,3,0,0,2))-int(v==(1,1,3,0,1)))
    # Integer control of the corrected centered quadratic.
    for f,g,h,t,w in product((-3,0,1,2),repeat=5):
        q4 = g+5*f*w
        q3 = h+4*g*w+10*f*w*w
        assert 5*f*(q3-t)-2*q4*q4 == 5*f*(h-t)-2*g*g
        if f:
            u = Fraction(-g,5*f)
            assert g+5*f*u==0
            assert q3-(h+4*g*u+10*f*u*u)==10*f*(w-u)**2
            for b in (-5,1):
                q2 = b+3*h*w+6*g*w*w+10*f*w**3
                p2 = b+3*h*u+6*g*u*u+10*f*u**3
                assert q2-p2==3*(h+4*g*u+10*f*u*u)*(w-u)+10*f*(w-u)**3
    assert max(((5-i)*K+6)+(i-2)*(K+6)+(5-i)*6 for i in range(2,6))<=3*K+24
    prices = (4*N+K+6,3*N+3*K+24+12,2*N+3*(N-A+K+12))
    assert max(prices)<=limit
    print('Septic 2 2 center sums and margin',prices,limit-max(prices))


def run_case(h0,u,counts):
    support = {(z,e,w):7-z-e-w-int(z+e+w>h0)
               for z in range(7) for e in range(7) for w in range(u+1)
               if e+2*w<=6 and z+2*e+3*w<=12 and z+e+w<=6}
    rounds = []
    margins = []
    used_center = False
    while any(w==u for z,e,w in support):
        H = max(map(sum,support))
        C = max(e+2*w for z,e,w in support)
        limit = min(x for (h,c),x in counts.items() if h<=H and c<=C)
        orders = matrix_orders(support,7-h0)
        delete = set()
        for q,d in support.items():
            val,j,a,b,c0,c1 = witness(orders,*q,d)
            if val<=limit:
                margins.append(limit-val)
                delete.add(q)
        if not delete:
            assert (h0,u)==(2,2) and not used_center
            center(support,limit)
            used_center = True
            delete.add((0,0,2))
        rounds.append(len(delete))
        support = {q:d-int(q in delete) for q,d in support.items() if d or q not in delete}
    assert used_center == ((h0,u)==(2,2))
    assert min(margins)>=0
    print('Septic H0 u reductions by round and least ordinary surplus',h0,u,rounds,min(margins))


def check():
    counts = budgets()
    for u in (3,2):
        for h0 in (0,1,2):
            run_case(h0,u,counts)
    for agreement in SCORES:
        for k in range(131272,K+1):
            assert 7<cost(7,800,k,agreement)<LIMIT
        price = cost(7,800,K,agreement)
        print('Septic W2 W3 agreement price slack',agreement,price,LIMIT-price)
    print('UPPER_EXACT_OK')


if __name__=='__main__':
    check()

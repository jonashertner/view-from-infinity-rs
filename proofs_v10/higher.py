"""Octic closure for both W degrees three and two."""
from flags import N, K, A, LIMIT, SCORES, cost
from upper import BOX, L, matrix_orders, witness
from mixed import data


def budgets():
    counts = {}
    n,d,j = data(*BOX,L)
    for H in range(2,9):
        for c in range(4,min(2*H,6)+1):
            sub = (792,221-H,156-c)
            n0,d0,j0 = data(*sub,L-5)
            step = j0-data(*sub,L-6)[2]
            count = n-n0
            degree = d-d0-8*n0
            assert min(count,degree,step)>0
            gap = count*A*L-degree*K-(j-j0)*N
            limit = 5*N+(gap-1)//step
            assert (limit-5*N)*step < gap <= (limit+1-5*N)*step
            counts[H,c] = limit-384
    assert min(counts.values())>=4*N
    print('Octic W2 W3 capped sum limits', sorted(counts.items()))
    return counts


# Polar G is the sum of these three Hasse coefficients.
POLAR = (((0,0,2),3),((1,1,1),2),((3,0,1),1))
FULL = (1204,319,223)
J0 = 903


def credits(s,high):
    if high is None:
        hit = s-int(s>=4)-int(s==8)
        miss = int(s>=4)+max(0,s-6)
        return miss,hit-miss
    hit = max(0,s-3)-int(s>=7)
    miss = max(0,s-5) if not high else 0
    return miss,hit-miss


def polar_check(support,h0,second=False):
    from collections import defaultdict
    from math import comb
    from upper import expansion, put, reduce_row, P
    cap = 8-h0
    high = h0==2
    for q,j in POLAR:
        z,e,w = q
        assert z+2*e+3*w==6 and j+z+e+w==5
        assert support[q]-j<=(3 if high else 2)
    rows = [defaultdict(dict) for _ in range(cap)]
    if second:
        support = support.copy()
        assert support[1,1,1]<=3 and support[3,0,1]<=2
        support[0,0,2] = 4
        for a in range(cap):
            for q,j in POLAR:
                for i in range(j,support[q]+1):
                    put(rows[a]['polar',i-j],(a,i,*q),comb(i,j))
    for (z,e,w),d in support.items():
        for i in range(d+1):
            for t,q,c in expansion(z,e,w,i):
                for a in range(cap-t):
                    put(rows[a+t][q],(a,i,z,e,w),c)
    pivots = {}
    tests = 0
    for s,group in enumerate(rows,1):
        for equation in group.values():
            r = reduce_row(equation,pivots)
            if r:
                key = max(r)
                inv = pow(r[key],-1,P)
                pivots[key] = {i:n*inv%P for i,n in r.items()}
        miss,gain = credits(s,None if second else high)
        for i in range(5 if second else 4):
            for a in range(max(miss,miss+gain-i)):
                wanted = {(a,j+i,*q):comb(j+i,j)
                          for q,j in POLAR if j+i<=support[q]}
                if second:
                    wanted = {(a,i,0,0,2):1}
                assert not reduce_row(wanted,pivots)
                tests += 1
    print('Octic polar local tests',h0,int(second),tests)


def adaptive(H,high):
    delta = 29-2*H
    sub = (1196,319-H,219)
    n,d,_ = data(*FULL,J0)
    m,e,_ = data(*sub,J0)
    n -= m
    d -= e+8*m
    wt,offset = (6,3) if high is None else (3,2)
    base = A*J0-delta*(wt*K+6-offset*A)
    top = J0+offset*delta
    slope = data(*sub,top)[2]-data(*sub,top-1)[2]
    assert min(n,d,base,slope)>0
    margins = []
    for s in range(0 if high is None else 3,7 if high else 9):
        miss,gain = credits(s,high)
        ell = J0+delta*(offset-gain)
        assert 0<ell<=top
        rank = data(*FULL,ell)[2]-data(*sub,ell-s)[2]
        margins.append(n*base-K*d-384*slope-N*(rank-n*delta*miss))
    assert min(margins)>0
    print('Octic adaptive H stage step least strict margin',H,('F' if high is None else ('G2' if high else 'G01')),delta,min(margins))


def walk(h0,u,counts):
    support = {(z,e,w):8-z-e-w-int(z+e+w>h0)
               for z in range(8) for e in range(7) for w in range(u+1)
               if e+2*w<=6 and z+2*e+3*w<=12 and z+e+w<=7}
    rounds = []
    margins = []
    while any(w==u for z,e,w in support):
        H = max(map(sum,support))
        C = max(e+2*w for z,e,w in support)
        limit = min(x for (h,c),x in counts.items() if h<=H and c<=C)
        orders = matrix_orders(support,8-h0)
        delete = set()
        for q,d in support.items():
            val,j,a,b,c0,c1 = witness(orders,*q,d,8)
            if val<=limit:
                margins.append(limit-val)
                delete.add(q)
        if not delete:
            assert u==2 and h0<=2
            assert H==(4 if h0==2 else 5) and C==4
            assert max(z+2*e+3*w for z,e,w in support)==6
            assert [q for q in support if q[2]==2]==[(0,0,2)]
            polar_check(support,h0)
            polar_check(support,h0,True)
            print('Octic remaining Y bounds',h0,limit,sorted(support.items()))
            break
        rounds.append(len(delete))
        support = {q:d-int(q in delete) for q,d in support.items() if d or q not in delete}
    assert min(margins)>=0
    print('Octic H0 u reductions by round and least surplus',h0,u,rounds,min(margins))


def cubic_nine():
    n,d,j = data(*BOX,L)
    counts = []
    for H in range(3,10):
        sub = (791,221-H,150)
        n0,d0,j0 = data(*sub,L-5)
        step = j0-data(*sub,L-6)[2]
        count = n-n0
        degree = d-d0-9*n0
        assert min(count,degree,step)>0
        gap = count*A*L-degree*K-(j-j0)*N
        counts.append(5*N+(gap-1)//step-432)
    assert min(counts)>=5*N
    print('Degree nine cubic capped sum limits',counts)
    for h0 in range(4):
        support = {(z,e,w):9-z-e-w-int(z+e+w>h0)
                   for z in range(9) for e in range(7) for w in range(4)
                   if e+2*w<=6 and z+2*e+3*w<=12 and z+e+w<=8}
        rounds = []
        margins = []
        while any(w==3 for z,e,w in support):
            H = max(map(sum,support))
            limit = min(counts[:H-2])
            orders = matrix_orders(support,9-h0)
            cuts = set()
            for q,d in support.items():
                val = witness(orders,*q,d,9)[0]
                if val<=limit:
                    margins.append(limit-val)
                    cuts.add(q)
            assert cuts
            rounds.append(len(cuts))
            support = {q:d-int(q in cuts) for q,d in support.items() if d or q not in cuts}
        print('Degree nine cubic H0 rounds least surplus',h0,rounds,min(margins))
    for a in SCORES:
        value = cost(9,800,K,a)
        assert 9<value<LIMIT
        print('Degree nine cubic agreement price slack',a,value,LIMIT-value)


def check():
    counts = budgets()
    for u in (3,2):
        for h0 in range(4):
            walk(h0,u,counts)
    for H in range(2,6):
        adaptive(H,None)
        adaptive(H,False)
        if H<=4:
            adaptive(H,True)
    for a in SCORES:
        value = cost(8,800,K,a)
        assert 8<value<LIMIT
        second = cost(8,1204,K,a)+4
        assert value<second<LIMIT
        print('Octic agreement cubic quadratic slack',a,value,second,LIMIT-second)
    cubic_nine()
    print('HIGHER_EXACT_OK')


if __name__=='__main__':
    check()

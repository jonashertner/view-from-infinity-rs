"""Linear W septics, two polar derivatives and adaptive lengths."""
from functools import cache
from itertools import product
from flags import K, A, N, cost, LIMIT, SCORES
from mixed import data
from upper import matrix_orders, expansion

M = N-A
FEE = 12*28
E2 = (0,2,0)
Z4 = (4,0,0)


def row(orders,q,d,i):
    z,e,w = q
    height = (7-z-e-w-i)*K+z+2*e+3*w
    matrix = list(zip(*(orders[j,*q] for j in range(i,d+1))))
    vals = tuple(min(v+j*(1-m) for j,v in enumerate(V))
                 for m in (0,1) for V in matrix)
    return height,vals


@cache
def dual(rows):
    n = len(rows[0][1])//2
    best = n*N
    for i,(di,vi) in enumerate(rows):
        for j,(dj,vj) in enumerate(rows[:i+1]):
            for a,b,l in product(range(1,11),range(11 if i>j else 1),range(1,5)):
                d = a*di+b*dj
                if d>=best*l:
                    continue
                margins = [s*l-a*x-b*y for s,x,y in zip(list(range(n))*2,vi,vj)]
                c = max(margins[:n])
                r = max(margins)-c
                val = (c*N+r*M+d)//l
                if val<best:
                    assert all(x<=c+(idx//n)*r for idx,x in enumerate(margins))
                    best = val
    return best


@cache
def budget(h,c,large=False):
    if large:
        D,B,F,L,delta = 4800,1344,960,3667,128
    elif h<=4 and c<=4:
        D,B,F,L,delta = 2000,553,390,1525,(61 if h==2 else 46)
    else:
        D,B,F,L,delta = 800,221,156,610,0
    n,d,j = data(D,B,F,L)
    sub = D-7,B-h,F-c
    a,b,r = data(*sub,L-4)
    n -= a
    d -= b+7*a
    step = r-data(*sub,L-5)[2]
    gap = n*A*L-d*K-(j-r)*N
    assert min(n,d,step,gap)>0
    limit = 4*N+(gap-1)//step-FEE
    if c==2 and (large or h in (2,4)):
        change = data(D,B,F,L+delta)[2]-data(*sub,L+delta-4)[2]-(j-r)
        gain = n*delta-change
        assert n*delta*100<=146*step and 100*gain>=46*step
        print('Adaptive H D step length gain limit',h,D,step,delta,gain,limit)
    return limit


def adaptive(orders,q,d,i,level,limit):
    height,vals = row(orders,q,d,i)
    n = len(vals)//2
    for m,s in product(range(2),range(n)):
        v = vals[m*n+s]
        lhs = 100*(s-4)+(146*m-46 if s<=4 else 0)
        assert lhs<=146*(v+m-level)-46,(q,s,m,v,lhs)
    total = 4*N+(146*(height+M-level*N)-46*N)//100
    assert total<limit,(total,limit)
    return total


def go(h0,limits):
    support = {(z,e,w):7-z-e-w-int(z+e+w>h0)
               for z,e,w in product(range(7),range(7),range(2))
               if z+e+w<=6 and z+2*e+3*w<=12 and e+2*w<=6}
    rounds = []
    while True:
        H = max(map(sum,support))
        C = max(e+2*w for z,e,w in support)
        limit = min(v for (h,c),v in limits.items() if h<=H and c<=C)
        orders = matrix_orders(support,7-h0)
        cuts = set()
        for q,d in support.items():
            val = dual(tuple(row(orders,q,d,i) for i in range(d+1)))
            if val<=limit:
                cuts.add(q)
        if cuts:
            rounds.append(len(cuts))
            support = {q:d-int(q in cuts) for q,d in support.items() if d or q not in cuts}
            continue
        assert C==2 and H in (3,4)
        if H==4:
            assert [q for q in support if sum(q)==4]==[Z4]
            if h0==2:
                prices = [adaptive(orders,q,d,4,0,limit)
                          for q,d in support.items() if sum(q)==2 and d==5]
                assert len(prices)==4
                print('Top degree two',rounds,prices,limit)
                return
            assert support[E2]==3 and support[Z4]==1
            relation(support,orders)
            print('Refined H4 support',h0,sorted(support.items()))
            support.pop(Z4)
        else:
            assert support[E2]==1
            bound = adaptive(orders,E2,1,0,2,min(budget(3,2,True),budget(2,2)))
            print('Horizontal up to three',h0,rounds,bound)
            return


def relation(support,orders):
    assert orders[1,*Z4][2]>=1 and orders[3,*E2][4]>=1
    for (z,e,w),d in support.items():
        for i in range(d+1):
            for a in range(5):
                v = (a,i,z,e,w)
                def coeff(t,b,c,u):
                    return sum(x for j,y,x in expansion(z,e,w,i)
                               if a+j==t and y==(b,c,u,0))
                assert coeff(4,3,2,0)+3*coeff(3,4,1,0)+5*coeff(2,5,0,0)==(
                    int(v==(1,3,*E2))+2*int(v==(1,1,*Z4)))
    for s,x in enumerate(orders[1,*Z4]):
        assert x>=int(s>=2)+max(0,s-5)
    for s,x in enumerate(orders[0,*Z4]):
        assert x>=int(s>=1)+int(s>=5)+int(s>=7)
    assert 1257200-2*N-3*K-4>2*K+4


def check():
    limits = {(h,c):budget(h,c) for h in range(2,8) for c in range(2,min(h+1,6)+1)}
    print('Septic linear W capped limits',sorted(limits.items()))
    assert min(limits.values())>=4*N
    for h0 in range(3):
        go(h0,limits)
    for a in SCORES:
        value = 1+cost(7,4800,K,a)
        assert 14<value<LIMIT
        print('Polar degree 4800 agreement price slack',a,value,LIMIT-value)
    print('POLAR_EXACT_OK')


if __name__=='__main__':
    check()

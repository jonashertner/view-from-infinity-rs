"""Septic linear W and g equal to one. Two nonuniform comparisons."""
from itertools import product
from functools import cache
from flags import K, A, N, LIMIT, SCORES, cost
from upper import matrix_orders
from mixed import data
from polar import dual, row, budget, M, FEE

ZW = (1,0,1)
Z3 = (3,0,0)


@cache
def parameters(q):
    D,B,C,L,d = (2000,553,390,1525,52) if q==ZW else (4800,1344,960,3667,128)
    n,b,j = data(D,B,C,L)
    sub = D-7,B-3,C-2
    a,r,v = data(*sub,L-4)
    n -= a
    b -= r+7*a
    slope = v-data(*sub,L-5)[2]
    v2 = data(*sub,L+d-4)[2]
    diff = v2-data(*sub,L+d-5)[2]-slope
    gain = n*d-(data(D,B,C,L+d)[2]-v2-j+v)
    limit = budget(3,2,q==Z3)
    assert limit==4*N+(n*A*L-b*K-N*(j-v)-1)//slope-FEE
    assert min(diff,gain,n,b,slope)>0
    print('Two-length test q limit slope difference gain miss',q,limit,slope,diff,gain,n*d)
    return limit,slope,diff,gain,n*d


def test(orders,q,d):
    vcap,step,diff,gain,loss = parameters(q)
    D,V = row(orders,q,d,d-1)
    F,U = row(orders,q,d,d)
    p,r,l,offset,sites = ((1450,600,1450,0,(0,1,2,3,5)) if q==ZW else
                          (1380,2623,1409,-1000,(0,1,2,4,5,6)))
    size = len(V)//2
    assert size>max(sites)+1
    for m,s in product(range(2),range(size)):
        j = m*size+s
        debit = (s-4)*step
        if s in sites:
            debit += (s-4)*diff-gain+m*loss
        rhs = offset+p*(V[j]-1)+r*U[j]+l*m
        assert 1000*debit<=rhs*step,(s,m,debit,rhs)
    total = 4*N+(offset*N+p*(D-N)+r*F+l*M)//1000
    assert total<vcap
    print('Effective capped total and limit',q,total,vcap)


def reduce_support(h0,limits):
    support = {(z,e,w):7-z-e-w-int(z+e+w>h0)
               for z,e,w in product(range(7),range(2),range(2))
               if z+e+w<=6 and e+w<=1}
    rounds = []
    while True:
        H = max(map(sum,support))
        price = min(limits[h] for h in range(2,H+1))
        v = matrix_orders(support,7-h0)
        cuts = set()
        for q,d in support.items():
            val = dual(tuple(row(v,q,d,i) for i in range(d+1)))
            if val<=price:
                cuts.add(q)
        if cuts:
            rounds.append(len(cuts))
            support = {q:d-int(q in cuts) for q,d in support.items() if d or q not in cuts}
            continue
        assert H==3
        if h0==2:
            assert max(sum(q) for q,d in support.items() if sum(q)+d==7)<2
            print('Incompatible top H0',h0,rounds)
            return
        if ZW in support:
            assert support[ZW]==4
            assert dual(tuple(row(v,ZW,4,i) for i in range(5)))<=limits[2]
            test(v,ZW,4)
            support[ZW] -= 1
            continue
        if support[Z3]==3:
            test(v,Z3,3)
            support[Z3] -= 1
            continue
        assert support=={(0,0,0):7,(0,0,1):5+h0,(0,1,0):5+h0,(1,0,0):5+h0,
                         (1,1,0):4,(2,0,0):4,Z3:2}
        print('Residual g=1',h0,rounds,sorted(support.items()))
        return


def check():
    limits = {h:budget(h,2) for h in range(2,8)}
    assert min(limits.values())>=4*N
    for h0 in range(3):
        reduce_support(h0,limits)
    for a in SCORES:
        value = 1+cost(7,4800,K,a)
        assert 14<value<LIMIT
        print('Pure degree 4800 agreement price slack',a,value,LIMIT-value)
    print('PURE_EXACT_OK')


if __name__=='__main__':
    check()

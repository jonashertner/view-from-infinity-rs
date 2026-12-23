"""Degree ten EW groups. Fixed dual inequalities and sensitivity in k and A."""
from itertools import combinations, product
from functools import cache
from flags import A,K,N
from lin13 import F,P8,residual
from nonic import pivots
from nine import reduce_row
from quadratic import cross,deriv,patterns
from rank13 import rank,diff,WIDECUT

CERT={
    ((1, 1), (2, 2)): (8, 22, 15, 0, 6, 4),
    ((1, 1), (1, 4)): (1, 1, 2, 0, 3, 1),
    ((2, 1), (1, 3)): (2, 3, 3, 1, 7, 0),
    ((3, 1), (1, 2)): (12, 52, 13, 1, 0, 8),
    ((5, 1),): (8, 34, 9, 1),
    ((1, 2), (1, 3)): (1, 2, 2, 0, 1, 2),
    ((1, 5),): (1, 0, 2, 5),
    ((1, 1), (1, 2), (1, 3)): (1, 3, 2, 0, 0, 0, 0, 1, 2),
    ((1, 1), (1, 5)): (1, 1, 2, 0, 4, 1),
    ((2, 1), (2, 2)): (8, 28, 14, 4, 9, 0),
    ((2, 1), (1, 4)): (2, 3, 3, 1, 9, 0),
    ((3, 1), (1, 3)): (1, 3, 2, 0, 1, 1),
    ((4, 1), (1, 2)): (29, 102, 53, 2, 0, 21),
    ((6, 1),): (8, 32, 11, 1),
    ((1, 2), (1, 4)): (1, 2, 2, 0, 2, 2),
    ((3, 2),): (3, 14, 4, 1),
    ((2, 3),): (2, 6, 4, 3),
    ((1, 6),): (2, 0, 3, 13),
    ((1, 1), (1, 2), (1, 4)): (1, 3, 2, 0, 0, 1, 0, 1, 2),
    ((1, 1), (3, 2)): (19, 107, 21, 0, 4, 7),
    ((1, 1), (2, 3)): (4, 14, 8, 0, 5, 2),
    ((1, 1), (1, 6)): (1, 1, 2, 0, 5, 1),
    ((2, 1), (1, 2), (1, 3)): (1, 4, 2, 0, 0, 1, 0, 0, 2),
    ((2, 1), (1, 5)): (2, 2, 4, 1, 11, 0),
    ((3, 1), (2, 2)): (4, 18, 7, 1, 4, 0),
    ((3, 1), (1, 4)): (1, 3, 2, 0, 4, 0),
    ((4, 1), (1, 3)): (1, 4, 2, 0, 3, 0),
    ((5, 1), (1, 2)): (37, 187, 43, 3, 0, 16),
    ((7, 1),): (10, 46, 13, 1),
    ((1, 2), (1, 5)): (1, 2, 2, 0, 3, 2),
    ((2, 2), (1, 3)): (2, 6, 3, 2, 6, 0),
    ((1, 3), (1, 4)): (1, 3, 2, 0, 1, 3),
    ((1, 7),): (1, 0, 2, 7),
    ((1, 1), (1, 2), (1, 5)): (1, 3, 2, 0, 0, 2, 0, 1, 2),
    ((1, 1), (2, 2), (1, 3)): (1, 3, 2, 0, 1, 3, 0, 1, 0),
    ((1, 1), (1, 3), (1, 4)): (1, 4, 2, 0, 0, 0, 0, 1, 3),
    ((1, 1), (1, 7)): (1, 1, 2, 0, 6, 1),
    ((2, 1), (1, 2), (1, 4)): (1, 4, 2, 0, 0, 2, 0, 0, 2),
    ((2, 1), (3, 2)): (6, 39, 9, 3, 1, 0),
    ((2, 1), (2, 3)): (2, 9, 4, 1, 3, 0),
    ((2, 1), (1, 6)): (2, 2, 4, 1, 13, 0),
    ((3, 1), (1, 2), (1, 3)): (1, 5, 2, 0, 0, 1, 0, 0, 2),
    ((3, 1), (1, 5)): (1, 3, 2, 0, 5, 0),
    ((4, 1), (2, 2)): (13, 64, 26, 2, 16, 0),
    ((4, 1), (1, 4)): (1, 4, 2, 0, 4, 0),
    ((5, 1), (1, 3)): (1, 5, 2, 0, 3, 0),
    ((6, 1), (1, 2)): (31, 144, 62, 2, 0, 19),
    ((8, 1),): (10, 46, 15, 1),
    ((1, 2), (2, 3)): (2, 6, 4, 5, 3, 0),
    ((1, 2), (1, 6)): (1, 2, 2, 0, 4, 2),
    ((2, 2), (1, 4)): (1, 2, 2, 1, 5, 0),
    ((4, 2),): (8, 22, 21, 6),
    ((1, 3), (1, 5)): (1, 3, 2, 0, 2, 3),
    ((2, 4),): (1, 4, 2, 2),
    ((1, 8),): (2, 0, 3, 16),
}

def check_pattern(pat,values):
    d = sum(n*r for n,r in pat)
    l,alpha,beta,*costs = CERT[pat]
    assert l > 0 and min(CERT[pat]) >= 0
    pairs = list(combinations(range(len(pat)),2))
    assert len(costs) == len(pat)+len(pairs)
    choices = [[(a,b) for b in range(n+1) for a in range(int(b>0),b+1)]
               for n,r in pat]
    checked = 0
    for s,vec in enumerate(values):
        v = vec
        assert all(x>=y for x,y in zip(v,v[1:]))
        mult = min(j+x for j,x in enumerate(v))
        for c in range(min(v),s+1):
            for ab in product(*choices):
                if c+sum(a*r for (a,b),(n,r) in zip(ab,pat)) < mult:
                    continue
                if sum(b*r for (a,b),(n,r) in zip(ab,pat)) < sum(x>c for x in v):
                    continue
                rows_i = [tuple(max(a-j,int(j<b)) for j in range(n+1))
                          for (a,b),(n,r) in zip(ab,pat)]
                if pat == ((d,1),):
                    rows_i = [tuple(max(x-c,0) for x in v)]
                orders = [a if n==1 else deriv(row)
                          for (a,b),(n,r),row in zip(ab,pat,rows_i)]
                orders.extend(cross(rows_i[i],rows_i[j]) for i,j in pairs)
                assert l*s <= alpha+beta*c+sum(x*y for x,y in zip(orders,costs)), (pat,s,c,ab)
                checked += 1
    assert checked

    return bound(pat,K,A)



def bound(pat,k,a):
    l,alpha,beta,*costs = CERT[pat]
    d = sum(n*r for n,r in pat)
    pairs = list(combinations(range(len(pat)),2))
    ans = alpha*N+beta*((8-d)*k+5)
    inc = []
    for i,(n,r) in enumerate(pat):
        ans += costs[i]*(k+N-a if n==1 else n*(n-1)*k)
        inc.append(costs[i]*(2*n-1))
    for (i,j),cost in zip(pairs,costs[len(pat):]):
        n,m = pat[i][0],pat[j][0]
        ans += cost*n*m*k
        inc[i] += cost*m
        inc[j] += cost*n
    assert all(v<=beta*r for v,(n,r) in zip(inc,pat))
    return ans//l


@cache
def wide():
    D,T,L=2400,1032,1830
    n,d,j,_=rank((D,T,T,T,L))
    small=(D-10,T-5,T-5,T-5)
    m,f,_,sigma=rank(small+(L,))
    n-=m
    d-=f+10*m
    slope=40834936047
    values=[]
    for s in range(11):
        extra,full=diff(10,5,D,T,L,s)
        values.append(j-rank(small+(L-s,))[2]+extra-slope*s)
    assert n>0 and d>0
    return n*L,d,slope,N*max(values)+12*full+480*sigma+1


def cutoff(k,a):
    n,d,m,c=wide()
    return (n*a-d*k-c)//m


def maximum_height(pat,a):
    lo,hi=200,3850
    while lo+1<hi:
        h=(lo+hi)//2
        k=131071+h
        if bound(pat,k,a)<=cutoff(k,a):lo=h
        else:hi=h
    return lo


def check():
    assert cutoff(K,A)==WIDECUT[5]
    assert set(CERT)=={p for d in range(5,9)for p in patterns(d)}
    for d in range(5,9):
        V=None
        for h in range(3):
            S=residual(h)
            if d>S[F]:continue
            S[F]=d
            pv=pivots(S,10-h,[P8])
            rows=[tuple(next(i for i in range(s+1)if i==s or reduce_row({(i,j,*F):1},p))
                        for j in range(d+1))for s,p in enumerate(pv)]
            if V is None:V=rows
            assert rows==V[:len(rows)]
        for pat in patterns(d):
            v=check_pattern(pat,V)
            print('EW pattern, capped sum, last heights',pat,v,
                  *(maximum_height(pat,a)for a in (178808,178779,178759,178740,A)))
    for a in (178808,178779,178759,178740,A):
        m=[maximum_height(pat,a)for pat in CERT]
        print('EW agreement, patterns, paid, all-pattern last height',a,len(m),m.count(3849),min(m))
    print('GROUP13_OK')

if __name__=='__main__':
    check()

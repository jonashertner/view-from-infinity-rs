"""Quadratic W nonics. Simultaneous resultants on grouped squarefree factors."""
from functools import cache
from itertools import combinations, product
from flags import K, N, A
from lowtop import Q, PROGRAM, dual, pivots, rows, shifted
from nine import assign, reduce_row, raw
from lowtop import trim

TARGET = 1630000
EARLY = 1581000
ORDERS = tuple(tuple(map(int, v)) for v in
               '0000000 1000000 2100000 3210000 3211000 '
               '4321100 5432110 6543211 6544322 7654433'.split())

# The two Low top support lines of lowtop.py, in (Z,E,W) order.
CEILINGS = {
    (0,0,0):9, (0,0,1):7, (0,0,2):6, (0,1,0):7, (0,1,1):6,
    (0,2,0):6, (1,0,0):7, (1,0,1):6, (1,1,0):6, (1,1,1):4,
    (1,2,0):4, (2,0,0):6, (2,0,1):5, (2,1,0):5, (2,2,0):2,
    (3,0,0):5, (3,0,1):3, (3,1,0):3, (4,0,0):4, (4,1,0):1,
    (5,0,0):2, (6,0,0):0
}
STEPS = {
    4: [[(1,1,1),(3,0,1),(3,1,0),(4,0,0),(5,0,0),(6,0,0)],
        [(1,1,1),(1,2,0),(2,0,1),(2,1,0),(2,2,0),(3,0,1),(4,0,0),(4,1,0)]],
    5: [[(4,0,0),(5,0,0),(6,0,0)], [(2,2,0),(4,1,0)], [(2,2,0),(4,1,0)]],
    6: [[(2,0,1),(2,1,0),(2,2,0),(4,0,0),(4,1,0),(5,0,0),(6,0,0)],
        [(2,2,0),(3,0,0),(4,1,0),(5,0,0)]],
}


def start(h):
    prev = [pol for pol, _, _ in PROGRAM[9,h]]
    sup = shifted(raw(9,2,h),prev)
    assert max(map(sum,sup)) <= 6
    assert max(e+2*w for z,e,w in sup) == 4
    assert max(z+2*e+3*w for z,e,w in sup) <= 7
    if h < 2:
        a,b,c = (0,2,1),(0,3,0),(1,0,2)
        groups = [[a,b,c,(2,2,0),(3,0,1),(4,1,0)],
                  [a,b,c,(1,1,1),(3,1,0)], [a,b,c,(1,2,0)], [a,b,c]]
        groups += [[a,b,c],[a,c],[b]] if not h else [[a,c],[b,c]]
        for group in groups:
            pv = pivots(sup,9-h,prev)
            sup = shifted(trim(sup,pv,group,EARLY-1),prev)
        assert sup == {q:t+int(sum(q)==1)*h for q,t in CEILINGS.items()}
    assert max(z+2*e+3*w for z,e,w in sup) == 6
    assert [q for q in sup if q[2]==2] == [Q]
    assert sup[Q] == 6+int(h==2)
    for d in range(7 if h==2 else 4):
        ss = dict(sup)
        ss[Q] = d
        if d==3 and h<2:
            for step in [[(1,1,1),(2,2,0),(3,0,1),(3,1,0),(4,1,0),(5,0,0),(6,0,0)],
                         [(1,1,1),(1,2,0),(2,2,0),(3,0,1),(4,0,0)]]:
                pv = pivots(ss,9-h,prev)
                ss = trim(ss,pv,step,TARGET-1,rows(ss,pv,Q))
        val = dual(rows(ss,pivots(ss,9-h,prev),Q))
        print('Small degree cap',h,d,val)
        assert val < TARGET
    return sup,prev


def reduce_support(h, d, initial):
    sup,prev = initial
    sup = dict(sup)
    sup[Q] = d
    assert max(z+2*e+3*w for z,e,w in sup) == 6
    assert max(e+2*w for z,e,w in sup) == 4
    for step in STEPS.get(d, ()):
        pv = pivots(sup, 9-h, prev)
        known = rows(sup, pv, Q)
        vals = [dual(rows(sup,pv,q)+known) for q in step]
        print('Polar cuts', h, d, vals)
        assert max(vals) < TARGET
        sup = {q:r for q,t in sup.items() if (r:=t-int(q in step)) >= 0}
        sup = shifted(sup, prev)
        assert sup[Q] == d
    pv = pivots(sup, 9-h, prev)
    if d == 4:
        v = dual(rows(sup, pv, Q))
        print('Final polar cap', h, d, v)
        assert v < TARGET
        return
    for s, p in enumerate(pv):
        for j, v in enumerate((ORDERS[s]+(0,))[:d+1]):
            assert v <= s
            for i in range(v):
                assert not reduce_row({(i,j,*Q):1}, p), (s,i,j)
    print('Coefficient orders verified', h, d)


# Pattern ((n_1,r_1),...). Certificate (l,alpha,beta, D_i..., B_ij...).
CERT = {
    ((1,1),(2,2)): (8,25,11,0,6,4),
    ((1,1),(1,4)): (2,2,3,0,7,2),
    ((2,1),(1,3)): (2,3,3,1,6,0),
    ((3,1),(1,2)): (6,15,9,1,4,4),
    ((5,1),): (19,56,27,3),
    ((1,2),(1,3)): (3,8,4,0,3,6),
    ((1,5),): (3,0,4,17),
    ((1,1),(1,2),(1,3)): (1,3,2,0,0,0,0,1,2),
    ((1,1),(1,5)): (2,2,3,0,9,1),
    ((2,1),(2,2)): (2,7,3,1,2,0),
    ((2,1),(1,4)): (3,6,4,1,11,0),
    ((3,1),(1,3)): (9,21,12,2,23,2),
    ((4,1),(1,2)): (34,117,51,3,0,22),
    ((6,1),): (16,54,23,2),
    ((1,2),(1,4)): (3,8,4,0,6,4),
    ((3,2),): (6,24,9,2),
    ((2,3),): (6,22,8,7),
    ((1,6),): (3,0,4,18),
    ((1,1),(1,2),(1,4)): (1,3,2,0,0,1,0,1,2),
    ((1,1),(3,2)): (6,24,9,0,2,3),
    ((1,1),(2,3)): (4,14,8,0,5,2),
    ((1,1),(1,6)): (2,2,3,0,10,2),
    ((2,1),(1,2),(1,3)): (1,4,2,0,0,1,0,0,2),
    ((2,1),(1,5)): (2,2,4,1,11,0),
    ((3,1),(2,2)): (1,5,2,0,1,0),
    ((3,1),(1,4)): (4,6,8,1,15,2),
    ((4,1),(1,3)): (1,4,2,0,0,1),
    ((5,1),(1,2)): (12,47,17,1,0,6),
    ((7,1),): (10,39,13,1),
    ((1,2),(1,5)): (1,2,2,0,3,2),
    ((2,2),(1,3)): (1,2,2,1,3,0),
    ((1,3),(1,4)): (1,3,2,0,1,3),
    ((1,7),): (3,0,4,21)
}


def patterns(d, start=1):
    if not d:
        yield ()
    for r in range(start, d+1):
        for n in range(1, d//r+1):
            for rest in patterns(d-n*r, r+1):
                yield ((n,r),)+rest


@cache
def cross(a, b):
    dp = {0:0}
    for u,v in ((a,b),(b,a)):
        for shift in range(len(v)-1):
            new = {}
            for mask,t in dp.items():
                for i,x in enumerate(u):
                    bit = 1 << (shift+i)
                    if mask & bit:
                        continue
                    j = mask | bit
                    new[j] = min(new.get(j,t+x), t+x)
            dp = new
    return dp[(1 << (len(a)+len(b)-2))-1]


@cache
def deriv(v):
    return assign(len(v)-1,v)


def check_pattern(pat):
    d = sum(n*r for n,r in pat)
    l,alpha,beta,*costs = CERT[pat]
    assert l > 0 and min(CERT[pat]) >= 0
    pairs = list(combinations(range(len(pat)),2))
    assert len(costs) == len(pat)+len(pairs)
    ans = alpha*N+beta*((7-d)*K+6)
    inc = []
    for i,(n,r) in enumerate(pat):
        ans += costs[i]*(K+N-A if n==1 else n*(n-1)*K)
        inc.append(costs[i]*(2*n-1))
    for (i,j),cost in zip(pairs,costs[len(pat):]):
        n,m = pat[i][0],pat[j][0]
        ans += cost*n*m*K
        inc[i] += cost*m
        inc[j] += cost*n
    assert all(v<=beta*r for v,(n,r) in zip(inc,pat))
    choices = [[(a,b) for b in range(n+1) for a in range(int(b>0),b+1)]
               for n,r in pat]
    checked = 0
    for s,vec in enumerate(ORDERS[:8 if d==7 else 10]):
        v = (vec+(0,))[:d+1]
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
    assert checked and ans//l < TARGET
    print('Degree pattern profiles cap', d, pat, checked, ans//l)
    return ans//l


def check():
    from rank12 import CUTOFF, target
    assert CUTOFF[4] >= TARGET
    for h in range(3,7):
        assert target(h,4,7)[0] >= EARLY
    for h in range(3):
        initial = start(h)
        for d in ((7,) if h==2 else (4,5,6)):
            reduce_support(h,d,initial)
    all_types = set(patterns(5)) | set(patterns(6)) | set(patterns(7))
    assert set(CERT) == all_types
    worst = max(check_pattern(pat) for pat in CERT)
    print('Largest resultant bound and slack', worst, TARGET-worst)


if __name__ == '__main__':
    check()

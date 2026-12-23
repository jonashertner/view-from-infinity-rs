"""Upper support with a single W squared coefficient at b=9."""
from math import comb
from flags import A, K, N, LIMIT, P, SCORES
from nonic import PROGRAM, raw, clean_eq, stats, tier, reduce_row, pivots, table
from polar import dual
from prices import zero

BOX9 = 8000, 2144, 1512, 6072
T = 1590767
Z = (1, 1, 1)
Q = (0, 0, 2)
B = K+N-A+20


def shifted(sup, prev):
    pv = clean_eq(sup, prev)
    return {q: d for q, m in sup.items()
            if (d := max((i for i in range(m+1)
                          if reduce_row({(q, i): 1}, pv)), default=-1)) >= 0}


def price(h, rec):
    D, X, Y, L = BOX9
    cap, n, sl = tier(9, h, 4, BOX9)
    assert cap >= T-1
    print('Nonic large box H limit', h, cap)
    if h < 3:
        return
    height, vec = rec
    base, delta = {3: (6479, 144), 4: (6462, 133), 5: (6445, 123)}[h]
    a, u, _ = stats(*BOX9)
    b, v, _ = stats(D-9, X-h, Y-4, L)
    def cof(y):
        return stats(D-9, X-h, Y-4, y)[2]
    sig = cof(base)-cof(base-1)
    gap = n*(base*A-delta*height)-K*(u-v-9*b)-432*sig
    assert a-b == n and min(gap, sig, base*A-delta*height) > 0
    margins = []
    for s, (m, x) in enumerate(vec):
        length = base-delta*(x-m)
        assert 0 < length <= base
        debt = stats(D, X, Y, length)[2]-cof(length-s)-n*delta*m
        margins.append((gap-N*debt)//sl)
    assert min(margins)>0
    print('ZEW H margins', h, margins)


def assign(n, v):
    # Exact minimum over nonzero-pattern assignments of the Sylvester matrix.
    dp = {0: 0}
    for j in (0, 1):
        for shift in range(n-1+j):
            nxt = {}
            for mask, low in dp.items():
                for i in range(j, n+1):
                    bit = 1 << (shift+i-j)
                    if bit & mask:
                        continue
                    k = mask | bit
                    nxt[k] = min(nxt.get(k, 1000), low+v[i])
            dp = nxt
    return dp[(1 << (2*n-1))-1]


def check():
    sup = raw(9, 2, 2)
    prev = [v for v, _, _ in PROGRAM[9, 2]]
    sup = shifted(sup, prev)
    assert max(z+2*e+3*w for z,e,w in sup) <= 6
    assert max(map(sum, sup)) == 5
    assert [q for q in sup if q[2] == 2] == [Q]
    rec = table(sup, pivots(sup, 7, prev), 9, ((Z, 0, 1),))
    print('ZEW', rec)
    for h in range(2, 6):
        price(h, rec)
    D, X, Y, _ = BOX9
    for a in SCORES:
        assert 4+23*K <= 23*a
        p = zero(9, K, a)+4+15*(D+X+Y)*(N*(4+23*K))**2//(24*a*a)
        assert p < LIMIT
        print('Nonic support price slack', a, p, LIMIT-p)
    prev.append(((Z, 0, 1),))
    sup = shifted(sup, prev)
    for d in range(6):
        S = dict(sup)
        S[Q] = d
        pv = pivots(S, 7, prev)
        rows = []
        for i in range(d+1):
            ht, vals = table(S, pv, 9, ((Q, i, 1),))
            rows.append((ht, tuple([x for m, x in vals]+[m for m, x in vals])))
        assert dual(tuple(rows)) < T
        print('Nonic W squared Y degree and sum', d, dual(tuple(rows)))
    pv = pivots(sup, 7, prev)
    vec = [[next(i for i in range(8) if reduce_row({(i,j,*Q): 1}, p))
            for j in range(8)] for p in pv]
    print('W squared order table', vec)
    for s, v in enumerate(vec):
        assert all(v[j] for j in range(s))
        assert min(j+x for j, x in enumerate(v)) >= s-1
        assert assign(7, v) >= 10*s-39
        assert assign(6, v) >= 10*s-39
    assert 10*T-39*N > 42*K+13*6
    assert T-5*N-12 > 2*K+18
    assert assign(3, [2, 1, 1, 0]) >= 3
    assert 3*(T-5*N-12) > 6*K+30
    m = [[min(v[l]+l-j for l in range(j, 8)) for j in range(8)] for v in vec]
    for s in (6, 7):
        assert m[s][5] >= s-5
    assert T-5*N-12 > 2*K+18
    assert 4*(T-4*N-18) > 3*(5*K+36)
    assert T-3*N-3*B-6 > K+12
    for s in (5, 6, 7):
        assert m[s][3] >= 2+int(s==7)
        assert m[s][4] >= 1+int(s>=6)
    assert T-3*N-B-18 > 4*K+30
    assert 2*(T-2*N-2*B-18) > 3*(3*K+24)
    assert N+6*B < T
    for l in (4, 5):
        assert 0 < comb(l, 2) < P
    assert 0 < 10*2-5 < P
    assert 0 < 5 < P
    assert 10*T-39*N > 41*K+66
    for r in range(4, 7):
        assert (7-r)*N+(r-1)*(K+N-A)+K+6 < T
    assert 4*N+4*K+6 < T
    print('NONIC_LARGE_EXACT_OK')


if __name__ == '__main__':
    check()

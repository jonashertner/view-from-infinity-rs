"""Quadratic W with H0 zero or one. Exact identity tests."""
from nine import (raw, shifted, PROGRAM, BOX9, tier, pivots, table, Q,
                  dual, K, N, A, LIMIT, SCORES, zero)


def rows(sup, pv, q):
    out = []
    for i in range(sup[q]+1):
        ht, vals = table(sup, pv, 9, ((q, i, 1),))
        out.append((ht, tuple([x for m, x in vals]+[m for m, x in vals])))
    return tuple(out)


def trim(sup, pv, picks, threshold, known=()):
    out = dict(sup)
    for q in picks:
        val = dual(rows(sup, pv, q)+known)
        assert val <= threshold, (q, val, threshold)
        if out[q]:
            out[q] -= 1
        else:
            del out[q]
    return out


def run(h):
    prev = [pol for pol, _, _ in PROGRAM[9, h]]
    sup = shifted(raw(9, 2, h), prev)
    assert max(z+2*e+3*w for z, e, w in sup) <= 7
    assert max(map(sum, sup)) <= 6
    limit = min(tier(9, j, 4, BOX9)[0] for j in range(2, 7))
    print('Low top', h, 'limit', limit)
    assert limit >= 1581370
    a, b, c = (0, 2, 1), (0, 3, 0), (1, 0, 2)
    groups = [[a,b,c,(2,2,0),(3,0,1),(4,1,0)],
              [a,b,c,(1,1,1),(3,1,0)], [a,b,c,(1,2,0)], [a,b,c]]
    groups += [[a,b,c],[a,c],[b]] if not h else [[a,c],[b,c]]
    for step in groups:
        pv = pivots(sup, 9-h, prev)
        sup = shifted(trim(sup, pv, step, limit), prev)
    assert [q for q in sup if q[2] == 2] == [Q] and sup[Q] == 6
    assert max(z+2*e+3*w for z, e, w in sup) <= 6
    print('Low top support', sorted(sup.items()))
    for d in range(4):
        ss = dict(sup)
        ss[Q] = d
        if d == 3:
            for step in [[(1,1,1),(2,2,0),(3,0,1),(3,1,0),(4,1,0),(5,0,0),(6,0,0)],
                         [(1,1,1),(1,2,0),(2,2,0),(3,0,1),(4,0,0)]]:
                pv = pivots(ss, 9-h, prev)
                now = min(tier(9, j, 4, BOX9)[0] for j in range(2, max(map(sum, ss))+1))
                ss = trim(ss, pv, step, now, rows(ss, pv, Q))
        val = dual(rows(ss, pivots(ss, 9-h, prev), Q))
        assert val <= limit
        print('Excluded degree', d, val)
    pv = pivots(sup, 9-h, prev)
    val = dual(rows(sup, pv, (6, 0, 0))+rows(sup, pv, Q))
    assert val <= limit
    print('Y degree six excludes Z sixth', val)


def lowcost(k,a):
    return zero(9,k,a)+18+16*sum(BOX9[:3])*(N*(4+25*k))**2//(24*a*a)


if __name__ == '__main__':
    for a in SCORES:
        p = lowcost(K,a)
        assert 4+25*K <= 25*a and p < LIMIT
        print('Low top cost and slack', a, p, LIMIT-p)
    for h in (0, 1):
        run(h)

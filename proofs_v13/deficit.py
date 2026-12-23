"""Resultant estimates for content and repeated factors."""
from nine import N, K, T, Q, assign, shifted, raw, PROGRAM, Z, pivots, reduce_row


def check():
    prev = [v for v, _, _ in PROGRAM[9, 2]] + [((Z, 0, 1),)]
    sup = shifted(raw(9, 2, 2), prev)
    pv = pivots(sup, 7, prev)
    rows = [[next(i for i in range(8) if reduce_row({(i, j, *Q): 1}, p))
             for j in range(7)] for p in pv]
    sites = T-5*N-K-6
    print('Full sites before excess', sites)
    assert sites > K
    for n in (2, 3):
        assert assign(n, list(range(n, -1, -1))) == n*(n-1)
        assert 2*n*(n-1) >= 2*n-1
    for s, v in enumerate(rows):
        assert all(0 <= x-y <= 1 for x, y in zip(v, v[1:]))
        assert min(j+x for j, x in enumerate(v)) >= s-1
        assert v[6] >= s-6
        for c in range(v[6], 4):
            delta = 6+c-s
            rhs = 20-8*delta-c
            if rhs <= 0:
                continue
            aligned = [max(0, x-c) for x in v[2:]]
            off = [max(0, x-c) for x in v[:5]]
            val = assign(4, aligned)+4*max(0, 3-delta)
            bad = assign(4, off)
            print('s c target aligned off', s, c, rhs, val, bad)
            assert val >= rhs and (bad >= rhs or off[-1] > 0)
    assert 20-8*(6+4-7)-4 < 0
    slack = 8*T-28*N-28*K-11*(K+6)
    assert slack > 0 and 16 <= 2*11
    print('Deficit comparison slack', slack)


if __name__ == '__main__':
    check()

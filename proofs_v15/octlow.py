"""Polar reductions in the linear W case."""
from functools import cache
from itertools import product
from flags import N, A, K, LIMIT, SCORES, cost
from mixed import data
from polar import row, dual
from upper import matrix_orders


@cache
def limit(b, h, c):
    D, B, F, L = 800, 221, 156, 610
    t = (2*b)//3
    n, d, j = data(D, B, F, L)
    sub = D-b, B-h, F-c
    a, u, r = data(*sub, L-t)
    step = r-data(*sub, L-t-1)[2]
    n -= a
    d -= u+b*a
    gap = n*A*L-d*K-(j-r)*N
    assert min(n, d, step) > 0
    return t*N+(gap-1)//step-48*b


def forms(b, v, q, d):
    return tuple((w+(b-7)*K, u) for i in range(d+1)
                 for w, u in [row(v, q, d, i)])


def start(b, h0, g):
    return {(z, e, w): b-z-e-w-int(z+e+w > h0)
            for z, e, w in product(range(b), range(g+1), range(2))
            if z+e+w < b and z+2*e+3*w <= 12 and e+w <= g and e+2*w <= 6}


def reduce(b, h0, g=1):
    S = start(b, h0, g)
    rounds = []
    while True:
        H = max(map(sum, S))
        C = max(e+2*w for z, e, w in S)
        bound = min(limit(b, h, c) for h in range(1, H+1)
                    for c in range(2, min(h+1, C)+1))
        v = matrix_orders(S, b-h0)
        cuts = {q for q, d in S.items() if dual(forms(b, v, q, d)) <= bound}
        if not cuts:
            return S, rounds
        rounds.append(len(cuts))
        S = {q: d-int(q in cuts) for q, d in S.items() if d or q not in cuts}


def check():
    for b in (8, 9):
        caps = [limit(b, h, 2) for h in range(1, b+1)]
        print('Linear g=1 reduced order limits', b, caps)
        assert min(caps) >= (b-3)*N
        for h0 in range(3):
            S, rounds = reduce(b, h0)
            assert max(map(sum, S)) <= 4
            assert max(z+2*e+3*w for z, e, w in S) <= 4
            print('Linear b H0, rounds, full residual', b, h0, rounds, sorted(S.items()))
        for a in SCORES:
            p = cost(b, 800, K, a)
            assert 2*b < p < LIMIT
            print('Linear b agreement price slack', b, a, p, LIMIT-p)
    print('OCTLOW_EXACT_OK')


if __name__ == '__main__':
    check()


def pencil(d, m):
    # Each threshold marks the least export cost of one Sylvester row.
    a = sorted([m+i for i in range(d-1)]+[m-1+i for i in range(d)])
    return sum(max(0, w-i) for i, w in enumerate(a))


def ew_check():
    from math import comb
    from upper import P
    D, B, F, L = 2000, 553, 390, 1525
    n, d, j = data(D, B, F, L)
    for h in (2, 3, 4):
        sub = D-8, B-h, F-3
        a, u, r = data(*sub, L-5)
        sigma = r-data(*sub, L-6)[2]
        assert min(n-a, d-u-8*a, sigma) > 0
        gap = (n-a)*A*L-(d-u-8*a)*K-(j-r)*N
        cap = 5*N+(gap-1)//sigma-384
        print('EW H and limit', h, cap)
        assert cap >= 1426620
    T = 1426621
    q = (0, 1, 1)
    S = {t: d for t, d in start(8, 2, 2).items()
         if t == q or t[0]+2*t[1]+3*t[2] <= 4}
    for i in range(6):
        S[q] = i
        t = dual(forms(8, matrix_orders(S, 6), q, i))
        assert t < T
        print('EW degree, capped sum', i, t)
    S[q] = 6
    v = matrix_orders(S, 6)
    vec = list(zip(*(v[i, *q] for i in range(7))))
    print('EW translated orders', vec)
    for s in (4, 5, 6):
        assert min(i+a for i, a in enumerate(vec[s])) >= s-1
        assert all(x >= 1 for x in vec[s][:s])
    assert vec[1][0] >= 1
    for n in range(1, 7):
        for m in range(n+1):
            assert pencil(n, m) == m*(m-1)
    # No leading-coefficient exceptions needed for full squarefree case.
    assert all(pencil(6, max(s-1, 0)) >= 8*s-28 for s in range(7))
    assert 8*T-28*N > 30*K+55
    # For a repeated factor, avoid the at most five bad leading values.
    for n in (2, 3):
        assert T-4*N+(n*(n-1)-2)*(T-5*N)-5*n*(n-1) > n*(n-1)*K+(2*n-1)*5
    M = N-A
    big = 3*K//2+100
    for i in range(5):
        order = min(vec[6][j]+j-i for j in range(i, 7))
        deg = max((6-j)*K+5+(j-i)*(K+5)+(6-j)*5 for j in range(i, 7))
        assert (big-5)*order > deg
    assert 6*(K+5+M+5) < T
    assert 2*(T-4*N-(K+5+M+5)-5) > 2*K+15
    assert 3*N+2*(K+5+M+5)+big < T
    for x, y in product((0, 1, 17, P-3), repeat=2):
        z = (4*x+2*y)*pow(6, -1, P) % P
        q4 = sum(comb(4, i)*comb(2, 4-i)*(z-x)**(4-i)*(z-y)**(i-2)
                 for i in range(2, 5))
        assert (3*q4+2*(x-y)**2) % P == 0
        for i in range(7):
            assert sum(comb(6, j)*x**(6-j)*comb(j, i)*(y-x)**(j-i)
                       for j in range(i, 7)) % P == comb(6, i)*y**(6-i) % P
    for a in SCORES:
        paid = cost(8, D, K, a)
        assert 16 < paid < LIMIT
        print('EW agreement price slack', a, paid, LIMIT-paid)
    print('OCTLOW_EW_EXACT_OK')


if __name__ == '__main__':
    ew_check()


def e2_check():
    from math import comb
    from upper import expansion
    from collections import defaultdict
    V = {(0, 2, 0): 1, (2, 1, 0): 1, (4, 0, 0): 2}
    S = {q: d for q, d in start(8, 2, 2).items() if q[0]+2*q[1]+3*q[2] <= 4}
    assert S[0, 2, 0] == 6 and S[2, 1, 0] == 4 and S[4, 0, 0] == 3
    assert comb(6, 4) == 15
    for q, d in S.items():
        for j in range(d+1):
            for r in range(6):
                coef = defaultdict(int)
                for v, x, c in expansion(*q, j):
                    coef[r+v, *x] += c
                for a, i, choices in ((0, 0, (1, 4, 9)), (1, 0, (1, 4, 9)),
                                      (0, 1, (5, 24, 63))):
                    lhs = sum(w*coef[4+a+i-l, 4+i+l, 2-l, 0, 0] for l, w in enumerate(choices))
                    rhs = V.get(q, 0)*comb(j, i)*int(r == a and j+sum(q) == 6+i)
                    assert lhs == rhs
    for h in range(2, 5):
        src = 2000, 553, 390
        sub = 1992, 553-h, 388
        n, d, _ = data(*src, 1525)
        a, u, j = data(*sub, 1472)
        step = j-data(*sub, 1471)[2]
        assert min(n-a, d-u-8*a, step) > 0
        global_gap = (n-a)*(1525*A-47*(2*K+4-A))-K*(d-u-8*a)-384*step
        margins = []
        for i in (-1, 0, 1):
            L = 1525-47*i
            r = data(*src, L)[2]-data(*sub, L-5-i)[2]
            margins.append((global_gap-N*r)//step)
        assert min(margins) > 0
        print('Corrected fourth polar H strict lower margins', h, margins)
    for a in SCORES:
        value = 2+cost(8, 2000, K, a)
        assert value < LIMIT
        print('Corrected fourth polar agreement price slack', a, value, LIMIT-value)
    print('OCTLOW_E2_EXACT_OK')


if __name__ == '__main__':
    e2_check()

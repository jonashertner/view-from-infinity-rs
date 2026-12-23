"""Mixed EW flag. J and profile counts for arbitrary D>=H."""
from functools import cache
from flags import N, A, K, P, LIMIT, part, cost


@cache
def data(D, H, C, L):
    assert D >= H >= 0 and C >= 0
    n = deg = raw = 0
    for t in range(H+1):
        a = H-t+1
        for v in range(min(t, C)+1):
            h = min(v, C-v)
            u = h+1
            n += u*(D-t+1)
            deg += u*(D-t+1)*(D+t)//2
            m = min(u, max(0, t-C+h+1))
            for y, step, length in ((L-2*t+2*C-3*v+h, -2, m),
                                    (L-3*v+3*h-4*m, -4, u-m)):
                if length and y > 0:
                    s, tr = part(y, step, length)
                    raw += (a-1)*s+tr
                    if y > D-H+1:
                        raw -= part(y-(D-H)-1, step, length)[1]
    return n, deg, raw


def direct(D, H, C, L):
    # Direct shift matrix modulo p including arbitrary coefficient shifts.
    from math import comb
    pivots = {}
    n = deg = 0
    for a in range(D+1):
        for q in range(min(a, H)+1):
            for j in range(min(a-q, H-q, C//2)+1):
                for e in range(min(a-q-j, H-q-j, C-2*j)+1):
                    n += 1
                    deg += a
                    i = a-q-e-j
                    col = {}
                    for u in range(i+1):
                        for v in range(i-u+1):
                            for r in range(i-u-v+1):
                                m = i-u-v-r
                                o = u+2*v+3*r+4*m
                                if o < L:
                                    c = comb(i, u)*comb(i-u, v)*comb(i-u-v, r)
                                    col[o, q+u, e+v, j+r, m] = (-1)**v*c % P
                    for shift in range(L):
                        row = {(o+shift, *z): c for (o, *z), c in col.items()
                               if o+shift < L}
                        while row:
                            index = min(row)
                            x = row[index]
                            if index not in pivots:
                                inv = pow(x, -1, P)
                                pivots[index] = {z: c*inv % P for z, c in row.items()}
                                break
                            for z, c in pivots[index].items():
                                val = (row.get(z, 0)-c*x) % P
                                if val:
                                    row[z] = val
                                else:
                                    row.pop(z, None)
    return n, deg, len(pivots)


def check():
    tests = 0
    for D in range(5):
        for H in range(D+1):
            for C in range(2*H+1):
                for L in range(-1, 4*D+2, 3):
                    assert data(D, H, C, L) == direct(D, H, C, L), (D, H, C, L)
                    tests += 1
    for case in [(6, 5, 7, 11), (7, 6, 8, 13), (9, 7, 9, 14)]:
        assert data(*case) == direct(*case)
        tests += 1
    print('Mixed flag direct shift matrices', tests)
    L = 610
    n, d, j = data(800, 221, 156, L)
    orders = 2*N+4*K+4+288
    for h in (2, 3):
        box = (794, 221-h, 154)
        a, b, c = data(*box, L)
        slope = c-data(*box, L-1)[2]
        gap = (n-a)*A*L-(d-b-6*a)*K-(j-c)*N
        assert min(n-a, d-b-6*a, slope, gap-orders*slope) > 0
        print('H n d gap slope strict margin', h, n-a, d-b-6*a,
              gap, slope, gap-orders*slope)
    price = cost(6, 800, K, A)
    assert price == 18927032674299291 < LIMIT
    print('Whole-list price and slack', price, LIMIT-price)
    print('MIXED_EXACT_OK')


if __name__ == '__main__':
    check()

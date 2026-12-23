"""Exact symbolic checks for the sharp generic separant powers."""
p = 2130706433
K = 134920
N = 262144
AGREE = (178808, 178779, 178759, 178740, 178469)
# Variables Y,Z,E,W followed by C and its ordinary derivatives
size = 10
empty = (0,) * size


def unit(j):
    v = list(empty)
    v[j] = 1
    return tuple(v)


class Poly(dict):
    def __add__(self, other):
        out = Poly(self)
        if isinstance(other, int):
            other = {empty: other}
        for m, c in other.items():
            out[m] = (out.get(m, 0) + c) % p
            if not out[m]:
                del out[m]
        return out

    __radd__ = __add__

    def __mul__(self, other):
        if isinstance(other, int):
            return Poly({m: v * other % p for m, v in self.items()}) if other % p else Poly()
        out = Poly()
        for m, c in self.items():
            for y, d in other.items():
                t = tuple(i + j for i, j in zip(m, y))
                out[t] = (out.get(t, 0) + c * d) % p
                if not out[t]:
                    del out[t]
        return out

    __rmul__ = __mul__

    def __neg__(self):
        return self * (-1)

    def __sub__(self, other):
        return self + (-other)

    def __pow__(self, n):
        assert n >= 0
        if len(self) == 1:
            (m, c), = self.items()
            return Poly({tuple(n * i for i in m): pow(c, n, p)})
        out = Poly({empty: 1})
        for _ in range(n):
            out = out * self
        return out

    def d(self, j):
        out = Poly()
        for m, c in self.items():
            if m[j]:
                a = list(m)
                a[j] -= 1
                out[tuple(a)] = c * m[j] % p
        return out

    def dx(self):
        assert not self.d(size - 1)
        return sum((x[j + 1] * self.d(j) for j in range(4, size - 1)), Poly())

    def top(self, degree):
        assert max(sum(m[:4]) for m in self) == degree
        out = Poly()
        for m, c in self.items():
            if sum(m[:4]) == degree:
                a = list(m)
                a[0] += a[3]
                a[3] = 0
                out += Poly({tuple(a): c})
        return out

    def ev(self, values):
        out = 0
        for m, c in self.items():
            for a, v in zip(m, values):
                c = c * pow(v, a, p) % p
            out += c
        return out % p


x = [Poly({unit(i): 1}) for i in range(size)]
Y, Z, E, W, C = x[:5]


def T(f):
    return f.dx() + Z * f.d(0) + 2 * E * f.d(1) + 3 * W * f.d(2)


def initial(i, n, q):
    fac = 1
    for j in range(1, i + 1):
        fac = fac * j % p
    return Y**(n*q) * (Y, Z, 2*E)[i % 3] * pow(6, i//3, p) * pow(fac, -1, p)


def check(b, u):
    n = b - 1
    H = ((1+E)*W if u == 1 else W**u + W) - Z
    R = Y**n * (W-Y) + C*H
    assert R.d(1) == -C
    assert R.ev([0]*4 + [7]*6) == 0
    caps = tuple(max(f(*m[:4]) for m in R) for f in
                 (lambda y,z,e,w: y+z+e+w, lambda y,z,e,w: z+2*e+3*w,
                  lambda y,z,e,w: e+2*w, lambda y,z,e,w: w))
    assert caps == (b, (0,5,6,9)[u], (0,3,4,6)[u], u)
    assert H.d(1) == -Y**0
    assert all(sum(m[:4]) <= max(2,u) for m in H)
    for M in AGREE + (N,):
        s = (b-max(2,u))*K//M
        assert s < n and s*M <= (b-max(2,u))*K
        assert max(m[4]*s*M+sum(m[j]*(K-j) for j in range(4)) for m in R) == b*K

    P, J = R.d(3), T(R)
    assert P.ev([0]*4 + [7]*6) == 7
    assert J.top(b) == -Y**n * Z and P.top(n) == Y**n

    def delta(h):
        return P*T(h) - J*h.d(3)

    assert not delta(R)
    if u == 1:
        assert not P.d(3) and delta(P) == P*T(P)
        assert J.d(3).d(3) == 6*C
        assert T(P).d(3) == 3*C
        v = [0,0,-1,0,1,2,3,4,5,6]
    else:
        assert not P.d(2) and J.d(2) == -2*C
        assert P.d(3) == C*u*(u-1)*W**(u-2)
        v = [1,2,1,1,-pow(u+1,-1,p),2,3,4,5,6]
        if J.ev(v) == 0:
            v[2] = 2
        assert P.d(3).ev(v) and delta(P).ev(v) == -J.ev(v)*P.d(3).ev(v) % p
    assert not R.ev(v) and not P.ev(v) and J.ev(v)
    f = -J*pow(4,-1,p)
    q = 1
    for i in range(4, 7):
        assert f.top(1+n*q) == initial(i,n,q)
        if u == 1:
            # On Y=0, Z=0, E=-1 the entire W line is in P=R=0.
            for w in range(6):
                v[3] = w
                assert not P.ev(v) and not R.ev(v)
                if i > 4:
                    assert i*f.ev(v) % p == (-J.ev(v)*prev.d(3).ev(v)
                                               -(q-1)*T(P).ev(v)*prev.ev(v)) % p
            assert any(f.ev(v[:3]+[w]+v[4:]) for w in range(i))
        else:
            assert f.ev(v)
        if i == 6:
            break
        prev = f
        if u == 1:
            f = (delta(f) - q*T(P)*f)*pow(i+1,-1,p)
            q += 1
        else:
            f = (P*delta(f) - q*delta(P)*f)*pow(i+1,-1,p)
            q += 2

    if u == 1:
        V = Y**b + C*Z
        assert R == P*W-V

        def PD(h):
            return P*(h.dx() + Z*h.d(0) + 2*E*h.d(1)) + 3*V*h.d(2)

        v = [0,1,-1,0,1,2,3,4,5,6]
        assert not P.ev(v) and PD(P).ev(v) == 3
        f = V
        for i in range(3, 6):
            q = 2*i-5
            assert f.top(1+n*q) == initial(i,n,q)
            assert f.ev(v)
            if i < 5:
                f = (P*PD(f)-q*PD(P)*f)*pow(i+1,-1,p)


def main():
    for b in range(5,31):
        for u in (1,2,3):
            check(b,u)
    print('78 cap profiles, irreducibility by Z, symbolic recurrence and leading degree OK')
    for i in range(3,K+4):
        assert 0 < i+1 < p and 0 < 3*(2*i-5) < p
        if i >= 4:
            assert 0 < 2*i-7 < p and 0 < i-3 < p
            assert (i-2)+(i-3) == 2*i-5
    for k in range(131272,K+1):
        for d in range(2,29):
            for M in AGREE + (N,):
                s = d*k//M
                assert s*M <= d*k < (s+1)*M and s < d
    assert tuple((30-max(2,u))*K//178808 for u in (1,2,3)) == (21,21,20)
    # X is still an indeterminate. Check the linear forms for the
    # top hit coefficient, independent of the selected site.
    form = Y
    coefficient = 1
    for i in range(K+4):
        if i < 9:
            assert form == (Y,Z,2*E)[i%3]*pow(6,i//3,p)
            form = Z*form.d(0) + 2*E*form.d(1) + 3*Y*form.d(2)
        assert coefficient and i+1 < p
        step = (1,2,3)[i%3]
        coefficient = (-step*coefficient*pow(i+1,-1,p)) % p
    for q in (K-2, 2*K-5, 2*K-3):
        print('Unused digit b30 k134920, sharp power and degree',q,1+29*q)
    print('RAM13_EXACT_OK')


if __name__ == '__main__':
    main()

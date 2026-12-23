"""Exact finite-field test of the Order-4 mod (R, R') syzygy collision pathology!

Tests what happens to rk(R*V_{C1} + R'*V_{C2}) mod t^L when:
  R = (Y - w_x)^s + t^{s + m} * W  (for s = 2, 3 and m = 0, 1, 2, ..., L),
  vs generic R of order s.
Also tests whether R and R' share a HUGE syzygy mod t^L when m > 0, and compares
exact quotient rank rk(B4) - rk(M1 + M2) against the optimistic formula!
"""
from exp2_order4_interpolation import (
    expand_monomial_ord4,
    poly_mul_sparse,
    add_to_basis,
    eval_poly_ord4,
    diff_R,
)
from exp2_order4_fast import nested5_all_L


def nested_monos(box):
    D, B, E, W, U = box
    for h in range(min(B, D) + 1):
        for g in range(min(E, h) + 1):
            for s in range(min(W, g) + 1):
                for u in range(min(U, s) + 1):
                    for y in range(D - h + 1):
                        yield y, h - g, g - s, s - u, u


def test_pathology():
    # Box B4 = (6, 5, 4, 3, 2), L = 9!
    # R has shape sR = (2, 1, 1, 1, 0), R' has shape sRp = (2, 2, 2, 2, 1)
    # Wait: test s = 2 with R = (Y - w)^2 + t^{2+m} * W!
    # Check caps of R: (y,z,e,w,u) in {(2,0,0,0,0), (0,0,0,1,0)} => b=2, H=1, g=1, u=1, U=0!
    # Caps of R': b=2, H=2, g=2, u=2, U=1!
    box = (6, 5, 4, 3, 2)
    sR = (2, 1, 1, 1, 0)
    sRp = (2, 2, 2, 2, 1)
    c1 = tuple(a - b for a, b in zip(box, sR))
    c2 = tuple(a - b for a, b in zip(box, sRp))
    c3 = tuple(a - b - c for a, b, c in zip(box, sR, sRp))
    L = 9

    n0, _, rk0 = nested5_all_L(box, L)
    n1, _, rk1 = nested5_all_L(c1, L)
    n2, _, rk2 = nested5_all_L(c2, L)
    n3, _, rk3 = nested5_all_L(c3, L)
    print(f"Box B4={box}, L={L}: rk(B4)={rk0[L]}")
    print(f"  C1={c1}, C2={c2}, C3={c3}")
    print(f"  Optimistic s=2 (sx=2, s'x=1): rk1={rk1[L-2]}, rk2={rk2[L-1]}, rk3={rk3[L-3]}, opt_sum={rk1[L-2]+rk2[L-1]-rk3[L-3]}")
    print(f"  Compare pure rk(M1) ONLY (ignoring R'): {rk1[L-2]}")
    print(f"  Compare pure rk(M2) ONLY (ignoring R):  {rk2[L-1]}")
    print()

    for label, Rpoly in [
        ("s=0 generic", {(0, 0, 0, 0, 0, 0): 3, (0, 2, 0, 0, 0, 0): 5, (0, 0, 0, 0, 1, 0): 7}),
        ("s=1 generic", {(0, 1, 0, 0, 0, 0): 5, (0, 2, 0, 0, 0, 0): 11, (1, 0, 0, 0, 1, 0): 7}),
        ("s=2 generic (t^2 W)", {(0, 2, 0, 0, 0, 0): 1, (1, 1, 0, 0, 0, 0): 3, (2, 0, 0, 0, 0, 0): 5, (2, 0, 0, 0, 1, 0): 7}),
        ("s=2, m=0: Y^2 + t^2 W", {(0, 2, 0, 0, 0, 0): 1, (2, 0, 0, 0, 1, 0): 7}),
        ("s=2, m=1: Y^2 + t^3 W", {(0, 2, 0, 0, 0, 0): 1, (3, 0, 0, 0, 1, 0): 7}),
        ("s=2, m=2: Y^2 + t^4 W", {(0, 2, 0, 0, 0, 0): 1, (4, 0, 0, 0, 1, 0): 7}),
        ("s=2, m=3: Y^2 + t^5 W", {(0, 2, 0, 0, 0, 0): 1, (5, 0, 0, 0, 1, 0): 7}),
        ("s=2, m=5: Y^2 + t^7 W", {(0, 2, 0, 0, 0, 0): 1, (7, 0, 0, 0, 1, 0): 7}),
        ("s=2, m=inf: Y^2 + t^9 W", {(0, 2, 0, 0, 0, 0): 1, (9, 0, 0, 0, 1, 0): 7}),
    ]:
        Rp = diff_R(Rpoly)
        Re = eval_poly_ord4(Rpoly, L)
        Rpe = eval_poly_ord4(Rp, L)
        sx = min(k[0] for k in Re)
        spx = min(k[0] for k in Rpe)

        piv1 = {}
        for m in nested_monos(c1):
            base = poly_mul_sparse(Re, expand_monomial_ord4(*m, L - sx), L)
            if not base:
                continue
            mt = min(k[0] for k in base)
            for sh in range(L - mt):
                add_to_basis(piv1, {(k[0] + sh, *k[1:]): v for k, v in base.items() if k[0] + sh < L})
        piv2 = {}
        for m in nested_monos(c2):
            base = poly_mul_sparse(Rpe, expand_monomial_ord4(*m, L - spx), L)
            if not base:
                continue
            mt = min(k[0] for k in base)
            for sh in range(L - mt):
                add_to_basis(piv2, {(k[0] + sh, *k[1:]): v for k, v in base.items() if k[0] + sh < L})
        piv12 = {k: dict(v) for k, v in piv1.items()}
        for row in piv2.values():
            add_to_basis(piv12, row)

        opt = rk1[L - sx] + rk2[L - spx] - rk3[max(0, L - sx - spx)]
        actual = len(piv12)
        quot = rk0[L] - actual
        opt_quot = rk0[L] - opt
        print(
            f"  {label:25s}: sx={sx}, s'x={spx} | rk1={len(piv1):3d}, rk2={len(piv2):3d}, "
            f"opt_sum={opt:4d}, ACTUAL={actual:4d}, LOSS={opt-actual:3d} | quot={quot:4d} (opt {opt_quot:4d})"
        )

    # NOW TEST s = 3 with Y^3 + t^{3+m} W on box = (7, 5, 4, 3, 2), L = 10!
    print("\n--- Testing s=3 pathology: R = (Y-w)^3 + t^{3+m} W ---")
    box = (7, 5, 4, 3, 2)
    sR = (3, 1, 1, 1, 0)
    sRp = (3, 2, 2, 2, 1)
    c1 = tuple(a - b for a, b in zip(box, sR))
    c2 = tuple(a - b for a, b in zip(box, sRp))
    c3 = tuple(a - b - c for a, b, c in zip(box, sR, sRp))
    L = 10
    _, _, rk0 = nested5_all_L(box, L)
    _, _, rk1 = nested5_all_L(c1, L)
    _, _, rk2 = nested5_all_L(c2, L)
    _, _, rk3 = nested5_all_L(c3, L)
    print(f"Box B4={box}, L={L}: rk(B4)={rk0[L]}, C1={c1}, C2={c2}, C3={c3}")
    for label, Rpoly in [
        ("s=3, m=0: Y^3 + t^3 W", {(0, 3, 0, 0, 0, 0): 1, (3, 0, 0, 0, 1, 0): 7}),
        ("s=3, m=1: Y^3 + t^4 W", {(0, 3, 0, 0, 0, 0): 1, (4, 0, 0, 0, 1, 0): 7}),
        ("s=3, m=2: Y^3 + t^5 W", {(0, 3, 0, 0, 0, 0): 1, (5, 0, 0, 0, 1, 0): 7}),
        ("s=3, m=4: Y^3 + t^7 W", {(0, 3, 0, 0, 0, 0): 1, (7, 0, 0, 0, 1, 0): 7}),
        ("s=3, m=inf: Y^3 + t^10 W", {(0, 3, 0, 0, 0, 0): 1, (10, 0, 0, 0, 1, 0): 7}),
    ]:
        Rp = diff_R(Rpoly)
        Re = eval_poly_ord4(Rpoly, L)
        Rpe = eval_poly_ord4(Rp, L)
        sx = min(k[0] for k in Re)
        spx = min(k[0] for k in Rpe)
        piv1 = {}
        for m in nested_monos(c1):
            base = poly_mul_sparse(Re, expand_monomial_ord4(*m, L - sx), L)
            if not base:
                continue
            mt = min(k[0] for k in base)
            for sh in range(L - mt):
                add_to_basis(piv1, {(k[0] + sh, *k[1:]): v for k, v in base.items() if k[0] + sh < L})
        piv2 = {}
        for m in nested_monos(c2):
            base = poly_mul_sparse(Rpe, expand_monomial_ord4(*m, L - spx), L)
            if not base:
                continue
            mt = min(k[0] for k in base)
            for sh in range(L - mt):
                add_to_basis(piv2, {(k[0] + sh, *k[1:]): v for k, v in base.items() if k[0] + sh < L})
        piv12 = {k: dict(v) for k, v in piv1.items()}
        for row in piv2.values():
            add_to_basis(piv12, row)
        opt = rk1[L - sx] + rk2[L - spx] - rk3[max(0, L - sx - spx)]
        actual = len(piv12)
        print(
            f"  {label:25s}: sx={sx}, s'x={spx} | rk1={len(piv1):4d}, rk2={len(piv2):4d}, "
            f"opt_sum={opt:4d}, ACTUAL={actual:4d}, LOSS={opt-actual:4d} | quot={rk0[L]-actual:4d} (opt {rk0[L]-opt:4d})"
        )


if __name__ == "__main__":
    test_pathology()

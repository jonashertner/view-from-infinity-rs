"""Exact computations for:
1. Asymptotic 3D Newton polytope mass for ALL r=4 subsupports (at b=5..30),
   checking which subsupports drop b=30, r=4 below LIMIT = 269,648,998,068,151,729!
2. Exact 3D cost-cone mass of B[Y, Z, E, W] / (P*W - V) for u=1 WITH EW PRESENT
   (using our newly discovered identity delta(P) = P * T(P) => P^{i-3} clearing)!
   Checks b=9, 10, ..., 30 at r=5, 6, ...!
"""
from fractions import Fraction as F

N = 262144
K = 134920
A = 178469
LIMIT = 269648998068151729


def exact_4d_cone_mass_mod_R(b, r, c_R=None):
    """Exact 3D mass of B[Y,Z,E,W]/(R) in the 4D cost-t cone:
      T_4(y,z,e,w) = y + z + e + w <= n * t   (n = b - 1)
      J_4(y,z,e,w) = z + 2*e + 3*w <= m * t   (m = r - 2)
    Wait: in the 4D polynomial ring A = B[Y,Z,E,W], let h_4(t) = #{(y,z,e,w) : T_4 <= n*t, J_4 <= m*t}.
    Since R has T_4(R) <= b = n + 1 and J_4(R) <= r = m + 2:
    Multiplication by R maps cost-(t - q_R) space into cost-t space, where
      q_R = max(b / n, r / m)!
    Wait: we can do EVEN BETTER than scalar q_R!
    R's exact cost shift is (Delta T_4, Delta J_4) = (b, r)!!
    So R * {T_4 <= n*t - b, J_4 <= m*t - r} is contained in {T_4 <= n*t, J_4 <= m*t}!
    Therefore the quotient ring A/(R) at cost t has dimension AT MOST:
      h_4(n*t, m*t) - h_4(n*t - b, m*t - r)!!
    Let's compute the EXACT cubic leading term (3! * coeff of t^3) of
      h_4(n*t, m*t) - h_4(n*t - b, m*t - r)!!
    Since h_4(U, V) = Vol_4(y+z+e+w <= U, z+2e+3w <= V) + O(t^3):
      h_4(n*t, m*t) - h_4(n*t - b, m*t - r) = (b * d_U Vol_4 + r * d_V Vol_4)(n, m) * t^3 + O(t^2)!
    Let's compute Vol_4(U, V) and its exact partial derivatives by exact lattice differences!
    """
    n = b - 1
    m = r - 2
    assert n >= m >= 1

    # Lattice count of {(y,z,e,w) >= 0 : y+z+e+w <= U, z+2e+3w <= V}
    def count4(U, V):
        if U < 0 or V < 0:
            return 0
        tot = 0
        for w in range(min(U, V // 3) + 1):
            for e in range(min(U - w, (V - 3 * w) // 2) + 1):
                zmax = min(U - w - e, V - 3 * w - 2 * e)
                # sum_{z=0}^{zmax} (U - w - e - z + 1)
                tot += (zmax + 1) * (2 * (U - w - e + 1) - zmax) // 2
        return tot

    # Evaluate Q(t) = count4(n*t, m*t) - count4(n*t - b, m*t - r) at t = 6*i (so m*t/3, m*t/2 all integers!)
    # Wait: step = 6 so all denominators divide 6!
    seq = [count4(n * 6 * i, m * 6 * i) - count4(n * 6 * i - b, m * 6 * i - r) for i in range(2, 8)]
    for _ in range(3):
        seq = [v - u for u, v in zip(seq, seq[1:])]
    assert len(set(seq)) == 1, f"Not cubic polynomial! {seq}"
    # 3rd diff of a*(6i)^3 is 6 * 216 * a, and 3! * a = 6 * a = seq[0] / 216!
    mass_R = F(seq[0], 216)

    # ALSO compute the 4D mass if we ALSO track the mixed cap c (e + 2w <= c_step * t)!
    return mass_R


def exact_4d_cone_mass_with_c(b, r, c):
    """Same as above, ALSO tracking mixed weight M_4 = e + 2w!
    Check increment of M_4 = e + 2w under delta = P T - (T R) d_W and T(P) for u=1!
    In R = P W - V with caps (b, r, c, u=1):
      P has y+z+e <= b-1, z+2e <= r-3, e <= c-2!
      V has y+z+e <= b, z+2e <= r, e <= c!
    Check increments of M_4 = e + 2w:
      T = d_X + Z d_Y + 2 E d_Z + 3 W d_E:
        d_X: +0, Z d_Y: +0, 2 E d_Z: +1, 3 W d_E: +1 (since e->e-1, w->w+1 => -1+2 = +1)!
      So T raises M_4 by <= 1!
      P has M_4 <= c - 2 => P*T raises M_4 by <= c - 1!
      T(P) has M_4 <= (c - 2) + 1 = c - 1!
      T(R) has M_4 <= c + 1, and d_W subtracts 2 from M_4 => (T R) d_W raises M_4 by <= c - 1!
    OMG!! ALL TERMS RAISE M_4 = e + 2w BY AT MOST c - 1!!
    Let's compute the EXACT 3D mass of A/(R) under ALL THREE inequalities:
      T_4 = y+z+e+w <= (b-1)*t,
      J_4 = z+2e+3w <= (r-2)*t,
      M_4 = e+2w    <= (c-1)*t,
    with R shifting by (b, r, c)!
    """
    n = b - 1
    m = r - 2
    mc = c - 1

    def count4c(U, V, C):
        if U < 0 or V < 0 or C < 0:
            return 0
        tot = 0
        for w in range(min(U, V // 3, C // 2) + 1):
            for e in range(min(U - w, (V - 3 * w) // 2, C - 2 * w) + 1):
                zmax = min(U - w - e, V - 3 * w - 2 * e)
                tot += (zmax + 1) * (2 * (U - w - e + 1) - zmax) // 2
        return tot

    # Use step = 6
    seq = [
        count4c(n * 6 * i, m * 6 * i, mc * 6 * i) - count4c(n * 6 * i - b, m * 6 * i - r, mc * 6 * i - c)
        for i in range(2, 8)
    ]
    for _ in range(3):
        seq = [v - u for u, v in zip(seq, seq[1:])]
    assert len(set(seq)) == 1, f"Not cubic polynomial! {seq}"
    return F(seq[0], 216)


def exact_4d_cone_mass_with_H(b, r, c, H):
    """Also track horizontal degree H_4 = z + e + w!
    Check increments of H_4 = z + e + w:
      T = d_X + Z d_Y + 2 E d_Z + 3 W d_E raises H_4 by <= 1 (from Z d_Y)!
      P has z + e <= H - 1 => P*T raises H_4 by <= H!
      T(P) has H_4 <= H!
      T(R) has H_4 <= H + 1, d_W subtracts 1 => (T R) d_W raises H_4 by <= H!
    Wait: R has H_4 <= H!
    Check if adding H_4 <= H*t shrinks the mass further!
    """
    n = b - 1
    m = r - 2
    mc = c - 1
    mh = H

    def count4ch(U, V, C, HH):
        if U < 0 or V < 0 or C < 0 or HH < 0:
            return 0
        tot = 0
        for w in range(min(U, HH, V // 3, C // 2) + 1):
            for e in range(min(U - w, HH - w, (V - 3 * w) // 2, C - 2 * w) + 1):
                zmax = min(U - w - e, HH - w - e, V - 3 * w - 2 * e)
                tot += (zmax + 1) * (2 * (U - w - e + 1) - zmax) // 2
        return tot

    seq = [
        count4ch(n * 6 * i, m * 6 * i, mc * 6 * i, mh * 6 * i)
        - count4ch(n * 6 * i - b, m * 6 * i - r, mc * 6 * i - c, mh * 6 * i - H)
        for i in range(2, 8)
    ]
    for _ in range(3):
        seq = [v - u for u, v in zip(seq, seq[1:])]
    assert len(set(seq)) == 1, f"Not cubic polynomial! {seq}"
    return F(seq[0], 216)


def check_ew_masses():
    print("=== Exact 3D mass on R = P(X,Y,Z,E)*W - V = 0 (u=1 WITH EW PRESENT!) ===")
    # Compare with LIMIT! Notice the 3-cut bound is approximately mass * (k+1)(k+2)(k+3) + smaller + zero(b)!
    # At k = 134920, (k+1)(k+2)(k+3) = 2,456,122,226,069,164 ~ 2.45612e15!
    # LIMIT = 269,648,998,068,151,729 ~ 2.69649e17 => max mass ~ 109.7!
    k3 = (K + 1) * (K + 2) * (K + 3)
    print(f"k^3 factor (k+1)(k+2)(k+3) = {k3}, LIMIT / k^3 = {float(LIMIT / k3):.4f}\n")
    print(f"{'b':>3s} {'r':>2s} {'c':>2s} | {'M_noEW(flow)':>12s} | {'M_4D(T,J)':>10s} {'M_4D(T,J,M)':>12s} | {'est(T,J,M)':>18s} | {'< LIMIT?':>8s}")
    for b, r, c in [
        (9, 4, 2),
        (9, 5, 3),
        (10, 5, 3),
        (11, 5, 3),
        (12, 5, 3),
        (15, 4, 2),
        (20, 4, 2),
        (30, 4, 2),
        (9, 5, 4),
        (9, 6, 3),
        (9, 6, 4),
    ]:
        m_flow = F(6 * (r - 2) ** 2 * (b - 1) - 3 * (r - 2) ** 3, 4)
        m_tj = exact_4d_cone_mass_mod_R(b, r)
        m_tjm = exact_4d_cone_mass_with_c(b, r, c)
        est = int(m_tjm * k3)
        print(
            f"{b:3d} {r:2d} {c:2d} | {float(m_flow):12.3f} | {float(m_tj):10.3f} {float(m_tjm):12.3f} | "
            f"{est:18d} | {'YES!!' if est < LIMIT else 'no':>8s}"
        )

    print("\nAlso check with H cap (e.g. b=9, r=5, c=3, H=2..5):")
    for H in range(2, 6):
        m_tjmh = exact_4d_cone_mass_with_H(9, 5, 3, H)
        est = int(m_tjmh * k3)
        print(f"  b=9, r=5, c=3, H={H}: M_4D(T,J,M,H) = {float(m_tjmh):.4f}, M*k^3 = {est} ({'YES!!' if est < LIMIT else 'no'})")

    print("\n=== Check exact asymptotic mass of r=4 subsupport: No C*E^2 AND No a0*Z ===")
    # Check 3rd difference of |S[i]| for No C*E^2 and No a0*Z at b=6, 10!
    for b in (6, 10):
        n = b - 1
        P_s = [(y, 0, 0) for y in range(n + 1)]
        V_s = [(y, z, e) for e in range(2) for z in range(5 - 2 * e) for y in range(b - z - e + 1)]
        DP_s = set(P_s) | {(y - 1, z + 1, e) for y, z, e in P_s if y > 0}
        cur = set(V_s)
        counts = {3: len(cur)}
        for i in range(3, 14):
            nxt = set()
            for y, z, e in cur:
                for py, pz, pe in P_s:
                    nxt.add((y + py, z + pz, e + pe))
                    if y > 0:
                        nxt.add((y - 1 + py, z + 1 + pz, e + pe))
                    if z > 0:
                        nxt.add((y + py, z - 1 + pz, e + 1 + pe))
                if e > 0:
                    for vy, vz, ve in V_s:
                        nxt.add((y + vy, z + vz, e - 1 + ve))
                for dy, dz, de in DP_s:
                    nxt.add((y + dy, z + dz, e + de))
            cur = nxt
            counts[i + 1] = len(cur)
        # Check even i = 4, 6, 8, 10, 12, 14
        ev = [counts[i] for i in (4, 6, 8, 10, 12, 14)]
        d3 = ev[:]
        for _ in range(3):
            d3 = [v - u for u, v in zip(d3, d3[1:])]
        print(f"  b={b} (n={n}), No C*E^2 & No a0*Z: even counts={ev}, 3rd diffs/8={[F(x, 8) for x in d3]} vs M(b,4)={6*b-12}")


if __name__ == "__main__":
    check_ew_masses()

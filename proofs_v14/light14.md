# Closing the case C3 zero and D1 nonzero

Under the assumptions of polar14.md suppose c=0 and d is nonzero.
This case is paid at every height and every listed agreement by the
maximum of the previous reductions and the tune14 price. The largest
new sufficient order cap is **1877455**, which leaves 908 units at
the worst endpoint. No factor assumption on F is needed.

## Rational root forced by the quadratic equations

Use the two alternatives R1=0 and R2=0 at the end of polar14.md.
In each use the corresponding identity at all Y powers in the
physical equations. This yields additional quadratic relations

    both         d C = D (C1+3D)
    R1 zero      9 d B1 = 2 C1^2 - 18 D^2
    R2 zero      d B1 = -4 C1 D - 18 D^2
    R2 zero      F7(C1+6D) + F8(4B1+8C) = 0.

Indeed in the first row the difference has order at least 012223456
at capped orders zero through eight. The second and third differences
have row 002223456. The last has row 001111234. These are the
coefficientwise bounds in all translated Y powers verified by
products in light14.py, using the multiplication and linear
elimination of polar14.md. Thus a nonzero coefficient in the first
three would force sum s at most 2N+10K+10, and in the last at most
4N+6K+10. Both are within the cutoff.

In the first alternative let u be the root of C1+3D, whose slope
is -3d since C2=-3d. In the second let u be the root of D, whose
slope is d. In either case the new equations give C(u)=B1(u)=0.
The weight-six equation in polar14.md reduces to

    18 d H - 21 F7 (3B2+2C1) + 84 F8 (3B1+4C) = 0,
    H = F6 + G5.

At u the first alternative gives 3B2+2C1=-2(C1+3D)=0.
In the second, R2=0 gives 3B2+2C1=-4C1 at u, and the last
quadratic relation gives F7(u)C1(u)=0. Thus H(u)=0 in both cases.
This uses only divisions by nonzero constants in characteristic
2130706433 or by d in the rational function field.

## Finite translated tests

H has leading coefficient 28 F8, weight at most 2k+5 and
derivative 7 F7. Write u=M/L in lowest terms. Factoring out
LY-M from H as in v13 sq13.md gives deg L at most 5 and deg M
at most k+5. Skip at most five poles, adding 40 to the bound on
the capped sum. Split by whether F7(u) is zero, the double-root
case, or nonzero.

Apply the translated row argument of v13 sq13.md. For clarity,
put f=u+lambda g with unit constant lambda, taking lambda one at
a match and u(x) minus the word at a mismatch. At this site
the displacement of g from the translated received value to
zero is respectively 0 or 1. This invertible affine change on
Taylor slots through the free fourth coordinate preserves order.
The support S is closed under reducing horizontal powers and
Y degree. In derivative charge five no term from a higher charge
can contribute. A polar of grade j, its horizontal degree plus
its Y differentiation index, transforms as lambda to power j
times the original polar at the translated Y. All terms in
each linear identity have equal grade. Consequently all earlier
global linear equations remain valid, and one may impose at
displacement m in {0,1} the additional evaluations at u.
Every term of polar index i thus contributes to the column with
translated exponent l at least i with multiplier
binom(l,i) times m to power l-i, at each order below s.

Start each chain with the chosen linear factor, H, B1 and C
vanishing at u, adding F7 when the root is double. Each record
in CHAINS has a trial polar and a tuple of nonnegative integers
(b,a,multipliers). If the trial is nonzero at u use the following
charges and bounds, in order.

* Order of d, at most 4K+5 in total.
* Match indicator, at most K+5+N-A using any member different
  from u and its hits by substituting into LY-M.
* Order of F8, at most five in total.
* In the simple case only, order of F7(u), at most K+10 after
  clearing L.
* Order at u of the trial of grade j, at most
  (10-j)(K+5)+5 after clearing L to power 10-j.

Every order uses a lower bound from the first unreduced coefficient,
or s if none survives. For both displacements and all nine capped
orders run_chain checks b times s at most a plus the dot product
of the multipliers and local charges. Hence the capped sum is at
most 40 plus the floor of a times N plus the corresponding dot
product of total bounds, all inside the floor divided by b.
Each such bound forces the trial to vanish at u, so it is added
to the next step. The final record has zero multiplier on the trial
and needs no nonvanishing assumption. It gives a contradiction
directly. The largest bounds including the 40 are

| Alternative | Simple | Double |
|---|---|---|
| R1 zero | 1873558 | 1877455 |
| R2 zero | 1858176 | 1864175 |

All comparisons are at the same original list. No sum over
alternatives is necessary, including when both identities hold.

# Variable lengths for the repeated linear group

Use lin13.md with EW coefficient F of Y degree D. In group13.md suppose

    F = C(X) (aY-b)^r J(X,Y),   r=D-j,   j=deg_Y J.

The primitive groups are coprime, r is at least two and J squarefree.
For j=0 take J=1. Let e,f be the excesses of the linear group and J,
so deg C + re + f is at most (8-D)k+5. As in v12 pure.md let m be
one at sites satisfying a times the word equals b and zero elsewhere.
After one possible deletion each candidate has at most k+e aligned
hits by substitution. Use length L-gm, giving total hit length
at least LA-g(k+e).

At capped order s use the group13 row v in align13.vals. Writing c
for the content order truncated at s gives c at least the last entry
of v. For J at the word use

    u_i = max(0, v_(rm+i)-c),    0 <= i <= j.

When m=0 divide by a local unit. When m=1 primitivity makes a a unit.
Divide in descending powers of the translated variable. Each higher
coefficient used at distance l has at least l extra orders from powers
of the translated root, and the verifier checks adjacent drops of at
most one. Some u_i must be zero. Use three charges d,t,h.

* d is the Sylvester minimum for J and its derivative in group13.md.
* When the mean root of J differs from b/a, t is m times u_(j-1).
  The nonzero polynomial a times the penultimate coefficient plus
  j b times the leading coefficient has at least this order by
  translation. When the means coincide, set the multiplier of t
  to zero and exclude m=0 with positive u_(j-1). In that case
  the leading coefficient is a unit by primitivity and the mean
  equality forces alignment.
* h is m times the minimum of i+u_i. This bounds the order of
  the resultant with the linear group from below by evaluation.

For positive j the global bounds are j(j-1)k+(2j-1)f, k+e+f and
jk+je+f respectively whenever used. For j=0 omit all three.

Use rank13.md with caps 2400 and 1032, derivative weight five.
Write n,d0 for the count and adjusted degree differences. Let
cost(L,s) be the lower rank difference plus extra_s and fee the
larger of the two cap fees 12 full + 480 sigma at the two lengths.
Each certificate in AD lists L,g,l,q,B,x,y,z indexed by D,j and
equality of means. Enumeration checks every admissible state for

    l cost(L-gm,s) <= q+B c+x d+y t+z h,
    Br >= lng+y+jz,      B >= (2j-1)x+y+z.

Hence a strict positive value of

    l(n(LA-gk)-d0 k-fee)-Nq-B((8-D)k+5)-k(xj(j-1)+y+zj)

suffices, paying for e and f including the length debit. The wide
price covers the possible linear root. The signed numerator can
be negative. The schedule uses the test through the last height
with positive numerator in every applicable mean case and takes
the better of that height and the independent grouped test with
sensitiv.md. Each numerator decreases with k.

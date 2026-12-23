# Necessary equations in all three remaining degree-seven patterns

This gives a common test on all three open patterns of degree seven
in Y. Use the linear W decic notation of split15.md, including U,H,
and the earlier reduction P8. Suppose F has Y degree seven and the
list exceeds the linear price of README.md. Put Q4=F2+B1+G1+C.

* If G6 is nonzero then G6=-F7, B5=C4=0, B4=2D2 and C3=-3D2.
  The squarefree case already excludes this alternative by the last
  test of v13 gcd13.md.
* If G6 is zero then D2=0, H has slope 7F7, and U vanishes at
  the unique rational root u of H. U may be identically zero.
  If U is nonzero then **Q4(u)=0** through the full height range
  at 70.65, 70.68, 70.70 and 70.72, and through 3795 at 71.00.

These equations narrow the open support. They do not extend the
unconditional endpoints in patterns.csv.

## Linear probes

Use s capped at ten minus the top horizontal degree. For top
degree zero or one use residual(1), which includes residual(0),
and check every order up through ten. For top degree two both G6
and D2 already vanish. The verifier uses nonic.pivots and
gcd13.polar to reduce Hasse probes over the prime field against
the physical rows and each preceding identity. The entry for
coefficient i in the probe of index j on centered Y exponent l is
zero unless l=i+j, when it is binom(l,j). Taking the first power
of the local parameter not proved zero, capped at s, gives a lower
bound on the order. All indices are at most ten.

For G6 nonzero take the rows below in order. In each row the
last polynomial, if nonzero, yields the displayed inequality at
every site. Here v denotes order at x. Each row after the first
assumes vanishing of the preceding trials.

    s <= 6 + v(G6) + v(F7+G6)
    s <= 5 + 2v(G6) + v(B5)
    s <= 5 + v(F7) + v(2D2-B4)
    s <= 5 + v(F7) + v(3D2+C3)

Once B5 vanishes P8 also kills C4, making both B4 and C3 independent
of Y. The X-degree bounds on the four trials are k+5, 2k+5, 3k+5
and 3k+5 by true weight. Both F7 and G6 cost at most k+5 each.
Thus the four tests respectively bound the order sum by 1842714,
1850415, 1850410, 1850410, all below the minimum tune14 bound.
The trials therefore vanish on an oversized list.

If G6 vanishes, the test s<=5+v(F7)+v(D2) likewise forces D2=0.
Use the componentwise maximum of the two remaining supports with
F of degree seven and G,D of degrees at most five and one. This
enlargement is harmless and is closed under lowering horizontal
powers. Now H and U are affine with weights at most 2k+5 and
3k+5. The slope of H is 7F7, nonzero. The determinant of their
constant and linear coefficients is unchanged by translation
to the received value. Its valuation is at least the minimum of
the two product costs. The program checks this minimum is at least
s-5. A nonzero determinant would give an order sum at most
5N+4K+10=1850410. This proves the common-root assertion.

## A smaller denominator for the next trial

Assume G6=0 and U nonzero. Write u=M/L in lowest terms and set
e=max(deg L,deg M-k). The primitive line LY-M divides both H and U.
The scalar quotients h and a have X degrees at most k+5-e and
2k+5-e. H has leading coefficient 7F7 and Q4 has leading
coefficient 21F7. Therefore

    T = Q4 - 3 Y^4 H

has degree at most four in Y and weight at most 6k+5. In particular
L^4 Q4(u)=L^4 T(u) is a polynomial of degree at most 6k+5+4e.
Denote its order by z. Assume this polynomial is nonzero.

A match means M(x)=L(x)w_x. Then L is a unit and we use the
translated series f=u+g of split15.md, with no scaling. The
probe system imposes H(u)=U(u)=0, and z is measured by Q4 at
the translated center. The two quotients are measured by the
linear coefficients of H,U. At a mismatch the primitive line
has unit constant coefficient at the word, even at poles of u.
Measure the quotients by the two constant coefficients. In the
centered variable y=Y-w_x, replace T locally by Q4-3 y^4 H.
It still has degree at most four and the same value at u.
The minimum order over these five centered coefficients bounds
z from below since L^4 clears the entire substitution. No
rational-center identity is imposed locally at mismatches.

The exact table in translated checks for both states and all
s from zero through ten that

    4s <= 22 + 3v(h) + 2v(a) + z.

Consequently four times the order sum is at most
22N+13k+30-e. Dropping the nonpositive term and dividing down
gives at most 1880289 at K. Comparison with tune14.cutoff at
every height gives the claimed endpoints for Q4(u)=0. The
largest degree bound here is below the characteristic. As
elsewhere, every contradiction uses the full-list linear
price and involves no additional exceptional-member charge.

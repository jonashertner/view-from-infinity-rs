# Forced common factors in the derivative-weight-five layer

Assume the support and notation of lin13.md and group13.md, including
the larger rank13 price. Suppose \(F=[EW]R\) is nonzero, of degree d in Y.
Use brackets for Hasse derivatives in Y and define
\[
 Q_3=F^{[1]}+B+G,\qquad
 Q_4=F^{[2]}+B^{[1]}+G^{[1]}+C.
\]
The following are consequences of exceeding the full-list price.

* For d=5, F shares a positive-degree Y factor with each of \(Q_3,Q_4\).
  The two common factors need not be the same.
* For d=6, F shares such a factor with \(Q_4\).
* In both cases the primitive part of F is reducible over the rational
  function field.
* For d=7 or 8, through the heights shown below, F shares such a factor
  with \(Q_3\) and its primitive part is reducible.

Here a zero polar shares every factor. Reducibility includes repeated
factors, and is stronger information than just sorting by degree. In
particular the single-group squarefree pattern does not by itself imply
irreducibility.

| d | 178808 | 178779 | 178759 | 178740 | 178469 |
|---:|---:|---:|---:|---:|---:|
|5|3849|3849|3849|3849|3849|
|6|3849|3849|3849|3849|3849|
|7|3774|3739|3715|3692|3367|
|8|3507|3472|3448|3425|3098|

## Cross-resultant test

For a trial polar T with common horizontal degree plus Hasse index l
and derivative weight five, let e be its exact Y degree if nonzero.
The physical shift row test in lin13.md, including all identities proved
earlier in the current chain, gives order lower bounds for each centered
coefficient of F and T. The actual upper bound on e used by the verifier
comes from reducing ordinary coefficient probes by the uncentered
identities. Test every e from zero through that bound. For each such e
form the Y resultant of F and T. Its degree in X is at most
\[
 M=(8e+(10-l)d-de)k+5(d+e)
\]
by the Sylvester index sum in group13.md. In degree e=0 the resultant
is the d-th power of T. The function quadratic.cross applied to the
two translated order vectors, truncating the second after index e,
gives a lower bound \(u_s\) for its order at every site of capped order s.
Translation by each received value preserves this same global resultant.

If the resultant is nonzero, then for any i,j with
\(0\le i<j\) and \(u_i<u_j\), summing over sites yields
\[
 \sum s\le
 \left\lfloor\frac{(j-i)M+
 N\max_s\big((u_j-u_i)s-(j-i)u_s\big)}
 {u_j-u_i}\right\rfloor .
\]
Minimize over these pairs and maximize over e. When this bound meets
the wide rank13 cutoff for the same k and A, the resultant must vanish.
Hence T shares a factor of F, and if F is irreducible in Y and the
degree bound on T is strictly below d, then T must vanish identically.

## Verified chains

First, for d=5 or 6 and top faces zero or one, the degree-six coefficient
of G has height at most \(K+5\). If nonzero, the physical row test
with multiplier two gives capped sum at most 1842714. Thus
\(\deg_Y G\le5\), already true at top face two.
For d=5 the first polar below is independent of Y and must therefore
be zero even without irreducibility. After this step the verifier
also checks the cross-resultant with \(Q_3\) directly, independently
of \(Q_4\). Together with the \(Q_4\) test this proves both factor claims.
For d=6,7,8 the first test directly gives the stated factor claim.

Now assume irreducibility of F in Y. The following rows give successive
polars which must vanish. Each step includes earlier identities and P8.
An already zero polar needs no test. The chain ends as soon as the
ordinary coefficient of degree d in F belongs to the span of the
proved identities, a contradiction.

~~~
5   G[5]-C[4]
    Q4
    Q3
    F[3]+D
    F[4]

6   Q4
    5F[6]-2C[4]
    10F[5]-4G[4]-3C[3]
    D[2]
    2F[4]-G[3]-C[2]
    Q3

7   Q3
    F[7]

8   Q3
~~~

At k=134920 the largest capped sums in these four chains are
1861951, 1868366, 1892400, 1903251 respectively. The first two
are below 1872772. For the last two, recompute M at the actual k
and the wide cutoff at that k and A. The same monotonicity argument
as in group13.md yields the displayed heights. These are additional
sufficient tests on the original equation, with the same whole-list
price. The proof does not substitute a factor of F for the original
irreducible equation R.

## A stronger squarefree test in degree seven

Assume d=7 and F is squarefree over the rational function field.
If the top face is zero or one, let M be the degree-six coefficient of G.
If M is nonzero, its degree is at most \(K+5\). Let i be the minimum
order of this polar given by the physical row test, and u the Sylvester
assignment lower bound on the order of the resultant of F and its
Y derivative. The latter resultant is nonzero by squarefreeness.
The verifier checks \(10s\le39+7i+u\) at every capped order.
Thus the sum of the capped orders is at most
\[
 \left\lfloor(39N+7(K+5)+55K+65)/10\right\rfloor=1858875.
\]
This excludes nonzero M. At top face two the same coefficient is
already absent. Therefore \(\deg_Y Q_3=6\) exactly, since its leading
coefficient is seven times that of F and the characteristic exceeds
seven. Retest the cross-resultant with e=6 alone. The sufficient
upper bound if the resultant is nonzero is 1883976 at k=134920.
Using the box choices from sensitiv.md and the same k sensitivity
as before, the resultant must vanish through heights **3849, 3849,
3849, 3849, 3572** in the table's agreement order. Thus through
those heights F must share a positive-degree factor with this nonzero
polynomial of smaller degree. In particular an irreducible F is
excluded.

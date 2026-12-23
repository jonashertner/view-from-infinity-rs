# Height sensitivity for decics

Keep the actual degree bound \(k=131071+h\) and agreement A in
the rank13.md comparison. This requires the true-weight bound \(10k\)
at this k. Use the exact derivative weight R equal to 5 or 6. The
function `sensitiv.cutoff(R,k,A)` takes the largest sufficient limit on
the capped physical order sum from the following 122 choices.

* \((D,T)=(2400,1032)\) or \((2440,990)\).
* Every integer \(1790\le L\le1850\).

For each choice form
\[
 c_s=J(L)-J'(L-s)+\mathrm{extra}_s,\quad
 m=c_8-c_7,\quad q=\max_{0\le s\le10}(c_s-ms).
\]
The secant merely chooses a positive slope. The maximum checks
the resulting majorant at every capped order. With the same n,d
and fee E as rank13.md this gives
\[
 \left\lfloor(nAL-kd-Nq-E-1)/m\right\rfloor .
\]
At any fixed k and A, choose one maximizing comparison for the
whole list. The two costs at the upper degree and lower agreement
endpoints, including the same spare 18, are 170036288967598322 and
169937717208402929. These also suffice at smaller k and larger A.

The table gives the final h certified by this menu for each indicated
upper bound. The EW row uses the maximum over the group13.py
certificates evaluated at the actual k and A, assuming a nonzero EW
coefficient under the support and degree reductions there. Constant
rows are implications conditional only on the specified order-sum
bound and the hypotheses of the rank comparison. In particular the
table alone does not imply those order sums. For all rows the test
succeeds from h=201 through the displayed height. Each sufficient
limit is nonincreasing in h because the adjusted d is positive, and
the tested right hand sides are nondecreasing by their formulas.
The verifier tests both endpoints of the transition and prints the
chosen D,T,L at the last passing height.

|R| order sum at most |178808|178779|178759|178740|178469|
|---:|:---|---:|---:|---:|---:|---:|
|5|EW maximum|1194|1156|1131|1106|758|
|5|1961421|1702|1660|1630|1602|1204|
|5|1947928|2093|2050|2020|1992|1593|
|5|1914018|3096|3053|3023|2994|2590|
|5|1883550|3849|3849|3849|3849|3519|

For example at \(A=178779, h=3053\) the weight-five comparison with
D=2400, T=1032 and L=1822 gives exactly 1914018. The unit subtracted
before flooring accounts for the strict dimension inequality.

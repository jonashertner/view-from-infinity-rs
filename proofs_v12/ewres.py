"""Grouped resultant certificates for linear W with an EW term."""
from itertools import combinations, product
from flags import A,K,N,P
from quadratic import patterns, deriv, cross
from linear import F,G,B,C,D,dual,pivots,table,reduce_row
from lowtop import rows
from rank12 import CUTOFF, STRONG
from rankplus import LIMITPLUS

CEIL = {
 (0,0,0):9, (0,0,1):7, (0,1,0):7, F:6, (0,2,0):6,
 (1,0,0):7, (1,0,1):6, (1,1,0):6, B:4, (2,0,0):6,
 G:5, (2,1,0):5, (3,0,0):5, C:3, (4,0,0):3, D:1
}
BASE = ((B,4,1),(C,3,2))
ADDED = [
 ((F,5,1),(G,4,1),(C,3,-1)),
 ((B,3,3),(C,2,8)),
 ((B,2,1),(C,1,4),(D,0,10))
]
SMALL6 = {
    ((1, 1), (1, 2), (1, 3)): (2, 6, 3, 0, 0, 0, 0, 2, 4, 0) , # 1393579
    ((1, 1), (1, 5)): (2, 2, 3, 0, 8, 2, 0) , # 1473831
    ((2, 1), (2, 2)): (2, 7, 3, 1, 2, 0, 0) , # 1524651
    ((2, 1), (1, 4)): (2, 2, 3, 1, 9, 0, 0) , # 1583129
    ((3, 1), (1, 3)): (2, 6, 3, 0, 4, 1, 0) , # 1628389
    ((4, 1), (1, 2)): (2, 8, 3, 0, 1, 1, 0) , # 1630101
    ((6, 1),): (15, 47, 22, 2, 0) , # 1558954
    ((1, 2), (1, 4)): (2, 4, 3, 0, 4, 4, 0) , # 1433705
    ((3, 2),): (3, 12, 6, 1, 0) , # 1588266
    ((2, 3),): (2, 6, 3, 3, 0) , # 1393579
    ((1, 6),): (2, 0, 3, 12, 0) , # 1513957
}
SMALL5 = {
    ((1, 1), (2, 2)): (2, 4, 3, 2, 2, 0, 0) , # 1417490
    ((1, 1), (1, 4)): (2, 2, 3, 0, 6, 2, 0) , # 1457616
    ((2, 1), (1, 3)): (2, 2, 3, 1, 7, 0, 0) , # 1566914
    ((3, 1), (1, 2)): (2, 6, 3, 0, 0, 2, 0) , # 1595959
    ((5, 1),): (19, 53, 27, 3, 0) , # 1540770
    ((1, 2), (1, 3)): (2, 4, 3, 0, 2, 4, 0) , # 1417490
    ((1, 5),): (2, 0, 3, 10, 0) , # 1497742
}
HIGH6 = {
    ((1, 1), (1, 2), (1, 3)): (1, 3, 2, 0, 0, 0, 0, 1, 2, 0) , # 1461042
    ((1, 1), (1, 5)): (1, 1, 2, 0, 4, 1, 0) , # 1541294
    ((2, 1), (2, 2)): (1, 4, 2, 0, 1, 0, 0) , # 1588266
    ((2, 1), (1, 4)): (1, 2, 2, 0, 3, 0, 1) , # 1584848
    ((3, 1), (1, 3)): (1, 3, 2, 0, 2, 0, 1) , # 1628397
    ((4, 1), (1, 2)): (2, 8, 3, 0, 0, 1, 2) , # 1655728
    ((6, 1),): (8, 27, 16, 1, 0) , # 1660536
    ((1, 2), (1, 4)): (1, 2, 2, 0, 2, 2, 0) , # 1501168
    ((3, 2),): (3, 12, 4, 1, 2) , # 1588266
    ((2, 3),): (2, 6, 4, 3, 0) , # 1461042
    ((1, 6),): (2, 0, 3, 10, 3) , # 1497750
}
STANDARD6 = {
    ((1, 1), (1, 2), (1, 3)): (1, 3, 2, 0, 0, 0, 0, 1, 2, 0) , # 1461042
    ((1, 1), (1, 5)): (2, 3, 3, 0, 8, 1, 0) , # 1537443
    ((2, 1), (2, 2)): (4, 14, 7, 2, 4, 0, 0) , # 1558382
    ((2, 1), (1, 4)): (2, 3, 3, 1, 8, 0, 0) , # 1604903
    ((3, 1), (1, 3)): (7, 15, 11, 2, 21, 0, 0) , # 1660838
    ((4, 1), (1, 2)): (39, 142, 73, 2, 0, 26, 0) , # 1649839
    ((6, 1),): (8, 27, 16, 1, 0) , # 1660536
    ((1, 2), (1, 4)): (1, 2, 2, 0, 2, 2, 0) , # 1501168
    ((3, 2),): (3, 12, 6, 1, 0) , # 1588266
    ((2, 3),): (2, 6, 4, 3, 0) , # 1461042
    ((1, 6),): (2, 0, 3, 12, 0) , # 1513957
}
HIGH5 = {
    ((1, 1), (2, 2)): (1, 2, 2, 1, 1, 0, 0) , # 1552413
    ((1, 1), (1, 4)): (1, 1, 1, 0, 3, 0, 1) , # 1592539
    ((2, 1), (1, 3)): (1, 2, 1, 0, 2, 0, 1) , # 1636088
    ((3, 1), (1, 2)): (12, 30, 13, 1, 0, 8, 11) , # 1656026
    ((5, 1),): (8, 20, 9, 1, 7) , # 1650405
    ((1, 2), (1, 3)): (1, 2, 2, 0, 1, 2, 0) , # 1552413
    ((1, 5),): (1, 0, 1, 4, 1) , # 1548990
}
STANDARD5 = {
    ((1, 1), (2, 2)): (5, 15, 8, 0, 3, 2, 1) , # 1541993
    ((1, 1), (1, 4)): (2, 4, 2, 0, 5, 1, 1) , # 1543003
    ((2, 1), (1, 3)): (6, 14, 6, 2, 14, 0, 3) , # 1616438
    ((3, 1), (1, 2)): (26, 92, 26, 2, 0, 16, 13) , # 1643707
    ((5, 1),): (18, 64, 18, 2, 9) , # 1636657
    ((1, 2), (1, 3)): (2, 6, 2, 0, 2, 2, 1) , # 1544714
    ((1, 5),): (2, 2, 2, 8, 1) , # 1541291
}
EXTRA5 = {
    ((1, 1), (2, 2)): (6, 17, 11, 0, 4, 3, 0) , # 1552270
    ((1, 1), (1, 4)): (2, 3, 3, 0, 6, 2, 0) , # 1588688
    ((2, 1), (1, 3)): (1, 2, 1, 0, 2, 0, 1) , # 1636088
    ((3, 1), (1, 2)): (27, 75, 26, 2, 0, 16, 25) , # 1662633
    ((5, 1),): (17, 45, 18, 2, 15) , # 1654233
    ((1, 2), (1, 3)): (1, 2, 2, 0, 1, 2, 0) , # 1552413
    ((1, 5),): (2, 0, 3, 9, 1) , # 1590827
}
EXTRA2 = {
    ((1, 1), (2, 2)): (5, 14, 8, 0, 3, 2, 1) , # 1543532
    ((1, 1), (1, 4)): (2, 3, 2, 0, 5, 1, 1) , # 1546851
    ((2, 1), (1, 3)): (6, 11, 6, 2, 14, 0, 3) , # 1620286
    ((3, 1), (1, 2)): (26, 79, 26, 2, 0, 16, 13) , # 1647555
    ((5, 1),): (18, 55, 18, 2, 9) , # 1640505
    ((1, 2), (1, 3)): (2, 5, 2, 0, 2, 2, 1) , # 1548562
    ((1, 5),): (2, 1, 2, 8, 1) , # 1545139
}


def check_pattern(pat,cert,values,height,extra):
    d = sum(n*r for n,r in pat)
    l,alpha,beta,*costs,g = cert[pat]
    assert l > 0 and min(cert[pat]) >= 0
    pairs = list(combinations(range(len(pat)),2))
    assert len(costs) == len(pat)+len(pairs)
    ans = alpha*N+beta*((7-d)*K+5)+g*height
    inc = []
    for i,(n,r) in enumerate(pat):
        ans += costs[i]*(K+N-A if n==1 else n*(n-1)*K)
        inc.append(costs[i]*(2*n-1))
    for (i,j),cost in zip(pairs,costs[len(pat):]):
        n,m = pat[i][0],pat[j][0]
        ans += cost*n*m*K
        inc[i] += cost*m
        inc[j] += cost*n
    assert all(v<=beta*r for v,(n,r) in zip(inc,pat))
    choices = [[(a,b) for b in range(n+1) for a in range(int(b>0),b+1)]
               for n,r in pat]
    checked = 0
    for s,vec in enumerate(values):
        v = vec
        assert all(x>=y for x,y in zip(v,v[1:]))
        mult = min(j+x for j,x in enumerate(v))
        for c in range(min(v),s+1):
            for ab in product(*choices):
                if c+sum(a*r for (a,b),(n,r) in zip(ab,pat)) < mult:
                    continue
                if sum(b*r for (a,b),(n,r) in zip(ab,pat)) < sum(x>c for x in v):
                    continue
                rows_i = [tuple(max(a-j,int(j<b)) for j in range(n+1))
                          for (a,b),(n,r) in zip(ab,pat)]
                if pat == ((d,1),):
                    rows_i = [tuple(max(x-c,0) for x in v)]
                orders = [a if n==1 else deriv(row)
                          for (a,b),(n,r),row in zip(ab,pat,rows_i)]
                orders.extend(cross(rows_i[i],rows_i[j]) for i,j in pairs)
                assert l*s <= alpha+beta*c+g*extra[s]+sum(x*y for x,y in zip(orders,costs)), (pat,s,c,ab)
                checked += 1
    assert checked

    return ans//l


def run(h,sup,prev,cert,limit,pol=None,partial=False):
    d = sup[F]
    pv = pivots(sup,9-h,prev)
    values = [tuple(next(i for i in range(s+1) if i==s or reduce_row({(i,j,*F):1},p))
                    for j in range(d+1)) for s,p in enumerate(pv)]
    height,extra = 0,[0]*len(values)
    if pol:
        height,terms = table(sup,pv,9,pol)
        extra = [m for m,x in terms]
    assert set(cert)==set(patterns(d))
    caps = {pat:check_pattern(pat,cert,values,height,extra) for pat in cert}
    rem = {p for p,n in caps.items() if n>limit}
    print('EW h d H polar max remainder', h,d,max(map(sum,sup)),pol,max(caps.values()),sorted(rem))
    assert rem == (REMAIN if partial else set()), caps

REMAIN = {((2,1),(1,3)), ((3,1),(1,2)), ((5,1),)}

def test(h):
    sup = {q:t+int(sum(q)==1 and h>0) for q,t in CEIL.items()}
    for d in (5,6):
        t = {q:u for q,u in sup.items() if sum(q)<=2}
        if h==2:t.update({q:7 for q in t if sum(q)==2})
        t[F] = d
        run(h,t,[],SMALL5 if d==5 else SMALL6,CUTOFF[3])
    if h==2:return
    prev = [BASE]
    run(h,sup,prev,HIGH6,STRONG,((G,5,1),))
    sup[G] = 4
    run(h,sup,prev,STANDARD6,STRONG)
    sup[F] = 5
    sup[G] = 5
    pv = pivots(sup,9-h,prev)
    assert dual(rows(sup,pv,G)+rows(sup,pv,F))<=STRONG
    sup[G] = 4
    run(h,sup,prev,HIGH5,STRONG,((D,1,1),))
    sup[D] = 0
    for cert,pol in zip((STANDARD5,EXTRA5,EXTRA2),ADDED):
        run(h,sup,prev,cert,STRONG,pol)
        prev.append(pol)
    left = dict(EXTRA5)
    left[((1,5),)] = (2,0,3,11,0)
    left.update({((2,1),(1,3)):(2,3,3,1,7,0,0),
                 ((3,1),(1,2)):(12,30,21,2,5,11,0),
                 ((5,1),):(5,13,9,1,0)})
    run(h,sup,prev,left,STRONG,partial=True)
    squarefree(h,sup,prev[:])

PATSQ = ((5,1),)
MORE = [
    (((F,4,12),(G,3,15),(C,2,-20)),(13,45,9,1,12)),
    (((F,3,3),(G,2,5),(C,1,-10),(D,0,-32)),(1,3,1,0,1)),
    (((F,2,10),(B,1,16),(G,1,25),(C,0,28)),(2,5,0,0,3))
]

def vector5(pv):
    return [[next(i for i in range(s+1) if i==s or reduce_row({(i,j,*F):1},p))
             for j in range(6)] for s,p in enumerate(pv)]

def squarefree(h,sup,prev):
    # H <= 4
    small = {q:d for q,d in sup.items() if q!=D}
    v = vector5(pivots(small,9-h,prev))
    n = check_pattern(PATSQ,{PATSQ:(16,43,27,3,0)},v,0,[0]*len(v))
    print('EW squarefree H<=4',h,n)
    assert n<=STRONG
    # H = 5
    for pol,c in MORE:
        pv = pivots(sup,9-h,prev)
        values = vector5(pv)
        height,terms = table(sup,pv,9,pol)
        n = check_pattern(PATSQ,{PATSQ:c},values,height,[u for u,v in terms])
        print('EW squarefree H=5 polar',h,pol,n)
        assert n<=LIMITPLUS
        prev.append(pol)
    pv = pivots(sup,9-h,prev)
    values = vector5(pv)
    expected = '000000 100000 211000 211100 321110 432211 543221 543221 654332 765443'.split()
    for s,(p,V) in enumerate(zip(pv,values)):
        w = next(i for i in range(s+1) if i==s or reduce_row({(i,3,*F):1,(i,0,*D):1},p))
        assert ''.join(map(str,V))==expected[s] and w==int('0001122344'[s])
        assert min(w+V[5],2*V[4]) >= s-3
        V[4] = max(V[4],(w+V[5]+1)//2)
        lower = min(V[i]+i*V[4]+(4-i)*V[5] for i in range(5))
        assert lower >= 2*s-5
        for match in (0,1):
            z = V[:]
            if match:
                z[4] = max(z[4],z[5]+1)
                u = z[5]
            else:
                z[4] = max(z[4],w)
                z[5] = max(z[5],z[4])
                u = w
            r = deriv(tuple(z))
            t = min(z[i]+(i-1)*z[4]+(4-i)*z[5] for i in range(1,5))
            assert 25*s <= 28*match+14*u+38+t+4*r, (s,match)
    caps = (3*N+6*K+10,(5*N+15*K+25)//2,
            (28*(K+N-A)+14*(2*K+5)+38*N+12*K+20+4*(38*K+45))//25)
    print('EW trace caps',h,caps)
    assert max(caps)<=LIMITPLUS

def trace_controls():
    # Verify the centered cubic and denominator clearing at the pinned prime.
    from math import comb
    for a in (1,47,P-1):
        for u in (0,31,P-3):
            D0 = 23
            coeff = [0,7,19,(10*a*u*u-D0)%P,(-5*a*u)%P,a]
            coeff[0] = -sum(x*pow(u,j,P) for j,x in enumerate(coeff))%P
            assert u == -coeff[4]*pow(5*a,-1,P)%P
            for w in (0,1,53,u):
                q = [sum(comb(i,j)*pow(w,i-j,P)*coeff[i] for i in range(j,6))%P for j in range(6)]
                assert (5*a*(q[3]+D0)-2*q[4]**2)%P==0
                assert (q[3]+D0-10*a*(w-u)**2)%P==0
                assert (q[4]-5*a*(w-u))%P==0
                for j in (0,1):
                    lhs = a**(4-j)*sum(comb(i,j)*coeff[i]*pow(u,i-j,P) for i in range(j,6))
                    z = -q[4]*pow(5,-1,P)%P
                    rhs = sum(comb(i,j)*q[i]*z**(i-j)*a**(4-i) for i in range(j,5))
                    rhs += comb(5,j)*z**(5-j)
                    assert (lhs-rhs)%P==0
                    assert j or lhs%P==0
    print('EW trace controls OK')

if __name__=='__main__':
    trace_controls()
    for h in range(3):
        test(h)

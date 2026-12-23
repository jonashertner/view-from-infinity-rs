"""Quadratic W, b=10. Rank certificates via grouped and corrected resultants."""
from itertools import product, combinations
from math import comb
from functools import cache
from flags import N,K,A,P
from upper import witness,matrix_orders,reduce_row
from nine import Q,shifted,pivots,table
from quadratic import deriv,cross,patterns
from rank13 import CUTOFF,diff,rank
from polar import dual

TARGET=1862500

def grade(q):
    return q[0]+2*q[1]+3*q[2]

def row(orders,q,d,i):
    height=(10-sum(q)-i)*K+grade(q)
    mat=list(zip(*(orders[j,*q] for j in range(i,d+1))))
    vals=tuple(min(v+j*(1-m) for j,v in enumerate(V)) for m in (0,1) for V in mat)
    return height,vals

MAXIMA = {(0, 0, 0): 10,
 (0, 0, 1): 9,
 (0, 0, 2): 8,
 (0, 1, 0): 9,
 (0, 1, 1): 8,
 (0, 2, 0): 8,
 (1, 0, 0): 9,
 (1, 0, 1): 8,
 (1, 1, 0): 8,
 (1, 1, 1): 5,
 (1, 2, 0): 5,
 (2, 0, 0): 8,
 (2, 0, 1): 6,
 (2, 1, 0): 6,
 (2, 2, 0): 3,
 (3, 0, 0): 6,
 (3, 0, 1): 4,
 (3, 1, 0): 4,
 (4, 0, 0): 4,
 (4, 1, 0): 2,
 (5, 0, 0): 2,
 (6, 0, 0): 0}

def initial(h):
    s={(z,e,w):10-z-e-w-int(z+e+w>h)for z in range(11)for e in range(7)for w in range(3)
       if z+e+w<=10 and e+2*w<=6 and z+2*e+3*w<=12}
    s={q:d for q,d in s.items() if d>=0}
    m=dict(MAXIMA)
    m[Q]=8 if h==2 else 7
    cuts=[]
    while any(q[-1]==2 for q in s):
        R=max(map(grade,s))
        limit=min(CUTOFF[r] for r in range(6,R+1))
        if (10-h)*N<=limit:
            print('Top',h,'steps',cuts,'cap paid at grade',R)
            return
        o=matrix_orders(s,10-h)
        step={}
        for q,d in s.items():
            if d<=m.get(q,-1) and h<3:
                continue
            a=witness(o,*q,d,10)[0]
            if a>limit:
                a=dual(tuple(row(o,q,d,i) for i in range(d+1)))
            if a<=limit:
                step[q]=d
        if not step:break
        cuts.append(len(step))
        s={q:d-int(q in step)for q,d in s.items()if d or q not in step}
    print('Top',h,'steps',cuts,'final grade',R)
    assert h<3 and R==6 and all(d<=m.get(q,-1)for q,d in s.items())
    for d in (0,1):
        s[Q]=d
        o=matrix_orders(s,10-h)
        assert dual(tuple(row(o,Q,d,i) for i in range(d+1)))<=TARGET

# Y degree -> ordered pairs (next test, certificates on grouped patterns).
# A test is a sum of (horizontal column, Y Hasse derivative, scalar).
# Certificate order: scale, constant, content, individual factors, pairs, extra.
CAPS = {2: [(None, {((2, 1),): (9, 16, 12, 4, 0), ((1, 2),): (3, 0, 4, 8, 0)})],
 3: [(None,
      {((1, 1), (1, 2)): (3, 4, 4, 0, 4, 4, 0),
       ((3, 1),): (7, 14, 10, 2, 0),
       ((1, 3),): (3, 0, 4, 12, 0)})],
 4: [(None,
      {((1, 1), (1, 3)): (2, 2, 3, 0, 5, 3, 0),
       ((2, 1), (1, 2)): (3, 8, 4, 0, 0, 4, 0),
       ((4, 1),): (19, 48, 28, 4, 0),
       ((2, 2),): (7, 16, 12, 8, 0)})],
 5: [(None,
      {((1, 1), (2, 2)): (8, 26, 12, 0, 7, 2, 0),
       ((1, 1), (1, 4)): (2, 2, 3, 0, 8, 1, 0),
       ((2, 1), (1, 3)): (2, 5, 3, 0, 4, 1, 0),
       ((3, 1), (1, 2)): (4, 14, 6, 0, 0, 3, 0),
       ((5, 1),): (23, 64, 36, 4, 0),
       ((1, 2), (1, 3)): (2, 5, 3, 0, 2, 4, 0),
       ((1, 5),): (2, 0, 3, 11, 0)})],
 6: [((((2, 2, 0), 3, 1), ((4, 1, 0), 2, 2)),
      {((1, 1), (1, 2), (1, 3)): (1, 3, 2, 0, 0, 0, 0, 1, 2, 0),
       ((1, 1), (1, 5)): (2, 2, 3, 0, 9, 2, 0),
       ((2, 1), (2, 2)): (7, 24, 12, 4, 8, 0, 0),
       ((1, 2), (1, 4)): (1, 2, 2, 0, 2, 2, 0),
       ((3, 2),): (7, 26, 12, 3, 0),
       ((2, 3),): (2, 7, 3, 3, 0),
       ((1, 6),): (3, 0, 4, 20, 0),
       ((2, 1), (1, 4)): (1, 3, 0, 0, 0, 0, 2),
       ((3, 1), (1, 3)): (1, 3, 0, 0, 0, 0, 2),
       ((4, 1), (1, 2)): (1, 3, 0, 0, 0, 0, 2),
       ((6, 1),): (1, 3, 0, 0, 2)}),
     ((((1, 1, 1), 5, 1), ((3, 0, 1), 4, 2)),
      {((2, 1), (1, 4)): (1, 3, 1, 0, 2, 0, 1),
       ((3, 1), (1, 3)): (1, 4, 1, 0, 1, 0, 1),
       ((4, 1), (1, 2)): (1, 4, 1, 0, 1, 0, 1),
       ((6, 1),): (11, 42, 11, 1, 7)}),
     ((((2, 2, 0), 2, 1), ((4, 1, 0), 1, 3), ((6, 0, 0), 0, 8)),
      {((2, 1), (1, 4)): (1, 2, 1, 0, 2, 0, 1),
       ((3, 1), (1, 3)): (1, 3, 1, 0, 1, 0, 1),
       ((4, 1), (1, 2)): (1, 3, 1, 0, 1, 0, 1),
       ((6, 1),): (11, 35, 11, 1, 7)}),
     ((((0, 0, 2), 6, 1), ((1, 1, 1), 5, 1), ((3, 0, 1), 4, 1)),
      {((2, 1), (1, 4)): (6, 14, 6, 2, 20, 0, 3),
       ((3, 1), (1, 3)): (3, 14, 2, 0, 0, 2, 2),
       ((4, 1), (1, 2)): (37, 172, 26, 2, 0, 12, 24),
       ((6, 1),): (31, 144, 22, 2, 20)}),
     ((((0, 0, 2), 6, 1), ((3, 0, 1), 4, 2130706432)),
      {((2, 1), (1, 4)): (1, 0, 0, 0, 0, 0, 1),
       ((3, 1), (1, 3)): (1, 0, 0, 0, 0, 0, 1),
       ((4, 1), (1, 2)): (1, 0, 0, 0, 0, 0, 1),
       ((6, 1),): (1, 0, 0, 0, 1)}),
     ((((2, 2, 0), 3, 1),),
      {((2, 1), (1, 4)): (3, 6, 2, 0, 4, 0, 6),
       ((3, 1), (1, 3)): (1, 2, 1, 0, 1, 0, 2),
       ((4, 1), (1, 2)): (11, 30, 12, 1, 0, 5, 12),
       ((6, 1),): (10, 26, 11, 1, 11)}),
     ((((4, 1, 0), 2, 1),),
      {((2, 1), (1, 4)): (1, 0, 0, 0, 0, 0, 1),
       ((3, 1), (1, 3)): (1, 0, 0, 0, 0, 0, 1),
       ((4, 1), (1, 2)): (1, 0, 0, 0, 0, 0, 1),
       ((6, 1),): (1, 0, 0, 0, 1)}),
     ((((4, 1, 0), 1, 1), ((6, 0, 0), 0, 4)),
      {((2, 1), (1, 4)): (1, 2, 0, 0, 0, 0, 2),
       ((3, 1), (1, 3)): (1, 2, 0, 0, 0, 0, 2),
       ((4, 1), (1, 2)): (1, 2, 0, 0, 0, 0, 2),
       ((6, 1),): (1, 2, 0, 0, 2)}),
     ((((0, 0, 2), 5, 1), ((1, 1, 1), 4, 1), ((3, 0, 1), 3, 1)),
      {((2, 1), (1, 4)): (3, 9, 3, 0, 6, 0, 2),
       ((3, 1), (1, 3)): (3, 12, 3, 0, 3, 0, 2),
       ((4, 1), (1, 2)): (34, 141, 34, 1, 0, 13, 17),
       ((6, 1),): (33, 126, 33, 3, 14)}),
     ((((2, 2, 0), 1, 1), ((4, 1, 0), 0, 2)),
      {((2, 1), (1, 4)): (1, 1, 0, 0, 0, 0, 2),
       ((3, 1), (1, 3)): (1, 1, 0, 0, 0, 0, 2),
       ((4, 1), (1, 2)): (1, 1, 0, 0, 0, 0, 2),
       ((6, 1),): (1, 1, 0, 0, 2)}),
     ((((0, 0, 2), 4, 1),
       ((1, 1, 1), 3, 1598029826),
       ((3, 0, 1), 2, 1420470957),
       ((6, 0, 0), 0, 1420470956)),
      {((2, 1), (1, 4)): (2, 7, 1, 0, 2, 0, 2),
       ((3, 1), (1, 3)): (1, 3, 1, 0, 1, 0, 1),
       ((4, 1), (1, 2)): (13, 46, 12, 1, 0, 5, 8),
       ((6, 1),): (23, 78, 22, 2, 14)}),
     ((((0, 0, 2), 3, 1),
       ((1, 1, 1), 2, 1420470957),
       ((3, 0, 1), 1, 710235481),
       ((4, 1, 0), 0, 710235477)),
      {((2, 1), (1, 4)): (1, 2, 1, 0, 1, 0, 1),
       ((3, 1), (1, 3)): (1, 3, 1, 0, 0, 0, 1),
       ((4, 1), (1, 2)): (1, 3, 1, 0, 0, 0, 1),
       ((6, 1),): (1, 3, 1, 0, 1)}),
     ((((0, 0, 2), 2, 1), ((1, 1, 1), 1, 1065353219), ((2, 2, 0), 0, 1), ((3, 0, 1), 0, 10)),
      {((2, 1), (1, 4)): (3, 8, 0, 0, 0, 0, 4),
       ((3, 1), (1, 3)): (3, 8, 0, 0, 0, 0, 4),
       ((4, 1), (1, 2)): (3, 8, 0, 0, 0, 0, 4),
       ((6, 1),): (3, 8, 0, 0, 4)}),
     (None, {((6, 1),): (11, 24, 22, 2, 0)})],
 7: [(None,
      {((1, 1), (1, 2), (1, 4)): (1, 3, 2, 0, 0, 1, 0, 1, 2, 0),
       ((1, 1), (3, 2)): (6, 24, 12, 0, 2, 3, 0),
       ((1, 1), (2, 3)): (4, 14, 8, 0, 5, 2, 0),
       ((1, 1), (1, 6)): (2, 2, 3, 0, 11, 1, 0),
       ((2, 1), (1, 2), (1, 3)): (4, 14, 7, 2, 0, 4, 0, 0, 8, 0),
       ((2, 1), (1, 5)): (3, 6, 4, 1, 14, 0, 0),
       ((3, 1), (2, 2)): (7, 32, 11, 1, 7, 0, 0),
       ((3, 1), (1, 4)): (4, 8, 6, 1, 17, 0, 0),
       ((4, 1), (1, 3)): (1, 4, 2, 0, 0, 1, 0),
       ((5, 1), (1, 2)): (26, 117, 45, 1, 0, 13, 0),
       ((7, 1),): (10, 39, 20, 1, 0),
       ((1, 2), (1, 5)): (2, 5, 3, 0, 6, 3, 0),
       ((2, 2), (1, 3)): (1, 2, 2, 1, 3, 0, 0),
       ((1, 3), (1, 4)): (1, 3, 2, 0, 1, 3, 0),
       ((1, 7),): (3, 0, 4, 21, 0)})],
 8: [((((1, 1, 1), 5, 1), ((3, 0, 1), 4, 2)),
      {((1, 1), (1, 2), (1, 5)): (1, 3, 2, 0, 0, 2, 0, 1, 2, 0),
       ((1, 1), (2, 2), (1, 3)): (1, 3, 2, 0, 1, 2, 0, 2, 0, 0),
       ((1, 1), (1, 3), (1, 4)): (1, 4, 2, 0, 0, 0, 0, 1, 3, 0),
       ((1, 1), (1, 7)): (2, 2, 3, 0, 12, 2, 0),
       ((2, 1), (1, 2), (1, 4)): (1, 4, 2, 0, 0, 2, 0, 0, 2, 0),
       ((2, 1), (3, 2)): (3, 15, 9, 3, 1, 0, 0),
       ((2, 1), (2, 3)): (2, 10, 4, 0, 3, 0, 0),
       ((2, 1), (1, 6)): (2, 2, 4, 1, 13, 0, 0),
       ((3, 1), (1, 2), (1, 3)): (1, 5, 2, 0, 0, 1, 0, 0, 2, 0),
       ((1, 2), (2, 3)): (1, 4, 2, 0, 1, 1, 0),
       ((1, 2), (1, 6)): (1, 2, 2, 0, 4, 2, 0),
       ((1, 3), (1, 5)): (1, 3, 2, 0, 2, 3, 0),
       ((2, 4),): (1, 4, 2, 2, 0),
       ((1, 8),): (3, 0, 4, 24, 0),
       ((3, 1), (1, 5)): (1, 3, 2, 0, 3, 0, 1),
       ((4, 1), (2, 2)): (18, 87, 15, 1, 9, 0, 18),
       ((4, 1), (1, 4)): (1, 4, 1, 0, 2, 0, 1),
       ((5, 1), (1, 3)): (1, 5, 1, 0, 1, 0, 1),
       ((6, 1), (1, 2)): (4, 20, 4, 0, 0, 1, 4),
       ((8, 1),): (15, 62, 15, 1, 12),
       ((2, 2), (1, 4)): (1, 2, 2, 1, 3, 0, 1),
       ((4, 2),): (8, 34, 7, 2, 8)}),
     ((((2, 2, 0), 3, 1), ((4, 1, 0), 2, 2)),
      {((3, 1), (1, 5)): (1, 3, 0, 0, 0, 0, 2),
       ((4, 1), (2, 2)): (1, 3, 0, 0, 0, 0, 2),
       ((4, 1), (1, 4)): (1, 3, 0, 0, 0, 0, 2),
       ((5, 1), (1, 3)): (1, 3, 0, 0, 0, 0, 2),
       ((6, 1), (1, 2)): (1, 3, 0, 0, 0, 0, 2),
       ((8, 1),): (1, 3, 0, 0, 2),
       ((2, 2), (1, 4)): (2, 4, 2, 1, 3, 0, 3),
       ((4, 2),): (1, 3, 0, 0, 2)}),
     ((((2, 2, 0), 2, 1), ((4, 1, 0), 1, 3), ((6, 0, 0), 0, 8)),
      {((3, 1), (1, 5)): (1, 2, 2, 0, 3, 0, 1),
       ((4, 1), (2, 2)): (15, 58, 13, 1, 8, 0, 14),
       ((4, 1), (1, 4)): (1, 3, 1, 0, 2, 0, 1),
       ((5, 1), (1, 3)): (1, 4, 1, 0, 1, 0, 1),
       ((6, 1), (1, 2)): (4, 16, 4, 0, 0, 1, 4),
       ((8, 1),): (15, 50, 15, 1, 12),
       ((2, 2), (1, 4)): (2, 4, 2, 1, 5, 0, 2),
       ((4, 2),): (8, 26, 7, 2, 8)}),
     ((((4, 1, 0), 2, 1),),
      {((3, 1), (1, 5)): (1, 2, 1, 0, 2, 0, 2),
       ((4, 1), (2, 2)): (1, 4, 0, 0, 0, 0, 2),
       ((4, 1), (1, 4)): (1, 2, 2, 0, 2, 0, 2),
       ((5, 1), (1, 3)): (1, 3, 1, 0, 1, 0, 2),
       ((6, 1), (1, 2)): (1, 4, 0, 0, 0, 0, 2),
       ((8, 1),): (1, 4, 0, 0, 2),
       ((2, 2), (1, 4)): (1, 2, 2, 0, 2, 0, 2),
       ((4, 2),): (3, 7, 4, 1, 5)}),
     (None,
      {((3, 1), (1, 5)): (4, 12, 8, 0, 14, 0, 1),
       ((4, 1), (2, 2)): (46, 262, 26, 2, 16, 0, 11),
       ((4, 1), (1, 4)): (4, 16, 8, 0, 10, 0, 1),
       ((5, 1), (1, 3)): (4, 20, 6, 0, 6, 0, 1),
       ((8, 1),): (34, 162, 30, 2, 7),
       ((2, 2), (1, 4)): (4, 12, 8, 2, 12, 0, 1),
       ((4, 2),): (8, 31, 11, 3, 2)})]}

def check_pattern(pat,vec0,cert,extra,limit,target=TARGET):
    d = sum(n*r for n,r in pat)
    l,alpha,beta,*costs,g = cert
    assert l > 0 and min(cert) >= 0
    pairs = list(combinations(range(len(pat)),2))
    assert len(costs) == len(pat)+len(pairs)
    ans = extra*g+alpha*N+beta*((8-d)*K+6)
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
    for s,vec in enumerate(vec0):
        v = (vec+(0,))[:d+1]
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
                assert l*s <= limit[s]*g+alpha+beta*c+sum(x*y for x,y in zip(orders,costs)), (pat,s,c,ab)
                checked += 1
    assert checked and ans//l <= target, (pat,ans//l)
    return ans//l

# Keys: degree of Q, residual degree, equal means indicator.
# Entries: length, gap, scale, constant, content, derivative resultant,
# trace, cross resultant, optionally corrected cubic resultant.
ADAPT = {(4, 0, 0): (1105, 140, 1, 87232411254, 10334281405, 0, 0, 0),
 (6, 2, 0): (1145, 125, 1, 96900959065, 13211982824, 0, 5939807300, 0),
 (6, 2, 1): (1130, 165, 4, 405216131716, 48718755195, 0, 0, 0),
 (6, 3, 0): (1105, 90, 1, 89107510693, 12523320986, 0, 5673251851, 298445267),
 (6, 3, 1): (1105, 140, 9, 826115166846, 131005451150, 0, 0, 6994074290),
 (6, 4, 0): (1130, 35, 29, 2425245988449, 375200444155, 25957767352, 143421243453, 50074829238),
 (6, 4, 1): (1145, 0, 1, 79141089539, 13576702400, 424271950, 0, 6788351200),
 (8, 6, 0): (1130, 50, 84, 8094400987554, 648816116058, 58983283278, 0, 0, 75063430343),
 (8, 6, 1): (1130, 35, 8, 816283103432, 73761761276, 0, 0, 4324259937, 11681311090)}

@cache
def info(L):
    extra,full=diff(10,6,1500,635,L)
    n,d,j,_=rank((1500,635,635,635,L))
    m,f,t,sig=rank((1490,629,629,629,L-7))
    return n-m,d-f-10*m,j-t+extra-7*sig,sig,12*full+480*sig

def test(D,j,aligned,rows):
    cert=ADAPT[D,j,aligned]
    base,gap,den,const,beta,ds,ts,cs,*extra=cert
    zs=extra[0] if extra else 0
    assert not zs or (D,j)==(8,6)
    assert den>0 and min(cert)>=0
    assert not aligned or ts==0
    assert j or ds==ts==cs==0
    r=D-j
    n,d,small,sl,fee=info(base)
    n1,d1,big,s2,f=info(base+gap)
    assert (n,d)==(n1,d1) and n>0 and d>0
    assert sl<=s2
    assert beta*r>=n*gap*den+ts+j*cs
    if j:
        assert beta>=(2*j-1)*ds+ts+cs
    trials=0
    for s,v in enumerate(rows):
        assert all(0<=x-y<=1 for x,y in zip(v,v[1:]))
        for c in range(v[-1],s+1):
            for a in range(2):
                u=[max(0,x-c) for x in v[r*a:r*a+j+1]]
                if min(u)>0:
                    continue
                if aligned and j and not a and u[j-1]:
                    continue
                disc=deriv(tuple(u)) if j else 0
                tr=a*u[j-1] if j else 0
                cr=a*min(i+x for i,x in enumerate(u))
                cost=small+s*sl if a else big+s*s2
                assert den*cost<=const+beta*c+ds*disc+ts*tr+cs*cr+zs*(2*(s==7)+6*(s==8))
                trials+=1
    slack=den*(n*(A*base+gap*(A-K))-d*K-max(fee,f))
    slack-=const*N+beta*((8-D)*K+6)+K*(ds*j*(j-1)+ts+j*cs)+zs*(6*K+30)
    assert slack>0
    print('Degree, residual, aligned mean, trials, dimension surplus',D,j,aligned,trials,slack//den)

def cubic(s,pv):
    pol=((Q,5),((1,1,1),4),((3,0,1),3))
    assert s[Q]==8 and all(s.get(q,-1)<=k+1 for q,k in pol[1:])
    for t,p in enumerate(pv):
        vec=tuple(max(t-5-i,0) for i in range(4))
        for i,v in enumerate(vec):
            for a in range(v):
                assert not reduce_row({(a,i+k,*q):comb(i+k,k)for q,k in pol if i+k<=s.get(q,-1)},p)
        if t>=5:
            for q,k in pol[1:]:
                for j in range(s[q]+1):
                    assert not reduce_row({(0,j,*q):1},p)
        assert deriv(vec)>=2*(t==7)+6*(t==8)

def align():
    base,gap=1105,115
    n,d,u,b,f=info(base)
    m,e,v,c,g=info(base+gap)
    assert n==m and d==e
    margin=n*(A*base+gap*(A-K-6))-d*K-max(f,g)
    margin-=(N-6)*max(u+8*b,v+4*c)+6*max(u+8*b,v+8*c)
    assert margin>0
    print('Order-five alignment dimension margin',margin)

def identity():
    # Three times the monic octic in z=Y-u, dropping monomial a powers.
    # Pairs denote the coefficients of a^(8-i) and delta*a^(7-i).
    co=[(0,0) for _ in range(9)]
    for j,(c,d) in enumerate(((105,-120),(45,-40),(15,-8),(3,0))):
        for i in range(6):
            t=(-1)**(5-i)*comb(5,i)
            x,y=co[i+j]
            co[i+j]=x+c*t,y+d*t
    assert co[5:]==[(0,0),(0,0),(0,-8),(3,0)]
    assert [tuple(comb(i,5)*x for x in co[i]) for i in range(5,9)]==[
        (0,0),(0,0),(0,-168),(168,0)]
    assert co[0]==(-105,120) and sum(co[0])==15
    assert co[1][0]*8+co[1][1]*7==-80
    assert sum(co[7])+sum(co[8])==-5
    assert P>168 and all(x%P for x in (3,8,-105,15,-80,-5,56))
    print('Centered specialization over the prime field',co)

def repeated_cubic(v,rem):
    identity()
    sq=((8,1),)
    groups={((4,2),):(4,14,7,2,4), ((4,1),(2,2)):(12,65,13,1,8,0,11)}
    # There is a repeated linear factor in every other surviving pattern.
    assert set(groups)|{sq}<=rem
    for pat in rem-set(groups)-{sq}:
        assert any(n==1 and r>=2 for n,r in pat)
    assert TARGET+1>6*N+2*(K+12+6)
    assert all(sum(x>0 for x in v[s])>=s for s in range(5,9))
    for pat,cert in groups.items():
        val=check_pattern(pat,v,cert,K+12,[0]*8+[1])
        print('Distinct centers grouped cap',pat,val)
    # Conditions below are at the nonexceptional sites. m and h
    # bound the orders at a matching rational center of Q and Q[1].
    for s,row in enumerate(v):
        m=min(i+x for i,x in enumerate(row))
        h=min(i+x for i,x in enumerate(row[1:]))
        assert 2*(s-5)<=m
        assert all(0<=x-y<=1 for x,y in zip(row,row[1:]))
        assert 5*s<=25+2*h*int(s>=6)+5*int(s==8)
        d0=deriv(row)
        centers=min(8*m,5*m) if s==6 else 8*m if s==7 else 13*m if s==8 else 0
        assert 33*s<=152+d0+centers
    cube=5*N+(8*K+30)//2+6*3
    zero_u=(25*N+2*(7*K+6+7*3)+5*(K+12)+6*15)//5
    generic=(152*N+56*K+15*6+8*(8*K+6+8*3)+5*(8*K+6+8*6)+6*(8*33-152))//33
    assert max(cube,zero_u,generic)<=TARGET
    print('Cube nonzero value, distinct zero u, distinct generic caps',cube,zero_u,generic)
    align()


def run(D):
    s=dict(MAXIMA)
    s[Q]=D
    rem=set(patterns(D))
    eq=[]
    caps=[]
    for pol,certs in CAPS[D]:
        pv=pivots(s,8 if D==8 else 10,eq)
        v=[]
        for t,p in enumerate(pv):
            vs=[]
            for j in range(D+1):
                a=next((i for i in range(t) if reduce_row({(i,j,*Q):1},p)),t)
                vs.append(min(a,vs[-1] if j else t))
            v.append(tuple(vs))
        ht,z=0,[0]*len(v)
        if pol:
            ht,ent=table(s,pv,10,pol)
            z=[a for a,b in ent]
        elif D==8:
            print('Residuals before cubic',sorted(rem))
            cubic(s,pv)
            repeated_cubic(v,rem)
            ht,z=6*K+30,[0]*7+[2,6]
        assert set(certs)<=rem
        for pat,cert in certs.items():
            caps.append(check_pattern(pat,v,cert,ht,z))
            if not pol or not cert[-1]:
                rem.remove(pat)
        if pol:
            assert rem<=set(certs)
            eq.append(pol)
            s=shifted(s,eq)
            assert s[Q]==D
    print('Degree, certificates, largest cap',D,len(caps),max(caps))
    assert rem=={4:{((1,4),)},6:{((j,1),(1,6-j))for j in (2,3,4)},8:{((6,1),(1,2))}}.get(D,set())
    for j,a in [(j,a) for d,j,a in ADAPT if d==D]:
        test(D,j,a,v)

def check():
    assert (K,A,N,P)==(134920,178469,262144,2130706433)
    assert set(ADAPT)=={(4,0,0)}|{(d,j,a) for d,j in ((6,2),(6,3),(6,4),(8,6)) for a in (0,1)}
    assert TARGET<=CUTOFF[6] and 6*N<=min(CUTOFF.values())
    for h in range(4):initial(h)
    for d in range(2,9):run(d)
    print('QUADRATIC13_EXACT_OK')

if __name__=='__main__':check()

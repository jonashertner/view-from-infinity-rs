"""Split trace test for degree-eight EW with nonzero U."""
from flags import A,K,N,P
from math import comb
from lin13 import F,B,C,G,D,residual,P8
from gcd13 import polar,cap
from quadratic import cross
from nonic import pivots,clean_eq
from nine import reduce_row
from sensitiv import height,SCORES

U=((B,4,1),(C,3,2))
H=((F,6,1),(G,5,1),(C,4,-1))
S=residual(2)
pv=pivots(S,8,[P8])

def trans(prev):
 tbl=[]
 for m in (0,1):
  for s,v in enumerate(pv):
   p=v.copy()
   for pol in prev:
    for a in range(s):
     row={(a,i,*q):u*comb(i,j)*pow(m,i-j)%P for q,j,u in pol for i in range(j,S[q]+1) if m or i==j}
     r=reduce_row(row,p)
     if r:
      k=max(r);iv=pow(r[k],-1,P)
      p[k]={j:i*iv%P for j,i in r.items()}
   tbl.append(p)
 return tbl
def order(tbl,pol):
 return [next((a for a in range(l%9)if reduce_row({(a,i,*q):u*comb(i,j)*pow(l//9,i-j)%P for q,j,u in pol for i in range(j,S[q]+1) if l>=9 or i==j},p)),l%9)for l,p in enumerate(tbl)]

SIMPLE=[
    ((((1, 2, 0), 2, 1), ((2, 0, 1), 2, 1), ((3, 1, 0), 1, 2), ((5, 0, 0), 0, 3)),(2, 9, 2, 1, 1, 0, 1)),
    ((((1, 2, 0), 3, 1), ((5, 0, 0), 1, -2)),(1, 4, 1, 0, 0, 0, 1)),
    ((((3, 1, 0), 2, 1), ((5, 0, 0), 1, 3)),(1, 5, 0, 0, 1, 0, 1)),
    ((((2, 0, 1), 3, 1), ((5, 0, 0), 1, -1)),(1, 4, 1, 0, 0, 0, 1)),
    ((((1, 2, 0), 1, 5), ((3, 1, 0), 0, 34)),(1, 3, 1, 0, 0, 0, 1)),
    ((((0, 1, 1), 2, 5), ((2, 0, 1), 1, 5), ((3, 1, 0), 0, -29)),(4, 20, 4, 3, 0, 0, 1)),
    ((((0, 1, 1), 3, 1), ((3, 1, 0), 1, -1), ((5, 0, 0), 0, -2)),(3, 18, 0, 2, 0, 0, 1)),
    ((((0, 1, 1), 2, 1), ((3, 1, 0), 0, -1)),(3, 13, 0, 3, 0, 0, 2)),
    ((((1, 2, 0), 0, 9), ((2, 0, 1), 0, 10)),(6, 26, 0, 2, 3, 0, 4)),
    ((((1, 2, 0), 0, 1),),(3, 13, 0, 1, 2, 0, 2)),
    ((((0, 1, 1), 0, 1),),(10, 50, 0, 6, 5, 0, 4)),
    ((((0, 1, 1), 1, 1),),(5, 20, 0, 5, 0, 0, 3)),
]

DOUBLE=[
    ((((1, 2, 0), 2, 1), ((2, 0, 1), 2, 1), ((3, 1, 0), 1, 2), ((5, 0, 0), 0, 3)),(3, 16, 0, 3, 0, 2)),
    ((((1, 2, 0), 3, 1), ((5, 0, 0), 1, -2)),(1, 5, 0, 1, 0, 1)),
    ((((3, 1, 0), 2, 1), ((5, 0, 0), 1, 3)),(2, 10, 0, 1, 0, 2)),
    ((((2, 0, 1), 3, 1), ((5, 0, 0), 1, -1)),(1, 5, 0, 1, 0, 1)),
    ((((1, 2, 0), 1, 5), ((3, 1, 0), 0, 34)),(1, 4, 0, 1, 0, 1)),
    ((((0, 1, 1), 2, 5), ((2, 0, 1), 1, 5), ((3, 1, 0), 0, -29)),(5, 30, 0, 3, 0, 2)),
    ((((0, 1, 1), 3, 1), ((3, 1, 0), 1, -1), ((5, 0, 0), 0, -2)),(4, 20, 0, 3, 0, 3)),
    ((((1, 2, 0), 0, 1),),(1, 3, 0, 2, 0, 1)),
    ((((2, 0, 1), 0, 1),),(1, 3, 0, 1, 0, 1)),
    ((((0, 1, 1), 0, 1),),(6, 24, 0, 5, 0, 4)),
    ((((0, 1, 1), 1, 1),),(1, 3, 0, 1, 0, 1)),
]

def base():
    ex=clean_eq(S,[P8])
    _,d,V=polar(S,pv,ex,H)
    _,e,W=polar(S,pv,ex,U)
    assert d==2 and e==1
    for j in (0,1):
        value=cap((6+j*2-2*j)*K+5*(2+j),[cross(x,y[:j+1]) for x,y in zip(V,W)])
        print("H versus U degree and bound",j,value)
        assert value<=1869000


def verify(simple):
    rows=[]
    path=SIMPLE if simple else DOUBLE
    prev=[P8,U,H]
    if not simple:prev.append(((F,7,1),))
    for pol,cost in path:
        t=trans(prev)
        l,a,*weights=cost
        assert min(cost)>=0 and l>0
        cols=[order(t,((C,4,1),))]
        prices=[(2,5)]
        if simple:
            cols.append(order(t,((F,7,1),)))
            prices.append((1,10))
        cols.append(order(t,((F,8,1),)))
        prices.append((0,5))
        cols.append([1]*9+[0]*9)
        grades={(sum(q)+j,q[0]+2*q[1]+3*q[2])for q,j,u in pol}
        assert len(grades)==1
        b,r=grades.pop()
        assert r==5 and b>=2 and len(pol)==len({(q,j)for q,j,u in pol})
        prices.extend([(1,N+5),(10-b,50)])
        cols.append(order(t,pol))
        assert len(prices)==len(cols)==len(weights)
        for s,vec in enumerate(zip(*cols)):
            assert l*(s%9)<=a+sum(x*y for x,y in zip(weights,vec)),(s,pol)
        rows.append((l,N*a,weights,prices))
        prev.append(pol)
    assert ((F,0,1),) in prev and ((F,1,1),) in prev
    return rows


def test(rows,k,a):
    return 40+max((z+sum(w*(n*k+j-(a if i==len(c)-2 else 0))
                   for i,(w,(n,j))in enumerate(zip(c,p))))//l for l,z,c,p in rows)


def check():
    base()
    for simple in (True,False):
        rows=verify(simple)
        print("EW split trace simple, limits",simple,[test([row],K,A)for row in rows])
        print("EW split trace simple, heights",simple,
              [height(5,a,lambda k,v:test(rows,k,v))for a in SCORES])
    print("SQ13_OK")

if __name__=="__main__":
    check()

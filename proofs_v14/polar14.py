"""Cubic and quartic horizontal coefficients on the vanishing affine branch."""
from functools import cache
from math import comb
from flags import A,K,N,P,SCORES
from lin13 import F,B,C,D,G,P8,residual
from sq13 import U
from zero13 import V
from nonic import pivots,clean_eq
from gcd13 import polar
import pair14 as pair
from rank13 import sample

S=residual(2)
S[B]=4
S[C]=3
identities=[P8,U,V]
pv=pivots(S,8,identities)
ex=clean_eq(S,identities)
cod=dict(F=F,B=B,C=C,D=D,G=G)
# Each triple is multiplier, first polar, second polar.
rels=[
 (6,(
    (30,"F5","C3"),
    (-60,"F6","C2"),
    (-162,"F6","D1"),
    (-63,"F7","B2"),
    (-42,"F7","C1"),
    (252,"B1","F8"),
    (336,"C0","F8"),
    (-50,"C2","G5"),
    (-30,"C3","C3"),
    (30,"C3","G4"),
    (-132,"D1","G5"),
  )),
 (8,(
    (45,"B1","G5"),
    (-18,"B2","G4"),
    (60,"C0","G5"),
    (-12,"C1","G4"),
    (10,"C2","D1"),
    (-30,"C2","G3"),
    (-30,"C3","D0"),
    (30,"C3","G2"),
    (21,"D1","D1"),
    (-81,"D1","G3"),
  )),
 (8,(
    (3,"B2","C3"),
    (4,"C2","C2"),
    (20,"C2","D1"),
    (-6,"C3","D0"),
    (24,"D1","D1"),
  )),
 (8,(
    (3,"C1","C3"),
    (-1,"C2","C2"),
    (-3,"C2","D1"),
    (9,"C3","D0"),
  )),
 (10,(
    (3,"B0","C3"),
    (-1,"B1","C2"),
    (-6,"B1","D1"),
    (1,"B2","C1"),
    (12,"B2","D0"),
    (-30,"C0","D1"),
    (2,"C1","C1"),
    (48,"C1","D0"),
    (108,"D0","D0"),
  )),
]

def norm(row,pv):
 out={}
 while row:
  j=max(row)
  if j in pv:
   v=row[j]
   for u,w in pv[j].items():
    new=(row.get(u,0)-w*v)%P
    if new:row[u]=new
    elif u in row:del row[u]
  else:out[j]=row.pop(j)
 return out

def x(q,j,a,s):
 return norm({(a,j,*q):1},pv[s])

def ins(M,k,x):
 x=(M.get(k,0)+x)%P
 if x:M[k]=x
 elif k in M:del M[k]
def mm(A,B,d):
 out={}
 for (i,j,k),a in A.items():
  for (u,v,l),b in B.items():
   if i+u>=d:continue
   ins(out,(i+u,j+v,tuple(sorted(k+l))),a*b)
 return out
@cache
def form(q,j,s):
 out={}
 for i in range(j,S[q]+1):
  for a in range(s):
   for m,c in x(q,i,a,s).items():
    ins(out,(a,i-j,(m,)),c*comb(i,j))
 return out

def check_rel(w,r):
 def col(tag):
    return cod[tag[0]],int(tag[1])
 def wt(pair):
    q,j=pair
    return 10-sum(q)-j
 vals=[]
 for s in range(9):
    out={}
    for v,a,b in r:
        assert wt(col(a))+wt(col(b))==w
        for key,y in mm(form(*col(a),s),form(*col(b),s),s).items():
            ins(out,key,y*v)
    vals.append(min((k[0] for k in out),default=s))
 bound=(7-w//2)*N+w*K+10
 print("Polar weight, orders and cap",w,vals,bound)
 assert bound<=pair.cutoff(K,A)
 assert all(7-w//2+v>=s for s,v in enumerate(vals))

@cache
def data(L):
 n,h,jj=pair.box(pair.D,pair.T,L)
 m,f,hh=pair.box(pair.D-10,pair.T-5,L)
 slope=hh-pair.box(pair.D-10,pair.T-5,L-1)[2]
 fee=slope*200
 e=sample(pair.T,0,0,L-pair.T)
 return n-m,h-f-10*m,fee,[jj+e-pair.box(pair.D-10,pair.T-5,L-s)[2]for s in range(9)]

def parameters(degenerate=False):
 if degenerate==2:
    return 1897,74,1,568269774956,39441886077,0
 if degenerate:
    return 1854,52,2,1186271311229,77923564341,0
 return 1879,81,1,545592416839,38748191815,22455792185

def slack(a,k,degenerate=False):
 L,g,r,q,pc,pd=parameters(degenerate)
 n,d,h,co=data(L)
 fee=max(h,data(L-g)[2])
 return r*(n*(L*a-g*k)-d*k-fee)-N*q-pc*((5 if degenerate==2 else 3)*k+5)-pd*(4*k+5)

def endpoint(a,degenerate=False):
 assert A<=a<=N
 return max(h for h in range(201,3850) if slack(a,131071+h,degenerate)>0)

def cert(degenerate=False):
 L,g,r,q,pc,pd=parameters(degenerate)
 n,d,h,co=data(L)
 assert 2*pc+pd>=r*n*g
 def orders(*q):
    return [v[0] for v in polar(S,pv,ex,q)[2]]
 cs=orders((C,3,1))
 ds=orders((D,1,1))
 ts=orders((B,2,1),(C,1,4),(D,0,10))
 vs=orders((C,1,1),(D,0,3))
 if degenerate:
    eq=identities+[((D,1,1),),((B,2,1),(C,1,4),(D,0,10))]
    vs=[v[0] for v in polar(S,pivots(S,8,eq),clean_eq(S,eq),((C,1,1),(D,0,3)))[2]]
    ts=vs
 for m in (0,1):
    v=list(zip(cs,ds)) if m else [(min(y,z),y) for y,z in zip(ts,vs)]
    print("Aligned",m,v)
    for s,(x,y) in enumerate(v):
        assert r*data(L-g*m)[3][s]<=q+pc*x+pd*y,(m,s,x,y)
 for a in SCORES:
    top=endpoint(a,degenerate)
    print(a,top,slack(a,131071+top,degenerate),slack(a,K,degenerate))

if __name__=='__main__':
 for w,r in rels:check_rel(w,r)
 cert()
 cert(True)

def flat():
 eq=identities+[((D,1,1),),((C,3,1),),((C,2,1),)]
 def order(q):
    return [v[0] for v in polar(S,pivots(S,8,eq),clean_eq(S,eq),q)[2]]
 m0=((B,2,3),(C,1,2))
 j0=((B,1,3),(C,0,4))
 vm=order(m0)
 vp=order(((C,1,1),(D,0,3)))
 vd=order(((D,0,1),))
 assert all(i<=2+x+y for i,(x,y) in enumerate(zip(vm,vd)))
 assert all(i<=2+2*max(x,y) for i,(x,y) in enumerate(zip(vp,vd)))
 bound=2*N+2*(5*K+5)
 assert bound<=pair.cutoff(K,A)
 # Substitute B2=-2C1/3 in the weight ten equation, multiplied by three.
 assert (-2+6,-24+144,324)==(4,4*(3+27),4*3*27)
 print("Flat second root",vp,vd,vm,bound)
 eq+=[((D,0,1),),((C,1,1),)]
 assert all(i<=2+2*x for i,x in enumerate(order(m0)))
 eq[-1]=((B,2,1),(C,1,2))
 vm,vj=order(m0),order(j0)
 H,g,q,b=1872,54,505778925883,59085493379
 n,r,fee,_=data(H)
 fee=max(fee,data(H-g)[2])
 for m in (0,1):
    for i,(x,y) in enumerate(zip(vm,vj)):
        assert data(H-g*m)[3][i]<=q+b*(x if m else max(x,y))
 value=n*(H*A-g*(K+5))-r*K-fee-N*q-b*(5*K+5)
 assert value>0
 print("Flat final M0 test",vm,vj,value)

 eq=eq[:-2]+[m0,j0,((C,1,1),(D,0,3)),((B,2,1),(D,0,-2))]
 vd,vc,vb=(order(((q,0,1),)) for q in (D,C,B))
 print("Flat discriminant data",vd,vc,vb)
 assert all(2*i<=8+min(z+y,2*x) for i,(x,y,z) in enumerate(zip(vc,vb,vd)))
 assert 8*N+12*K+10<=2*pair.cutoff(K,A)
 assert all(i<=3+a for i,a in enumerate(vb))
 assert 3*N+7*K+5<=pair.cutoff(K,A)
 assert 9*2==2*3**2
 H,g,r,q,b,j=parameters(2)
 assert r==1 and j==0 and 2*b>=g*data(H)[0]
 for m in (0,1):
    for i,x in enumerate(vd if m else vb):
        assert data(H-m*g)[3][i]<=q+b*x
 for a in SCORES:
    top=endpoint(a,2)
    print("Flat nonzero D",a,top,slack(a,131071+top,2),slack(a,K,2))

if __name__=="__main__":flat()

def center_checks():
 # Exhaust a grid larger than the individual degrees in c,d,z,D.
 from itertools import product
 p3=pow(3,-1,P)
 for c,d,z,D0 in product(range(6),repeat=4):
    c2=3*c*z-3*d
    c1=c2*z-3*D0
    b2=2*D0-4*(c2+2*d)*z
    assert 3*c*(b2-2*D0)+4*(c2+2*d)*(c2+3*d)==0
    assert 3*c*(c1+3*D0)==c2*(c2+3*d)
    t=b2+4*c1+10*D0
    assert t==-8*d*z and 8*(c1+3*D0)-3*t==24*c*z*z
    if not z:
        for b0,b1,c0 in product(range(3),repeat=3):
            vals=dict(B0=b0,B1=b1,B2=b2,C0=c0,C1=c1,C2=c2,C3=c,D0=D0,D1=d)
            assert sum(v*vals[i]*vals[j] for v,i,j in rels[-1][1])==3*(c*b0-d*(b1+10*c0))
 assert [x for x in (-3,0) if 4*(x+2)*(x+3)%P==0]==[-3]
 assert (4*(0+2)*(0+3))%P
 assert (6*p3)%P==2
 print("Quadratic polar center identities verified")

if __name__=="__main__":center_checks()

def flat_checks():
 # Check the restrictions as formal quadratic forms, including every scalar.
 from itertools import combinations_with_replacement
 def evaluate(row,v):
    return sum(m*v[l]*v[r] for m,l,r in row)
 names=sorted({k for w,row in rels for m,l,r in row for k in (l,r)})
 for i,j in combinations_with_replacement(names,2):
    v={k:int(k==i)+int(k==j) for k in names}
    v.update(C3=0,C2=0,D1=0)
    m0=3*v["B2"]+2*v["C1"]
    j0=3*v["B1"]+4*v["C0"]
    assert evaluate(rels[0][1],v)==21*(4*v["F8"]*j0-v["F7"]*m0)
    assert evaluate(rels[1][1],v)==15*v["G5"]*j0-6*v["G4"]*m0
    v["C1"]*=3
    v["B2"]=-2*v["C1"]//3
    assert 3*evaluate(rels[-1][1],v)==4*(v["C1"]+3*v["D0"])*(v["C1"]+27*v["D0"])
 assert (15,4*6)==(3*5,3*8)
 assert P>27
 print("Flat reductions verified")

if __name__=="__main__":flat_checks()

def fork():
 eq=identities+[((C,3,1),),((C,2,1),(D,1,3))]
 a=((B,2,3),(C,1,4),(D,0,6))
 b=((B,2,1),(C,1,2),(D,0,6))
 def order(q):
    return [v[0] for v in polar(S,pivots(S,8,eq),clean_eq(S,eq),q)[2]]
 va,vb=order(a),order(b)
 assert all(i<=2+x+y for i,(x,y) in enumerate(zip(va,vb)))
 assert 2*N+10*K+10<=pair.cutoff(K,A)
 assert 3*6-4*6+6==6-2*6+6==0
 for x in range(3):
    for y in range(3):
        # Three times the degree ten row, excluding the d term.
        def part(t):
            return t*(x+12*y)+3*(2*x*x+48*x*y+108*y*y)
        assert part(-4*x-6*y)==2*(x+3*y)*(x+42*y)
        assert part(-6*x-18*y)==54*y*(x+2*y)
 print("Vanishing C3 alternatives",va,vb)

if __name__=="__main__":fork()

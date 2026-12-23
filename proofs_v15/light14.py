"""Center reductions when C3 vanishes and D1 does not."""
from math import comb
from functools import cache
from flags import N,A,K,P
from nonic import pivots
from nine import reduce_row
from polar14 import S,identities,cod,norm,ins,mm,F,B,C,D,G
from tune14 import cutoff
X=((B,2,3),(C,1,4),(D,0,6))
Y=((B,2,1),(C,1,2),(D,0,6))
H=((F,6,1),(G,5,1))
EQ=identities+[((C,3,1),),((C,2,1),(D,1,3))]
ROOT=(((C,1,1),(D,0,3)),((D,0,1),))
FORK=(X,Y)
NEW=(
 ((9,'B1','D1'),(-2,'C1','C1'),(18,'D0','D0')),
 ((1,'B1','D1'),(4,'C1','D0'),(18,'D0','D0')),
)
BOTH=((1,'C0','D1'),(-1,'C1','D0'),(-3,'D0','D0'))
def unpack(tag):
 return cod[tag[0]],int(tag[1])
def at(tag):
 q,i=unpack(tag)
 return ((q,i,1),)

def products(pv,row,w=10):
 @cache
 def form(tag,s):
    q,j=unpack(tag)
    out={}
    for i in range(j,S[q]+1):
        for a in range(s):
            for m,c in norm({(a,i,*q):1},pv[s]).items():
                ins(out,(a,i-j,(m,)),c*comb(i,j))
    return out
 def wt(tag):
    q,j=unpack(tag)
    return 10-sum(q)-j
 vals=[]
 for s in range(9):
    out={}
    for k,i,j in row:
        assert wt(i)+wt(j)==w
        for v,x in mm(form(i,s),form(j,s),s).items():
            ins(out,v,x*k)
    vals.append(min((v[0] for v in out),default=s))
 assert all(s<=7-w//2+v for s,v in enumerate(vals))
 assert 2*N+10*K+10<=cutoff(K,A)
 return vals

CHAINS=(
 (
   ('B0',(4, 10, 3, 0, 0, 1, 3)),
   ('F0',(3, 6, 5, 0, 0, 2, 1)),
   ('G0',(2, 8, 1, 0, 2, 1, 1)),
   ('F1',(5, 15, 5, 0, 0, 5, 2)),
   ('G1',(3, 13, 0, 0, 3, 3, 2)),
   ('F2',(2, 10, 0, 0, 1, 1, 1)),
   ('B2',(1, 4, 0, 3, 1, 1, 0)),
 ),
 (
   ('B0',(1, 3, 0, 0, 1, 1)),
   ('F0',(2, 6, 2, 0, 1, 1)),
   ('F1',(5, 25, 0, 0, 7, 3)),
   ('G0',(5, 25, 0, 0, 7, 3)),
   ('B2',(1, 2, 0, 3, 1, 1)),
   ('F3',(1, 4, 0, 0, 1, 1)),
   ('G2',(1, 4, 0, 0, 1, 1)),
   ('F2',(4, 12, 0, 0, 3, 5)),
   ('G1',(1, 3, 0, 0, 1, 1)),
   ('F5',(1, 2, 0, 4, 1, 1)),
   ('G4',(1, 2, 0, 2, 0, 2)),
   ('B3',(1, 1, 0, 7, 2, 0)),
 ),
 (
   ('B0',(4, 10, 3, 0, 0, 1, 3)),
   ('B2',(1, 4, 0, 0, 0, 1, 1)),
   ('F0',(2, 3, 3, 0, 0, 1, 1)),
   ('G2',(4, 15, 2, 0, 3, 1, 3)),
   ('F3',(4, 9, 5, 0, 0, 1, 3)),
   ('G0',(4, 14, 1, 0, 6, 1, 3)),
   ('F1',(7, 17, 6, 0, 0, 7, 4)),
   ('G1',(1, 3, 0, 0, 1, 1, 1)),
   ('F2',(4, 16, 0, 0, 2, 1, 3)),
   ('B3',(1, 3, 0, 4, 1, 1, 0)),
 ),
 (
   ('B0',(1, 3, 0, 0, 1, 1)),
   ('G2',(4, 18, 1, 0, 4, 3)),
   ('G0',(4, 9, 4, 0, 4, 3)),
   ('B2',(2, 4, 0, 3, 1, 3)),
   ('F3',(6, 12, 8, 0, 0, 5)),
   ('F0',(3, 6, 3, 0, 1, 2)),
   ('G1',(4, 12, 0, 0, 7, 5)),
   ('F2',(10, 40, 0, 0, 7, 8)),
   ('F1',(1, 3, 0, 0, 1, 1)),
   ('F5',(1, 2, 0, 4, 1, 1)),
   ('G4',(1, 2, 0, 2, 0, 2)),
   ('B3',(1, 1, 0, 7, 2, 0)),
 ),
)

def probe(a,m,pol):
 return {(a,i,*q):c*comb(i,j)*pow(m,i-j)%P for q,j,c in pol
         for i in range(j,S[q]+1) if m or i==j}

def run_chain(pv,fork,double):
 prior=[ROOT[fork],H,at('B1'),at('C0')]
 if double:prior.append(at('F7'))
 maximum=0
 rows=CHAINS[2*fork+double]
 for step,(trial,values) in enumerate(rows):
    b,a,*mult=values
    assert b>0 and min(a,*mult)>=0
    q,j=unpack(trial)
    assert trial!='F7'
    tests=[at('D1'),None,at('F8')]
    caps=[4*K+5,K+5+N-A,5]
    if not double:
        tests.append(at('F7'))
        caps.append(K+10)
    tests.append(at(trial))
    caps.append((10-sum(q)-j)*(K+5)+5)
    assert len(mult)==len(caps)
    assert bool(mult[-1])==(step<len(rows)-1)
    for m in (0,1):
        for s in range(9):
            pp=pv[s].copy()
            for pol in prior:
                for r in range(s):
                    row=reduce_row(probe(r,m,pol),pp)
                    if row:
                        v=max(row)
                        inv=pow(row[v],-1,P)
                        pp[v]={k:c*inv%P for k,c in row.items()}
            def order(pol):
                if pol is None:return 1-m
                return next((r for r in range(s) if reduce_row(probe(r,m,pol),pp)),s)
            assert b*s<=a+sum(v*order(pol) for v,pol in zip(mult,tests))
    bound=40+(a*N+sum(c*v for c,v in zip(caps,mult)))//b
    assert bound<=cutoff(K,A)
    maximum=max(bound,maximum)
    prior.append(at(trial))
 return maximum

def check():
 from itertools import product
 from polar14 import rels
 for q,top in S.items():
    for r in product(*(range(n+1) for n in q)):
        assert S[r]>=top
 for pol in EQ+list(FORK)+list(ROOT)+[H]:
    assert len({sum(q)+j for q,j,c in pol})==1
    assert all(z+2*e+3*w==5 for (z,e,w),j,c in pol)
 assert P>28 and cutoff(K,A)>=1877455
 # Verify the reduced weight-six form on all sums of basis vectors.
 row=rels[0][1]
 names={a for c,i,j in row for a in (i,j)}
 for i,j in product(names,repeat=2):
    v={k:int(k==i)+int(k==j) for k in names}
    v["C3"]=0
    v["C2"]=-3*v["D1"]
    rhs=18*v["D1"]*(v["F6"]+v["G5"])-21*v["F7"]*(3*v["B2"]+2*v["C1"])+84*v["F8"]*(3*v["B1"]+4*v["C0"])
    assert sum(c*v[a]*v[b] for c,a,b in row)==rhs
 for i,eq in enumerate(FORK):
    pv=pivots(S,8,EQ+[eq])
    print('Quadratic valuations',i+1,products(pv,BOTH),products(pv,NEW[i]))
    if i:
        print("Low row",products(pv,((1,"F7","C1"),(6,"F7","D0"),(4,"F8","B1"),(8,"F8","C0")),6))
    for double in (0,1):
        print('Fork, double, largest cap',i+1,double,run_chain(pv,i,double))

if __name__=='__main__':check()

"""Paired physical degree slices. Every inequality is integral."""
from functools import cache
from enhance import fast, brute
from flags import N,K,A,LIMIT
from weighted import price
from prices import zero

BOX12=(900,335,230,380,685)
CUTOFF={2:1666000,3:1658000,4:1635000}
STRONG=1666000
H5=1669300
R7=1608000

def cost12(k,agreement):
 return zero(9,k,agreement)+price(9,(900,380,0,0),k,agreement,1)+18

def shape(q,d,r,p):
 # sum_{1<=i<=r} (#e=max(i,2i+p)..min(q,d-i))
 if q<=0 or r<=0 or d<=0 or q<=p+1:return 0
 if p>=-1:
  l=min(r,(d-p)//3,(q-p)//2)
  if l<=0:return 0
  z=min(l,max(0,d-q))
  return l*(d-p+1)-3*l*(l+1)//2+z*(q-d)+z*(z+1)//2
 if p<=-r:
  l=min(r,d//2,q)
  z=min(l,max(0,d-q))
  return l*(d+1)-l*(l+1)+z*(q-d)+z*(z+1)//2
 l=min(-p,d//2,q)
 z=min(l,max(0,d-q))
 S=l*(d+1)-l*(l+1)+z*(q-d)+z*(z+1)//2
 l=min(r,(d-p)//3,(q-p)//2)
 if l<=-p:return S
 z=min(l,max(-p,d-q))
 return S+(l+p)*(d-p+1)-3*(l*(l+1)-p*(p-1))//2+(z+p)*(q-d)+(z*(z+1)-p*(p-1))//2

@cache
def corr(b,HR,CR,R,pt,pv,pb,nu,D,H,C,T,L):
 total=full=0
 count=0
 for t in range(H+1):
  c=min(C,T-t)
  for v in range(min(t,c)+1):
   h=min(v,c-v)
   p=T-H-2*h
   if h<1:continue
   q1=2*t-2*v+H-T+2*h
   q2=2*c-2*v+H-T
   q3=t-v
   q4=c-v-h
   if min(q1,q2,q3)<=max(0,p+1):continue
   d=D+1-L-T+2*t+v-h
   a=t-pt
   z=v-pv
   rcut=0
   if 0<=z<=a<=H-HR:
    c0=min(C-CR,T-R-a)
    rcut=min(z,c0-z,h)
    if rcut>0:
     # shift r unchanged, j0=h0-r
     hh=min(z,c0-z)
     j=hh-h
     sh=pt+pb-R+j
     b1=2*(a-z)+H-HR-T+R+2*hh+sh
     b2=2*(c0-z)+H-HR-T+R+sh
     b3=a-z+sh
     b4=c0-z-hh+sh
   for r in range(1,h+1):
    q=min(q1-2*r,q2,q3,q4+r)
    if q<=max(0,p+1):continue
    count+=1
    w=d+2*r
    delta=shape(q,w,r,p)
    full+=delta
    if r<=rcut:
     qc=min(b1-2*r,b2,b3,b4+r)
     assert qc<=q,(b,HR,CR,R,t,v,r,q,qc)
     if qc==q and w-q>nu+r:continue
     delta-=shape(qc,w-nu,r,p)
    assert delta>=0
    total+=delta
 return total,full

def shifts(H,c,R):
 # Z,E,W powers
 if c==4:return 0,0,2
 if H==2:return 0,1,1
 return 1,2,0

@cache
def correction(b,H,c,R,box=BOX12):
 z,e,w=shifts(H,c,R)
 assert z+e+w<=H and e+2*w<=c and z+2*e+3*w<=R and b>=z+e+w
 D,B,C,T,L=box
 assert L>=2*B+b and D>=B+b
 return corr(b,H,c,R,e+w,w,z+2*e+3*w,b-z-e-w,*box)

@cache
def rank(box):
 return fast(*box)

def target(H,c,R):
 b=9
 D,B,C,T,L=BOX12
 # The least actual cofactor caps in each group bound the correction.
 worst=6 if c==4 else (2 if H==2 else 5)
 extra,full=correction(b,worst,max(3,c),R)
 n,d,j,_=rank(BOX12)
 m,f,u,sigma=rank((D-b,B-H,C-c,T-R,L-6))
 n-=m
 d-=f+b*m
 assert min(n,d,sigma)>0
 gap=n*A*L-d*K-N*(j-u+extra)-12*(full-extra)
 value=6*N+(gap-1)//sigma-48*b
 assert 0<gap-(value+48*b-6*N)*sigma<=sigma
 return value,extra

def controls():
 for p in range(-8,9):
  for r in range(8):
   for q in range(8):
    for d in range(1,13):
     assert shape(q,d,r,p)==sum(max(0,min(q,d-i)-max(i,2*i+p)+1) for i in range(1,r+1))
 for L in range(11,15):
  box=(8,4,3,6,L)
  up=fast(*box)[2]+correction(3,3,2,5,box)[0]
  j=brute(*box)[2]
  for s in range(4):
   co=(5,1,1,1,L-s)
   assert j-brute(*co)[2]<=up-fast(*co)[2]
 print('PAIRED_CONTROLS_OK')

def check():
 controls()
 cost=cost12(K,A)
 assert cost==54438482075537103<LIMIT
 print('Paired bound, slack',cost,LIMIT-cost)
 for c,R in [(4,7),(4,6),(3,5),(2,5)]:
  for H in range(max(2,R-c),min(6,R)+1):
   v,extra=target(H,c,R)
   assert v>=(R7 if R==7 else CUTOFF[c])
   if c==3 and H>=3:assert v>=STRONG
   if c==3 and H==5:assert v>=H5
   print('H c R, correction, capped limit',H,c,R,extra,v,flush=True)
 print('PAIRED_RANK_OK')

if __name__=='__main__':check()

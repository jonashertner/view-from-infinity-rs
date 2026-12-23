from functools import cache
from rank12 import N,K,A,LIMIT,price,zero
from rankplus import S
CUTOFF = {5:1869000,6:1862500,7:1847500,8:1841000,9:1826000,10:1819500,11:1804500,12:1798000}
PRICE=106112503129385854

def stride(a,q):
 for j in range(q,len(a)):
  a[j]+=a[j-q]

@cache
def ranks(D,T):
 off=8*T+12
 span=D+2*off
 U2,U4,B1,B2,B4=([0]*span for _ in range(5))
 n=d=0
 for t in range(T+1):
  c=T-t
  g=D+1-t
  for v in range(min(t,c)+1):
   h=min(v,c-v)
   n+=(h+1)*g
   d+=(h+1)*g*(D+t)//2
   for lo,hi,z,p,U,B,F in ((0,min(h,c-t),0,2,U4,B4,B2),(max(0,c-t+1),h,c-t,1,U2,B2,B1)):
    if hi<lo:continue
    i=off+3*v+h-2*z-2*p*hi+1
    u=T-2*t+v-z-p*hi
    j=i+g-u
    a=hi-lo+1
    B[i]+=1
    B[i+2*p*a]-=1
    F[j]-=1
    F[j+p*a]+=1
    U[i]+=u
    U[i+2*p]+=p-u
    U[i+2*p*a]-=u+p*a
    U[i+2*p*(a+1)]+=u+p*(a-1)
 for arr,p in [(B1,1),(B2,2),(B4,4),(U2,2),(U4,4),(U2,2),(U4,4)]:
  stride(arr,p)
 s=sl=k=0
 vals=[]
 for j in range(span):
  s+=B1[j]+B2[j]+B4[j]
  sl+=s+U2[j]+U4[j]
  k+=sl
  if j>=off:vals.append((n,d,k,sl))
 assert vals[0][2:]==(0,0) and sl==n and s==0
 return vals

def rank(box):
 D,H,C,T,L=box
 assert H==C==T and 0<=L<=D+4*T
 return ranks(D,T)[L]

def emit(vecs,h,q,l,E):
 if h<=0 or q<=0:return
 A1,A2,B1,B2=vecs
 a=max(0,h-q)
 m=max(0,min(h,q-l))
 A2[E]+=h-a
 A2[E+2]+=a-h
 A2[E+2*(h+1)]+=1
 A2[E+2*(a+1)]-=1
 j=E-l-1
 A1[j]-=m
 A1[j+1]+=m+1
 A1[j+m+1]-=1
 j=E-q-1
 B1[j+m]+=1
 B1[j+2*m]-=1
 B1[j+h+a]-=1
 B1[j+2*h]+=1
 B2[j+2*m]+=1
 B2[j+2*h]-=1
 B2[E-1]-=1
 B2[E-1+2*a]+=1

@cache
def profile(T,u,z):
 off=8*T+12
 span=off*2
 A1,A2,B1,B2=vecs=tuple([0]*span for _ in range(4))
 for t in range(T+1):
  c=T-t
  for v in range(1,min(t,c)):
   h=min(v,c-v)
   q=t-v
   if q<u+z:continue
   hh=min(v,c-u-v)
   emit(vecs,hh,q-z+hh-h,c-v-h,off-T+2*t+v-h)
 for ar,p in ((A1,1),(A2,2),(A1,1),(A2,2),(B1,1),(B2,2)):
  stride(ar,p)
 s=s1=s2=0
 for j in range(span-1,-1,-1):
  s+=B1[j]+B2[j]
  s1+=A1[j]+A2[j]+s
  s2+=s1
  A1[j]=s2
 assert s==0 and s1==0
 return A1

def sample(T,u,z,x):
 ar=profile(T,u,z)
 return ar[min(len(ar)-1,max(0,len(ar)//2+x))]

@cache
def diff(b,R,D,T,L,site=0):
 assert D>=T+2*b+2 and 5<=R<=min(T,12) and b>=R//2
 u,z=divmod(R,2)
 assert 0<=site<=b
 delta=max(0,b-u+z-site)
 full=sample(T,0,0,L-D-1)
 basic=full-sample(T,u,z,L-D-1+delta)+sample(T,u,z,L-T-b)
 assert 0<=basic<=full
 return basic,full
def solve(b,R,D,T,L):
 U=b-3
 extra,full=diff(b,R,D,T,L)
 n,d,j,_=rank((D,T,T,T,L))
 m,f,r,sigma=rank((D-b,T-R,T-R,T-R,L-U))
 assert n>m and d>f+b*m and sigma>0
 gap=(n-m)*A*L-(d-f-b*m)*K-N*(j-r+extra)-12*(full-extra)
 value=U*N+(gap-1)//sigma-48*b
 cost=zero(b,K,A)+price(b,(D,T,0,0),K,A,1)+18
 print(b,R,D,T,L,'Cutoff',value,'cost',cost,flush=True)
 return value

def slow(b,R,D,T,L,site=0):
 extra=full=0
 u,z=divmod(R,2)
 for t in range(T+1):
  c=T-t
  for v in range(1,min(t,c)):
   h=min(v,c-v)
   q=t-v
   l=c-v-h
   d=D+1-L-T+2*t+v-h
   plus=S(h,q,l,d)
   full+=plus
   hh=min(v,c-u-v)
   qc=q-z+hh-h
   minus=0 if q<u+z else S(hh,qc,l,d-max(0,b-u+z-site))-S(hh,qc,l,d-D-1+T+b)
   assert 0<=minus<=plus
   extra+=plus-minus
 return extra,full

WIDEPRICE=170036288967598322
WIDECUT={5:1872772,6:1866162}

def envelope(R):
 b,D,T,L=10,2400,1032,1830
 slope={5:40834936047,6:40760270955}[R]
 n,d,j,_=rank((D,T,T,T,L))
 m,f,r,sigma=rank((D-b,T-R,T-R,T-R,L))
 assert n>m and d>f+b*m and sigma>0 and slope>0
 values=[]
 for s in range(b+1):
  extra,full=diff(b,R,D,T,L,s)
  r=rank((D-b,T-R,T-R,T-R,L-s))[2]
  values.append(j-r+extra-slope*s)
 debit=max(values)
 fee=12*full+48*b*sigma
 for s,y in enumerate(values):
  assert y<=debit
 for a,expected in zip((178469,178740,178759,178779,178808),
          ((1872772,1886028,1886957,1887935,1889354) if R==5 else
           (1866162,1881339,1882403,1883523,1885147))):
  gap=(n-m)*a*L-(d-f-b*m)*K-N*debit-fee
  assert (gap-1)//slope==expected>=WIDECUT[R]
  print('Envelope R A sufficient limit price',R,a,expected,WIDEPRICE)

def check():
 from enhance import fast
 for T in (12,17,23,30):
  D=2*T+24
  for L in range(0,D+4*T+1,3):
   box=D,T,T,T,L
   assert fast(*box)==rank(box)
   for R in range(5,13):
    assert slow(10,R,D,T,L)==diff(10,R,D,T,L)
    s=L%11
    assert slow(10,R,D,T,L,s)==diff(10,R,D,T,L,s)
    u,z=divmod(R,2)
    for s in range(11):
     for a in (T+10,D-10+u-z):
      ac=a-s-u+z
      assert T-R<=ac<=D-10
      assert (L+17-a)-((L-s)+(17-2*u)-ac)==u+z
     for t in range(u+z,T+1):
      for v in range(min(t-u-z,T-t-u)+1):
       h=min(v,T-t-v)
       hh=min(v,T-t-u-v)
       for r in (0,hh):
        uc=T-R-v+min(T-R-2*(t-u-z),hh-r)
        assert uc+2*u+t-T-h+r==min(t-v-z+hh-h,T-t-v-h+r)
        assert uc+2*u<=T-v+min(T-2*t,h-r)
 print('Lower rank, correction and paired grade checks OK')
 assert PRICE==zero(10,K,A)+price(10,(1500,635,0,0),K,A,1)+18<LIMIT
 vals=(1869226,1862592,1847744,1841119,1826216,1819594,1804628,1798005)
 for R,v in enumerate(vals,5):
  assert solve(10,R,1500,635,1145)==v>=CUTOFF[R]
 assert WIDEPRICE==zero(10,K,A)+price(10,(2400,1032,0,0),K,A,1)+18<LIMIT
 for R in (5,6):envelope(R)
 print('RANK13_EXACT_OK')

if __name__=='__main__':check()

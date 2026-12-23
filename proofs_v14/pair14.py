"""Exact high homogeneous ranks in two caps."""
from functools import cache
from collections import Counter
from rank13 import ranks, sample, N, K, A, zero, price, LIMIT

@cache
def profile(T):
 # Accumulate by two integer indices, n and n+weight.
 nvec={s:[0]*(3*T+20) for s in (0,3,5,9)}
 vvec={s:[0]*(3*T+20) for s in (3,6,8,12)}
 for h in range(T//3+1):
  for j in range((T-3*h)//2+1):
   m=T-3*h-2*j
   z=j-m
   for r in range(min(3,m+1)):
    # i = 3a+r. Upper envelope with slopes 0,3,5,9.
    end=(m-r)//3+1
    b=r+(z+1)//2
    c=2*r+z
    d=3*r+z-m
    lo=0
    for s,x,stop in (
       (0,0,min((-b)//3,(-c)//5,(-d)//9)+1),
       (3,b,min((b-c)//2,(b-d)//6)+1),
       (5,c,(c-d)//4+1),
       (9,d,end)):
     hi=min(end,stop)
     if hi<=lo:continue
     u=h+s*lo+x
     v=u+3*lo+r+2*j+3*h
     assert 0<=u<=T and v<=2*T
     if s:
      nvec[s][u]+=1
      nvec[s][u+s*(hi-lo)]-=1
     else:
      nvec[0][u]+=hi-lo
     vvec[s+3][v]+=1
     vvec[s+3][v+(s+3)*(hi-lo)]-=1
     lo=hi
     if lo==end:break
    assert lo==end
 def unpack(data):
  tot=[0]*(3*T+20)
  for s,ar in data.items():
   if s:
    for i in range(s,len(ar)):ar[i]+=ar[i-s]
   for i,x in enumerate(ar):tot[i]+=x
  return tot
 freq,wt=unpack(nvec),unpack(vvec)
 raw=[sum((T-j-3*i)//2+1 for i in range((T-j)//3+1)) for j in range(T+1)]
 assert freq[:T+1]==raw and not any(freq[T+1:])
 assert min(wt)>=0 and not any(wt[2*T+1:]) and sum(wt)==sum(raw)
 return wt[:2*T+1]

def high(D,T,L):
 def tri(x):
  return x*(x+1)//2 if x>0 else 0
 return sum(c*(tri(L-w)-tri(L-w-D+T-1)) for w,c in enumerate(profile(T)))

def box(D,T,L):
 assert D>=T and L>=0
 n,d,_,_=ranks(D,T)[L]
 low=ranks(T-1,T)[L][2]
 return n,d,low+high(D,T,L)

D,T,L=2400,1020,1817
PRICE=169444858412425963
SUB,DEG,J,H,STEP,EXTRA=1065996921,1300783611380,29647225191295,29004486739462,39274299661,93194031

def cutoff(k,a):
 assert 131272<=k<=K and A<=a<=N
 return 7*N-200+(SUB*a*L-DEG*k-N*(J+EXTRA-H)-1)//STEP

def initial():
 from flags import P
 def add(*args):
  z=Counter()
  for a in args:z.update(a)
  return {i:c%P for i,c in z.items() if c%P}
 def neg(a):
  return {i:-c for i,c in a.items()}
 def mul(a,b):
  val=Counter()
  for (i,j,h),c in a.items():
   for (u,v,r),d in b.items():
    if i+u+2*(j+v)+3*(h+r)<=3:val[i+u,j+v,h+r]+=c*d
  return add(val)
 one={(0,0,0):1}
 e={(1,0,0):1}
 w={(0,1,0):1}
 eta={(0,0,1):1}
 y=add(e,neg(w),eta)
 x=add(one,neg(y),mul(y,y),neg(mul(mul(y,y),y)))
 assert mul(add(one,y),x)==one
 q=add(x,neg(one))
 u=mul(e,mul(x,x))
 v=mul(w,mul(x,mul(x,x)))
 B=add(q,u)
 rows=(q,u,B,v,add(B,neg(v),neg(mul(q,u))),add(mul(B,u),mul(q,v)))
 def order(index):
  i,j,h=index
  return i+2*j+3*h,-h,-j
 expected=((1,0,0),)*2+((0,1,0),)*2+((0,0,1),(3,0,0))
 assert tuple(min(a,key=order) for a in rows)==expected

def check():
 initial()
 for t in range(2,37):
  counts=Counter()
  for h in range(t//3+1):
   for j in range((t-3*h)//2+1):
    m=t-3*h-2*j
    for i in range(m+1):
     w=i+2*j+3*h
     d=2*i+3*j+4*h-t
     f=max(h,d-min(i//3,m-i),(d+h+1)//2)
     assert f==min(max(h+r,d-r) for r in range(min(i//3,m-i)+1))
     counts[w+f]+=1
  assert all(counts[i]==v for i,v in enumerate(profile(t)))
 n,d,jj=box(D,T,L)
 m,f,hh=box(D-10,T-5,L-7)
 gg=box(D-10,T-5,L-8)[2]
 extra=sample(T,0,0,L-T)
 assert (n-m,d-f-10*m,jj,hh,hh-gg,extra)==(SUB,DEG,J,H,STEP,EXTRA)
 assert PRICE==zero(10,K,A)+price(10,(D,T,0,0),K,A,1)+18<LIMIT
 print('D T L price',D,T,L,PRICE)
 print('n d J H step low_extra',SUB,DEG,J,H,STEP,EXTRA)
 for a,v in zip((178469,178740,178759,178779,178808),(1877160,1890525,1891462,1892448,1893878)):
  assert cutoff(K,a)==v
  print('agreement cutoff',a,v)
 print('PAIR14_EXACT_OK')


@cache
def hx(t):
 from itertools import accumulate
 return list(accumulate(accumulate(accumulate(profile(t)+[0]*1800))))

def total(t,d,l):
 low=ranks(t-1,t)[l][2]
 r=hx(t)
 return low+r[l-1]-(r[l-1-(d-t+1)] if l-1>=d-t+1 else 0)

def wide(b,R,l):
 d,t=800,344
 n,p,_,_=ranks(d,t)[l]
 m,f,_,_=ranks(d,t-R)[l]
 z=ranks(d+1,t-R)[l][0]-m
 m-=z*b
 f-=z*(b*d-b*(b-1)//2)
 j=total(t,d,l)+sample(t,0,0,l-t)
 s=7*b//10
 h=total(t-R,d-b,l-s)
 sigma=h-total(t-R,d-b,l-s-1)
 assert min(sigma,n-m,p-f-b*m)>0
 return s*N-4*R*b+((n-m)*A*l-(p-f-b*m)*K-N*(j-h)-1)//sigma

def wider():
 from wider13 import cost
 print('b raw_H0 max_price then limits R=3,...,12')
 for b in range(11,31):
  vals=[]
  fees=[]
  for r in range(3,13):
   v,l=max((wide(b,r,l),l) for l in range(580,645))
   vals.append(v)
   fees.append(min(cost(b,r,a) for a in range(10)))
   assert total(344-r,800-b,l)==ranks(343-r,344-r)[l][2]+high(800-b,344-r,l)
  assert min(vals)>0 and max(fees)<LIMIT
  print(b,b-min(vals)//N,max(fees),*vals)
 print('WIDER14_EXACT_OK')

if __name__=='__main__':
 check()
 wider()

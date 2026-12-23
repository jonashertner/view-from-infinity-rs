"""Two wider total caps sharing one exact derivative profile."""
from pair14 import A,N,K,LIMIT,profile,total,ranks,sample,high
from wider13 import cost

T=2250
PRICE=40251872497357639
ROWS=(
 (5270,4015,11385045021,30487989671210,1545250210333515,1529981317934681,935580766934,4391423818),
 (5304,4033,11456827555,30867539819735,1562457278392608,1547047221123177,941582047982,3638678264)
)

def counts(d,t):
 n,p=ranks(t-1,t)[0][:2]
 layer=sum(profile(t))
 copies=d+1-t
 assert copies>=1
 return n+copies*layer,p+copies*layer*(d+t)//2

def cutoff(k,a):
 assert 131272<=k<=K and A<=a<=N
 return max(7*N-200+(n*a*l-f*k-N*(j+e-h)-1)//s for d,l,n,f,j,h,s,e in ROWS)

def check():
 from pair14 import cutoff as smaller
 prices=[]
 for d,l,n,f,j,h,s,e in ROWS:
  col,deg=counts(d,T)
  rem,old=counts(d-10,T-5)
  assert col-rem==n>0 and deg-old-10*rem==f>0
  assert j==total(T,d,l)
  assert h==total(T-5,d-10,l-7)
  assert s==h-total(T-5,d-10,l-8)>0
  assert e==sample(T,0,0,l-T)
  for a,b,x in ((d,T,l),(d-10,T-5,l-7),(d-10,T-5,l-8)):
   assert total(b,a,x)==ranks(b-1,b)[x][2]+high(a,b,x)
  prices.append(cost(10,5,6,d,T))
  print('D T L price',d,T,l,prices[-1])
  print('n d J H step extra',n,f,j,h,s,e)
 assert max(prices)==PRICE<LIMIT
 for a,v in zip((178469,178740,178759,178779,178808),(1878363,1891621,1892553,1893534,1894958)):
  assert cutoff(K,a)==v>smaller(K,a)
  print('agreement cutoff',a,v)
 print('TUNE14_EXACT_OK')

if __name__=='__main__':check()

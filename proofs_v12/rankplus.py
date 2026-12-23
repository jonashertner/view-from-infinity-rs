from rank12 import rank, N,K,A,LIMIT,price,zero

def tri_sum(a,b,p,x):
 # sum Tri(max(0,x+p*j)) in [a,b)
 if p==0:return max(0,b-a)*max(0,x)*max(0,x+1)//2
 a=max(a,(-x)//p+1)
 if a>=b:return 0
 return ((b-a)*x*(x+1)+p*(2*x+1)*(a+b-1)*(b-a)//2+p*p*((b-1)*b*(2*b-1)-(a-1)*a*(2*a-1))//6)//2

def S(h,q,l,d):
 if h<=0 or q<=0 or l+h<=0 or d+2*h<=1:return 0
 A=max(0,-l,-(d//2))
 B=min(h,max(A,l-d))
 total=0
 for u,v,x,p in ((A,B,d,2),(B,h,l,1)):
  if v<=u:continue
  w=min(v,max(u,h-q))
  if w>u:total+=q*((w-u)*(1+x)+p*(w-u)*(u+w-1)//2)-tri_sum(u,w,p,x)+tri_sum(u,w,p,x-q)
  if v>w:
   n=v-w
   t=(w+v-1)*n//2
   s=((v-1)*v*(2*v-1)-(w-1)*w*(2*w-1))//6
   total+=(1+x)*(h*n-t)+p*(h*t-s)-tri_sum(w,v,p-1,x-q+h)+tri_sum(w,v,p,x-q)
 return total

def correction(D,B,C,T,L):
 assert B==T and D>=B+20
 diff=full=0
 for t in range(T+1):
  c=min(C,T-t)
  cc=min(C-3,T-t-2)
  for v in range(1,min(t,c)):
   h=min(v,c-v)
   q=t-v
   l=c-v-h
   d=D+1-L-T+2*t+v-h
   plus=S(h,q,l,d)
   if plus==0:continue
   full+=plus
   hh=min(v,cc-v)
   qc=q-1+hh-h
   lc=cc-v-h+2
   minus=0 if q<3 else S(hh,qc,lc,d-8)-S(hh,qc,lc,d-D-1+B+9)
   assert 0<=minus<=plus
   diff+=plus-minus
 return diff,full

def solve(box):
 D,B,C,T,L=box
 extra,full=correction(*box)
 print('Corrections',extra,full,flush=True)
 n,d,j,_=rank(box)
 m,f,u,sigma=rank((D-9,B-5,C-3,T-5,L-6))
 assert n>m and d>f+9*m and sigma>0
 gap=(n-m)*A*L-(d-f-9*m)*K-N*(j-u+extra)-12*(full-extra)
 value=6*N+(gap-1)//sigma-432
 print('Cutoff',value,'cost',zero(9,K,A)+price(9,(D,T,0,0),K,A,1)+18,flush=True)
 return value

LIMITPLUS=1679482
PRICEPLUS=243622686975893576
BOXPLUS=(4050,1724,1149,1724,3082)

def check():
 for h in range(9):
  for q in range(-1,9):
   for l in range(-3,7):
    for d in range(-16,10):
     assert S(h,q,l,d)==sum(max(0,1+min(q,l+r,d+2*r-i)-i)
          for r in range(1,h+1) for i in range(1,r+1))
 for T in range(7,20):
  for C in range(3,T):
   for t in range(3,T-1):
    for v in range(1,t-2):
     c=min(C,T-t)
     cc=min(C-3,T-t-2)
     h=min(v,c-v)
     hh=min(v,cc-v)
     for r in range(1,hh+1):
      J=h-r
      j=hh-r
      u=T-5-v+min(cc-t+3,j)
      assert u+4+t-T-J==min(t-v-1+hh-h,cc-v-h+2+r)
      assert u+4<=T-v+min(c-t,J)
 for s in range(10):
  for a in range(35,50):
   assert 26-5<=a-s-1<=58-9
   assert (65+13-a)-((65-s)+(13-4)-(a-s-1))==3
 assert PRICEPLUS==zero(9,K,A)+price(9,(4050,1724,0,0),K,A,1)+18<LIMIT
 assert solve(BOXPLUS)==LIMITPLUS
 print('RANKPLUS_OK')

if __name__=='__main__':check()

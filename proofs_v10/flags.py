"""Physical-order ranks for nested jet caps. Standard library only."""
from functools import cache
from itertools import product
from math import comb
N=262144
A=178469
K=134920
P=2130706433
LIMIT=269648998068151729
BOX=(800,213,112,74)
L=607
VOTE=350
SCORES=(178808,178779,178759,178740,A)
def shapes(b):
    return [(h,g,u) for h in range(1,b+1) for g in range(1,h+1)
            for u in range(1,min(g,3)+1) if h<=12 and g+u<=9 and g<=6]
def monomials(p):
    d,b,e,w=p
    for h in range(min(b,d)+1):
        for g in range(min(e,h)+1):
            for s in range(min(g,w)+1):
                for i in range(d-h+1):
                    yield i,h-g,g-s,s
def head(p,a):
    i,q,r,s=a
    b=min(i,p[1]-q-r-s)
    c=min(b,p[2]-r-s)
    d=min(c,p[3]-s)
    return (q+i-b,r+b-c,s+c-d,d),i+b+c+d
def part(base,step,n):
    # sum of positive terms and their triangular numbers
    if not step:
        x=n*max(base,0)
        return x,x*(base+1)//2
    if step>0:
        base+=step*(n-1)
        step=-step
    if base<=0:return 0,0
    n=min(n,(base-1)//(-step)+1)
    s=n*(n-1)//2
    t=n*(n-1)*(2*n-1)//6
    a=n*base+step*s
    b=n*base*base+2*step*base*s+step*step*t
    return a,(b+a)//2
def segment(lo,hi,a,b,c,d,j,w):
    if hi<=lo:return 0
    n=hi-lo
    u=a+b*lo
    m=c+d*lo
    return ((j+1)*(part(u,b,n)[0]-part(m,d,n)[0])
            +part(m-w+j,d,n)[1]-part(m-w-1,d,n)[1])
@cache
def data(box,l):
    D,B,E,W=box
    count=total=cost=0
    for h in range(min(B,D)+1):
        n=D-h+1
        v=B-h
        for g in range(min(E,h)+1):
            j=min(g,W)
            r=min(v,E-g)
            count+=(j+1)*n
            total+=(j+1)*n*(2*h+n-1)//2
            for lo,hi,a,b,c,d in ((0,min(r,n),l,-3,0,1),
                            (r,min(v,n),l-r,-2,r,0),(v,n,l-r-v,-1,r,0)):
                if hi<=lo:continue
                z=max(lo,min(hi,(a-c+d-b-1)//(d-b)))
                cost+=segment(lo,z,a,b,c,d,j,W)+segment(z,hi,a,b,a,b,j,W)
    return count,total,cost
def direct(p,l):
    terms=list(monomials(p))
    heads=[head(p,a) for a in terms]
    assert len(terms)==len(set(x for x,y in heads))
    for a,(x,y) in zip(terms,heads):
        assert sum(x)==sum(a)
        assert sum(i*v for i,v in enumerate(x,1))==y+sum(i*v for i,v in enumerate(a))
    return len(terms),sum(map(sum,terms)),sum(max(l-y,0) for x,y in heads)
def subtract(p,r):return tuple(a-b for a,b in zip(p,r))
def profile(box,L,b,r,loss,allow=0):
    p=subtract(box,(b,)+r)
    a,z,h=data(box,L)
    c,y,k=data(p,L)
    n=a-c
    deg=z-y-b*c
    j=h-k
    slope=k-data(p,L-1)[2]
    gap=n*(A*L-loss)-deg*K-N*j
    def price(s,dl):
        return data(box,L-dl)[2]-data(p,L-dl-s)[2]-j
    return n,deg,gap,slope,price
def positive(k,a):
    v=0
    for m in (1,2,3):
        j=6-m
        x=((N-1)*8*(k-j))**2*4**(3-m)*5**(j-2-(3-m))
        v+=m*(35*x//(64*(a-1)**2) if m<3 else x//(a-1)**2)
    return v
def cost(b,d,k,a):
    return (b*(b-1)*(N*(1+2*(b-2)*k)+(b-2)*a)**2//(a*a)
           +b*d*(N*(1+2*(b-1)*k))**2//(a*a))
def bound(k,a):
    unit=32*(N*(k+1))**3//(27*a**3)
    charge=max(N*positive(k,a)//VOTE,25*32*(N*(k+1))**3//(27*a**3))
    return cost(5,BOX[0],k,a)+charge
def flags():
    print('Horizontal EW W, count, sum of degrees, rank margin, step, least slack')
    slacks={}
    def keep(case,v):
        assert v>0,(case,v,h,g,w)
        slacks[case]=min(v,slacks.get(case,v))
        local.append(v)
    x=4*K+3-3*A+VOTE
    assert x==4626
    for h,g,w in shapes(5):
        local=[]
        n,deg,gap,step,price=profile(BOX,L,5,(h,g,w),0)
        assert min(n,deg,step)>0
        # Entire site cost at level s is at most baseline + s*step.
        # 12 potential exceptions can have order at most 20.
        gap-=240*step
        keep('top',gap-2*N*step)
        if h>=4:
            keep('H4',gap-5*(K+12)*step)
        else:
            gap-=80*x*n
            keep('discount5',4*step-price(5,80))
            keep('fourth',gap-(N+3*(K+12))*step)
            keep('noZ',gap-4*(K+12)*step)
            if g<=2:
                keep('oneZ',gap-(2*N+2*(K+12))*step)
                if w==2:
                    keep('W2',gap-(2*N+2*(K+12))*step)
                else:
                    keep('linear4',25*(3*step-price(4,80))-9*80*n)
                    keep('linear5',3*step-price(5,80))
                    keep('linear',gap-3*N*step)
        assert (A*L-80*(x+N)-1)>0
        print(h,g,w,n,deg,gap,step,min(local),flush=True)
    print('Minimum strict slacks by test',sorted(slacks.items()))
    for a in SCORES:
        for k in range(131272,K+1):
            assert bound(k,a)<LIMIT
        print('Agreement allowance used slack',a,bound(K,a),LIMIT-bound(K,a))
    assert bound(K,A)==240702112412487960
def controls():
    for d in range(1,8):
        for b in range(d+1):
            for e in range(b+1):
                for w in range(e+1):
                    box=d,b,e,w
                    for l in range(0,4*d+2,3):
                        assert data(box,l)==direct(box,l),(box,l)
    print('Small flag sums and distinct leading terms OK')
if __name__=='__main__':
    controls()
    flags()
    print('FLAGS_EXACT_OK')

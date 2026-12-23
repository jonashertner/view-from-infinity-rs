"""Two-cap sufficient order limits beyond decics."""
from functools import cache
from itertools import accumulate
from rank13 import N,K,A,LIMIT,price,zero,ranks,sample,slow

D,T=800,344
LENGTHS=range(580,646)

@cache
def table(t):
    base=ranks(D,t)
    nxt=ranks(D+1,t)
    delta=[w[2]-v[2] for v,w in zip(base,nxt)]
    return base,nxt[0][0]-base[0][0],list(accumulate(delta))

def reduced(b,t,L):
    ar,p,tails=table(t)
    n,d,j,_=ar[L]
    return n-b*p,d-p*(b*D-b*(b-1)//2),j-tails[L+b]+tails[L]

def shift(b,R,L,s,D=D,T=T):
    u,z=divmod(R,2)
    f=sample(T,0,0,L-D-1)
    d=max(0,b-u+z-s)
    g=f-sample(T,u,z,L-D-1+d)+sample(T,u,z,L-T-b)
    assert 0<=g<=f
    return g,f

def point(b,R,L):
    assert D>=T+2*b+2 and 3<=R<=min(T,12) and b>=R//2
    n,d,j,_=ranks(D,T)[L]
    m,f,r=reduced(b,T-R,L)
    n-=m
    d-=f+b*m
    sigma=r-reduced(b,T-R,L-1)[2]
    cuts=[]
    for s in range(b+1):
        extra,full=shift(b,R,L,s)
        cuts.append(j-reduced(b,T-R,L-s)[2]+extra)
    x=7*b//10
    slope=cuts[x+1]-cuts[x]
    debit=max(q-s*slope for s,q in enumerate(cuts))
    assert min(n,d,slope,sigma)>0
    assert all(q<=debit+s*slope for s,q in enumerate(cuts))
    fee=12*full+48*b*sigma
    return (n*A*L-d*K-N*debit-fee-1)//slope

def cost(b,R,a,D=D,T=T):
    d=b-1+(R-3)*a
    c=2*d+a
    w=1+3*a
    assert d+w==b+R*a and c>=w and w<2130706433
    den=A*A*(1+a)*(1+2*a)*w
    v=(b+R*a)*(D+a*T)*(N*(w+c*K))**2//den
    assert v<=price(b,(D,T,0,0),K,A,a)
    return zero(b,K,A)+v+18


def adaptive(b,R,H):
    h=b-H
    if b==14 and R>=11:
        d,t,l,i=1000,414,761,10
    elif b==29 and R==12:
        d,t,l,i=800,368,609,7
    else:
        d,t=D,T
        l,i={14:(610,8),17:(611,7),21:(608,7),25:(605,7),29:(601,7)}[b]
    assert d>=t+2*b+2
    if (d,t)==(D,T):
        def co(L):
            return reduced(b,T-R,L)
    else:
        def co(L):
            return ranks(d-b,t-R)[L][:3]
    n,u,j,_=ranks(d,t)[l]
    m,f,r=co(l)
    n-=m
    u-=f+b*m
    e,v=shift(b,R,l,h,d,t)
    p=j-co(l-h)[2]+e
    slope=r-co(l-1)[2]
    assert min(n,u,slope)>0
    for s in range(h):
        x=shift(b,R,l+i,s,d,t)[0]
        assert ranks(d,t)[l+i][2]-co(l+i-s)[2]+x<=p,(b,R,s)
    score=n*(A*l+(A-K-12)*i)-K*u-N*p-12*v-48*b*slope
    assert score>0,(b,R,score)
    return score//slope,min(cost(b,R,a,d,t) for a in range(10))

def report():
    print('b H0 max_price min_adaptive_surplus then limits R=3,...,12')
    for b in range(11,31):
        row=[]
        costs=[]
        gains=[]
        for R in range(3,13):
            u=max(point(b,R,L) for L in LENGTHS)
            v=min(cost(b,R,a) for a in range(10))
            row.append(u)
            costs.append(v)
        H=b-min(row)//N
        assert min(row)>0 and (b-H)*N<=min(row)
        if b in (14,17,21,25,29):
            H-=1
            for R,q in enumerate(row,3):
                if q<(b-H)*N and R>=H:
                    gain,v=adaptive(b,R,H)
                    gains.append(gain)
                    costs.append(v)
        assert max(costs)<LIMIT
        print(b,H,max(costs),min(gains,default=0),*row,flush=True)

def check():
    report()
    for b,R in ((11,3),(20,4),(30,12)):
        other=ranks(D-b,T-R)
        for L in range(min(LENGTHS)-b,max(LENGTHS)+1):
            assert reduced(b,T-R,L)==other[L][:3]
        for s in (0,b//2,b):
            assert shift(b,R,78,s,112,40)==slow(b,R,112,40,78,s)
    print('WIDER13_EXACT_OK')

if __name__=='__main__':
    check()

"""Independent whole-list decic sensitivity bounds for two derivative caps."""
from functools import cache
from rank13 import N,K,A,rank,diff,price,zero,WIDEPRICE,WIDECUT

SCORES=(178808,178779,178759,178740,178469)
BOXES=((2400,1032),(2440,990))
LENGTHS=range(1790,1851)

def line(R,D,T,L):
    assert R in (5,6) and (D,T) in BOXES and L in LENGTHS
    n,d,j,_=rank((D,T,T,T,L))
    residual=D-10,T-R,T-R,T-R
    m,f,_,sigma=rank(residual+(L,))
    n-=m
    d-=f+10*m
    cuts=[]
    for s in range(11):
        extra,full=diff(10,R,D,T,L,s)
        cuts.append(j-rank(residual+(L-s,))[2]+extra)
    slope=cuts[8]-cuts[7]
    debit=max(q-s*slope for s,q in enumerate(cuts))
    assert min(n,d,slope,sigma)>0
    assert all(q<=debit+s*slope for s,q in enumerate(cuts))
    fee=12*full+480*sigma
    return n*L,d,N*debit+fee+1,slope,D,T,L

@cache
def lines(R):
    return tuple(line(R,D,T,L) for D,T in BOXES for L in LENGTHS)

def optimum(R,k,a):
    assert R in (5,6) and 131272<=k<=K and A<=a<=N
    return max(((n*a-d*k-c)//m,D,T,L) for n,d,c,m,D,T,L in lines(R))

def cutoff(R,k,a):
    return optimum(R,k,a)[0]

def height(R,a,target):
    lo,hi=200,3850
    def paid(h):
        k=131071+h
        return target(k,a)<=cutoff(R,k,a)
    while lo+1<hi:
        h=(lo+hi)//2
        if paid(h):
            lo=h
        else:
            hi=h
    assert lo==200 or paid(lo)
    assert hi==3850 or not paid(hi)
    return lo

def ew(k,a):
    from group13 import CERT,bound
    return max(bound(p,k,a) for p in CERT)

def report(R,a,target):
    h=height(R,a,target)
    assert h>=201
    k=131071+h
    u,D,T,L=optimum(R,k,a)
    print(R,a,h,target(k,a),u,D,T,L)
    return h

def check():
    for D,T in BOXES:
        cost=zero(10,K,A)+price(10,(D,T,0,0),K,A,1)+18
        assert cost<=WIDEPRICE
        print('Box and price',D,T,cost)
    print('R agreement caps at first and last heights')
    for R in (5,6):
        assert cutoff(R,K,A)>=WIDECUT[R]
        for a in SCORES:
            print(R,a,cutoff(R,131272,a),cutoff(R,K,a))
    print('R agreement last_height target cutoff D T L')
    for R,target in ((5,ew),(5,lambda k,a:1961421),(5,lambda k,a:1947928),
                     (5,lambda k,a:1914018),(5,lambda k,a:1883550)):
        print('Last heights',R,tuple(report(R,a,target) for a in SCORES))
    print('SENSITIV_EXACT_OK')

if __name__=='__main__':
    check()

"""Linear W in degree ten. Polar certificates for the reduction to weight five."""
from flags import K, A, N, P, LIMIT, cost
from nonic import BOX, tier, pivots, table
from nine import shifted

F=(0,1,1)
B=(1,2,0)
G=(2,0,1)
C=(3,1,0)
D=(5,0,0)
P8=((B,5,1),(C,4,2))

def residual(h):
    assert h in (0,1,2)
    s={(0,0,0):10,(0,1,0):9,(0,0,1):9,(1,0,0):9,
       (0,2,0):7,(1,0,1):7,(1,1,0):7,(2,0,0):7,
       (3,0,0):6,(2,1,0):6,(4,0,0):5,
       F:7,B:5,G:6,C:4,D:2}
    if h==0:
        for q in s:
            if sum(q)==1:
                s[q]-=1
    if h==2:
        for q in s:
            if sum(q)==2:
                s[q]+=1
        s[G]=5
        s[D]=1
        s[4,0,0]=4
    return s

from functools import cache
from itertools import product
from upper import matrix_orders
from polar import dual
from rank13 import diff,rank,price,zero
def row(orders,q,d,i):
    z,e,w=q
    height=(10-z-e-w-i)*K+z+2*e+3*w
    mat=list(zip(*(orders[j,*q] for j in range(i,d+1))))
    vals=tuple(min(v+j*(1-m) for j,v in enumerate(V)) for m in (0,1) for V in mat)
    return height,vals

@cache
def limit(H,c):
    return min(tier(10,h,j,BOX)[0] for h in range(1,H+1) for j in range(2,min(c,h+1)+1))

def raw(h0):
    if h0>=4:
        assert limit(10,6)>=6*N
        return {}
    S={(z,e,w):10-z-e-w-int(z+e+w>h0)
       for z,e,w in product(range(10),range(7),range(2))
       if z+e+w<=9 and z+2*e+3*w<=12 and e+2*w<=6}
    for it in range(100):
        H=max(map(sum,S))
        c=max(e+2*w for z,e,w in S)
        if H<1 or c<2:return {}
        bound=limit(H,c)
        if bound>=(10-h0)*N:return {}
        O=matrix_orders(S,10-h0)
        cuts={q for q,d in S.items() if dual(tuple(row(O,q,d,i) for i in range(d+1)))<=bound}
        if not cuts:
            print('Linear raw H0 rounds limit and ceilings',h0,it,bound,sorted(S.items()))
            return S
        S={q:d-int(q in cuts) for q,d in S.items() if d or q not in cuts}
    assert False


MINIMUM={7:1835008,6:1858108,5:1858111}
CHAIN={
    (0,7):(
        ((((1,3,0),4,1),((3,2,0),3,2)),2,1),
        ((((0,2,1),5,1),((2,1,1),4,1),((3,2,0),3,-1)),3,2),
        ((((1,3,0),3,1),((3,2,0),2,2)),2,1),
        ((((1,3,0),2,1),((3,2,0),1,3),((5,1,0),0,7)),5,3),
        ((((1,3,0),2,1),((5,1,0),0,-2)),2,1),
        ((((1,3,0),1,3),((3,2,0),0,4)),5,3),
        ((((1,3,0),1,1),),2,1),
        ((((1,3,0),0,1),),3,2),
        ((((0,2,1),4,1),((2,1,1),3,1)),3,2),
        ((((0,2,1),3,1),((2,1,1),2,1),((4,0,1),1,1)),3,2),
        ((((0,2,1),2,1),((2,1,1),1,1),((4,0,1),0,1)),3,2),
        ((((0,2,1),1,2),((2,1,1),0,3)),4,3),
        ((((0,2,1),1,1),),3,2),
        ((((0,2,1),0,1),),3,2),
    ),
    (0,6):(
        ((((0,3,0),6,1),),2,1),
        ((((1,1,1),6,1),),2,1),
        ((((0,3,0),5,1),((1,1,1),5,1),((3,0,1),4,1),((4,1,0),3,-1)),3,2),
        ((((2,2,0),4,1),((4,1,0),3,2)),3,2),
        ((((0,3,0),5,1),),2,1),
        ((((1,1,1),5,1),),2,1),
        ((((2,2,0),4,1),),2,1),
        ((((0,3,0),4,1),),2,1),
        ((((2,2,0),3,1),((4,1,0),2,2)),2,1),
        ((((1,1,1),4,1),((3,0,1),3,1),((4,1,0),2,-1)),3,2),
        ((((0,3,0),3,1),((2,2,0),2,1),((4,1,0),1,3),((6,0,0),0,7)),3,2),
        ((((1,1,1),3,1),((3,0,1),2,1),((4,1,0),1,-2),((6,0,0),0,-6)),3,2),
        ((((0,3,0),3,1),((3,0,1),2,-1),((6,0,0),0,1)),3,2),
        ((((0,3,0),2,4),((1,1,1),2,4),((2,2,0),1,5),((3,0,1),1,5),((4,1,0),0,6)),4,3),
        ((((1,1,1),4,1),),2,1),
        ((((0,3,0),2,1),((1,1,1),2,1),((4,1,0),0,-1)),3,2),
        ((((0,3,0),1,1),((1,1,1),1,1),((2,2,0),0,1),((3,0,1),0,1)),4,3),
        ((((0,3,0),0,1),((1,1,1),0,1)),4,3),
        ((((0,3,0),0,1),),0,0),
        ((((2,2,0),1,1),),2,1),
        ((((2,2,0),0,1),),2,1),
    ),
    (0,5):(
        ((((1,2,0),6,1),((3,1,0),5,2)),2,1),
        ((((1,2,0),6,1),),4,1),
        ((((5,0,0),3,1),),3,1),
        ((((1,2,0),5,1),((3,1,0),4,2)),2,1),
    ),
    (2,7):(
        ((((1,3,0),4,1),((3,2,0),3,2)),2,1),
        ((((1,3,0),3,3),((3,2,0),2,8)),1,1),
        ((((0,2,1),5,1),((2,1,1),4,1),((3,2,0),3,-1)),3,2),
        ((((0,2,1),4,12),((2,1,1),3,15),((3,2,0),2,-20)),1,1),
        ((((0,2,1),3,3),((2,1,1),2,5),((3,2,0),1,-10),((4,0,1),1,7),((5,1,0),0,-32)),3,2),
        ((((1,3,0),2,1),((3,2,0),1,4),((5,1,0),0,10)),3,2),
        ((((0,2,1),2,10),((1,3,0),1,16),((2,1,1),1,25),((3,2,0),0,28),((4,0,1),0,70)),1,1),
        ((((0,2,1),3,2),((3,2,0),1,-5),((4,0,1),1,-2),((5,1,0),0,-13)),1,1),
        ((((0,2,1),2,10),((2,1,1),1,-39),((3,2,0),0,-36),((4,0,1),0,-186)),3,2),
        ((((0,2,1),1,1),((2,1,1),0,-15)),1,1),
        ((((1,3,0),0,1),((2,1,1),0,8)),1,1),
        ((((0,2,1),4,1),),2,1),
        ((((0,2,1),3,1),),2,1),
        ((((0,2,1),2,1),),3,2),
        ((((0,2,1),1,1),),3,2),
        ((((0,2,1),0,1),),3,2),
    ),
    (2,6):(
        ((((0,3,0),5,1),((2,2,0),4,1),((4,1,0),3,2)),3,2),
        ((((2,2,0),3,1),((4,1,0),2,2)),1,1),
        ((((0,3,0),5,1),),1,1),
        ((((3,0,1),4,1),),1,1),
        ((((1,1,1),6,1),),2,1),
        ((((0,3,0),4,1),((1,1,1),4,1),((3,0,1),3,1),((4,1,0),2,-1)),1,1),
        ((((0,3,0),0,1),((1,1,1),0,1)),1,1),
        ((((2,2,0),2,1),((3,0,1),2,2),((6,0,0),0,-2)),3,2),
        ((((2,2,0),0,1),((3,0,1),0,1)),1,1),
        ((((4,1,0),1,1),((6,0,0),0,1)),3,2),
        ((((4,1,0),0,1),),3,2),
        ((((0,3,0),4,1),),2,1),
        ((((0,3,0),2,1),((3,0,1),1,-1)),1,1),
        ((((0,3,0),1,1),((3,0,1),0,-2)),1,1),
        ((((0,3,0),1,1),),2,1),
        ((((0,3,0),0,1),),3,2),
    ),
    (2,5):(
        ((((5,0,0),3,1),),1,1),
        ((((1,2,0),6,1),),2,1),
        ((((1,2,0),5,1),((3,1,0),4,2)),1,1),
        ((((2,0,1),6,1),),2,1),
        ((((5,0,0),2,1),),2,1),
    ),
}

def adaptive(rec,r=6):
    # D,T at derivative weight six. Rank box and cofactor counts.
    width,wgt,L,beta=(900,376,703,18) if r==6 else (1500,635,1235,33)
    n,d,_,_=rank((width,wgt,wgt,wgt,L))
    small=(width-10,wgt-r,wgt-r,wgt-r)
    m,e,_,sigma=rank(small+(L,))
    n-=m
    d-=e+10*m
    ht,vec=rec
    assert min(n,d,sigma,L*A-beta*ht)>0
    debit=[]
    extra_cost=0
    for s,(i,j) in enumerate(vec):
        ell=L-beta*(j-i)
        assert 649<=ell<=L
        extra,full=diff(10,r,width,wgt,ell)
        extra_cost=max(extra_cost,full-extra)
        debit.append(rank((width,wgt,wgt,wgt,ell))[2]-rank(small+(ell-s,))[2]+extra-n*beta*i)
    gap=n*(L*A-beta*ht)-K*d-480*sigma-12*extra_cost-N*max(debit)
    print('Linear adaptive weight, gap',r,gap)
    assert gap>0

def weight(q):
    z,e,w=q
    return z+2*e+3*w

def simple(sup,h,r):
    ss={q:d for q,d in sup.items() if weight(q)<=r}
    prev=[]
    worst=0
    for pol,a,b in CHAIN[h,r]:
        rec=table(ss,pivots(ss,10-h,prev),10,pol)
        if b==0:
            assert r==6 and h==0
            adaptive(rec)
        else:
            ht,vec=rec
            assert b>0 and a>0 and all(j>=i for i,j in vec)
            t=max(s*b-a*i for s,(i,j) in enumerate(vec))
            w=max(s*b-a*j for s,(i,j) in enumerate(vec))
            val=(w*A+t*(N-A)+a*ht)//b
            assert val<=MINIMUM[r]
            worst=max(worst,val)
        prev.append(pol)
    out=shifted(ss,prev)
    if r>=6:
        assert all(weight(q)<r for q in out)
    else:
        assert P8 in prev
        assert all(d<=residual(h or 1).get(q,-1) for q,d in out.items())
    print('Linear case, weight, probes, largest fixed bound',h,r,len(prev),worst)
    return out

def adaptive_price(k,a):
    return zero(10,k,a)+price(10,(900,376,0,0),k,a,1)+18

def check():
    from rank13 import CUTOFF
    assert all(CUTOFF[r]>=value for r,value in MINIMUM.items())
    assert cost(10,800,K,A)<LIMIT and adaptive_price(K,A)<LIMIT
    roots=[raw(h) for h in range(11)]
    assert not any(roots[4:])
    assert all(d<=roots[1].get(q,-1) for q,d in roots[0].items())
    for S in roots[:4]:
        assert max(map(weight,S))<=7
    assert MINIMUM[7]>=7*N
    for h in [0,2]:
        for r in (7,6,5):
            out=simple(roots[h or 1],h,r)
        if h==0:
            assert all(min(d,roots[0].get(q,-1))<=residual(0).get(q,-1)for q,d in out.items())
    for h in (0,1,2):
        ss=residual(h)
        ss[F]=4
        adaptive(table(ss,pivots(ss,10-h,[P8]),10,((F,0,1),)),5)
    print('Ordinary and adaptive prices',cost(10,800,K,A),adaptive_price(K,A))
    print('LIN13_OK')

if __name__=='__main__':
    check()

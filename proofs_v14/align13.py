"""Adaptive linear-factor certificates with no height rounding."""
from functools import cache
from flags import K,A,N,SCORES
from rank13 import rank,diff,WIDEPRICE
from group13 import CERT,bound
from quadratic import deriv
from lin13 import F,P8,residual
from nonic import pivots,clean_eq
from gcd13 import polar
from sensitiv import height
AD={
    (5, 0, 0) : (1980, 240, 1, 526890617038, 76477794264, 0, 0, 0) ,
    (5, 2, 0) : (1980, 180, 5, 2730329744666, 349779291642, 82861128616, 66989465226, 0) ,
    (5, 2, 1) : (1980, 180, 1, 566048761176, 65489893980, 14453270874, 0, 0) ,
    (5, 3, 0) : (1890, 90, 4, 2141422889640, 248461744165, 35720272015, 52798513910, 17061870180) ,
    (5, 3, 1) : (1830, 0, 7, 3900165735257, 306219037581, 20375623984, 0, 204146025054) ,
    (6, 2, 0) : (1980, 180, 1, 566048761176, 79943164854, 1587166339, 38398573221, 0) ,
    (6, 2, 1) : (1980, 240, 1, 576131957812, 65489893980, 0, 0, 0) ,
    (6, 3, 0) : (1920, 120, 5, 2819599065076, 400000927075, 10359637999, 179209421802, 0) ,
    (6, 3, 1) : (1980, 180, 1, 576956897305, 80000185415, 0, 0, 14510291435) ,
    (6, 4, 0) : (1920, 120, 3, 1658625310360, 210643938380, 22902176450, 28348512880, 0) ,
    (6, 4, 1) : (1830, 0, 1, 504632862930, 81669546742, 0, 0, 40834773371) ,
    (7, 3, 0) : (1980, 180, 5, 3012025885828, 400000927075, 17861515047, 164349199181, 0) ,
    (7, 3, 1) : (1980, 210, 2, 1141890879474, 156441637942, 0, 0, 53503893469) ,
    (7, 4, 0) : (1950, 150, 13, 7740922079549, 998107371956, 59560067055, 299612556511, 0) ,
    (7, 4, 1) : (1980, 210, 1, 624449333206, 79695016423, 0, 0, 0) ,
    (7, 5, 0) : (1860, 60, 3, 1807993755888, 234568858519, 2195768909, 108024333112, 0) ,
    (7, 5, 1) : (1950, 120, 1, 614132586544, 65489893980, 5383936987, 0, 0) ,
    (8, 3, 0) : (1980, 240, 1, 604225534371, 89857025510, 0, 37396317421, 0) ,
    (8, 3, 1) : (1980, 240, 1, 565114970812, 84051287896, 0, 0, 38253440490) ,
    (8, 4, 0) : (1980, 180, 4, 2574444706086, 351091311609, 3174332678, 150419960206, 0) ,
    (8, 4, 1) : (1980, 240, 1, 641621851792, 71108757130, 0, 0, 0) ,
    (8, 5, 0) : (1920, 120, 7, 4499778149862, 606659209492, 3694222058, 265123288688, 0) ,
    (8, 5, 1) : (1980, 210, 3, 1947498776124, 269420826480, 0, 0, 14407848694) ,
    (8, 6, 0) : (1920, 120, 11, 6635511064180, 952740164717, 47040012215, 157603061870, 0) ,
    (8, 6, 1) : (1920, 150, 2, 1299372296176, 184556673921, 0, 0, 6943979657) ,
}
@cache
def vals(D):
 s=residual(2 if D==8 else 0)
 s[F]=D
 return polar(s,pivots(s,8 if D==8 else 10,[P8]),clean_eq(s,[P8]),((F,0,1),))[2]
@cache
def data(L):
 n,d,t,_=rank((2400,1032,1032,1032,L))
 m,f,q,sig=rank((2390,1027,1027,1027,L))
 x,full=diff(10,5,2400,1032,L)
 assert n>m and d>f+m*10 and sig>0 and full>=x>=0
 costs=tuple(t-rank((2390,1027,1027,1027,L-s))[2]+diff(10,5,2400,1032,L,s)[0] for s in range(11))
 return n-m,d-f-m*10,480*sig+12*full,costs

def certify(D,j,ali):
    L,g,l,q,b,x,y,z=AD[D,j,ali]
    assert min(AD[D,j,ali])>=0 and l>0 and L-g>10
    n=data(L)[0]
    r=D-j
    assert b*r>=l*n*g+y+j*z
    assert b>=(2*j-1)*x+y+z
    assert not ali or y==0
    assert j or x==y==z==0
    for s,v in enumerate(vals(D)):
        assert all(0<=p-t<=1 for p,t in zip(v,v[1:]))
        for c in range(v[-1],s+1):
            for m in (0,1):
                u=tuple(max(a-c,0) for a in v[r*m:r*m+j+1])
                if min(u)>0:continue
                if j and ali and not m and u[-2]:continue
                disc=deriv(u) if j else 0
                trace=u[-2]*m if j else 0
                cr=m*min(i+a for i,a in enumerate(u))
                assert l*data(L-g*m)[3][s]<=q+b*c+x*disc+y*trace+z*cr

def slack(D,j,ali,k,a):
    L,g,l,q,b,x,y,z=AD[D,j,ali]
    n,d,fee,costs=data(L)
    fee=max(fee,data(L-g)[2])
    return l*(n*(L*a-g*k)-d*k-fee)-N*q-b*((8-D)*k+5)-k*(x*j*(j-1)+y+z*j)

def case(D,j):
    return (((j,1),) if j else ())+((1,D-j),)

@cache
def excluded(a):
    out={}
    for D,j,i in AD:
        assert case(D,j) in CERT
        if i:continue
        lo,hi=200,3850
        while hi-lo>1:
            h=(lo+hi)//2
            if all(slack(D,j,v,131071+h,a)>0 for v in range(1+int(j>0))):
                lo=h
            else:hi=h
        out[case(D,j)]=lo
    return out

@cache
def schedule(a):
    return {p:max(excluded(a).get(p,200),
                  height(5,a,lambda k,aa:bound(p,k,aa))) for p in CERT}

def check():
    for key in AD:
        certify(*key)
        print('D j equal, signed numerator',*key,slack(*key,K,A))
    for a in SCORES:
        t=schedule(a)
        print('A, WIDEPRICE, number at all heights, endpoint, residual patterns',a,WIDEPRICE,
              sum(h==3849 for h in t.values()),min(t.values()),[(p,h)for p,h in t.items() if h<3849])
    print('ALIGN13_OK')

if __name__=='__main__':check()

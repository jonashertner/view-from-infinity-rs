"""The first coefficient below top total degree and the additional hit length."""
from math import comb
from collections import defaultdict
from sweep import make,stats,D,B,C,L,bound
from upper import expansion
from flags import N,K,A,P,LIMIT

# Degree, top Y exponent, increase at sites of strictly smaller order.
CASES = ((8,5,8),(15,10,6),(19,13,6),(22,15,5),(26,18,5),(30,21,5))

def columns(b,d):
    H0=b-d
    assert 0<d<P
    target={(z+d-1,e,w) for z in range(H0+1) for w in range(4)
            for e in range(H0+1) if z+e+w==H0 and e+2*w<=6 and z+2*e+3*w<=12}
    seen=set()
    high=low=0
    for degree in (b-1,b):
        for w in range(4):
            for e in range(7-2*w):
                for z in range(13-2*e-3*w):
                    y=degree-z-e-w
                    if y<0 or (degree==b and z+e+w>H0):
                        continue
                    used=y-(degree-b+1)
                    if used<0 or used>d-1:continue
                    for shift,(Z,E,W,m),coeff in expansion(z,e,w,used):
                        if m or (Z,E,W) not in target or shift>d-1:continue
                        r=Z+2*E+3*W-(d-1)
                        a=d-1-shift
                        assert z+2*e+3*w-a==r<=12
                        coeff*=comb(y,used)
                        if degree==b:
                            assert a==0 and y==d and coeff==d and (Z,E,W)==(z+d-1,e,w)
                            seen.add((Z,E,W))
                            high+=1
                        else:
                            assert (b-degree)*K+z+2*e+3*w-a<=K+12
                            low+=1
    assert seen==target and len(target)==high
    return high,low

def check():
    X=dict(make(C))[B]
    orig=stats(D,B,L,X)
    prices=defaultdict(list)
    for g in range(2,7):
        hist=dict(make(C-g))
        for b,d,i in CASES:
            extra=stats(D,B,L+i,X)[2]
            for h in range(1,min(12,b)+1):
                if g>2*h:continue
                def sub(length):
                    return stats(D-b,B-h,length,hist[B-h])
                count,deg,j,sl=sub(L-d)
                n=orig[0]-count
                p=orig[1]-deg-b*count
                J=orig[2]-j
                local=extra-sub(L+i-d+1)[2]
                assert min(n,p,sl)>0 and local<=J
                assert sub(L-d)[2]-sub(L-d-1)[2]==sl
                gap=n*(A*L+(A-K-12)*i)-K*p-N*J-48*b*sl
                assert gap>0
                prices[b].append((gap//sl,h,g))
    for b,d,i in CASES:
        assert bound(b,K,A)+1<LIMIT
        print('Center b H0 delta columns profiles least normalized surplus price',
              b,b-d,i,columns(b,d),len(prices[b]),min(prices[b]),bound(b,K,A)+1)
    print('CENTER_EXACT_OK')

if __name__=='__main__':check()

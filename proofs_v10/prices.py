"""Weighted full-list alternatives and unrestricted fallback."""
from functools import cache
from flags import N,K,A,P,cost,LIMIT
from weighted import price

def chart(b,k,agreement,a,singular):
    w=1+3*a
    d=b-1+9*a
    c=2*d+a
    den=(1+a)*(1+2*a)*w
    num=N*(w+c*k)
    if singular:
        return (b+12*a)*d*(num+agreement*d)**2//(den*agreement**2)
    return (b+12*a)*num**3//(den*agreement**3)

@cache
def best(b,singular):
    return min(range(13),key=lambda a:chart(b,K,A,a,singular))

def zero(b,k,agreement):
    return min(cost(b,0,k,agreement),chart(b,k,agreement,best(b,True),True))

def fallback(b,k,agreement):
    return zero(b,k,agreement)+chart(b,k,agreement,best(b,False),False)

def check():
    for b in range(5,31):
        for a in range(13):
            w=1+3*a
            d=b-1+9*a
            c=2*d+a
            assert 1<=w<=c and w<P
            assert d+w==b+12*a
            assert chart(b,K,A,a,True)>=1
            for e in range(4):
                we=1+e*a
                assert we<=w
                for h in range(b+1):
                    for deficit in range(int(h<=1),6):
                        j=4*h+deficit
                        padding=2*deficit+h-2
                        assert padding>=0
                        v=d-h*we+a*deficit+h*we+c*(j-deficit)-h*d+padding*d
                        assert v==c*j-d
        val=fallback(b,K,A)
        assert val>LIMIT
        assert val<=cost(b,0,K,A)+b*(N*(1+2*(b-1)*K))**3//A**3
        print('Chart b, singular a, open a, singular bound, uncut fallback',b,best(b,True),best(b,False),zero(b,K,A),val)
    print('WEIGHTED_SINGULAR_OK')

if __name__=='__main__':
    check()

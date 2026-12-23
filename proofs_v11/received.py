"""Received-value equations at every layer. Exact transfer and profile checks."""
from math import comb
from flags import K,N,A,P,LIMIT
from sweep import bound
from upper import expansion
CUTS=(0,)*6+(939928,1119365,1298665,1477940,1657042,1835962,2014865,
    2205658,2396417,2587213,2778053,2968859,3159631,3350488,3541340,
    3732159,3922962,4113861,4304727,4495558,4686423,4877335,5068214,5259059,5449985)
def ceiling(b,j):
    return b-j-(CUTS[b]-4*(j*K+12))//N
def transfer():
    # The operator on t,Z,E,W,eta representing coefficient differentiation
    # is d_t - (Z-2t E+3t^2 W+4t^3 eta)t^(-4) d_eta.
    from collections import defaultdict
    checks=0
    for n in range(31):
        raw=list(expansion(0,0,0,n))
        for a in (0,1,4,12,30):
            terms=defaultdict(int)
            for t,q,c in raw:
                terms[t+a-1,q]+=(t+a)*c
                for u,d in enumerate((1,-2,3,4)):
                    if not q[3]:continue
                    target=list(q)
                    target[3]-=1
                    target[u]+=1
                    terms[t+a-4+u,tuple(target)]-=d*q[3]*c
                    assert t+a-4+u>=t+a-4
                terms[t+a-1,q]-=a*c
                checks+=1
            assert not any(terms.values())
    print('Coefficient differentiation, checked output terms',checks)
    for n in range(31):
        for i in range(n+1):
            assert sum(comb(n,j)*comb(j,i)*7**(n-j)*11**(j-i)
                       for j in range(i,n+1))==comb(n,i)*18**(n-i)
    # Geometry of the first nonzero row at a record horizontal degree.
    count=0
    for b in range(5,31):
        for j in range(b+1):
            for H in range(min(b-j,12)+1):
                m=b-j-H
                for h in range(H+1):
                    for i in range(j+1):
                        y=b-i-h
                        taken=y-(j-i)
                        assert taken>=m and (taken!=m or h==H)
                        if i<j and h<H:assert taken>m
                        count+=1
                assert 4*(j*K+12)<P
    print('All layer and horizontal comparisons',count)

def check():
    transfer()
    for b in range(9,31):
        u=ceiling(b,0)
        assert bound(b,K,A)<LIMIT
        for j in range(b+1):
            t=ceiling(b,j)
            assert (b-j-t)*N+4*(j*K+12)<=CUTS[b]
            if j:assert t>=ceiling(b,j-1)
            for h in range(min(b-j,12)+1):
                for i in range(j+1):
                    assert (b-i-h)*N+4*(i*K+12)<=(b-j-h)*N+4*(j*K+12)
        vector=b-1-(CUTS[b]-K-24-48*b)//N
        assert (b-1-vector)*N+K+24+48*b<=CUTS[b]
        print('b, H0 H1 H2 H3 sufficient individually, H0 with independent centers',
              b,*(ceiling(b,j) for j in range(4)),vector)
    assert tuple(ceiling(30,j) for j in range(3))==(10,11,12)
    v=19*N+3*(K+12)+48*30
    assert v<=CUTS[30]
    print('b30 H0=8 H1>=10 absolute sum cap, surplus',v,CUTS[30]-v)
    print('RECEIVED_EXACT_OK')
if __name__=='__main__':check()

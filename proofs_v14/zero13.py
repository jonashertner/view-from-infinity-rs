"""Complement of the affine center construction in degree eight."""
from flags import K,N
from lin13 import B,C,D,residual,P8
from gcd13 import polar,cap
from nonic import pivots,clean_eq
from rank13 import CUTOFF
from sq13 import U
V=((B,3,3),(C,2,8),(D,1,18))
def check():
    s=residual(2)
    prev=[P8,U]
    ex=clean_eq(s,prev)
    pv=pivots(s,8,prev)
    l,d,u=polar(s,pv,ex,V)
    assert (l,d)==(6,0)
    z=[w[0]for w in u]
    assert z==[0,0,0,0,1,1,1,2,3]
    assert max(i-j for i,j in enumerate(z))==5
    assert cap(4*K+5,z)==5*N+4*K+5==1850405<CUTOFF[5]
    for q in (B,C):
        assert polar(s,pv,ex,((q,0,1),))[1]==s[q]-1
    print('Zero U forces the grade-six identity and B,C ceilings 4,3',z,5*N+4*K+5)
    print('ZERO13_OK')
if __name__=='__main__':check()

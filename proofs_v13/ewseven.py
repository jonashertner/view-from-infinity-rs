"""Decic EW, a primitive line and a primitive cubic squared."""
from flags import K,A,N,P,SCORES
from quadratic import deriv
from align13 import vals
from sensitiv import height

PAT=((1,1),(3,2))

def threshold(k,a):
    return max((42*N+20*(k+5)+38*k)//10,
               (22*N+5*(k+5)+9*k)//4)

def check():
    assert P>7
    cases=0
    for s,v in enumerate(vals(7)):
        assert all(0<=x-y<=1 for x,y in zip(v,v[1:]))
        for b in range(v[-1],s+1):
            for a in (0,1):
                u=tuple(max(x-b,0) for x in v[a:a+7])
                if min(u):
                    continue
                c=tuple(max((min(z*(k-2*j)+x*y for k,x in enumerate(u))+2*y-1)//(2*y)
                            for y in range(1,8) for z in range(y+1)) for j in range(4))
                assert 0<=c[3]==0 and all(0<=x-y<=1 for x,y in zip(c,c[1:]))
                t=a*c[2]
                r=a*c[0]
                assert 10*s<=42+20*b+17*t+3*deriv(c)+r
                if a or c[2]==0:
                    assert 4*s<=22+5*b+3*r
                cases+=1
    assert 17+3==20 and 17+15+1<=2*20
    assert 9-5==4 and 10-3>=4
    print('EW degree seven line and squared cubic',cases,threshold(K,A))
    print('Last heights',*(height(5,a,threshold)for a in SCORES))
    print('EWSEVEN_EXACT_OK')

if __name__=='__main__':
    check()

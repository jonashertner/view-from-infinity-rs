"""Two mean roots on a quadratic times a squared cubic."""
from align13 import vals,data
from flags import K,N,A,P
from quadratic import deriv

PAT=((2,1),(3,2))
def check():
    assert P>3
    n,D,fee,cost=data(1830)
    V=vals(8)
    assert len(V)==9 and min(n,D)>0
    seen=[0]*4
    for s,v in enumerate(V):
        for a in range(3):
            for b in range(a,3):
                if not a and b: continue
                da=deriv(tuple(max(a-i,int(i<b)) for i in range(3)))
                for c in range(4):
                    for d in range(c,4):
                        if not c and d:continue
                        dj=deriv(tuple(max(c-i,int(i<d)) for i in range(4)))
                        if any(min(x*a,y*b)+2*min(x*c,y*d)<min(x*u+y*i for i,u in enumerate(v))
                               for x in range(1,9) for y in range(x+1)):continue
                        for m in (0,1):
                            for t in (0,1):
                                if (m and b==1) or (not m and b==2) or (t and d==2) or (not t and d==3): continue
                                if m==t:
                                    seen[0]+=1
                                    assert 3*s<=13+2*m+dj+3*da
                                if d!=2 and (not t or d) and (d!=3 or c>=2):
                                    seen[1]+=1
                                    assert s<=4+3*t+m*t
                                if (not t or b and (b!=2 or a==2)) and (b!=2 or t):
                                    seen[2]+=1
                                    assert 2*s<=10+2*c*t+da
                                seen[3]+=1
                                assert 5*cost[s]<=3053903049149+122532649944*c*t+40891433033*a*t+81641216911*da
    assert min(seen)>0
    q=N-5
    dH=2*K+15
    dJ=6*K+25
    u=K+5+N-A
    dv=3*K+20
    dh=2*K+15
    bills=(40+(13*q+2*u+dJ+3*dH)//3,40+4*q+3*u+K+10,40+(10*q+2*dv+dH)//2)
    gap=5*(n*1830*A-D*K-fee-5*max(cost[:9]))-(3053903049149*q+122532649944*dv+40891433033*dh+81641216911*dH)
    assert max(bills)<=1872772 and gap>0
    print('Local tests, ordinary limits, last comparison numerator',seen,bills,gap)
    print('PAIR13_OK')
if __name__=='__main__':check()

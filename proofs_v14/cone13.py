"""Linear W cost ceilings, preserving the exact v12 length accounting."""
from fractions import Fraction as F
from flags import A,K,P,SCORES,LIMIT
from prices import zero
from flow import family,smaller

def mass(b,r,c=1,lam=0):
    m,n=r-2,b-1
    assert r in (4,5) and 0<=c<m and 0<=lam and lam*(m-c)<=n-m
    raw=(6*n-6,12*n-18)[r-4]
    return F(raw)-F(((16,5),(46,23,6))[r-4][c]*lam,2)

def aggregate(b,k,a,vol):
    cuts=int(vol*(k+1)*(k+2)*(k+3))
    return zero(b,k,a)+max(family(b,k),smaller(b,k)+cuts)

def value(b,k,a,r,c=1,lam=0):
    return aggregate(b,k,a,mass(b,r,c,lam))

def tilted(b,v,u,q):
    # v*z+u*e <= q
    assert 0<v<=q<u<=2*q and q<=(b-1)*v
    return F(q*q*(3*(b-1)*u*v-q*(v+u)),(v*u)**2)

def differences(seq,expected):
    for j in range(3):
        seq=[y-x for x,y in zip(seq,seq[1:])]
    assert all(x==expected for x in seq)

def count(b,t,v,u,q,c=0,lam=0):
    n=b-1
    ans=0
    for e in range(min(t,q*t//u)+1):
        for z in range((q*t-u*e)//v+1):
            ymax=n*t-z-e-lam*max(0,z+2*e-c*t)
            assert ymax>=0
            ans+=ymax+1
    return ans

def transitions(b,r):
    for w in (0,1):
        for e in range((r-3*w)//2+1):
            if e and w:
                continue
            for z in range(r-3*w-2*e+1):
                for y in range(b-z-e-w+1):
                    inc=[(y,z,e-1)] if not w else [
                        (y,z,0),(y-1,z+1,0),(y,z-1,1)]
                    yield (y,z,e,w),inc

def profile(b,r):
    m,n=r-2,b-1
    moves=list(transitions(b,r))
    # Actual simultaneous extremizer R=PW-1, every upper corner forced.
    vertices={(n,0,0),(n-m,m,0),(n-1,0,1),(n-m+1,m-2,1)}
    terms={(n-z,z,0,1) for z in range(m)}
    exposed={v for mon,inc in moves if mon in terms for v in inc}
    assert vertices<=exposed
    assert all(sum(mon)<=b and mon[1]+3<=r for mon in terms)
    assert max(mon[1]+3 for mon in terms)==r and b*K<P
    # Digits start with E at index 2. Padding by P has no larger cost.
    for c in range(m):
        good=[]
        for lam in range((n-m)//(m-c)+1):
            for (y,z,e,w),inc in moves:
                if y+z+e+w+lam*max(0,z+2*e+3*w-2-c)>b:
                    continue
                for i,j,l in inc:
                    assert i+j+l<=n and j+2*l<=m and l<=1
                    assert i+j+l+lam*(j+2*l)<=n+lam*c
            assert 1+2*lam<=n+lam*c
            M=mass(b,r,c,lam)
            differences([count(b,2*t,1,2,m,c,lam) for t in range(6)],8*M)
            if value(b,K,A,r,c,lam)<=LIMIT:
                good.append(lam)
        yield good[0] if good else None

def tiltpass(b,r,v,u,q):
    for (y,z,e,w),inc in transitions(b,r):
        if w and z:
            continue
        if e>=2 or (e==1 and v*z>q):
            continue
        for i,j,l in inc:
            assert v*j+u*l<=q and i+j+l<=b-1
    M=tilted(b,v,u,q)
    h=u*v
    differences([count(b,t*h,v,u,q) for t in range(6)],h**3*M)
    return aggregate(b,K,A,M)

def main():
    for r in (4,5):
        rows={}
        for b in range(5,31):
            row=tuple(profile(b,r))
            rows[b]=row
            if row[0]!=0:
                print('Support r b minimum lambda by c from zero',r,b,*row)
        assert tuple(max(b for b in rows if rows[b][c] is not None)
                     for c in range(r-2))==((30,30) if r==4 else (23,18,14))
        assert all(t is not None for t in rows[5])
        for a in SCORES:
            passed=[b for b in rows if value(b,K,a,r)<=LIMIT]
            j=max(passed)
            assert j==(20 if r==4 else 11) and passed==list(range(5,j+1))
            for b in (j,j+1):
                V=value(b,K,a,r)
                print('Raw A r b mass price slack',a,r,b,mass(b,r),V,LIMIT-V)
    for r,v,u,q,top in ((4,1,3,2,28),(4,2,5,3,30),(5,1,4,3,18),(5,1,3,2,28)):
        tab={b:tiltpass(b,r,v,u,q) for b in range(5,31)}
        assert [b for b in tab if tab[b]<=LIMIT]==list(range(5,top+1))
        print('Tilt r v u q b price slack',r,v,u,q,top,tab[top],LIMIT-tab[top])
    print('CONE13_EXACT_OK')

if __name__=='__main__':
    main()

"""Mixed flag with a cap on the sum of both weights."""
from functools import cache
from flags import N,A,K,LIMIT,SCORES,P
from prices import zero
from weighted import price

def correction(t,v,c,r,h,x,T,H,B,u,D,L):
    # Count pairs (A0-j, i) using both allowable endpoints of the j interval.
    j=h-r
    b=max(-x,0)
    d=D+1-L-T+2*t+v+r-j
    q=min(B+u+t-T-j,d-b-1)
    if q<=b or b>=r:return 0
    e=T-H-2*h
    if q-e<=2*b+1:return 0
    u1=e+j
    u2=max(0,min(c-v-h,(e+t-v+1)//2))
    u3=e+t-v-r-1
    stop=min(q,r,max((q-u1)//2,q-u2,(2*q-u3)//3))
    if stop<=b:return 0
    y=0
    for i in range(b+1,stop+1):
        lo=i+max(0,min(u2,i+u1,(i+u3+1)//2))
        hi=min(q,d-i)
        if lo>hi:break
        y+=hi-lo+1
    return y

def piece(lo,hi,x,dx,u,du,g):
    """Twice the rank and backward slope on an affine run."""
    if x+dx*lo<=0:lo=(-x)//dx+1
    if hi<lo:return 0,0
    n=hi-lo+1
    s=n*(hi+lo)//2
    t=(hi*(hi+1)*(2*hi+1)-(lo-1)*lo*(2*lo-1))//6
    k=n*x*(x+2*u+1)+s*((2*x+2*u+1)*dx+2*x*du)+t*dx*(dx+2*du)
    sl=n*(x+u)+s*(dx+du)
    y=x+u-g
    dy=dx+du
    if y+dy*hi>0:
        if y+dy*lo<=0:lo=(-y)//dy+1
        n=hi-lo+1
        s=n*(hi+lo)//2
        t=(hi*(hi+1)*(2*hi+1)-(lo-1)*lo*(2*lo-1))//6
        k-=n*y*(y+1)+s*(2*y+1)*dy+t*dy*dy
        sl-=n*y+s*dy
    return k,sl

def fast(D,H,C,T,L):
    assert D>=H>=0 and T>=H and C>=0
    n=d=k=sl=0
    for t in range(H+1):
        c=min(C,T-t)
        g=D+1-t
        for v in range(min(t,c)+1):
            h=min(v,c-v)
            n+=(h+1)*g
            d+=(h+1)*g*(D+t)//2
            for lo,hi,z,m in ((0,min(h,c-t),0,2),(max(0,c-t+1),h,c-t,1)):
                if hi<lo:continue
                x=L-3*v-h+2*z
                u=T-2*t+v-z
                cut=(u-H+t)//m
                if lo<=cut:
                    a,b=piece(lo,min(cut,hi),x,2*m,H-t,0,g)
                    k+=a
                    sl+=b
                if hi>cut:
                    a,b=piece(max(lo,cut+1),hi,x,2*m,u,-m,g)
                    k+=a
                    sl+=b
    assert k%2==0
    return n,d,k//2,sl

@cache
def data(D,H,C,T,L,extra=True,accelerate=True):
    assert D>=H>=0 and T>=H and C>=0
    n=d=k=sl=X=0
    for t in range(H+1):
        c=min(C,T-t)
        for v in range(min(t,c)+1):
            h=min(v,c-v)
            n+=(h+1)*(D-t+1)
            d+=(h+1)*(D-t+1)*(D+t)//2
            for r in range(h+1):
                j=h-r
                B=min(2*(t-v)+3*j,2*(c-v)+j)
                theta=T-v+min(c-t,j)
                u=min(H-t,theta-B)
                assert u>=0
                x=L-2*t-v-r+B
                if x>0:
                    m=min(x,D-t-u+1)
                    k+=(u+m)*x-m*(m-1)//2
                    sl+=u+m
                if extra and r and H+C>T:
                    if accelerate and L+T>=3*H+C:
                        X+=correction(t,v,c,r,h,x,T,H,B,u,D,L)
                        continue
                    stop=min(D-L+t+v+r,B+u)+t-T
                    for A0 in range(stop,j,-1):
                        l=max(A0-j,(A0+T-H-3*j+1)//2)
                        w=min(r,A0-j-max(0,l-r))
                        if w<=0:break
                        b0=A0+T-H
                        left=max(0,A0-t+v,b0-2*(c-v),(b0-2*(t-v)+2)//3)
                        w=min(w,max(0,A0+r-(b0-left+1)//2))
                        a=L+A0+T-2*t-v-r
                        X+=max(0,min(D+1,a+w)-max(a,t+max(0,A0+T-t-B)))
    return n,d,k,sl,X

def brute(D,H,C,T,L):
    # Untransformed flag with unrestricted coefficient shifts.
    from math import comb
    pivots={}
    n=degree=0
    for j in range(T//3+1):
        for e in range((T-3*j)//2+1):
            for q in range(T-3*j-2*e+1):
                if e+2*j>C or q+e+j>H: continue
                for i in range(D-q-e-j+1):
                    n+=1
                    degree+=i+q+e+j
                    col={}
                    for x in range(i+1):
                        for y in range(i-x+1):
                            for z in range(i-x-y+1):
                                w=i-x-y-z
                                a=x+2*y+3*z+4*w
                                if a>=L:continue
                                c=comb(i,x)*comb(i-x,y)*comb(i-x-y,z)
                                col[a,x+q,y+e,z+j,w]=(-1)**y*c%P
                    for m in range(max(0,L-i)):
                        row={(a+m,*v):c for (a,*v),c in col.items() if a+m<L}
                        while row:
                            key=min(row)
                            if key not in pivots:
                                inv=pow(row[key],-1,P)
                                pivots[key]={v:c*inv%P for v,c in row.items()}
                                break
                            x=row[key]
                            for v,c in pivots[key].items():
                                val=(row.get(v,0)-x*c)%P
                                if val:row[v]=val
                                else:row.pop(v,None)
    return n,degree,len(pivots)

def test(b,h,c,r,D,H,C,T,L,s,show=True):
    n,d,j,_,X=data(D,H,C,T,L)
    m,e,f,slope=fast(D-b,H-h,C-c,T-r,L-s)
    if show and b<30:assert (m,e,f,slope)==data(D-b,H-h,C-c,T-r,L-s,False)[:4]
    score=min(price(b,(D,T,0,0),K,A,a)for a in range(13))+zero(b,K,A)
    gap=(n-m)*A*L-K*(d-e-b*m)-N*(j+X-f)
    cutoff=N*s+(gap-1)//slope
    assert n>m and d>e+b*m and slope>0 and score<LIMIT
    assert 0<gap-(cutoff-N*s)*slope<=slope
    if show:print('Four-cap',b,h,c,r,'n d JL JU',n,d,j,j+X,'cofactor',m,e,f,slope,'cutoff',cutoff,'price',score,flush=True)
    return cutoff

def check():
    checks=0
    for H in range(1,5):
        D=H+1
        for C in range(1,2*H+1):
            for T in range(H,H+C+1):
                for L in (3,7,10):
                    n,d,k,sl,X=data(D,H,C,T,L)
                    n2,d2,r=brute(D,H,C,T,L)
                    assert (n,d)==(n2,d2) and k<=r<=k+X
                    assert (n,d,k,sl)==fast(D,H,C,T,L)
                    assert k-sl==data(D,H,C,T,L-1)[2]
                    checks+=1
    for H,C,T in ((14,13,14),(13,19,21),(19,20,32),(27,19,37),(61,45,97)):
        L=3*H+C-T
        D=4*H
        vals=data(D,H,C,T,L)
        assert vals==data(D,H,C,T,L,True,False)
        assert vals[:4]==fast(D,H,C,T,L)
    print('Direct physical rank matrices and grouped correction tests',checks,5,flush=True)
    test(7,4,2,4,581,158,114,268,442,4)
    test(7,4,3,5,581,158,114,268,442,4)
    entries=[]
    for h in range(1,13):
        for c in range(2,min(2*h,6)+1):
            for r in range(max(4,h,c+(c+1)//2),min(12,h+c)+1):
                q=test(30,h,c,r,981,286,206,471,746,21,(h,c,r)==(12,6,12))
                entries.append((q,h,c,r))
    print('Full b30 profiles',len(entries),'minimum cutoff and h,c,r',min(entries))
    print('Below H0=9 target',sorted(x for x in entries if x[0]<21*N+1440))
    assert len(entries)==152 and min(entries)==(5494297,12,6,12)
    assert [(h,c,r) for q,h,c,r in entries if q<21*N+1440]==[(11,6,12),(12,6,12)]
    print('ENHANCE_EXACT_OK')

if __name__=='__main__':
    check()

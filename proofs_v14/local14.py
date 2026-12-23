"""Physical derivatives, exact leading coefficients and two controls."""
from math import comb

P=2130706433
N=262144
origin=(0,0,0,0,0)
one={origin:1}
t,z,e,w,eta=({tuple(int(i==j) for i in range(5)):1} for j in range(5))

def clean(d):
    return {i:v%p for i,v in d.items() if v%p}

def add(*terms):
    out={}
    for term in terms:
        for i,v in term.items():
            out[i]=out.get(i,0)+v
    return clean(out)

def mul(*terms):
    val=one
    for term in terms:
        out={}
        for i,u in val.items():
            for j,v in term.items():
                if i[0]+j[0]>lim:continue
                m=tuple(a+b for a,b in zip(i,j))
                out[m]=out.get(m,0)+u*v
        val=clean(out)
    return val

def scale(a,q):
    return clean({i:a*x for i,x in q.items()})

def power(f,n):
    out=one
    for _ in range(n):
        out=mul(out,f)
    return out

def derivative(f,j):
    return clean({m[:j]+(m[j]-1,)+m[j+1:]:a*m[j] for m,a in f.items() if m[j]})

def order(f):
    return min((i[0] for i in f),default=lim+1)

def coefficient(f,a):
    return {m[1:]:v for m,v in f.items() if m[0]==a}

def shift(word):
    return add(scale(word,one),mul(t,z),scale(-1,mul(t,t,e)),
               mul(t,t,t,w),mul(t,t,t,t,eta))

def chain(r,y1,z1,e1,w1):
    assert derivative(r,4)==mul(t,t,t,t,y1)
    assert derivative(r,3)==add(w1,mul(t,t,t,y1))
    assert derivative(r,2)==add(e1,scale(-1,mul(t,t,y1)))
    assert derivative(r,1)==add(z1,mul(t,y1))
    s=order(r)
    assert s<=lim and order(w1)>=max(0,s-1)
    q=coefficient(derivative(r,4),s)
    assert bool(q)==(order(w1)==s-1)
    if q:
        assert s>=4
        for i,partial in enumerate((w1,e1,z1,y1),1):
            assert order(partial)==s-i
            assert coefficient(partial,s-i)=={m:(-1)**i*v%p for m,v in q.items()}
    return s,order(w1)

def general():
    global lim
    lim=16
    for a,b,c,d in ((1,1,1,1),(5,2,0,1),(3,0,1,2),(0,1,0,3),(2,1,0,0)):
        for word in (0,17):
            slots=[(shift(word),a),(z,b),(e,c),(w,d)]
            def coeff(i):
                return mul(power(t,3),*(power(f,n-int(i==j)) for j,(f,n) in enumerate(slots)))
            chain(coeff(-1),*(scale(n,coeff(i)) if n else {} for i,(_,n) in enumerate(slots)))

    # Higher W degrees and equality at several uncapped orders.
    y=shift(0)
    base=add(y,scale(-1,mul(t,z)),mul(t,t,e),scale(-1,mul(t,t,t,w)))
    for m in (1,2,3):
        for i in (0,1,3):
            R=mul(power(t,i),power(base,m))
            q=scale(m,mul(power(t,i),power(base,m-1)))
            assert chain(R,q,scale(-1,mul(t,q)),mul(t,t,q),scale(-1,mul(t,t,t,q)))==(4*m+i,4*m+i-1)

def top(n,k,b):
    global lim
    total=(b-1)*k+3
    a,r=divmod(total,n)
    assert a>=2 and a*n+r==total
    assert max(5*k-4,total+k-3)==b*k
    # Local model at 1 for the factors with a common exponent.
    # The extra simple factor is either t or a unit.
    lim=max(a+2,8)
    y=shift(0)
    P0=power(domain(n),a)
    for extra in (0,1):
        v=mul(P0,power(t,extra))
        R=add(power(y,b),mul(y,power(z,4)),mul(v,w))
        yy=add(scale(b,power(y,b-1)),power(z,4))
        zz=scale(4,mul(y,power(z,3)))
        assert chain(R,yy,zz,{},v)==(1,a+extra)
        if b>=6 and n==N:
            j=b-3
            assert a+1<=j and max(6*k-5,(j+2)*k-5)<=b*k
            ext=add(power(y,b),mul(y,power(z,5)),mul(v,w),mul(power(y,j),e,w))
            ry=add(scale(b,power(y,b-1)),power(z,5),scale(j,mul(power(y,j-1),e,w)))
            rz=scale(5,mul(y,power(z,4)))
            re=mul(power(y,j),w)
            rw=add(v,mul(power(y,j),e))
            assert chain(ext,ry,rz,re,rw)==(1,a+extra)
    return total

def domain(n):
    return clean({(i,0,0,0,0):comb(n,i) for i in range(1,min(n,lim)+1)})

def inverse_series(n):
    # 1 minus (1+T) raised to the negative reciprocal of n.
    alpha=-pow(n,-1,p)
    terms=[]
    v=1
    for j in range(1,4):
        v=v*(alpha-j+1)*pow(j,-1,p)%p
        terms.append(scale(-v,power(t,j)))
    return add(*terms)

def allsites(n,k,g):
    global lim
    assert n&(n-1)==0 and (p-1)%n==0
    assert pow(g,n,p)==1 and pow(g,n>>1,p)==p-1
    lim=3
    H=inverse_series(n)
    slots=[power(H,j) for j in range(1,4)]
    # Evaluate the three sparse polynomials at X=1+t.
    lim=6
    D=domain(n)
    X=add(one,t)
    bs=[]
    for j,q in enumerate(slots,1):
        value=add(*(scale(v,power(D,m[0])) for m,v in q.items()))
        bj=scale((-1)**j,mul(power(X,j),value))
        assert order(add(bj,scale(-(-1)**j,power(t,j))))>=4
        assert j+3*n+k-j<=10*k
        bs.append(bj)
    assert order(bs[2])==3
    assert 2*n+6*k-4<=10*k
    y=shift(0)
    nonlinear=mul(D,D,y,y,power(z,4))
    assert order(nonlinear)==4
    R=add(power(y,10),y,mul(bs[0],z),mul(bs[1],e),mul(bs[2],w),nonlinear)
    yy=add(scale(10,power(y,9)),one,scale(2,mul(D,D,y,power(z,4))))
    zz=add(bs[0],scale(4,mul(D,D,y,y,power(z,3))))
    assert chain(R,yy,zz,bs[1],bs[2])==(4,3)
    assert coefficient(derivative(R,4),4)=={(0,0,0,0):1}
    ext=add(R,mul(D,D,y,y,e,w))
    ry=add(yy,scale(2,mul(D,D,y,e,w)))
    re=add(bs[1],mul(D,D,y,y,w))
    rw=add(bs[2],mul(D,D,y,y,e))
    assert 2*n+4*k-5<=10*k
    assert chain(ext,ry,zz,re,rw)==(4,3)
    assert 3*n<=9*k+3
    return 4*n,3*n,n

def check():
    global p,lim
    for p,n,k,g in ((97,8,5,64),(P,N,131272,1816824389),(P,N,134920,1816824389)):
        general()
        tops=[top(n,k,b) for b in range(5,31)]
        print("Field, sites, degree",p,n,k)
        print("Top-free separant totals b=5,10,30",tops[0],tops[5],tops[-1])
        print("All-site orders, separant, equality count",*allsites(n,k,g))
    for k in range(131272,134921):
        assert 4*N-1+k-1<=10*k and 2*N+6*k-4<=10*k
        assert all((b-1)*k+3>=2*N for b in range(5,31))
        assert all((b-1)*k+3<(b-3)*N for b in range(6,31))
    print("LOCAL14_EXACT_OK")

if __name__=="__main__":check()

from flags import K,A,N,P
from light14 import B,C,D,G,F,S,identities,probe,pivots,at,reduce_row
from quadratic import deriv
from tune14 import cutoff
from itertools import product
from functools import cache
Q=((C,1,1),(D,0,3))
T=((B,2,1),(C,1,4),(D,0,10))
U=((C,2,1),(D,1,3))
CC=((C,3,1),)
EQ=identities+[at('D1'),CC,at('C2'),((B,2,3),(C,1,2)),((B,1,3),(C,0,4)),Q,((B,2,1),(D,0,-2))]
PR=[at('B0'),at('C0')]
J=((F,1,1),(G,0,3))
V=((F,1,1),(G,0,1))
G1=at('G1')
GG=((G,2,1),(D,0,-1))
H=((G,1,2),(B,1,-1))
ME=[1]*9+[0]*9
def layer(pol,i):
    from math import comb
    return tuple((q,j+i,c*comb(i+j,i))for q,j,c in pol if j+i<=S[q])
def wt(pol):
    h={10-sum(q)-j for q,j,c in pol}
    assert len(h)==1 and all(z+2*e+3*w==5 for (z,e,w),j,c in pol)
    return min(h)
def systems(eq,prior=()):
    pv=pivots(S,8,eq)
    out=[]
    for m,s in product(range(2),range(9)):
        p=pv[s].copy()
        for pol in prior:
            wt(pol)
            for r in range(s):
                row=reduce_row(probe(r,m,pol),p)
                if row:
                    v=max(row)
                    inv=pow(row[v],-1,P)
                    p[v]={k:c*inv%P for k,c in row.items()}
        out.append((m,s,p))
    @cache
    def order(pol,loc=None):
        return [next((r for r in range(s) if reduce_row(probe(r,m if loc is None else loc,pol),p)),s)
          for m,s,p in out]
    return order
def charges(e):
    p=systems(e)
    return 5*K+5,-2,p(at('D0'))[:9]+p(at('B0'),0)[9:]
def cap(order,p0,pol,n,clear=False):
    v=order(pol)
    if not clear:
        v[9:]=[min([p0(layer(pol,i),0)[s] for i in range(n+1)]) for s in range(9,18)]
    return wt(pol)*K+5,n,v
def leading(p0,j,r=1):
    # after division by (LY-M)^r
    pol=G1 if r==1 else H
    w=p0(at('G'+str(j)))[:9]
    v=[min(p0(layer(pol,i),0)[s] for i in range(j-r))for s in range(9,18)]
    return (7-j)*K+5,-r,w+v
def group(j):
    e=EQ+[at('G'+str(i)) for i in range(j+1,6)]
    p0=systems(e)
    p=systems(e,PR+[G1])
    yield [charges(e),cap(systems(e,PR),p0,G1,4)]
    if j>=3:
        ls=[charges(e),leading(p0,j)]
        if j==4:
            yield ls+[cap(p,p0,GG,2)]
            p=systems(e,PR+[G1,GG])
            ls=[charges(e),leading(p0,j,2)]
        if j==3:yield ls
        else:yield ls+[cap(p,p0,V,7)]
    if j==2:
        yield [charges(e),cap(p,p0,GG,2)]
        yield [charges(e),cap(p,p0,at('G0'),2)]
def fixed():
    pr=PR+[G1,V]
    for pol in [GG,at('G3'),at('F1'),at('G4'),at('G5'),at('F2'),None]:
        o=systems(EQ,pr)
        cols=[(5*K+5,0,o(at('D0'))),(K+N-A+5,0,ME),(5,0,o(at('F8')))]
        if pol is not None:
            cols.append((wt(pol)*(K+5)+5,0,o(pol)))
            pr.append(pol)
        yield cols
def last():
    eq=EQ+[((G,0,2),(B,0,-1))]+[at('G'+str(i))for i in range(3,6)]
    p=systems(eq)
    q=systems(eq,PR)
    d=charges(eq)
    col=cap(q,p,at('F1'),7)
    rows=list(zip(*(p(layer(J,i),0)[:9] for i in range(8))))
    print('J rows',rows)
    ds=[deriv(v) for v in rows]
    print('J derivative charges',ds)
    assert all(min(rows[s][:6])>=1 for s in (7,8))
    yield [d,col,(42*K+65,0,ds*2)]
    yield [d,col,(K+N-A+10,0,[0]*7+[1,1]+[0]*7+[1,1])]
# A certificate (l,a,m...) means l*s <= a + sum_i m_i order_i.
FIRST=(2,6,2,1)
STAGES={
    5:(FIRST,(5,11,5,4,2)),
    4:(FIRST,(2,9,1,0,1),(7,32,0,7,2)),
    3:(FIRST,(1,5,0,1)),
    2:(FIRST,(2,9,1,1),(2,8,1,1)),
    'fixed':((2,9,1,0,0,1),(1,5,0,0,0,1),(3,11,1,0,0,2),
             (1,3,0,3,1,1),(1,0,1,4,0,1),(3,13,2,0,0,1),(1,2,1,3,1)),
    'last':((42,160,7,2,5),(7,20,7,2,5)),
}
def verify(cols,proof,extra=0,limit=cutoff(K,A)):
    l,a,*mult=proof
    assert len(mult)==len(cols) and min(proof)>=0 and l>0
    assert sum(m*y for m,(x,y,row) in zip(mult,cols))<=0
    assert all(len(row)==18 and min(row)>=0 for x,y,row in cols)
    for i in range(18):
        assert l*(i%9)<=a+sum(m*row[i] for m,(x,y,row) in zip(mult,cols))
    cap=extra+(a*N+sum(m*x for m,(x,y,row) in zip(mult,cols)))//l
    assert cap<=limit,(proof,cap)
    return cap

def controls():
    from math import comb
    assert P==2130706433 and 42*K+65<P
    assert max(z+2*e+3*w for z,e,w in S)==5
    for q,h in S.items():
        for u in product(*(range(n+1) for n in q)):
            assert S[u]>=h
    for pol in EQ+PR+[J,V,GG,H]:
        wt(pol)
    # Check the center identities, Hasse derivative at the center, and
    # truncated convolution by a primitive factor over the prime field.
    for m,d,g,h in product(range(3),repeat=4):
        b=[2*d*m*m,-4*d*m,2*d]
        c=[3*d*m,-3*d]
        a=[g,h,d,3,h+2]
        def peval(f,x,i):
            return sum(comb(j,i)*f[j]*pow(x,j-i,P)for j in range(i,len(f)))%P
        for x in range(4):
            assert (9*d*peval(b,x,0)-2*peval(c,x,0)**2)%P==0
            assert (3*peval(b,x,1)+4*peval(c,x,0))%P==0
            assert (4*peval(a,x,2)-2*peval(b,x,2)-4*(9*x+6*(h+2)*x*x))%P==0
        for r in (1,2):
            v=[comb(r,j)*pow(h,j,P)*pow(d+1,r-j,P)%P for j in range(r+1)]
            y=[]
            for i in range(len(a)):
                b0=sum(v[j]*a[i-j] for j in range(min(r,i)+1))
                y.append((b0-sum(v[j]*y[i-j] for j in range(1,min(r,i)+1)))*pow(v[0],-1,P)%P)
            assert y==a

V1=((F,1,1),(B,0,1),(G,0,1))
A1=((F,2,1),(B,1,1),(C,0,1),(G,1,1))
A2=((B,2,1),(D,0,-3),(G,2,1))
R1=((B,2,1),(D,0,-2))
X1=((B,1,1),(C,0,2),(G,1,1))

def cubic_cols(eq,both):
    p=systems(eq)
    x,y=p(Q,0)[9:],p(T,0)[9:]
    cols=[(3*K+5,-2,p(CC)[:9]+[min(a,b)if both else a for a,b in zip(x,y)])]
    if both:
        cols.append((4*K+5,-1,p(at('D1'))[:9]+y))
    return cols

def cubic_fixed(both):
    eq=identities if both else identities+[at('D1'),T]
    pr=[U,Q,R1,V1]
    if not both:pr.append(at('B0'))
    cols=cubic_cols(eq,both)
    if both:
        steps=(A1,A2,at('B0'),at('F0'),at('F1'),at('B1'),at('C0'),at('F2'),at('B4'))
        proofs=((5,20,3,2,0,3,2),(3,14,1,0,0,5,2),
                (3,12,1,0,0,2,2),(3,14,2,0,0,1,1),(3,12,1,0,0,4,2),
                (1,3,0,0,1,1,1),(1,3,0,0,1,1,1),(3,10,3,0,0,0,2),(2,6,0,0,6,1,2))
    else:
        steps=(A1,A2,at('G3'),at('F0'),None)
        proofs=((3,15,2,0,2,1),(3,14,1,0,5,2),(1,5,0,0,1,1),(3,14,2,0,1,1),(1,3,1,3,1))
    bounds=[]
    for pol,proof in zip(steps,proofs,strict=True):
        p=systems(eq,pr)
        tests=[(x,0,row) for x,y,row in cols]+[(K+5+N-A,0,ME),(5,0,p(at('F8')))]
        if pol is not None:
            tests.append((wt(pol)*(K+5)+5,0,p(pol)))
            pr.append(pol)
        bounds.append(verify(tests,proof,40))
    print('Cubic fixed',int(both),bounds)

def cubic():
    p=systems(identities,[U,Q,R1])
    x=verify(cubic_cols(identities,True)+[(7*K+5,7,p(V1)[:9]+[0]*9)],(10,35,10,5,3))
    print('Cubic both',x)
    cubic_fixed(True)
    cubic_fixed(False)

def stage_limits(k):
    # (q, alpha, beta, gamma) in proof
    assert 131272<=k<=K
    return ((19*N+13*(3*k+5)+6*(6*k+5))//8,
            (67*N+3*(3*k+5)+2*(42*k+65))//16)

def endpoint(a):
    lo,hi=201,3850
    assert max(stage_limits(131071+lo))<=cutoff(131071+lo,a)
    while hi-lo>1:
        x=(lo+hi)//2
        k=131071+x
        if max(stage_limits(k))<=cutoff(k,a):
            lo=x
        else:
            hi=x
    return lo

def cubic_zero():
    eq=identities+[at('D1'),T]
    pr=[U,Q,R1,at('B0')]
    c0=cubic_cols(eq,False)
    p0=systems(eq)
    p=systems(eq,pr)
    v=verify(c0+[cap(p,p0,X1,4)],(8,19,13,6),limit=1887478)
    assert v==stage_limits(K)[0]
    print('Cubic d zero X1',v)
    p=systems(eq,pr+[X1])
    # G5 nonzero.
    row=p0(at('G5'))[:9]+[min(p0(layer(X1,i),0)[s] for i in range(4)) for s in range(9,18)]
    v=verify(c0+[(2*K+5,-1,row),cap(p,p0,V1,7)],(5,15,5,5,2))
    print('Cubic d zero G5 nonzero',v)
    # G5 zero. Use the degree seven polynomial V1.
    eq=eq+[at('G5')]
    p0=systems(eq)
    p=systems(eq,pr+[X1])
    rows=list(zip(*(p(layer(V1,i),0)[:9]+p0(layer(V1,i),0)[9:] for i in range(8))))
    assert all(min(rows[s][:6])>=1 for s in (7,8,16,17))
    ds=[deriv(row) for row in rows]
    print('Cubic d zero G5 zero derivative orders',ds)
    c0=cubic_cols(eq,False)
    v=verify(c0+[(42*K+65,0,ds)],(16,67,3,2),limit=1881959)
    assert v==stage_limits(K)[1]
    r=verify(c0+[cap(p,p0,V1,7),(K+10+N-A,0,([0]*7+[1,1])*2)],(5,21,5,1,4))
    print('Cubic d zero G5 zero caps',v,r)
    print('Center endpoints',[(a,endpoint(a)) for a in (178808,178779,178759,178740,178469)])
from light14 import unpack
from polar14 import norm,mm
from math import comb
MOMENTS=(
    ((35,'F1','G5'),(35,'G0','G5')) + tuple((a*b,u,v)for a,u in ((-1,'F5'),(-1,'G4'),(1,'C3'))for b,v in ((1,'G1'),(1,'B1'),(2,'C0'))),
    ((18,'G1','G3'),(-9,'G2','G2'),(-18,'G2','D0'),(-12,'G2','C1'),(18,'G3','B1'),(36,'G3','C0'),(-144,'G4','B0'),(-1,'C1','C1')),
    ((-504,'F4','F8'),(315,'F5','F7'),(315,'G4','F7'),(-315,'C3','F7'),
     (-135,'F6','F6'),(-225,'F6','G5'),(840,'C2','F8'),(-630,'G3','F8'),(-90,'G5','G5')),
)
def moments():
    from collections import defaultdict
    eq=identities+[at('D1'),T]
    pv=pivots(S,8,eq)
    from nonic import clean_eq
    base=clean_eq(S,eq)
    match=[]
    for s in range(9):
        rows=pv[s].copy()
        for h in [U,Q,R1,at('B0')]:
            for r in range(s):
                v=reduce_row(probe(r,0,h),rows)
                if v:
                    k=max(v)
                    rows[k]={q:a*pow(v[k],-1,P)%P for q,a in v.items()}
        match.append(rows)
    def col(tag,s,m):
        q,j=unpack(tag)
        out={}
        for a in range(s+1):
            for i in range(j,S[q]+1):
                row=norm({(q,i):1},base) if m==2 else norm({(a,i,*q):1},pv[s] if m else match[s])
                for v,z in row.items():
                    out[a,i-j,(v,)]=comb(i,j)*z%P
        return out
    caps=[(9,6),(10,4),(4,0)]
    y=[]
    for h,(rel,(w,n)) in enumerate(zip(MOMENTS,caps)):
        orders=[[],[]]
        for s,m in list(product(range(9),range(2)))+[(0,2)]:
            row=defaultdict(int)
            for a,i,j in rel:
                assert wt(at(i))+wt(at(j))==w
                for k,b in mm(col(i,s,m),col(j,s,m),s+1).items():
                    row[k]=(row[k]+a*b)%P
            if m<2:
                orders[m].append(min([a for (a,j,v),b in row.items() if b and (j==0 or m)],default=s+1))
            else:
                assert all(j<=n for (a,j,v),b in row.items()if b)
        y.append((w*K+10,n,orders[0]+orders[1]))
        print('moment',h,orders)
    p=systems(eq,[U,Q,R1,at('B0')]); p0=systems(eq)
    b=cubic_cols(eq,False)
    print('Moment caps',verify(b+[y[0]],(2,5,3,1)),verify(b+[y[1]],(8,31,7,3)),verify(b+[cap(p,p0,X1,4),y[2]],(5,24,3,1,2),limit=1878931))
    def new_limit(k):
        return (24*N+3*(3*k+5)+6*k+5+2*(4*k+10))//5
    assert new_limit(K)==1878931
    assert new_limit(131071+3833)<=cutoff(131071+3833,A)
    assert new_limit(131071+3834)>cutoff(131071+3834,A)
def check():
    controls()
    cubic()
    cubic_zero()
    moments()
    for j,proofs in STAGES.items():
        tests=fixed() if j=='fixed' else last() if j=='last' else group(j)
        ans=[verify(cols,proof,40 if j=='fixed' else 0) for cols,proof in zip(tests,proofs,strict=True)]
        print('Center',j,ans)
    print('CENTER15_EXACT_OK')
if __name__=='__main__':check()

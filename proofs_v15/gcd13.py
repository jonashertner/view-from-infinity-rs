"""Cross-resultant obstruction between EW and weight-five polar polynomials."""
from math import comb
from flags import P,A,K,N
from nonic import pivots,clean_eq,table
from nine import shifted,reduce_row
from lin13 import B,C,D,F,G,P8,residual,weight
from quadratic import cross
from group13 import cutoff

Q3=((F,1,1),(B,0,1),(G,0,1))
Q4=((F,2,1),(B,1,1),(G,1,1),(C,0,1))
CHAINS={
 5:[((G,5,1),(C,4,-1)), Q4,Q3, ((F,3,1),(D,0,1)), ((F,4,1),)],
 6:[Q4, ((F,6,5),(C,4,-2)), ((F,5,10),(G,4,-4),(C,3,-3)),
    ((D,2,1),), ((F,4,2),(G,3,-1),(C,2,-1)), Q3],
 7:[Q3, ((F,7,1),)],
 8:[Q3],
}


def polar(sup,pv,ex,pol):
    grades={(sum(q)+j,weight(q))for q,j,c in pol}
    assert len(grades)==1
    l,r=grades.pop()
    assert r==5 and len({(q,j)for q,j,c in pol})==len(pol)
    deg=max((i for i in range(11-l)if reduce_row(
        {(q,i+j):c*comb(i+j,j)%P for q,j,c in pol if i+j<=sup.get(q,-1)},ex)),default=-1)
    orders=[]
    for s,v in enumerate(pv):
        def test(a,i):
            return reduce_row({(a,i+j,*q):c*comb(i+j,j)%P
                               for q,j,c in pol if i+j<=sup.get(q,-1)},v)
        orders.append(tuple(next((a for a in range(s)if test(a,i)),s)for i in range(deg+1)))
    return l,deg,orders


def cap(cost,vals):
    return min(((j-i)*cost+N*max(s*(y-x)-(j-i)*v for s,v in enumerate(vals)))//(y-x)
               for i,x in enumerate(vals)for j,y in enumerate(vals)if i<j and x<y)


def steps(d,h):
    sup=residual(h)
    sup[F]=d
    if d<=6 and sup[G]==6:
        m,V=table(sup,pivots(sup,10-h,[P8]),10,((G,6,1),))
        assert m==K+5
        assert 2*m+N*max(s-2*x for s,(x,y)in enumerate(V))<=1842714
        sup[G]=5
    prev=[P8]
    for pol in CHAINS[d]:
        if shifted(sup,prev).get(F,-1)<d:break
        pv=pivots(sup,10-h,prev)
        ex=clean_eq(sup,prev)
        l,emax,W=polar(sup,pv,ex,pol)
        if emax<0:continue
        _,check,V=polar(sup,pv,ex,((F,0,1),))
        assert check==d and emax<d
        if d==5 and pol==Q4:
            _,ee,X=polar(sup,pv,ex,Q3)
            assert max(cap((8*e+7*d-d*e)*K+5*(d+e),
                           [cross(x,y[:e+1]) for x,y in zip(V,X)])for e in range(ee+1))<=1872772
        bounds=[]
        for e in range(emax+1):
            values=[cross(x,y[:e+1])for x,y in zip(V,W)]
            bounds.append(((8*e+(10-l)*d-d*e,5*(d+e)),values))
        yield bounds
        prev.append(pol)
    assert shifted(sup,prev).get(F,-1)<d


def bound(rows,k):
    return max(cap(u*k+v,vals)for (u,v),vals in rows)


def squarefree7():
    from quadratic import deriv
    from sensitiv import cutoff as extended
    auth=[]
    for h in (0,1,2):
        sup=residual(h)
        sup[F]=7
        if h<2:
            pv=pivots(sup,10-h,[P8])
            _,_,V=polar(sup,pv,clean_eq(sup,[P8]),((F,0,1),))
            m,U=table(sup,pv,10,((G,6,1),))
            assert m==K+5
            for s,(v,(i,j))in enumerate(zip(V,U)):
                assert 10*s<=39+7*i+deriv(v)
            assert (39*N+7*m+55*K+65)//10==1858875
            sup[G]=5
        pv=pivots(sup,10-h,[P8])
        _,_,V=polar(sup,pv,clean_eq(sup,[P8]),((F,0,1),))
        _,e,W=polar(sup,pv,clean_eq(sup,[P8]),Q3)
        assert e==6
        auth.append(((55,65),[cross(x,y)for x,y in zip(V,W)]))
    assert bound(auth,K)==1883976
    for a in (178808,178779,178759,178740,A):
        lo,hi=200,3850
        while lo+1<hi:
            m=(lo+hi)//2
            k=131071+m
            if bound(auth,k)<=extended(5,k,a):lo=m
            else:hi=m
        print('EW primitive squarefree seven, Q3 common factor, agreement and height',a,lo)


def check():
    for d in range(5,9):
        rows=[]
        for h in range(3):
            if residual(h)[F]<d:continue
            stages=list(steps(d,h))
            print('EW irreducible degree, top, successive caps',d,h,[bound(stage,K)for stage in stages])
            for stage in stages:rows.extend(stage)
        limits=[]
        for a in (178808,178779,178759,178740,A):
            lo,hi=200,3850
            while lo+1<hi:
                mid=(lo+hi)//2
                k=131071+mid
                if bound(rows,k)<=cutoff(k,a):lo=mid
                else:hi=mid
            limits.append(lo)
        print('EW irreducible degree, last heights',d,*limits)
        assert min(limits)==3849 or d>=7
    squarefree7()
    print('GCD13_OK')

if __name__=='__main__':
    check()

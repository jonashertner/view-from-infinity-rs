"""Profile search using cumulative order distributions, all integer."""
from functools import cache
from flags import K,N,A,LIMIT,SCORES
from weighted import price
from prices import zero
D=800
B=221
C=156
L=610

@cache
def chart(b):
    return min(range(13),key=lambda a:price(b,(D,B,C,0),K,A,a))

def bound(b,k,a):
    return zero(b,k,a)+price(b,(D,B,C,0),k,a,chart(b))

def exponent(t,v,n,c):
    h=min(v,c-v)
    m=min(2*(t-v)+3*(h-n),2*(c-v)+h-n)
    assert 0<=m<=3*t
    return 2*t+v+n-m

def make(c):
    # Sums of 1,t and t squared, by exponent, for each prefix.
    size=5*B+1
    rows=[[0,0,0] for i in range(size)]
    for t in range(B+1):
        for v in range(min(c,t)+1):
            for n in range(min(v,c-v)+1):
                r=rows[exponent(t,v,n,c)]
                r[0]+=1
                r[1]+=t
                r[2]+=t*t
        if t>=B-12:yield t,[tuple(r) for r in rows]

def pair(x):
    return x*(x+1)//2 if x>0 else 0

def stats(d,b,l,arr):
    count=degree=rank=slope=0
    for i,(n,s,u) in enumerate(arr):
        count+=(d+1)*n-s
        degree+=pair(d)*n-(u-s)//2
        y=l-i
        if y>0:
            rank+=((b+1)*n-s)*y+n*(pair(y-1)-pair(y-1-d+b))
            slope+=(b+1+min(y-1,d-b))*n-s
    return count,degree,rank,slope

def sweep():
    from mixed import data
    orig=stats(D,B,L,dict(make(C))[B])
    assert orig[:3]==data(D,B,C,L) and orig[3]==orig[2]-data(D,B,C,L-1)[2]
    print('Original count degree rank slope',orig,flush=True)
    results={b:[] for b in range(6,31)}
    for g in range(2,7):
        hist=dict(make(C-g))
        for b in results:
            for h in range(1,min(b,12)+1):
                if g>2*h:continue
                d=D-b
                u=B-h
                z=hist[u]
                def trial(s):
                    cnt,deg,j,sl=stats(d,u,L-s,z)
                    n=orig[0]-cnt
                    delta=orig[1]-deg-b*cnt
                    assert min(n,delta,sl)>0
                    gap=n*A*L-K*delta-N*(orig[2]-j)
                    return N*s+(gap-1)//sl
                s=2*b//3
                while True:
                    cutoff=trial(s)
                    if cutoff>=N*(s+1):s+=1
                    elif cutoff<N*s:s-=1
                    else:break
                results[b].append((cutoff,h,g,s))
        for b,h in ((6,3),(15,9),(30,12)):
            cbox=(D-b,B-h,C-g)
            li=L-2*b//3
            moment=stats(*cbox[:2],li,hist[B-h])
            assert moment[:3]==data(*cbox,li)
            assert moment[3]==moment[2]-data(*cbox,li-1)[2]
    print('b profiles cutoff worst H,c tangent top threshold lex horizontal1 y maximum a whole-list-if-pass slack')
    for b,entries in results.items():
        cutoff,h,g,s=min(entries)
        top=b-(cutoff-48*b)//N
        full=bound(b,K,A)
        assert 0<full<LIMIT and N*(b-top)+48*b<=cutoff
        ymax=min(b-1,(cutoff-N-(b-1)*K-3)//(N-A))
        assert N+(b-1)*K+3+ymax*(N-A)<=cutoff
        assert full>=b
        print(b,len(entries),cutoff,h,g,s,top,ymax,chart(b),full,LIMIT-full)
    print('PROFILE_EXACT_OK')
if __name__=='__main__':sweep()

"""Necessary equations for every outstanding degree-seven EW pattern."""
from math import comb
from itertools import product
from lin13 import F,B,C,D,G,P8,residual
from nonic import pivots,clean_eq
from gcd13 import polar,Q4
from nine import reduce_row
from sq13 import U,H
from flags import P,K,N,A,SCORES
from tune14 import cutoff

def one(q,i):return ((q,i,1),)
f=one(F,7)
g=one(G,6)
b=one(B,5)
d=one(D,2)
def joined(G6):
    ss=residual(1)
    if not G6:
        for q,j in residual(2).items():
            ss[q]=max(ss[q],j)
        ss[F]=7
        ss[G]=5
        ss[D]=1
    return ss

def check(seq,ss):
    p=pivots(ss,10,seq)
    ex=clean_eq(ss,seq)
    def rows(v):
        return polar(ss,p,ex,v)[2]
    return rows

def scalars(fn,*pols):
    vec=[[c for c, in fn(z)]for z in pols]
    return [sum(col)for col in zip(*vec,strict=True)]

def force(vals,base,cost):
    assert len(vals)==11 and all(s<=base+y for s,y in enumerate(vals))
    top=base*N+cost
    assert top<=cutoff(K,A)
    print('Order vector, constant, sum bound',vals,base,top)

def high():
    ss=joined(True)
    eq=[P8]
    fn=check(eq,ss)
    force(scalars(fn,g,f+g),6,2*K+10)
    eq.append(f+g)
    fn=check(eq,ss)
    force(scalars(fn,g,g,b),5,4*K+15)
    eq.append(b)
    for test in [((D,2,2),(B,4,-1)), ((D,2,3),(C,3,1))]:
        fn=check(eq,ss)
        force(scalars(fn,f,test),5,4*K+10)
        eq.append(test)

def low():
    ss=residual(1);ss[G]=5
    fn=check([P8],ss)
    force(scalars(fn,f,d),5,4*K+10)
    ss=joined(False)
    fn=check([P8],ss)
    vals=[min(a+d,b+c)for (a,b),(c,d)in zip(fn(U),fn(H),strict=True)]
    force(vals,5,4*K+10)
    return ss

def translated(ss):
    for q,h in ss.items():
        for r in product(*(range(a+1)for a in q)):
            assert ss[r]>=h
    def probe(v,shift,m,t):
        out={}
        for q,i,c in v:
            j=i+shift
            for z in range(j,ss[q]+1):
                key=(t,z,*q)
                out[key]=(out.get(key,0)+c*comb(j,i)*comb(z,j)*pow(m,z-j,P))%P
        return {k:v for k,v in out.items()if v}
    vals=[]
    for m in (0,1):
        for s,pv in enumerate(pivots(ss,10,[P8])):
            p=pv.copy()
            for z in (() if m else (U,H)):
                for a in range(s):
                    row=reduce_row(probe(z,0,m,a),p)
                    if row:
                        j=max(row)
                        inv=pow(row[j],-1,P)
                        p[j]={k:c*inv%P for k,c in row.items()}
            def order(q,i,extra=()):
                def ok(a):
                    row=probe(q,i,0,a)
                    for k,v in probe(extra,0,0,a).items():
                        row[k]=(row.get(k,0)+v)%P
                    return bool(reduce_row({k:v for k,v in row.items()if v},p))
                return next((a for a in range(s) if ok(a)),s)
            h=order(H,1-m)
            u=order(U,1-m)
            z=order(Q4,0) if m==0 else min([order(Q4,j)for j in range(4)]+[order(Q4,4,tuple((q,j,-3*c)for q,j,c in H))])
            assert 4*s<=22+3*h+2*u+z,(m,s,h,u,z)
            vals.append((h,u,z))
    top=(22*N+13*K+30)//4
    print('Q4 charges',vals,'upper',top)
    assert top==1880289
    for a in SCORES:
        hits=[h for h in range(201,3850) if (22*N+13*(131071+h)+30)//4<=cutoff(131071+h,a)]
        assert hits==list(range(201,max(hits)+1))
        print('A, Q4 last h',a,max(hits))

if __name__=='__main__':
    assert P>13*K+30
    high()
    translated(low())
    print('SEVEN15_EXACT_OK')

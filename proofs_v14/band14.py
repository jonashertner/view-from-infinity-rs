"""Weighted equality criteria and exact finite ranges on which a fee is needed."""
from sep14 import prices,TRIALS,limit,debit,N,K,A,LIMIT,SCORES

def criterion(row, histogram, k=K, agreement=A):
    b,r,D,T,g,q,a=row
    n,d,H,J,den,fee=prices(*row)
    omitted=0
    charge=0
    assert all(num>=0 for num in histogram.values())
    assert sum(histogram.values())==N
    for (s,p),num in histogram.items():
        assert min(s,p)>=0 and p>=s-1 and (p>=s or s>=4)
        if s>b:
            omitted+=num
        else:
            length=q-g*(s-int(p==s-1))
            charge+=num*debit(D,T,b,r,length,s)
    assert omitted<=r
    return n*((agreement-omitted)*q-3*g)-den*k-charge,fee

if __name__=='__main__':
    for row,t,w in zip(TRIALS[3:6],(16,14,14),(54208,26699,9231)):
        b,r,D,T,g,q,a=row
        n,d,H,J,den,fee=prices(*row)
        assert fee<=LIMIT
        edge=[s for s in range(4,b+1) if debit(D,T,b,r,q-g*(s-1),s)>H]
        assert edge==list(range(t,30))
        assert limit(row,A,K)==w
        print('b r equality range',b,r,t,29,'cutoffs',*[limit(row,A0,K) for A0 in SCORES])
        print('positive excesses',*[debit(D,T,b,r,q-g*(s-1),s)-H for s in edge])
        assert criterion(row,{(4,3):N})[0]>0
        # Independent check on the worst distribution at the sufficient cutoff.
        s=max(edge,key=lambda i:debit(D,T,b,r,q-g*(i-1),i))
        j=max(range(b+1),key=lambda i:debit(D,T,b,r,q-g*i,i))
        x=r if n*q>H else 0
        for v in (w,w+1):
            out=criterion(row,{(s,s-1):v,(j,j):N-v-x,(b+1,b):x})[0]
            assert (out>0)==(v==w)
    print('BAND14_EXACT_OK')

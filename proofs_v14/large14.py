"""Selected large box certificates and limitations of using just the four orders."""
import sep14 as s
from flags import N,K,A,SCORES,LIMIT
from rank13 import sample,ranks
from wider13 import cost

# b,r -> g,q,a,n,d,H,J
BIG={
 (10,5):(231,9245,6,78899977726,400944006920450,201360000942849,213852808979019),
 (30,4):(157,10795,30,111711642231,417370427620999,343710954293762,355790729974798),
 (30,5):(143,10534,19,123024315446,488669622862550,368071420404253,380187608999175),
}

def cap(b,r,k,a):
    g,q,_,n,d,h,j=BIG[b,r]
    return (n*(a*q-g*((b-1)*k+3))-k*d-N*h-r*max(0,n*q-h)-1)//(j-h)

def shadow(D,T,b,r,a):
    n,d=s.prep(D,T,b,r)
    p,e=divmod((b-1)*K+3,a)
    t=e*N//a
    assert 3<=p and p+2<=b and 0<e<t and 0<a-e<N-t
    assert all(p*a+e-(3-i)*a<=(b-1)*K+i for i in range(4))
    end=D+2*T
    assert end>=4*T and end-b-2>=T
    # Both low-degree corrections are zero from the terminal index onward.
    assert sample(T,0,0,end-T)==sample(T-r,0,0,end-b-T+r)==0
    assert ranks(T-1,T)[end][3]==ranks(T-1,T)[end][0]
    assert ranks(T-r-1,T-r)[end-b][3]==ranks(T-r-1,T-r)[end-b][0]
    assert s.total(T,D,end)>=s.total(T-r,D-b,end-p-1)
    def best(m,i,j):
        def value(l):
            co=s.total(T-r,D-b,l-j)
            correction=sample(T-r,0,0,l-j-T+r) if l>j else 0
            floor=max(0,s.total(T,D,l)-co-correction)
            if D==10000:
                # The actual debit used by the upper comparison.
                fee=s.debit(D,T,b,r,l,j) if l else 0
                assert fee>=floor
                return n*i*l-m*fee
            return n*i*l-m*floor
        return max((value(l),l)for l in range(end+1))
    x=best(t,e,p+2)
    y=best(N-t,a-e,p+1)
    gap=x[0]+y[0]-K*d
    assert gap<0,(D,T,b,r,a,x,y,gap)
    print('shadow D T b r A p e t L1 L0 rank_ceiling',D,T,b,r,a,p,e,t,x[1],y[1],gap,flush=True)

def main():
    for trial in [(800,344,10,5),(800,344,30,4),(800,344,30,12),
                  (700,344,30,4),(2376,1020,10,5)]:
        for a in SCORES:
            shadow(*trial,a)
    for (b,r),(g,q,w,n,d,h,j) in BIG.items():
        row=(b,r,10000,4300,g,q,w)
        assert s.prices(*row)[:4]==(n,d,h,j)
        assert all(s.limit(row,a,K)==cap(b,r,K,a) for a in SCORES)
        s.check(row)
        for a in SCORES:
            shadow(10000,4300,b,r,a)
    v=min(cost(30,12,i,10000,4300)for i in range(51))
    assert v>LIMIT
    print('D10000 T4300 b30 r12 minimum price among weights 0..50',v)
    print('LARGE14_EXACT_OK')

if __name__=='__main__':
    main()

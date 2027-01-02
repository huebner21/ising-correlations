"""Finite exact comparison of the two-forest identity for internal weights.
Both sides are multiplied by 2**k. Uses no numerical rounding."""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import comb

def scan(k,E,S):
    comp=[1<<x for x in range(k)]
    T=O=0
    for i,(u,v) in enumerate(E):
        if comp[u]==comp[v]:
            O|=1<<i
        elif (1<<i)&S:
            T|=1<<i
            z=comp[u]|comp[v]
            for a in range(k):
                if z&(1<<a):
                    comp[a]=z
    return T,O,set(comp)

def bits(s):
    while s:
        x=s&-s
        yield x.bit_length()-1
        s-=x

def exact(terms):
    out=Counter()
    for (a,j,l),v in terms.items():
        for i in range(a+1):
            for h in range(l+1):
                out[i+h+j]+=v*(-1)**i*comb(a,i)*comb(l,h)
    return out

def checks(k,E,sign):
    m=len(E)
    n=2**m
    a=Counter()
    b=Counter()
    for S in range(n):
        T,O,blocks=scan(k,E,S)
        if len(blocks)!=1:continue
        for x in range(2**k):
            minus=sum(((x>>E[i][0])^(x>>E[i][1]))&1 for i in bits(S))
            a[S.bit_count(),m-S.bit_count()+minus,0]+=(-1)**(minus+(sign&x).bit_count())
        if S!=T: continue
        ch=sign
        H=[]
        w=[]
        for i in bits(T|O):
            u,v=E[i]
            H.append((u,v))
            w.append(1+((O>>i)&1))
            if T&(1<<i):
                ch^=(1<<u)^(1<<v)
        for A in range(2**len(H)):
            F,Y,blocks=scan(k,H,A)
            if A!=F or any((ch&c).bit_count()%2 for c in blocks):continue
            pp=k-1+F.bit_count()
            jj=m-len(H)+sum(d for i,d in enumerate(w) if not ((F|Y)&(1<<i)))
            ll=sum(w[i]-1 for i in bits(F))
            assert k-1<=pp<=2*k-2 and pp+jj+ll<=2*m
            b[pp,jj,ll]+=1<<len(blocks)
    assert exact(a)==exact(b),(E,sign,a,b)

if __name__=='__main__':
    assert __debug__
    for k in range(1,5):
        pairs=list(combinations(range(k),2))
        na=ng=0
        for mask in range(2**len(pairs)):
            E=[pairs[i] for i in bits(mask)]
            if len(scan(k,E,2**len(E)-1)[2])!=1:continue
            ng+=1
            for i,j in combinations_with_replacement(range(k),2):
                checks(k,E,(1<<i)^(1<<j))
                na+=1
        print(k,ng,na)

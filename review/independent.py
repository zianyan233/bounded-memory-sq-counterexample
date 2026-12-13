"""Separate symbolic counting. No calls into candidate implementation."""
from itertools import product
from collections import Counter
from functools import lru_cache
from math import comb
from hashlib import sha256
import json
def check(s,t):
    K,W=2**s,2**t
    N=K*W*t*3
    T,D,V=4*s+16,3*t*(t+4),4*s+20*t+16
    H=tuple(product(range(K),range(W),range(t),range(3)))
    L=len(H); assert N==L
    assert T*3*t+D*3*t+V*3*t==3*t*(T+D+V)
    @lru_cache(None)
    def key(a,z):
        # z=0 or 1 deterministic extra bit, z=2 fair.
        # # samples where all keys in S solve the compressed affine equation.
        def mass(S):
            c=0
            for u in range(K):
                for e in range(2):
                    if z==2 or z==e:
                        if all(((u&(a^k)).bit_count()%2)==e for k in S):
                            c+=1 if z==2 else 2
            return (2*N//3 + c * N//(6*K))**T
        a0=[]
        for k in range(1,K):
            # k is a solution, and no smaller key is
            a0.append(sum((-1)**j.bit_count()*mass([k]+[i for i in range(k) if j>>i&1]) for j in range(1<<k)))
        a0=[N**T-sum(a0)]+a0
        assert min(a0)>=0 and sum(a0)==N**T
        return tuple(a0)
    @lru_cache(None)
    def words(w):
        # w=-1 is a fair bit per update. Occupied support by inclusion-exclusion.
        inside=[sum((-1)**h*comb(k,h)*(2*N//3+(k-h)*(N//(3*t)))**D for h in range(k+1)) for k in range(t+1)]
        p=Counter()
        for support in range(W):
            k=support.bit_count()
            if w<0:
                assert inside[k]%(1<<k)==0
                for v in range(W):
                    if v&~support==0:p[v]+=inside[k]>>k
            else:
                p[w&support]+=inside[k]
        assert sum(p.values())==N**D
        return p
    @lru_cache(None)
    def diff(w,i,v,j,d):
        # disagreement conditional on equal keys. Units of 1/(6t).
        if d==2:return diff(v,j,w,i,1)
        if not d:return t*(int(w!=v)+int(i!=j))+2*(w^v).bit_count()
        return (t if w else 2*(t-v.bit_count()))+(2*t if v==1<<i else t)+t
    def nd(h,q):
        a,w,i,b=h;u,v,j,c=q
        if u!=a:return N//2
        return diff(w,i,v,j,(c-b)%3)*N//(6*t)
    glob=N**(T+D+V)
    I=sha256(); low=glob**(3*t)
    for h in H:
        a,w,i,b=h
        C=int(h==(0,0,0,0));Hn=1
        for q in H:
            x=nd(h,q)
            assert nd(q,h)==x and (x==0 if h==q else 6*x>=N)
        for c,j in product(range(3),range(t)):
            z=0 if c==b and i==j else 1 if (c-b)%3==2 and w==1<<j else 2
            passed=correct=0
            for u,kc in enumerate(key(a,z)):
                val=w if u==a and c==b else W-1 if u==a and (c-b)%3==1 and w==0 else -1
                for v,wc in words(val).items():
                    q=(u,v,j,c)
                    p=kc*wc*(N-nd(h,q))**V
                    passed+=p
                    if q==h:correct+=p
            assert 0<=correct<=passed<=glob
            C=C*(glob-passed)+Hn*correct
            Hn*=glob
        assert 16*C>=13*Hn
        low=min(low,C)
        data=C.to_bytes((C.bit_length()+7)//8,'big')
        I.update(len(data).to_bytes(4,'big'));I.update(data)
    return dict(s=s,t=t,N=N,pairs=N*(N-1),min_ppb=(10**9*low)//Hn,digest=I.hexdigest())
if __name__=='__main__':
    for old in json.load(open('verification/exact.json')):
        d=check(old['s'],old['t'])
        assert old['all_stream_success_counts_sha256']==d['digest']
        assert old['worst_success_floor_ppb']==d['min_ppb']
        print(d,flush=True)

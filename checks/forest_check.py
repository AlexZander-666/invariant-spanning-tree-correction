"""Independent finite checks of the proposed construction using exact integers.
All graphs are undirected. G is represented by the actual list of missing edges.
No package dependencies. The universal assertion is proved in the manuscript.
"""
from collections import Counter
from dataclasses import dataclass, replace
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
from math import factorial, prod
from fractions import Fraction

def require(p,why):
    if not p:
        raise ValueError(why)

def block(k,code,d=0):
    require(k>=1 and d>=0 and 0<=code<2**k,'bad code')
    L=2*k+5+d
    edges=[(i,i+1) for i in range(L)]
    locations=[2]+[3+2*i+((code>>i)&1) for i in range(k)]
    edges.extend((s,L+1+i) for i,s in enumerate(locations))
    return L+1+len(locations),edges

def forest(k,blocks):
    n=0
    edges=[]
    for x,d in blocks:
        t,e=block(k,x,d)
        edges.extend((u+n,v+n) for u,v in e)
        n+=t
    return n,tuple(sorted(edges))

def plan(n):
    k=n.bit_length()-1
    b=3*k+7
    q,r=divmod(n,b)
    return k, b, q, r, [(i, r if i==q-1 else 0) for i in range(q)]

def adjacency(n,edges):
    adj=[set() for _ in range(n)]
    for i,j in edges:
        require(0<=i<j<n and j not in adj[i],'malformed')
        adj[i].add(j)
        adj[j].add(i)
    return adj

def pieces(A):
    unseen=set(range(len(A)))
    while unseen:
        part={unseen.pop()}
        todo=list(part)
        while todo:
            i=todo.pop()
            for j in A[i]:
                if j in unseen:
                    unseen.remove(j)
                    part.add(j)
                    todo.append(j)
        yield tuple(sorted(part))

# All possible roots. Parentheses encode rooted isomorphism without using the
# diameter, positional tags or word decoder. Equal children can be permuted.
def classify(A,C):
    require(sum(len(A[v]) for v in C)==2*(len(C)-1),'not a tree')
    @lru_cache(None)
    def rooted(v,parent):
        children=[rooted(x,v) for x in A[v] if x!=parent]
        seq=sorted(w for w,_ in children)
        count=prod(m for _,m in children)*prod(factorial(i) for i in Counter(seq).values())
        return '('+''.join(seq)+')',count
    allroots=[rooted(i,-1) for i in C]
    word=min(w for w,_ in allroots)
    size=sum(m for w,m in allroots if w==word)
    rooted.cache_clear()
    return word,size

# Fraction-free determinant. Here every leading principal minor is positive.
def bareiss(M):
    B=[row[:] for row in M]
    denom=1
    for k in range(len(B)-1):
        pivot=B[k][k]
        require(pivot>0,'pivot')
        for i in range(k+1,len(B)):
            for j in range(k+1,len(B)):
                B[i][j],rem=divmod(B[i][j]*pivot-B[i][k]*B[k][j],denom)
                require(rem==0,'division')
        denom=pivot
    return B[-1][-1]

def block_det(n,A,C):
    return bareiss([[n-len(A[i]) if i==j else int(j in A[i]) for j in C] for i in C])

def direct_minor(n,missing):
    # Independent direct Kirchhoff cofactor, explicitly creating present edges.
    H=set(combinations(range(n),2)).difference(missing)
    L=[[0]*n for _ in range(n)]
    for i,j in H:
        L[i][i]+=1
        L[j][j]+=1
        L[i][j]=L[j][i]=-1
    return bareiss([r[:-1] for r in L[:-1]])

def fingerprint(n,missing):
    return sha256(repr((n,missing)).encode('ascii')).hexdigest()

@dataclass(frozen=True)
class Witness:
    n:int
    missing:tuple
    pair_degree_proof:object
    S:tuple
    q:int
    h:str

def build(n,blocks=None):
    k,b,q,r,default=plan(n)
    m,missing=forest(k,default if blocks is None else blocks)
    require(m==n,'vertex total')
    return Witness(n,missing,((n,n+1),(n+1,n+1)),tuple(range(n)),q,fingerprint(n,missing))

def validate(w):
    n=w.n
    k,b,q,r,_=plan(n)
    require(n>=512 and 2**k<=n<2**(k+1) and 2**k>=56*k and 4*k>=b,'scale')
    require(14*b<=n and 14<=q<2**k and 0<=r<b,'rounding')
    A=adjacency(n+2,w.missing)
    require(w.pair_degree_proof is not None,'missing pair proof')
    degrees=tuple((i,n+1-len(A[i])) for i in range(n+2) if not A[i])
    require(degrees==w.pair_degree_proof==((n,n+1),(n+1,n+1)),'pair not certified')
    require(not A[n] and not A[n+1] and n not in A[n+1],'pair edges')
    require(w.S==tuple(i for i in range(n) if n not in A[i] and n+1 not in A[i]),'S mismatch')
    F=A[:n]
    require(min(map(len,F))>=1 and max(map(len,F))<=3,'degree')
    parts=list(pieces(F))
    require(len(parts)==w.q==q and len(w.missing)==n-q,'component count')
    seen=set()
    for C in parts:
        word,aut=classify(F,C)
        require(aut==1,'nonrigid')
        require(word not in seen,'collision')
        seen.add(word)
    require(sorted(map(len,parts))==[b]*(q-1)+[b+r],'remainder')
    require(w.h==fingerprint(n,w.missing),'different graph')
    D=prod(block_det(n,F,C) for C in parts)
    require(D%(n*n)==0,'normalization')
    # Partial sum E_12 < exp(2). A finite strict rational lower certificate.
    E=sum(Fraction(2**i,factorial(i)) for i in range(13))
    require(D*b*E.numerator > (b+1)*n**n*E.denominator,'positive margin')
    return D

def rejected(name,why,fn):
    try:
        fn()
    except ValueError as e:
        if str(e)!=why: raise
        print('REJECT',name,'->',why)
    else:
        raise AssertionError(name)

def coverage(nlist):
    require({plan(n)[3] for n in nlist if plan(n)[0]==9}==set(range(34)),'missing residue')

def main():
    for k in [1,3,9]:
        words=set()
        for x in range(2**k):
            n,e=block(k,x)
            A=adjacency(n,e)
            C,=pieces(A)
            w,t=classify(A,C)
            require(t==1 and w not in words and n==3*k+7,'supply')
            words.add(w)
        print('supply k',k,'distinct rigid',len(words),'order',3*k+7)
    # Small analogues only for the determinant identity. The theorem starts at N=512.
    for r in range(10):
        n,miss=forest(1,[(0,0),(1,r)])
        A=adjacency(n,miss)
        D=prod(block_det(n,A,C) for C in pieces(A))
        tau=direct_minor(n,miss)
        require(D==n*n*tau and D!=n*tau,'wrong factor')
        print('cofactor N',n,'tau(H)',tau,'D=N^2*tau OK')
    test=[512,*range(544,578),1023,1024]
    coverage(test)
    for n in test:
        w=build(n)
        D=validate(w)
        k,b,q,r,_=plan(n)
        print('N k b q r',n,k,b,q,r,'hash(G)',w.h,'hash(D)',sha256(str(D).encode()).hexdigest())
    print('PASS',len(test),'actual orders, k=9 all 34 residues, k transition, e^2 partial sum order 12')
    w=build(545)
    rejected('delete only pair premise','missing pair proof',lambda: validate(replace(w,pair_degree_proof=None)))
    rejected('drop one remainder case','missing residue',lambda: coverage([n for n in test if n!=545]))
    k,b,q,r,blocks=plan(545)
    rejected('discard last vertex','vertex total',lambda: build(545,[(i,0) for i in range(q)]))
    mix=[(0,1)]+blocks[1:-1]+[(1,0)]
    rejected('padded decomposition repeats a block','collision',lambda: validate(build(545,mix)))
    alt=build(545,blocks[:-1]+[(q,1)])
    require(alt.h!=w.h and validate(alt)!=validate(w),'wrong alternative')
    rejected('same N q and S but borrowed graph identity','different graph',lambda: validate(replace(w,h=alt.h)))
    rejected('borrow S from different graph','S mismatch',lambda: validate(replace(w,S=w.S[:-1])))
    rejected('borrow q','component count',lambda: validate(replace(w,q=q+1)))
    print('PASS all construction and rejection tests')
if __name__=='__main__':
    main()

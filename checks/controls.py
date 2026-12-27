"""Small definition tests by permutations and edge subsets. Standard library only."""
from itertools import combinations, permutations
def edge(i, j):
    return (i, j) if i < j else (j, i)
def image(p, E):
    return {edge(p[i],p[j]) for i,j in E}
def automorphisms(n,E,S=frozenset()):
    return [p for p in permutations(range(n))
            if {p[i] for i in S} == S and image(p,E) == E]
def attach(N,H,S,uv):
    return H | {(w,x) for w in S for x in (N,N+1)} | ({(N,N+1)} if uv else set())
def connected(n,E):
    reached={0}
    while True:
        more=reached | {j for i,j in E if i in reached} | {i for i,j in E if j in reached}
        if more==reached: return len(reached)==n
        reached=more
def invariant(n,E,group):
    return sum(connected(n,edges) and all(image(p,edges)==set(edges) for p in group)
               for edges in combinations(sorted(E), n-1))
def check(H,N,S,uv):
    G=attach(N,H,S,uv)
    A=automorphisms(N+2,G)
    full=invariant(N+2,G,A)
    swap=tuple(range(N))+(N+1,N)
    assert swap in A
    sub=invariant(N+2,G,[swap])
    pair=all({p[N],p[N+1]}=={N,N+1} for p in A)
    assert sub==len(S)*invariant(N,H,[])
    return len(automorphisms(N,H,S)),len(A),pair,sub,full
def main():
    P={(0,1),(1,2)}
    cases=[
        ('endpoint',{0},False,(1,2,True,1,1)),
        ('middle',{1},False,(2,24,False,1,1)),
        ('pair kept',{0,1},False,(1,2,True,2,2)),
        ('pair mixes',{0,1},True,(1,6,False,2,1))]
    print('case: |Aut(H,S)| |Aut(G)| pair-setwise? swap-invariant full-invariant')
    for label,S,uv,expected in cases:
        a=check(P,3,S,uv)
        print(label,*a)
        assert a==expected
    F=P|{(3,4),(4,5)}
    H=set(combinations(range(6),2))-F
    A=automorphisms(6,F,{0,3})
    assert (3,4,5,0,1,2) in A and len(A)==2
    assert A==automorphisms(6,H,{0,3})
    print('two equal coloured P3 components',len(A),'block exchange',A[-1])
    for uv in [False,True]:
        G=attach(6,H,{0,3},uv)
        B=automorphisms(8,G)
        assert (3,4,5,0,1,2,6,7) in B
        print('two P3 with uv =',int(uv),'|Aut(G)|',len(B))
    print('PASS definition tests')
if __name__=='__main__':
    main()

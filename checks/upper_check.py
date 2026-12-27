"""Check the two-colour contour bound against edge subsets, orders 1..5."""
from itertools import combinations, permutations, product

def canonical(n,edges,col):
    # An old-to-new permutation relabels vertices. It cannot swap colour names.
    obj=[]
    for p in permutations(range(n)):
        ones=tuple(sorted(p[i] for i,v in enumerate(col) if v))
        edgeword=tuple(sorted((min(p[i],p[j]),max(p[i],p[j])) for i,j in edges))
        obj.append((ones,edgeword))
    return min(obj)

def from_edges(n):
    reps=set()
    for E in combinations(combinations(range(n),2),n-1):
        groups=[{i} for i in range(n)]
        for u,v in E:
            t=groups[u]|groups[v]
            for i in t:
                groups[i]=t
        if len(groups[0])<n:
            continue
        for colours in product((0,1),repeat=n):
            reps.add(canonical(n,E,colours))
    return reps

def from_contours(n):
    reps=set()
    for steps in product((0,1),repeat=2*n-2):
        stack=[0]
        E=[]
        for x in steps:
            if x==1:
                i=len(E)+1
                E.append((stack[-1],i))
                stack.append(i)
            elif len(stack)==1:
                break
            else:
                stack.pop()
        else:
            if len(stack)==1:
                assert len(E)==n-1
                for col in product((0,1),repeat=n):
                    reps.add(canonical(n,E,col))
    return reps

def main():
    total=0
    for n in range(1,6):
        A=from_edges(n)
        B=from_contours(n)
        budget=2**(3*n-2)
        total+=len(A)
        assert A==B and len(A)<=budget and total<8**n
        print('s',n,'types',len(A),'C_s',total,'codes at s <=',budget)
        if n==1:
            assert len(A)==2
        if n==3:
            assert canonical(n,[(0,1),(1,2)],(1,0,0))!=canonical(n,[(0,1),(1,2)],(0,1,0))
            assert len({canonical(n,x[1],(0,)*n) for x in A})==1 < len(A)
    print('PASS edge sets = contour images, fixed named colours')
if __name__=='__main__':
    main()

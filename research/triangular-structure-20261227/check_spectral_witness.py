#!/usr/bin/env python3
"""Exact integer and GF(2) replay; Python standard library only."""
from itertools import combinations, product
from collections import Counter
from math import comb
import json

V = list(product(range(4), repeat=2))
N = len(V)
D = {(1,0),(3,0),(0,1),(0,3),(1,1),(3,3)}

def adjacency(kind):
    return [[int(u!=v and (u[0]==v[0] or u[1]==v[1] if kind=="rook" else
              ((v[0]-u[0])%4,(v[1]-u[1])%4) in D))
             for v in V] for u in V]

def mm(A,B):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]

def gf2rank(columns):
    pivots={}
    for x in columns:
        while x:
            p=x.bit_length()-1
            if p in pivots: x ^= pivots[p]
            else:
                pivots[p]=x
                break
    return len(pivots)

def row_rank(columns, nrows):
    rows=[sum(((c>>i)&1)<<j for j,c in enumerate(columns)) for i in range(nrows)]
    rank=0
    for j in range(len(columns)):
        pivot=next((i for i in range(rank,nrows) if (rows[i]>>j)&1),None)
        if pivot is None: continue
        rows[rank],rows[pivot]=rows[pivot],rows[rank]
        for i in range(rank+1,nrows):
            if (rows[i]>>j)&1: rows[i]^=rows[rank]
        rank+=1
    return rank

def complex_data(A):
    cliques = {k:[s for s in combinations(range(N),k) if
                 all(A[u][v] for u,v in combinations(s,2))]
               for k in range(1,7)}
    assert not cliques[6]
    ranks={}
    previous=None
    for k in range(2,7):
        lower={s:i for i,s in enumerate(cliques[k-1])}
        columns=[sum(1<<lower[face] for face in combinations(s,k-1))
                 for s in cliques[k]]
        ranks[k-1]=gf2rank(columns)
        assert ranks[k-1]==row_rank(columns,len(lower))
        if previous is not None:
            for col in columns:
                composite=0
                for i,prev in enumerate(previous):
                    if (col>>i)&1: composite ^= prev
                assert composite==0
        previous=columns
    ranks[0]=0
    betti=[len(cliques[k])-ranks[k-1]-ranks[k] for k in range(1,6)]
    euler=sum((-1)**(k-1)*len(cliques[k]) for k in range(1,7))
    assert euler==sum((-1)**i*b for i,b in enumerate(betti))
    return cliques, ranks, betti, euler

def analyze(kind):
    A=adjacency(kind)
    assert all(A[i][i]==0 and sum(A[i])==6 for i in range(N))
    assert all(A[i][j]==A[j][i] for i,j in combinations(range(N),2))
    A2=mm(A,A)
    assert A2==[[4*int(i==j)+2 for j in range(N)] for i in range(N)]
    # All vertices connected by at most two steps. On 1^perp, A^2=4I.
    # Trace(A)=0 -> +-2 multiplicities 6 and 9; eigenvalue 6 simple.
    spectrum={6:1,2:6,-2:9}
    assert sum(spectrum.values())==N
    assert sum(l*m for l,m in spectrum.items())==0
    P=[[int(i==j) for j in range(N)] for i in range(N)]
    moments=[]
    for k in range(13):
        tr=sum(P[i][i] for i in range(N))
        assert tr==sum(m*l**k for l,m in spectrum.items())
        assert all(P[i][i]*N==tr for i in range(N))
        moments.append(tr//N)
        P=mm(P,A)
    profiles={}
    for k in range(1,5):
        profiles[k]=dict(sorted(Counter(sum(A[u][v] for u,v in combinations(s,2))
                                       for s in combinations(range(N),k)).items()))
        assert sum(profiles[k].values())==comb(N,k)
    cliques,ranks,betti,euler=complex_data(A)
    edge_closure=Counter()
    for i,j in combinations(range(N),2):
        if not A[i][j]: continue
        common=[v for v in range(N) if A[i][v] and A[j][v]]
        assert len(common)==2
        edge_closure[A[common[0]][common[1]]]+=1
    neighborhood=[]
    for i in range(N):
        ns=[j for j in range(N) if A[i][j]]
        assert all(sum(A[u][v] for v in ns)==2 for u in ns)
        unseen=set(ns); sizes=[]
        while unseen:
            todo=[unseen.pop()]; size=0
            while todo:
                u=todo.pop(); size+=1
                nbr={v for v in unseen if A[u][v]}
                unseen-=nbr; todo.extend(nbr)
            sizes.append(size)
        neighborhood.append(sorted(sizes))
    assert all(n==neighborhood[0] for n in neighborhood)
    return {"spectrum_with_multiplicity":spectrum,"return_walks_k0_to_12":moments,
            "induced_subset_edge_count_profiles":profiles,
            "clique_counts_by_size":{k:len(v) for k,v in cliques.items()},
            "boundary_ranks_GF2":ranks,"betti_GF2_b0_to_b4":betti,
            "edge_common_neighbor_adjacency":dict(edge_closure),
            "euler_characteristic":euler,"neighborhood_component_sizes":neighborhood[0]}

def main():
    R,S=analyze("rook"),analyze("shrikhande")
    for k in range(1,4):
        assert R["induced_subset_edge_count_profiles"][k]==S["induced_subset_edge_count_profiles"][k]
    assert R["induced_subset_edge_count_profiles"][3]=={0:96,1:288,2:144,3:32}
    assert R["spectrum_with_multiplicity"]==S["spectrum_with_multiplicity"]
    assert R["return_walks_k0_to_12"]==S["return_walks_k0_to_12"]
    assert R["clique_counts_by_size"][4]==8 and S["clique_counts_by_size"][4]==0
    assert R["neighborhood_component_sizes"]==[3,3] and S["neighborhood_component_sizes"]==[6]
    assert R["betti_GF2_b0_to_b4"]==[1,9,0,0,0]
    assert S["betti_GF2_b0_to_b4"]==[1,2,1,0,0]
    assert R["edge_common_neighbor_adjacency"]=={1:48}
    assert S["edge_common_neighbor_adjacency"]=={0:48}
    assert R["euler_characteristic"]==-8 and S["euler_characteristic"]==0
    print(json.dumps({"status":"PASS","rook":R,"shrikhande":S},indent=2))
if __name__=="__main__":
    main()

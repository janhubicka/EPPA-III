"""Exact forced-six-map test for seven-block actions below order 224.

Requires Python 3, numpy. No group catalogue or numerical solver.
"""
import itertools as it
import numpy as np
from collections import Counter

V=tuple(range(7))
P=list(it.permutations(range(6)))
I={p:i for i,p in enumerate(P)}
N=len(P)
M=np.array([[I[tuple(p[j] for j in q)] for q in P] for p in P],dtype=np.int16)
inv=np.array([next(j for j in range(N) if M[i,j]==0) for i in range(N)],dtype=np.int16)
C=np.array([M[M[i],inv[i]] for i in range(N)],dtype=np.int16)
Q=list(it.permutations(V))
J={p:i for i,p in enumerate(Q)}
def comp(p,q):
    return tuple(p[i] for i in q)

def closure(H,g):
    S=set(H);todo=list(H)
    for x in todo:
        y=int(M[x,g])
        if y in S:continue
        coset=[int(v) for v in M[y,list(H)]]
        assert all(v not in S for v in coset)
        todo.extend(coset);S.update(coset)
    return frozenset(S)

def overgroups(H):
    todo=[H];seen={H}
    for K in todo:
        rem=set(range(N))-K
        while rem:
            x=min(rem)
            double=set(int(v) for v in M[M[list(K),x]][:,list(K)].flat)
            rem-=double
            L=closure(K,x)
            if L not in seen:
                seen.add(L);todo.append(L)
    for K in todo:
        assert 0 in K and all(int(v) in K for v in M[list(K)][:,list(K)].flat)
    return todo

def canon(H):
    return min(tuple(sorted(int(v) for v in C[i,list(H)])) for i in range(N))

def target(code):
    A=[[0]*7 for _ in V]
    for k,(i,j) in enumerate((i,j) for j in V for i in range(j)):
        A[i][j]=A[j][i]=((ord(code[1+k//6])-63)>>(5-k%6))&1
    arrows=[[] for i in V];maps=[]
    for k in range(7,0,-1):
        for U in it.combinations(V,k):
            for W in it.permutations(V,k):
                if not all(A[i][j]==A[a][b] for (i,j),(a,b) in
                           zip(it.combinations(U,2),it.combinations(W,2))):
                    continue
                if k==6:
                    p=[None]*7
                    for i,j in zip(U,W):p[i]=j
                    p[p.index(None)]=next(iter(set(V)-set(W)))
                    for i in U:arrows[i].append(tuple(p))
                if any(all(A[i][u]==A[j][v] for u,v in zip(U,W))
                       for i in V if i not in U for j in V if j not in W):
                    continue
                maps.append((U,W))
    comps=[];seen=set()
    for i in V:
        if i in seen:continue
        todo=[V];vis=set(todo)
        for p in todo:
            for q in arrows[p[i]]:
                r=comp(q,p)
                if r not in vis:vis.add(r);todo.append(r)
        cc=set(p[i] for p in todo);seen|=cc
        vv=[x for x in V if x!=i]
        H=frozenset(I[tuple(vv.index(p[j]) for j in vv)] for p in todo if p[i]==i)
        assert 0 in H and all(int(v) in H for v in M[list(H)][:,list(H)].flat)
        opts={canon(K) for K in overgroups(H) if 1<720//len(K)<32}
        print(code,'component',sorted(cc),'stabilizer',len(H),
              'classes',dict(Counter(720//len(K) for K in opts)),flush=True)
        comps.append((i,todo,sorted(cc),opts))
    return A,maps,comps

def action(K):
    L=[(0,)+tuple(j+1 for j in P[k]) for k in K]
    seen={};reps=[]
    for p in Q:
        if p in seen:continue
        a=len(reps);reps.append(p)
        for q in L:seen[comp(p,q)]=a
    n=len(reps)
    assert n==5040//len(K) and len(seen)==5040
    act=np.array([[seen[comp(p,q)] for q in reps] for p in Q],dtype=np.int16)
    T=[[0]*n for _ in range(n)]
    for a in range(n):
        for j,b in enumerate(act[:,a]):T[a][int(b)]|=1<<j
    H=np.flatnonzero(act[:,0]==0);O={};k=0
    for j in range(n):
        if j not in O:
            for x in act[H,j]:O[int(x)]=k
            k+=1
    orb=[]
    for a in range(n):
        row=act[next(j for j in range(len(Q)) if act[j,a]==0)]
        orb.append([O[int(x)] for x in row])
    return reps,act,T,orb

def run(code):
    A,maps,comps=target(code)
    classes=set.intersection(*(c[3] for c in comps))
    out=[]
    for K in sorted(classes,key=lambda x:(-len(x),x)):
        reps,act,T,orb=action(K);n=len(reps);options=[]
        for i,todo,cc,_ in comps:
            O=[]
            for a,p in enumerate(reps):
                if p[0]!=i:continue
                assign={};ok=True
                for q in todo:
                    j=q[i];b=int(act[J[q],a])
                    if j in assign and assign[j]!=b:ok=False;break
                    assign[j]=b
                if ok:
                    assert sorted(assign)==cc
                    O.append(assign)
            options.append(O)
        candidates=uniform=distinct=0
        for z in it.product(*options):
            sel={i:a for q in z for i,a in q.items()};S=[sel[i] for i in V]
            candidates+=1
            e={orb[S[i]][S[j]] for i in V for j in V if A[i][j]}
            f={orb[S[i]][S[j]] for i in V for j in V if i!=j and not A[i][j]}
            if len(e)!=1 or len(f)!=1:continue
            if e!=f:distinct+=1
            else:
                for U,W in maps:
                    x=(1<<len(Q))-1
                    for i,j in zip(U,W):x&=T[S[i]][S[j]]
                    if not x:break
                else:uniform+=1
        print(code,'order',n,'component choices',list(map(len,options)),
              'candidates',candidates,'distinct pair-orbit hits',distinct,
              'uniform partial-map hits',uniform,flush=True)
        assert distinct==uniform==0
        out.append((n,candidates))
    return out

if __name__=='__main__':
    expected={'F~a??':[(42,1),(70,1),(105,1),(140,8)],
              'FJY??':[],
              'F~z_?':[(70,1),(140,8)],
              'F~r??':[(105,1)]}
    for code,ans in expected.items():assert run(code)==ans
    print('All faithful/refined seven-block actions excluded.')

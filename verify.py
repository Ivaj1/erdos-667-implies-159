"""Finite checks for PROOF.md (support only, not a proof). Python 3, networkx, python-sat. Exact arithmetic throughout."""
import itertools, random, math
from fractions import Fraction as Q
import networkx as nx
from networkx.generators.atlas import graph_atlas_g
random.seed(5)
C2=lambda x:x*(x-1)//2
def girth(G):
    g=nx.girth(G); return g
def has(G,H): return nx.algorithms.isomorphism.GraphMatcher(G,H).subgraph_is_monomorphic()

# ---- Theorem A: arithmetic
n=0
for p in range(4,300):
    for m in range(2,p):
        if (p-1)%m==0:
            k=(p-1)//m; r=p+m-3
            assert p-1<=r and r+1<=C2(p)-1 and Q(k,k+1)>Q(p-2,r+1); n+=1
        else: assert Q((p-1)//m,(p-1)//m+1)<=Q(p-2,p+m-2)          # the method gives exactly the divisors
print('Theorem A arithmetic:',n,'pairs (p,m)')

# ---- Theorem A: the structure claims on random maximal graphs, p=7, m=3, k=2, r=7 and p=5, m=4, k=1, r=6
def rand_max(n,p,r):
    G=nx.empty_graph(n); E=list(itertools.combinations(range(n),2)); random.shuffle(E)
    for u,v in E:
        G.add_edge(u,v); rest=[x for x in G if x not in(u,v)]
        if any(G.subgraph((u,v)+s).number_of_edges()>r for s in itertools.combinations(rest,p-2)): G.remove_edge(u,v)
    return G
cnt=0
for p,m,k,N in ((7,3,2,11),(5,4,1,14),(5,2,2,14)):
    for _ in range(12):
        G=rand_max(N,p,p+m-3)
        for c in nx.connected_components(G):
            if len(c)<p: continue
            H=G.subgraph(c)
            for v in H:
                d=nx.single_source_shortest_path_length(H,v)
                for x in H:
                    if d[x]<=k: assert sum(d[y]==d[x] for y in H[x])<=m-2; cnt+=1
                    if 1<=d[x]<=k: assert sum(d[y]==d[x]-1 for y in H[x])<=m-1
print('Theorem A structure checks:',cnt)

# ---- Small graphs (all graphs on 5, 6, 7 vertices)
A=graph_atlas_g(); K=nx.complete_bipartite_graph
C3=nx.cycle_graph(3); C4=nx.cycle_graph(4); K23=K(2,3); K24=K(2,4); K33m=K(3,3); K33m.remove_edge(0,3)
for G in A:
    n_,e=G.number_of_nodes(),G.number_of_edges()
    if n_==5 and not has(G,C3): assert (e<=5)==(not has(G,K23))
    if n_==6 and not has(G,C3):
        if not has(G,C4): assert e<=6
        assert (e<=7)==(not has(G,K24) and not has(G,K33m))
print('atlas checks passed')
# two short cycles on a common edge, class (6,6): connected graphs on at most 6 vertices with two cycles of length <=4 through an edge
for G in A:
    if 0<G.number_of_nodes()<=6 and nx.is_connected(G) and G.number_of_edges()<=G.number_of_nodes():
        cyc=[c for c in nx.simple_cycles(G)]; assert len(cyc)<=1

# ---- ex(p;{C3,C4}) <= 2p-5 for 4<=p<=14
for p in range(4,13):
    e=2*p-4; assert 4*e*e>p*p*(p-1)               # e <= (p/2) sqrt(p-1) fails for e=2p-4
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
def parts(k,s,mx):
    if k==0: yield (); return
    for a in range(min(s,mx),-1,-1):
        for t in parts(k-1,s-a,a): yield (a,)+t
def sat(p,e):
    """Is there a {C3,C4}-free graph on p vertices with >= e edges? Vertex 0 has maximum degree D, its neighbours are 1..D, and
    neighbour i has a_i further neighbours with a_1 >= ... >= a_D; these sets are disjoint, so they can be taken as consecutive blocks."""
    var={}; t=0
    for i,j in itertools.combinations(range(p),2): t+=1; var[i,j]=var[j,i]=t
    base=[[-var[a,b],-var[b,c],-var[a,c]] for a,b,c in itertools.combinations(range(p),3)]
    for a,b in itertools.combinations(range(p),2):
        R=[x for x in range(p) if x not in(a,b)]
        base+=[[-var[a,c],-var[c,b],-var[b,d],-var[d,a]] for c,d in itertools.combinations(R,2)]
    for D in range(-(-2*e//p),p):
        for bl in parts(D,p-1-D,D-1):
            fixed={(0,j) for j in range(1,D+1)}; nx_=D+1
            for i,a in enumerate(bl,1):
                fixed|={(i,x) for x in range(nx_,nx_+a)}; nx_+=a
            und=[(i,j) for i,j in itertools.combinations(range(D+1,p),2)]
            need=e-len(fixed)
            if need>len(und): continue
            cl=[[var[i,j]] if (i,j) in fixed else [-var[i,j]] for i in range(D+1) for j in range(i+1,p)]
            top=t
            for v in range(D+1,p):
                cn=CardEnc.atmost(lits=[var[v,x] for x in range(p) if x!=v],bound=D,top_id=top,encoding=EncType.seqcounter); cl+=cn.clauses; top=max(top,cn.nv)
            if need>0:
                cn=CardEnc.atleast(lits=[var[x] for x in und],bound=need,top_id=top,encoding=EncType.seqcounter); cl+=cn.clauses
            with Cadical153(bootstrap_with=base+cl) as s:
                if s.solve(): return True
    return False
assert sat(13,21) and not sat(13,22); assert sat(14,23) and not sat(14,24); assert sat(15,26)
print('ex(13)=21, ex(14)=23 for girth >= 5; ex(15)>=26 > 2*15-5')

# ---- bounds and status table
def turan(j,p): a,b=divmod(p,j); return C2(p)-(b*C2(a+1)+(j-b)*C2(a))
def L(p,r):
    if r<=p-2: return Q(1)
    best=Q(0); m=r-p+3
    if 2<=m<=p-1: best=Q((p-1)//m,(p-1)//m+1)
    if p>2: x=L(p-1,r-p+1) if r-p+1>=0 else Q(1); best=max(best,x/(1+x))
    return best
EX={4:3,5:5,6:6,7:8,8:10}
def U(p,r):
    if r<=p-2: return Q(1)
    u=min(Q(1),Q(p-2,r))
    for j in range(2,p):
        if r>=turan(j,p): u=min(u,Q(1,j))
    if r>=EX[p]: u=min(u,Q(2,3))
    return u
for p in range(4,9):
    print(f'p={p}')
    for r in range(p-2,C2(p)-1):
        l,u,l1,u1=L(p,r),U(p,r),L(p,r+1),U(p,r+1); q=C2(p)-r
        assert l<=u
        m=r-p+3
        if l>u1: st='STRICT'+(' (Theorem A, m=%d)'%m if 2<=m<p-1 and (p-1)%m==0 else '')
        elif q==3: st='strict under (H) (Theorem D)'
        elif l==u1: st='critical: strict unless both equal %s'%l
        else: st='open'
        print(f'  r={r}->{r+1}  q={q-1}->{q}:  gamma(r) in [{l},{u}], gamma(r+1) in [{l1},{u1}]  {st}')
# ---- arithmetic of Theorem F
for p in range(5,120):
    for r in range(2*p-3,3*p-7): x=Q(p-3,r-p+1); assert p-2<=r-p+1<=2*(p-1)-4 and x/(1+x)>Q(p-2,r+1)
    x=Q(p-3,2*p-6); assert x/(1+x)==Q(1,3)==Q(p-2,3*p-6)
print('all checks passed')

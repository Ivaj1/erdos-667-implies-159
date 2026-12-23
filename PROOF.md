# Erdős Problem 667: a second family of strict steps, reductions and conditional results

**Status.** Partial result; the problem stays open. Found and written by an AI, not refereed by a human. The labels say what each statement rests on.

| | statement | rests on | Lean |
|---|---|---|---|
| Theorem A | strict step at r = p+m−3 for every divisor m ≥ 2 of p−1 | nothing (unconditional) | yes |
| Theorem B, C | cleaning lemma; γ(6,6) = γ(4,3); reductions to small forbidden families | nothing | no |
| Theorem D | hypothesis (H) ⇒ step q = 2→3 is strict for every p ≥ 4 | (H) and the Ramsey bound (K2) | yes, with both as explicit hypotheses |
| Theorem E(a) | a positive answer for any one p with 4 ≤ p ≤ 14 implies (H) | nothing | yes, for all p from 4 to 14 |
| Theorem E(b) | for p = 5 the answer is positive iff (H₂) | (K2) with s = 4, 5 | no |
| **Theorem H** | a positive answer for any one p with 4 ≤ p ≤ 14 implies Problem 159, R(C₄,K_t) = O(t^{2−c}) | nothing | **yes** |
| Theorem F | all steps with r ≤ 2p−4 under a theta hypothesis; all steps with r ≤ 3p−8 under (RO) | the hypothesis named | no |
| Proposition I | steps just above a threshold | nothing | no |
| Proposition G | "critical" steps, where the known bounds meet | nothing, except (K2) for the last family | no |

**What is in Lean and what is only written.** The Lean project uses the definition of c(p,q) from Formal Conjectures.

*In Lean, no hypothesis:* (K1) (`K1`), (K3) (`c_ge_K3`), (K4) (`c_rec`), Theorem A (`theoremA`, `theoremA_dvd`), γ(p,2p−4) = 1/2 (`half`),
ex(p;{C₃,C₄}) ≤ 2p−5 for 4 ≤ p ≤ 14 (`ex_le`), Theorem E(a) (`strict_step_implies_H`, `erdos667_implies_H`),
(H) ⇔ the C₄-free statement (`E159.H_iff_H4`), Theorem H (`erdos667_implies_erdos159`).
*In Lean, with explicit hypotheses:* Theorem D (`step23`, assuming c(4,3) > 1/2 and the Ramsey bound for K_{p−1}).
*Only written, not in Lean:* Theorem B, Theorem C and its equalities, the second sentence of Theorem E(a) (what happens if (H) fails), Theorem E(b), Theorem F, Proposition G,
the table, and the equality (K5) (so in Lean the hypothesis c(4,3) > 1/2 of Theorem D and `StatementH` of Theorem E are not linked).

## Notation and known facts

α is the independence number. (p,r) is the class of graphs in which every p vertices span at most r edges; f(n;p,r) is the least α over n-vertex graphs in
(p,r); γ(p,r) = liminf log f(n;p,r)/log n. With q = C(p,2) − r this is c(p,q). The question: is γ(p,r) > γ(p,r+1) for p−2 ≤ r and r+1 ≤ C(p,2)−1?
For a family 𝓛 of graphs let γ(𝓛) be the same exponent over the 𝓛-free graphs (no member of 𝓛 as a subgraph). All classes used are closed
under induced subgraphs, so the least α is nondecreasing in n.

* (K1) γ(p,r) ≤ (p−2)/r. (Known; proof and Lean proof in the earlier notes, copied in `lean/`.)
* (K2) R(s,t) ≥ t^{s−1−o(1)} for fixed s: Kim for s = 3, Mattheus–Verstraëte for s = 4, Bradač arXiv:2605.28793 (preprint) for s ≥ 5. Consequence:
  c(p,q) ≤ 1/(p−q) for 1 ≤ q ≤ p−2.
* (K3) c(p, C(s−1,2)+1) ≥ 1/(p−s+1) for 2 ≤ s ≤ p.
* (K4) γ(p,r) ≥ φ(γ(p−1, r−p+1)), φ(x) = x/(1+x). (φ is increasing.)
* (K5) γ(4,3) = γ({C₃,C₄}) (the case p = 4, m = 2 of Theorem C below; also in the report erdosproblemaday.com/report/667).

An immediate exact value: **γ(p,2p−4) = 1/2 for every p ≥ 4** ((K1) and (K3) with s = p−1; Lean: `half`).

**Hypotheses.**
(H) there is ε > 0 such that every n-vertex {C₃,C₄}-free graph has α ≥ n^{1/2+ε} for all large n; that is, γ(4,3) > 1/2.
(H₂) the same for {C₃,K_{2,3}}-free graphs. As C₄ ⊂ K_{2,3}, (H₂) implies (H).
Both are open. (H) is equivalent to Problem 159, R(C₄,K_t) = O(t^{2−c}) (Theorem H).

## Theorem A (unconditional)

*Related:* Yi Yu (zenodo.org/records/24733040, 24766120, 24766131, December 2026; not used here) proves strict increases of c(p,q) inside short windows, many more in number for large p, without naming the individual step. Theorem A names individual steps.

**Theorem A.** Let m ≥ 2, k ≥ 1, p = mk+1 ≥ 4 and r = p+m−3. Then γ(p,r) ≥ k/(k+1) = (p−1)/(p−1+m) > (p−2)/(p+m−2) ≥ γ(p,r+1).
So **for every divisor m ≥ 2 of p−1 the step from r = p+m−3 to r+1 is strict.**

m = 2 is the earlier theorem for odd p, and m = p−1 is the known step r = 2p−4. All other divisors are new; the first cases are
p = 7, m = 3 (r = 7, that is c(7,13) < c(7,14)), p = 9, m = 4 (r = 10) and p = 10, m = 3 (r = 10). The number of steps this gives for p is the number of divisors
of p−1 other than 1.

*Proof.* The second inequality: (p−1)(p+m−2) − (p−2)(p+m−1) = m > 0. The third is (K1); note r+1 = m(k+1)−1 ≤ C(p,2)−1 since p ≥ 4.

*Set-up.* Let F ∈ (p,r) have n vertices, α = α(F), δ = ⌊(n−1)/α⌋. If δ < p then n ≤ α(δ+1) ≤ pα and we are done. Let δ ≥ p. As αδ < n, F has an
induced subgraph F' with minimum degree at least δ (otherwise every induced subgraph has a vertex of degree < δ and the greedy algorithm gives
an independent set of size ≥ n/δ > α). Work in F'.

(1) *No W with 1 ≤ |W| ≤ p spans |W|+m−2 or more edges.* Suppose W does. As m ≥ 2 it spans an edge, so it contains a vertex x. While |W| < p,
the vertex x has degree ≥ p > |W|−1, so it has a neighbour outside W; add it. This adds a vertex and at least one edge. At |W| = p we get p+m−2 = r+1
edges, a contradiction.

Fix a vertex v, let S_i be the set of vertices at distance i from v, and give each vertex u ≠ v in the component of v a parent, a
neighbour at distance dist(v,u) − 1. The ancestor line of u has dist(v,u)+1 vertices, u and v included.

(2) *Let x be reachable from v, and T a set of m−1 neighbours of x, each at distance ≤ i from v, such that no y ∈ T is the parent of x and x is the parent of no
y ∈ T. Then dist(v,x) + 1 + (m−1)i > p.* Let W be the union of the ancestor lines of x and of the members of T. All these lines contain v,
so |W| ≤ dist(v,x)+1+(m−1)i. W contains the |W|−1 distinct edges from u ∈ W∖{v} to its parent, and the m−1 edges xy (y ∈ T), which are not among them.
So W spans at least |W|+m−2 edges, and (1) gives |W| > p.

(3) *For i ≤ k every x ∈ S_i has at most m−2 neighbours in S_i.* Otherwise take m−1 of them as T: i+1+(m−1)i = mi+1 ≤ p contradicts (2).

(4) *For i < k, every x ∈ S_i has at least δ−(m−1) neighbours in S_{i+1}, and every y ∈ S_{i+1} has at most m−1 neighbours in S_i.* The neighbours of x
at distance ≤ i other than its parent number at most m−2: x is not the parent of any of them, so (2) applies as in (3). The neighbours of y in S_i
other than its parent number at most m−2 by (2), since (i+1)+1+(m−1)i = mi+2 ≤ m(k−1)+2 ≤ p.

Double counting the edges between S_i and S_{i+1} gives |S_{i+1}| ≥ |S_i|(δ−m+1)/(m−1), so |S_k| ≥ ((δ−m+1)/(m−1))^k. By (3) and the greedy algorithm S_k contains
an independent set of size at least |S_k|/(m−1). Hence (δ−m+1)^k ≤ (m−1)^{k+1} α. As δ ≥ p > m−1 and n ≤ α(δ+1), and δ+1 ≤ C(δ−m+1) for a C depending on m only,
n^k ≤ C'α^{k+1}. ∎

*What the method cannot do.* For m not dividing p−1 the same argument gives γ(p,p+m−3) ≥ k/(k+1) with k = ⌊(p−1)/m⌋, and
k/(k+1) > (p−2)/(p+m−2) holds exactly when km ≥ p−1, that is when m | p−1.

## Theorem B: cleaning at no cost

**Theorem B.** Let F be a graph on N ≥ 2 vertices, α = α(F), and suppose a symmetric relation "conflict" on E(F) in which every edge has at
most Λ conflicts. Then F has a spanning subgraph F* with no two conflicting edges and α(F*) ≤ 4(Λ+1)³ α ln N + 1.

*Proof.* Give the edges independent uniform labels in [0,1] and keep an edge if its label is smaller than the labels of all edges in conflict with it. No two
conflicting edges are kept. Let t be an integer with t > 4(Λ+1)³ α ln N and T a set of t vertices (if t > N there is nothing to prove). As α(F[T]) ≤ α,
Turán's theorem gives e(F[T]) ≥ (t/2)(t/α − 1) ≥ t²/(4α), using t ≥ 2α. Choose greedily a set I of edges of F[T] whose closed conflict
neighbourhoods are pairwise disjoint; each chosen edge excludes at most Λ² others (Λ in conflict with it, at most Λ(Λ−1) at distance two), so |I| ≥ e(F[T])/(Λ²+1). The events "e is kept", e ∈ I, are
independent and each has probability at least 1/(Λ+1). So P(T is independent in F*) ≤ exp(−t²/(4α(Λ+1)(Λ²+1))) ≤ exp(−t²/(4α(Λ+1)³)) < N^{−t}. There are at most N^t sets T, so
with positive probability α(F*) < t. ∎

**Theorem C.** Let 2 ≤ m ≤ p−1, r = p+m−3 and g = 2+⌊(p−2)/(m−1)⌋. Then γ(p,r) is unchanged if only graphs of girth greater than g are allowed. In particular:

1. for p−1 ≤ r ≤ 2p−4 one may restrict to triangle-free graphs;
2. **γ(6,6) = γ(4,3)**;
3. γ(5,5) = γ({C₃,K_{2,3}});
4. γ(6,7) = γ({C₃,K_{2,4},K_{3,3}−e}).

*Proof.* Let F ∈ (p,r) have n vertices. If at least n/2 vertices lie in components with fewer than p vertices, then α(F) ≥ n/(2(p−1)). Otherwise let F' be the
union of the other components, on N ≥ n/2 vertices. As in (1) above, by adding vertices of the component one at a time, F' has no connected subgraph with
v ≤ p vertices and at least v+m−2 edges.

*Every edge e of F' lies in a bounded number of cycles of length ≤ g.* Choose cycles C₁, C₂, … of length ≤ g through e, each not contained
in the union U of the earlier ones, as long as possible. For C₁, edges minus vertices is 0. If C_{i+1} ⊄ U, the edges of C_{i+1} outside U form paths with
both ends in U and inner vertices outside U, so they number at least one more than the new vertices; and there are at most g−2 new vertices, since both ends of e are in U. So if m−1
cycles could be chosen, their union would be connected, with at most 2+(m−1)(g−2) ≤ p vertices and edges minus vertices at least m−2, a contradiction. So
at most m−2 cycles are chosen, their union U has at most p vertices, and all cycles of length ≤ g through e lie in U. Their number is at most a constant N₀(p).

Call two edges in conflict if they lie on a common cycle of length ≤ g. Then Λ ≤ pN₀(p), and Theorem B gives F* ⊂ F' on N vertices, in (p,r), with
girth > g and α(F*) ≤ C α(F) ln n. So γ(p,r) is at least the exponent of the restricted class; the other inequality is trivial.

(1) Here m ≤ p−1, so g ≥ 3. (2) p = 6, m = 3, g = 4: F* has no C₃ or C₄, so γ(6,6) ≥ γ(4,3) by (K5). Conversely a {C₃,C₄}-free graph is in (6,6): suppose 6 vertices
span ≥ 7 edges; some vertex has degree ≤ 2, and the other five span ≥ 5 edges without C₃ and C₄, hence form a C₅ (a forest has ≤ 4 edges, and a C₅ with a chord has a triangle), and the
sixth vertex has two neighbours on it, which gives a C₃ or C₄. (3) p = 5, m = 3, g = 3. A triangle-free graph on 5 vertices with at least 6 edges is
bipartite (the only other option contains a C₅, which allows no chord), so it is K_{2,3}. (4) p = 6, m = 4, g = 3. A triangle-free graph on 6 vertices with at least 8 edges contains K_{2,4} or
K_{3,3} minus an edge (a C₅ plus a vertex has at most 5+2 = 7 edges, so it is bipartite with parts 2+4 or 3+3). In (3) and (4) the listed graphs are forbidden in (p,r) as well, so the two restricted classes agree. ∎

## Theorem D (conditional on (H))

**Theorem D.** If (H) holds then c(p,2) < c(p,3) for every p ≥ 4. (Uses (K2) with s = p−1; for p = 4 (K1) is enough; Mattheus–Verstraëte for p = 5, Bradač's preprint for p ≥ 6.)

*Proof.* c(4,3) > 1/2 and (K4) give c(p,3) > 1/(p−2) by induction, since φ(1/j) = 1/(j+1); and c(p,2) ≤ 1/(p−2) by (K2). ∎

In Lean: `c_rec` (the recursion (K4), unconditional) and `step23`, with hypotheses `1/2 < c 4 3` and `RamseyLB (p-1)`.

## Theorem E: (H) cannot be avoided for small p

**Theorem E.** (a) Let 4 ≤ p ≤ 14. If the step from r = 2p−5 to 2p−4 is strict, then (H) holds. If (H) fails, then γ(p,r) = 1/2 for all r
from ex(p;{C₃,C₄}) to 2p−4, and the answer to the problem is negative for each of p = 4,…,14.
(b) For p = 5 all steps are strict **if and only if (H₂)** holds.

*Proof.* (a) Let e(p) = ex(p;{C₃,C₄}). We need e(p) ≤ 2p−5. In a {C₃,C₄}-free graph with p vertices and e edges, a vertex v, its neighbours and their other neighbours are all distinct, so
(∗) Σ_{u∈N(v)} d(u) ≤ p−1, with equality only if every other vertex is at distance at most 2 from v. Summing over v, 4e²/p ≤ Σd² ≤ p(p−1), so e ≤ (p/2)√(p−1), and this is
less than 2p−4 for 4 ≤ p ≤ 12. It also gives e(10) ≤ 15, with equality only if (∗) is an equality for every v.

If the bound claimed below for e(11), …, e(14) fails, delete edges until exactly one edge too many is left.
*e(11) ≤ 16.* Let e = 17. If all degrees are ≥ 3, some degree is ≥ 4 (34 > 33) and (∗) fails there (12 > 10). So some v has degree ≤ 2; deleting it leaves ≥ 15 edges on 10
vertices, so exactly 15, and d(v) = 2. The two neighbours of v are then at distance ≤ 2 in the rest, which gives a C₃ or C₄ through v.
*e(12) ≤ 18.* Let e = 19. All degrees are ≥ 3 as e(11) ≤ 16, some degree is ≥ 4 (38 > 36), and (∗) fails there (12 > 11).
*e(13) ≤ 21.* Let e = 22. All degrees are ≥ 4 as e(12) ≤ 18, but 13·4 > 44. (The Lean proof takes a longer way.)
*e(14) ≤ 23.* Let e = 24. All degrees are ≥ 3 as e(13) ≤ 21, and ≤ 4 by (∗) (15 > 13). Let A be the set of vertices of degree 4, B the rest, a = |A| = 48−42 = 6.
By (∗) every vertex of A has at most one neighbour in A. Let s ≤ 6 be the sum over A of these numbers, and t_u the number of neighbours of u ∈ B in A. Then Σt_u = 4a−s and
Σt_u² ≤ 4a−s+a(a−1)−s, since two vertices have at most one common neighbour and adjacent ones have none. Cauchy–Schwarz gives (24−s)² ≤ 8(54−2s), which leaves only s = 6. So every vertex of A has exactly one neighbour in A, its partner, and equality
holds in (∗) for it. Here |B| = 8, Σt_u = 18, Σt_u² ≤ 42, and t_u ≤ 3; if no t_u were 2 then t_u² ≥ 4t_u−3 would give Σt_u² ≥ 48. So some b ∈ B has exactly two neighbours x, y in A and one neighbour b' in B.
At least two vertices of A are outside {x, y} and their partners x', y'. Each is at distance ≤ 2 from b, hence adjacent to x, y or b', hence to b'. The partner of such a vertex is another such vertex, and with b' they form a
triangle, a contradiction.

(The exact values are 21 and 23: Garnick, Kwong, Lazebnik, J. Graph Theory 17 (1993); `verify.py` recomputes them with a SAT solver. For p = 15 the value is 26 > 25, so the argument stops there.)
So {C₃,C₄}-free graphs lie in (p,r) for r ≥ e(p), and 1/2 = γ(p,2p−4) ≤ γ(p,r) ≤ γ(4,3) for e(p) ≤ r ≤ 2p−4. If the step 2p−5 → 2p−4 is
strict, then γ(4,3) ≥ γ(p,2p−5) > 1/2. If (H) fails, γ(4,3) = 1/2 and all these values are 1/2.

(b) The steps in terms of r: 3→4 is known; 4→5 is Theorem A with m = 2; 6→7 is Theorem A with m = 4; 8→9 is c(5,1) ≤ 1/4 < 1/3 = c(5,2), from (K2) with s = 5 (the preprint) and (K3).
The step 5→6 is strict iff γ(5,5) > 1/2, which by Theorem C(3) is (H₂). The step 7→8 is strict under (H) by Theorem D, and (H₂) implies (H). ∎

In Lean (`lean/E667/Implies.lean`): `StatementH` is (H) for graphs on `Fin n`; `strict_step_implies_H` is the first sentence of (a), and `erdos667_implies_H` has as its only
hypothesis that `c p` is strictly increasing on 1 ≤ q ≤ C(p−1,2)+1, for one p with 4 ≤ p ≤ 14.

## Theorem H: the link with Problem 159

Problem 159 (Erdős) asks whether there is c > 0 with R(C₄,K_t) = O(t^{2−c}).

**Theorem H.** (H) holds if and only if the answer to Problem 159 is yes. Consequently: **if Problem 667 has a positive answer for one single p with 4 ≤ p ≤ 14 (or if just the step
r = 2p−5 → 2p−4 is strict for that p), then the answer to Problem 159 is yes.**

*Proof.* If R(C₄,K_t) ≤ Ct^{2−c} for all t, a C₄-free graph on n vertices has α ≥ c'n^{1/(2−c)}, and 1/(2−c) > 1/2; this gives (H). Conversely assume (H) with ε, and let F be a C₄-free graph on
N vertices. Two triangles with a common edge contain a C₄, so every edge lies in at most one triangle. Call two edges in conflict if they lie in a common triangle; then Λ ≤ 2, and
Theorem B gives a subgraph F* on the same vertices without C₃ and C₄ and with α(F*) ≤ 108·α(F)·ln N + 1. By (H), α(F) ≥ (N^{1/2+ε} − 1)/(108 ln N) ≥ N^{1/2+ε/2} for large N, that is
R(C₄,K_t) ≤ t^{2/(1+ε)} + 1 for large t. The second sentence follows with Theorem E(a). ∎

In Lean: `lean/E667/Girth.lean` proves (H) ⇔ (the same for C₄-free graphs) by a counting argument that deletes one edge per triangle (also in github.com/Ivaj1/erdos-159-girth-five); `lean/E667/Link.lean`
puts everything together: `erdos667_implies_erdos159` has as its only hypothesis that `c p` is strictly increasing on 1 ≤ q ≤ C(p−1,2)+1 for one p with 4 ≤ p ≤ 14, and its conclusion `Problem159` is
R(C₄,K_t) ≤ C·t^{2−c} written out. The implication from Problem 159 to (H) is only written, not in Lean.

We found no source for the link between the two problems. It may explain why no p ≥ 4 has been settled positively; it does not say which answer is right.

## Theorem F: conditional strictness for all p in a range of r

**Θ-hypothesis.** For m ≥ 2 let θ(p,m) be the theta graph with p vertices formed by m internally disjoint paths between two vertices, whose lengths differ by at most 1.
It has p+m−2 edges. Hypothesis Θ(p,m): there is ε > 0 with R(θ(p,m),K_t) = O(t^{(p+m−2)/(p−2) − ε}). For p = 4, m = 2 this is Erdős's conjecture on R(C₄,K_t).
When m | p−1 it is not needed: Theorem A replaces it.

**Theorem F.** (a) If Θ(p,m) holds for every 2 ≤ m ≤ p−2 with m ∤ p−1, then all steps of p with p−2 ≤ r ≤ 2p−4 are strict.
(b) Let (RO) be the hypothesis γ(p,r) = (p−2)/r for all p ≥ 4 and p−1 ≤ r ≤ 2p−4 ("random graphs are optimal in the sparse range"). Under (RO) all steps with
p−2 ≤ r ≤ 3p−8 are strict, for every p ≥ 5. With (K2), also the steps q = 1→2 and 2→3 are strict. So under (RO) and (K2) the answer is positive for p = 4 and 5, and for p = 6 only the step r = 11→12 is left.

*Proof.* (a) r = p−2: γ(p,p−2) = 1 > (p−2)/(p−1). r = 2p−4: Theorem A with m = p−1. For p−1 ≤ r ≤ 2p−5 put m = r−p+3 ∈ [2,p−2]. If m | p−1 use Theorem A. Otherwise θ(p,m) has p vertices and
r+1 edges, so graphs in (p,r) do not contain it, and Θ(p,m) gives γ(p,r) ≥ 1/((r+1)/(p−2) − ε) > (p−2)/(r+1) ≥ γ(p,r+1).
(b) For r ≤ 2p−4 this is clear from (RO) and (K1). Let 2p−3 ≤ r ≤ 3p−8 and r' = r−p+1; then p−2 ≤ r' ≤ 2p−7, which lies in the range of (RO) for p−1. By (K4)
γ(p,r) ≥ φ((p−3)/r') = (p−3)/(r−2), and (p−3)(r+1) − (p−2)(r−2) = 3p−7−r > 0, so γ(p,r) > (p−2)/(r+1) ≥ γ(p,r+1). (RO) for p = 4 contains (H), so
Theorem D applies. For p = 5: 3p−8 = 7, and r = 8→9 is q = 2→1. For p = 6: 3p−8 = 10, and r = 12, 13 are q = 2→3, 1→2. ∎

(RO) is a guess, not supported by proof; it is the natural strong form of "Erdős's conjectures on cycle-complete Ramsey numbers with random lower bounds sharp".
It is false outside the sparse range (γ(p,C(p,2)−1) = 1/(p−1), assuming (K2)). For cycles alone random bounds are not sharp (odd cycles: arXiv:2511.10641), so (RO) should be used with care.

## Proposition G: critical steps

At each of these steps the known lower bound for γ(p,r) equals the known upper bound x for γ(p,r+1). So the step is strict unless γ(p,r) = γ(p,r+1) = x, and
*any* power improvement of either bound settles it.

* r = p+m−3 with m ≥ 2, m | p−2: x = (p−2)/(p−2+m). (Lower bound: Theorem A's method with k = (p−2)/m.)
* r = 2p+m−5 with m ≥ 2, m | p−2, p ≥ 5: x = (p−2)/(2p−4+m). (Theorem A for p−1 and (K4).) For m = p−2 this is r = 3p−7, x = 1/3.
* q = 3→4, p ≥ 5: c(p,3) ≤ 1/(p−3) ≤ c(p,4) ((K2) and (K3) with s = 4); the step is strict unless both are 1/(p−3).

For p = 6, r = 5 this gives: the step is strict unless both the {C₃,C₄}-free graphs (Theorem C(2)) and the graphs of girth ≥ 7 have exponent exactly 2/3. If (H)
fails it is therefore strict.

## Proposition I: steps just above a threshold

**Proposition I.** Let 2 ≤ s ≤ p−1 and q ≥ C(s−1,2)+1. If c(p,q) ≤ 1/(p−s+1), then c(p',q) = 1/(p'−s+1) for every p' with s+1 ≤ p' ≤ p.

*Proof.* (K3) and monotonicity in q give c(p',q) ≥ 1/(p'−s+1) for all these p'. Suppose the inequality is strict for some p' < p. By (K4), which in terms of q reads c(p'+1,q) ≥ φ(c(p',q)), and since φ is strictly
increasing with φ(1/j) = 1/(j+1), it is strict for p'+1 as well, and so on up to p, a contradiction. ∎

So a counterexample to strictness at a step C(s−1,2)+1 → C(s−1,2)+2 with common value 1/(p−s+1) forces γ(s+1,2s−3) = 1/2; such graphs contain no K_{2,s−1}, so
R(K_{2,s−1},K_t) = t^{2−o(1)} would follow. For s = 3 this is the failure of (H).

## Table for p ≤ 8

"A(m)": Theorem A. "known": earlier work. Steps are listed by r → r+1; q = C(p,2) − r goes to q−1.

| p | strict, unconditional except as marked | strict under (H) | critical (Prop. G) | open, no equality of bounds |
|---|---|---|---|---|
| 4 | 2, 4 | 3 (equivalent to (H)) | – | – |
| 5 | 3, 4 [A(2)], 6, 8* | 7 | 5 (equivalent to (H₂)) | – |
| 6 | 4, 8, 13* | 12* | 5, 7, 9, 11 | 6, 10 |
| 7 | 5, 6 [A(2)], **7 [A(3), new]**, 10, 19* | 18* | 9, 14, 17* | 8, 11, 12, 13, 15, 16 |
| 8 | 6, 12, 26* | 25* | 7, 8, 11, 13, 14, 17, 24* | 9, 10, 15, 16, 18–23 |

\* uses Bradač's preprint. (Entries are the r of the step r → r+1.) By Theorem E the steps p = 5, r = 5; p = 6, r = 7; p = 7, r = 9; p = 8, r = 11 imply (H). For p ≤ 8 the only new unconditional
step is p = 7, r = 7; the family is infinite. `verify.py` prints this table with the intervals for γ.

## What is still open

Everything not listed above; in particular (H) itself, and in the range r ≥ 3p−7 even a conditional treatment (there both better lower bounds and better constructions
are missing for most steps). No p ≥ 4 is settled. Theorem E shows that no p with 4 ≤ p ≤ 14 can be settled positively without proving (H).

## Checks

`python verify.py` (about one minute; networkx, python-sat): arithmetic of Theorems A and F, statements (3) and (4) on random maximal graphs, the small-graph claims of Theorem C on all graphs
with at most 7 vertices, the extremal numbers for 13 and 14, and the table. It supports the proofs and does not replace them.
`lean/` (Lean 4.37.1, Mathlib v4.37.1): `theoremA`, `theoremA_dvd`, `theoremA_lower`, `c_rec`, `step23`, `half`, `K1`, `ex_le`, `strict_step_implies_H`,
`erdos667_implies_H`, `E159.H_iff_H4`, `erdos667_implies_erdos159`; `lake build`, then `lake env lean Check.lean` prints the axioms; no `sorry`, no `native_decide`, axioms propext, Classical.choice, Quot.sound.

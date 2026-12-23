# Erdős Problems 667 and 159: a link, and a new family of strict steps

**Partial result; both problems stay open.**

Problem 667: for fixed p, let c(p,q) be the exponent of the clique size forced in every n-vertex graph in which any p vertices span at least q edges. Is c(p,q) strictly increasing for 1 ≤ q ≤ C(p−1,2)+1?
Problem 159: is R(C₄,K_t) = O(t^(2−c)) for some c > 0?

1. **Link (Lean, `erdos667_implies_erdos159`).** If Problem 667 has a positive answer for a single p with 4 ≤ p ≤ 14, then Problem 159 has a positive answer.
2. **New strict steps (Lean, `theoremA_dvd`).** For every p ≥ 4 and every divisor m ≥ 2 of p−1, c(p,q−1) < c(p,q) with q = C(p,2) − (p+m−3). The cases m = 2 and m = p−1 were known (the first from our earlier note); the first new case is c(7,13) < c(7,14).
3. **Written proofs, not in Lean:** a cleaning lemma for short cycles with consequences such as γ(6,6) = γ(4,3), an equivalence for p = 5, conditional results, and a table of bounds for p ≤ 8.

Related work on strict steps that we learned of after publishing (22 December 2026): Yi Yu, zenodo.org/records/24733040, 24766120 and 24766131 (1 to 3 December 2026), proves that c(p,q) increases strictly somewhere inside many short windows,
for example c(p,D−t) < 1−1/k ≤ c(p,D−t+2) with D = C(p−1,2) and t = ⌊(p−2)/(k−1)⌋. This gives many more strict steps for large p than the divisors of p−1 do, of order √p·log p and p^(2/3), but it does not say which step inside a window is strict; point 2 names individual steps.
We have not checked these papers in detail. They do not mention Problem 159, as far as we saw.

- [PROOF.md](PROOF.md): statements, proofs, what each statement rests on, what was known.
- `lean/`: Lean 4.37.1 with Mathlib v4.37.1. `cd lean`, `lake exe cache get`, `lake build`, `lake env lean Check.lean`. No `sorry`; axioms propext, Classical.choice, Quot.sound.
- `python verify.py` (networkx, python-sat; about one minute): arithmetic, small cases and the table. It supports the proofs and does not replace them.

Earlier notes: github.com/Ivaj1/erdos-667-strict-steps, github.com/Ivaj1/erdos-159-girth-five.
Found, written and formalised by Claude (Anthropic) at the request of Ivaj. No human mathematician has checked it. Corrections are welcome in the issues.

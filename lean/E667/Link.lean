import E667.Implies
import E667.Girth

/-! # A positive answer to Problem 667 for one `p ∈ {4,…,14}` proves the bound of Problem 159

`Problem159` says `R(C₄, K_t) ≤ C t^(2-c)`: every graph on `n ≥ C t^(2-c)` vertices contains a 4-cycle
or has `t` pairwise non-adjacent vertices. -/

namespace E667
open Finset
open scoped Classical
open SimpleGraph (cycleGraph)

/-- Erdős Problem 159, `R(C₄, K_t) = O(t^(2-c))`, written out. -/
def Problem159 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ t : ℕ, 1 ≤ t → ∀ n : ℕ, C * (t : ℝ) ^ (2 - c) ≤ n →
    ∀ G : SimpleGraph (Fin n), (cycleGraph 4).Free G →
      ∃ I : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) ∧ #I = t

theorem problem159_of_H4 (h : E159.StatementH4) : Problem159 := by
  obtain ⟨ε, hε, N, hN⟩ := h
  have hs : (0 : ℝ) < 1 / 2 + ε := by linarith
  refine ⟨2 - 1 / (1 / 2 + ε), ?_, max N 1, ?_⟩
  · rw [sub_pos, div_lt_iff₀ hs]; linarith
  intro t ht n hn G hG
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have e : (2 : ℝ) - (2 - 1 / (1 / 2 + ε)) = 1 / (1 / 2 + ε) := by ring
  rw [e] at hn
  have hp : (1 : ℝ) ≤ (t : ℝ) ^ (1 / (1 / 2 + ε)) := Real.one_le_rpow ht1 (by positivity)
  have hmax1 : (1 : ℝ) ≤ max (N : ℝ) 1 := le_max_right _ _
  have h1 : (N : ℝ) ≤ n := by
    calc (N : ℝ) ≤ max (N : ℝ) 1 := le_max_left _ _
      _ ≤ max (N : ℝ) 1 * (t : ℝ) ^ (1 / (1 / 2 + ε)) := le_mul_of_one_le_right (by linarith) hp
      _ ≤ n := hn
  have h2 : (t : ℝ) ^ (1 / (1 / 2 + ε)) ≤ n :=
    (le_mul_of_one_le_left (by positivity) hmax1).trans hn
  obtain ⟨I, hI, hc⟩ := hN n (by exact_mod_cast h1) G hG
  have h3 : (t : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
    calc (t : ℝ) = ((t : ℝ) ^ (1 / (1 / 2 + ε))) ^ ((1 : ℝ) / 2 + ε) := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hs.ne', Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) h2 hs.le
  have h4 : t ≤ #I := by exact_mod_cast h3.trans hc
  obtain ⟨J, hJ, hJt⟩ := Finset.exists_subset_card_eq h4
  exact ⟨J, hI.mono (by exact_mod_cast hJ), hJt⟩

/-- If Problem 667 has a positive answer for one `p` with `4 ≤ p ≤ 14`, then `R(C₄, K_t) = O(t^(2-c))`
for some `c > 0`, that is, Problem 159 has a positive answer. -/
theorem erdos667_implies_erdos159 (p : ℕ) (hp : 4 ≤ p) (hp' : p ≤ 14)
    (h : StrictMonoOn (c p) (Set.Icc 1 ((p - 1).choose 2 + 1))) : Problem159 :=
  problem159_of_H4 (E159.H_iff_H4.1 (erdos667_implies_H p hp hp' h))

end E667

#print axioms E667.erdos667_implies_erdos159

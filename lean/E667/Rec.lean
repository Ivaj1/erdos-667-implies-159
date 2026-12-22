import E667.Theta
open Finset Filter

namespace E667
open scoped Classical

/-- edges of `G` inside the image of `s` come from edges of the pulled back graph inside `s` -/
lemma eC_comap {m n : ℕ} (G : SimpleGraph (Fin n)) (e : Fin m ↪ Fin n) (s : Finset (Fin m)) :
    eC G (s.map e) ≤ eC (G.comap e) s := by
  have h : (s.map e).sym2.filter (· ∈ G.edgeSet) ⊆ (s.sym2.filter (· ∈ (G.comap e).edgeSet)).image (Sym2.map e) := by
    intro z hz
    induction z using Sym2.ind with
    | _ x y =>
    rw [mem_eC] at hz
    obtain ⟨⟨hx, hy⟩, hadj⟩ := hz
    obtain ⟨x', hx', rfl⟩ := mem_map.mp hx
    obtain ⟨y', hy', rfl⟩ := mem_map.mp hy
    exact mem_image.mpr ⟨s(x', y'), (mem_eC _ _ _ _).mpr ⟨⟨hx', hy'⟩, hadj⟩, by rw [Sym2.map_mk]⟩
  exact (card_le_card h).trans card_image_le

/-- In a `(p+1,q)`-dense graph, the non-neighbourhood of a vertex (its neighbourhood in the complement) is `(p,q)`-dense,
so its size is controlled by `H p q`. -/
lemma H_nbhd {p q n a : ℕ} (G : SimpleGraph (Fin n)) (hG : LocallyDense (p + 1) q G) (hfree : G.CliqueFree (a + 1))
    (v : Fin n) : H p q (dg Gᶜ univ v) ≤ a := by
  set A := univ.filter (Gᶜ.Adj v) with hA
  let e : Fin A.card ↪ Fin n := (A.orderEmbOfFin rfl).toEmbedding
  have he : ∀ i, e i ∈ A := fun i => A.orderEmbOfFin_mem rfl i
  have h1 : LocallyDense p q (G.comap e) := by
    intro s hs
    rw [ncard_eq]
    refine le_trans ?_ (eC_comap G e s)
    set W := s.map e with hW
    have hWc : W.card = p := by rw [hW, card_map, hs]
    have hadj : ∀ x ∈ W, Gᶜ.Adj v x := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      exact (mem_filter.mp (he i)).2
    have hvW : v ∉ W := fun h => Gᶜ.loopless.irrefl _ (hadj v h)
    obtain ⟨W', hW'c, h2⟩ : ∃ W' : Finset (Fin n), W'.card = p + 1 ∧ eC Gᶜ W + W.card ≤ eC Gᶜ W' := by
      refine ⟨_, ?_, eC_insert Gᶜ W W v hvW Subset.rfl hadj⟩
      rw [← hWc]
      convert card_insert_of_notMem hvW
    have h3 := ld_iff G hG W' hW'c
    have h4 := eC_compl G W
    have h5 : (p + 1).choose 2 = p + p.choose 2 := by
      have := Nat.choose_succ_succ' p 1
      rwa [Nat.choose_one_right] at this
    rw [hWc] at h2 h4
    omega
  have h2 := H_lt (G.comap e) h1 (hfree.comap ⟨(SimpleGraph.Embedding.comap e G).toCopy⟩)
  have : dg Gᶜ univ v = A.card := by unfold dg; rw [hA]; congr
  rw [this]; omega

/-- **Neighbourhood recursion**: `c(p+1,q) ≥ x/(1+x)` for every `0 < x < c(p,q)`. -/
theorem c_rec (p q : ℕ) (x : ℝ) (hx : 0 < x) (h : x < c p q) : x / (1 + x) ≤ c (p + 1) q := by
  have hev : ∀ᶠ n : ℕ in atTop, x < Real.log (H p q n) / Real.log n :=
    eventually_lt_of_lt_liminf h ⟨0, eventually_map.mpr (Eventually.of_forall fun n : ℕ => (ratio_bounds p q n).1)⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have key : ∀ n : ℕ, 1 ≤ n → (n:ℝ) ≤ (N + 4) * (H (p + 1) q n : ℝ) ^ (1 / x) * H (p + 1) q n := by
    intro n hn
    set a := H (p + 1) q n with ha
    have ha1 : (1:ℝ) ≤ a := by exact_mod_cast one_le_H hn
    have hpow : 1 ≤ (a:ℝ) ^ (1 / x) := Real.one_le_rpow ha1 (by positivity)
    have hNN : (0:ℝ) ≤ N := Nat.cast_nonneg _
    rcases Nat.lt_or_ge a n with hlt | hge
    · obtain ⟨G, h1, h2⟩ := H_extremal hlt
      have hdeg : ∀ v ∈ (univ : Finset (Fin n)), dg Gᶜ univ v ≤ ⌊(N:ℝ) + 2 + (a:ℝ) ^ (1 / x)⌋₊ := by
        intro v _
        apply Nat.le_floor
        have h3 := H_nbhd G h1 h2 v
        set D := dg Gᶜ univ v
        rcases Nat.lt_or_ge D (N + 2) with h4 | h4
        · have : (D:ℝ) ≤ N + 2 := by exact_mod_cast h4.le
          linarith
        · have h5 := hN D (by omega)
          have hD : (2:ℝ) ≤ D := by exact_mod_cast (by omega : 2 ≤ D)
          have h6 : 0 < Real.log D := Real.log_pos (by linarith)
          rw [lt_div_iff₀ h6] at h5
          have h7 : Real.log (H p q D) ≤ Real.log a := by
            apply Real.log_le_log
            · exact_mod_cast one_le_H (p := p) (q := q) (n := D) (by omega)
            · exact_mod_cast h3
          have h8 : Real.log D ≤ 1 / x * Real.log a := by
            rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hx]; linarith
          have h9 : (D:ℝ) ≤ (a:ℝ) ^ (1 / x) := by
            rw [← Real.log_le_log_iff (by linarith) (by positivity), Real.log_rpow (by linarith)]
            exact h8
          linarith
      obtain ⟨I, _, hind, hc⟩ := greedy_deg Gᶜ _ univ hdeg
      have h3 := indep_le G h2 I hind
      rw [card_univ, Fintype.card_fin] at hc
      have h4 : (n:ℝ) ≤ (⌊(N:ℝ) + 2 + (a:ℝ) ^ (1 / x)⌋₊ + 1) * I.card := by exact_mod_cast hc
      have h5 : (⌊(N:ℝ) + 2 + (a:ℝ) ^ (1 / x)⌋₊ : ℝ) ≤ (N:ℝ) + 2 + (a:ℝ) ^ (1 / x) := Nat.floor_le (by positivity)
      have h6 : (I.card : ℝ) ≤ a := by exact_mod_cast h3
      calc (n:ℝ) ≤ _ := h4
        _ ≤ ((N + 4) * (a:ℝ) ^ (1 / x)) * a := by
          gcongr
          nlinarith
    · have : (n:ℝ) ≤ a := by exact_mod_cast hge
      nlinarith [mul_le_mul_of_nonneg_left hpow hNN, mul_nonneg hNN (by linarith : (0:ℝ) ≤ (a:ℝ) ^ (1 / x)),
        mul_nonneg (mul_nonneg hNN (by linarith : (0:ℝ) ≤ (a:ℝ) ^ (1 / x))) (by linarith : (0:ℝ) ≤ a)]
  apply le_of_forall_lt
  intro b hb
  obtain ⟨b', hb1, hb2⟩ := exists_between hb
  refine lt_of_lt_of_le hb1 ?_
  apply le_liminf_of_le
  · exact IsBoundedUnder.isCoboundedUnder_ge
      ⟨1, eventually_map.mpr (Eventually.of_forall fun n : ℕ => (ratio_bounds (p + 1) q n).2)⟩
  · have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hgap : 0 < 1 - (1 + 1 / x) * b' := by
      have : (1 + 1 / x) * (x / (1 + x)) = 1 := by field_simp; ring
      have h0 : 0 < 1 + 1 / x := by positivity
      nlinarith [mul_lt_mul_of_pos_left hb2 h0]
    filter_upwards [hlog.eventually_ge_atTop (Real.log (N + 4) / (1 - (1 + 1 / x) * b')),
      eventually_ge_atTop 2] with n hn1 hn2
    have h3 : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
    have hH : (0:ℝ) < H (p + 1) q n := by exact_mod_cast one_le_H (p := p + 1) (q := q) (n := n) (by omega)
    have k1 := Real.log_le_log (by positivity) (key n (by omega))
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_rpow hH] at k1
    rw [div_le_iff₀ hgap] at hn1
    rw [le_div_iff₀ h3]
    have h0 : 0 < 1 + 1 / x := by positivity
    have : (1 + 1 / x) * (b' * Real.log n) ≤ (1 + 1 / x) * Real.log (H (p + 1) q n) := by nlinarith
    exact le_of_mul_le_mul_left this h0

/-- a strict lower bound `1/j` passes to `1/(j+1)` -/
theorem c_rec_strict (p q j : ℕ) (hj : 1 ≤ j) (h : 1 / (j:ℝ) < c p q) : 1 / ((j:ℝ) + 1) < c (p + 1) q := by
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  obtain ⟨x, hx1, hx2⟩ := exists_between h
  have hx : 0 < x := lt_trans (by positivity) hx1
  refine lt_of_lt_of_le ?_ (c_rec p q x hx hx2)
  rw [div_lt_iff₀ hj'] at hx1
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- **Theorem C1.** If `c(4,3) > 1/2` (hypothesis (H)), then `c(p,2) < c(p,3)` for every `p ≥ 4`
(using the Ramsey lower bound for `K_{p-1}`). -/
theorem step23 (hH : 1 / 2 < c 4 3) (p : ℕ) (hp : 4 ≤ p) (hR : RamseyLB (p - 1)) : c p 2 < c p 3 := by
  have key : ∀ t : ℕ, 1 / (((t + 2 : ℕ):ℝ)) < c (4 + t) 3 := by
    intro t
    induction t with
    | zero => simpa using hH
    | succ t ih =>
      have := c_rec_strict (4 + t) 3 (t + 2) (by omega) ih
      push_cast at this ⊢
      rw [show (t:ℝ) + 1 + 2 = t + 2 + 1 by ring]
      exact this
  have h1 := (theorem2 p 2 (by omega) (by rwa [show p - 2 + 1 = p - 1 by omega])).1
  have h2 := key (p - 4)
  rw [show 4 + (p - 4) = p by omega, show p - 4 + 2 = p - 2 by omega, Nat.cast_sub (by omega)] at h2
  exact lt_of_le_of_lt h1 h2

end E667

#print axioms E667.c_rec
#print axioms E667.c_rec_strict
#print axioms E667.step23

namespace E667

/-- exact value `c(p, C(p-2,2)+1) = 1/2` for `p ≥ 4`, unconditional -/
theorem half (p : ℕ) (hp : 4 ≤ p) : c p ((p - 2).choose 2 + 1) = 1 / 2 := by
  apply le_antisymm
  · have h := K1 p ((p - 2).choose 2 + 1) (2 * p - 4) (by omega) (by omega) (by
      obtain ⟨t, rfl⟩ : ∃ t, p = t + 2 := ⟨p - 2, by omega⟩
      have h1 := Nat.choose_succ_succ' (t + 1) 1
      have h2 := Nat.choose_succ_succ' t 1
      rw [Nat.choose_one_right] at h1 h2
      change (t + 2).choose 2 = t + 1 + (t + 1).choose 2 at h1
      change (t + 1).choose 2 = t + t.choose 2 at h2
      simp only [Nat.add_sub_cancel]
      omega)
    refine h.trans (le_of_eq ?_)
    have hp' : (4:ℝ) ≤ p := by exact_mod_cast hp
    rw [Nat.cast_sub (by omega)]
    push_cast
    rw [div_eq_div_iff (by linarith) (by norm_num)]
    ring
  · have h := c_ge_K3 (p - 1) ((p - 2).choose 2 + 1) 1 (by omega) (by
      rw [show p - 1 - 1 = p - 2 by omega])
    rw [show p - 1 + 1 = p by omega] at h
    norm_num at h ⊢
    exact h

end E667

#print axioms E667.half

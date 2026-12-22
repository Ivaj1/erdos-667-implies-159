import E667.Upper
open Finset Filter

namespace E667

/-! Definitions copied from `FormalConjectures/ErdosProblems/667.lean`. -/

def LocallyDense (p q : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ s : Finset (Fin n), s.card = p → q ≤ (G.induce s).edgeSet.ncard

open Classical in
noncomputable def H (p q n : ℕ) : ℕ :=
  Nat.findGreatest
    (fun m => ∀ G : SimpleGraph (Fin n), LocallyDense p q G → ¬ G.CliqueFree m) n

noncomputable def c (p q : ℕ) : ℝ :=
  liminf (fun n : ℕ => Real.log (H p q n) / Real.log n) atTop

/-- `r(s,k) ≥ κ k^(s-1) / (log k)^(2s-4)` for some `κ > 0` and all `k ≥ 2`, written with graphs. For `s ≥ 3` this is
Theorem 1.1 of D. Bradač, *Off-diagonal Ramsey numbers*, arXiv:2605.28793v3. It is used only as a hypothesis. -/
def RamseyLB (s : ℕ) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ k : ℕ, 2 ≤ k → ∀ n : ℕ, (n : ℝ) < κ * (k:ℝ) ^ (s - 1) / Real.log k ^ (2 * s - 4) →
    ∃ G : SimpleGraph (Fin n), G.CliqueFree s ∧ Gᶜ.CliqueFree k

open scoped Classical

lemma ncard_eq {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) :
    (G.induce s).edgeSet.ncard = eC G s := by
  have hinj : Function.Injective (Sym2.map (Subtype.val : ↥(s : Set (Fin n)) → Fin n)) :=
    Sym2.map.injective Subtype.val_injective
  rw [← Set.ncard_image_of_injective _ hinj]
  have : Sym2.map (Subtype.val : ↥(s : Set (Fin n)) → Fin n) '' (G.induce s).edgeSet
      = ((s.sym2.filter (· ∈ G.edgeSet) : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
    rw [mem_coe, mem_eC]
    constructor
    · rintro ⟨e', he', h⟩
      induction e' using Sym2.ind with
      | _ a b =>
      rw [SimpleGraph.mem_edgeSet] at he'
      have hab : G.Adj a.1 b.1 := he'
      rw [Sym2.map_mk] at h
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]; exact ⟨⟨a.2, b.2⟩, hab⟩
      · rw [← h1, ← h2]; exact ⟨⟨b.2, a.2⟩, hab.symm⟩
    · rintro ⟨⟨hx, hy⟩, h⟩
      exact ⟨s(⟨x, hx⟩, ⟨y, hy⟩), h, rfl⟩
  rw [this, Set.ncard_coe_finset]
  rfl

lemma eC_compl {V : Type*} [Fintype V] (G : SimpleGraph V) (s : Finset V) :
    eC G s + eC Gᶜ s = s.card.choose 2 := by
  rw [← Sym2.card_image_offDiag]
  unfold eC
  rw [← card_union_of_disjoint]
  · congr 1
    ext e
    induction e using Sym2.ind with
    | _ x y =>
    rw [mem_union, mem_eC, mem_eC, mem_image, SimpleGraph.compl_adj]
    constructor
    · rintro (⟨⟨h1, h2⟩, h⟩ | ⟨⟨h1, h2⟩, h⟩)
      · exact ⟨(x, y), mem_offDiag.mpr ⟨h1, h2, h.ne⟩, rfl⟩
      · exact ⟨(x, y), mem_offDiag.mpr ⟨h1, h2, h.1⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, hab, h⟩
      obtain ⟨h1, h2, h3⟩ := mem_offDiag.mp hab
      have : (x ∈ s ∧ y ∈ s) ∧ x ≠ y := by
        rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨⟨h1, h2⟩, h3⟩
        · exact ⟨⟨h2, h1⟩, h3.symm⟩
      by_cases hG : G.Adj x y
      · exact Or.inl ⟨this.1, hG⟩
      · exact Or.inr ⟨this.1, this.2, hG⟩
  · rw [disjoint_left]
    intro e
    induction e using Sym2.ind with
    | _ x y =>
    rw [mem_eC, mem_eC, SimpleGraph.compl_adj]
    exact fun h h' => h'.2.2 h.2

lemma ld_iff {p q n : ℕ} (G : SimpleGraph (Fin n)) (h : LocallyDense p q G) (W : Finset (Fin n))
    (hW : W.card = p) : eC Gᶜ W + q ≤ p.choose 2 := by
  have h1 := h W hW
  rw [ncard_eq] at h1
  have h2 := eC_compl G W
  rw [hW] at h2; omega

lemma indep_le {n a : ℕ} (G : SimpleGraph (Fin n)) (h : G.CliqueFree (a + 1)) (I : Finset (Fin n))
    (hI : Indep Gᶜ I) : I.card ≤ a := by
  by_contra hc
  obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq (show a + 1 ≤ I.card by omega)
  refine h T ⟨?_, hTc⟩
  intro x hx y hy hne
  have := hI x (hT hx) y (hT hy)
  rw [SimpleGraph.compl_adj] at this
  by_contra hG
  exact this ⟨hne, hG⟩

/-- a `K_{j+1}`-free graph misses at least `|s| - j` pairs of `s` -/
lemma missing {V : Type*} [Fintype V] (G : SimpleGraph V) (j : ℕ) (hG : G.CliqueFree (j + 1)) :
    ∀ (m : ℕ) (s : Finset V), s.card = j + m → m ≤ eC Gᶜ s := by
  intro m
  induction m with
  | zero => intro s _; exact Nat.zero_le _
  | succ m ih =>
    intro s hs
    obtain ⟨x, hx, y, hy, hxy⟩ : ∃ x ∈ s, ∃ y ∈ s, Gᶜ.Adj x y := by
      by_contra hc
      push Not at hc
      obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq (show j + 1 ≤ s.card by omega)
      refine hG T ⟨?_, hTc⟩
      intro x hx y hy hne
      have := hc x (hT hx) y (hT hy)
      rw [SimpleGraph.compl_adj] at this
      by_contra hG'
      exact this ⟨hne, hG'⟩
    have h1 := ih (s.erase x) (by rw [card_erase_of_mem hx]; omega)
    have h2 := eC_insert Gᶜ (s.erase x) {y} x (notMem_erase _ _)
      (singleton_subset_iff.mpr (mem_erase.mpr ⟨hxy.ne.symm, hy⟩))
      (fun t ht => by rw [mem_singleton.mp ht]; exact hxy)
    rw [insert_erase hx, card_singleton] at h2
    omega

/-! ### The function `H` -/

lemma H_le (p q n : ℕ) : H p q n ≤ n := Nat.findGreatest_le _

lemma H_lt {p q n m : ℕ} (G : SimpleGraph (Fin n)) (h : LocallyDense p q G) (hG : G.CliqueFree m) :
    H p q n < m := by
  by_contra hc
  have h0 : ∀ G : SimpleGraph (Fin n), LocallyDense p q G → ¬ G.CliqueFree 0 :=
    fun G _ => SimpleGraph.not_cliqueFree_zero
  have := Nat.findGreatest_spec
    (P := fun m => ∀ G : SimpleGraph (Fin n), LocallyDense p q G → ¬ G.CliqueFree m) (Nat.zero_le n) h0
  exact this G h (hG.mono (not_lt.mp hc))

lemma one_le_H {p q n : ℕ} (hn : 1 ≤ n) : 1 ≤ H p q n := by
  apply Nat.le_findGreatest hn
  intro G _ hG
  refine hG {⟨0, hn⟩} ⟨?_, card_singleton _⟩
  rw [coe_singleton]; exact SimpleGraph.isClique_singleton _

lemma H_extremal {p q n : ℕ} (h : H p q n < n) :
    ∃ G : SimpleGraph (Fin n), LocallyDense p q G ∧ G.CliqueFree (H p q n + 1) := by
  have := Nat.findGreatest_is_greatest (Nat.lt_succ_self (H p q n)) h
  push Not at this
  exact this

lemma ratio_bounds (p q n : ℕ) :
    0 ≤ Real.log (H p q n) / Real.log n ∧ Real.log (H p q n) / Real.log n ≤ 1 := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have : Real.log n = 0 := by interval_cases n <;> simp
    rw [this]; simp
  · have h1 : (1:ℝ) ≤ H p q n := by exact_mod_cast one_le_H (by omega)
    have h2 : (H p q n : ℝ) ≤ n := by exact_mod_cast H_le p q n
    have h3 : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    refine ⟨div_nonneg (Real.log_nonneg h1) h3.le, (div_le_one h3).mpr (Real.log_le_log (by linarith) h2)⟩

lemma c_ge (p q u w C : ℕ) (hw : 0 < w) (huw : u ≤ w) (hC : 1 ≤ C)
    (h : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), LocallyDense p q G → ∀ a, G.CliqueFree (a + 1) →
      n ^ u ≤ C * a ^ w) : (u:ℝ) / w ≤ c p q := by
  have hw' : (0:ℝ) < w := by exact_mod_cast hw
  have key : ∀ n : ℕ, 1 ≤ n → n ^ u ≤ C * H p q n ^ w := by
    intro n hn
    rcases Nat.lt_or_ge (H p q n) n with hlt | hge
    · obtain ⟨G, h1, h2⟩ := H_extremal hlt
      exact h n G h1 _ h2
    · have : H p q n = n := le_antisymm (H_le p q n) hge
      rw [this]
      calc n ^ u ≤ n ^ w := Nat.pow_le_pow_right hn huw
        _ ≤ C * n ^ w := Nat.le_mul_of_pos_left _ hC
  apply le_of_forall_lt
  intro b hb
  obtain ⟨b', hb1, hb2⟩ := exists_between hb
  refine lt_of_lt_of_le hb1 ?_
  apply le_liminf_of_le
  · exact IsBoundedUnder.isCoboundedUnder_ge
      ⟨1, eventually_map.mpr (Eventually.of_forall fun n : ℕ => (ratio_bounds p q n).2)⟩
  · have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [hlog.eventually_ge_atTop (Real.log C / (w * ((u:ℝ) / w - b')) + 1),
      eventually_ge_atTop 2] with n hn1 hn2
    have hC0 : 0 ≤ Real.log C := Real.log_nonneg (by exact_mod_cast hC)
    have hgap : 0 < (u:ℝ) / w - b' := by linarith
    have hden : 0 < w * ((u:ℝ) / w - b') := by positivity
    have h3 : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
    have hH : (0:ℝ) < H p q n := by exact_mod_cast one_le_H (p := p) (q := q) (n := n) (by omega)
    have k1 : ((n:ℝ)) ^ u ≤ C * (H p q n : ℝ) ^ w := by exact_mod_cast key n (by omega)
    have k2 : u * Real.log n ≤ Real.log C + w * Real.log (H p q n) := by
      have := Real.log_le_log (by positivity) k1
      rwa [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at this
    have k3 : Real.log C ≤ Real.log n * (w * ((u:ℝ) / w - b')) := by
      rw [← div_le_iff₀ hden]; linarith
    have k4 : (w:ℝ) * ((u:ℝ) / w - b') = u - w * b' := by field_simp
    rw [k4] at k3
    rw [le_div_iff₀ h3]
    have : w * (b' * Real.log n) ≤ w * Real.log (H p q n) := by nlinarith
    exact le_of_mul_le_mul_left this hw'

lemma c_le_of_frequently (p q : ℕ) (b : ℝ)
    (h : ∃ᶠ n : ℕ in atTop, Real.log (H p q n) / Real.log n ≤ b) : c p q ≤ b :=
  liminf_le_of_frequently_le h ⟨0, eventually_map.mpr (Eventually.of_forall fun n : ℕ => (ratio_bounds p q n).1)⟩

/-- upper bound from off-diagonal Ramsey numbers -/
theorem c_le_ramsey (j q : ℕ) (hj : 2 ≤ j) (hR : RamseyLB (j + 1)) : c (j + q) q ≤ 1 / (j:ℝ) := by
  have hj0 : (0:ℝ) < j := by positivity
  apply le_of_forall_gt_imp_ge_of_dense
  intro b hb
  have hb0 : 0 < b := lt_trans (by positivity) hb
  -- an exponent `β` strictly between `1/b` and `j`
  have h1 : max (1 / b) 1 < (j:ℝ) := by
    apply max_lt
    · rw [div_lt_iff₀ hb0]; rw [div_lt_iff₀ hj0] at hb; linarith
    · exact_mod_cast hj
  obtain ⟨β, hβ1, hβ2⟩ := exists_between h1
  have hβb : 1 / b < β := (le_max_left _ _).trans_lt hβ1
  have hβ : 1 < β := (le_max_right _ _).trans_lt hβ1
  have hβb' : 1 < β * b := by rwa [div_lt_iff₀ hb0] at hβb
  obtain ⟨κ, hκ, hG⟩ := hR
  have hcast : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun k : ℕ => Real.log k) atTop atTop := Real.tendsto_log_atTop.comp hcast
  -- `k ^ β` is eventually below the Ramsey bound
  have e1 : ∀ᶠ k : ℕ in atTop, (k:ℝ) ^ β < κ * (k:ℝ) ^ (j + 1 - 1) / Real.log k ^ (2 * (j + 1) - 4) := by
    have ho := (isLittleO_log_rpow_rpow_atTop (2 * (j + 1) - 4 : ℕ) (sub_pos.mpr hβ2)).def (half_pos hκ)
    filter_upwards [hcast.eventually ho, eventually_ge_atTop 2, hlog.eventually_gt_atTop 0] with k h2 h3 h4
    have hk : (0:ℝ) < k := by positivity
    rw [Real.rpow_natCast, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h2
    rw [lt_div_iff₀ (by positivity), Nat.add_sub_cancel]
    have h5 : (k:ℝ) ^ β * (k:ℝ) ^ ((j:ℝ) - β) = (k:ℝ) ^ j := by
      rw [← Real.rpow_add hk, ← Real.rpow_natCast]; congr 1; ring
    have h6 : 0 < (k:ℝ) ^ β := by positivity
    have h7 : 0 < (k:ℝ) ^ j := by positivity
    calc (k:ℝ) ^ β * Real.log k ^ (2 * (j + 1) - 4) ≤ (k:ℝ) ^ β * (κ / 2 * (k:ℝ) ^ ((j:ℝ) - β)) := by gcongr
      _ = κ / 2 * (k:ℝ) ^ j := by rw [← h5]; ring
      _ < κ * (k:ℝ) ^ j := by nlinarith
  have hn : Tendsto (fun k : ℕ => ⌊(k:ℝ) ^ β⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by linarith)).comp hcast)
  apply c_le_of_frequently
  apply hn.frequently
  apply Eventually.frequently
  filter_upwards [e1, eventually_ge_atTop 2, hlog.eventually_ge_atTop (b * Real.log 2 / (β * b - 1)),
    hn.eventually_ge_atTop 2] with k h2 h3 h4 h5
  have hk : (1:ℝ) < k := by exact_mod_cast h3
  have hpow : (0:ℝ) < (k:ℝ) ^ β := by positivity
  obtain ⟨G, g1, g2⟩ := hG k h3 ⌊(k:ℝ) ^ β⌋₊ ((Nat.floor_le hpow.le).trans_lt h2)
  have hLD : LocallyDense (j + q) q Gᶜ := by
    intro s hs
    rw [ncard_eq]
    exact missing G j g1 q s hs
  have h6 := H_lt Gᶜ hLD g2
  set n := ⌊(k:ℝ) ^ β⌋₊ with hndef
  have hnr : (2:ℝ) ≤ n := by exact_mod_cast h5
  have h7 : 0 < Real.log n := Real.log_pos (by linarith)
  have h8 : Real.log (H (j + q) q n) ≤ Real.log k := by
    apply Real.log_le_log
    · exact_mod_cast one_le_H (p := j + q) (q := q) (n := n) (by omega)
    · exact_mod_cast h6.le
  have h9 : β * Real.log k - Real.log 2 ≤ Real.log n := by
    have : (k:ℝ) ^ β / 2 ≤ n := by
      have := Nat.lt_floor_add_one ((k:ℝ) ^ β)
      rw [← hndef] at this; linarith
    have := Real.log_le_log (by positivity) this
    rwa [Real.log_div hpow.ne' (by norm_num), Real.log_rpow (by linarith)] at this
  have h10 : b * Real.log 2 ≤ Real.log k * (β * b - 1) := by
    rwa [div_le_iff₀ (by linarith)] at h4
  rw [div_le_iff₀ h7]
  nlinarith [mul_le_mul_of_nonneg_left h9 hb0.le]

/-- lower bound (K3) -/
theorem c_ge_K3 (s q j : ℕ) (hs : 2 ≤ s) (hq : (s - 1).choose 2 + 1 ≤ q) :
    1 / ((j:ℝ) + 1) ≤ c (s + j) q := by
  obtain ⟨C, hC, hK⟩ := K3.{0} s q hs hq j
  have := c_ge (s + j) q 1 (j + 1) C (by omega) (by omega) hC (by
    intro n G hG a ha
    have := hK Gᶜ univ a (fun W _ hW => ld_iff G hG W hW) (fun I _ hI => indep_le G ha I hI)
    rwa [card_univ, Fintype.card_fin, ← pow_one n] at this)
  push_cast at this
  exact this

/-- **Theorem 2** (for all `1 ≤ q ≤ p - 2`), assuming the Ramsey lower bound for `K_{p-q+1}`. -/
theorem theorem2 (p q : ℕ) (hp : q + 2 ≤ p) (hR : RamseyLB (p - q + 1)) :
    c p q ≤ 1 / ((p:ℝ) - q) ∧ c p q < c p ((q + 1).choose 2 + 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, p = j + 2 + q := ⟨p - q - 2, by omega⟩
  have e0 : j + 2 + q - q + 1 = (j + 2) + 1 := by omega
  rw [e0] at hR
  have h1 := c_le_ramsey (j + 2) q (by omega) hR
  have e1 : (((j + 2 + q : ℕ):ℝ)) - q = j + 2 := by push_cast; ring
  have h1' : c (j + 2 + q) q ≤ 1 / ((j:ℝ) + 2) := by push_cast at h1; exact h1
  refine ⟨by rw [e1]; exact h1', lt_of_le_of_lt h1' ?_⟩
  have h2 := c_ge_K3 (q + 2) ((q + 1).choose 2 + 1) j (by omega) (by
    show (q + 2 - 1).choose 2 + 1 ≤ _
    rw [show q + 2 - 1 = q + 1 by omega])
  rw [show q + 2 + j = j + 2 + q by omega] at h2
  refine lt_of_lt_of_le ?_ h2
  apply one_div_lt_one_div_of_lt <;> first | positivity | linarith

/-- the first step is strict for every `p ≥ 4`, with exact values -/
theorem first_step (p : ℕ) (hp : 4 ≤ p) (h1 : RamseyLB p) (h2 : RamseyLB (p - 1)) :
    c p 1 = 1 / ((p:ℝ) - 1) ∧ c p 2 = 1 / ((p:ℝ) - 2) ∧ c p 1 < c p 2 := by
  have a := theorem2 p 1 (by omega) (by rwa [show p - 1 + 1 = p by omega])
  have b := theorem2 p 2 (by omega) (by rwa [show p - 2 + 1 = p - 1 by omega])
  have a' := c_ge_K3 2 1 (p - 2) le_rfl (by norm_num)
  have b' := c_ge_K3 3 2 (p - 3) (by norm_num) (by norm_num [Nat.choose])
  rw [show 2 + (p - 2) = p by omega, Nat.cast_sub (by omega)] at a'
  rw [show 3 + (p - 3) = p by omega, Nat.cast_sub (by omega)] at b'
  have e1 : (p:ℝ) - (2:ℕ) + 1 = p - 1 := by push_cast; ring
  have e2 : (p:ℝ) - (3:ℕ) + 1 = p - 2 := by push_cast; ring
  rw [e1] at a'; rw [e2] at b'
  have a1 := a.1; have b1 := b.1
  push_cast at a1 b1
  exact ⟨le_antisymm a1 a', le_antisymm b1 b', a.2⟩

/-- lower bound in Theorem 1, unconditional: `c(2k+1, C(2k,2)) ≥ k/(k+1)` -/
theorem theorem1_lower (k : ℕ) (hk : 1 ≤ k) : (k:ℝ) / (k + 1) ≤ c (2 * k + 1) ((2 * k).choose 2) := by
  have := c_ge (2 * k + 1) ((2 * k).choose 2) k (k + 1) ((2 * k + 1) ^ k) (by omega) (by omega)
    (Nat.one_le_pow _ _ (by omega)) (by
    intro n G hG a ha
    have hI : ∀ I : Finset (Fin n), Indep Gᶜ I → I.card ≤ a := fun I hI => indep_le G ha I hI
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [zero_pow (by omega)]; exact Nat.zero_le _
    have ha1 : 1 ≤ a := by
      have := hI {⟨0, hn⟩} (by
        intro x hx y hy
        rw [mem_singleton.mp hx, mem_singleton.mp hy]; exact Gᶜ.loopless.irrefl _)
      simpa using this
    have hch : (2 * k + 1).choose 2 = 2 * k + (2 * k).choose 2 := by
      have := Nat.choose_succ_succ' (2 * k) 1
      rwa [Nat.choose_one_right] at this
    set δ := (n - 1) / a with hδ
    have d1 : a * δ < n := by have := Nat.mul_div_le (n - 1) a; rw [← hδ] at this; omega
    have d2 : n ≤ a * (δ + 1) := by have := Nat.lt_mul_div_succ (n - 1) ha1; rw [← hδ] at this; omega
    rcases Nat.lt_or_ge δ (2 * k + 1) with hlt | hge
    · calc n ^ k ≤ (a * (2 * k + 1)) ^ k := by
            gcongr; exact d2.trans (Nat.mul_le_mul_left _ (by omega))
        _ = (2 * k + 1) ^ k * a ^ k := by rw [mul_pow]; ring
        _ ≤ (2 * k + 1) ^ k * a ^ (k + 1) := by gcongr <;> omega
    · have h1 := core1 Gᶜ k a δ hge (fun W hW => by have := ld_iff G hG W hW; omega) hI
        (by rw [Fintype.card_fin]; exact d1)
      calc n ^ k ≤ (a * ((2 * k + 1) * (δ - 1))) ^ k := by
            gcongr
            refine d2.trans (Nat.mul_le_mul_left _ ?_)
            calc δ + 1 ≤ 3 * (δ - 1) := by omega
              _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
        _ = (2 * k + 1) ^ k * a ^ k * (δ - 1) ^ k := by rw [mul_pow, mul_pow]; ring
        _ ≤ (2 * k + 1) ^ k * a ^ k * a := by gcongr
        _ = _ := by ring)
  push_cast at this
  exact this

/-- `c(p,q) ≤ (v+1)/u` whenever `u (p-2) + 1 ≤ v r` and `q + r ≤ C(p,2)` -/
lemma c_le_ratio (p q r u v : ℕ) (hp : 2 ≤ p) (hq : q + r ≤ p.choose 2) (hu : 1 ≤ u)
    (huv : u * (p - 2) + 1 ≤ v * r) : c p q ≤ ((v:ℝ) + 1) / u := by
  have hcast : Tendsto (fun a : ℕ => (a:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hm : Tendsto (fun a : ℕ => (16 * (r + 1) * a) ^ u) atTop atTop := by
    refine tendsto_atTop_mono (fun a => ?_) tendsto_id
    calc a ≤ 16 * (r + 1) * a := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ _ := Nat.le_self_pow (by omega) _
  have e1 : ∀ᶠ a : ℕ in atTop, 2 * ((16 * (r + 1) * a : ℕ) : ℝ) ^ u < Real.exp a := by
    have hC : (0:ℝ) < 2 * (16 * (r + 1)) ^ u := by positivity
    have h := hcast.eventually ((Real.tendsto_exp_div_pow_atTop u).eventually_gt_atTop (2 * (16 * (r + 1)) ^ u))
    filter_upwards [h, eventually_ge_atTop 1] with a h1 h2
    have ha : (0:ℝ) < a := by exact_mod_cast h2
    rw [lt_div_iff₀ (by positivity)] at h1
    push_cast
    rw [mul_pow, ← mul_assoc]
    exact h1
  apply c_le_of_frequently
  apply hm.frequently
  apply Eventually.frequently
  filter_upwards [e1, eventually_ge_atTop 1,
    hcast.eventually_ge_atTop (Real.exp 2 * 2 ^ ((p + 1).choose 2))] with a h1 h2 h3
  obtain ⟨F, hF1, hF2⟩ := sparse_graph_explicit p r u v a hp huv h2 h3 h1
  have hLD : LocallyDense p q Fᶜ := by
    intro W hW
    rw [ncard_eq]
    have := eC_compl F W
    have := hF1 W hW
    rw [hW] at *
    omega
  have hfree : Fᶜ.CliqueFree ((16 * (r + 1) * a) ^ (v + 1)) := by
    intro T hT
    refine hF2 T hT.card_eq fun x hx y hy hadj => ?_
    exact ((SimpleGraph.compl_adj _ _ _).mp (hT.isClique hx hy hadj.ne)).2 hadj
  have h4 := H_lt Fᶜ hLD hfree
  have hm2 : 2 ≤ 16 * (r + 1) * a := by nlinarith
  have hm1 : (1:ℝ) < ((16 * (r + 1) * a : ℕ) : ℝ) := by exact_mod_cast hm2
  have hlog : 0 < Real.log ((16 * (r + 1) * a : ℕ) : ℝ) := Real.log_pos hm1
  have hu' : (0:ℝ) < u := by exact_mod_cast hu
  have h5 : Real.log (H p q ((16 * (r + 1) * a) ^ u)) ≤ ((v:ℝ) + 1) * Real.log ((16 * (r + 1) * a : ℕ) : ℝ) := by
    have h6 : (0:ℝ) < H p q ((16 * (r + 1) * a) ^ u) := by
      exact_mod_cast one_le_H (p := p) (q := q) (Nat.one_le_pow _ _ (by omega))
    have h7 : (H p q ((16 * (r + 1) * a) ^ u) : ℝ) ≤ ((16 * (r + 1) * a : ℕ) : ℝ) ^ (v + 1) := by
      exact_mod_cast h4.le
    have := Real.log_le_log h6 h7
    rw [Real.log_pow] at this
    push_cast at this ⊢
    exact this
  rw [Nat.cast_pow, Real.log_pow, div_le_div_iff₀ (by positivity) hu']
  nlinarith

/-- **(K1)**, unconditional: `c(p,q) ≤ (p-2)/r` for `r ≥ 1` and `q ≤ C(p,2) - r`. -/
theorem K1 (p q r : ℕ) (hp : 2 ≤ p) (hr : 1 ≤ r) (hq : q + r ≤ p.choose 2) :
    c p q ≤ ((p:ℝ) - 2) / r := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨u, hu⟩ := exists_nat_gt (2 / ε)
  have hu0 : (0:ℝ) < u := lt_trans (by positivity) hu
  have hu1 : 1 ≤ u := by exact_mod_cast hu0
  set w := u * (p - 2) / r with hw
  have h1 := c_le_ratio p q r u (w + 1) hp hq hu1 (by
    have := Nat.lt_mul_div_succ (u * (p - 2)) hr
    rw [← hw, mul_comm r] at this
    exact this)
  have h2 : (w:ℝ) ≤ u * ((p:ℝ) - 2) / r := by
    have := Nat.cast_div_le (α := ℝ) (m := u * (p - 2)) (n := r)
    rw [← hw] at this
    push_cast [Nat.cast_sub hp] at this
    exact this
  have h3 : 2 / (u:ℝ) ≤ ε := by
    rw [div_lt_iff₀ hε] at hu
    rw [div_le_iff₀ hu0]; linarith
  calc c p q ≤ (((w + 1 : ℕ):ℝ) + 1) / u := h1
    _ = w / u + 2 / u := by push_cast; ring
    _ ≤ (u * ((p:ℝ) - 2) / r) / u + 2 / u := by gcongr
    _ = ((p:ℝ) - 2) / r + 2 / u := by field_simp
    _ ≤ _ := by gcongr

/-- upper bound in Theorem 1, unconditional: `c(2k+1, C(2k,2) - 1) ≤ (2k-1)/(2k+1)` -/
theorem theorem1_upper (k : ℕ) (hk : 1 ≤ k) :
    c (2 * k + 1) ((2 * k).choose 2 - 1) ≤ (((2 * k + 1 : ℕ):ℝ) - 2) / ((2 * k + 1 : ℕ):ℝ) := by
  refine K1 (2 * k + 1) _ (2 * k + 1) (by omega) (by omega) ?_
  have h1 := Nat.choose_succ_succ' (2 * k) 1
  rw [Nat.choose_one_right] at h1
  change (2 * k + 1).choose 2 = 2 * k + (2 * k).choose 2 at h1
  have h2 : 1 ≤ (2 * k).choose 2 := Nat.choose_pos (by omega)
  omega

/-- **Theorem 1**: strict step for odd `p = 2k+1`, unconditional. -/
theorem theorem1 (k : ℕ) (hk : 1 ≤ k) :
    c (2 * k + 1) ((2 * k).choose 2 - 1) < c (2 * k + 1) ((2 * k).choose 2) := by
  refine lt_of_le_of_lt (theorem1_upper k hk) (lt_of_lt_of_le ?_ (theorem1_lower k hk))
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  push_cast
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Theorem 1 in terms of `p`: `c(p, C(p-1,2) - 1) < c(p, C(p-1,2))` for every odd `p ≥ 3`. -/
theorem theorem1_odd (p : ℕ) (hp : 3 ≤ p) (hodd : Odd p) :
    c p ((p - 1).choose 2 - 1) < c p ((p - 1).choose 2) := by
  obtain ⟨k, rfl⟩ := hodd
  exact theorem1 k (by omega)

end E667

#print axioms E667.theorem1_lower
#print axioms E667.K1
#print axioms E667.theorem1
#print axioms E667.theorem1_odd
#print axioms E667.theorem2
#print axioms E667.first_step

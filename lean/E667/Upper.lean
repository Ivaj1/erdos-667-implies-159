import E667.Comb
open Finset

/-! # Upper bound (K1): sparse random graphs with an edge-disjoint family removed

Everything is a finite sum: the "probability" of a set `S ⊆ E` is `x ^ |S| * (1 - x) ^ (|E| - |S|)`. -/

namespace E667
open scoped Classical

section hyper
variable {E : Type*} [Fintype E]

/-- weight of `S` when every element is kept with probability `x` -/
noncomputable def wt (x : ℝ) (S : Finset E) : ℝ := (∏ _e ∈ S, x) * ∏ _e ∈ univ \ S, (1 - x)

lemma wt_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (S : Finset E) : 0 ≤ wt x S :=
  mul_nonneg (prod_nonneg fun _ _ => h0) (prod_nonneg fun _ _ => by linarith)

lemma sum_wt (x : ℝ) : ∑ S : Finset E, wt x S = 1 := by
  have := prod_add (fun _ : E => x) (fun _ => 1 - x) univ
  rw [powerset_univ] at this
  unfold wt
  rw [← this]; simp

/-- probability that `D ⊆ S` -/
lemma sum_wt_subset (x : ℝ) (D : Finset E) :
    ∑ S : Finset E, wt x S * (if D ⊆ S then 1 else 0) = x ^ D.card := by
  have h := prod_add (fun _ : E => x) (fun e => if e ∈ D then 0 else 1 - x) univ
  rw [powerset_univ] at h
  have h2 : ∏ e : E, (x + if e ∈ D then 0 else 1 - x) = x ^ D.card := by
    have : ∀ e : E, (x + if e ∈ D then 0 else 1 - x) = if e ∈ D then x else 1 := by
      intro e; split_ifs <;> ring
    rw [prod_congr rfl (fun e _ => this e), prod_ite_mem, univ_inter, prod_const]
  rw [← h2, h]
  refine sum_congr rfl fun S _ => ?_
  unfold wt
  rw [mul_assoc]; congr 1
  split_ifs with hD
  · rw [mul_one]
    refine prod_congr rfl fun e he => ?_
    rw [ite_eq_right (fun h => (mem_sdiff.mp he).2 (hD h))]
  · obtain ⟨e, he, heS⟩ := not_subset.mp hD
    rw [mul_zero]
    exact (Finset.prod_eq_zero (f := fun e => if e ∈ D then (0:ℝ) else 1 - x)
      (mem_sdiff.mpr ⟨mem_univ e, heS⟩) (by simp [he])).symm

/-- expectation of `2 ^ (-|S ∩ P|)` -/
lemma sum_wt_half (x : ℝ) (P : Finset E) :
    ∑ S : Finset E, wt x S * (1 / 2) ^ (S ∩ P).card = (1 - x / 2) ^ P.card := by
  have h := prod_add (fun e : E => if e ∈ P then x * (1 / 2) else x) (fun _ => 1 - x) univ
  rw [powerset_univ] at h
  have h2 : ∏ e : E, ((if e ∈ P then x * (1 / 2) else x) + (1 - x)) = (1 - x / 2) ^ P.card := by
    have : ∀ e : E, ((if e ∈ P then x * (1 / 2) else x) + (1 - x)) = if e ∈ P then 1 - x / 2 else 1 := by
      intro e; split_ifs <;> ring
    rw [prod_congr rfl (fun e _ => this e), prod_ite_mem, univ_inter, prod_const]
  rw [← h2, h]
  refine sum_congr rfl fun S _ => ?_
  unfold wt
  have : ∏ e ∈ S, (if e ∈ P then x * (1 / 2) else x) = (∏ _e ∈ S, x) * (1 / 2) ^ (S ∩ P).card := by
    rw [← prod_const, ← prod_ite_mem, ← prod_mul_distrib]
    refine prod_congr rfl fun e _ => ?_
    split_ifs <;> ring
  rw [this]; ring

/-- **Edge-disjoint family argument.** `B` is a family of bad `b`-sets and each `P T` a test set; a set `S`
contains no bad set and meets every test set. -/
theorem hyper {ι : Type*} (B : Finset (Finset E)) (I : Finset ι) (P : ι → Finset E) (b s M K : ℕ)
    (hb : 1 ≤ b) (hB : ∀ D ∈ B, D.card = b) (hP : ∀ T ∈ I, M ≤ (P T).card)
    (hK' : ∀ T ∈ I, ∃ X : Finset (Finset E), X.card ≤ K ∧ ∀ D ∈ B, ¬ Disjoint D (P T) → D ∈ X) (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1)
    (hsum : (I.card : ℝ) * (2 ^ (b * s) * (1 - x / 2) ^ M + (K.choose s : ℝ) * x ^ (b * s)) < 1) :
    ∃ S : Finset E, (∀ D ∈ B, ¬ D ⊆ S) ∧ ∀ T ∈ I, ¬ Disjoint S (P T) := by
  have hK : ∀ T ∈ I, (B.filter (fun D => ¬ Disjoint D (P T))).card ≤ K := by
    intro T hT
    obtain ⟨X, hX, h⟩ := hK' T hT
    exact (card_le_card fun D hD => h D (mem_filter.mp hD).1 (mem_filter.mp hD).2).trans hX
  -- disjoint `s`-families of bad sets touching `P T`
  set Q : ι → Finset (Finset (Finset E)) := fun T =>
    ((B.filter (fun D => ¬ Disjoint D (P T))).powersetCard s).filter
      (fun A => (A : Set (Finset E)).PairwiseDisjoint id) with hQ
  obtain ⟨S, hS⟩ : ∃ S : Finset E, ∀ T ∈ I, b * s ≤ (S ∩ P T).card ∧ ∀ A ∈ Q T, ¬ A.biUnion id ⊆ S := by
    by_contra hc
    push Not at hc
    have key : ∀ S : Finset E, wt x S ≤ ∑ T ∈ I, (2 ^ (b * s) * (wt x S * (1 / 2) ^ (S ∩ P T).card)
        + ∑ A ∈ Q T, wt x S * (if A.biUnion id ⊆ S then 1 else 0)) := by
      intro S
      have hw := wt_nonneg h0 h1 S
      have hin : ∀ T, 0 ≤ ∑ A ∈ Q T, wt x S * (if A.biUnion id ⊆ S then (1:ℝ) else 0) := fun T =>
        sum_nonneg fun A _ => mul_nonneg hw (by split_ifs <;> norm_num)
      obtain ⟨T, hT, h⟩ := hc S
      refine le_trans ?_ (single_le_sum (fun T _ => add_nonneg (by positivity) (hin T)) hT)
      by_cases h2 : b * s ≤ (S ∩ P T).card
      · obtain ⟨A, hA, hAS⟩ := h h2
        have := single_le_sum (f := fun A : Finset (Finset E) => wt x S * (if A.biUnion id ⊆ S then (1:ℝ) else 0))
          (fun A _ => mul_nonneg hw (by split_ifs <;> norm_num)) hA
        simp only [ite_eq_left hAS, mul_one] at this
        have h3 : 0 ≤ 2 ^ (b * s) * (wt x S * (1 / 2) ^ (S ∩ P T).card) := by positivity
        linarith
      · have h3 : (1:ℝ) ≤ 2 ^ (b * s) * (1 / 2) ^ (S ∩ P T).card := by
          calc (1:ℝ) = 2 ^ (b * s) * (1 / 2) ^ (b * s) := by rw [← mul_pow]; norm_num
            _ ≤ _ := mul_le_mul_of_nonneg_left
                (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity)
        have := hin T
        nlinarith
    have h2 := sum_le_sum (fun S (_ : S ∈ (univ : Finset (Finset E))) => key S)
    rw [sum_wt, sum_comm] at h2
    refine absurd (h2.trans ?_) (not_le.mpr hsum)
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun T hT => ?_
    rw [sum_add_distrib, ← mul_sum, sum_wt_half, sum_comm]
    refine add_le_add ?_ ?_
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact pow_le_pow_of_le_one (by linarith) (by linarith) (hP T hT)
    · have h3 : ∀ A ∈ Q T, ∑ S : Finset E, wt x S * (if A.biUnion id ⊆ S then (1:ℝ) else 0) ≤ x ^ (b * s) := by
        intro A hA
        obtain ⟨h4, h5⟩ := mem_filter.mp hA
        obtain ⟨h6, h7⟩ := mem_powersetCard.mp h4
        have h8 : ∑ D ∈ A, (id D).card = b * s := by
          simp only [id]
          rw [sum_congr rfl (fun D hD => hB D (mem_filter.mp (h6 hD)).1), sum_const, h7, smul_eq_mul, mul_comm]
        rw [sum_wt_subset, card_biUnion (fun a ha c hc hne => h5 ha hc hne), h8]
      refine (sum_le_card_nsmul _ _ _ h3).trans ?_
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : (Q T).card ≤ K.choose s := by
        refine (card_filter_le _ _).trans ?_
        rw [card_powersetCard]
        exact Nat.choose_le_choose _ (hK T hT)
      exact_mod_cast this
  -- a maximal family of disjoint bad sets inside `S`
  set Z : Finset (Finset (Finset E)) := B.powerset.filter
    (fun A => (A : Set (Finset E)).PairwiseDisjoint id ∧ ∀ D ∈ A, D ⊆ S) with hZ
  have hne : Z.Nonempty := ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, by simp, by simp⟩⟩
  obtain ⟨A, hA, hmax⟩ := exists_max_image Z card hne
  obtain ⟨hAB, hAd, hAS⟩ := mem_filter.mp hA
  rw [mem_powerset] at hAB
  refine ⟨S \ A.biUnion id, ?_, ?_⟩
  · intro D hD hDS
    have hdis : ∀ D' ∈ A, Disjoint D D' := by
      intro D' hD'
      rw [disjoint_left]
      intro e he he'
      exact (mem_sdiff.mp (hDS he)).2 (mem_biUnion.mpr ⟨D', hD', he'⟩)
    have hDA : D ∉ A := by
      intro h
      have := disjoint_self.mp (hdis D h)
      have h2 := hB D hD
      rw [this] at h2; simp at h2; omega
    have h2 : insert D A ∈ Z := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hD hAB), ?_, ?_⟩
      · rw [coe_insert]
        exact hAd.insert fun D' hD' _ => hdis D' hD'
      · intro D' hD'
        rcases mem_insert.mp hD' with rfl | h
        · exact hDS.trans sdiff_subset
        · exact hAS D' h
    have := hmax _ h2
    rw [card_insert_of_notMem hDA] at this
    omega
  · intro T hT hdis
    obtain ⟨h2, h3⟩ := hS T hT
    set A' := A.filter (fun D => ¬ Disjoint D (P T)) with hA'
    have h4 : S ∩ P T ⊆ A'.biUnion id := by
      intro e he
      obtain ⟨he1, he2⟩ := mem_inter.mp he
      have : e ∈ A.biUnion id := by
        by_contra hh
        exact disjoint_left.mp hdis (mem_sdiff.mpr ⟨he1, hh⟩) he2
      obtain ⟨D, hD, heD⟩ := mem_biUnion.mp this
      exact mem_biUnion.mpr ⟨D, mem_filter.mpr ⟨hD, fun hh => disjoint_left.mp hh heD he2⟩, heD⟩
    have h5 : (S ∩ P T).card ≤ A'.card * b :=
      (card_le_card h4).trans (card_biUnion_le_card_mul _ _ _
        fun D hD => (hB D (hAB (mem_filter.mp hD).1)).le)
    have h6 : s ≤ A'.card := by
      have : b * s ≤ b * A'.card := by rw [mul_comm b A'.card]; exact h2.trans h5
      exact Nat.le_of_mul_le_mul_left this hb
    obtain ⟨A'', h7, h8⟩ := exists_subset_card_eq h6
    refine h3 A'' (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, h8⟩, ?_⟩) ?_
    · intro D hD
      obtain ⟨a, b⟩ := mem_filter.mp (h7 hD)
      exact mem_filter.mpr ⟨hAB a, b⟩
    · exact hAd.subset (by exact_mod_cast h7.trans (filter_subset _ _))
    · exact biUnion_subset.mpr fun D hD => hAS D (mem_filter.mp (h7 hD)).1

end hyper

/-- pairs of distinct vertices of `T` -/
noncomputable def prs {V : Type*} (T : Finset V) : Finset (Sym2 V) := T.offDiag.image (Function.uncurry Sym2.mk)

lemma mem_prs {V : Type*} (T : Finset V) (x y : V) : s(x, y) ∈ prs T ↔ (x ∈ T ∧ y ∈ T) ∧ x ≠ y := by
  unfold prs
  rw [mem_image]
  constructor
  · rintro ⟨⟨a, b⟩, hab, h⟩
    obtain ⟨h1, h2, h3⟩ := mem_offDiag.mp hab
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨h1, h2⟩, h3⟩
    · exact ⟨⟨h2, h1⟩, h3.symm⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨(x, y), mem_offDiag.mpr ⟨h1, h2, h3⟩, rfl⟩

/-- **Finite form of (K1).** With `n` vertices, edge probability `x`, and any `s`: if the union bound is below `1`,
some graph has at most `r` edges on every `p` vertices and an edge inside every `t` vertices. -/
theorem sparse_graph {V : Type*} [Fintype V] (p r t s : ℕ) (hp : 2 ≤ p) (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1)
    (hsum : ((Fintype.card V : ℝ) ^ t) * (2 ^ ((r + 1) * s) * (1 - x / 2) ^ (t.choose 2)
      + ((t ^ 2 * (Fintype.card V ^ (p - 2) * 2 ^ ((p + 1).choose 2))).choose s : ℝ) * x ^ ((r + 1) * s)) < 1) :
    ∃ F : SimpleGraph V, (∀ W : Finset V, W.card = p → eC F W ≤ r) ∧ ∀ T : Finset V, T.card = t → ¬ Indep F T := by
  set B : Finset (Finset (Sym2 V)) :=
    univ.filter (fun D => D.card = r + 1 ∧ ∃ W : Finset V, W.card = p ∧ D ⊆ W.sym2) with hBdef
  obtain ⟨S, hS1, hS2⟩ := hyper B ((univ : Finset V).powersetCard t) prs (r + 1) s (t.choose 2)
    (t ^ 2 * (Fintype.card V ^ (p - 2) * 2 ^ ((p + 1).choose 2))) (by omega)
    (fun D hD => (mem_filter.mp hD).2.1)
    (fun T hT => by
      unfold prs
      rw [Sym2.card_image_offDiag, (mem_powersetCard.mp hT).2])
    (fun T hT => by
      have hTc := (mem_powersetCard.mp hT).2
      refine ⟨_, ?_, show ∀ D ∈ B, ¬ Disjoint D (prs T) → D ∈ (T ×ˢ T).biUnion fun z =>
          ((univ : Finset V).powersetCard (p - 2)).biUnion fun R =>
            (insert z.1 (insert z.2 R)).sym2.powerset.filter fun _ => R.card = p - 2 from ?_⟩
      swap
      · intro D hD1 hD2
        obtain ⟨_, W, hW, hDW⟩ := (mem_filter.mp hD1).2
        obtain ⟨e, he, he'⟩ := not_disjoint_iff.mp hD2
        induction e using Sym2.ind with
        | _ a c =>
        obtain ⟨⟨ha, hc⟩, hac⟩ := (mem_prs T a c).mp he'
        obtain ⟨haW, hcW⟩ := mk_mem_sym2_iff.mp (hDW he)
        have hcW' : c ∈ W.erase a := mem_erase.mpr ⟨hac.symm, hcW⟩
        have hR : ((W.erase a).erase c).card = p - 2 := by
          rw [card_erase_of_mem hcW', card_erase_of_mem haW]; omega
        refine mem_biUnion.mpr ⟨(a, c), mem_product.mpr ⟨ha, hc⟩, mem_biUnion.mpr
          ⟨(W.erase a).erase c, mem_powersetCard.mpr ⟨subset_univ _, hR⟩, mem_filter.mpr ⟨?_, hR⟩⟩⟩
        rw [mem_powerset, insert_erase hcW', insert_erase haW]
        exact hDW
      have hT2 : (T ×ˢ T).card = t ^ 2 := by rw [card_product, hTc]; ring
      rw [← hT2]
      refine card_biUnion_le_card_mul _ _ _ fun z _ => ?_
      refine (card_biUnion_le_card_mul _ _ (2 ^ ((p + 1).choose 2)) fun R hR => ?_).trans ?_
      · refine (card_filter_le _ _).trans ?_
        rw [card_powerset, card_sym2]
        refine Nat.pow_le_pow_right (by norm_num) (Nat.choose_le_choose _ ?_)
        have h2 := card_insert_le z.1 (insert z.2 R)
        have h3 := card_insert_le z.2 R
        have h4 := (mem_powersetCard.mp hR).2
        omega
      · refine Nat.mul_le_mul_right _ ?_
        rw [card_powersetCard, card_univ]
        exact Nat.choose_le_pow _ _)
    x h0 h1 (by
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ ?_) hsum
      · rw [card_powersetCard, card_univ]
        exact_mod_cast Nat.choose_le_pow _ _
      · have : 0 ≤ 1 - x / 2 := by linarith
        positivity)
  obtain ⟨F, hF⟩ : ∃ F : SimpleGraph V, ∀ a c, F.Adj a c ↔ s(a, c) ∈ S ∧ a ≠ c :=
    ⟨SimpleGraph.fromEdgeSet (S : Set (Sym2 V)), fun a c => SimpleGraph.fromEdgeSet_adj _⟩
  refine ⟨F, ?_, ?_⟩
  · intro W hW
    by_contra hc
    push Not at hc
    obtain ⟨D, hD, hDc⟩ := exists_subset_card_eq (show r + 1 ≤ _ from hc)
    refine hS1 D (mem_filter.mpr ⟨mem_univ _, hDc, W, hW, hD.trans (filter_subset _ _)⟩) ?_
    intro e he
    induction e using Sym2.ind with
    | _ a c => exact ((hF a c).mp ((mem_eC F W a c).mp (hD he)).2).1
  · intro T hT hI
    obtain ⟨e, he, he'⟩ := not_disjoint_iff.mp (hS2 T (mem_powersetCard.mpr ⟨subset_univ _, hT⟩))
    induction e using Sym2.ind with
    | _ a c =>
    obtain ⟨⟨ha, hc⟩, hac⟩ := (mem_prs T a c).mp he'
    exact hI a ha c hc ((hF a c).mpr ⟨he, hac⟩)

/-- Explicit parameters: `m = 16 (r+1) a`, `n = m^u`, `x = m^(-v)`, `t = m^(v+1)`, `s = a t`. -/
theorem sparse_graph_explicit (p r u v a : ℕ) (hp : 2 ≤ p) (huv : u * (p - 2) + 1 ≤ v * r) (ha : 1 ≤ a)
    (h1 : Real.exp 2 * 2 ^ ((p + 1).choose 2) ≤ a)
    (h2 : 2 * ((16 * (r + 1) * a : ℕ) : ℝ) ^ u < Real.exp a) :
    ∃ F : SimpleGraph (Fin ((16 * (r + 1) * a) ^ u)),
      (∀ W : Finset (Fin ((16 * (r + 1) * a) ^ u)), W.card = p → eC F W ≤ r) ∧
      ∀ T : Finset (Fin ((16 * (r + 1) * a) ^ u)), T.card = (16 * (r + 1) * a) ^ (v + 1) → ¬ Indep F T := by
  set m : ℕ := 16 * (r + 1) * a with hm
  set t : ℕ := m ^ (v + 1) with ht
  set C : ℕ := 2 ^ ((p + 1).choose 2) with hC
  have hm16 : 16 ≤ m := by rw [hm]; nlinarith
  have hmR : (16:ℝ) ≤ m := by exact_mod_cast hm16
  have hm0 : (0:ℝ) < m := by linarith
  have haR : (1:ℝ) ≤ a := by exact_mod_cast ha
  have ht16 : 16 ≤ t := hm16.trans (by rw [ht]; exact Nat.le_self_pow (by omega) m)
  have htR : (16:ℝ) ≤ t := by exact_mod_cast ht16
  have hmeq : (m:ℝ) = 16 * (r + 1) * a := by rw [hm]; push_cast; ring
  set x : ℝ := 1 / (m:ℝ) ^ v with hx
  have hxt : x * t = m := by rw [hx, ht]; push_cast; rw [pow_succ]; field_simp
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 := by rw [hx, div_le_one (by positivity)]; exact one_le_pow₀ (by linarith)
  apply sparse_graph p r t (a * t) hp x hx0.le hx1
  rw [Fintype.card_fin]
  -- each of the two terms is below `1/2`
  have hcore : ((m:ℝ) ^ u) ^ t * Real.exp (-(a * t)) < 1 / 2 := by
    have e1 : ((m:ℝ) ^ u) ^ t * Real.exp (-(a * t)) = ((m:ℝ) ^ u * Real.exp (-a)) ^ t := by
      rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; ring
    have e2 : (m:ℝ) ^ u * Real.exp (-a) < 1 / 2 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]; linarith
    rw [e1]
    have e3 : (0:ℝ) ≤ (m:ℝ) ^ u * Real.exp (-a) := by positivity
    calc _ ≤ (m:ℝ) ^ u * Real.exp (-a) := pow_le_of_le_one e3 (by linarith) (by omega)
      _ < _ := e2
  have b1 : (2:ℝ) ^ ((r + 1) * (a * t)) * (1 - x / 2) ^ (t.choose 2) ≤ Real.exp (-(a * t)) := by
    have c1 : (2:ℝ) ^ ((r + 1) * (a * t)) ≤ Real.exp ((r + 1) * (a * t)) := by
      calc (2:ℝ) ^ ((r + 1) * (a * t)) ≤ (Real.exp 1) ^ ((r + 1) * (a * t)) := by
            gcongr; linarith [Real.add_one_le_exp (1:ℝ)]
        _ = _ := by rw [← Real.exp_natCast_mul]; push_cast; ring_nf
    have c2 : (1 - x / 2) ^ (t.choose 2) ≤ Real.exp (-(x / 2) * (t.choose 2)) := by
      calc (1 - x / 2) ^ (t.choose 2) ≤ (Real.exp (-(x / 2))) ^ (t.choose 2) := by
            gcongr
            · linarith
            · linarith [Real.add_one_le_exp (-(x / 2))]
        _ = _ := by rw [← Real.exp_natCast_mul]; ring_nf
    have c3 : (t:ℝ) ^ 2 / 4 ≤ t.choose 2 := by rw [Nat.cast_choose_two]; nlinarith
    have c4 : (m:ℝ) * t / 8 ≤ (x / 2) * (t.choose 2) := by
      calc (m:ℝ) * t / 8 = (x / 2) * ((t:ℝ) ^ 2 / 4) := by rw [← hxt]; ring
        _ ≤ _ := by gcongr
    calc _ ≤ Real.exp ((r + 1) * (a * t)) * Real.exp (-(x / 2) * (t.choose 2)) := by
          gcongr
          have : 0 ≤ 1 - x / 2 := by linarith
          positivity
      _ = Real.exp ((r + 1) * (a * t) - (x / 2) * (t.choose 2)) := by rw [← Real.exp_add]; ring_nf
      _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          have : (m:ℝ) * t / 8 = 2 * ((r + 1) * (a * t)) := by rw [hmeq]; ring
          have h3 : (0:ℝ) ≤ r * (a * t) := by positivity
          nlinarith
  have b2 : (((t ^ 2 * ((m ^ u) ^ (p - 2) * C)).choose (a * t) : ℕ) : ℝ) * x ^ ((r + 1) * (a * t))
      ≤ Real.exp (-(a * t)) := by
    set K : ℕ := t ^ 2 * ((m ^ u) ^ (p - 2) * C) with hK
    set s : ℕ := a * t with hs
    have hsR : (s:ℝ) = a * t := by rw [hs]; push_cast; ring
    have hs0 : (0:ℝ) < s := by rw [hsR]; positivity
    -- expected number of bad sets touching `T`
    have d1 : (K:ℝ) * x ^ (r + 1) ≤ C * t := by
      have e1 : (m:ℝ) ^ (u * (p - 2) + 1) * x ^ r ≤ 1 := by
        rw [hx, div_pow, one_pow, ← pow_mul, mul_one_div, div_le_one (by positivity)]
        exact pow_le_pow_right₀ (by linarith) huv
      calc (K:ℝ) * x ^ (r + 1) = C * t * (x * t) * ((m:ℝ) ^ (u * (p - 2)) * x ^ r) := by
            rw [hK]; push_cast; rw [← pow_mul, pow_succ]; ring
        _ = C * t * ((m:ℝ) ^ (u * (p - 2) + 1) * x ^ r) := by rw [hxt, pow_succ]; ring
        _ ≤ C * t * 1 := by gcongr
        _ = _ := by ring
    have d2 : Real.exp 2 * ((K:ℝ) * x ^ (r + 1)) ≤ s := by
      calc Real.exp 2 * ((K:ℝ) * x ^ (r + 1)) ≤ Real.exp 2 * (C * t) := by gcongr
        _ = Real.exp 2 * C * t := by ring
        _ ≤ a * t := by
            gcongr
            rw [hC]; push_cast; exact h1
        _ = s := hsR.symm
    have d3 : (K.choose s : ℝ) ≤ (K:ℝ) ^ s / s.factorial := Nat.choose_le_pow_div s K
    have d4 : (s:ℝ) ^ s / s.factorial ≤ Real.exp s := Real.pow_div_factorial_le_exp _ hs0.le s
    have d5 : (0:ℝ) < s.factorial := by exact_mod_cast s.factorial_pos
    have d6 : Real.exp (2 * s) * ((K:ℝ) * x ^ (r + 1)) ^ s ≤ (s:ℝ) ^ s := by
      have : Real.exp (2 * s) = (Real.exp 2) ^ s := by rw [← Real.exp_natCast_mul]; ring_nf
      rw [this, ← mul_pow]
      gcongr
    rw [← hsR]
    calc (K.choose s : ℝ) * x ^ ((r + 1) * s) ≤ (K:ℝ) ^ s / s.factorial * x ^ ((r + 1) * s) := by gcongr
      _ = Real.exp (-(2 * s)) * (Real.exp (2 * s) * ((K:ℝ) * x ^ (r + 1)) ^ s) / s.factorial := by
          have e0 : Real.exp (-(2 * (s:ℝ))) * Real.exp (2 * s) = 1 := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          rw [pow_mul, mul_pow]
          linear_combination (-((K:ℝ) ^ s * (x ^ (r + 1)) ^ s / s.factorial)) * e0
      _ ≤ Real.exp (-(2 * s)) * (s:ℝ) ^ s / s.factorial := by gcongr
      _ = Real.exp (-(2 * s)) * ((s:ℝ) ^ s / s.factorial) := by ring
      _ ≤ Real.exp (-(2 * s)) * Real.exp s := by gcongr
      _ = _ := by rw [← Real.exp_add]; ring_nf
  have hpos : (0:ℝ) ≤ ((m:ℝ) ^ u) ^ t := by positivity
  have b1' := mul_le_mul_of_nonneg_left b1 hpos
  have b2' := mul_le_mul_of_nonneg_left b2 hpos
  push_cast at b2' ⊢
  rw [mul_add]
  linarith

end E667

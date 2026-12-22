import Mathlib
open Finset

namespace E667
open scoped Classical

variable {V : Type*} [Fintype V]

/-- number of edges of `F` inside `W` -/
noncomputable def eC (F : SimpleGraph V) (W : Finset V) : ℕ := (W.sym2.filter (· ∈ F.edgeSet)).card

/-- `I` is independent in `F` -/
def Indep (F : SimpleGraph V) (I : Finset V) : Prop := ∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y

/-- degree inside `A` -/
noncomputable def dg (F : SimpleGraph V) (A : Finset V) (v : V) : ℕ := (A.filter (F.Adj v)).card

lemma mem_eC (F : SimpleGraph V) (W : Finset V) (x y : V) :
    s(x, y) ∈ W.sym2.filter (· ∈ F.edgeSet) ↔ (x ∈ W ∧ y ∈ W) ∧ F.Adj x y := by
  rw [mem_filter, mk_mem_sym2_iff, SimpleGraph.mem_edgeSet]

lemma eC_mono (F : SimpleGraph V) {W W' : Finset V} (h : W ⊆ W') : eC F W ≤ eC F W' :=
  card_le_card (filter_subset_filter _ (sym2_mono h))

lemma eC_mono_left {F F' : SimpleGraph V} (h : F ≤ F') (W : Finset V) : eC F W ≤ eC F' W := by
  apply card_le_card
  intro e he
  rw [mem_filter] at *
  exact ⟨he.1, SimpleGraph.edgeSet_mono h he.2⟩

/-- adding a vertex adds its edges -/
lemma eC_insert (F : SimpleGraph V) (W T : Finset V) (v : V) (hv : v ∉ W) (hT : T ⊆ W)
    (hadj : ∀ x ∈ T, F.Adj v x) : eC F W + T.card ≤ eC F (insert v W) := by
  unfold eC
  have hinj : (T.image (fun x => s(v, x))).card = T.card := by
    apply card_image_of_injOn
    intro x _ y _ h
    exact Sym2.congr_right.mp h
  rw [← hinj, ← card_union_of_disjoint]
  · apply card_le_card
    intro e he
    rcases mem_union.mp he with h | h
    · rw [mem_filter] at *
      exact ⟨sym2_mono (subset_insert _ _) h.1, h.2⟩
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp h
      rw [mem_eC]
      exact ⟨⟨mem_insert_self _ _, mem_insert_of_mem (hT hx)⟩, hadj x hx⟩
  · rw [disjoint_left]
    intro e he he'
    obtain ⟨x, _, rfl⟩ := mem_image.mp he'
    rw [mem_eC] at he
    exact hv he.1.1

/-- greedy independent set in a degenerate set -/
lemma greedy (F : SimpleGraph V) (d : ℕ) : ∀ (A : Finset V),
    (∀ U ⊆ A, U.Nonempty → ∃ v ∈ U, dg F U v < d) → ∃ I ⊆ A, Indep F I ∧ A.card ≤ d * I.card := by
  intro A
  induction A using Finset.strongInduction with
  | _ A ih =>
  intro h
  rcases A.eq_empty_or_nonempty with rfl | hA
  · exact ⟨∅, by simp, by simp [Indep], by simp⟩
  obtain ⟨v, hv, hd⟩ := h A Subset.rfl hA
  set B := A.filter (fun x => x ≠ v ∧ ¬ F.Adj v x) with hB
  have hBA : B ⊂ A := by
    refine ⟨filter_subset _ _, fun hs => ?_⟩
    have := (mem_filter.mp (hs hv)).2.1
    exact this rfl
  obtain ⟨I, hI, hind, hc⟩ := ih B hBA (fun U hU => h U (hU.trans hBA.1))
  have hvI : v ∉ I := fun hh => (mem_filter.mp (hI hh)).2.1 rfl
  refine ⟨insert v I, ?_, ?_, ?_⟩
  · exact insert_subset hv (hI.trans hBA.1)
  · intro x hx y hy hh
    rcases mem_insert.mp hx with hx1 | hx1 <;> rcases mem_insert.mp hy with hy1 | hy1
    · rw [hx1, hy1] at hh; exact F.loopless.irrefl _ hh
    · rw [hx1] at hh; exact (mem_filter.mp (hI hy1)).2.2 hh
    · rw [hy1] at hh; exact (mem_filter.mp (hI hx1)).2.2 hh.symm
    · exact hind x hx1 y hy1 hh
  · rw [card_insert_of_notMem hvI]
    have h1 : A.card ≤ B.card + (dg F A v + 1) := by
      have : A ⊆ B ∪ insert v (A.filter (F.Adj v)) := by
        intro x hx
        by_cases h1 : x = v
        · exact mem_union_right _ (h1 ▸ mem_insert_self _ _)
        by_cases h2 : F.Adj v x
        · exact mem_union_right _ (mem_insert_of_mem (mem_filter.mpr ⟨hx, h2⟩))
        · exact mem_union_left _ (mem_filter.mpr ⟨hx, h1, h2⟩)
      calc _ ≤ _ := card_le_card this
        _ ≤ _ := card_union_le _ _
        _ ≤ _ := by gcongr; exact card_insert_le _ _
    nlinarith

lemma greedy_deg (F : SimpleGraph V) (D : ℕ) (A : Finset V) (h : ∀ v ∈ A, dg F A v ≤ D) :
    ∃ I ⊆ A, Indep F I ∧ A.card ≤ (D + 1) * I.card := by
  apply greedy
  intro U hU ⟨v, hv⟩
  refine ⟨v, hv, Nat.lt_succ_of_le (le_trans ?_ (h v (hU hv)))⟩
  exact card_le_card (filter_subset_filter _ hU)

/-- **(K3), finite form.** -/
theorem K3 (s q : ℕ) (hs : 2 ≤ s) (hq : (s - 1).choose 2 + 1 ≤ q) (j : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {V : Type*} [Fintype V] (F : SimpleGraph V) (A : Finset V) (a : ℕ),
      (∀ W ⊆ A, W.card = s + j → eC F W + q ≤ (s + j).choose 2) →
      (∀ I ⊆ A, Indep F I → I.card ≤ a) → A.card ≤ C * a ^ (j + 1) := by
  induction j with
  | zero =>
    refine ⟨s - 1, by omega, ?_⟩
    intro V _ F A a hW hI
    have hdeg : ∀ v ∈ A, dg F A v ≤ s - 2 := by
      intro v hv
      by_contra hc
      obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq (show s - 1 ≤ (A.filter (F.Adj v)).card by
        unfold dg at hc; omega)
      have hvT : v ∉ T := fun h => F.loopless.irrefl _ (mem_filter.mp (hT h)).2
      have h1 := eC_insert F T T v hvT Subset.rfl (fun x hx => (mem_filter.mp (hT hx)).2)
      have h2 := hW (insert v T) (insert_subset hv (hT.trans (filter_subset _ _)))
        (by rw [card_insert_of_notMem hvT]; omega)
      have h3 : (s + 0).choose 2 = (s - 1).choose 2 + (s - 1) := by
        obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
        simp only [Nat.add_zero, Nat.add_sub_cancel]
        have := Nat.choose_succ_succ' t 1
        rw [Nat.choose_one_right] at this
        change (t + 1).choose 2 = t + t.choose 2 at this
        omega
      omega
    obtain ⟨I, hIA, hind, hc⟩ := greedy_deg F _ A hdeg
    calc A.card ≤ (s - 2 + 1) * I.card := hc
      _ ≤ (s - 1) * a ^ (0 + 1) := by
        rw [pow_one]; exact Nat.mul_le_mul (by omega) (hI I hIA hind)
  | succ j ih =>
    obtain ⟨C, hC, ih⟩ := ih
    refine ⟨C + 1, by omega, ?_⟩
    intro V _ F A a hW hI
    have hdeg : ∀ v ∈ A, dg F A v ≤ C * a ^ (j + 1) := by
      intro v hv
      apply ih F (A.filter (F.Adj v)) a
      · intro W hWs hWc
        have hvW : v ∉ W := fun h => F.loopless.irrefl _ (mem_filter.mp (hWs h)).2
        have h1 := eC_insert F W W v hvW Subset.rfl (fun x hx => (mem_filter.mp (hWs hx)).2)
        have h2 := hW (insert v W) (insert_subset hv (hWs.trans (filter_subset _ _)))
          (by rw [card_insert_of_notMem hvW]; omega)
        have h3 : (s + (j + 1)).choose 2 = (s + j).choose 2 + (s + j) := by
          have := Nat.choose_succ_succ' (s + j) 1
          rw [Nat.choose_one_right] at this
          change (s + j + 1).choose 2 = (s + j) + (s + j).choose 2 at this
          rw [← add_assoc]; omega
        omega
      · intro I hIs hind
        exact hI I (hIs.trans (filter_subset _ _)) hind
    obtain ⟨I, hIA, hind, hc⟩ := greedy_deg F _ A hdeg
    have h1 := hI I hIA hind
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · have : I.card = 0 := by omega
      rw [this] at hc; omega
    have h2 : 1 ≤ a ^ (j + 1) := Nat.one_le_pow _ _ ha
    calc A.card ≤ (C * a ^ (j + 1) + 1) * I.card := hc
      _ ≤ (C * a ^ (j + 1) + a ^ (j + 1)) * a := Nat.mul_le_mul (by omega) h1
      _ = (C + 1) * a ^ (j + 1 + 1) := by ring

/-! ### Spheres in graphs without short cycles -/

section sphere
variable (F : SimpleGraph V) (v : V)

lemma exists_par (u : V) (h : F.Reachable v u) (hu : u ≠ v) :
    ∃ w, F.Adj u w ∧ F.Reachable v w ∧ F.dist v w + 1 = F.dist v u := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
  have hnil : ¬ p.Nil := fun hn => hu hn.eq.symm
  refine ⟨p.penultimate, (p.adj_penultimate hnil).symm, ⟨p.dropLast⟩, ?_⟩
  have h1 : F.dist v p.penultimate ≤ p.dropLast.length := SimpleGraph.dist_le _
  have h2 : p.dropLast.length + 1 = p.length := p.length_dropLast_add_one hnil
  have h3 : F.dist v u ≤ F.dist v p.penultimate + 1 := by
    obtain ⟨r, hr⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist (show F.Reachable v p.penultimate from ⟨p.dropLast⟩)
    have := SimpleGraph.dist_le (r.concat (p.adj_penultimate hnil))
    rw [SimpleGraph.Walk.length_concat, hr] at this
    exact this
  omega

noncomputable def par (u : V) : V :=
  if h : F.Reachable v u ∧ u ≠ v then (exists_par F v u h.1 h.2).choose else v

lemma par_spec (u : V) (h : F.Reachable v u) (hu : u ≠ v) :
    F.Adj u (par F v u) ∧ F.Reachable v (par F v u) ∧ F.dist v (par F v u) + 1 = F.dist v u := by
  unfold par
  rw [dite_cond_eq_true (by simp [h, hu])]
  exact (exists_par F v u h hu).choose_spec

/-- ancestors -/
noncomputable def anc (u : V) : Finset V := (range (F.dist v u + 1)).image (fun j => (par F v)^[j] u)

lemma iter_spec (u : V) (h : F.Reachable v u) (j : ℕ) (hj : j ≤ F.dist v u) :
    F.Reachable v ((par F v)^[j] u) ∧ F.dist v ((par F v)^[j] u) + j = F.dist v u := by
  induction j with
  | zero => exact ⟨h, rfl⟩
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hne : (par F v)^[j] u ≠ v := by
      intro hh; rw [hh, SimpleGraph.dist_self] at h2; omega
    have := par_spec F v _ h1 hne
    rw [Function.iterate_succ_apply']
    exact ⟨this.2.1, by omega⟩

lemma card_anc (u : V) : (anc F v u).card ≤ F.dist v u + 1 := by
  unfold anc; exact card_image_le.trans (by simp)

lemma self_mem_anc (u : V) : u ∈ anc F v u := mem_image.mpr ⟨0, by simp, rfl⟩

lemma root_mem_anc (u : V) (h : F.Reachable v u) : v ∈ anc F v u := by
  refine mem_image.mpr ⟨F.dist v u, by simp, ?_⟩
  obtain ⟨h1, h2⟩ := iter_spec F v u h _ le_rfl
  have : F.dist v ((par F v)^[F.dist v u] u) = 0 := by omega
  exact ((h1.dist_eq_zero_iff).mp this).symm

lemma anc_closed (u x : V) (h : F.Reachable v u) (hx : x ∈ anc F v u) :
    F.Reachable v x ∧ (x ≠ v → par F v x ∈ anc F v u) := by
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
  have hj' : j ≤ F.dist v u := by have := mem_range.mp hj; omega
  obtain ⟨h1, h2⟩ := iter_spec F v u h j hj'
  refine ⟨h1, fun hne => mem_image.mpr ⟨j + 1, ?_, Function.iterate_succ_apply' _ _ _⟩⟩
  have : F.dist v ((par F v)^[j] u) ≠ 0 := fun h0 => hne ((h1.dist_eq_zero_iff).mp h0).symm
  rw [mem_range]; omega

/-- two ancestor lines together with one more edge contain a cycle -/
lemma extra_edge (x y : V) (hx : F.Reachable v x) (hy : F.Reachable v y) (hadj : F.Adj x y)
    (h1 : x ≠ v → y ≠ par F v x) (h2 : y ≠ v → x ≠ par F v y) :
    (anc F v x ∪ anc F v y).card ≤ eC F (anc F v x ∪ anc F v y) := by
  set W := anc F v x ∪ anc F v y with hW
  have hcl : ∀ u ∈ W, F.Reachable v u ∧ (u ≠ v → par F v u ∈ W) := by
    intro u hu
    rcases mem_union.mp hu with h | h
    · exact ⟨(anc_closed F v x u hx h).1, fun hn => mem_union_left _ ((anc_closed F v x u hx h).2 hn)⟩
    · exact ⟨(anc_closed F v y u hy h).1, fun hn => mem_union_right _ ((anc_closed F v y u hy h).2 hn)⟩
  apply card_le_card_of_injOn (fun u => if u = v then s(x, y) else s(u, par F v u))
  · intro u hu
    simp only
    split_ifs with hv
    · exact (mem_eC F W x y).mpr
        ⟨⟨mem_union_left _ (self_mem_anc F v x), mem_union_right _ (self_mem_anc F v y)⟩, hadj⟩
    · obtain ⟨a, b⟩ := hcl u hu
      exact (mem_eC F W _ _).mpr ⟨⟨hu, b hv⟩, (par_spec F v u a hv).1⟩
  · intro u hu u' hu' h
    simp only at h
    split_ifs at h with c c' c'
    · rw [c, c']
    · exfalso
      rcases Sym2.eq_iff.mp h with ⟨a, b⟩ | ⟨a, b⟩
      · subst a; exact h1 c' b
      · subst b; exact h2 c' a
    · exfalso
      rcases Sym2.eq_iff.mp h with ⟨a, b⟩ | ⟨a, b⟩
      · subst a; exact h1 c b.symm
      · subst a; exact h2 c b.symm
    · rcases Sym2.eq_iff.mp h with ⟨a, _⟩ | ⟨a, b⟩
      · exact a
      · have e1 := (par_spec F v u (hcl u hu).1 c).2.2
        have e2 := (par_spec F v u' (hcl u' hu').1 c').2.2
        rw [b] at e1; rw [← a] at e2; omega

/-- sphere -/
noncomputable def Sph (i : ℕ) : Finset V := univ.filter (fun u => F.Reachable v u ∧ F.dist v u = i)

lemma mem_Sph (i : ℕ) (u : V) : u ∈ Sph F v i ↔ F.Reachable v u ∧ F.dist v u = i := by simp [Sph]

lemma dist_adj_le (x y : V) (hx : F.Reachable v x) (h : F.Adj x y) :
    F.Reachable v y ∧ F.dist v y ≤ F.dist v x + 1 := by
  obtain ⟨r, hr⟩ := hx.exists_walk_length_eq_dist
  have := SimpleGraph.dist_le (r.concat h)
  rw [SimpleGraph.Walk.length_concat, hr] at this
  exact ⟨⟨r.concat h⟩, this⟩

lemma card_two (x y : V) (hx : F.Reachable v x) (hy : F.Reachable v y) :
    (anc F v x ∪ anc F v y).card ≤ F.dist v x + F.dist v y + 1 := by
  have h1 := card_union_add_card_inter (anc F v x) (anc F v y)
  have h2 : 1 ≤ (anc F v x ∩ anc F v y).card :=
    card_pos.mpr ⟨v, mem_inter.mpr ⟨root_mem_anc F v x hx, root_mem_anc F v y hy⟩⟩
  have h3 := card_anc F v x
  have h4 := card_anc F v y
  omega

/-- **Sphere lemma** -/
theorem sphere (k δ : ℕ) (hL : ∀ W : Finset V, 0 < W.card → W.card ≤ 2 * k + 1 → eC F W < W.card)
    (hdeg : ∀ x, F.Reachable v x → δ ≤ dg F univ x) :
    (∀ i ≤ k, Indep F (Sph F v i)) ∧ ∀ i ≤ k, (δ - 1) ^ i ≤ (Sph F v i).card := by
  have key : ∀ x y, F.Reachable v x → F.Reachable v y → F.Adj x y →
      F.dist v x + F.dist v y ≤ 2 * k → (x ≠ v ∧ y = par F v x) ∨ (y ≠ v ∧ x = par F v y) := by
    intro x y hx hy hadj hd
    by_contra hc
    push Not at hc
    have h1 := extra_edge F v x y hx hy hadj hc.1 hc.2
    have h2 := hL (anc F v x ∪ anc F v y)
      (card_pos.mpr ⟨x, mem_union_left _ (self_mem_anc F v x)⟩)
      ((card_two F v x y hx hy).trans (by omega))
    omega
  constructor
  · intro i hi x hx y hy hadj
    rw [mem_Sph] at hx hy
    rcases key x y hx.1 hy.1 hadj (by omega) with ⟨a, b⟩ | ⟨a, b⟩
    · have := (par_spec F v x hx.1 a).2.2; rw [← b] at this; omega
    · have := (par_spec F v y hy.1 a).2.2; rw [← b] at this; omega
  · intro i
    induction i with
    | zero =>
      intro _
      rw [pow_zero]
      exact card_pos.mpr ⟨v, (mem_Sph F v 0 v).mpr ⟨SimpleGraph.Reachable.refl _, SimpleGraph.dist_self⟩⟩
    | succ i ih =>
      intro hi
      have ih := ih (by omega)
      set ch : V → Finset V := fun x => (univ.filter (F.Adj x)).filter (fun y => F.dist v y = i + 1) with hch
      have h1 : ∀ x ∈ Sph F v i, δ - 1 ≤ (ch x).card := by
        intro x hx
        rw [mem_Sph] at hx
        have h2 : univ.filter (F.Adj x) ⊆ insert (par F v x) (ch x) := by
          intro y hy
          have hadj := (mem_filter.mp hy).2
          obtain ⟨r1, r2⟩ := dist_adj_le F v x y hx.1 hadj
          by_cases h3 : F.dist v y = i + 1
          · exact mem_insert_of_mem (mem_filter.mpr ⟨hy, h3⟩)
          · rcases key x y hx.1 r1 hadj (by omega) with ⟨_, b⟩ | ⟨a, b⟩
            · rw [b]; exact mem_insert_self _ _
            · have := (par_spec F v y r1 a).2.2; rw [← b] at this; omega
        have h4 := (card_le_card h2).trans (card_insert_le _ _)
        have h5 := hdeg x hx.1
        unfold dg at h5; omega
      have h2 : ((Sph F v i : Finset V) : Set V).PairwiseDisjoint ch := by
        intro x hx x' hx' hne
        rw [Function.onFun, disjoint_left]
        intro y hy hy'
        have hx := (mem_Sph F v i x).mp hx
        have hx' := (mem_Sph F v i x').mp hx'
        obtain ⟨a1, a2⟩ := mem_filter.mp hy
        obtain ⟨b1, _⟩ := mem_filter.mp hy'
        have a1 := (mem_filter.mp a1).2
        have b1 := (mem_filter.mp b1).2
        have ry := (dist_adj_le F v x y hx.1 a1).1
        have p1 : x = par F v y := by
          rcases key x y hx.1 ry a1 (by omega) with ⟨a, b⟩ | ⟨_, b⟩
          · have := (par_spec F v x hx.1 a).2.2; rw [← b] at this; omega
          · exact b
        have p2 : x' = par F v y := by
          rcases key x' y hx'.1 ry b1 (by omega) with ⟨a, b⟩ | ⟨_, b⟩
          · have := (par_spec F v x' hx'.1 a).2.2; rw [← b] at this; omega
          · exact b
        exact hne (p1.trans p2.symm)
      have h3 : (Sph F v i).biUnion ch ⊆ Sph F v (i + 1) := by
        intro y hy
        obtain ⟨x, hx, hy⟩ := mem_biUnion.mp hy
        rw [mem_Sph] at hx ⊢
        obtain ⟨a1, a2⟩ := mem_filter.mp hy
        exact ⟨(dist_adj_le F v x y hx.1 (mem_filter.mp a1).2).1, a2⟩
      calc (δ - 1) ^ (i + 1) = (δ - 1) ^ i * (δ - 1) := pow_succ _ _
        _ ≤ (Sph F v i).card * (δ - 1) := by gcongr
        _ = ∑ x ∈ Sph F v i, (δ - 1) := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ x ∈ Sph F v i, (ch x).card := sum_le_sum h1
        _ = ((Sph F v i).biUnion ch).card := (card_biUnion h2).symm
        _ ≤ _ := card_le_card h3

end sphere

lemma dg_le (F F' : SimpleGraph V) (A B : Finset V) (x : V)
    (h : ∀ y ∈ A, F.Adj x y → y ∈ B ∧ F'.Adj x y) : dg F A x ≤ dg F' B x := by
  apply card_le_card
  intro y hy
  obtain ⟨a, b⟩ := mem_filter.mp hy
  exact mem_filter.mpr (h y a b)

lemma exists_new (F : SimpleGraph V) (W : Finset V) (x : V) (hx : x ∈ W) (h : W.card ≤ dg F univ x) :
    ∃ z, F.Adj x z ∧ z ∉ W := by
  by_contra hc
  push Not at hc
  have h1 : univ.filter (F.Adj x) ⊆ W.erase x := by
    intro z hz
    have := (mem_filter.mp hz).2
    exact mem_erase.mpr ⟨fun e => F.loopless.irrefl _ (e ▸ this), hc z this⟩
  have h2 := card_le_card h1
  rw [card_erase_of_mem hx] at h2
  have h3 := card_pos.mpr ⟨x, hx⟩
  unfold dg at h; omega

lemma exists_edge (F : SimpleGraph V) (W : Finset V) (h : 0 < eC F W) :
    ∃ x y, (x ∈ W ∧ y ∈ W) ∧ F.Adj x y := by
  obtain ⟨e, he⟩ := card_pos.mp h
  induction e using Sym2.ind with
  | _ x y => exact ⟨x, y, (mem_eC F W x y).mp he⟩

/-- **Theorem 1, finite core.** -/
theorem core1 (F : SimpleGraph V) (k a δ : ℕ) (hδ : 2 * k + 1 ≤ δ)
    (hW : ∀ W : Finset V, W.card = 2 * k + 1 → eC F W ≤ 2 * k)
    (hI : ∀ I : Finset V, Indep F I → I.card ≤ a) (hn : a * δ < Fintype.card V) : (δ - 1) ^ k ≤ a := by
  -- a subset with large minimum degree
  obtain ⟨U, ⟨v, hv⟩, hU⟩ : ∃ U : Finset V, U.Nonempty ∧ ∀ x ∈ U, δ ≤ dg F U x := by
    by_contra hc
    push Not at hc
    obtain ⟨I, _, hind, hcard⟩ := greedy F δ univ (fun U _ hU => hc U hU)
    have := hI I hind
    rw [card_univ] at hcard
    nlinarith
  let F' : SimpleGraph V :=
    { Adj := fun x y => F.Adj x y ∧ x ∈ U ∧ y ∈ U
      symm := ⟨fun x y h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun x h => F.loopless.irrefl _ h.1⟩ }
  have hle : F' ≤ F := fun x y h => h.1
  have hreach : ∀ x, F'.Reachable v x → x ∈ U := by
    intro x ⟨p⟩
    by_cases hx : x = v
    · exact hx ▸ hv
    · have hnil : ¬ p.Nil := fun hn => hx hn.eq.symm
      exact (p.adj_penultimate hnil).2.2
  have hdeg : ∀ x ∈ U, δ ≤ dg F' univ x := by
    intro x hx
    refine (hU x hx).trans (dg_le _ _ _ _ _ ?_)
    intro y a b
    exact ⟨mem_univ _, b, hx, a⟩
  -- small sets span few edges
  have ext : ∀ m (W : Finset V), W.card + m = 2 * k + 1 → W.card ≤ eC F' W → 0 < W.card → False := by
    intro m
    induction m with
    | zero =>
      intro W h1 h2 _
      have := hW W (by omega)
      have := eC_mono_left hle W
      omega
    | succ m ih =>
      intro W h1 h2 h3
      obtain ⟨x, y, he⟩ := exists_edge F' W (by omega)
      have hxU : x ∈ U := he.2.2.1
      have h4 := hdeg x hxU
      obtain ⟨z, hz', hzW⟩ := exists_new F' W x he.1.1 (by omega)
      have h5 := eC_insert F' W {x} z hzW (singleton_subset_iff.mpr he.1.1)
        (fun t ht => by rw [mem_singleton.mp ht]; exact hz'.symm)
      rw [card_singleton] at h5
      have h6 := card_insert_of_notMem hzW
      exact ih (insert z W) (by omega) (by omega) (by omega)
  obtain ⟨h1, h2⟩ := sphere F' v k δ
    (fun W h0 h1 => by
      by_contra hc
      exact ext (2 * k + 1 - W.card) W (by omega) (by omega) h0)
    (fun x hx => hdeg x (hreach x hx))
  refine (h2 k le_rfl).trans (hI _ ?_)
  intro x hx y hy hadj
  have hx' := hreach x ((mem_Sph F' v k x).mp hx).1
  have hy' := hreach y ((mem_Sph F' v k y).mp hy).1
  exact h1 k le_rfl x hx y hy ⟨hadj, hx', hy'⟩

end E667

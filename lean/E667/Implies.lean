import E667.Rec
open Finset Filter

/-! # A positive answer for one `p ∈ {4,…,14}` implies hypothesis (H)

(H): graphs without triangles and without 4-cycles have independent sets of size `n^(1/2+ε)`. -/

namespace E667
open scoped Classical
open SimpleGraph (cycleGraph cycleGraph_adj')

/-- **Hypothesis (H).** -/
def StatementH : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n),
    G.CliqueFree 3 → (cycleGraph 4).Free G →
      ∃ I : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) ∧ (n : ℝ) ^ ((1 : ℝ) / 2 + ε) ≤ #I

/-! ### Graphs without `C₃` and `C₄`: extremal numbers -/

/-- no triangle and no 4-cycle -/
structure Gd {V : Type*} (G : SimpleGraph V) : Prop where
  tri : ∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z → False
  sq : ∀ u v x y, u ≠ v → G.Adj u x → G.Adj v x → G.Adj u y → G.Adj v y → x = y

lemma gd_of_free {V : Type*} {G : SimpleGraph V} (h3 : G.CliqueFree 3) (h4 : (cycleGraph 4).Free G) : Gd G := by
  refine ⟨fun x y z hxy hyz hxz => ?_, fun u v x y huv hux hvx huy hvy => ?_⟩
  · exact h3 {x, y, z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy, hxz, hyz⟩)
  · by_contra hxy
    apply h4
    let φ : Fin 4 → V := ![u, x, v, y]
    have hom : ∀ i j : Fin 4, (cycleGraph 4).Adj i j → G.Adj (φ i) (φ j) := by
      intro i j h
      rw [cycleGraph_adj'] at h
      fin_cases i <;> fin_cases j <;> first
        | (exfalso; revert h; decide)
        | (simp only [φ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.head_cons, Matrix.cons_val]
           first
            | exact hux | exact hux.symm | exact hvx | exact hvx.symm
            | exact huy | exact huy.symm | exact hvy | exact hvy.symm)
    have hne1 : u ≠ x := G.ne_of_adj hux
    have hne2 : u ≠ y := G.ne_of_adj huy
    have hne3 : v ≠ x := G.ne_of_adj hvx
    have hne4 : v ≠ y := G.ne_of_adj hvy
    have inj : Function.Injective φ := by
      intro i j h
      fin_cases i <;> fin_cases j <;>
        simp_all [φ]
    exact ⟨⟨⟨φ, @hom⟩, inj⟩⟩

section count
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- number of neighbours of `v` in `S` -/
noncomputable def nb (S : Finset V) (v : V) : ℕ := #(S.filter (G.Adj v))

lemma sum_nb : ∑ v, nb G univ v = 2 * #G.edgeFinset := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  refine sum_congr rfl fun v _ => ?_
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]; rfl

variable {G}

/-- pairs of vertices have at most one common neighbour, adjacent pairs have none -/
lemma pair_le (h : Gd G) (B : Finset V) (x y : V) :
    #((B.filter (G.Adj x)).filter (fun u => G.Adj u y)) + (if G.Adj x y then 1 else 0) + (if x = y then 1 else 0)
      ≤ (if x = y then nb G B x else 0) + 1 := by
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_right (G.loopless.irrefl _), ite_eq_left rfl, ite_eq_left rfl]
    have : #((B.filter (G.Adj x)).filter (fun u => G.Adj u x)) ≤ nb G B x := card_le_card (filter_subset _ _)
    omega
  · rw [ite_eq_right hxy, ite_eq_right hxy]
    by_cases ha : G.Adj x y
    · have : (B.filter (G.Adj x)).filter (fun u => G.Adj u y) = ∅ := by
        rw [filter_eq_empty_iff]
        intro u hu huy
        exact h.tri x u y (mem_filter.mp hu).2 huy ha
      rw [this, ite_eq_left ha]; simp
    · rw [ite_eq_right ha]
      have : #((B.filter (G.Adj x)).filter (fun u => G.Adj u y)) ≤ 1 := by
        rw [card_le_one]
        intro a ha b hb
        obtain ⟨a1, a2⟩ := mem_filter.mp ha
        obtain ⟨b1, b2⟩ := mem_filter.mp hb
        exact h.sq x y a b hxy (mem_filter.mp a1).2 a2.symm (mem_filter.mp b1).2 b2.symm
      omega

lemma sum_pair (A B : Finset V) (x : V) :
    ∑ u ∈ B.filter (G.Adj x), nb G A u = ∑ y ∈ A, #((B.filter (G.Adj x)).filter (fun u => G.Adj u y)) :=
  sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj

lemma L1 (h : Gd G) (A B : Finset V) (x : V) (hx : x ∈ A) :
    ∑ u ∈ B.filter (G.Adj x), nb G A u + nb G A x + 1 ≤ nb G B x + #A := by
  have h1 := sum_le_sum fun y (_ : y ∈ A) => pair_le h B x y
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_ite_eq, sum_ite_eq, ite_eq_left hx, ite_eq_left hx, ← card_filter,
    ← sum_pair, sum_const, smul_eq_mul, mul_one] at h1
  exact h1

/-- the degrees of the neighbours of `x` add up to at most `n - 1` -/
lemma nbsum (h : Gd G) (x : V) : ∑ u ∈ univ.filter (G.Adj x), nb G univ u + 1 ≤ Fintype.card V := by
  have := L1 h univ univ x (mem_univ _)
  rw [card_univ] at this; omega

/-- in the case of equality every other vertex is at distance at most two -/
lemma saturated (h : Gd G) (x : V) (he : Fintype.card V ≤ ∑ u ∈ univ.filter (G.Adj x), nb G univ u + 1) (y : V)
    (hy : x ≠ y) : G.Adj x y ∨ ∃ u, G.Adj x u ∧ G.Adj u y := by
  by_contra hc
  push Not at hc
  have h1 := sum_lt_sum (fun y (_ : y ∈ univ) => pair_le h univ x y) ⟨y, mem_univ y, by
    have : (univ.filter (G.Adj x)).filter (fun u => G.Adj u y) = ∅ := by
      rw [filter_eq_empty_iff]
      intro u hu
      exact hc.2 u (mem_filter.mp hu).2
    rw [this, ite_eq_right hc.1, ite_eq_right hy, ite_eq_right hy]; simp⟩
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_ite_eq, sum_ite_eq, ite_eq_left (mem_univ _), ite_eq_left (mem_univ _),
    ← card_filter, ← sum_pair, sum_const, smul_eq_mul, mul_one, card_univ] at h1
  change _ + nb G univ x + 1 < _ at h1
  omega

/-- double counting of paths `x - u - y` with `u ∈ B`, `x, y ∈ A` -/
lemma sum_sq (A B : Finset V) :
    ∑ x ∈ A, ∑ u ∈ B.filter (G.Adj x), nb G A u = ∑ u ∈ B, nb G A u ^ 2 := by
  rw [sum_comm' (t' := B) (s' := fun u => A.filter (G.Adj u))]
  · refine sum_congr rfl fun u _ => ?_
    rw [sum_const, smul_eq_mul, sq]; rfl
  · intro x u
    simp only [mem_filter, G.adj_comm x u]; tauto

lemma sum_swap (A B : Finset V) : ∑ x ∈ A, nb G B x = ∑ u ∈ B, nb G A u := by
  have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := A) (t := B) G.Adj
  refine this.trans (sum_congr rfl fun u _ => ?_)
  unfold nb bipartiteBelow
  congr 1
  ext x
  simp only [mem_filter, G.adj_comm x u]

lemma L2 (h : Gd G) (A B : Finset V) :
    ∑ u ∈ B, nb G A u ^ 2 + ∑ x ∈ A, nb G A x + #A ≤ ∑ u ∈ B, nb G A u + #A ^ 2 := by
  have := sum_le_sum fun x hx => L1 h A B x hx
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_sq, sum_swap A B, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at this
  nlinarith

/-- `4 e² ≤ n² (n-1)` -/
lemma edge_bound (h : Gd G) : (2 * #G.edgeFinset) ^ 2 + Fintype.card V ^ 2 ≤ Fintype.card V ^ 3 := by
  have h1 := L2 h univ univ
  have h2 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := nb G univ)
  rw [sum_nb] at h1 h2
  rw [card_univ] at h1 h2
  nlinarith

end count

/-- every graph without `C₃`, `C₄` on `n` vertices has at most `m` edges -/
def Ex (n m : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Gd G → Fintype.card V = n → #G.edgeFinset ≤ m

lemma ex_moore (n m : ℕ) (h : n ^ 3 < (2 * (m + 1)) ^ 2 + n ^ 2) : Ex n m := by
  intro V _ G hG hV
  by_contra hc
  have h1 := edge_bound hG
  rw [hV] at h1
  have : (2 * (m + 1)) ^ 2 ≤ (2 * #G.edgeFinset) ^ 2 := by gcongr; omega
  omega

lemma gd_induce {V : Type*} {G : SimpleGraph V} (h : Gd G) (s : Set V) : Gd (G.induce s) :=
  ⟨fun _ _ _ a b c => h.tri _ _ _ a b c,
    fun u v x y a b c d e => Subtype.ext (h.sq u v x y (fun hh => a (Subtype.ext hh)) b c d e)⟩

lemma edges_del {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) :
    #G.edgeFinset ≤ #(G.induce ({v}ᶜ : Set V)).edgeFinset + nb G univ v := by
  have h1 := G.card_edgeFinset_induce_compl_singleton v
  have h2 := G.card_edgeFinset_deleteIncidenceSet v
  have h3 : nb G univ v = G.degree v := by
    rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]; rfl
  have h4 : #(G.induce ({v}ᶜ : Set V)).edgeFinset = #G.edgeFinset - G.degree v := by
    rw [← h2]; convert h1
  omega

lemma card_del {V : Type} [Fintype V] (v : V) (n : ℕ) (h : Fintype.card V = n + 1) :
    Fintype.card ↥({v}ᶜ : Set V) = n := by
  rw [Fintype.card_compl_set]; simp [h]

lemma del_bound {n m : ℕ} (hE : Ex n m) {V : Type} [Fintype V] {G : SimpleGraph V} (h : Gd G)
    (hV : Fintype.card V = n + 1) (v : V) : #G.edgeFinset ≤ m + nb G univ v :=
  (edges_del G v).trans (Nat.add_le_add_right (hE _ _ (gd_induce h _) (card_del v n hV)) _)

lemma ex10 : Ex 10 15 := ex_moore 10 15 (by norm_num)

lemma exists_big {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) (h : Fintype.card V * k < 2 * #G.edgeFinset) :
    ∃ v, k + 1 ≤ nb G univ v := by
  by_contra hc
  push Not at hc
  have := sum_le_card_nsmul univ (nb G univ) k (fun v _ => by have := hc v; omega)
  rw [sum_nb, card_univ, smul_eq_mul] at this
  omega

/-- minimum degree 3 and a vertex of degree `d` force `n ≥ 3 d + 1` -/
lemma big_nb {V : Type} [Fintype V] {G : SimpleGraph V} (h : Gd G) (h3 : ∀ v, 3 ≤ nb G univ v) (v : V) :
    nb G univ v * 3 + 1 ≤ Fintype.card V := by
  have h1 := nbsum h v
  have h2 : nb G univ v * 3 ≤ ∑ u ∈ univ.filter (G.Adj v), nb G univ u := by
    have := card_nsmul_le_sum (univ.filter (G.Adj v)) (nb G univ) 3 (fun u _ => h3 u)
    rwa [smul_eq_mul] at this
  omega

/-- with 10 vertices and 15 edges every vertex is saturated -/
lemma sat10 {V : Type} [Fintype V] {G : SimpleGraph V} (h : Gd G) (hV : Fintype.card V = 10)
    (he : 15 ≤ #G.edgeFinset) (x : V) : Fintype.card V ≤ ∑ u ∈ univ.filter (G.Adj x), nb G univ u + 1 := by
  by_contra hlt
  have a1 := sum_lt_sum (fun z (_ : z ∈ univ) => nbsum h z) ⟨x, mem_univ _, by omega⟩
  rw [sum_add_distrib, sum_sq, sum_const, sum_const, card_univ, hV] at a1
  have a2 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := nb G univ)
  rw [sum_nb, card_univ, hV] at a2
  have a4 := Nat.pow_le_pow_left (show 30 ≤ 2 * #G.edgeFinset by omega) 2
  simp only [smul_eq_mul] at a1
  omega

lemma ex11 : Ex 11 16 := by
  intro V _ G hG hV
  by_contra hc
  by_cases h3 : ∀ v, 3 ≤ nb G univ v
  · obtain ⟨v, hv⟩ := exists_big G 3 (by rw [hV]; omega)
    have := big_nb hG h3 v
    omega
  push Not at h3
  obtain ⟨v, hv⟩ := h3
  have h1 := del_bound ex10 hG hV v
  have h2 : nb G univ v = 2 := by omega
  obtain ⟨x, y, hxy, hN⟩ := card_eq_two.mp h2
  have hx : G.Adj v x := (mem_filter.mp (hN ▸ mem_insert_self x {y})).2
  have hy : G.Adj v y := (mem_filter.mp (hN ▸ mem_insert_of_mem (mem_singleton_self y))).2
  -- the rest is extremal on 10 vertices
  have h4 := edges_del G v
  have hc' := card_del v 10 hV
  have hg := gd_induce hG ({v}ᶜ : Set V)
  let x' : ↥({v}ᶜ : Set V) := ⟨x, by simpa using hx.ne'⟩
  let y' : ↥({v}ᶜ : Set V) := ⟨y, by simpa using hy.ne'⟩
  have h5 : 15 ≤ #(G.induce ({v}ᶜ : Set V)).edgeFinset := by omega
  have hsat := sat10 hg hc' (by convert h5) x'
  rcases saturated hg x' hsat y' (fun e => hxy (congrArg Subtype.val e)) with h | ⟨u, h, h'⟩
  · exact hG.tri v x y hx h hy
  · exact u.2 (hG.sq x y u.1 v hxy h h'.symm hx.symm hy.symm)

lemma ex12 : Ex 12 18 := by
  intro V _ G hG hV
  by_contra hc
  have h3 : ∀ v, 3 ≤ nb G univ v := fun v => by have := del_bound ex11 hG hV v; omega
  obtain ⟨v, hv⟩ := exists_big G 3 (by rw [hV]; omega)
  have := big_nb hG h3 v
  omega

/-- common part of the cases 13 and 14: all degrees are 3 or 4 -/
lemma split34 {V : Type} [Fintype V] {G : SimpleGraph V} (h3 : ∀ v, 3 ≤ nb G univ v)
    (h4 : ∀ v, nb G univ v ≤ 4) (A B : Finset V) (hA : A = univ.filter (fun v => nb G univ v = 4)) (hB : B = Aᶜ) :
    2 * #G.edgeFinset = 3 * Fintype.card V + #A ∧ #A + #B = Fintype.card V ∧
      (∀ v, nb G A v + nb G B v = nb G univ v) ∧ (∀ v ∈ B, nb G univ v = 3) ∧ ∀ v ∈ A, nb G univ v = 4 := by
  refine ⟨?_, by rw [hB]; exact card_add_card_compl A, ?_, ?_, ?_⟩
  · rw [← sum_nb]
    have : ∀ v ∈ (univ : Finset V), nb G univ v = 3 + if nb G univ v = 4 then 1 else 0 := by
      intro v _
      have := h3 v; have := h4 v
      split_ifs <;> omega
    rw [sum_congr rfl this, sum_add_distrib, ← card_filter, hA, sum_const, card_univ, smul_eq_mul, mul_comm]
  · intro v
    unfold nb
    rw [← card_union_of_disjoint, ← filter_union, hB, union_compl]
    exact disjoint_filter_filter (by rw [hB]; exact disjoint_compl_right)
  · intro v hv
    have h1 : nb G univ v ≠ 4 := fun e => by
      rw [hB, mem_compl, hA] at hv; exact hv (mem_filter.mpr ⟨mem_univ _, e⟩)
    have := h3 v; have := h4 v
    omega
  · intro v hv
    rw [hA] at hv; exact (mem_filter.mp hv).2

/-- a vertex of degree 4 has at most `n - 13` neighbours of degree 4 -/
lemma nbA {V : Type} [Fintype V] {G : SimpleGraph V} (h : Gd G)
    (A B : Finset V) (hAB : B = Aᶜ) (hs : ∀ v, nb G A v + nb G B v = nb G univ v)
    (hB : ∀ v ∈ B, nb G univ v = 3) (hA : ∀ v ∈ A, nb G univ v = 4) (v : V) (hv : v ∈ A) :
    ∑ u ∈ univ.filter (G.Adj v), nb G univ u = 12 + nb G A v ∧ 13 + nb G A v ≤ Fintype.card V := by
  have h1 := nbsum h v
  have h2 : ∑ u ∈ univ.filter (G.Adj v), nb G univ u = 12 + nb G A v := by
    have : univ.filter (G.Adj v) = A.filter (G.Adj v) ∪ B.filter (G.Adj v) := by
      rw [← filter_union, hAB, union_compl]
    rw [this, sum_union (disjoint_filter_filter (by rw [hAB]; exact disjoint_compl_right)),
      sum_congr rfl (fun u hu => hA u (mem_filter.mp hu).1), sum_congr rfl (fun u hu => hB u (mem_filter.mp hu).1),
      sum_const, sum_const, smul_eq_mul, smul_eq_mul]
    have a := hs v
    have b := hA v hv
    unfold nb at a b ⊢
    omega
  exact ⟨h2, by omega⟩

lemma ex13 : Ex 13 21 := by
  intro V _ G hG hV
  by_contra hc
  have h3 : ∀ v, 3 ≤ nb G univ v := fun v => by have := del_bound ex12 hG hV v; omega
  have h4 : ∀ v, nb G univ v ≤ 4 := fun v => by have := big_nb hG h3 v; omega
  obtain ⟨e1, e2, e3, e4, e5⟩ := split34 h3 h4 _ _ rfl rfl
  set A := univ.filter (fun v => nb G univ v = 4)
  set B := Aᶜ with hBdef
  have hA0 : ∀ v ∈ A, nb G A v = 0 := fun v hv => by
    have := (nbA hG A B hBdef e3 e4 e5 v hv).2; omega
  have k1 : ∑ x ∈ A, nb G A x = 0 := sum_eq_zero hA0
  have k2 : ∑ u ∈ B, nb G A u = 4 * #A := by
    rw [← sum_swap A B, sum_congr rfl (fun v hv => show nb G B v = 4 by have := e3 v; have := hA0 v hv; have := e5 v hv; omega),
      sum_const, smul_eq_mul, mul_comm]
  have k3 := L2 hG A B
  have k4 := sq_sum_le_card_mul_sum_sq (s := B) (f := nb G A)
  rw [k2] at k3 k4
  rw [k1] at k3
  have k5 : #B = 13 - #A := by omega
  have k6 : 5 ≤ #A := by omega
  have k7 : #A ≤ 13 := by omega
  rw [k5] at k4
  generalize ∑ u ∈ B, nb G A u ^ 2 = T at k3 k4
  generalize #A = a at *
  interval_cases a <;> omega

lemma ex14 : Ex 14 23 := by
  intro V _ G hG hV
  by_contra hc
  have h3 : ∀ v, 3 ≤ nb G univ v := fun v => by have := del_bound ex13 hG hV v; omega
  have h4 : ∀ v, nb G univ v ≤ 4 := fun v => by have := big_nb hG h3 v; omega
  obtain ⟨e1, e2, e3, e4, e5⟩ := split34 h3 h4 _ _ rfl rfl
  set A := univ.filter (fun v => nb G univ v = 4)
  set B := Aᶜ with hBdef
  have hA1 : ∀ v ∈ A, nb G A v ≤ 1 := fun v hv => by
    have := (nbA hG A B hBdef e3 e4 e5 v hv).2; omega
  have k1 : ∑ x ∈ A, nb G A x ≤ #A := by
    have := sum_le_card_nsmul A (nb G A) 1 hA1
    simpa using this
  have k2 : ∑ u ∈ B, nb G A u + ∑ x ∈ A, nb G A x = 4 * #A := by
    rw [← sum_swap A B, ← sum_add_distrib, sum_congr rfl (fun v hv => show nb G B v + nb G A v = 4 by
      have := e3 v; have := e5 v hv; omega), sum_const, smul_eq_mul, mul_comm]
  have k3 := L2 hG A B
  have k4 := sq_sum_le_card_mul_sum_sq (s := B) (f := nb G A)
  have k6 : 6 ≤ #A := by omega
  have k7 : #A ≤ 14 := by omega
  -- the only possibility left is `|A| = 6` with a perfect matching inside `A`
  have k8 : #A = 6 ∧ ∑ x ∈ A, nb G A x = 6 := by
    have k5 : #B = 14 - #A := by omega
    rw [k5] at k4
    generalize ∑ u ∈ B, nb G A u ^ 2 = T at k3 k4
    generalize ∑ x ∈ A, nb G A x = s at *
    have k9 : ∑ u ∈ B, nb G A u = 4 * #A - s := by omega
    rw [k9] at k3 k4
    generalize #A = a at *
    interval_cases a <;> interval_cases s <;> omega
  obtain ⟨a6, s6⟩ := k8
  rw [s6] at k2 k3
  rw [a6] at k2 k3 e2
  have hM : ∀ v ∈ A, nb G A v = 1 := by
    by_contra hc'
    push Not at hc'
    obtain ⟨v, hv, hne⟩ := hc'
    have := sum_lt_sum hA1 ⟨v, hv, by have := hA1 v hv; omega⟩
    rw [s6, sum_const, a6] at this
    simp at this
  -- a vertex of `B` with exactly two neighbours in `A`
  obtain ⟨b, hb, hb2⟩ : ∃ b ∈ B, nb G A b = 2 := by
    by_contra hc'
    push Not at hc'
    have : ∀ u ∈ B, 4 * nb G A u ≤ nb G A u ^ 2 + 3 := by
      intro u hu
      have h1 := hc' u hu
      have h2 : nb G A u ≤ 3 := by have := e3 u; have := e4 u hu; omega
      generalize nb G A u = t at *
      interval_cases t <;> omega
    have := sum_le_sum this
    rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul] at this
    omega
  obtain ⟨x, y, hxy, hN⟩ := card_eq_two.mp hb2
  have hx := mem_filter.mp (hN ▸ mem_insert_self x {y} : x ∈ A.filter (G.Adj b))
  have hy := mem_filter.mp (hN ▸ mem_insert_of_mem (mem_singleton_self y) : y ∈ A.filter (G.Adj b))
  have hb1 : nb G B b = 1 := by have := e3 b; have := e4 b hb; omega
  obtain ⟨b', hN'⟩ := card_eq_one.mp hb1
  -- partners inside `A`
  have hpart : ∀ v ∈ A, ∃ w, A.filter (G.Adj v) = {w} := fun v hv => card_eq_one.mp (hM v hv)
  obtain ⟨x', hx'⟩ := hpart x hx.1
  obtain ⟨y', hy'⟩ := hpart y hy.1
  have uniq : ∀ {v w : V}, A.filter (G.Adj v) = {w} → ∀ z ∈ A, G.Adj v z → z = w := fun h z hz hvz =>
    mem_singleton.mp (h ▸ mem_filter.mpr ⟨hz, hvz⟩)
  -- a vertex of `A` outside `{x, y, x', y'}` is adjacent to `b'`
  have hrest : ∀ z ∈ A, z ∉ ({x, y, x', y'} : Finset V) → G.Adj b' z := by
    intro z hz hne
    simp only [mem_insert, mem_singleton, not_or] at hne
    have hsat := (nbA hG A B hBdef e3 e4 e5 z hz).1
    rw [hM z hz] at hsat
    have hzb : z ≠ b := by rintro rfl; rw [hBdef, mem_compl] at hb; exact hb hz
    have hnb : ∀ u, G.Adj b u → u = x ∨ u = y ∨ u = b' := by
      intro u hu
      by_cases huA : u ∈ A
      · have : u ∈ A.filter (G.Adj b) := mem_filter.mpr ⟨huA, hu⟩
        rw [hN] at this
        simp only [mem_insert, mem_singleton] at this; tauto
      · have : u ∈ B.filter (G.Adj b) := mem_filter.mpr ⟨by rw [hBdef, mem_compl]; exact huA, hu⟩
        rw [hN'] at this
        exact Or.inr (Or.inr (mem_singleton.mp this))
    rcases saturated hG z (by rw [hV, hsat]) b hzb with h | ⟨u, h1, h2⟩
    · rcases hnb z h.symm with r | r | r
      · exact absurd r hne.1
      · exact absurd r hne.2.1
      · exact absurd hz (by
          have : b' ∈ B.filter (G.Adj b) := by rw [hN']; exact mem_singleton_self _
          rw [r]; have := (mem_filter.mp this).1; rwa [hBdef, mem_compl] at this)
    · rcases hnb u h2.symm with r | r | r
      · rw [r] at h1; exact absurd (uniq hx' z hz h1.symm) hne.2.2.1
      · rw [r] at h1; exact absurd (uniq hy' z hz h1.symm) hne.2.2.2
      · rw [r] at h1; exact h1.symm
  obtain ⟨z, hz, hzn⟩ : ∃ z ∈ A, z ∉ ({x, y, x', y'} : Finset V) := by
    apply exists_mem_notMem_of_card_lt_card
    rw [a6]; exact lt_of_le_of_lt card_le_four (by norm_num)
  obtain ⟨z', hz'⟩ := hpart z hz
  have hzz := mem_filter.mp (hz' ▸ mem_singleton_self z' : z' ∈ A.filter (G.Adj z))
  have hzn' : z' ∉ ({x, y, x', y'} : Finset V) := by
    simp only [mem_insert, mem_singleton, not_or] at hzn ⊢
    have hxx := mem_filter.mp (hx' ▸ mem_singleton_self x' : x' ∈ A.filter (G.Adj x))
    have hyy := mem_filter.mp (hy' ▸ mem_singleton_self y' : y' ∈ A.filter (G.Adj y))
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro rfl; exact hzn.2.2.1 (uniq hx' z hz hzz.2.symm)
    · rintro rfl; exact hzn.2.2.2 (uniq hy' z hz hzz.2.symm)
    · intro r
      obtain ⟨w, hw⟩ := hpart z' hzz.1
      have a := uniq hw z hz hzz.2.symm
      have c := uniq hw x hx.1 (by rw [r]; exact hxx.2.symm)
      exact hzn.1 (a.trans c.symm)
    · intro r
      obtain ⟨w, hw⟩ := hpart z' hzz.1
      have a := uniq hw z hz hzz.2.symm
      have c := uniq hw y hy.1 (by rw [r]; exact hyy.2.symm)
      exact hzn.2.1 (a.trans c.symm)
  exact hG.tri b' z z' (hrest z hz hzn) hzz.2 (hrest z' hzz.1 hzn')

/-- `ex(p; {C₃,C₄}) ≤ 2p - 5` for `4 ≤ p ≤ 14` -/
theorem ex_le (p : ℕ) (hp : 4 ≤ p) (hp' : p ≤ 14) : Ex p (2 * p - 5) := by
  interval_cases p
  all_goals first | exact ex13 | exact ex14 | exact ex_moore _ _ (by norm_num)

/-! ### The implication -/

/-- the complement of a graph without `C₃`, `C₄` is an admissible graph for `(p, C(p,2) - (2p-5))` -/
lemma admissible (p : ℕ) (hE : Ex p (2 * p - 5)) {n : ℕ} (F : SimpleGraph (Fin n)) (hF : Gd F) :
    LocallyDense p (p.choose 2 - (2 * p - 5)) Fᶜ := by
  intro W hW
  have h1 := hE _ (F.induce (W : Set (Fin n))) (gd_induce hF _) (by simp [hW])
  have h2 := eC_compl F W
  have h3 : (F.induce (W : Set (Fin n))).edgeSet.ncard ≤ 2 * p - 5 := by
    rw [Set.ncard_eq_toFinset_card']
    convert h1
    ext e; simp
  rw [ncard_eq] at h3
  rw [ncard_eq]
  rw [hW] at h2
  omega

/-- if `c(p, C(p,2) - (2p-5)) > 1/2` for one `p` with `ex(p; {C₃,C₄}) ≤ 2p-5`, then (H) holds -/
theorem H_of_half_lt (p : ℕ) (hE : Ex p (2 * p - 5)) (h : 1 / 2 < c p (p.choose 2 - (2 * p - 5))) : StatementH := by
  obtain ⟨x, hx1, hx2⟩ := exists_between h
  have hev : ∀ᶠ n : ℕ in atTop, x < Real.log (H p (p.choose 2 - (2 * p - 5)) n) / Real.log n :=
    eventually_lt_of_lt_liminf hx2 ⟨0, eventually_map.mpr (Eventually.of_forall fun n : ℕ => (ratio_bounds p _ n).1)⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨x - 1 / 2, by linarith, N + 2, fun n hn F h3 h4 => ?_⟩
  have hF := gd_of_free h3 h4
  have h5 := hN n (by omega)
  set m := H p (p.choose 2 - (2 * p - 5)) n with hm
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast one_le_H (by omega)
  rw [lt_div_iff₀ hlog] at h5
  have h6 : ¬ Fᶜ.CliqueFree m := fun hc => lt_irrefl _ (H_lt Fᶜ (admissible p hE F hF) hc)
  unfold SimpleGraph.CliqueFree at h6
  push Not at h6
  obtain ⟨I, hI⟩ := h6
  refine ⟨I, (SimpleGraph.isClique_compl F).mp hI.isClique, ?_⟩
  rw [hI.card_eq, show (1:ℝ) / 2 + (x - 1 / 2) = x by ring,
    ← Real.log_le_log_iff (by positivity) (by linarith), Real.log_rpow (by linarith)]
  exact h5.le

/-- **Theorem E(a).** Let `4 ≤ p ≤ 14`. If the step of `c(p,·)` from `q = C(p,2) - (2p-4)` to `q + 1 = C(p,2) - (2p-5)`
is strict, then (H) holds. -/
theorem strict_step_implies_H (p : ℕ) (hp : 4 ≤ p) (hp' : p ≤ 14)
    (h : c p (p.choose 2 - (2 * p - 4)) < c p (p.choose 2 - (2 * p - 5))) : StatementH := by
  apply H_of_half_lt p (ex_le p hp hp')
  have e : p.choose 2 - (2 * p - 4) = (p - 2).choose 2 + 1 := by
    interval_cases p <;> rfl
  rwa [e, half p hp] at h

/-- A positive answer to Problem 667 for a single `p` with `4 ≤ p ≤ 14` implies (H). The hypothesis is the statement of the problem
for this `p`: `c(p,q)` is strictly increasing on `1 ≤ q ≤ C(p-1,2) + 1`. -/
theorem erdos667_implies_H (p : ℕ) (hp : 4 ≤ p) (hp' : p ≤ 14)
    (h : StrictMonoOn (c p) (Set.Icc 1 ((p - 1).choose 2 + 1))) : StatementH := by
  apply strict_step_implies_H p hp hp'
  apply h
  · constructor <;> interval_cases p <;> decide
  · constructor <;> interval_cases p <;> decide
  · interval_cases p <;> decide

end E667

#print axioms E667.ex_le
#print axioms E667.strict_step_implies_H
#print axioms E667.erdos667_implies_H

import Mathlib

/-!
# Girth-5 form of Erdős problem 159

* `lemma1` : deleting, in a `C₄`-free graph, one edge from every triangle (a choice `f` of a
  vertex in every triangle; the edge opposite it is deleted).  If
  `C(n,s)^(2a) * 3^(a s) < 3^(s^2)`, where `a` bounds the independent sets of `G`, then some
  choice gives a graph with no `K₃`, no `C₄`, and no independent set of size `s`.
* `H_iff_H4` : the statement "∃ ε > 0, every large `n`-vertex graph without `C₃`, `C₄` has an
  independent set of size `≥ n^(1/2+ε)`" is equivalent to the same statement for all
  `C₄`-free graphs (the independence form of Erdős problem 159).
-/

open Finset SimpleGraph Filter
open scoped Classical

namespace E159

variable {V : Type*} [Fintype V]

/-! ## `C₄`-free graphs: codegree at most one, triangles meet in at most one vertex -/

theorem codeg_le_one {G : SimpleGraph V} (hG : (cycleGraph 4).Free G) {u v x y : V}
    (huv : u ≠ v) (hux : G.Adj u x) (hvx : G.Adj v x) (huy : G.Adj u y) (hvy : G.Adj v y) :
    x = y := by
  by_contra hxy
  apply hG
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
    fin_cases i <;> fin_cases j <;> simp_all [φ]
  exact ⟨⟨⟨φ, fun {i j} h => hom i j h⟩, inj⟩⟩

/-- a third vertex of a triangle -/
lemma third {G : SimpleGraph V} {t : Finset V} (ht : G.IsNClique 3 t) (u v : V) :
    ∃ w ∈ t, w ≠ u ∧ w ≠ v := by
  have h1 : 1 ≤ #((t.erase u).erase v) := by
    have a := Finset.pred_card_le_card_erase (s := t) (a := u)
    have b := Finset.pred_card_le_card_erase (s := t.erase u) (a := v)
    rw [ht.card_eq] at a
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp h1
  simp only [mem_erase] at hw
  exact ⟨w, hw.2.2, hw.2.1, hw.1⟩

lemma tri_eq_insert {G : SimpleGraph V} {t : Finset V} (ht : G.IsNClique 3 t) {u v w : V}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hu : u ∈ t) (hv : v ∈ t) (hw : w ∈ t) :
    t = {u, v, w} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  · rw [ht.card_eq, Finset.card_eq_three.mpr ⟨u, v, w, huv, huw, hvw, rfl⟩]

/-- two triangles of a `C₄`-free graph sharing two vertices are equal -/
theorem tri_eq {G : SimpleGraph V} (hG : (cycleGraph 4).Free G) {t t' : Finset V}
    (ht : G.IsNClique 3 t) (ht' : G.IsNClique 3 t') {u v : V} (huv : u ≠ v)
    (hu : u ∈ t) (hv : v ∈ t) (hu' : u ∈ t') (hv' : v ∈ t') : t = t' := by
  obtain ⟨w, hw, hwu, hwv⟩ := third ht u v
  obtain ⟨w', hw', hwu', hwv'⟩ := third ht' u v
  have e : w = w' :=
    codeg_le_one hG huv (ht.1 hu hw hwu.symm) (ht.1 hv hw hwv.symm)
      (ht'.1 hu' hw' hwu'.symm) (ht'.1 hv' hw' hwv'.symm)
  subst e
  rw [tri_eq_insert ht huv hwu.symm hwv.symm hu hv hw,
    tri_eq_insert ht' huv hwu.symm hwv.symm hu' hv' hw']

/-! ## Turán's bound (Caro–Wei form) -/

/-- degree of `v` inside `S` -/
noncomputable def dS (G : SimpleGraph V) (S : Finset V) (v : V) : ℕ := #(S.filter (G.Adj v))

theorem caro_wei (G : SimpleGraph V) (S : Finset V) :
    ∃ J ⊆ S, G.IsIndepSet (J : Set V) ∧ ∑ v ∈ S, (1 : ℚ) / (dS G S v + 1) ≤ #J := by
  induction S using Finset.strongInduction with
  | H S ih =>
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, by simp, by simp [IsIndepSet], by simp⟩
  obtain ⟨v, hv, hmin⟩ := S.exists_min_image (dS G S) hne
  have hNS : insert v (S.filter (G.Adj v)) ⊆ S := insert_subset hv (filter_subset _ _)
  have hvS' : v ∉ S \ insert v (S.filter (G.Adj v)) := by simp
  have hsub : S \ insert v (S.filter (G.Adj v)) ⊂ S := by
    refine ⟨sdiff_subset, fun h => hvS' (h hv)⟩
  obtain ⟨J', hJ'S, hJ'ind, hJ'sum⟩ := ih _ hsub
  have hvJ' : v ∉ J' := fun h => hvS' (hJ'S h)
  refine ⟨insert v J', insert_subset hv (hJ'S.trans sdiff_subset), ?_, ?_⟩
  · rw [coe_insert, isIndepSet_iff, Set.pairwise_insert]
    refine ⟨hJ'ind, fun x hx _ => ?_⟩
    have hxS' : x ∈ S \ insert v (S.filter (G.Adj v)) := hJ'S hx
    have hnot : ¬ G.Adj v x := by
      intro hadj
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_filter] at hxS'
      exact hxS'.2 (Or.inr ⟨hxS'.1, hadj⟩)
    exact ⟨hnot, fun h => hnot h.symm⟩
  · have hvN : v ∉ S.filter (G.Adj v) := by simp
    have hcardN : #(insert v (S.filter (G.Adj v))) = dS G S v + 1 := by
      rw [card_insert_of_notMem hvN]; rfl
    have hsplit := Finset.sum_sdiff (f := fun x => (1 : ℚ) / (dS G S x + 1)) hNS
    rw [← hsplit]
    have h1 : ∑ x ∈ insert v (S.filter (G.Adj v)), (1 : ℚ) / (dS G S x + 1) ≤ 1 := by
      calc ∑ x ∈ insert v (S.filter (G.Adj v)), (1 : ℚ) / (dS G S x + 1) ≤ ∑ _x ∈ insert v (S.filter (G.Adj v)), (1 : ℚ) / (dS G S v + 1) := by
            apply sum_le_sum
            intro x hx
            apply one_div_le_one_div_of_le (by positivity)
            exact_mod_cast Nat.add_le_add_right (hmin x (hNS hx)) 1
        _ = 1 := by
            rw [sum_const, hcardN, nsmul_eq_mul]
            push_cast
            field_simp
    have h2 : ∑ x ∈ S \ insert v (S.filter (G.Adj v)), (1 : ℚ) / (dS G S x + 1) ≤ ∑ x ∈ S \ insert v (S.filter (G.Adj v)), (1 : ℚ) / (dS G (S \ insert v (S.filter (G.Adj v))) x + 1) := by
      apply sum_le_sum
      intro x _
      apply one_div_le_one_div_of_le (by positivity)
      have : dS G (S \ insert v (S.filter (G.Adj v))) x ≤ dS G S x := card_le_card (filter_subset_filter _ sdiff_subset)
      exact_mod_cast Nat.add_le_add_right this 1
    rw [card_insert_of_notMem hvJ']
    push_cast
    linarith

theorem turan (G : SimpleGraph V) (S : Finset V) (a : ℕ)
    (ha : ∀ J ⊆ S, G.IsIndepSet (J : Set V) → #J ≤ a) :
    #S ^ 2 ≤ a * (#S + ∑ v ∈ S, dS G S v) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨J, hJS, hJ, hsum⟩ := caro_wei G S
  have h1 := Finset.sq_sum_div_le_sum_sq_div S (fun _ => (1 : ℚ))
    (g := fun v => (dS G S v : ℚ) + 1) (fun i _ => by positivity)
  simp only [sum_const, nsmul_eq_mul, mul_one, one_pow] at h1
  have hge : ∑ v ∈ S, ((dS G S v : ℚ) + 1) = (#S : ℚ) + ∑ v ∈ S, (dS G S v : ℚ) := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, add_comm]
  have hpos : (0 : ℚ) < (#S : ℚ) + ∑ v ∈ S, (dS G S v : ℚ) := by
    have : (0 : ℚ) < #S := by exact_mod_cast hne.card_pos
    have : (0 : ℚ) ≤ ∑ v ∈ S, (dS G S v : ℚ) := sum_nonneg (fun _ _ => by positivity)
    linarith
  have hJa : (#J : ℚ) ≤ a := by exact_mod_cast ha J hJS hJ
  have h2 : (#S : ℚ) ^ 2 / ((#S : ℚ) + ∑ v ∈ S, (dS G S v : ℚ)) ≤ a := by
    rw [← hge]
    calc _ ≤ ∑ i ∈ S, 1 / ((dS G S i : ℚ) + 1) := h1
      _ ≤ #J := hsum
      _ ≤ a := hJa
  rw [div_le_iff₀ hpos] at h2
  exact_mod_cast h2

/-! ## The deletion -/

variable (G : SimpleGraph V)

/-- the triangles of `G`, as a type -/
abbrev Tri := ↥(G.cliqueFinset 3)

/-- the edges deleted by a choice `f` of one vertex in each triangle: in each triangle `t`,
the edge of `t` not containing `f t` -/
def delSet (f : Tri G → V) : Set (Sym2 V) :=
  {e | ∃ t : Tri G, ∃ x y, x ∈ t.1 ∧ y ∈ t.1 ∧ x ≠ f t ∧ y ≠ f t ∧ e = s(x, y)}

/-- `G` minus one edge from every triangle -/
def Gf (f : Tri G → V) : SimpleGraph V := G.deleteEdges (delSet G f)

/-- admissible choices: `f t ∈ t` for every triangle `t` -/
noncomputable def P : Finset (Tri G → V) := Fintype.piFinset (fun t : Tri G => t.1)

lemma card_P : #(P G) = 3 ^ Fintype.card (Tri G) := by
  rw [P, Fintype.card_piFinset]
  have : ∀ t : Tri G, #t.1 = 3 := fun t => (mem_cliqueFinset_iff.mp t.2).card_eq
  simp [this]

lemma Gf_le (f : Tri G → V) : Gf G f ≤ G := deleteEdges_le _

theorem Gf_cliqueFree (f : Tri G → V) (hf : f ∈ P G) : (Gf G f).CliqueFree 3 := by
  intro t ht
  have htG : G.IsNClique 3 t := ht.mono (Gf_le G f)
  let tt : Tri G := ⟨t, mem_cliqueFinset_iff.mpr htG⟩
  have hw : f tt ∈ t := (Fintype.mem_piFinset.mp hf) tt
  have hc : #(t.erase (f tt)) = 2 := by
    rw [card_erase_of_mem hw, htG.card_eq]
  obtain ⟨x, y, hxy, hxy'⟩ := card_eq_two.mp hc
  have hx : x ∈ t.erase (f tt) := by rw [hxy']; simp
  have hy : y ∈ t.erase (f tt) := by rw [hxy']; simp
  rw [mem_erase] at hx hy
  have hadj : (Gf G f).Adj x y := ht.1 hx.2 hy.2 hxy
  rw [Gf, deleteEdges_adj] at hadj
  exact hadj.2 ⟨tt, x, y, hx.2, hy.2, hx.1, hy.1, rfl⟩

theorem Gf_C4free (hG : (cycleGraph 4).Free G) (f : Tri G → V) : (cycleGraph 4).Free (Gf G f) :=
  hG.anti (IsContained.of_le (Gf_le G f))

/-- the key constraint: if `I` is independent in `Gf G f` and the triangle `t` meets `I` in at
least two vertices, then `f t ∉ I` -/
theorem constraint (hG : (cycleGraph 4).Free G) (f : Tri G → V) (hf : f ∈ P G) (I : Finset V)
    (hI : (Gf G f).IsIndepSet (I : Set V)) (t : Tri G) (ht : 2 ≤ #(t.1 ∩ I)) : f t ∉ I := by
  intro hfI
  have hft : f t ∈ t.1 := (Fintype.mem_piFinset.mp hf) t
  have h1 : 1 ≤ #((t.1 ∩ I).erase (f t)) := by
    have := Finset.pred_card_le_card_erase (s := t.1 ∩ I) (a := f t)
    omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp h1
  rw [mem_erase, mem_inter] at hy
  have htG : G.IsNClique 3 t.1 := mem_cliqueFinset_iff.mp t.2
  have hadjG : G.Adj (f t) y := htG.1 hft hy.2.1 (Ne.symm hy.1)
  have hnot : ¬ (Gf G f).Adj (f t) y := hI (mem_coe.mpr hfI) (mem_coe.mpr hy.2.2) (Ne.symm hy.1)
  rw [Gf, deleteEdges_adj] at hnot
  push Not at hnot
  obtain ⟨t', x', y', hx', hy', hxf, hyf, he⟩ := hnot hadjG
  have ht'G : G.IsNClique 3 t'.1 := mem_cliqueFinset_iff.mp t'.2
  have hmem : f t ∈ t'.1 ∧ y ∈ t'.1 ∧ f t ≠ f t' := by
    rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1; subst h2; exact ⟨hx', hy', hxf⟩
    · subst h1; subst h2; exact ⟨hy', hx', hyf⟩
  have : t.1 = t'.1 := tri_eq hG htG ht'G (Ne.symm hy.1) hft hy.2.1 hmem.1 hmem.2.1
  have htt : t = t' := Subtype.ext this
  exact hmem.2.2 (by rw [htt])

/-- choices for which `I` is independent -/
noncomputable def bad (I : Finset V) : Finset (Tri G → V) :=
  (P G).filter (fun f => (Gf G f).IsIndepSet (I : Set V))

/-- triangles meeting `I` in at least two vertices -/
noncomputable def Kset (I : Finset V) : Finset (Tri G) := univ.filter (fun t => 2 ≤ #(t.1 ∩ I))

theorem card_bad (hG : (cycleGraph 4).Free G) (I : Finset V) :
    #(bad G I) * 3 ^ #(Kset G I) ≤ 3 ^ Fintype.card (Tri G) := by
  let g : Tri G → Finset V := fun t => if 2 ≤ #(t.1 ∩ I) then t.1 \ I else t.1
  have hsub : bad G I ⊆ Fintype.piFinset g := by
    intro f hf
    rw [bad, mem_filter] at hf
    rw [Fintype.mem_piFinset]
    intro t
    have hft : f t ∈ t.1 := (Fintype.mem_piFinset.mp hf.1) t
    by_cases h : 2 ≤ #(t.1 ∩ I)
    · show f t ∈ (if 2 ≤ #(t.1 ∩ I) then t.1 \ I else t.1)
      rw [if_pos h, Finset.mem_sdiff]
      exact ⟨hft, constraint G hG f hf.1 I hf.2 t h⟩
    · show f t ∈ (if 2 ≤ #(t.1 ∩ I) then t.1 \ I else t.1)
      rw [if_neg h]; exact hft
  have hcard : #(Fintype.piFinset g) ≤ ∏ t : Tri G, (if 2 ≤ #(t.1 ∩ I) then 1 else 3) := by
    rw [Fintype.card_piFinset]
    apply Finset.prod_le_prod'
    intro t _
    have h3 : #t.1 = 3 := (mem_cliqueFinset_iff.mp t.2).card_eq
    by_cases h : 2 ≤ #(t.1 ∩ I)
    · show #(if 2 ≤ #(t.1 ∩ I) then t.1 \ I else t.1) ≤ (if 2 ≤ #(t.1 ∩ I) then 1 else 3)
      rw [if_pos h, if_pos h]
      have := card_sdiff_add_card_inter t.1 I
      omega
    · show #(if 2 ≤ #(t.1 ∩ I) then t.1 \ I else t.1) ≤ (if 2 ≤ #(t.1 ∩ I) then 1 else 3)
      rw [if_neg h, if_neg h]; omega
  have hprod : (∏ t : Tri G, (if 2 ≤ #(t.1 ∩ I) then 1 else 3)) * 3 ^ #(Kset G I)
      = 3 ^ Fintype.card (Tri G) := by
    rw [prod_ite, prod_const_one, one_mul, prod_const, Kset, ← pow_add, add_comm,
      card_filter_add_card_filter_not, card_univ]
  calc #(bad G I) * 3 ^ #(Kset G I) ≤ (∏ t : Tri G, (if 2 ≤ #(t.1 ∩ I) then 1 else 3))
        * 3 ^ #(Kset G I) := Nat.mul_le_mul_right _ ((card_le_card hsub).trans hcard)
    _ = _ := hprod

/-- if some choice makes `I` independent then `∑_{v∈I} deg_I v ≤ 2 |Kset I|` -/
theorem deg_sum_le (hG : (cycleGraph 4).Free G) (I : Finset V) (f : Tri G → V)
    (hf : f ∈ bad G I) : ∑ v ∈ I, dS G I v ≤ 2 * #(Kset G I) := by
  rw [bad, mem_filter] at hf
  -- every triangle of `Kset` meets `I` in exactly two vertices
  have hK2 : ∀ t ∈ Kset G I, #(t.1 ∩ I) = 2 := by
    intro t ht
    rw [Kset, mem_filter] at ht
    have hft : f t ∈ t.1 := (Fintype.mem_piFinset.mp hf.1) t
    have hn := constraint G hG f hf.1 I hf.2 t ht.2
    have hs : t.1 ∩ I ⊆ t.1.erase (f t) := by
      intro z hz
      rw [mem_inter] at hz
      exact mem_erase.mpr ⟨fun h => hn (h ▸ hz.2), hz.1⟩
    have := card_le_card hs
    rw [card_erase_of_mem hft, (mem_cliqueFinset_iff.mp t.2).card_eq] at this
    omega
  -- each vertex: its `I`-neighbours inject into the triangles of `Kset` through it
  have hv : ∀ u ∈ I, dS G I u ≤ #((Kset G I).filter (fun t => u ∈ t.1)) := by
    intro u hu
    apply Finset.card_le_card_of_forall_subsingleton (fun v (t : Tri G) => v ∈ t.1)
    · intro v hv
      rw [mem_filter] at hv
      have hnot : ¬ (Gf G f).Adj u v := hf.2 (mem_coe.mpr hu) (mem_coe.mpr hv.1)
        (G.ne_of_adj hv.2)
      rw [Gf, deleteEdges_adj] at hnot
      push Not at hnot
      obtain ⟨t, x, y, hx, hy, -, -, he⟩ := hnot hv.2
      have huv : u ∈ t.1 ∧ v ∈ t.1 := by
        rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · subst h1; subst h2; exact ⟨hx, hy⟩
        · subst h1; subst h2; exact ⟨hy, hx⟩
      refine ⟨t, ?_, huv.2⟩
      rw [mem_filter, Kset, mem_filter]
      refine ⟨⟨mem_univ _, ?_⟩, huv.1⟩
      have hsub : ({u, v} : Finset V) ⊆ t.1 ∩ I := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_inter.mpr ⟨huv.1, hu⟩
        · exact mem_inter.mpr ⟨huv.2, hv.1⟩
      have := card_le_card hsub
      rw [card_pair (G.ne_of_adj hv.2)] at this
      exact this
    · intro t ht v₁ hv₁ v₂ hv₂
      simp only [Set.mem_ofPred_eq, mem_filter] at hv₁ hv₂ ht
      by_contra hne
      have hsub : ({u, v₁, v₂} : Finset V) ⊆ t.1 ∩ I := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact mem_inter.mpr ⟨ht.2, hu⟩
        · exact mem_inter.mpr ⟨hv₁.2, hv₁.1.1⟩
        · exact mem_inter.mpr ⟨hv₂.2, hv₂.1.1⟩
      have h3 : #({u, v₁, v₂} : Finset V) = 3 :=
        card_eq_three.mpr ⟨u, v₁, v₂, G.ne_of_adj hv₁.1.2, G.ne_of_adj hv₂.1.2, hne, rfl⟩
      have := card_le_card hsub
      rw [h3, hK2 t ht.1] at this
      omega
  -- double counting
  calc ∑ v ∈ I, dS G I v ≤ ∑ u ∈ I, #((Kset G I).filter (fun t => u ∈ t.1)) := sum_le_sum hv
    _ = ∑ t ∈ Kset G I, #(I.filter (fun u => u ∈ t.1)) := by
        simp only [card_filter]
        exact sum_comm
    _ = ∑ t ∈ Kset G I, 2 := by
        apply sum_congr rfl
        intro t ht
        rw [filter_mem_eq_inter, inter_comm, hK2 t ht]
    _ = 2 * #(Kset G I) := by rw [sum_const, smul_eq_mul, mul_comm]

/-- per set: `C(n,s) * |bad I| < 3^{#triangles}` -/
theorem bad_small (hG : (cycleGraph 4).Free G) (a s : ℕ)
    (ha : ∀ J : Finset V, G.IsIndepSet (J : Set V) → #J ≤ a)
    (hnum : (Fintype.card V).choose s ^ (2 * a) * 3 ^ (a * s) < 3 ^ (s ^ 2))
    (I : Finset V) (hIs : #I = s) :
    (Fintype.card V).choose s * #(bad G I) < 3 ^ Fintype.card (Tri G) := by
  set C := (Fintype.card V).choose s
  rcases (bad G I).eq_empty_or_nonempty with h | ⟨f, hf⟩
  · rw [h, card_empty, mul_zero]; exact pow_pos (by norm_num) _
  have hT := turan G I a (fun J _ hJ => ha J hJ)
  have hD := deg_sum_le G hG I f hf
  rw [hIs] at hT
  have hexp : s ^ 2 ≤ a * s + 2 * a * #(Kset G I) := by nlinarith
  have hC : C < 3 ^ #(Kset G I) := by
    have h1 : C ^ (2 * a) * 3 ^ (a * s) < 3 ^ (a * s) * (3 ^ #(Kset G I)) ^ (2 * a) := by
      calc C ^ (2 * a) * 3 ^ (a * s) < 3 ^ (s ^ 2) := hnum
        _ ≤ 3 ^ (a * s + 2 * a * #(Kset G I)) := Nat.pow_le_pow_right (by norm_num) hexp
        _ = 3 ^ (a * s) * (3 ^ #(Kset G I)) ^ (2 * a) := by rw [pow_add, ← pow_mul]; ring_nf
    have h2 : C ^ (2 * a) < (3 ^ #(Kset G I)) ^ (2 * a) := by
      have hp : 0 < 3 ^ (a * s) := pow_pos (by norm_num) _
      nlinarith
    exact lt_of_pow_lt_pow_left₀ _ (Nat.zero_le _) h2
  have hb := card_bad G hG I
  have hpos : 0 < #(bad G I) := card_pos.mpr ⟨f, hf⟩
  calc C * #(bad G I) < 3 ^ #(Kset G I) * #(bad G I) := Nat.mul_lt_mul_of_pos_right hC hpos
    _ ≤ _ := by rw [mul_comm]; exact hb

/-- **Lemma 1** (finite counting form). -/
theorem lemma1 (hG : (cycleGraph 4).Free G) (a s : ℕ)
    (ha : ∀ J : Finset V, G.IsIndepSet (J : Set V) → #J ≤ a)
    (hnum : (Fintype.card V).choose s ^ (2 * a) * 3 ^ (a * s) < 3 ^ (s ^ 2)) :
    ∃ f ∈ P G, (Gf G f).CliqueFree 3 ∧ (cycleGraph 4).Free (Gf G f) ∧
      ∀ J : Finset V, (Gf G f).IsIndepSet (J : Set V) → #J < s := by
  set C := (Fintype.card V).choose s
  set M := 3 ^ Fintype.card (Tri G)
  set 𝓘 := (univ : Finset V).powersetCard s
  have hsum : ∑ I ∈ 𝓘, #(bad G I) < M := by
    have hM : 0 < M := pow_pos (by norm_num) _
    rcases Nat.eq_zero_or_pos C with hC0 | hCpos
    · have : 𝓘 = ∅ := by
        rw [powersetCard_eq_empty, card_univ]
        by_contra h
        push Not at h
        exact absurd hC0 (Nat.choose_pos h).ne'
      rw [this, sum_empty]; exact hM
    have h1 : C * ∑ I ∈ 𝓘, #(bad G I) ≤ C * (M - 1) := by
      rw [mul_sum]
      calc ∑ I ∈ 𝓘, C * #(bad G I) ≤ ∑ _I ∈ 𝓘, (M - 1) := by
            apply sum_le_sum
            intro I hI
            have := bad_small G hG a s ha hnum I (mem_powersetCard.mp hI).2
            exact Nat.le_sub_one_of_lt this
        _ = C * (M - 1) := by
            rw [sum_const, smul_eq_mul, card_powersetCard, card_univ]
    have := Nat.le_of_mul_le_mul_left h1 hCpos
    omega
  have hU : #(𝓘.biUnion (bad G)) < #(P G) := by
    rw [card_P]; exact (card_biUnion_le).trans_lt hsum
  obtain ⟨f, hfP, hfU⟩ := exists_mem_notMem_of_card_lt_card hU
  refine ⟨f, hfP, Gf_cliqueFree G f hfP, Gf_C4free G hG f, ?_⟩
  intro J hJ
  by_contra hJs
  push Not at hJs
  obtain ⟨I, hIJ, hIs⟩ := exists_subset_card_eq hJs
  apply hfU
  rw [mem_biUnion]
  refine ⟨I, mem_powersetCard.mpr ⟨subset_univ _, hIs⟩, ?_⟩
  rw [bad, mem_filter]
  exact ⟨hfP, hJ.mono (coe_subset.mpr hIJ)⟩

/-- **Lemma 1**, stated with Mathlib's independence number. -/
theorem lemma1_indepNum (hG : (cycleGraph 4).Free G) (s : ℕ)
    (hnum : (Fintype.card V).choose s ^ (2 * G.indepNum) * 3 ^ (G.indepNum * s) < 3 ^ (s ^ 2)) :
    ∃ G' ≤ G, G'.CliqueFree 3 ∧ (cycleGraph 4).Free G' ∧ G'.indepNum < s := by
  obtain ⟨f, -, h3, h4, hind⟩ := lemma1 G hG G.indepNum s
    (fun J hJ => hJ.card_le_indepNum) hnum
  refine ⟨Gf G f, Gf_le G f, h3, h4, ?_⟩
  obtain ⟨J, hJ⟩ := (Gf G f).exists_isNIndepSet_indepNum
  rw [← hJ.card_eq]
  exact hind J hJ.isIndepSet

/-! ## The equivalence of (H) with the `C₄`-free statement -/

/-- **(H)**: graphs without `C₃` and `C₄` have independent sets of size `n^(1/2+ε)`. -/
def StatementH : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n),
    G.CliqueFree 3 → (cycleGraph 4).Free G →
      ∃ I : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) ∧ (n : ℝ) ^ ((1 : ℝ) / 2 + ε) ≤ #I

/-- **(H4)**: the same for all `C₄`-free graphs (independence form of Erdős problem 159). -/
def StatementH4 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n),
    (cycleGraph 4).Free G →
      ∃ I : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) ∧ (n : ℝ) ^ ((1 : ℝ) / 2 + ε) ≤ #I

lemma natlog_le_log (n : ℕ) (hn : n ≠ 0) : (Nat.log 3 n : ℝ) ≤ Real.log n := by
  have h1 : (3 : ℝ) ^ (Nat.log 3 n) ≤ n := by exact_mod_cast Nat.pow_log_le_self 3 hn
  have h2 : (Nat.log 3 n : ℝ) * Real.log 3 ≤ Real.log n := by
    have := Real.log_le_log (by positivity) h1
    rwa [Real.log_pow] at this
  have h3 : 1 ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  nlinarith [(Nat.cast_nonneg (Nat.log 3 n) : (0 : ℝ) ≤ Nat.log 3 n)]

lemma eventually_log (r : ℝ) (hr : 0 < r) :
    ∃ N : ℕ, ∀ n ≥ N, 1 + 2 * ((Nat.log 3 n : ℝ) + 1) ≤ (n : ℝ) ^ r := by
  have h1 := (isLittleO_log_rpow_atTop hr).bound (show (0 : ℝ) < 1 / 4 by norm_num)
  have h2 := (tendsto_rpow_atTop hr).eventually_ge_atTop 6
  have h3 : ∀ᶠ x : ℝ in atTop, 3 + 2 * Real.log x ≤ x ^ r := by
    filter_upwards [h1, h2, eventually_ge_atTop 1] with x hx1 hx2 hx3
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (by linarith) r)] at hx1
    have := le_abs_self (Real.log x)
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually h3)
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : n ≠ 0 := by have := le_of_max_le_right hn; omega
  have := hN n (le_of_max_le_left hn)
  have := natlog_le_log n hn1
  linarith

theorem H4_imp_H : StatementH4 → StatementH := by
  rintro ⟨ε, hε, N, hN⟩
  exact ⟨ε, hε, N, fun n hn G _ h4 => hN n hn G h4⟩

theorem H_imp_H4 : StatementH → StatementH4 := by
  rintro ⟨ε, hε, N, hN⟩
  obtain ⟨N1, hN1⟩ := eventually_log (ε / 2) (by linarith)
  refine ⟨ε / 2, by linarith, max (max N N1) 1, fun n hn G hG => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) (le_of_max_le_left hn)
  have hnN1 : N1 ≤ n := le_trans (le_max_right _ _) (le_of_max_le_left hn)
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  obtain ⟨J, hJmem, hJmax⟩ := (univ.powerset.filter
    (fun J : Finset (Fin n) => G.IsIndepSet (J : Set (Fin n)))).exists_max_image card
    ⟨∅, by simp [IsIndepSet]⟩
  rw [mem_filter] at hJmem
  obtain ⟨a, hadef⟩ : ∃ a, a = #J := ⟨_, rfl⟩
  have ha : ∀ K : Finset (Fin n), G.IsIndepSet (K : Set (Fin n)) → #K ≤ a := by
    intro K hK
    rw [hadef]
    exact hJmax K (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hK⟩)
  by_cases hbig : (n : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) ≤ a
  · exact ⟨J, hJmem.2, by rw [← hadef]; exact hbig⟩
  exfalso
  push Not at hbig
  have ha1 : 1 ≤ a := by
    have := ha {⟨0, by omega⟩} (by simp [isIndepSet_iff])
    simpa using this
  obtain ⟨L, hLdef⟩ : ∃ L, L = Nat.log 3 n + 1 := ⟨_, rfl⟩
  obtain ⟨s, hsdef⟩ : ∃ s, s = a * (1 + 2 * L) := ⟨_, rfl⟩
  have hnL : n < 3 ^ L := by rw [hLdef]; exact Nat.lt_pow_succ_log_self (by norm_num) n
  have hnum : (Fintype.card (Fin n)).choose s ^ (2 * a) * 3 ^ (a * s) < 3 ^ (s ^ 2) := by
    rw [Fintype.card_fin]
    have hs1 : 1 ≤ s := by rw [hsdef]; nlinarith
    have hs0 : s * (2 * a) ≠ 0 := by positivity
    have h1 : n.choose s ^ (2 * a) ≤ (n ^ s) ^ (2 * a) :=
      Nat.pow_le_pow_left (Nat.choose_le_pow n s) _
    have h2 : (n ^ s) ^ (2 * a) < (3 ^ L) ^ (s * (2 * a)) := by
      rw [← pow_mul]; exact Nat.pow_lt_pow_left hnL hs0
    have h3 : (3 ^ L) ^ (s * (2 * a)) * 3 ^ (a * s) = 3 ^ (s ^ 2) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      rw [hsdef]
      ring
    calc _ ≤ (n ^ s) ^ (2 * a) * 3 ^ (a * s) := Nat.mul_le_mul_right _ h1
      _ < (3 ^ L) ^ (s * (2 * a)) * 3 ^ (a * s) :=
          Nat.mul_lt_mul_of_pos_right h2 (pow_pos (by norm_num) _)
      _ = _ := h3
  obtain ⟨f, -, h3, h4, hind⟩ := lemma1 G hG a s ha hnum
  obtain ⟨I, hI, hIcard⟩ := hN n hnN (Gf G f) h3 h4
  have hIs : #I < s := hind I hI
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hLr : (L : ℝ) = (Nat.log 3 n : ℝ) + 1 := by rw [hLdef]; push_cast; ring
  have hL : 1 + 2 * (L : ℝ) ≤ (n : ℝ) ^ (ε / 2) := by rw [hLr]; exact hN1 n hnN1
  have hsr : (s : ℝ) = a * (1 + 2 * (L : ℝ)) := by rw [hsdef]; push_cast; ring
  have key : (n : ℝ) ^ ((1 : ℝ) / 2 + ε) < (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
    calc (n : ℝ) ^ ((1 : ℝ) / 2 + ε) ≤ #I := hIcard
      _ < s := by exact_mod_cast hIs
      _ = a * (1 + 2 * (L : ℝ)) := hsr
      _ < (n : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) * (1 + 2 * (L : ℝ)) :=
          mul_lt_mul_of_pos_right hbig (by positivity)
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) * (n : ℝ) ^ (ε / 2) :=
          mul_le_mul_of_nonneg_left hL (by positivity)
      _ = (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by rw [← Real.rpow_add hnpos]; ring_nf
  exact lt_irrefl _ key

/-- **Theorem.** (H) is equivalent to its `C₄`-free version. -/
theorem H_iff_H4 : StatementH ↔ StatementH4 := ⟨H_imp_H4, H4_imp_H⟩

end E159

#print axioms E159.lemma1
#print axioms E159.lemma1_indepNum
#print axioms E159.H_iff_H4

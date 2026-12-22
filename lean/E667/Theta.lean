import E667.Main
open Finset

namespace E667
open scoped Classical

variable {V : Type*} [Fintype V]

section
variable (F : SimpleGraph V) (v : V)

/-- the ancestor lines of `x` and of the members of `T` -/
noncomputable def star (x : V) (T : Finset V) : Finset V := anc F v x ∪ T.biUnion (anc F v)

/-- `x` together with a set `T` of neighbours of `x` joined to it by non-tree edges: the ancestor lines span at least
`|W| - 1 + |T|` edges. -/
lemma star_edges (x : V) (T : Finset V) (hx : F.Reachable v x) (hT : ∀ y ∈ T, F.Reachable v y)
    (hadj : ∀ y ∈ T, F.Adj x y) (h1 : ∀ y ∈ T, x ≠ v → y ≠ par F v x) (h2 : ∀ y ∈ T, y ≠ v → x ≠ par F v y) :
    (star F v x T).card + T.card ≤ eC F (star F v x T) + 1 := by
  set W := star F v x T with hW
  have hxW : x ∈ W := mem_union_left _ (self_mem_anc F v x)
  have hTW : ∀ y ∈ T, y ∈ W := fun y hy => mem_union_right _ (mem_biUnion.mpr ⟨y, hy, self_mem_anc F v y⟩)
  have hvW : v ∈ W := mem_union_left _ (root_mem_anc F v x hx)
  have hcl : ∀ u ∈ W, F.Reachable v u ∧ (u ≠ v → par F v u ∈ W) := by
    intro u hu
    rcases mem_union.mp hu with h | h
    · exact ⟨(anc_closed F v x u hx h).1, fun hn => mem_union_left _ ((anc_closed F v x u hx h).2 hn)⟩
    · obtain ⟨y, hy, h⟩ := mem_biUnion.mp h
      exact ⟨(anc_closed F v y u (hT y hy) h).1,
        fun hn => mem_union_right _ (mem_biUnion.mpr ⟨y, hy, (anc_closed F v y u (hT y hy) h).2 hn⟩)⟩
  set A := (W.erase v).image (fun u => s(u, par F v u)) with hA
  set B := T.image (fun y => s(x, y)) with hB
  have cA : A.card = (W.erase v).card := by
    apply card_image_of_injOn
    intro u hu u' hu' h
    have hu := mem_erase.mp hu
    have hu' := mem_erase.mp hu'
    rcases Sym2.eq_iff.mp h with ⟨a, _⟩ | ⟨a, b⟩
    · exact a
    · have e1 := (par_spec F v u (hcl u hu.2).1 hu.1).2.2
      have e2 := (par_spec F v u' (hcl u' hu'.2).1 hu'.1).2.2
      rw [b] at e1; rw [← a] at e2; omega
  have cB : B.card = T.card := by
    apply card_image_of_injOn
    intro y _ y' _ h
    exact Sym2.congr_right.mp h
  have hAB : Disjoint A B := by
    rw [disjoint_left]
    intro e he he'
    obtain ⟨u, hu, rfl⟩ := mem_image.mp he
    obtain ⟨y, hy, h⟩ := mem_image.mp he'
    have hu := mem_erase.mp hu
    rcases Sym2.eq_iff.mp h with ⟨a, b⟩ | ⟨a, b⟩
    · subst a; exact h1 y hy hu.1 b
    · subst b; exact h2 y hy hu.1 a
  have hsub : A ∪ B ⊆ W.sym2.filter (· ∈ F.edgeSet) := by
    intro e he
    rcases mem_union.mp he with he | he
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp he
      have hu := mem_erase.mp hu
      obtain ⟨a, b⟩ := hcl u hu.2
      exact (mem_eC F W _ _).mpr ⟨⟨hu.2, b hu.1⟩, (par_spec F v u a hu.1).1⟩
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp he
      exact (mem_eC F W _ _).mpr ⟨⟨hxW, hTW y hy⟩, hadj y hy⟩
  have := card_le_card hsub
  rw [card_union_of_disjoint hAB, cA, cB, card_erase_of_mem hvW] at this
  have h0 := card_pos.mpr ⟨v, hvW⟩
  unfold eC
  omega

lemma star_card (x : V) (T : Finset V) (i : ℕ) (hx : F.Reachable v x) (hT : ∀ y ∈ T, F.Reachable v y ∧ F.dist v y ≤ i) :
    (star F v x T).card ≤ F.dist v x + 1 + T.card * i := by
  have h : star F v x T ⊆ anc F v x ∪ T.biUnion (fun y => (anc F v y).erase v) := by
    intro u hu
    rcases mem_union.mp hu with h | h
    · exact mem_union_left _ h
    · obtain ⟨y, hy, h⟩ := mem_biUnion.mp h
      by_cases huv : u = v
      · rw [huv]; exact mem_union_left _ (root_mem_anc F v x hx)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨y, hy, mem_erase.mpr ⟨huv, h⟩⟩)
  refine (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add (card_anc F v x) ?_))
  refine card_biUnion_le_card_mul _ _ _ (fun y hy => ?_)
  rw [card_erase_of_mem (root_mem_anc F v y (hT y hy).1)]
  have := card_anc F v y
  have := (hT y hy).2
  omega

/-- **Sphere lemma with multiplicity.** If every set of at most `m k + 1` vertices spans fewer than `|W| + m - 2`
edges (`m ≥ 2`), then the spheres of radius `≤ k` grow and have small inner degree. -/
theorem sphere_mult (m k δ : ℕ) (hm : 2 ≤ m)
    (hL : ∀ W : Finset V, 0 < W.card → W.card ≤ m * k + 1 → eC F W + 2 < W.card + m)
    (hdeg : ∀ x, F.Reachable v x → δ ≤ dg F univ x) :
    (∀ x ∈ Sph F v k, dg F (Sph F v k) x ≤ m - 2) ∧
      ∀ i ≤ k, (δ - (m - 1)) ^ i ≤ (m - 1) ^ i * (Sph F v i).card := by
  -- few extra edges at a vertex
  have few : ∀ (x : V) (i : ℕ) (T : Finset V), F.Reachable v x → F.dist v x + 1 + (m - 1) * i ≤ m * k + 1 →
      (∀ y ∈ T, F.Adj x y ∧ F.dist v y ≤ i ∧ (x ≠ v → y ≠ par F v x) ∧ (y ≠ v → x ≠ par F v y)) →
      T.card ≤ m - 2 := by
    intro x i T hx hd hT
    by_contra hc
    obtain ⟨T', hT', hc'⟩ := exists_subset_card_eq (show m - 1 ≤ T.card by omega)
    have hr : ∀ y ∈ T', F.Reachable v y := fun y hy => (dist_adj_le F v x y hx (hT y (hT' hy)).1).1
    have e1 := star_edges F v x T' hx hr (fun y hy => (hT y (hT' hy)).1) (fun y hy => (hT y (hT' hy)).2.2.1)
      (fun y hy => (hT y (hT' hy)).2.2.2)
    have e2 := star_card F v x T' i hx (fun y hy => ⟨hr y hy, (hT y (hT' hy)).2.1⟩)
    rw [hc'] at e1 e2
    have e3 := hL (star F v x T') (card_pos.mpr ⟨x, mem_union_left _ (self_mem_anc F v x)⟩) (e2.trans hd)
    omega
  have parlt : ∀ y, F.Reachable v y → y ≠ v → F.dist v (par F v y) + 1 = F.dist v y :=
    fun y a b => (par_spec F v y a b).2.2
  have hmk : ∀ i, i + (m - 1) * i = m * i := by
    intro i
    obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  constructor
  · intro x hx
    have hx' := (mem_Sph F v k x).mp hx
    refine few x k _ hx'.1 (by rw [hx'.2]; have := hmk k; omega) ?_
    intro y hy
    obtain ⟨hy, hadj⟩ := mem_filter.mp hy
    have hy' := (mem_Sph F v k y).mp hy
    refine ⟨hadj, hy'.2.le, fun hn e => ?_, fun hn e => ?_⟩
    · have := parlt x hx'.1 hn; rw [← e] at this; omega
    · have := parlt y hy'.1 hn; rw [← e] at this; omega
  · intro i
    induction i with
    | zero =>
      intro _
      rw [pow_zero, pow_zero, one_mul]
      exact card_pos.mpr ⟨v, (mem_Sph F v 0 v).mpr ⟨SimpleGraph.Reachable.refl _, SimpleGraph.dist_self⟩⟩
    | succ i ih =>
      intro hi
      have ih := ih (by omega)
      have hmi : m * i + m ≤ m * k := by
        calc m * i + m = m * (i + 1) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ hi
      -- many forward neighbours
      have h1 : ∀ x ∈ Sph F v i, δ - (m - 1) ≤ ((Sph F v (i + 1)).filter (fun y => F.Adj x y)).card := by
        intro x hx
        have hx' := (mem_Sph F v i x).mp hx
        set T := (univ.filter (F.Adj x)).filter (fun y => F.dist v y ≤ i ∧ (x ≠ v → y ≠ par F v x)) with hTdef
        have hT := few x i T hx'.1 (by rw [hx'.2]; have := hmk i; omega) (by
          intro y hy
          obtain ⟨a, b, c⟩ := mem_filter.mp hy
          have a := (mem_filter.mp a).2
          refine ⟨a, b, c, fun hn e => ?_⟩
          have := parlt y (dist_adj_le F v x y hx'.1 a).1 hn; rw [← e] at this; omega)
        have h2 : univ.filter (F.Adj x) ⊆ insert (par F v x) (T ∪ (Sph F v (i + 1)).filter (fun y => F.Adj x y)) := by
          intro y hy
          have hadj := (mem_filter.mp hy).2
          obtain ⟨r1, r2⟩ := dist_adj_le F v x y hx'.1 hadj
          by_cases h3 : F.dist v y = i + 1
          · exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨(mem_Sph F v _ y).mpr ⟨r1, h3⟩, hadj⟩))
          · by_cases h4 : y = par F v x
            · rw [h4]; exact mem_insert_self _ _
            · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨hy, by omega, fun _ => h4⟩))
        have h4 := (card_le_card h2).trans (card_insert_le _ _)
        have h5 := card_union_le T ((Sph F v (i + 1)).filter (fun y => F.Adj x y))
        have h6 := hdeg x hx'.1
        unfold dg at h6; omega
      -- few backward neighbours
      have h2 : ∀ y ∈ Sph F v (i + 1), ((Sph F v i).filter (fun x => F.Adj x y)).card ≤ m - 1 := by
        intro y hy
        have hy' := (mem_Sph F v (i + 1) y).mp hy
        have hT := few y i (((Sph F v i).filter (fun x => F.Adj x y)).erase (par F v y)) hy'.1
          (by rw [hy'.2]; have := hmk i; omega) (by
          intro x hx
          obtain ⟨a, b⟩ := mem_erase.mp hx
          obtain ⟨b, c⟩ := mem_filter.mp b
          have hx' := (mem_Sph F v i x).mp b
          refine ⟨c.symm, hx'.2.le, fun _ => a, fun hn e => ?_⟩
          have := parlt x hx'.1 hn; rw [← e] at this; omega)
        have := pred_card_le_card_erase (s := (Sph F v i).filter (fun x => F.Adj x y)) (a := par F v y)
        omega
      have h3 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Sph F v i) (t := Sph F v (i + 1)) F.Adj
      have h4 : (Sph F v i).card * (δ - (m - 1)) ≤ (Sph F v (i + 1)).card * (m - 1) := by
        calc _ = ∑ x ∈ Sph F v i, (δ - (m - 1)) := by rw [sum_const, smul_eq_mul]
          _ ≤ ∑ x ∈ Sph F v i, ((Sph F v (i + 1)).filter (fun y => F.Adj x y)).card := sum_le_sum h1
          _ = ∑ y ∈ Sph F v (i + 1), ((Sph F v i).filter (fun x => F.Adj x y)).card := h3
          _ ≤ ∑ y ∈ Sph F v (i + 1), (m - 1) := sum_le_sum h2
          _ = _ := by rw [sum_const, smul_eq_mul]
      calc (δ - (m - 1)) ^ (i + 1) = (δ - (m - 1)) ^ i * (δ - (m - 1)) := pow_succ _ _
        _ ≤ ((m - 1) ^ i * (Sph F v i).card) * (δ - (m - 1)) := by gcongr
        _ = (m - 1) ^ i * ((Sph F v i).card * (δ - (m - 1))) := by ring
        _ ≤ (m - 1) ^ i * ((Sph F v (i + 1)).card * (m - 1)) := by gcongr
        _ = _ := by rw [pow_succ]; ring

end

/-- **Theorem A, finite core.** -/
theorem coreA (F : SimpleGraph V) (m k a δ : ℕ) (hm : 2 ≤ m) (hδ : m * k + 1 ≤ δ)
    (hW : ∀ W : Finset V, W.card = m * k + 1 → eC F W + 2 < W.card + m)
    (hI : ∀ I : Finset V, Indep F I → I.card ≤ a) (hn : a * δ < Fintype.card V) :
    (δ - (m - 1)) ^ k ≤ (m - 1) ^ (k + 1) * a := by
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
  have ext : ∀ t (W : Finset V), W.card + t = m * k + 1 → W.card + m ≤ eC F' W + 2 → 0 < W.card → False := by
    intro t
    induction t with
    | zero =>
      intro W h1 h2 _
      have := hW W (by omega)
      have := eC_mono_left hle W
      omega
    | succ t ih =>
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
  obtain ⟨h1, h2⟩ := sphere_mult F' v m k δ hm
    (fun W h0 h1 => by
      by_contra hc
      exact ext (m * k + 1 - W.card) W (by omega) (by omega) h0)
    (fun x hx => hdeg x (hreach x hx))
  obtain ⟨I, hIS, hind, hc⟩ := greedy_deg F' (m - 2) _ h1
  have h3 : I.card ≤ a := by
    refine hI I ?_
    intro x hx y hy hadj
    have hx' := hreach x ((mem_Sph F' v k x).mp (hIS hx)).1
    have hy' := hreach y ((mem_Sph F' v k y).mp (hIS hy)).1
    exact hind x hx y hy ⟨hadj, hx', hy'⟩
  calc _ ≤ (m - 1) ^ k * (Sph F' v k).card := h2 k le_rfl
    _ ≤ (m - 1) ^ k * ((m - 2 + 1) * I.card) := by gcongr
    _ ≤ (m - 1) ^ k * ((m - 1) * a) := by gcongr; omega
    _ = _ := by rw [pow_succ]; ring

/-- lower bound in Theorem A, unconditional: with `p = m k + 1`, every `p` vertices of the complement spanning at most
`r = p + m - 3` edges, the exponent is at least `k/(k+1)`. The hypothesis `hq` says `q ≥ C(p,2) - r`. -/
theorem theoremA_lower (m k q : ℕ) (hm : 2 ≤ m) (hk : 1 ≤ k) (hq : (m * k + 1).choose 2 + 2 ≤ q + (m * k + m)) :
    (k:ℝ) / (k + 1) ≤ c (m * k + 1) q := by
  set D := 2 * m * (m * k + 1) with hD
  have hD1 : 1 ≤ D := by rw [hD]; exact Nat.mul_pos (by omega) (by omega)
  have := c_ge (m * k + 1) q k (k + 1) (D ^ k * (m - 1) ^ (k + 1)) (by omega) (by omega)
    (Nat.mul_pos (Nat.pow_pos hD1) (Nat.pow_pos (by omega))) (by
    intro n G hG a ha
    have hI : ∀ I : Finset (Fin n), Indep Gᶜ I → I.card ≤ a := fun I hI => indep_le G ha I hI
    have hM : 1 ≤ (m - 1) ^ (k + 1) := Nat.pow_pos (by omega)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [zero_pow (by omega)]; exact Nat.zero_le _
    have ha1 : 1 ≤ a := by
      have := hI {⟨0, hn⟩} (by
        intro x hx y hy
        rw [mem_singleton.mp hx, mem_singleton.mp hy]; exact Gᶜ.loopless.irrefl _)
      simpa using this
    set δ := (n - 1) / a with hδ
    have d1 : a * δ < n := by have := Nat.mul_div_le (n - 1) a; rw [← hδ] at this; omega
    have d2 : n ≤ a * (δ + 1) := by have := Nat.lt_mul_div_succ (n - 1) ha1; rw [← hδ] at this; omega
    have hmk : m ≤ m * k := Nat.le_mul_of_pos_right _ hk
    rcases Nat.lt_or_ge δ (m * k + 1) with hlt | hge
    · calc n ^ k ≤ (a * D) ^ k := by
            gcongr
            refine d2.trans (Nat.mul_le_mul_left _ ?_)
            rw [hD]; nlinarith
        _ = D ^ k * 1 * a ^ k := by rw [mul_pow]; ring
        _ ≤ D ^ k * (m - 1) ^ (k + 1) * a ^ (k + 1) := by gcongr <;> omega
    · have h1 := coreA Gᶜ m k a δ hm hge (fun W hW => by have := ld_iff G hG W hW; rw [hW]; omega) hI
        (by rw [Fintype.card_fin]; exact d1)
      calc n ^ k ≤ (a * (D * (δ - (m - 1)))) ^ k := by
            gcongr
            refine d2.trans (Nat.mul_le_mul_left _ ?_)
            obtain ⟨e, he⟩ : ∃ e, δ = e + (m - 1) := ⟨δ - (m - 1), by omega⟩
            have he1 : 1 ≤ e := by omega
            have : δ - (m - 1) = e := by omega
            rw [this, he]
            calc e + (m - 1) + 1 ≤ 2 * m * e := by
                  have : m * 1 ≤ m * e := Nat.mul_le_mul_left _ he1
                  have : 1 * e ≤ m * e := Nat.mul_le_mul_right _ (by omega)
                  have : 2 * m * e = m * e + m * e := by ring
                  omega
              _ ≤ D * e := by
                  gcongr
                  rw [hD]; exact Nat.le_mul_of_pos_right _ (by omega)
        _ = D ^ k * a ^ k * (δ - (m - 1)) ^ k := by rw [mul_pow, mul_pow]; ring
        _ ≤ D ^ k * a ^ k * ((m - 1) ^ (k + 1) * a) := by gcongr
        _ = _ := by ring)
  push_cast at this
  exact this

/-- **Theorem A**, unconditional. Let `m ≥ 2`, `k ≥ 1`, `p = m k + 1` and `q = C(p,2) - (p + m - 3)`, written as
`q + (m k + m) = C(p,2) + 2`. Then the step from `q - 1` to `q` is strict. -/
theorem theoremA (m k q : ℕ) (hm : 2 ≤ m) (hk : 1 ≤ k) (hq1 : 1 ≤ q)
    (hq : q + (m * k + m) = (m * k + 1).choose 2 + 2) : c (m * k + 1) (q - 1) < c (m * k + 1) q := by
  have hmk : m ≤ m * k := Nat.le_mul_of_pos_right _ hk
  have h1 := K1 (m * k + 1) (q - 1) (m * k + m - 1) (by omega) (by omega) (by omega)
  refine lt_of_le_of_lt h1 (lt_of_lt_of_le ?_ (theoremA_lower m k q hm hk (by omega)))
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  rw [Nat.cast_sub (by omega)]
  push_cast
  have : (0:ℝ) < m * k + m - 1 := by nlinarith
  rw [div_lt_div_iff₀ this (by positivity)]
  nlinarith

/-- Theorem A in terms of `p`: for every divisor `m ≥ 2` of `p - 1` (`p ≥ 4`), with `r = p + m - 3`,
`c(p, C(p,2) - r - 1) < c(p, C(p,2) - r)`. -/
theorem theoremA_dvd (p m : ℕ) (hp : 4 ≤ p) (hm : 2 ≤ m) (hd : m ∣ p - 1) :
    c p (p.choose 2 - (p + m - 3) - 1) < c p (p.choose 2 - (p + m - 3)) := by
  obtain ⟨k, hk⟩ := hd
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · omega
    · exact h
  obtain rfl : p = m * k + 1 := by omega
  have hmk : m ≤ m * k := Nat.le_mul_of_pos_right _ hk1
  have h2 : m * k + 1 + m - 3 + 1 ≤ (m * k + 1).choose 2 := by
    rw [Nat.choose_two_right]
    simp only [Nat.add_sub_cancel]
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have h3 : 3 ≤ m * k := by omega
    generalize m * k = N at *
    obtain ⟨t, rfl⟩ : ∃ t, N = t + 3 := ⟨N - 3, by omega⟩
    have h4 : t + 3 + 1 + m - 3 + 1 ≤ 2 * t + 5 := by omega
    calc _ ≤ (2 * t + 5) * 2 := Nat.mul_le_mul_right _ h4
      _ ≤ _ := by nlinarith
  exact theoremA m k _ hm hk1 (by omega) (by omega)

end E667

#print axioms E667.theoremA_lower
#print axioms E667.theoremA
#print axioms E667.theoremA_dvd

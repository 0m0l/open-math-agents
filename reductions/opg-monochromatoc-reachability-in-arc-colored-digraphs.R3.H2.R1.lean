import OMAReductions.R_opg_monochromatoc_reachability_in_arc_colored_digraphs_R3

namespace OMA.R_opg_monochromatoc_reachability_in_arc_colored_digraphs_R3_H2_R1

open OMA.S_opg_monochromatoc_reachability_in_arc_colored_digraphs

/-- Semicomplete digraph regime (`k ≥ 3`, Bousquet–Lochet–Thomassé 2019): every `k`-arc-colored
finite semicomplete digraph using at least two arc colors has a bounded union of stable sets
monochromatically reachable from every vertex. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ n : ℕ, ∀ (V : Type) [Fintype V] (G : Digraph V) (col : V → V → Fin k),
    (∀ u v : V, u ≠ v → G.Adj u v ∨ G.Adj v u) →
    (∃ u₁ v₁ u₂ v₂ : V, G.Adj u₁ v₁ ∧ G.Adj u₂ v₂ ∧ col u₁ v₁ ≠ col u₂ v₂) →
    ∃ I : Fin n → Set V, (∀ i, IsStable G (I i)) ∧
      ∀ v : V, v ∈ (⋃ i, I i) ∨
        ∃ s ∈ (⋃ i, I i), ∃ c : Fin k,
          Relation.TransGen (fun x y => G.Adj x y ∧ col x y = c) v s

/-- Non-semicomplete multi-colored digraph core (`k ≥ 3`): every `k`-arc-colored finite digraph
with a non-adjacent pair and at least two arc colors has a bounded union of stable sets
monochromatically reachable from every vertex. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ n : ℕ, ∀ (V : Type) [Fintype V] (G : Digraph V) (col : V → V → Fin k),
    (∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ ¬ G.Adj v u) →
    (∃ u₁ v₁ u₂ v₂ : V, G.Adj u₁ v₁ ∧ G.Adj u₂ v₂ ∧ col u₁ v₁ ≠ col u₂ v₂) →
    ∃ I : Fin n → Set V, (∀ i, IsStable G (I i)) ∧
      ∀ v : V, v ∈ (⋃ i, I i) ∨
        ∃ s ∈ (⋃ i, I i), ∃ c : Fin k,
          Relation.TransGen (fun x y => G.Adj x y ∧ col x y = c) v s

section

/-- Monotonicity in the number of stable sets: padding with empty sets preserves stability and
the union `⋃ i, I i`. -/
private lemma stable_family_mono {V : Type} {G : Digraph V} {k n₁ n₂ : ℕ}
    {col : V → V → Fin k} (hle : n₁ ≤ n₂)
    (h : ∃ I : Fin n₁ → Set V, (∀ i, IsStable G (I i)) ∧
      ∀ v : V, v ∈ (⋃ i, I i) ∨
        ∃ s ∈ (⋃ i, I i), ∃ c : Fin k,
          Relation.TransGen (fun x y => G.Adj x y ∧ col x y = c) v s) :
    ∃ I : Fin n₂ → Set V, (∀ i, IsStable G (I i)) ∧
      ∀ v : V, v ∈ (⋃ i, I i) ∨
        ∃ s ∈ (⋃ i, I i), ∃ c : Fin k,
          Relation.TransGen (fun x y => G.Adj x y ∧ col x y = c) v s := by
  rcases h with ⟨I, hst, hreach⟩
  let I' : Fin n₂ → Set V := fun i => if hi : i.1 < n₁ then I ⟨i.1, hi⟩ else ∅
  have hsub : (⋃ i : Fin n₁, I i) ⊆ (⋃ i : Fin n₂, I' i) := by
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
    refine Set.mem_iUnion.mpr ⟨⟨i.1, by omega⟩, ?_⟩
    simpa [I', i.2] using hi
  refine ⟨I', fun i => ?_, fun v => ?_⟩
  · dsimp only [I']
    split_ifs with hi
    · exact hst ⟨i.1, hi⟩
    · intro u hu; exact False.elim hu
  · rcases hreach v with hv | ⟨s, hs, c, hc⟩
    · exact Or.inl (hsub hv)
    · exact Or.inr ⟨s, hsub hs, c, hc⟩

/-- Every finite digraph has a single stable set `S` (a kernel by directed paths) such that every
vertex either lies in `S` or has a directed path to some vertex of `S`. -/
private lemma exists_path_kernel :
    ∀ (m : ℕ) (V : Type) [Fintype V] (G : Digraph V), Fintype.card V ≤ m →
      ∃ S : Set V, IsStable G S ∧
        ∀ v : V, v ∈ S ∨ ∃ s ∈ S, Relation.TransGen G.Adj v s := by
  classical
  intro m
  induction m with
  | zero =>
    intro V _ G hle
    have hemp : IsEmpty V := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hle)
    exact ⟨∅, fun u hu => False.elim hu, fun v => hemp.elim v⟩
  | succ m ih =>
    intro V _ G hle
    by_cases hne : Nonempty V
    · -- Pick a vertex `x` minimizing the size of its reachable set `R(x) = {y | x →* y}`.
      let reachSet : V → Finset V := fun x =>
        Finset.univ.filter fun y => Relation.ReflTransGen G.Adj x y
      have huniv_ne : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty
      rcases Finset.exists_min_image Finset.univ (fun x => (reachSet x).card) huniv_ne with
        ⟨x0, _, hx0_min⟩
      -- Any vertex `y` reachable from `x0` can reach `x0` back (since `R(y) ⊆ R(x0)` and
      -- `|R(x0)| ≤ |R(y)|` force `R(y) = R(x0)`, and `x0 ∈ R(x0)`).
      have hx0_sink : ∀ y : V, Relation.ReflTransGen G.Adj x0 y →
          Relation.ReflTransGen G.Adj y x0 := by
        intro y hxy
        have hsub : reachSet y ⊆ reachSet x0 := fun z hz => by
          simp only [reachSet, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          exact hxy.trans hz
        have heq : reachSet y = reachSet x0 :=
          Finset.eq_of_subset_of_card_le hsub (hx0_min y (Finset.mem_univ y))
        have hx0_mem : x0 ∈ reachSet y := by
          rw [heq]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ x0, Relation.ReflTransGen.refl⟩
        exact (Finset.mem_filter.mp hx0_mem).2
      -- Delete `x0` and all vertices that can reach `x0`.
      let W : Type := {v : V // ¬ Relation.ReflTransGen G.Adj v x0}
      let GW : Digraph W := { Adj := fun a b => G.Adj a.1 b.1 }
      have hcardW : Fintype.card W ≤ m := by
        have hlt : Fintype.card W < Fintype.card V := by
          have hcard_eq : Fintype.card W =
              (Finset.univ.filter fun v : V => ¬ Relation.ReflTransGen G.Adj v x0).card :=
            Fintype.card_subtype _
          rw [hcard_eq]
          have hssub : (Finset.univ.filter fun v : V => ¬ Relation.ReflTransGen G.Adj v x0) ⊂
              Finset.univ := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
            have hx0_in : x0 ∈ Finset.univ.filter fun v : V => ¬ Relation.ReflTransGen G.Adj v x0 := by
              rw [heq]; exact Finset.mem_univ x0
            exact (Finset.mem_filter.mp hx0_in).2 Relation.ReflTransGen.refl
          simpa using Finset.card_lt_card hssub
        omega
      rcases ih W GW hcardW with ⟨SW, hSW_st, hSW_reach⟩
      let S : Set V := insert x0 (Subtype.val '' SW)
      refine ⟨S, ?_, ?_⟩
      · intro u hu v hv huv hadj
        rcases hu with rfl | ⟨u', hu', rfl⟩ <;> rcases hv with rfl | ⟨v', hv', rfl⟩
        · exact huv rfl
        · exact v'.2 (hx0_sink v'.1 (Relation.ReflTransGen.single hadj))
        · exact u'.2 (Relation.ReflTransGen.single hadj)
        · exact hSW_st u' hu' v' hv' (fun h => huv (congrArg Subtype.val h)) hadj
      · intro v
        by_cases hvx0 : Relation.ReflTransGen G.Adj v x0
        · rcases Relation.reflTransGen_iff_eq_or_transGen.mp hvx0 with rfl | ht
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨x0, Or.inl rfl, ht⟩
        · rcases hSW_reach ⟨v, hvx0⟩ with hvS | ⟨s', hs', htrans⟩
          · exact Or.inl (Or.inr ⟨⟨v, hvx0⟩, hvS, rfl⟩)
          · refine Or.inr ⟨s'.1, Or.inr ⟨s', hs', rfl⟩, ?_⟩
            have hlift : ∀ {a b : W}, Relation.TransGen GW.Adj a b →
                Relation.TransGen G.Adj a.1 b.1 := by
              intro a b hab
              induction hab with
              | single h => exact Relation.TransGen.single h
              | tail _ h ih_t => exact ih_t.tail h
            exact hlift htrans
    · have hemp : IsEmpty V := not_nonempty_iff.mp hne
      exact ⟨∅, fun u hu => False.elim hu, fun v => hemp.elim v⟩

/-- Monochromatic arc-coloring discharge (`n = 1`): if all arcs of `G` receive the same color
`c₀ : Fin k`, a single stable set suffices. -/
private lemma monochromatic_case {V : Type} [Fintype V] (G : Digraph V) {k : ℕ}
    (col : V → V → Fin k) (c₀ : Fin k) (hmono : ∀ u v : V, G.Adj u v → col u v = c₀) :
    ∃ I : Fin 1 → Set V, (∀ i, IsStable G (I i)) ∧
      ∀ v : V, v ∈ (⋃ i, I i) ∨
        ∃ s ∈ (⋃ i, I i), ∃ c : Fin k,
          Relation.TransGen (fun x y => G.Adj x y ∧ col x y = c) v s := by
  rcases exists_path_kernel (Fintype.card V) V G le_rfl with ⟨S, hS_st, hS_reach⟩
  refine ⟨fun _ => S, fun _ => hS_st, fun v => ?_⟩
  rcases hS_reach v with hvS | ⟨s, hsS, htrans⟩
  · exact Or.inl (Set.mem_iUnion.mpr ⟨0, hvS⟩)
  · refine Or.inr ⟨s, Set.mem_iUnion.mpr ⟨0, hsS⟩, c₀, ?_⟩
    clear hsS
    induction htrans with
    | single hadj => exact Relation.TransGen.single ⟨hadj, hmono _ _ hadj⟩
    | tail _ hadj ih_t => exact ih_t.tail ⟨hadj, hmono _ _ hadj⟩

end

theorem main : H1 → H2 → OMA.R_opg_monochromatoc_reachability_in_arc_colored_digraphs_R3.H2 := by
  intro h1 h2 k hk3
  rcases h1 k hk3 with ⟨n₁, hn₁⟩
  rcases h2 k hk3 with ⟨n₂, hn₂⟩
  refine ⟨max (max n₁ n₂) 1, fun V _ G col => ?_⟩
  by_cases htwo_col : ∃ u₁ v₁ u₂ v₂ : V, G.Adj u₁ v₁ ∧ G.Adj u₂ v₂ ∧ col u₁ v₁ ≠ col u₂ v₂
  · by_cases hsemi : ∀ u v : V, u ≠ v → G.Adj u v ∨ G.Adj v u
    · exact stable_family_mono (le_trans (le_max_left n₁ n₂) (le_max_left _ 1))
        (hn₁ V G col hsemi htwo_col)
    · push Not at hsemi
      exact stable_family_mono (le_trans (le_max_right n₁ n₂) (le_max_left _ 1))
        (hn₂ V G col hsemi htwo_col)
  · have hc0 : ∃ c₀ : Fin k, ∀ u v : V, G.Adj u v → col u v = c₀ := by
      by_cases hex_arc : ∃ u₁ v₁ : V, G.Adj u₁ v₁
      · rcases hex_arc with ⟨u₁, v₁, huv₁⟩
        refine ⟨col u₁ v₁, fun u v huv => ?_⟩
        by_contra hne
        exact htwo_col ⟨u₁, v₁, u, v, huv₁, huv, fun h => hne h.symm⟩
      · refine ⟨⟨0, by omega⟩, fun u v huv => (hex_arc ⟨u, v, huv⟩).elim⟩
    rcases hc0 with ⟨c₀, hmono⟩
    exact stable_family_mono (le_max_right _ 1) (monochromatic_case G col c₀ hmono)

end OMA.R_opg_monochromatoc_reachability_in_arc_colored_digraphs_R3_H2_R1

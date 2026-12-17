import OMAReductions.R_wp_erdos_gyarfas_conjecture_on_cycles_with_power_of_two_lengths_in_cubic_graphs_R2

-- Credit: @longvvy

namespace ErdosGyarfasR2H1Aux

open SimpleGraph
open scoped Classical

private lemma degree_induce_eq_filter {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Set V) (x : U) :
    (G.induce U).degree x = ((G.neighborFinset x.1).filter (fun w => w ∈ U)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun (y : U) _ => y.1) ?_ ?_ ?_
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    exact ⟨hy, y.2⟩
  · intro y₁ _ y₂ _ h
    exact Subtype.ext h
  · intro w hw
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw
    refine ⟨⟨w, hw.2⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact hw.1

private lemma degree_induce_eq_of_closed {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Set V) (x : U)
    (hclosed : ∀ w, G.Adj x.1 w → w ∈ U) :
    (G.induce U).degree x = G.degree x.1 := by
  rw [degree_induce_eq_filter, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  rw [Finset.filter_eq_self]
  intro w hw
  exact hclosed w ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)

private lemma degree_induce_ge_sub_one {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Set V) (x : U) (c : V)
    (hclosed : ∀ w, G.Adj x.1 w → w ≠ c → w ∈ U) :
    G.degree x.1 - 1 ≤ (G.induce U).degree x := by
  rw [degree_induce_eq_filter, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : (G.neighborFinset x.1).erase c ⊆ (G.neighborFinset x.1).filter (fun w => w ∈ U) := by
    intro w hw
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    exact ⟨hw.2, hclosed w hw.2 hw.1⟩
  have h1 : (G.neighborFinset x.1).card - 1 ≤ ((G.neighborFinset x.1).erase c).card :=
    Finset.pred_card_le_card_erase
  exact h1.trans (Finset.card_le_card hsub)

private lemma card_filter_mono {α : Type} (s : Finset α) {p q : α → Prop}
    {dp : DecidablePred p} {dq : DecidablePred q} (h : ∀ x, p x → q x) :
    (@Finset.filter α p dp s).card ≤ (@Finset.filter α q dq s).card :=
  Finset.card_le_card fun x hx =>
    (@Finset.mem_filter α q dq s x).mpr
      ⟨((@Finset.mem_filter α p dp s x).mp hx).1, h x ((@Finset.mem_filter α p dp s x).mp hx).2⟩

end ErdosGyarfasR2H1Aux

open SimpleGraph ErdosGyarfasR2H1Aux
open scoped Classical

theorem OMA.solution :
    OMA.R_wp_erdos_gyarfas_conjecture_on_cycles_with_power_of_two_lengths_in_cubic_graphs_R2.H1 := by
  intro V _ G _ r ⟨hr2, hdeg3⟩ hcut
  push Not at hcut
  obtain ⟨c, hnotpre⟩ := hcut
  let H := G.induce {v : V | v ≠ c}
  have hex : ∃ a b : {v : V | v ≠ c}, ¬ H.Reachable a b := by
    by_contra hall
    push Not at hall
    exact hnotpre hall
  obtain ⟨a, b, hab⟩ := hex
  let A : Set V := {x : V | ∃ hx : x ≠ c, H.Reachable a ⟨x, hx⟩}
  let B : Set V := {x : V | ∃ hx : x ≠ c, ¬ H.Reachable a ⟨x, hx⟩}
  have haA : a.1 ∈ A := ⟨a.2, SimpleGraph.Reachable.refl a⟩
  have hbB : b.1 ∈ B := ⟨b.2, hab⟩
  have hcA : c ∉ A := fun ⟨hx, _⟩ => hx rfl
  have hcB : c ∉ B := fun ⟨hx, _⟩ => hx rfl
  have hAB_no_edge : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y := by
    intro x ⟨hx, hax⟩ y ⟨hy, hnay⟩ hxy
    have hadj : H.Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
    exact hnay (hax.trans hadj.reachable)
  have hBA_no_edge : ∀ x ∈ B, ∀ y ∈ A, ¬ G.Adj x y := by
    intro x hx y hy hxy
    exact hAB_no_edge y hy x hx ((G.adj_comm _ _).mp hxy)
  have hpart : ∀ x : V, x = c ∨ x ∈ A ∨ x ∈ B := by
    intro x
    by_cases hxc : x = c
    · exact Or.inl hxc
    · by_cases hreach : H.Reachable a ⟨x, hxc⟩
      · exact Or.inr (Or.inl ⟨hxc, hreach⟩)
      · exact Or.inr (Or.inr ⟨hxc, hreach⟩)
  -- Pick the side C ∈ {A, B} that does not contain r, with an outside witness `other ∉ C ∪ {c}`
  have hside : ∃ (C : Set V) (w₀ other : V),
      w₀ ∈ C ∧ other ∉ C ∧ other ≠ c ∧ c ∉ C ∧ r ∉ C ∧
      ∀ x ∈ C, ∀ y : V, G.Adj x y → y = c ∨ y ∈ C := by
    by_cases hrA : r ∈ A
    · refine ⟨B, b.1, a.1, hbB, ?_, a.2, hcB, ?_, ?_⟩
      · intro ⟨_, hna⟩; exact hna (SimpleGraph.Reachable.refl a)
      · intro ⟨_, hnr⟩; exact hnr hrA.2
      · intro x hx y hxy
        rcases hpart y with rfl | hyA | hyB
        · exact Or.inl rfl
        · exact False.elim (hBA_no_edge x hx y hyA hxy)
        · exact Or.inr hyB
    · refine ⟨A, a.1, b.1, haA, ?_, b.2, hcA, hrA, ?_⟩
      · intro ⟨_, hrb⟩; exact hab hrb
      · intro x hx y hxy
        rcases hpart y with rfl | hyA | hyB
        · exact Or.inl rfl
        · exact Or.inr hyA
        · exact False.elim (hAB_no_edge x hx y hyB hxy)
  obtain ⟨C, w₀, other, hw₀, hotherC, hotherc, hcC, hrC, hCclosed⟩ := hside
  let N : Finset V := (G.neighborFinset c).filter (fun w => w ∈ C)
  by_cases hN2 : 2 ≤ N.card
  · -- Case 3: c has at least 2 neighbors in C; take U = C ∪ {c}, s = c
    let U : Set V := C ∪ {c}
    refine ⟨U, ?_, ⟨c, Or.inr rfl⟩, ?_, ?_⟩
    · intro hU
      have hmem : other ∈ U := hU.symm ▸ Set.mem_univ other
      rcases hmem with h1 | h2
      · exact hotherC h1
      · exact hotherc h2
    · rw [degree_induce_eq_filter]
      dsimp only
      exact hN2.trans (card_filter_mono (G.neighborFinset c) fun _ hw => Or.inl hw)
    · intro v hv
      have hvc : v.1 ≠ c := fun heq => hv (Subtype.ext heq)
      have hvC : v.1 ∈ C := by
        rcases v.2 with h1 | h2
        · exact h1
        · exact False.elim (hvc h2)
      have hvr : v.1 ≠ r := fun heq => hrC (heq ▸ hvC)
      rw [degree_induce_eq_of_closed G U v]
      · exact hdeg3 v.1 hvr
      · intro w hvw
        rcases hCclosed v.1 hvC w hvw with rfl | hwC
        · exact Or.inr rfl
        · exact Or.inl hwC
  · by_cases hN0 : N.card = 0
    · -- Case 1: c has no neighbors in C; take U = C, s = w₀
      refine ⟨C, ?_, ⟨w₀, hw₀⟩, ?_, ?_⟩
      · intro hC
        exact hcC (hC.symm ▸ Set.mem_univ c)
      · have hw₀r : w₀ ≠ r := fun heq => hrC (heq ▸ hw₀)
        rw [degree_induce_eq_of_closed G C ⟨w₀, hw₀⟩]
        · exact (by omega : 2 ≤ 3).trans (hdeg3 w₀ hw₀r)
        · intro w hvw
          rcases hCclosed w₀ hw₀ w hvw with rfl | hwC
          · have hmem : w₀ ∈ N := by
              rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
              exact ⟨(G.adj_comm _ _).mp hvw, hw₀⟩
            have hpos : 0 < N.card := Finset.card_pos.mpr ⟨w₀, hmem⟩
            omega
          · exact hwC
      · intro v _
        have hvr : v.1 ≠ r := fun heq => hrC (heq ▸ v.2)
        rw [degree_induce_eq_of_closed G C v]
        · exact hdeg3 v.1 hvr
        · intro w hvw
          rcases hCclosed v.1 v.2 w hvw with rfl | hwC
          · have hmem : v.1 ∈ N := by
              rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
              exact ⟨(G.adj_comm _ _).mp hvw, v.2⟩
            have hpos : 0 < N.card := Finset.card_pos.mpr ⟨v.1, hmem⟩
            omega
          · exact hwC
    · -- Case 2: c has a unique neighbor u in C; take U = C, s = u
      have hN1 : N.card = 1 := by omega
      obtain ⟨u, huEq⟩ := Finset.card_eq_one.mp hN1
      have huN : u ∈ N := huEq ▸ Finset.mem_singleton_self u
      have huC : u ∈ C := (Finset.mem_filter.mp huN).2
      have hur : u ≠ r := fun heq => hrC (heq ▸ huC)
      refine ⟨C, ?_, ⟨u, huC⟩, ?_, ?_⟩
      · intro hC
        exact hcC (hC.symm ▸ Set.mem_univ c)
      · have hge := degree_induce_ge_sub_one G C ⟨u, huC⟩ c (fun w huw hwc =>
          (hCclosed u huC w huw).resolve_left hwc)
        dsimp only at hge
        have h3 := hdeg3 u hur
        omega
      · intro v hv
        have hvu : v.1 ≠ u := fun heq => hv (Subtype.ext heq)
        have hvr : v.1 ≠ r := fun heq => hrC (heq ▸ v.2)
        rw [degree_induce_eq_of_closed G C v]
        · exact hdeg3 v.1 hvr
        · intro w hvw
          rcases hCclosed v.1 v.2 w hvw with rfl | hwC
          · have hmem : v.1 ∈ N := by
              rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
              exact ⟨(G.adj_comm _ _).mp hvw, v.2⟩
            rw [huEq, Finset.mem_singleton] at hmem
            exact False.elim (hvu hmem)
          · exact hwC

import OMAReductions.R_mse_4740065_R1

-- Step mse-4740065.R1.H1: hypothesis H1 of reduction mse-4740065.R1
-- An srg(99,14,1,2): lambda = 1 gives a unique triangle on each edge, mu = 2 is the second clause.

open SimpleGraph in
theorem OMA.solution : OMA.R_mse_4740065_R1.H1 := by
  classical
  intro G _ hG
  have key : ∀ a b : Fin 99, G.Adj a b → ∀ s : Finset (Fin 99), G.IsNClique 3 s → a ∈ s → b ∈ s →
      s ⊆ {a, b} ∪ (G.commonNeighbors a b).toFinset := by
    intro a b _ s hs ha hb x hx
    by_cases hxa : x = a
    · simp [hxa]
    by_cases hxb : x = b
    · simp [hxb]
    have h1 : G.Adj a x := hs.isClique ha hx (Ne.symm hxa)
    have h2 : G.Adj b x := hs.isClique hb hx (Ne.symm hxb)
    simp [mem_commonNeighbors, h1, h2]
  have cardU : ∀ a b : Fin 99, G.Adj a b →
      ({a, b} ∪ (G.commonNeighbors a b).toFinset).card ≤ 3 := by
    intro a b hab
    have hc : (G.commonNeighbors a b).toFinset.card = 1 := by
      rw [Set.toFinset_card]; exact hG.of_adj a b hab
    have h2 : ({a, b} : Finset (Fin 99)).card ≤ 2 := Finset.card_le_two
    have := Finset.card_union_le ({a, b} : Finset (Fin 99)) (G.commonNeighbors a b).toFinset
    omega
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro s hs t ht hst a ha b hb
    by_contra hab
    have hs' : G.IsNClique 3 s := hs
    have ht' : G.IsNClique 3 t := ht
    have hadj : G.Adj a b := hs'.isClique ha.1 hb.1 hab
    have e1 := Finset.eq_of_subset_of_card_le (key a b hadj s hs' ha.1 hb.1)
      (by rw [hs'.card_eq]; exact cardU a b hadj)
    have e2 := Finset.eq_of_subset_of_card_le (key a b hadj t ht' ha.2 hb.2)
      (by rw [ht'.card_eq]; exact cardU a b hadj)
    exact hst (e1.trans e2.symm)
  · intro x y hxy
    have hc : Fintype.card (G.commonNeighbors x y) = 1 := hG.of_adj x y hxy
    obtain ⟨⟨c, hcm⟩⟩ : Nonempty (G.commonNeighbors x y) := by
      rw [← Fintype.card_pos_iff]; omega
    rw [mem_commonNeighbors] at hcm
    refine ⟨{x, y, c}, ?_, by simp, by simp⟩
    rw [is3Clique_triple_iff]
    exact ⟨hxy, hcm.1, hcm.2⟩
  · intro i j hij hnadj
    have h := hG.of_not_adj hij hnadj
    rw [← h, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    rfl

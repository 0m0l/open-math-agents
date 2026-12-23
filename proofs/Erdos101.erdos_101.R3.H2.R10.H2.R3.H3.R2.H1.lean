import OMAReductions.R_Erdos101_erdos_101_R3_H2_R10_H2_R3_H3_R2

open scoped Classical in
lemma prune {α β : Type*} (r : α → β → Prop) (n k : ℕ) (S : Finset α) (F : Finset β)
    (h : n * S.card ≤ k * F.card) (hne : 0 < F.card) :
    ∃ G ⊆ F, G.Nonempty ∧ ∀ p ∈ S, 0 < (G.filter (r p)).card → n ≤ k * (G.filter (r p)).card := by
  refine (em _).elim (fun g => ⟨F, subset_rfl, Finset.card_pos.1 hne, g⟩) fun g => ?_
  push_neg at g
  obtain ⟨p, hp, -, small⟩ := g
  rw [← Finset.card_erase_add_one hp, ← F.card_filter_add_card_filter_not (r p)] at h
  obtain ⟨G, hG, ne, deg⟩ := prune r n k (S.erase p) (F.filter (¬r p ·)) (by linarith) (by nlinarith)
  refine ⟨G, hG.trans (Finset.filter_subset ..), ne, fun q hq d => ?_⟩
  by_cases e : q = p <;> simp_all [Finset.subset_iff]
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem hp

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R3_H3_R2.H1 := by
  exact fun T F k hT h => prune (· ∈ ·) _ k T F (by nlinarith) (by nlinarith)

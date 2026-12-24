import OMAReductions.R_opg_splitting_a_digraph_with_minimum_outdegree_constraints_R2
import Mathlib

open Finset

theorem OMA.solution : OMA.R_opg_splitting_a_digraph_with_minimum_outdegree_constraints_R2.H2 := by
  classical
  intro h d
  induction d using Nat.strong_induction_on with | _ d ih =>
  obtain ⟨s, h0, hd, hs⟩ : ∃ s, 0 < s ∧ d ≤ s * s ∧ (s = 2 ∨ s < d) := by
    by_cases h : d ≤ 4
    · exact ⟨2, by omega⟩
    · exact ⟨d - 1, by omega, by cases d <;> simp; nlinarith, by omega⟩
  obtain ⟨f, H⟩ := hs.elim (· ▸ h) (ih s)
  refine ⟨f * f, fun V _ _ _ D _ _ hD => ?_⟩
  have e v : Fin f × Fin f ↪ {w // D.Adj v w} := (Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_subtype] using hD v)).some
  let N : V ⊕ V × Fin f → Fin f → V ⊕ V × Fin f := Sum.elim (fun v j => .inr (v, j)) fun p l => .inl (e p.1 (p.2, l))
  have K x (S : Finset (V ⊕ V × Fin f)) : #{y ∈ S | ∃ j, N x j = y} = #{j | N x j ∈ S} := by
    rw [← card_image_of_injective (f := N x)]
    · congr
      grind
    · cases x <;> intro a b <;> simp [N, Subtype.val_inj]
  have T (S : Finset (V ⊕ V × Fin f)) (hS : S.Nonempty) (h : ∀ x ∈ S, s ≤ #{y ∈ S | ∃ j, N x j = y}) : ({v | .inl v ∈ S} : Finset V).Nonempty ∧ ∀ v ∈ ({v | .inl v ∈ S} : Finset V), d ≤ #{w ∈ ({v | .inl v ∈ S} : Finset V) | D.Adj v w} := by
    simp only [K] at h
    constructor
    · obtain ⟨v | p, hv⟩ := hS
      · exact ⟨v, by simpa⟩
      · obtain ⟨j, hj⟩ := card_pos.1 (h0.trans_le (h _ hv))
        exact ⟨_, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hj).2⟩⟩
    · intro v hv
      refine hd.trans <| (Nat.mul_le_mul_right s (h (.inl v) (by simpa using hv))).trans <| (card_nsmul_le_sum _ (fun j => #{l | N (.inr (v, j)) l ∈ S}) s fun j hj => h _ (mem_filter.1 hj).2).trans ?_
      rw [← card_sigma]
      apply card_le_card_of_injOn fun p => (e v (p.1, p.2)).1
      · rintro ⟨j, l⟩ hp
        simp at hp ⊢
        exact ⟨hp.2, (e v (j, l)).2⟩
      · rintro ⟨j, l⟩ _ ⟨j', l'⟩ _ hp
        simpa [Subtype.val_inj] using hp
  obtain ⟨A, a, b, c, g⟩ := H (V ⊕ V × Fin f) ⟨fun x y => ∃ j, N x j = y⟩ (by simp [N]) fun v => by simpa using (K v univ).ge
  have := T Aᶜ b g
  simp only [mem_compl, ← compl_filter] at this
  exact ⟨_, (T A a c).1, this.1, (T A a c).2, by simpa using this.2⟩

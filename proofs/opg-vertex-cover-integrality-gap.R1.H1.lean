import OMAReductions.R_opg_vertex_cover_integrality_gap_R1

open OMA.S_opg_vertex_cover_integrality_gap

-- Take G = H = the empty graph: Duplicator copies Spoiler (diagonal positions), and vc of the empty graph is 0.
theorem oma_root_solution : type_of% @OMA.S_opg_vertex_cover_integrality_gap.main :=
  fun _ _ => ⟨1, one_pos, 0, fun _ _ => ⟨⊥, ⊥,
    ⟨{p | ∀ i a b, p i = some (a, b) → a = b}, by simp, by grind [PartialIso],
      fun _ _ _ => ⟨.refl _, by grind [Function.update]⟩⟩,
    by simp [vc, Nat.sInf_eq_zero.2]⟩⟩

-- Adapted from the Apache-2.0 merged proof proofs/opg-vertex-cover-integrality-gap.lean (its credit lines are kept above).

theorem OMA.solution : OMA.R_opg_vertex_cover_integrality_gap_R1.H1 := by
  have h := oma_root_solution
  unfold OMA.R_opg_vertex_cover_integrality_gap_R1.H1
  intro ε hε _
  obtain ⟨δ, hδ, N, hN⟩ := h ε hε
  exact ⟨δ, hδ, N, fun m hm => ⟨m, le_rfl, by omega, hN m hm⟩⟩

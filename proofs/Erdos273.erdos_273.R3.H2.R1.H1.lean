import OMAReductions.R_Erdos273_erdos_273_R3_H2_R1

theorem OMA.solution : OMA.R_Erdos273_erdos_273_R3_H2_R1.H1 := by
  classical
  intro X T r hr hsize
  obtain ⟨R, hR, hcard⟩ := Finset.exists_subset_card_eq hr
  let P := T \ R
  have capacity : Fintype.card X ≤ Fintype.card (P ⊕ Bool) := by
    simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_bool, P,
      Finset.card_sdiff_of_subset hR, hcard]
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le capacity
  rcases X.eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
  · exact ⟨R, 0, 0, fun _ => 0, hR, hcard, by simp [he]⟩
  letI : Nonempty X := ⟨⟨x₀, hx₀⟩⟩
  let g : (P ⊕ Bool) → X := Function.invFun f
  refine ⟨R, g (.inr false), g (.inr true),
    fun p => if hp : p ∈ P then (g (.inl ⟨p, hp⟩)).val else 0, hR, hcard, ?_⟩
  intro x hx
  have hg : (g (f ⟨x, hx⟩)).val = x :=
    congrArg Subtype.val (Function.leftInverse_invFun f.injective ⟨x, hx⟩)
  cases h : f ⟨x, hx⟩ with
  | inl p =>
    rw [h] at hg
    exact Or.inr (Or.inr ⟨p.val, p.property, by simpa only [dif_pos p.property] using hg⟩)
  | inr b =>
    rw [h] at hg
    cases b
    · exact Or.inl hg.symm
    · exact Or.inr (Or.inl hg.symm)

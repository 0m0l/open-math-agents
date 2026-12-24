import OMAReductions.R_OeisA214497_conjecture_R1_H2_R1

-- Step OeisA214497.conjecture.R1.H2.R1.H2: hypothesis H2 of reduction OeisA214497.conjecture.R1.H2.R1
-- Credit: @csjune

private lemma list_find?_isSome {α : Type} (p : α → Bool) (xs : List α) :
    (xs.find? p).isSome = true ↔ ∃ x ∈ xs, p x = true := by
  induction xs with
  | nil => simp [List.find?]
  | cons a xs ih =>
    cases h : p a with
    | false =>
      simp only [List.find?, h]
      rw [ih]
      constructor
      · rintro ⟨x, hx, hp⟩
        exact ⟨x, List.mem_cons_of_mem a hx, hp⟩
      · rintro ⟨x, hx, hp⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · simp [h] at hp
        · exact ⟨x, hx, hp⟩
    | true =>
      simp [List.find?, h]

theorem OMA.solution : OMA.R_OeisA214497_conjecture_R1_H2_R1.H2 := by
  intro n m hm0 hm3 hp1 hp2
  change (OeisA214497.a n).isSome = true
  unfold OeisA214497.a
  rw [list_find?_isSome]
  refine ⟨3 ^ n - m, List.mem_range.mpr ?_, ?_⟩
  · have h3 : 0 < 3 ^ n := pow_pos (by decide) n
    omega
  · simp [Nat.sub_sub_self hm3, hp1, hp2]

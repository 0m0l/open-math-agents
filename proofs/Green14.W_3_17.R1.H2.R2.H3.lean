import OMAReductions.R_Green14_W_3_17_R1_H2_R2

-- Credit: @vavo

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2.H3 := by
  intro c h
  have t0_1 : ¬ (c 134 = true ∧ c 135 = true ∧ c 136 = true) := h 134 1 (by decide) (by decide)
  have t5_1 : ¬ (c 139 = true ∧ c 140 = true ∧ c 141 = true) := h 139 1 (by decide) (by decide)
  have t3_2 : ¬ (c 137 = true ∧ c 139 = true ∧ c 141 = true) := h 137 2 (by decide) (by decide)
  have t2_1 : ¬ (c 136 = true ∧ c 137 = true ∧ c 138 = true) := h 136 1 (by decide) (by decide)
  have t2_2 : ¬ (c 136 = true ∧ c 138 = true ∧ c 140 = true) := h 136 2 (by decide) (by decide)
  have t1_3 : ¬ (c 135 = true ∧ c 138 = true ∧ c 141 = true) := h 135 3 (by decide) (by decide)
  have t2_3 : ¬ (c 136 = true ∧ c 139 = true ∧ c 142 = true) := h 136 3 (by decide) (by decide)
  have t6_1 : ¬ (c 140 = true ∧ c 141 = true ∧ c 142 = true) := h 140 1 (by decide) (by decide)
  have t1_1 : ¬ (c 135 = true ∧ c 136 = true ∧ c 137 = true) := h 135 1 (by decide) (by decide)
  have t7_1 : ¬ (c 141 = true ∧ c 142 = true ∧ c 143 = true) := h 141 1 (by decide) (by decide)
  have t0_4 : ¬ (c 134 = true ∧ c 138 = true ∧ c 142 = true) := h 134 4 (by decide) (by decide)
  have t1_4 : ¬ (c 135 = true ∧ c 139 = true ∧ c 143 = true) := h 135 4 (by decide) (by decide)
  clear h
  by_cases e0 : c 138 = c 139
  · refine ⟨0,by decide,e0,?_,?_,?_,?_⟩
    · intro j hj; omega
    all_goals simp only [Nat.reduceSub, Nat.reduceLT] <;> grind (splits := 30) only
  by_cases e1 : c 137 = c 140
  · refine ⟨1,by decide,e1,?_,?_,?_,?_⟩
    · intro j hj
      have : j = 0 := by omega
      rcases this with rfl
      · exact e0
    all_goals simp only [Nat.reduceSub, Nat.reduceLT] <;> grind (splits := 30) only
  by_cases e2 : c 136 = c 141
  · refine ⟨2,by decide,e2,?_,?_,?_,?_⟩
    · intro j hj
      have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl|rfl
      · exact e0
      · exact e1
    all_goals simp only [Nat.reduceSub, Nat.reduceLT] <;> grind (splits := 30) only
  by_cases e3 : c 135 = c 142
  · refine ⟨3,by decide,e3,?_,?_,?_,?_⟩
    · intro j hj
      have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases this with rfl|rfl|rfl
      · exact e0
      · exact e1
      · exact e2
    all_goals simp only [Nat.reduceSub, Nat.reduceLT] <;> grind (splits := 30) only
  by_cases e4 : c 134 = c 143
  · refine ⟨4,by decide,e4,?_,?_,?_,?_⟩
    · intro j hj
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases this with rfl|rfl|rfl|rfl
      · exact e0
      · exact e1
      · exact e2
      · exact e3
    all_goals simp only [Nat.reduceSub, Nat.reduceLT] <;> grind (splits := 30) only
  grind (splits := 30) only

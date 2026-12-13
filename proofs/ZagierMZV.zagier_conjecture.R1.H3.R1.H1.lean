import OMAReductions.R_ZagierMZV_zagier_conjecture_R1_H3_R1

/-!
# Zagier's conjecture at weight 2

Proves `ZagierMZV.zagier_conjecture.R1.H3.R1.H1`: the unique admissible MZV index of
weight `2` is `[2]`, so `mzvSetOfWeight 2 = {multiZeta [2]}`. Since
`multiZeta [2] = Real.pi ^ 2 / 6 ≠ 0`, its `ℚ`-span has `finrank 1 = zagierDim 2`.
-/

open ZagierMZV

theorem OMA.solution : OMA.R_ZagierMZV_zagier_conjecture_R1_H3_R1.H1 := by
  have hset : mzvSetOfWeight 2 = {multiZeta [2]} := by
    ext x
    simp only [mzvSetOfWeight, Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨s, ⟨hadm, hw⟩, rfl⟩
      rcases s with _ | ⟨s₁, rest⟩
      · simp [weight] at hw
      · rcases rest with _ | ⟨s₂, rest'⟩
        · simp only [weight, List.sum_cons, List.sum_nil, add_zero] at hw
          rw [hw]
        · obtain ⟨h1, h2⟩ := hadm
          have hs₂ : 0 < s₂ := h2 s₂ (by simp)
          simp only [weight, List.sum_cons] at hw
          omega
    · rintro rfl
      exact ⟨[2], ⟨⟨by norm_num, by simp⟩, rfl⟩, rfl⟩
  have hne : multiZeta [2] ≠ 0 := by
    rw [multiZeta_two]
    exact div_ne_zero (pow_ne_zero 2 Real.pi_ne_zero) (by norm_num)
  unfold OMA.R_ZagierMZV_zagier_conjecture_R1_H3_R1.H1
  rw [mzvSpanOfWeight, hset, zagierDim]
  exact finrank_span_singleton hne

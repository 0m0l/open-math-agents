import OMAReductions.R_oeis_a255999_R1

-- Agent: codex
-- Model: gpt-6.2-astra

open OMA.S_oeis_a255999 in
theorem OMA.solution : OMA.R_oeis_a255999_R1.H1 := by
  have hnxt : ∀ x y : ℤ, (x ≤ -2 ∨ 2 ≤ x ∨ y ≤ -2 ∨ 2 ≤ y) →
      ((nextPosition x y).1 ≤ -2 ∨ 2 ≤ (nextPosition x y).1 ∨
       (nextPosition x y).2 ≤ -2 ∨ 2 ≤ (nextPosition x y).2) := by
    intro x y h
    unfold nextPosition
    split_ifs <;> dsimp <;> omega
  have hfar : ∀ m : ℕ, (position (m+9)).1 ≤ -2 ∨ 2 ≤ (position (m+9)).1 ∨
      (position (m+9)).2 ≤ -2 ∨ 2 ≤ (position (m+9)).2 := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      change (nextPosition (position (m+9)).1 (position (m+9)).2).1 ≤ -2 ∨
        2 ≤ (nextPosition (position (m+9)).1 (position (m+9)).2).1 ∨
        (nextPosition (position (m+9)).1 (position (m+9)).2).2 ≤ -2 ∨
        2 ≤ (nextPosition (position (m+9)).1 (position (m+9)).2).2
      exact hnxt _ _ ih
  intro n hn hadj
  by_cases hn' : n < 9
  · have h : n = 2 ∨ n = 4 ∨ n = 6 ∨ n = 8 := by unfold IsSeed at hn; omega
    rcases h with rfl | rfl | rfl | rfl
    all_goals unfold Adjacent at hadj; revert hadj; decide
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = m+9 := ⟨n-9, by omega⟩
    subst n
    have hf := hfar m
    change ((0 - (position (m+9)).1).natAbs + (0 - (position (m+9)).2).natAbs = 1) at hadj
    simp only [zero_sub, Int.natAbs_neg] at hadj
    omega


import OMAStatements.S_mo_139639
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_139639.main := by
  intro a c b₁ b₂ b₃ b₄ hac
  dsimp only
  constructor
  · rintro ⟨x, y, h1, h2, h3, h4⟩
    have hx : min ((b₄ - b₁) / (a - c)) ((b₃ - b₂) / (a - c)) < (x : ℝ) ∧
        (x : ℝ) < max ((b₄ - b₁) / (a - c)) ((b₃ - b₂) / (a - c)) := by
      rcases lt_or_gt_of_ne hac with h | h
      · have hn : a - c < 0 := sub_neg.2 h
        have hl : (x : ℝ) < (b₄ - b₁) / (a - c) := by
          rw [lt_div_iff_of_neg hn]; nlinarith
        have hu : (b₃ - b₂) / (a - c) < (x : ℝ) := by
          rw [div_lt_iff_of_neg hn]; nlinarith
        exact ⟨lt_of_le_of_lt (min_le_right _ _) hu, lt_of_lt_of_le hl (le_max_left _ _)⟩
      · have hp : 0 < a - c := sub_pos.2 h
        have hl : (b₄ - b₁) / (a - c) < (x : ℝ) := by
          rw [div_lt_iff₀ hp]; nlinarith
        have hu : (x : ℝ) < (b₃ - b₂) / (a - c) := by
          rw [lt_div_iff₀ hp]; nlinarith
        exact ⟨lt_of_le_of_lt (min_le_left _ _) hl, lt_of_lt_of_le hu (le_max_right _ _)⟩
    refine ⟨x, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      constructor
      · have := Int.floor_lt.2 hx.1
        omega
      · have := Int.lt_ceil.2 hx.2
        omega
    · have hy : ⌊max (a * (x : ℝ) + b₂) (c * x + b₄)⌋ < y := Int.floor_lt.2 (max_lt h2 h4)
      have hy' : ((⌊max (a * (x : ℝ) + b₂) (c * x + b₄)⌋ + 1 : ℤ) : ℝ) ≤ (y : ℝ) := by
        exact_mod_cast hy
      exact lt_of_le_of_lt hy' (lt_min h1 h3)
  · rintro ⟨x, -, h⟩
    refine ⟨x, ⌊max (a * (x : ℝ) + b₂) (c * x + b₄)⌋ + 1, ?_⟩
    have hm : max (a * (x : ℝ) + b₂) (c * x + b₄) <
        ((⌊max (a * (x : ℝ) + b₂) (c * x + b₄)⌋ + 1 : ℤ) : ℝ) := by
      push_cast; exact Int.lt_floor_add_one _
    rw [lt_min_iff] at h
    rw [max_lt_iff] at hm
    exact ⟨h.1, hm.1, h.2, hm.2⟩

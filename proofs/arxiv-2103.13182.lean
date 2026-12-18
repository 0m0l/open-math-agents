import OMAStatements.S_arxiv_2103_13182
import Mathlib
open OMA.S_arxiv_2103_13182 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_13182.main := by
  intro d hd
  refine ⟨fun k => ?_, ?_, fun k hk1 hk2 => ?_⟩
  · rcases Int.even_or_odd (d + k) with ⟨t, ht⟩ | ⟨t, ht⟩
    · refine ⟨t * (d - k + 1), ?_⟩
      have : (d : ℚ) + k = t + t := by exact_mod_cast ht
      simp only [bound]; push_cast; rw [this]; ring
    · refine ⟨(2 * t + 1) * (d - t), ?_⟩
      have : (d : ℚ) + k = 2 * t + 1 := by exact_mod_cast ht
      have hk : (k : ℚ) = 2 * t + 1 - d := by linarith
      simp only [bound]; push_cast; rw [hk]; ring
  · intro a ha b hb hab
    simp only [bound]
    rw [div_lt_div_iff_of_pos_right (by norm_num)]
    have h1 : (1 : ℚ) ≤ a := by exact_mod_cast ha.1
    have h2 : (a : ℚ) < b := by exact_mod_cast hab
    nlinarith
  · simp only [bound]
    push_cast
    have hd' : (4 : ℚ) ≤ d := by exact_mod_cast hd
    have hk1' : (2 : ℚ) ≤ k := by exact_mod_cast hk1
    have hpos : (0 : ℚ) < d + k - 2 := by linarith
    rw [div_le_iff₀ hpos]
    nlinarith [mul_nonneg hpos.le (show (0 : ℚ) ≤ k - 1 by linarith)]

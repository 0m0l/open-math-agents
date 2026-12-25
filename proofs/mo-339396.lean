import OMAStatements.S_mo_339396
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_339396.main := by
  intro H _ _ T _ hpos
  have key : ∀ x : H, ‖x‖ ≤ ‖T x + x‖ := by
    intro x
    have h1 : ‖x‖ ^ 2 ≤ (inner ℂ x (T x + x)).re := by
      rw [inner_add_right, Complex.add_re]
      have h3 : (inner ℂ x x).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
      have := hpos x
      linarith
    have h2 : (inner ℂ x (T x + x)).re ≤ ‖x‖ * ‖T x + x‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm x _)
    rcases eq_or_lt_of_le (norm_nonneg x) with h | h
    · rw [← h]; exact norm_nonneg _
    · nlinarith
  refine ⟨key, ?_⟩
  intro x y hxy
  have h := key (x - y)
  simp only at hxy
  rw [map_sub, show T x - T y + (x - y) = (T x + x) - (T y + y) by abel, hxy, sub_self,
    norm_zero] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

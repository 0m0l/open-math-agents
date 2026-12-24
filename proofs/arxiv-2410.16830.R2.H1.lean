import OMAReductions.R_arxiv_2410_16830_R2
import Mathlib

open Filter MeasureTheory Finset
open scoped Topology

private theorem above (n : ℕ) (b q : ℝ) (hn : 1 < (n:ℝ))
    (h : (n:ℝ)^q ≤ b) :
    q/2 ≤ Real.log (max 1 b) / (2 * Real.log (n:ℝ)) := by
  have hp : (0:ℝ) < n := by linarith
  have hl := Real.log_pos hn
  have ht := Real.log_le_log (by positivity) (h.trans (le_max_right 1 b))
  rw [Real.log_rpow hp] at ht
  apply (le_div_iff₀ (by positivity)).mpr
  linarith

private theorem below (n : ℕ) (b q : ℝ) (hn : 1 < (n:ℝ))
    (hq : 0 ≤ q) (h : b ≤ (n:ℝ)^q) :
    Real.log (max 1 b) / (2 * Real.log (n:ℝ)) ≤ q/2 := by
  have hp : (0:ℝ) < n := by linarith
  have hl := Real.log_pos hn
  have ht := Real.log_le_log (by positivity)
    (max_le (Real.one_le_rpow hn.le hq) h)
  rw [Real.log_rpow hp] at ht
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

theorem OMA.solution : OMA.R_arxiv_2410_16830_R2.H1 := by
  intro β
  have large : ∀ᶠ n : ℕ in atTop, 1 < (n:ℝ) := by
    filter_upwards [eventually_gt_atTop 1] with n hn
    exact_mod_cast hn
  refine ⟨?_,?_,?_⟩
  · intro hb ε he
    filter_upwards [hb ε he,large] with n h hn
    have hu := below n _ _ hn (by linarith) h
    exact ⟨le_max_of_le_right (le_min (by linarith) (by linarith)),
      max_le (by linarith) (min_le_of_left_le (by linarith))⟩
  · intro γ hg hk ha hb ε he
    filter_upwards [ha ε he,hb ε he,large] with n hl h hn
    have hu := below n _ _ hn (by linarith) h
    have hd := above n _ _ hn hl
    exact ⟨le_max_of_le_right (le_min (by linarith) (by linarith)),
      max_le (by linarith) (min_le_of_right_le (by linarith))⟩
  · intro ha ε he
    filter_upwards [ha ε he,large] with n h hn
    have hd := above n _ _ hn h
    exact ⟨le_max_of_le_left (by linarith),
      max_le (by linarith) (min_le_of_right_le (by linarith))⟩

import OMAReductions.R_Erdos933_erdos_933_R2
import Mathlib

/-! For `n ≥ 2`, `C n log n < X n` gives `C < X n / (n log n)`; frequently exceeding every real
`C` forces the `EReal` limsup to be `⊤`. -/

open Filter in
theorem OMA.solution : OMA.R_Erdos933_erdos_933_R2.H3 := by
  intro h
  rw [EReal.eq_top_iff_forall_lt]
  intro y
  have h2 : ∀ᶠ n : ℕ in atTop, 2 ≤ n := Filter.eventually_ge_atTop 2
  have hfr : ∃ᶠ n : ℕ in atTop, (((y + 1 : ℝ)) : EReal) ≤
      ((((2 ^ Erdos933.k n * 3 ^ Erdos933.l n : ℕ) : ℝ) / ((n : ℝ) * Real.log (n : ℝ)) : ℝ) : EReal) := by
    refine ((h (y + 1)).and_eventually h2).mono fun n ⟨hlt, hn⟩ => ?_
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hL : 0 < Real.log n := Real.log_pos (by linarith)
    have hpos : 0 < (n : ℝ) * Real.log n := by positivity
    rw [EReal.coe_le_coe_iff, le_div_iff₀ hpos]
    push_cast at hlt ⊢
    linarith
  have := Filter.le_limsup_of_frequently_le hfr
  calc (y : EReal) < ((y + 1 : ℝ) : EReal) := by exact_mod_cast (by linarith : y < y + 1)
    _ ≤ _ := this

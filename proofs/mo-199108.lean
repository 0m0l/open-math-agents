import OMAStatements.S_mo_199108
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_199108 in
theorem OMA.S_mo_199108.lower_zero (k : ℕ) (t : ℝ) (ht : 0 < t) :
    lower k k 0 t = 0 := by
  unfold lower
  apply Finset.sum_eq_zero
  intro i _
  rw [if_neg]
  push_cast
  have : (0 : ℝ) ≤ (i : ℝ) / k := by positivity
  rw [zero_div, zero_sub]
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_199108.main) := by
  rintro ⟨f, h1, h2⟩
  obtain ⟨k, hk, t, ht, hlt⟩ := h2 1 1 0 one_pos le_rfl (Nat.zero_le _) (1 / 4) (by norm_num)
  have hb := (h1 (k * 1) (k * 1) (k * 0) (by simpa using hk) le_rfl (Nat.zero_le _) t ht).2
  simp only [mul_one, mul_zero] at hb hlt
  rw [OMA.S_mo_199108.lower_zero k t ht] at hb
  linarith

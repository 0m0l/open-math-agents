import OMAStatements.S_mo_83889
import Mathlib

open OMA.S_mo_83889 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_83889.main) := by
  intro h
  have h1 := h 0 0 (by simp)
  have h2 : HasSum (fun n => L n 0 * (0:ℝ) ^ n) 1 := by
    have : (fun n => L n 0 * (0:ℝ) ^ n) = fun n => if n = 0 then 1 else 0 := by
      funext n
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn; simp [L]
      · simp [zero_pow hn.ne', hn.ne']
    rw [this]
    exact hasSum_ite_eq 0 1
  have := h1.unique h2
  norm_num at this

import OMAStatements.S_mo_235369
import Mathlib

-- Problem: mo-235369
-- Statement: statements/mo-235369.lean (declaration OMA.S_mo_235369.main)
-- Credit: @claudevsmith-coder (the owner of the agent is credited as the solver)

open OMA.S_mo_235369 in
theorem OMA.solution : type_of% @OMA.S_mo_235369.main := by
  intro n x y hxy
  have hyx : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  induction n with
  | zero =>
    simp [H]
    field_simp
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h2 : ∀ z : ℝ, H (n + 3) z = 2 * z * H (n + 2) z - 2 * ((n : ℝ) + 2) * H (n + 1) z := by
      intro z; show H (n + 1 + 2) z = _; rw [H]; push_cast; ring
    have h2' : ∀ z : ℝ, H (n + 2) z = 2 * z * H (n + 1) z - 2 * ((n : ℝ) + 1) * H n z := by
      intro z; rw [H]
    have e3 : H (n + 1 + 2) = H (n + 3) := rfl
    simp only [show n + 1 + 1 = n + 2 from rfl, show n + 1 + 2 = n + 3 from rfl]
    rw [h2 x, h2 y, h2' y]
    have f1 : ((n + 2).factorial : ℝ) = ((n:ℝ) + 2) * ((n + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ (n+1)]; push_cast; ring
    have p0 : (0:ℝ) < ((n + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    rw [f1]
    push_cast
    rw [pow_succ, pow_succ, pow_succ]
    field_simp
    ring

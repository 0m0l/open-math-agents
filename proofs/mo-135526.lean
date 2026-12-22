-- Upstream: statements/mo-135526.lean (declaration OMA.S_mo_135526.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_135526
import Mathlib

open OMA.S_mo_135526

theorem OMA.solution : type_of% @OMA.S_mo_135526.main := by
  intro n x y
  induction n with
  | zero => simp [hermitePoly]; ring
  | succ n ih =>
    have e : ∀ z : ℝ, hermitePoly (n + 2) z =
        2 * z * hermitePoly (n + 1) z - 2 * ((n + 1 : ℕ) : ℝ) * hermitePoly n z := fun z => rfl
    rw [Finset.sum_range_succ, mul_add, ih, e x, e y, Nat.factorial_succ]
    push_cast
    field_simp
    ring

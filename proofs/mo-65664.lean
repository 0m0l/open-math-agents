import OMAStatements.S_mo_65664
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_65664.main := by
  intro n
  constructor
  · intro h
    obtain ⟨a, b, c, d, e⟩ := Nat.sum_four_squares n.toNat
    refine ⟨a, b, c, d, ?_⟩
    have : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg h
    rw [← this, ← e]
    push_cast
    ring
  · rintro ⟨a, b, c, d, rfl⟩
    positivity

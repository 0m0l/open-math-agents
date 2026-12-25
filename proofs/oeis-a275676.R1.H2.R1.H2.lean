import OMAReductions.R_oeis_a275676_R1_H2_R1
import Mathlib

-- Credit: @pankajarm

/-- A zero of the sum of two squares modulo five lies on one of two lines.
Choose signs so that the linear form is a nonnegative multiple of five. -/
private theorem signed_five (y z : ℕ) (h : (y ^ 2 + z ^ 2) % 5 = 0) :
    ∃ Y Z t : ℤ, Y ^ 2 = (y : ℤ) ^ 2 ∧ Z ^ 2 = (z : ℤ) ^ 2 ∧
      0 ≤ t ∧ Z ≤ z ∧ Y + 2 * Z = 5 * t := by
  have test : ∀ u v : Fin 5, (u.val ^ 2 + v.val ^ 2) % 5 = 0 →
      (u.val + 2 * v.val) % 5 = 0 ∨ u.val % 5 = 2 * v.val % 5 := by decide
  have h' : ((y % 5) ^ 2 + (z % 5) ^ 2) % 5 = 0 := by
    rwa [Nat.add_mod, ← Nat.pow_mod, ← Nat.pow_mod, ← Nat.add_mod]
  rcases test ⟨y % 5, by omega⟩ ⟨z % 5, by omega⟩ h' with hplus | hminus
  · change (y % 5 + 2 * (z % 5)) % 5 = 0 at hplus
    refine ⟨y, z, ((y : ℤ) + 2 * z) / 5, rfl, rfl, ?_, le_rfl, ?_⟩ <;> omega
  · change y % 5 % 5 = 2 * (z % 5) % 5 at hminus
    by_cases hle : y ≤ 2 * z
    · refine ⟨-(y : ℤ), z, (2 * (z : ℤ) - y) / 5, neg_sq _, rfl, ?_, le_rfl, ?_⟩ <;> omega
    · refine ⟨y, -(z : ℤ), ((y : ℤ) - 2 * z) / 5, rfl, neg_sq _, ?_, ?_, ?_⟩ <;> omega

/-- Reflect in the vector (1,1,2) for the form with coefficients 5,1,1. -/
theorem OMA.solution : OMA.R_oeis_a275676_R1_H2_R1.H2 := by
  intro x y z h
  by_cases hx : x ≤ z
  · exact ⟨x, z, y, hx, by ring⟩
  obtain ⟨Y, Z, t, hy, hz, ht, hZ, he⟩ := signed_five y z h
  refine ⟨t.natAbs, (2 * (x + t) - Z).natAbs, (x + t - Y).natAbs, ?_, ?_⟩
  · omega
  · apply Int.ofNat_inj.mp
    push_cast
    rw [sq_abs, sq_abs, sq_abs, ← hy, ← hz]
    linear_combination -2 * ((x : ℤ) + t) * he

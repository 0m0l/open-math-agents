import OMAStatements.S_mo_330474
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_330474.main := by
  intro a b hab
  have id : ∀ m n : ℤ, (a*m-b*n)^2+(b*m+a*n)^2=(a^2+b^2)*(m^2+n^2) := fun m n => by ring
  have hpos : 0 < a^2+b^2 := by rcases hab with h|h <;> positivity
  refine ⟨id, ?_, ?_⟩
  · intro m n hmn
    have : 1 ≤ m^2+n^2 := by
      rcases hmn with h|h
      · have := pow_pos (abs_pos.mpr h) 2
        nlinarith [sq_nonneg n, sq_abs m]
      · have := pow_pos (abs_pos.mpr h) 2
        nlinarith [sq_nonneg m, sq_abs n]
    rw [id]; nlinarith
  · intro m n h1 h2
    have := id m n
    rw [h1, h2] at this
    have h0 : m^2+n^2 = 0 := by
      rcases mul_eq_zero.mp this.symm with h|h
      · linarith
      · exact h
    constructor <;> nlinarith [sq_nonneg m, sq_nonneg n]

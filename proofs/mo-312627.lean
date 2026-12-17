import OMAStatements.S_mo_312627
import Mathlib

/-!
In K[X]/(X^3), the class of X^2 is nonzero because X^3 does not divide X^2 (degrees 3 > 2),
and X * X^2 = X^3 lies in the ideal.
-/

theorem OMA.solution : type_of% @OMA.S_mo_312627.main := by
  intro K _
  dsimp only
  constructor
  · intro h
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
    have hd := Polynomial.natDegree_le_of_dvd h (pow_ne_zero 2 Polynomial.X_ne_zero)
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X_pow] at hd
    omega
  · rw [← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨1, by ring⟩

import OMAStatements.S_mo_146074
import Mathlib
open OMA.S_mo_146074 Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_146074.main) := by
  rintro ⟨e⟩
  have t : scaled.trailingCoeff = y ^ 2 := by
    rw [show scaled = (C y ^ 2 - C x ^ 3 * X) * X ^ 2 by simp [scaled, cusp]; ring, trailingCoeff_mul, trailingCoeff_eq_coeff_zero] <;> simp [y, trailingCoeff, coeff_zero_eq_eval_zero]
  have h : e.symm (Ideal.Quotient.mk _ y) ^ 2 = 0 := by
    rw [← map_pow, ← map_pow, Ideal.Quotient.eq_zero_iff_mem.2, map_zero]; rw [t]; exact Ideal.mem_span_singleton_self _
  rw [pow_eq_zero_iff two_ne_zero, map_eq_zero_iff _ e.symm.injective, Ideal.Quotient.eq_zero_iff_mem, t, Ideal.mem_span_singleton] at h
  simpa [y] using X_pow_dvd_iff.1 h 1 one_lt_two

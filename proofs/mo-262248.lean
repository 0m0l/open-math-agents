import OMAStatements.S_mo_262248
import Mathlib
open OMA.S_mo_262248

theorem OMA.solution : type_of% @OMA.S_mo_262248.main := by
  intro h
  have key (t : ℂ) (ht : t * t = 1) : Ideal.span relations ≤ RingHom.ker (MvPolynomial.eval fun ij : Fin 2 × Fin 2 => if ij.1 = ij.2 then t else 0) := Ideal.span_le.2 fun p hp => by
    rcases hp with rfl | ⟨⟨i, j⟩, rfl⟩
    · simp [Matrix.det_fin_two, U, ht]
    · fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, U, J, ht]
  rcases mul_eq_zero.1 (show Ideal.Quotient.mk _ (U 0 0 - 1) * Ideal.Quotient.mk (Ideal.span relations) (U 0 0 + 1) = 0 by
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (.inr ⟨(0, 0), by simp [Matrix.mul_apply, Fin.sum_univ_two, J]; ring⟩)) with h | h
  · have := key (-1) (by norm_num) (Ideal.Quotient.eq_zero_iff_mem.1 h)
    norm_num [U] at this
  · have := key 1 (by norm_num) (Ideal.Quotient.eq_zero_iff_mem.1 h)
    norm_num [U] at this

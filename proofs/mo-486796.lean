import OMAStatements.S_mo_486796
import Mathlib
-- Credit: @pankajarm

open Matrix

theorem OMA.mo486796_trAA (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (A * Aᴴ) = ∑ i : Fin n, ∑ j : Fin n, ((‖A i j‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem OMA.solution : type_of% @OMA.S_mo_486796.main := by
  intro n P A H hPP hPh h1 hAP
  have hPA : P * A = A := by
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h1
    exact h1.symm
  have hAhP : Aᴴ * P = Aᴴ := by
    conv_lhs => rw [← hPh]
    rw [← Matrix.conjTranspose_mul, hPA]
  have h2 : P * (A * Aᴴ) * P = A * Aᴴ := by
    rw [← Matrix.mul_assoc, hPA, Matrix.mul_assoc, hAhP]
  have htr : Matrix.trace (P * H * P) = Matrix.trace (P * H) := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hPP]
  have h3 : Matrix.trace (P * H * P - A * Aᴴ) =
      Matrix.trace (P * H) - ∑ i : Fin n, ∑ j : Fin n, ((‖A i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.trace_sub, htr, OMA.mo486796_trAA]
  have h4 : (Matrix.trace (P * H * P - A * Aᴴ)).re =
      (Matrix.trace (P * H)).re - ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2 := by
    rw [h3, Complex.sub_re, Complex.re_sum]
    simp only [Complex.re_sum, Complex.ofReal_re]
  refine ⟨hPA, h2, h3, h4, ?_⟩
  rw [h4]
  have : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2 :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => by positivity))
  linarith

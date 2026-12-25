import OMAStatements.S_mo_304139
import Mathlib

open OMA.S_mo_304139 Matrix Complex in
theorem OMA.solution : type_of% @OMA.S_mo_304139.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro f
    have h3 : (u1InSu2 f * u1InSu2 f).trace = ((-2 * f ^ 2 : ℝ) : ℂ) := by
      simp [u1InSu2, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
      ring_nf
      try (simp [Complex.I_sq])
      try ring
    refine ⟨?_, ?_, h3, ?_⟩
    · simp [u1InSu2, Matrix.trace_fin_two]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [u1InSu2]
    · rw [h3, Complex.ofReal_re]
      have := Real.pi_ne_zero
      field_simp
      ring
  · intro θ
    have h2 : (so3Adjoint θ * so3Adjoint θ).trace = -2 * θ ^ 2 := by
      simp [so3Adjoint, Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three]
      ring
    have h3 : (su2Cartan θ * su2Cartan θ).trace.re = -(θ ^ 2 / 2) := by
      simp [su2Cartan, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    refine ⟨?_, h2, h3, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [so3Adjoint]
    · rw [h2, h3]; ring
    · rw [h2]
      simp [so3Adjoint, Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three]
      ring
  · intro x
    rcases Int.even_or_odd' x with ⟨k, rfl | rfl⟩
    · left
      have : (2*k)^2 = 4*(k^2) := by ring
      omega
    · right
      have : (2*k+1)^2 = 4*(k^2+k)+1 := by ring
      omega
  · intro a b c x y ⟨p, hp⟩ ⟨q, hq⟩
    refine ⟨p * x^2 + b*x*y + q*y^2, ?_⟩
    subst hp hq
    push_cast
    ring
  · intro M hM
    have h : ∀ i j, (starRingEnd ℂ) (M j i) = -M i j := fun i j => by
      have := congrFun (congrFun hM i) j
      simpa [Matrix.conjTranspose_apply] using this
    have key : (M * M).trace.re = -(normSq (M 0 0) + normSq (M 0 1) + normSq (M 1 0) + normSq (M 1 1)) := by
      have e : ∀ i j, M i j * M j i = -(normSq (M i j) : ℂ) := fun i j => by
        have h' : M j i = -(starRingEnd ℂ) (M i j) := by
          rw [h j i, neg_neg]
        rw [h', mul_neg, Complex.mul_conj]
      simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, e]
      simp
      ring
    have n0 := normSq_nonneg (M 0 0)
    have n1 := normSq_nonneg (M 0 1)
    have n2 := normSq_nonneg (M 1 0)
    have n3 := normSq_nonneg (M 1 1)
    refine ⟨by rw [key]; linarith, ?_, ?_⟩
    · intro h0
      rw [key] at h0
      have z0 : M 0 0 = 0 := normSq_eq_zero.mp (by linarith)
      have z1 : M 0 1 = 0 := normSq_eq_zero.mp (by linarith)
      have z2 : M 1 0 = 0 := normSq_eq_zero.mp (by linarith)
      have z3 : M 1 1 = 0 := normSq_eq_zero.mp (by linarith)
      ext i j
      fin_cases i <;> fin_cases j
      exacts [z0, z1, z2, z3]
    · rintro rfl; simp

import OMAStatements.S_mo_260502
import Mathlib

/-!
Each term has norm equal to the norm of its coefficient since the exponential has modulus one, so
the triangle inequality for absolutely summable series gives the bound at every x; the almost
everywhere statement follows by rewriting f x with the series.
-/

theorem OMA.solution : type_of% @OMA.S_mo_260502.main := by
  intro c hc
  have hn : ∀ x : ℝ, ∀ n : ℤ,
      ‖c n * Complex.exp (((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I)‖ = ‖c n‖ := by
    intro x n
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have h1 : ∀ x : ℝ,
      ‖∑' n : ℤ, c n * Complex.exp (((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I)‖
        ≤ ∑' n : ℤ, ‖c n‖ := by
    intro x
    have hs : Summable (fun n : ℤ =>
        ‖c n * Complex.exp (((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I)‖) := by
      simp only [hn]
      exact hc
    have h := norm_tsum_le_tsum_norm hs
    simp only [hn] at h
    exact h
  refine ⟨h1, fun f hf => ?_⟩
  filter_upwards [hf] with x hx
  rw [hx]
  exact h1 x

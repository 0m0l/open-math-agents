import OMAStatements.S_mo_236813
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_236813.main := by
  intro n ε hn hε
  have hN : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hN1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hE : 0 < (n:ℝ) * ε := mul_pos hN hε
  have hd : ∀ E : ℝ, 0 < E → HasDerivAt (fun E : ℝ => ((n:ℝ) - 1) * Real.log E - E) (((n:ℝ) - 1) * E⁻¹ - 1) E :=
    fun E hE => ((Real.hasDerivAt_log hE.ne').const_mul _).sub (hasDerivAt_id E)
  have hev : deriv (fun E : ℝ => ((n:ℝ) - 1) * Real.log E - E) =ᶠ[nhds ((n:ℝ)*ε)] fun E => ((n:ℝ) - 1) * E⁻¹ - 1 := by
    filter_upwards [Ioi_mem_nhds hE] with E hE'
    exact (hd E hE').deriv
  have h2 : HasDerivAt (fun E : ℝ => ((n:ℝ) - 1) * E⁻¹ - 1) (((n:ℝ) - 1) * (-(((n:ℝ)*ε)^2)⁻¹)) ((n:ℝ)*ε) :=
    ((hasDerivAt_inv hE.ne').const_mul _).sub_const 1
  have key : deriv (deriv (fun E : ℝ => ((n : ℝ) - 1) * Real.log E - E)) ((n : ℝ) * ε)
      = -((n : ℝ) - 1) / (((n : ℝ) * ε) ^ 2) := by
    rw [hev.deriv_eq, h2.deriv]; field_simp
  refine ⟨key, ?_⟩
  rw [key, abs_div, abs_neg, abs_of_nonneg (by linarith : (0:ℝ) ≤ (n:ℝ) - 1), abs_of_nonneg (sq_nonneg _),
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos hN (pow_pos hε 2)]

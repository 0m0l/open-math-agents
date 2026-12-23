import OMAReductions.R_oeis_a366274_R1_H1_R1_H2_R1

-- Credit: @eltociear
-- For x ≥ 88784, L = log x > 0 and x / L * (1 + 1/L + 2/L^2) = x * (L^2 + L + 2) / L^3,
-- so the two inequalities are equivalent after multiplying by L^3 > 0.

theorem OMA.solution : OMA.R_oeis_a366274_R1_H1_R1_H2_R1.H1 := by
  intro h x hx
  have hL : 0 < Real.log x := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  have e : (x : ℝ) / Real.log x * (1 + 1 / Real.log x + 2 / Real.log x ^ 2) =
      (x : ℝ) * (Real.log x ^ 2 + Real.log x + 2) / Real.log x ^ 3 := by
    field_simp
  rw [e, div_le_iff₀ (by positivity)]
  exact h x hx

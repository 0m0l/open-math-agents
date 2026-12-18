import OMAReductions.R_riemannZeta_simple_prop_lt_R1_H1_R1_H2_R1

/- The existing LTS proof established the normalized kernel identity. This
replacement uses Mathlib's scaling identity for interval integrals in place
of a separately constructed antiderivative.

Original proof:
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/riemannZeta.simple_prop_lt.R1.H1.R1.H2.R1.H1.lean
The cosine-integral approach also appears in the MIT-licensed Zeta Lab
development by Thomas Lince:
https://github.com/DomTheDeveloper/math/blob/0306ab722d6e99db486fd84250a06aabd145592e/ThreePoint/Base.lean#L140-L171
-/
namespace OMA.MontgomeryTaylorKernel

private theorem sinc_integral (c : ℝ) :
    (∫ t in (-(1 : ℝ) / 2)..(1 / 2), Real.cos (c * t)) = Real.sinc (c / 2) := by
  by_cases hc : c = 0
  · norm_num [hc, smul_eq_mul]
  · rw [intervalIntegral.integral_comp_mul_left Real.cos hc, integral_cos,
      Real.sinc_of_ne_zero (div_ne_zero hc (by norm_num)),
      show c * (-(1 : ℝ) / 2) = -(c / 2) by ring,
      show c * (1 / 2) = c / 2 by ring, Real.sin_neg, smul_eq_mul]
    field_simp [hc] <;> ring

private theorem evaluate (x : ℝ) :
    (∫ t in (-(1 : ℝ) / 2)..(1 / 2),
      Real.cos (Real.sqrt 2 * t) * Real.cos (2 * Real.pi * x * t)) =
      (Real.sinc (Real.pi * x - (Real.sqrt 2)⁻¹) +
        Real.sinc (Real.pi * x + (Real.sqrt 2)⁻¹)) / 2 := by
  let a := 2 * Real.pi * x - Real.sqrt 2
  let b := 2 * Real.pi * x + Real.sqrt 2
  have h (t : ℝ) : Real.cos (Real.sqrt 2 * t) * Real.cos (2 * Real.pi * x * t) =
      (Real.cos (a * t) + Real.cos (b * t)) / 2 := by
    dsimp [a, b]
    rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]
    ring
  have hi (c : ℝ) : IntervalIntegrable (fun t => Real.cos (c * t)) MeasureTheory.volume
      (-(1 : ℝ) / 2) (1 / 2) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  simp_rw [h]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add (hi a) (hi b),
    sinc_integral, sinc_integral]
  have hs : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
    have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    field_simp [hpos.ne'] <;> nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have ha : a / 2 = Real.pi * x - (Real.sqrt 2)⁻¹ := by dsimp [a]; linarith
  have hb : b / 2 = Real.pi * x + (Real.sqrt 2)⁻¹ := by dsimp [b]; linarith
  rw [ha, hb]

private theorem evaluate_zero :
    (∫ t in (-(1 : ℝ) / 2)..(1 / 2),
      Real.cos (Real.sqrt 2 * t) * Real.cos (2 * Real.pi * 0 * t)) =
      Real.sinc (Real.sqrt 2)⁻¹ := by
  rw [evaluate 0]
  simp only [mul_zero, zero_sub, zero_add, Real.sinc_neg]
  ring

end OMA.MontgomeryTaylorKernel

theorem OMA.solution : OMA.R_riemannZeta_simple_prop_lt_R1_H1_R1_H2_R1.H1 := by
  intro x
  dsimp only
  rw [OMA.MontgomeryTaylorKernel.evaluate x, OMA.MontgomeryTaylorKernel.evaluate_zero, div_div]

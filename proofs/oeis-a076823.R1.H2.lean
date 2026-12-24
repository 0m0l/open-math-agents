import OMAReductions.R_oeis_a076823_R1

section
open OMA.S_oeis_a076823 Complex
open scoped InnerProductSpace ComplexConjugate

private theorem moment (R : ℕ) (j k : Fin R) :
    (∫ t : ℝ in 0..2 * Real.pi, ((Real.pi:ℂ) - t) *
      exp (((j.val:ℂ) - k.val) * I * t)) = (2 * Real.pi:ℂ) * (I * T R j k) := by
  by_cases e : j = k
  · subst k
    simp [T, ← ofReal_sub]
    rw [intervalIntegral.integral_ofReal, integral_id]
    ring_nf
    simp
  let c : ℂ := ((j.val:ℂ) - k.val) * I
  have ne : (j.val:ℂ) - k.val ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Fin.val_ne_of_ne e)
  have hc : c ≠ 0 := mul_ne_zero ne I_ne_zero
  have period : exp (c * ↑(2*Real.pi:ℝ)) = 1 :=
    exp_eq_one_iff.2 ⟨j.1 - (k.1:ℤ), by push_cast [c]; ring⟩
  let F (t : ℝ) := (((Real.pi:ℂ) - t) / c + (c^2)⁻¹) * exp (c*t)
  have deriv (t : ℝ) : HasDerivAt F (((Real.pi:ℂ) - t) * exp (c*t)) t := by
    have d := ((((hasDerivAt_const t (Real.pi:ℂ)).sub
      (ofRealCLM.hasDerivAt)).div_const c).add_const ((c^2)⁻¹)).mul
      ((ofRealCLM.hasDerivAt.const_mul c).cexp)
    convert d using 1 <;> try rfl
    simp
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => deriv t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  unfold F
  rw [period,T,if_neg e]
  simp
  unfold c
  field_simp
  ring_nf
  simp [I_sq]

private theorem integral (R : ℕ) (x : EuclideanSpace ℂ (Fin R)) :
    (↑(∫ t : ℝ in 0..2 * Real.pi, (Real.pi - t) *
      ‖∑ j : Fin R, x j * exp (-(j.val : ℂ) * I * t)‖^2) : ℂ) =
    (2 * Real.pi:ℂ) * ⟪x, I • (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin R) (T R) x)⟫_ℂ := by
  let f (j k : Fin R) (t : ℝ) :=
    (conj (x j) * x k) * (((Real.pi:ℂ) - t) *
      exp (((j.val:ℂ) - k.val) * I * t))
  have eq (t : ℝ) :
      (((Real.pi - t) * ‖∑ j : Fin R, x j * exp (-(j.val : ℂ) * I * t)‖^2 : ℝ) : ℂ) =
        ∑ j, ∑ k, f j k t := by
    rw [ofReal_mul,ofReal_pow,← conj_mul',map_sum,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    unfold f
    rw [map_mul,← exp_conj]
    simp only [map_mul,map_neg,conj_I,conj_ofReal,conj_natCast,ofReal_sub]
    rw [show ((j.val:ℂ) - k.val) * I * t = (-j.val:ℂ) * -I * t + (-k.val:ℂ) * I * t by ring,
      exp_add]
    ring
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [eq]
  rw [intervalIntegral.integral_finsetSum (by
    intro j _; exact Continuous.intervalIntegrable (by unfold f; fun_prop) _ _)]
  rw [inner_smul_right,EuclideanSpace.inner_eq_star_dotProduct,Matrix.ofLp_toEuclideanCLM]
  simp only [dotProduct,Matrix.mulVec,Pi.star_apply,star_def,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_finsetSum (by
    intro k _; exact Continuous.intervalIntegrable (by unfold f; fun_prop) _ _)]
  simp only [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  unfold f
  rw [intervalIntegral.integral_const_mul,moment]
  ring

theorem OMA.solution : OMA.R_oeis_a076823_R1.H2 := by
  intro R x
  rw [eq_div_iff (by positivity)]
  simpa [mul_re, mul_comm] using (congrArg re (integral R x)).symm

end

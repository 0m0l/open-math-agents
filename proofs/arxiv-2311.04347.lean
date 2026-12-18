import OMAStatements.S_arxiv_2311_04347

open OMA.S_arxiv_2311_04347 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2311_04347.main := by
  intro α θ s hα hθ hs
  have hθc : (θ : ℂ) ≠ 0 := by exact_mod_cast hθ.ne'
  have hG : Complex.Gamma α ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simpa using hα)
  have hθα : (θ : ℂ) ^ (α : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; tauto
  have hfun : gammaWeight α θ = fun t : ℝ => ((t : ℂ) ^ ((α : ℂ) - 1) •
      (fun u : ℝ => ((Real.exp (-(u / θ)) : ℝ) : ℂ)) t) / ((θ : ℂ) ^ (α : ℂ) * Complex.Gamma α) := by
    funext t; simp [gammaWeight, smul_eq_mul]
  have hexp : (fun u : ℝ => ((Real.exp (-(u / θ)) : ℝ) : ℂ)) =
      fun t => (fun u : ℝ => ((Real.exp (-u) : ℝ) : ℂ)) (t * θ⁻¹) := by
    funext t; simp [div_eq_mul_inv]
  have hre : 0 < (s + ((α : ℂ) - 1)).re := by simp; linarith
  rw [hfun, mellin_div_const, mellin_cpow_smul, hexp,
    mellin_comp_mul_right (fun u : ℝ => ((Real.exp (-u) : ℝ) : ℂ)) _ (inv_pos.2 hθ),
    ← Complex.GammaIntegral_eq_mellin,
    ← Complex.Gamma_eq_integral hre]
  have hinv : ((θ⁻¹ : ℝ) : ℂ) ^ (-(s + ((α : ℂ) - 1))) = (θ : ℂ) ^ (s + ((α : ℂ) - 1)) := by
    rw [Complex.ofReal_inv, Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hθ.le]; exact Real.pi_ne_zero.symm),
      Complex.cpow_neg, inv_inv]
  rw [hinv, smul_eq_mul, show s + ((α : ℂ) - 1) = (s - 1) + α by ring, Complex.cpow_add _ _ hθc,
    show (s - 1) + (α : ℂ) = (α : ℂ) + s - 1 by ring]
  field_simp

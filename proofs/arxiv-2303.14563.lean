import OMAStatements.S_arxiv_2303_14563

open MeasureTheory OMA.S_arxiv_2303_14563

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_14563.main := by
  intro N _ α T R l k hα hT _ hl Ψ σ f _
  have hweight (x : Boundary N) : harmonicWeight α x = ((N : ℝ) - 2) / α := by
    have hnorm : ‖x.1‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using x.property
    rw [harmonicWeight, hnorm, Real.one_rpow, add_div, div_self hα.ne', add_sub_cancel_right]
  have htime : (∫ t in (0 : ℝ)..T, (1 - t / T) ^ l) = T / (l + 1) := by
    have hl' : 0 < l + 1 := by linarith
    rw [intervalIntegral.integral_comp_sub_div (fun u : ℝ => u ^ l) hT.ne' 1]
    rw [div_self hT.ne', zero_div, sub_self, sub_zero, integral_rpow (Or.inl hl)]
    simp [Real.zero_rpow hl'.ne', smul_eq_mul, div_eq_mul_inv]
  have hspace (t : ℝ) :
      (∫ x, f x * ((1 - t / T) ^ l * (harmonicWeight α x * cutoff R k Ψ x)) ∂σ) =
        (1 - t / T) ^ l * ((((N : ℝ) - 2) / α) * (∫ x, f x * cutoff R k Ψ x ∂σ)) := by
    simp only [hweight, ← MeasureTheory.integral_const_mul]
    congr 1
    funext x
    ring
  simp_rw [hspace]
  rw [intervalIntegral.integral_mul_const, htime]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

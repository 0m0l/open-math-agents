import OMAStatements.S_mo_147288

-- Credit: @menelikbaye-digitalmethod

open OMA.S_mo_147288 MeasureTheory Set

private theorem phase_error (a b : ℝ) : ‖cis a - cis b‖ ≤ ‖a - b‖ := by
  have h : cis a - cis b = (cis (a-b) - 1) * cis b := by
    simp only [cis, sub_mul, one_mul, ← Complex.exp_add, Complex.ofReal_sub]
    congr 2; ring
  rw [h, norm_mul, show ‖cis b‖ = 1 from Complex.norm_exp_ofReal_mul_I b, mul_one]
  simpa [cis, mul_comm] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := a-b)

private theorem wave_error (k x y : Point) :
    ‖wave k x - wave k y‖ ≤ 2 * Real.pi * ‖k‖ * ‖x-y‖ := by
  apply (phase_error _ _).trans
  rw [← mul_sub, ← inner_sub_right, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 2*Real.pi),
    mul_assoc (2*Real.pi)]
  exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by positivity)

theorem OMA.solution : type_of% @OMA.S_mo_147288.main := by
  intro n cells _ nodes samples radius err f k value tolerance hcover hint hdata hcompute
  have cell (i : Fin n) :
      ‖(∫ x, f x * wave k x ∂cells i) - (cells i).real univ • (samples i * wave k (nodes i))‖ ≤
      (err i + ‖samples i‖ * (2 * Real.pi * ‖k‖ * radius i)) * (cells i).real univ := by
    rw [← integral_const, ← integral_sub (hint i) (integrable_const _)]
    apply norm_integral_le_of_norm_le_const
    filter_upwards [hdata i] with x hx
    calc
      _ = ‖(f x - samples i) * wave k x + samples i * (wave k x - wave k (nodes i))‖ := by
        congr 1; ring
      _ ≤ _ := norm_add_le _ _
      _ = ‖f x - samples i‖ + ‖samples i‖ * ‖wave k x - wave k (nodes i)‖ := by
        rw [norm_mul, norm_mul, show ‖wave k x‖ = 1 from Complex.norm_exp_ofReal_mul_I _, mul_one]
      _ ≤ _ := by
        gcongr
        · exact hx.2
        · exact (wave_error _ _ _).trans (mul_le_mul_of_nonneg_left hx.1 (by positivity))
  apply (show ‖field f k - value‖ ≤ ‖field f k - rule cells nodes samples k‖ +
    ‖rule cells nodes samples k - value‖ by
      simpa only [dist_eq_norm] using dist_triangle (field f k) (rule cells nodes samples k) value).trans
  refine add_le_add ?_ hcompute
  rw [field, rule, hcover, integral_finsetSum_measure (fun i _ => hint i), ← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => cell i)

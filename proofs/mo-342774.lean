import OMAStatements.S_mo_342774

/-! Following Federico Poloni's triangle-inequality argument and the Lean proof by @yhay81.
The proposed lengths are proportional to the weights, which sum to one. -/

theorem OMA.solution : type_of% @OMA.S_mo_342774.main := by
  intro n k l y c hS
  set S := ∑ i, ‖y i‖
  let w (i : Fin n) := ‖y i‖ / S
  have sum_w : ∑ i, w i = 1 := by simp [w, ← Finset.sum_div, S, hS.ne']
  refine ⟨by rw [← Finset.sum_smul, sum_w, one_smul], ?_⟩
  intro x hx
  have term (i : Fin n) :
      √(‖w i • c‖ ^ 2 + ‖y i‖ ^ 2) = w i * √(‖c‖ ^ 2 + S ^ 2) := by
    have hw : 0 ≤ w i := div_nonneg (norm_nonneg _) hS.le
    rw [norm_smul, Real.norm_of_nonneg hw, ← Real.sqrt_sq hw, ← Real.sqrt_mul (sq_nonneg _)]
    rw [Real.sqrt_sq hw]
    congr 1
    dsimp [w]
    field_simp
  change (∑ i, √(‖w i • c‖ ^ 2 + ‖y i‖ ^ 2)) ≤ _
  simp_rw [term]
  rw [← Finset.sum_mul, sum_w, one_mul]
  have bound := norm_sum_le Finset.univ (fun i => (⟨‖x i‖, ‖y i‖⟩ : ℂ))
  simp only [Complex.norm_eq_sqrt_sq_add_sq, Complex.re_sum, Complex.im_sum] at bound
  refine le_trans ?_ bound
  gcongr
  rw [← hx]
  exact norm_sum_le _ _

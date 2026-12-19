import OMAStatements.S_mo_392503

open Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_392503.main := by
  intro E F _ _ _ _ _ f x y M hM hdiff hbound
  let g : ℝ → F := fun t =>
    (1 - t) • iteratedFDeriv ℝ 2 f (x + t • y) (fun _ => y)
  have hTaylor := map_add_eq_sum_add_integral_iteratedFDeriv
    (f := f) (x := x) (y := y) (n := 1) hdiff
  simp [Finset.sum_range_succ, iteratedFDeriv_one_apply] at hTaylor
  have hrem : f (x + y) - f x - fderiv ℝ f x y = ∫ t in (0 : ℝ)..1, g t := by
    rw [hTaylor]
    dsimp [g]
    abel
  rw [hrem]
  let b : ℝ → ℝ := fun t => (M * ‖y‖ ^ 2) * (1 - t)
  have hb : Continuous b := by
    dsimp [b]
    fun_prop
  have hle : ‖∫ t in (0 : ℝ)..1, g t‖ ≤ ∫ t in (0 : ℝ)..1, b t := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ (hb.intervalIntegrable _ _)
    apply ae_of_all
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have hm := (iteratedFDeriv ℝ 2 f (x + t • y)).le_opNorm (fun _ => y)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hm
    rw [show b t = (1 - t) * (M * ‖y‖ ^ 2) by simp [b, mul_comm]]
    simp only [g, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht'.2)]
    exact mul_le_mul_of_nonneg_left
      (hm.trans (mul_le_mul_of_nonneg_right (hbound t ht') (sq_nonneg _))) (sub_nonneg.mpr ht'.2)
  refine hle.trans_eq ?_
  have hi : ∫ t in (0 : ℝ)..1, (1 - t) = 1 / 2 := by
    have hsub := intervalIntegral.integral_sub (μ := volume)
      ((continuous_const (y := (1 : ℝ))).intervalIntegrable 0 1)
      ((continuous_id : Continuous (fun t : ℝ => t)).intervalIntegrable 0 1)
    simp only [id_eq] at hsub
    rw [hsub]
    norm_num [integral_id]
  rw [show b = fun t => (M * ‖y‖ ^ 2) * (1 - t) by rfl, intervalIntegral.integral_const_mul, hi]
  ring

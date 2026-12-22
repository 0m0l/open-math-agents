import OMAStatements.S_mo_414927
open Set Filter OMA.S_mo_414927
open scoped InnerProductSpace
theorem OMA.solution : type_of% @OMA.S_mo_414927.main := by
  refine ⟨fun E F _ _ _ _ T C hC hS hP v g hA => v.opNorm_le_bound (by positivity) fun x => ?_, fun H _ _ _ _ => ⟨fun u du hu t ht => ?_, ?_⟩⟩
  · obtain ⟨u, rfl⟩ := hS x
    rw [hA]; nlinarith [g.le_opNorm u, mul_le_mul_of_nonneg_left (hP u) (norm_nonneg g)]
  · rw [← sub_zero (u t), ← hu.zero_left, ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hu.derivative x ⟨(uIcc_of_le ht.1 ▸ hx).1, (uIcc_of_le ht.1 ▸ hx).2.trans ht.2⟩) (hu.continuous_derivative.intervalIntegrable _ _)]
    exact (intervalIntegral.norm_integral_le_integral_norm ht.1).trans (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 (.of_forall fun s => norm_nonneg (du s)) (hu.continuous_derivative.norm.intervalIntegrable _ _))
  · obtain ⟨z, hz⟩ := exists_ne (0 : H)
    refine ⟨fun _ => z, fun _ => 0, continuous_const, continuous_const, fun u du hu => ?_, 0, ⟨le_rfl, zero_le_one⟩, by simpa using hz⟩
    dsimp only; rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => ⟪z, u s⟫_ℝ) (f' := fun t => ⟪z, du t⟫_ℝ) (fun t ht => (innerSL ℝ z).hasFDerivAt.comp_hasDerivAt t (hu.derivative t (uIcc_of_le (zero_le_one (α := ℝ)) ▸ ht))) ((continuous_const.inner hu.continuous_derivative).intervalIntegrable _ _), hu.zero_left, hu.zero_right]
    simp

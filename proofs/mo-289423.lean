import OMAStatements.S_mo_289423

open OMA.S_mo_289423 Filter
open scoped Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_289423.main) := by
  intro converges
  let e : Plane := direction 0
  have norm_e : ‖e‖ = 1 := by simp [e, direction]
  have norm_twice_e : ‖(2 : ℝ) • e‖ = 2 := by
    rw [norm_smul, norm_e]
    norm_num
  have separated : (0 : Plane) ≠ e := by
    intro h
    rw [← h, norm_zero] at norm_e
    norm_num at norm_e
  have separated_twice : (0 : Plane) ≠ (2 : ℝ) • e := by
    intro h
    rw [← h, norm_zero] at norm_twice_e
    norm_num at norm_twice_e
  have radius_tendsto : Tendsto (fun r : ℝ => 2 * r) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : 0 < (2 : ℝ))
  have same_entries :
      (fun r : ℝ => sphereGreen (2 * r) 0 ((2 : ℝ) • e) 0 0) =ᶠ[atTop]
        (fun r : ℝ => sphereGreen r 0 e 0 0) := by
    exact Eventually.of_forall fun r => by simp [sphereGreen, smul_smul]
  have lim_e := converges 0 e separated 0 0
  have lim_twice := (converges 0 ((2 : ℝ) • e) separated_twice 0 0).comp radius_tendsto
  have limits_equal : flatGreen 0 ((2 : ℝ) • e) 0 0 = flatGreen 0 e 0 0 :=
    tendsto_nhds_unique_of_eventuallyEq lim_twice lim_e same_entries
  have at_e : flatGreen 0 e 0 0 = 0 := by simp [flatGreen, norm_e]
  have at_twice : flatGreen 0 ((2 : ℝ) • e) 0 0 =
      -(1 / (2 * Real.pi)) * Real.log 2 := by simp [flatGreen, norm_twice_e]
  rw [at_twice, at_e] at limits_equal
  have coeff_pos : 0 < (1 : ℝ) / (2 * Real.pi) := by positivity
  have log_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact (ne_of_lt (mul_neg_of_neg_of_pos (neg_lt_zero.mpr coeff_pos) log_pos)) limits_equal

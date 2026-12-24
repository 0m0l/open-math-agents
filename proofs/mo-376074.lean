import OMAStatements.S_mo_376074
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_376074.main := by
  intro n hn t C R ν
  set J := ∫ s in (0:ℝ)..1, Real.exp (-t ^ 2 * s ^ 2) with hJ
  have hJt : (∫ y in (0:ℝ)..t, Real.exp (-y ^ 2)) = t * J := by
    have := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1)
      (f := fun y => Real.exp (-y ^ 2)) t
    simp only [mul_zero, mul_one] at this
    rw [← this, hJ]
    congr 1
    apply intervalIntegral.integral_congr
    intro s _
    simp only
    congr 1
    ring
  have hJ0 : 0 ≤ J := intervalIntegral.integral_nonneg zero_le_one (fun s _ => (Real.exp_pos _).le)
  have hRc : Continuous R := by
    apply Real.continuous_sqrt.comp
    exact continuous_finset_sum _ fun i _ => (continuous_apply i).pow 2
  have hRm : Measurable R := hRc.measurable
  have hC : C = Set.pi Set.univ (fun _ => Set.Icc (0:ℝ) 1) := rfl
  have hCm : MeasurableSet C := MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  have hI : (∫ r in Set.Icc 0 (Real.sqrt n), Real.exp (-t ^ 2 * r ^ 2) ∂ν) = J ^ n := by
    have hsupp : ν.restrict (Set.Icc 0 (Real.sqrt n)) = ν := by
      apply Measure.restrict_eq_self_of_ae_mem
      show ∀ᵐ x ∂(Measure.map R (volume.restrict C)), x ∈ Set.Icc 0 (Real.sqrt n)
      rw [ae_map_iff (p := fun y => y ∈ Set.Icc 0 (Real.sqrt n)) hRm.aemeasurable measurableSet_Icc,
        ae_restrict_iff' hCm]
      apply Filter.Eventually.of_forall
      intro x hx
      refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt ?_⟩
      rw [hC, Set.mem_univ_pi] at hx
      calc ∑ i, x i ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro i _
            have := hx i
            rw [Set.mem_Icc] at this
            nlinarith [this.1, this.2]
        _ = n := by simp
    rw [hsupp]
    rw [integral_map hRm.aemeasurable (by fun_prop : Continuous fun r : ℝ => Real.exp (-t ^ 2 * r ^ 2)).aestronglyMeasurable]
    have hprod : ∀ x : Fin n → ℝ, Real.exp (-t ^ 2 * R x ^ 2) = ∏ i, Real.exp (-t ^ 2 * x i ^ 2) := by
      intro x
      simp only [R]
      rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), ← Real.exp_sum, Finset.mul_sum]
    simp_rw [hprod]
    rw [hC, MeasureTheory.volume_pi, Measure.restrict_pi_pi]
    rw [integral_fintype_prod_eq_prod (fun _ s => Real.exp (-t ^ 2 * s ^ 2))]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  constructor
  · rw [hJt, hI, mul_pow]
  · rw [hJt, hI]
    congr 1
    show J = (J ^ n) ^ (1 / (n : ℝ))
    rw [one_div, Real.pow_rpow_inv_natCast hJ0 hn.ne']

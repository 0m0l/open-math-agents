import OMAStatements.S_mo_219664
import Mathlib

namespace OMA_H_S
open OMA.S_mo_219664 Filter MeasureTheory

lemma second (y x : ℝ) (h : x ^ 2 + y ^ 2 ≠ 0) :
    deriv (deriv (fun u => logParam u y)) x = (1 / (2 * Real.pi)) * ((y^2 - x^2) / (x^2+y^2)^2) := by
  have hne : ∀ᶠ u in nhds x, u ^ 2 + y ^ 2 ≠ 0 := by
    have : Continuous (fun u : ℝ => u ^ 2 + y ^ 2) := by fun_prop
    exact this.continuousAt.eventually_ne h
  have h1 : deriv (fun u => logParam u y) =ᶠ[nhds x] fun u => (1 / (2 * Real.pi)) * (u / (u^2+y^2)) := by
    filter_upwards [hne] with u hu
    have e : (fun u => logParam u y) = fun u => (1 / (2 * Real.pi)) * (Real.log (u^2+y^2) / 2) := by
      funext v
      unfold logParam
      rw [Real.log_sqrt (by positivity)]
    rw [e]
    apply HasDerivAt.deriv
    have d : HasDerivAt (fun u : ℝ => u^2+y^2) (2*u) u := by
      simpa using (hasDerivAt_pow 2 u).add_const (y^2)
    have := ((d.log hu).div_const 2).const_mul (1 / (2 * Real.pi))
    refine this.congr_deriv ?_
    ring
  rw [h1.deriv_eq]
  apply HasDerivAt.deriv
  have d : HasDerivAt (fun u : ℝ => u^2+y^2) (2*x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const (y^2)
  have := ((hasDerivAt_id x).div d h).const_mul (1 / (2 * Real.pi))
  refine this.congr_deriv ?_
  simp only [id]
  ring

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_219664.main := by
  open OMA.S_mo_219664 Filter MeasureTheory in
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    refine ⟨?_, ?_, ?_⟩
    · unfold green1; rw [min_comm, mul_comm]
    · rintro ⟨hx0, hx1⟩ ⟨hy0, hy1⟩
      unfold green1
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [min_eq_left hy0]; ring
      · rw [min_eq_right hy1]; ring
      · rcases le_total x y with h | h
        · rw [min_eq_left h]; nlinarith
        · rw [min_eq_right h]; nlinarith
      · rcases le_total x y with h | h
        · rw [min_eq_left h]; nlinarith [sq_nonneg (x - 1/2)]
        · rw [min_eq_right h]; nlinarith [sq_nonneg (y - 1/2)]
    · unfold green1; norm_num
  · intro f x hf
    have c1 : Continuous (fun y => y * f y) := by fun_prop
    have c2 : Continuous (fun y => (1-y) * f y) := by fun_prop
    refine ⟨by simp [greenOp], by simp [greenOp], ?_, ?_⟩
    · rintro ⟨hx0, hx1⟩
      have cg : Continuous (fun y => green1 x y * f y) := by unfold green1; fun_prop
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := x) (cg.intervalIntegrable _ _) (cg.intervalIntegrable _ _)]
      unfold greenOp
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      congr 1
      · apply intervalIntegral.integral_congr
        intro y hy
        rw [Set.uIcc_of_le hx0] at hy
        simp only [green1, min_eq_right hy.2]; ring
      · apply intervalIntegral.integral_congr
        intro y hy
        rw [Set.uIcc_of_le hx1] at hy
        simp only [green1, min_eq_left hy.1]; ring
    · have hA : ∀ t, HasDerivAt (fun t => ∫ y in (0:ℝ)..t, y * f y) (t * f t) t := fun t =>
        (c1.integral_hasStrictDerivAt 0 t).hasDerivAt
      have hB : ∀ t, HasDerivAt (fun t => ∫ y in t..(1:ℝ), (1-y) * f y) (-((1-t) * f t)) t := fun t =>
        intervalIntegral.integral_hasDerivAt_left (c2.intervalIntegrable _ _)
          (c2.stronglyMeasurableAtFilter _ _) c2.continuousAt
      have h1 : deriv (greenOp f) = fun t => (∫ y in t..(1:ℝ), (1-y) * f y) - ∫ y in (0:ℝ)..t, y * f y := by
        funext t
        apply HasDerivAt.deriv
        have := (((hasDerivAt_id t).const_sub 1).mul (hA t)).add ((hasDerivAt_id t).mul (hB t))
        refine this.congr_deriv ?_
        simp only [id]; ring
      rw [h1, ((hB x).fun_sub (hA x)).deriv]
      ring
  · intro x y h
    have e : (fun v => logParam x v) = fun v => logParam v x := by
      funext v; unfold logParam; rw [add_comm]
    rw [e, OMA_H_S.second y x h, OMA_H_S.second x y (by rwa [add_comm])]
    rw [add_comm (y^2) (x^2)]
    ring
  · intro V _ _ L P K u f m h
    refine ⟨?_, geom_sum_mul_neg K m⟩
    intro hu
    rw [← h, LinearMap.comp_apply, hu]
  · intro E _ _ K q u₁ u₂ g hq hq1 hK
    have b : ∀ m : ℕ, ‖(K ^ m) u₁‖ ≤ q ^ m * ‖u₁‖ := by
      intro m
      induction m with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', Module.End.mul_apply, pow_succ', mul_assoc]
        exact (hK _).trans (mul_le_mul_of_nonneg_left ih hq)
    refine ⟨b, ?_, ?_⟩
    · refine squeeze_zero (fun _ => norm_nonneg _) b ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).mul_const ‖u₁‖
    · intro h1 h2
      have e : K (u₁ - u₂) = u₁ - u₂ := by
        rw [map_sub]
        have := h1.trans h2.symm
        rw [sub_eq_sub_iff_sub_eq_sub] at this
        exact this.symm
      have := hK (u₁ - u₂)
      rw [e] at this
      have h0 : ‖u₁ - u₂‖ = 0 := by
        nlinarith [norm_nonneg (u₁ - u₂)]
      exact sub_eq_zero.1 (norm_eq_zero.1 h0)

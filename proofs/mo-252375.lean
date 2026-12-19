import OMAStatements.S_mo_252375
import Mathlib

/-!
The statement is false: take a = -10, t = 1, k = 1 and g the indicator of [1, 2].
The right side is exp (-2) while the left side is at least exp 12, since on [1, 2]
the weight exp (-2 (x^2 - 10)) is at least exp 12.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_252375.main) := by
  intro h
  have hg : MeasureTheory.MemLp ((Set.Icc (1:ℝ) 2).indicator fun _ => (1:ℂ)) 2
      MeasureTheory.volume :=
    MeasureTheory.memLp_indicator_const 2 measurableSet_Icc (1:ℂ) (Or.inr measure_Icc_lt_top.ne)
  have key := h (-10) 1 1 one_pos zero_le_one _ hg
  have hn : ∀ x : ℝ, ‖(Set.Icc (1:ℝ) 2).indicator (fun _ => (1:ℂ)) x‖ ^ 2
      = (Set.Icc (1:ℝ) 2).indicator 1 x := by
    intro x
    by_cases hx : x ∈ Set.Icc (1:ℝ) 2 <;> simp [hx]
  have hF : ∀ x : ℝ, Real.exp (-2*1*(x^2+(-10))) * (Set.Icc (1:ℝ) 2).indicator 1 x
      = (Set.Icc (1:ℝ) 2).indicator (fun x => Real.exp (-2*1*(x^2+(-10)))) x := by
    intro x
    by_cases hx : x ∈ Set.Icc (1:ℝ) 2 <;> simp [hx]
  have hS : ∀ x, x ∉ {x : ℝ | 1 ≤ |x|} →
      (Set.Icc (1:ℝ) 2).indicator (fun x => Real.exp (-2*1*(x^2+(-10)))) x = 0 := by
    intro x hx
    apply Set.indicator_of_notMem
    intro hx'
    exact hx (show (1:ℝ) ≤ |x| from hx'.1.trans (le_abs_self x))
  simp only [hn, hF] at key
  rw [MeasureTheory.integral_indicator_one measurableSet_Icc, Real.volume_real_Icc_of_le (by norm_num),
    MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hS,
    MeasureTheory.integral_indicator measurableSet_Icc] at key
  have hlow := MeasureTheory.setIntegral_ge_of_const_le (c := Real.exp 12) measurableSet_Icc
    measure_Icc_lt_top.ne (fun x hx => Real.exp_le_exp.2 (by nlinarith [hx.1, hx.2]))
    ((by fun_prop : Continuous fun x : ℝ => Real.exp (-2*1*(x^2+(-10)))).integrableOn_Icc
      (μ := MeasureTheory.volume) (a := (1:ℝ)) (b := 2))
  rw [Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul] at hlow
  have hlt : Real.exp (-2*1*1^2) < Real.exp 12 := Real.exp_lt_exp.2 (by norm_num)
  linarith

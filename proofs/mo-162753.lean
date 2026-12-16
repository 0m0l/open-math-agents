import OMAStatements.S_mo_162753

open OMA.S_mo_162753

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_162753.main) := by
  intro preserves
  -- The only nonzero component is cos(2πx) in the dy ⊗ dy slot.
  let h : Tensor := fun i j p => if i = 1 ∧ j = 1 then Real.cos (2 * Real.pi * p.1) else 0
  have hperiod (x : ℝ) : Real.cos (2 * Real.pi * (x + 1)) = Real.cos (2 * Real.pi * x) := by
    rw [mul_add, mul_one, Real.cos_add_two_pi]
  have ht : FlatUnitVolumeTangent h := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [h] <;> fun_prop
    · intro i j x y
      fin_cases i <;> fin_cases j <;> simp [h, hperiod]
    · intro i j p
      fin_cases i <;> fin_cases j <;> simp [h]
    · intro j x y
      fin_cases j <;> simp [h]
    · have hfreq : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      simp [h, intervalIntegral.integral_const,
        intervalIntegral.integral_comp_mul_left Real.cos hfreq]
  have hsymm := (preserves h ht).2.2.1 0 1 (0, 0)
  norm_num [starFirst, h] at hsymm

import OMAStatements.S_mo_162753
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_162753.main) := by
  intro hmain
  let h : OMA.S_mo_162753.Tensor := fun i j p =>
    if i = 0 ∧ j = 0 then Real.cos (2 * Real.pi * p.2) else 0
  have hc : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun p : ℝ × ℝ => Real.cos (2 * Real.pi * p.2)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd)
  have hint : (∫ y in (0:ℝ)..1, Real.cos (2 * Real.pi * y)) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left (fun y => Real.cos y) (by positivity : (2 * Real.pi) ≠ 0)]
    simp [integral_cos]
  have H : OMA.S_mo_162753.FlatUnitVolumeTangent h := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i j
      by_cases hij : i = 0 ∧ j = 0
      · simp only [h, hij, and_self, if_true]; exact hc
      · simp only [h, hij, if_false]; exact contDiff_const
    · intro i j x y
      by_cases hij : i = 0 ∧ j = 0
      · simp only [h, hij, and_self, if_true]
        refine ⟨trivial, ?_⟩
        rw [show 2 * Real.pi * (y + 1) = 2 * Real.pi * y + 2 * Real.pi by ring, Real.cos_add_two_pi]
      · simp only [h, hij, if_false]; exact ⟨trivial, trivial⟩
    · intro i j p
      simp only [h]
      fin_cases i <;> fin_cases j <;> simp
    · intro j x y
      fin_cases j <;> simp [h]
    · simp only [h]
      simp [hint]
  have h2 := (hmain h H).2.2.1 0 1 (0, 0)
  simp [OMA.S_mo_162753.starFirst, h] at h2

import OMAStatements.S_mo_376513
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_376513.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro μ _
    constructor
    · intro h
      have h0 : Complex.exp (0 : ℂ) =
          (⟨charFun μ, continuous_charFun⟩ : C(ℝ, ℂ)) 0 := by
        simp
      exact Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
        ⟨charFun μ, continuous_charFun⟩ h0 (fun a => by simpa using h a)
    · rintro ⟨ψ, ⟨-, h⟩, -⟩ t
      rw [← h]
      exact Complex.exp_ne_zero _
  · intro μ _ ψ hψ
    constructor
    · intro h
      refine ⟨ψ, ⟨⟨hψ, h⟩, rfl⟩, ?_⟩
      rintro χ ⟨-, rfl⟩
      rfl
    · rintro ⟨χ, ⟨⟨-, h⟩, rfl⟩, -⟩
      exact h
  · refine ⟨ProbabilityTheory.bernoulliMeasure 0 1
        ⟨1 / 2, by norm_num, by norm_num⟩, inferInstance, Real.pi, ?_⟩
    rw [charFun_apply_real, ProbabilityTheory.integral_bernoulliMeasure]
    simp [Complex.exp_pi_mul_I]
    norm_num

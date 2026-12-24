import OMAStatements.S_mo_154835
import Mathlib

open MeasureTheory OMA.S_mo_154835 Complex

theorem OMA.solution : type_of% @OMA.S_mo_154835.main := by
  intro n D hD μ ν _ _ h
  apply Measure.ext_of_charFun
  have hproj : ∀ (ρ : Measure (E n)) (w : E n) (r : ℝ), charFun ρ (r • w) =
      ∫ s, exp (((r * s : ℝ) : ℂ) * I) ∂(ρ.map (fun x => inner ℝ x w)) := by
    intro ρ w r
    rw [charFun_apply, integral_map]
    · congr 1; funext x
      rw [real_inner_smul_right]
    · exact (continuous_id.inner continuous_const).aemeasurable
    · exact (by fun_prop : Continuous fun s : ℝ => exp (((r * s : ℝ) : ℂ) * I)).aestronglyMeasurable
  apply Continuous.ext_on hD continuous_charFun continuous_charFun
  rintro v ⟨w, hw, r, rfl⟩
  rw [hproj μ w r, hproj ν w r, h w hw]

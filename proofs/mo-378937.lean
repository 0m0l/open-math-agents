import OMAStatements.S_mo_378937
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

open OMA.S_mo_378937
open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_378937.main := by
  intro α _ μ Q₀ Q₁ h₀ h₀₂ h₂₁ f hf₀ hf₁
  have hpos₀ : 0 < Q₀ := lt_trans zero_lt_one h₀
  have hpos₁ : 0 < Q₁ := lt_trans (by norm_num) h₂₁
  have hint (q : ℝ) (hq : 0 < q) (hf : MemLp f (ENNReal.ofReal q) μ) :
      (∫⁻ x, ‖f x‖ₑ ^ q ∂μ) < ∞ := by
    have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (ENNReal.ofReal_ne_zero_iff.mpr hq) ENNReal.ofReal_ne_top hf.2
    simpa only [ENNReal.toReal_ofReal hq.le] using h
  refine ⟨hf₀.1, (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
    two_ne_zero ENNReal.ofNat_ne_top).2 ?_⟩
  rw [ENNReal.toReal_ofNat]
  calc
    (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ≤
        ∫⁻ x, ‖f x‖ₑ ^ Q₀ + ‖f x‖ₑ ^ Q₁ ∂μ := by
      apply lintegral_mono
      intro x
      by_cases hx : ‖f x‖ₑ ≤ 1
      · exact (ENNReal.rpow_le_rpow_of_exponent_ge hx h₀₂.le).trans le_self_add
      · exact (ENNReal.rpow_le_rpow_of_exponent_le (le_of_not_ge hx) h₂₁.le).trans le_add_self
    _ < ∞ := by
      have hm : AEMeasurable (fun x => ‖f x‖ₑ ^ Q₀) μ :=
        ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hf₀.1.aemeasurable.enorm
      rw [lintegral_add_left' hm]
      exact ENNReal.add_lt_top.mpr ⟨hint Q₀ hpos₀ hf₀, hint Q₁ hpos₁ hf₁⟩

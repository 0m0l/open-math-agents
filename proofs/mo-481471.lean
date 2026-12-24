import OMAStatements.S_mo_481471
import Mathlib
-- Credit: @pankajarm
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace OMA.W4mo481471
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

theorem sup_top (x : ℝ) (hx : x ≠ 0) : (⨆ a : ℝ, ENNReal.ofReal |a * x|) = ⊤ := by
  rw [iSup_eq_top]
  intro b hb
  refine ⟨(b.toReal + 1) / x, ?_⟩
  have hx' : |x| ≠ 0 := abs_ne_zero.mpr hx
  rw [div_mul_cancel₀ _ hx, abs_of_pos (by positivity)]
  rw [ENNReal.lt_ofReal_iff_toReal_lt hb.ne]
  linarith

end OMA.W4mo481471

theorem OMA.solution : type_of% @OMA.S_mo_481471.main := by
  intro Ω m P _ B F hB
  refine ⟨fun a => isStoppingTime_const F _, fun a => adapted_const F a, fun _ _ => le_rfl,
    fun _ => continuous_const, fun _ => continuous_fst, fun a => ⟨|a|, fun _ _ => le_rfl⟩, ?_⟩
  have hlaw := hB.hasLaw_sub 1 0
  have h0 : P {ω | (B 1 - B 0) ω = 0} = 0 := by
    rw [hlaw.measure_eq (p := fun x => x = 0) (measurableSet_singleton 0)]
    have hv : nndist ((1 : ℝ≥0) : ℝ) ((0 : ℝ≥0) : ℝ) ≠ 0 := by simp
    exact @measure_singleton _ _ _ (nullSingletonClass_gaussianReal hv) 0
  have hae : ∀ᵐ ω ∂P, (⨆ a : ℝ, ENNReal.ofReal |OMA.S_mo_481471.terminal B a ω|) = ⊤ := by
    rw [ae_iff]
    refine measure_mono_null ?_ h0
    intro ω hω
    change (B 1 - B 0) ω = 0
    rw [Pi.sub_apply]
    by_contra hne
    exact hω (OMA.W4mo481471.sup_top (B 1 ω - B 0 ω) hne)
  rw [lintegral_congr_ae hae]
  simp

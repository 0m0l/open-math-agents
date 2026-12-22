import OMAStatements.S_mo_271268
import Mathlib
open MeasureTheory Set Filter
namespace P
 noncomputable def g (x : ℝ) : ℝ := if x = 0 then 1 else |x|
 lemma gae : g =ᵐ[volume] (fun x : ℝ => |x|) := by
  have hz : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff]
  filter_upwards [hz] with x hx
  simp [g, hx]
 lemma gi : IntegrableOn g (Icc (-1 : ℝ) 1) := by
  exact (continuous_abs.integrableOn_Icc).congr (ae_restrict_of_ae gae.symm)
 lemma gint : (∫ x in Icc (-1 : ℝ) 1, g x) = 1 := by
  rw [integral_congr_ae (ae_restrict_of_ae gae)]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (continuous_abs.intervalIntegrable (-1) 0)
    (continuous_abs.intervalIntegrable 0 1)]
  have hl : (∫ x : ℝ in -1..0, |x|) = ∫ x : ℝ in -1..0, -x := by
    apply intervalIntegral.integral_congr
    intro x hx
    exact abs_of_nonpos (by simpa using hx.2)
  have hr : (∫ x : ℝ in 0..1, |x|) = ∫ x : ℝ in 0..1, x := by
    apply intervalIntegral.integral_congr
    intro x hx
    exact abs_of_nonneg (by simpa using hx.1)
  rw [hl, hr, intervalIntegral.integral_neg]
  norm_num
end P
 theorem OMA.solution : type_of% @OMA.S_mo_271268.main := by
  intro H
  have hi := H (fun _ => (1 / 2 : ℝ)) P.g (by intros; norm_num)
    (by intro x hx; by_cases h : x = 0 <;> simp [P.g, h, abs_pos])
    (continuous_const.integrableOn_Icc) P.gi (by norm_num [integral_const, Real.volume_Icc]) P.gint
  have hinv : IntegrableOn (fun x : ℝ => x⁻¹) (Ioc 0 1) := by
    have hh := (hi.mono_set (show Ioc (0 : ℝ) 1 ⊆ Icc (-1 : ℝ) 1 by intro x hx; constructor <;> linarith [hx.1, hx.2])).const_mul 2
    apply hh.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    simp [P.g, ne_of_gt hx.1, abs_of_pos hx.1]
    ring
  have hv : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0 1 := by
    constructor
    · exact hinv
    · simp
  have hc := intervalIntegrable_inv_iff.mp hv
  norm_num [Set.uIcc] at hc

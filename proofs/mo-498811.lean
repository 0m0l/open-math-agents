import OMAStatements.S_mo_498811
import Mathlib
open MeasureTheory Set
open OMA.S_mo_498811
 theorem OMA.solution : type_of% @OMA.S_mo_498811.main := by
  intro N hN
  have hc : Continuous (wave N) := by unfold wave; fun_prop
  have hr : ∀ t, wave N t ∈ Ico (0 : ℝ) 1 := by
    intro t
    have h1 := Real.neg_one_le_cos ((2 * Real.pi * N) * t)
    have h2 := Real.cos_le_one ((2 * Real.pi * N) * t)
    constructor <;> dsimp [wave] <;> linarith
  have hm : occupation N (Ico 0 1) = 1 := by
    rw [occupation, Measure.map_apply hc.measurable measurableSet_Ico]
    have hp : wave N ⁻¹' Ico 0 1 = univ := Set.eq_univ_of_forall hr
    rw [hp]
    norm_num
  have hi : (∫ t in (0 : ℝ)..1, wave N t) = 1 / 2 := by
    have hz : (2 * Real.pi * (N : ℝ)) ≠ 0 := by positivity
    have hcont : Continuous (fun t : ℝ => Real.cos ((2 * Real.pi * N) * t) / 4) := by fun_prop
    unfold wave
    rw [intervalIntegral.integral_add intervalIntegrable_const (hcont.intervalIntegrable 0 1)]
    simp only [intervalIntegral.integral_div]
    rw [intervalIntegral.integral_comp_mul_left _ hz]
    have hs : Real.sin (2 * Real.pi * (N : ℝ)) = 0 := by
      have he : 2 * Real.pi * (N : ℝ) = (N * 2 : ℕ) * Real.pi := by push_cast <;> ring
      rw [he, Real.sin_nat_mul_pi]
    simp [integral_cos, hs]

  have ho : (∫ x, x ∂occupation N) = 1 / 2 := by
    change (∫ x, id x ∂Measure.map (wave N) (volume.restrict (Ioc 0 1))) = 1 / 2
    rw [integral_map hc.measurable.aemeasurable continuous_id.aestronglyMeasurable]
    change (∫ t in Ioc (0 : ℝ) 1, wave N t) = 1 / 2
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] <;> exact hi
  have ht : timeRule N = 3 / 4 := by
    have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hN)
    have hs : ∀ k : ℕ, wave N ((k : ℝ) / N) = 3 / 4 := by
      intro k
      unfold wave
      have he : (2 * Real.pi * (N : ℝ)) * ((k : ℝ) / N) = (k : ℝ) * (2 * Real.pi) := by field_simp <;> ring
      rw [he, Real.cos_nat_mul_two_pi] <;> norm_num
    simp [timeRule, hs, hn]
  have hv : valueRule N = 1 / 2 := by simp [valueRule, hm]
  refine ⟨hc, hr, hm, hi, ho, hv, ht, ?_, ?_⟩ <;> simp only [hv, ht, hi] <;> norm_num

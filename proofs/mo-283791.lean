import OMAStatements.S_mo_283791
import Mathlib

namespace OMA.S_mo_283791.Proof

open MeasureTheory Set

def R1 : Set (ℝ × ℝ) := regionBetween (fun _ => (1 : ℝ) / 2) (fun x => x + 1 / 2) (Ioo 0 (1 / 2))
def R2 : Set (ℝ × ℝ) := regionBetween (fun x => x - 1 / 2) (fun _ => (1 : ℝ) / 2) (Ioo (1 / 2) 1)

theorem split : OMA.S_mo_283791.triangleCuts = R1 ∪ R2 := by
  ext ⟨x, y⟩
  simp only [OMA.S_mo_283791.triangleCuts, R1, R2, regionBetween, mem_setOf_eq, mem_union,
    mem_Ioo, mem_Icc]
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_right h]
    constructor
    · rintro ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩, h1, h2, h3⟩
      left
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · rintro (⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩)
      · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith
      · exfalso; linarith
  · rw [min_eq_right h, max_eq_left h]
    constructor
    · rintro ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩, h1, h2, h3⟩
      right
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · rintro (⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩)
      · exfalso; linarith
      · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith

theorem vol1 : volume R1 = ENNReal.ofReal (1 / 8) := by
  rw [R1, Measure.volume_eq_prod, volume_regionBetween_eq_integral]
  · congr 1
    simp only [Pi.sub_apply, add_sub_cancel_right]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
    simp only [integral_id]
    norm_num
  · exact integrableOn_const (by simp) (by simp)
  · exact (continuous_id.add continuous_const).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  · exact measurableSet_Ioo
  · intro x hx; simp only [mem_Ioo] at hx; linarith

theorem vol2 : volume R2 = ENNReal.ofReal (1 / 8) := by
  rw [R2, Measure.volume_eq_prod, volume_regionBetween_eq_integral]
  · congr 1
    simp only [Pi.sub_apply]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
    have : ∀ x : ℝ, (1 : ℝ) / 2 - (x - 1 / 2) = 1 - x := fun x => by ring
    simp only [this]
    rw [intervalIntegral.integral_sub (by simp) (by simp)]
    simp only [intervalIntegral.integral_const, integral_id, smul_eq_mul]
    norm_num
  · exact (continuous_id.sub continuous_const).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  · exact integrableOn_const (by simp) (by simp)
  · exact measurableSet_Ioo
  · intro x hx; simp only [mem_Ioo] at hx; linarith

end OMA.S_mo_283791.Proof

open MeasureTheory Set OMA.S_mo_283791.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_283791.main := by
  rw [split, measure_union]
  · rw [vol1, vol2, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    rw [show (1 : ℝ) / 8 + 1 / 8 = 1 / 4 by norm_num, ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  · rw [Set.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp only [R1, R2, regionBetween, mem_setOf_eq, mem_Ioo] at h1 h2
    linarith [h1.1.2, h2.1.1]
  · exact measurableSet_regionBetween (by fun_prop) (by fun_prop) measurableSet_Ioo

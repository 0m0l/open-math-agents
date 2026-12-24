import OMAStatements.S_mo_136063
import Mathlib
open OMA.S_mo_136063 MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_136063.main := by
  refine ⟨⟨fun x => x⁻¹, fun x => if 1 ≤ x then 1 else 0, fun ⟨f, hf⟩ => ?_⟩, ⟨0, fun x => 2 * x, 0, 1, continuous_const, by fun_prop, continuous_const, continuous_const, fun t ht => by simp, fun t ht => ⟨(by fun_prop : Continuous fun s => 2 * (t - s) * 1).intervalIntegrable .., by simp [intervalIntegral.integral_comp_sub_left (fun x => x)]; field_simp⟩, 1, one_pos, by simp⟩⟩
  have heq t (ht : 0 < t) (h1 : t < 1) : f t = t⁻¹ := by
    have := (hf t ht).2
    rwa [intervalIntegral.integral_congr (g := fun _ => 0) fun s hs => (?_ : (if 1 ≤ t - s then (1 : ℝ) else 0) * f s = 0), intervalIntegral.integral_zero, mul_zero, add_zero] at this
    rw [uIcc_of_le ht.le] at hs
    simp [show ¬1 ≤ t - s by linarith [hs.1]]
  have := ((hf 2 two_pos).1.mono_set (uIcc_subset_uIcc left_mem_uIcc (by norm_num [mem_uIcc] : (1 / 2 : ℝ) ∈ uIcc 0 2))).congr (g := fun x : ℝ => x⁻¹) fun x hx => by
    rw [uIoc_of_le (by norm_num)] at hx
    simp [show 1 ≤ 2 - x by linarith [hx.2], heq x hx.1 (by linarith [hx.2])]
  simp at this

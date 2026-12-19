import OMAStatements.S_mo_152261
import Mathlib

open Set Filter MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_152261.main := by
  intro a S C hS hC Z
  obtain ⟨z, hz⟩ := exists_nat_gt (max (Real.exp C) Z + 1)
  have h1 := le_max_left (Real.exp C) Z
  have h2 := le_max_right (Real.exp C) Z
  have h3 := Real.add_one_le_exp C
  have hl : C < Real.log z := by rw [Real.lt_log_iff_exp_lt] <;> linarith
  let T := ((Finset.range z).erase 0).image fun d : ℕ => Real.log d / Real.log z
  have hT := T.finite_toSet
  refine ⟨z, by exact_mod_cast (by linarith : (Z:ℝ) < z), by exact_mod_cast (by linarith : (1:ℝ) < z), fun x => if x ∈ T then 0 else 1, T, fun x => by beta_reduce; split_ifs <;> simp, fun x hx => ?_, ?_⟩
  · have e : (fun x => if x ∈ T then (0:ℝ) else 1) =ᶠ[nhds x] fun _ => 1 := by
      filter_upwards [hT.isClosed.isOpen_compl.mem_nhds hx] with y hy
      simp [show y ∉ T from hy]
    exact ⟨contDiffAt_const.congr_of_eventuallyEq e, by simp [e.deriv_eq, hx]⟩
  rw [Finset.sum_eq_zero fun d hd => by simp [T, Finset.mem_image_of_mem _ hd], intervalIntegral.integral_congr_ae (g := fun _ => 1) ?_]
  · simp [abs_of_pos hS, abs_of_pos (by linarith : 0 < Real.log z)]
    nlinarith
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hT.measure_zero volume)] with x hx
  simp [show x ∉ T from hx]

import OMAStatements.S_mo_371955
import Mathlib

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_371955.main := by
  intro f
  have h : ∀ t ≥ (1:ℝ), (∫ s in (0:ℝ)..t, f s) = 1 := fun t ht => by
    simp [f, intervalIntegral.integral_of_le (zero_le_one.trans ht)]
    rw [inter_comm, Ioc_inter_Iic, min_eq_right ht]
    simp
  refine ⟨h, ?_, fun hI => not_integrableOn_Ioi_inv (a := (1:ℝ)) (hI.congr_fun (fun x hx => ?_) measurableSet_Ioi)⟩
  · rw [intervalIntegral.integral_congr (g := id) fun x hx => by simp_all [f, uIcc_of_le]]
    norm_num
  · have : 0 < x := zero_lt_one.trans hx
    simp [h x hx.le]
    field_simp

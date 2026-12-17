import OMAStatements.S_mo_72143
import Mathlib

open Matrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_72143.main) := by
  intro h
  obtain ⟨F, hF⟩ := h 2
  have e (b : ℂ) : !![0, 1; 1, b]⁻¹ *ᵥ ![0, 1] = ![1, 0] := by
    ext i; fin_cases i <;> simp [inv_def, adjugate_fin_two, det_fin_two]
  have h0 := hF !![0, 1; 1, 0] 2 ![0, 1] (by simp [det_fin_two]) (by norm_num [one_fin_two, det_fin_two])
  have h1 := hF !![0, 1; 1, 1] 2 ![0, 1] (by simp [det_fin_two]) (by norm_num [one_fin_two, det_fin_two])
  rw [e] at h0 h1; rw [← h1] at h0
  have := congrFun h0 0
  norm_num [one_fin_two, inv_def, adjugate_fin_two, det_fin_two, mulVec, dotProduct, Fin.sum_univ_two] at this

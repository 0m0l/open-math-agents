import OMAStatements.S_mo_52732
import Mathlib

open MeasureTheory BoxIntegral in
theorem OMA.solution : type_of% @OMA.S_mo_52732.main := by
  intro f _ hf
  have hsub : (OMA.S_mo_52732.unitSquare : Set (Fin 2 → ℝ)) ⊆ Set.Icc (0 : Fin 2 → ℝ) 1 :=
    Box.coe_subset_Icc
  have h := (hf.mono_set hsub).hasBoxIntegral IntegrationParams.Henstock rfl
  have he : ∫ x in (OMA.S_mo_52732.unitSquare : Set (Fin 2 → ℝ)), f x
      = ∫ x in Set.Icc (0 : Fin 2 → ℝ) 1, f x := by
    apply setIntegral_congr_set
    exact Box.coe_ae_eq_Icc _
  rw [← he]
  exact h

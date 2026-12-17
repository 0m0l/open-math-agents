import OMAStatements.S_mo_233413
import Mathlib

open OMA.S_mo_233413 in
theorem OMA.solution : type_of% @OMA.S_mo_233413.main := by
  refine ⟨isConnected_iff_connectedSpace.mp (isConnected_Icc zero_le_one), ?_⟩
  rintro ⟨mul, hmul⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have e : leftHalf ⟨1, h1⟩ = rightHalf ⟨0, h0⟩ := by
    apply Subtype.ext
    show (1 : ℝ) / 2 = (0 + 1) / 2
    norm_num
  have a := (hmul (ContinuousMap.const I ⟨0, h0⟩) (ContinuousMap.const I ⟨1, h1⟩) ⟨1, h1⟩).1
  have b := (hmul (ContinuousMap.const I ⟨0, h0⟩) (ContinuousMap.const I ⟨1, h1⟩) ⟨0, h0⟩).2
  rw [e] at a
  rw [a] at b
  have c := congrArg Subtype.val b
  simp at c

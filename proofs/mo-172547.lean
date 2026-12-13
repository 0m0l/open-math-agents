import OMAStatements.S_mo_172547
import Mathlib

open OMA.S_mo_172547 in
theorem OMA.solution : type_of% @OMA.S_mo_172547.main := by
  rintro ⟨C, hC, H⟩
  have h := H (fun _ => 1) ⟨contDiff_const, fun x => rfl⟩
  have hh : h1 (fun _ => (1 : ℝ)) = 1 := by
    simp [h1]
  have hd : dualSize (fun _ => (1 : ℝ)) ≤ 0 := by
    apply Real.sSup_nonpos
    rintro a ⟨v, -, -, rfl⟩
    simp
  rw [hh] at h
  linarith

import OMAStatements.S_mo_455541
open OMA.S_mo_455541

-- DefTwo at the zero section gives a strictly positive wedge coefficient of the zero tuple,
-- but every minor of the zero tuple vanishes (row p of the matrix is zero), so X is empty.
theorem OMA.solution : type_of% @OMA.S_mo_455541.main := fun p q _ _ X S ev z hz A =>
  have H (h : DefTwo A ev) : IsEmpty X := ⟨fun x => by
    have k (a : Fin p → _) : minor a (fun _ : Fin q => 0) = 0 := Matrix.det_eq_zero_of_row_eq_zero ⟨p, by omega⟩ (by simp [Fin.addCases])
    simpa [wedgeCoeff, hz, k] using (h (fun _ => z) x).2⟩
  ⟨⟨H, fun h _ => h.elim⟩, fun h => (H h).elim⟩

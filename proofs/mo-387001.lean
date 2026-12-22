import OMAStatements.S_mo_387001

namespace OMA.P_mo_387001

open OMA.S_mo_387001

theorem solution : type_of% @OMA.S_mo_387001.main := by
  intro X Y Z
  constructor
  · unfold F
    rw [← MeasureTheory.integral_neg]
    congr 1; ext p
    simp [columns, Matrix.det_fin_three]
    ring
  · unfold F
    have h0 : (fun p : V => (columns (X p) (X p) (Z p)).det) = fun _ => 0 := by
      ext p
      simp [columns, Matrix.det_fin_three]
    rw [h0, MeasureTheory.integral_zero]


end OMA.P_mo_387001

theorem OMA.solution : type_of% @OMA.S_mo_387001.main :=
  OMA.P_mo_387001.solution

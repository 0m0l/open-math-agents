import OMAStatements.S_mo_465841
import Mathlib.Tactic

open OMA.S_mo_465841

private theorem eq_mat2 {A B : Mat2}
    (h11 : A.1 = B.1) (h12 : A.2.1 = B.2.1)
    (h21 : A.2.2.1 = B.2.2.1) (h22 : A.2.2.2 = B.2.2.2) : A = B :=
  Prod.ext h11 (Prod.ext h12 (Prod.ext h21 h22))

theorem OMA.solution : type_of% @OMA.S_mo_465841.main := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?killing⟩
    case killing =>
      rintro ⟨h1, x1, y1⟩ ⟨h2, x2, y2⟩
      simp only [killingSL2, tr2, mul2, sl2]
      ring
    all_goals
      apply eq_mat2 <;> norm_num [comm2, sub2, mul2, smul2, matJ, sl2]
  · intro a b ap bp
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      (try apply eq_mat2) <;>
      simp only [comm2, sub2, tr2, mul2, smul2, matJ, symMat, sl2] <;> ring
  · intro a b ap bp
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [wpIntegrand, coframeWedgeTr, lcBochnerIntegrand, comm2, sub2,
        tr2, mul2, smul2, matJ, symMat, sl2] <;> ring

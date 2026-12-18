import OMAStatements.S_mo_503981

open OMA.S_mo_503981 in
theorem OMA.solution : type_of% @OMA.S_mo_503981.main := by
  intro R _
  refine ⟨?_, ?_, ?_⟩
  · intro a p
    have h0 := p.property.1
    have hu : (a : R) * ↑a⁻¹ = 1 := a.mul_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [contract, cocharacter, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul,
        dotProduct, h0]
    all_goals first | linear_combination (-(p.val 0 0)) * hu | ring1
  · intro a
    constructor
    · intro h
      have h1 := congrArg (fun q => q.1.val 0 1)
        (h (⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩, 1))
      simp [rees, diagonalAction, contract] at h1
      have h2 : (a : R) * a = a * 1 := by linear_combination h1
      exact Units.ext (by simpa using a.isUnit.mul_left_cancel h2)
    · rintro rfl q
      refine Prod.ext (Subtype.ext ?_) rfl
      ext i j
      fin_cases i <;> fin_cases j <;> simp [rees, diagonalAction, contract]
  · intro a q
    refine Prod.ext (Subtype.ext ?_) rfl
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rees, diagonalAction, sourceAction, contract] <;> ring

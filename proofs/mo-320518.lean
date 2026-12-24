import OMAStatements.S_mo_320518

-- Credit: @pankajarm

open OMA.S_mo_320518
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_320518.main := by
  intro R _ n A
  dsimp only
  intro h
  have hA : A ∈ Matrix.symplecticGroup (Fin n) R :=
    SymplecticGroup.mem_iff'.2 h
  let S : Matrix.symplecticGroup (Fin n) R := ⟨A, hA⟩
  have hleft : (-Matrix.J (Fin n) R * Aᵀ * Matrix.J (Fin n) R) * A = 1 := by
    simpa only [Matrix.neg_mul] using SymplecticGroup.inv_left_mul_aux hA
  refine ⟨SymplecticGroup.symplectic_det hA, hleft, mul_eq_one_comm.mp hleft,
    SymplecticGroup.mem_iff.mp hA, ?_⟩
  exact SymplecticGroup.mem_iff'.mp (S⁻¹).property

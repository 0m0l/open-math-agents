import OMAStatements.S_mo_260014

open OMA.S_mo_260014

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_260014.main) := by
  intro h
  let D : FiberProductQuantumData (ℚ × ℚ) ℚ ℚ ℚ ℚ :=
    { pullX := Algebra.ofId ℚ (ℚ × ℚ)
      pullZ := AlgHom.id ℚ ℚ
      pullW_X := AlgHom.fst ℚ ℚ ℚ
      pullW_Z := AlgHom.id ℚ ℚ
      pullW_eq := by ext x
      pullP_X := AlgHom.fst ℚ ℚ ℚ
      pullP_Y := AlgHom.id ℚ ℚ }
  obtain ⟨e, hl, _⟩ := (h D).1
  have he := e.injective ((hl (0, 0)).trans (hl (0, 1)).symm)
  have hp := congrArg (Algebra.TensorProduct.rid ℚ ℚ (ℚ × ℚ)) he
  simp [Algebra.TensorProduct.includeLeft_apply] at hp

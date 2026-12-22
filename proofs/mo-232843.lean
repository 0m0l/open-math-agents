import OMAStatements.S_mo_232843

-- Problem: Exterior power of a torsion-free sheaf on a DVR
-- Credit: @gfreestates-stack

open Module

theorem OMA.solution : type_of% @OMA.S_mo_232843.main := fun R A M _ _ _ _ _ _ _ _ _ _ _ _ _ n =>
  let _ := compHom (⋀[A]^n M) (algebraMap R A)
  have : IsScalarTower R A (⋀[A]^n M) :=
    ⟨fun r a x => by
      rw [Algebra.smul_def, mul_smul]
      rfl⟩
  have : Free A M := free_of_finite_type_torsion_free'
  Flat.trans R A _

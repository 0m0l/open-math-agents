import OMAStatements.S_mo_230947

private theorem groupRingHom_unique (f g : AddMonoidAlgebra ℤ ℤ →+* ZMod 2) : f = g := by
  have basisImage (h : AddMonoidAlgebra ℤ ℤ →+* ZMod 2) (n : ℤ) :
      h (AddMonoidAlgebra.single n 1) = 1 := by
    have hprod : h (AddMonoidAlgebra.single n 1) * h (AddMonoidAlgebra.single (-n) 1) = 1 := by
      rw [← map_mul, AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul]
      exact map_one h
    have hcases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases hcases (h (AddMonoidAlgebra.single n 1)) with hzero | hone
    · rw [hzero, zero_mul] at hprod
      exact (zero_ne_one hprod).elim
    · exact hone
  apply AddMonoidAlgebra.ringHom_ext'
  · exact Subsingleton.elim _ _
  · apply DFunLike.ext
    intro n
    change f (AddMonoidAlgebra.single n.toAdd 1) = g (AddMonoidAlgebra.single n.toAdd 1)
    rw [basisImage f, basisImage g]

theorem OMA.solution : type_of% @OMA.S_mo_230947.main := by
  rintro ⟨e⟩
  let f := (TensorAlgebra.lift ℤ (0 : ℤ →ₗ[ℤ] ZMod 2)).toRingHom
  let g := (TensorAlgebra.lift ℤ (Algebra.linearMap ℤ (ZMod 2))).toRingHom
  have heq : f.comp e.symm.toRingHom = g.comp e.symm.toRingHom := groupRingHom_unique _ _
  have h := DFunLike.congr_fun heq (e (TensorAlgebra.ι ℤ (1 : ℤ)))
  simp [f, g] at h

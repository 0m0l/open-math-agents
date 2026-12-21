import OMAStatements.S_mo_442333

open OMA.S_mo_442333

theorem OMA.solution : type_of% @OMA.S_mo_442333.main := by
  intro k _ _ d hd B _ _ D
  have hcoord : ∀ i j t, D.basis.coord t (D.basis i * D.basis j) = D.Φ i j t := by
    intro i j t
    rw [D.mult_table]
    simp only [map_sum, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single t]
    · simp
    · intro m _ hmt
      simp [hmt]
    · simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i l
    have h := hcoord ⟨0, hd⟩ i l
    rw [D.basis_zero, one_mul] at h
    rw [← h]
    simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  · intro i l
    have h := hcoord i ⟨0, hd⟩ l
    rw [D.basis_zero, mul_one] at h
    rw [← h]
    simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  · intro i j l
    rw [← hcoord i j l, mul_comm (D.basis i) (D.basis j), hcoord j i l]
  · intro i j l t
    have key := congrArg (D.basis.coord t) (mul_assoc (D.basis i) (D.basis j) (D.basis l))
    simp only [D.mult_table, Finset.sum_mul, Finset.mul_sum, map_sum, map_smul,
      smul_mul_assoc, mul_smul_comm, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply, smul_eq_mul] at key
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at key
    exact key
  · intro i j
    rw [D.mult_table]
    simp only [map_sum, map_smul, D.τ_basis, smul_eq_mul]
    rw [Finset.sum_eq_single ⟨0, hd⟩]
    · simp
    · intro m _ hm
      simp [hm]
    · simp

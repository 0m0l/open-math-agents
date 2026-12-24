import OMAStatements.S_mo_22949

open OMA.S_mo_22949

theorem OMA.solution : type_of% @OMA.S_mo_22949.main := by
  intro k _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g X hX
    constructor
    · change Matrix.trace (g.val * X * (g⁻¹).val) = 0
      rw [Matrix.trace_mul_cycle, Units.inv_mul, one_mul]
      exact hX
    · unfold Ad
      rw [Matrix.det_mul, Matrix.det_mul, mul_comm _ (Matrix.det X),
        mul_assoc, ← Matrix.det_mul, Units.mul_inv, Matrix.det_one, mul_one]
  · intro g h X
    simp only [Ad, mul_inv_rev, Units.val_mul, mul_assoc]
  · intro g c X Y
    simp only [Ad, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  · intro g
    rw [Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
    constructor
    · intro hg
      apply Matrix.mem_range_scalar_of_commute_single
      intro i j hij
      have h := hg (Matrix.single i j 1) (by
        change Matrix.trace (Matrix.single i j (1 : k)) = 0
        exact Matrix.trace_single_eq_of_ne _ _ _ hij)
      unfold Ad at h
      unfold Commute SemiconjBy
      simpa only [mul_assoc, Units.inv_mul, mul_one] using
        congrArg (fun M => M * g.val) h.symm
    · rintro ⟨a, ha⟩ X _
      unfold Ad
      rw [show g.val * X = X * g.val by
        rw [← ha, Matrix.scalar_comm a (Commute.all _)]]
      rw [mul_assoc, Units.mul_inv, mul_one]
